import Mathlib.Computability.TuringMachine.Tape
import FactorizationAlgebra.MountedReciprocalBatchToomTrial

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- A physical bit zipper specifies a standard two-way tape. Trailing
blank padding is quotient-redundant, not an extra occupied cell. -/
def toomStandardBitTape (t : ContinuationBitTape) : Turing.Tape Bool :=
  ⟨t.current,Turing.ListBlank.mk t.left,Turing.ListBlank.mk t.right⟩

private def toomStandardBitInstruction (t : Turing.Tape Bool) (x : Bool) :
    ContinuationBitMove → Turing.Tape Bool
  | .left => (t.write x).move .left
  | .stay => t.write x
  | .right => (t.write x).move .right

theorem toomStandardBitInstruction_eq (t : ContinuationBitTape) (x : Bool) (d : ContinuationBitMove) :
    toomStandardBitInstruction (toomStandardBitTape t) x d=
      toomStandardBitTape (continuationBitStep t x d) := by
  rcases t with ⟨l,c,r⟩
  cases d <;> simp only [toomStandardBitInstruction,toomStandardBitTape,continuationBitStep,
    Turing.Tape.write,Turing.Tape.move,Turing.ListBlank.cons_mk,Turing.ListBlank.head_mk,
    Turing.ListBlank.tail_mk]
  · cases l <;> rfl
  · cases r <;> rfl

/-- All addresses are static: two tapes per physical word lane, one
per encoded frame-column bit, and one unary depth tape. An external
physical word lane is present even when it never receives an instruction. -/
abbrev ToomFixedScheduleAddr (k : Nat) (Lane : Type) :=
  (Lane × Bool) ⊕ (ToomContinuationLane k ⊕ Unit)

theorem toomFixedScheduleTapeCount (k : Nat) (Lane : Type) [Fintype Lane] :
    Fintype.card (ToomFixedScheduleAddr k Lane)=
      2*Fintype.card Lane+(4+(3+toomRoleLoanCount k)^2+toomPointCount k)+1 := by
  change Fintype.card ((Lane × Bool) ⊕ (ToomContinuationLane k ⊕ Unit))=_
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_unit,
    toomContinuationLane_count]
  omega

private abbrev toomFixedRoles (k : Nat) := 3+toomRoleLoanCount k

private def toomFixedRoleNumber (k : Nat) : ToomGlobalRole k ≃ Fin (toomFixedRoles k) :=
  finSumFinEquiv

private def toomFixedFrameNumber (k : Nat) :
    ToomContinuationLane k ≃ Fin (4+(toomFixedRoles k*toomFixedRoles k+toomPointCount k)) :=
  (Equiv.sumCongr (Equiv.refl _) <| (Equiv.sumCongr
    ((Equiv.prodCongr (toomFixedRoleNumber k) (toomFixedRoleNumber k)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv).trans finSumFinEquiv

/-- Executable static numbering: ordinary occupied/data addresses
first, then the original frame-code tracks and finally unary depth.
Only the caller word-lane numbering is supplied as a constant. -/
def toomFixedScheduleNumber {k m : Nat} {Lane : Type} (lane : Lane ≃ Fin m) :
    Fin (m*2+(4+(toomFixedRoles k*toomFixedRoles k+toomPointCount k)+1)) ≃
      ToomFixedScheduleAddr k Lane :=
  ((Equiv.sumCongr ((Equiv.prodCongr lane finTwoEquiv.symm).trans finProdFinEquiv)
    ((Equiv.sumCongr (toomFixedFrameNumber k) finOneEquiv.symm).trans finSumFinEquiv)).trans finSumFinEquiv).symm

private def toomFixedScheduleWire {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane) :
    FlatResumeLane k → ToomFixedScheduleAddr k Lane
  | .inl (j,v) => .inl (b.wire j,v)
  | .inr i => .inr i

private def toomFixedScheduleRole {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane) :
    ToomFixedScheduleAddr k Lane → Option (FlatResumeLane k)
  | .inl (j,v) => (b.role j).map (fun i => .inl (i,v))
  | .inr i => some (.inr i)

private theorem toomFixedScheduleSelected {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (j : FlatResumeLane k) : toomFixedScheduleRole b (toomFixedScheduleWire b j)=some j := by
  rcases j with ⟨j,v⟩|j
  · simp only [toomFixedScheduleRole,toomFixedScheduleWire,b.selected,Option.map_some]
  · rfl

/-- Only the original finite scheduler control is retained. The whole
physical frame, including its older archived suffix, stays on tapes. -/
structure ToomFixedScheduleState (k n : Nat) where
  control : FlatResumeControl k
  tapes : Fin n → Turing.Tape Bool

/-- The state/read alphabet used by the compiled schedule is finite.
Neither tape length nor a cursor address occurs in the control. -/
theorem toomFixedScheduleReadFinite (k n : Nat) : Finite (FlatResumeControl k × (Fin n → Bool)) := by
  have : Finite (FlatResumeControl k) := flatResumeControlFinite k
  infer_instance

private def toomFixedScheduleApply (t : Turing.Tape Bool) :
    Option (Bool × ContinuationBitMove) → Turing.Tape Bool
  | none => t
  | some (write,move) => toomStandardBitInstruction t write move

/-- The shared standard instruction application. One row of
at-most-one write and move per numbered physical tape is executed
simultaneously, across that same fixed tape bank. -/
def toomFixedApplyRow {n : Nat} {Addr : Type} (number : Fin n ≃ Addr)
    (tapes : Fin n → Turing.Tape Bool) (row : Addr → Option (Bool × ContinuationBitMove)) :
    Fin n → Turing.Tape Bool :=
  fun i => toomFixedScheduleApply (tapes i) (row (number i))

/-- One step reads the heads of a fixed vector, evaluates the
original physical instruction table and writes/moves each named tape
once. The numbering and injection are immutable machine parameters. -/
def toomFixedScheduleTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedScheduleState k n) :
    ToomFixedScheduleState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let p := flatResumePlan read s.control
  (⟨p.next,toomFixedApplyRow number s.tapes
    (fun j => (toomFixedScheduleRole b j).bind (flatResumePortInstruction p read))⟩,[])

private def toomFixedScheduleLane {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (r : FlatResumeRails k) (park : Lane → BaseBitPair) (i : ToomFixedScheduleAddr k Lane) :
    ContinuationBitTape :=
  match toomFixedScheduleRole b i with
  | some j => flatResumeRail r j
  | none => match i with
    | .inl (j,v) => park j v
    | .inr (.inl j) => r.frame j
    | .inr (.inr j) => r.depth j

/-- Proof-side observation of an already mounted bank, not a runtime
mount/reset. In particular outside pairs are observations of the caller. -/
def toomFixedScheduleEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : FlatResumeControl k) (r : FlatResumeRails k) : ToomFixedScheduleState k n :=
  ⟨p,fun i => toomStandardBitTape (toomFixedScheduleLane b r park (number i))⟩

theorem toomFixedScheduleReadEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : FlatResumeControl k) (r : FlatResumeRails k) :
    (fun j => ((toomFixedScheduleEncode b number park p r).tapes
      (number.symm (toomFixedScheduleWire b j))).head)=flatResumeRead r := by
  funext j
  simp only [toomFixedScheduleEncode,Equiv.apply_symm_apply,toomFixedScheduleLane,
    toomFixedScheduleSelected,toomStandardBitTape,flatResumeRead]

/-- A statically outside address observes the original parked caller
tape; neither numbering nor applying a scheduler row copies it. -/
theorem toomFixedScheduleParkedTape {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : FlatResumeControl k) (r : FlatResumeRails k) (j : Lane) (v : Bool)
    (N : b.role j=none) :
    (toomFixedScheduleEncode b number park p r).tapes (number.symm (.inl (j,v)))=
      toomStandardBitTape (park j v) := by
  simp only [toomFixedScheduleEncode,Equiv.apply_symm_apply,toomFixedScheduleLane,
    toomFixedScheduleRole,N,Option.map_none]

private theorem toomFixedScheduleApplyRail {k : Nat} (r : FlatResumeRails k)
    (g : FlatResumePortPlan k) (j : FlatResumeLane k) :
    toomFixedScheduleApply (toomStandardBitTape (flatResumeRail r j))
      (flatResumePortInstruction g (flatResumeRead r) j)=
    toomStandardBitTape (flatResumeRail (flatResumeApply r g) j) := by
  have E : flatResumeRail (flatResumeApply r g) j=flatResumeApplyLane r g j := by
    rcases j with ⟨_,_⟩|(_|_) <;> rfl
  rw [E,flatResumeApplyLane]
  cases D : flatResumePortInstruction g (flatResumeRead r) j with
  | none => rfl
  | some q =>
    rcases q with ⟨x,d⟩
    exact toomStandardBitInstruction_eq _ x d

/-- One standard simultaneous multitape step realizes the exact old
write/move row, not just its scanned bits or final numeric result. -/
theorem toomFixedScheduleTick_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : FlatResumeControl k) (r : FlatResumeRails k) :
    let g := flatResumePlan (flatResumeRead r) p
    toomFixedScheduleTick b number (toomFixedScheduleEncode b number park p r)=
      (toomFixedScheduleEncode b number park g.next (flatResumeApply r g),[]) := by
  intro g
  unfold toomFixedScheduleTick
  rw [toomFixedScheduleReadEncode]
  change ((⟨g.next,_⟩ : ToomFixedScheduleState k n),[]) = ((⟨g.next,_⟩ :
    ToomFixedScheduleState k n),[])
  congr 2
  funext i
  cases Q : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases E : b.role j with
    | none => simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,E,
        Option.map_none,Option.bind_none,toomFixedScheduleApply]
    | some a =>
      simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,E,
        Option.map_some,Option.bind_some]
      exact toomFixedScheduleApplyRail r g (.inl (a,v))
  | inr j =>
    simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,Option.bind_some]
    exact toomFixedScheduleApplyRail r g (.inr j)

/-- Number the original board, including its literal stack and depth. -/
def toomFixedScheduleAmbient {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p : FlatResumeControl k)
    (s : ToomAmbientRootState k Lane) : ToomFixedScheduleState k n :=
  toomFixedScheduleEncode b number s.bank p ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩

private theorem toomFixedScheduleAmbientBank {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p : FlatResumeControl k)
    (s : ToomAmbientRootState k Lane) (i : Fin n) :
    (toomFixedScheduleAmbient b number p s).tapes i=toomStandardBitTape (match number i with
      | .inl (j,v) => s.bank j v
      | .inr (.inl j) => s.stack j
      | .inr (.inr j) => s.depth j) := by
  change toomStandardBitTape (toomFixedScheduleLane b
    ⟨fun j => s.bank (b.wire j),s.stack,s.depth⟩ s.bank (number i)) = _
  cases N : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases E : b.role j with
    | none => simp only [toomFixedScheduleLane,toomFixedScheduleRole,E,Option.map_none]
    | some a =>
      simp only [toomFixedScheduleLane,toomFixedScheduleRole,E,Option.map_some,flatResumeRail]
      rw [b.exactRole E]
  | inr j =>
    cases j <;> rfl

/-- Reuse the same standard table on an actual ambient child state.
An inactive cutoff (issued) or interpolation is not a scheduler tick.
This lemma applies without changing the enclosing caller's wires. -/
theorem toomFixedScheduleAmbientTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (a : ToomRoleLayout k) (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) (p : FlatResumeControl k) (On : toomAmbientChildScheduleActive p=true) :
    let s : ToomAmbientRootState k Lane := ⟨.child p,a,bank,z,d⟩
    let r : FlatResumeRails k := ⟨fun i => bank (b.wire i),z,d⟩
    let g := flatResumePlan (flatResumeRead r) p
    let u := toomFullAmbientTick hk H b s
    toomFixedScheduleTick b number (toomFixedScheduleAmbient b number p s)=
      (toomFixedScheduleAmbient b number g.next u.1,u.2) := by
  intro s r g u
  change toomFixedScheduleTick b number (toomFixedScheduleAmbient b number p s) =
    (toomFixedScheduleAmbient b number g.next (toomFullAmbientTick hk H b s).1,
      (toomFullAmbientTick hk H b s).2)
  rw [← toomAmbientChildScheduleHeadTick_eq hk H b a bank z d p On]
  let t := (toomAmbientChildScheduleHeadTick b s p).1
  obtain ⟨_,_,Word,Park,Frame,Depth⟩ := toomAmbientChildScheduleHeadActions b s p
  change _=(toomFixedScheduleAmbient b number g.next t,[])
  change toomFixedScheduleTick b number (toomFixedScheduleEncode b number bank p r)=_
  rw [toomFixedScheduleTick_eq]
  change ((⟨g.next,_⟩ : ToomFixedScheduleState k n),[]) = ((⟨g.next,_⟩ :
    ToomFixedScheduleState k n),[])
  congr 2
  funext i
  change toomStandardBitTape (toomFixedScheduleLane b (flatResumeApply r g) bank (number i))=
    (toomFixedScheduleAmbient b number g.next t).tapes i
  rw [toomFixedScheduleAmbientBank]
  cases N : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases E : b.role j with
    | none =>
      simpa only [toomFixedScheduleLane,toomFixedScheduleRole,E,Option.map_none] using
        (congrArg (fun w : BaseBitPair => toomStandardBitTape (w v)) (Park j E)).symm
    | some l =>
      have J : j=b.wire l := b.exactRole E
      simp only [toomFixedScheduleLane,toomFixedScheduleRole,Option.map_some,flatResumeRail,
        flatResumeApply,J,b.selected]
      exact (congrArg toomStandardBitTape (Word l v)).symm
  | inr q =>
    cases q with
    | inl j => exact (congrArg toomStandardBitTape (Frame j)).symm
    | inr j => exact (congrArg toomStandardBitTape (Depth j)).symm

/-- The selected common scheduler step is the actual executed
transition in either product branch. No completed product is in a
child phase, so the high-pass/correction admission cannot intervene. -/
theorem toomFixedScheduleProductPhases {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {wires : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires wires count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (a : ToomRoleLayout k) (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) (p : FlatResumeControl k) (On : toomAmbientChildScheduleActive p=true) :
    let s : ToomAmbientRootState k Lane := ⟨.child p,a,bank,z,d⟩
    let r : FlatResumeRails k := ⟨fun i => bank (w.products.first.ambient.wire i),z,d⟩
    let r' : FlatResumeRails k := ⟨fun i => bank (w.products.trial.ambient.wire i),z,d⟩
    let c := (flatResumePlan (flatResumeRead r) p).next
    let c' := (flatResumePlan (flatResumeRead r') p).next
    let pack₁ u := ReciprocalBatchToomCorrectionState.products (.first (.product u))
    let pack₂ u := ReciprocalBatchToomCorrectionState.products (.trial (.product u))
    ∃ u v em em',
      reciprocalBatchToomLeafHeadTick hk H w (pack₁ s)=(pack₁ u,em) ∧
      reciprocalBatchToomLeafHeadTick hk H w (pack₂ s)=(pack₂ v,em') ∧
      toomFixedScheduleTick w.products.first.ambient number
        (toomFixedScheduleAmbient w.products.first.ambient number p s)=
          (toomFixedScheduleAmbient w.products.first.ambient number c u,em) ∧
      toomFixedScheduleTick w.products.trial.ambient number
        (toomFixedScheduleAmbient w.products.trial.ambient number p s)=
          (toomFixedScheduleAmbient w.products.trial.ambient number c' v,em') := by
  intro s r r' c c' pack₁ pack₂
  let L := toomFullAmbientTick hk H w.products.first.ambient s
  let R := toomFullAmbientTick hk H w.products.trial.ambient s
  refine ⟨L.1,R.1,L.2,R.2,?_,?_,
    toomFixedScheduleAmbientTick_eq hk H _ number a bank z d p On,
    toomFixedScheduleAmbientTick_eq hk H _ number a bank z d p On⟩
  · change (pack₁ (toomFullAmbientLeafHeadTick hk H w.products.first.ambient s).1,
      (toomFullAmbientLeafHeadTick hk H w.products.first.ambient s).2)=_
    rw [toomFullAmbientLeafHeadTick_eq]
  · change (pack₂ (toomFullAmbientLeafHeadTick hk H w.products.trial.ambient s).1,
      (toomFullAmbientLeafHeadTick hk H w.products.trial.ambient s).2)=_
    rw [toomFullAmbientLeafHeadTick_eq]

/-- The same static address map numbers each state of a real
resume dispatcher, without running a tape operation or consulting
the tape halves. -/
def toomFixedScheduleDispatch {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : FlatResumeDispatch k) : ToomFixedScheduleState k n :=
  let v := flatResumeView s
  toomFixedScheduleEncode b number park v.1 v.2

private theorem toomFixedScheduleDispatchTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : FlatResumeDispatch k) :
    toomFixedScheduleTick b number (toomFixedScheduleDispatch b number park s)=
      (toomFixedScheduleDispatch b number park (flatResumePortTick s).1,(flatResumePortTick s).2) := by
  simp only [toomFixedScheduleDispatch,toomFixedScheduleTick_eq,flatResumePortTick,flatResumeViewInstall]

/-- Every originally paid resume/save/cutoff step is one standard
simultaneous multitape tick on the same fixed number of tapes. This
is the scheduler segment only, not a lowerer for other root phases. -/
theorem toomFixedScheduleExecute_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (m : Nat) (s : FlatResumeDispatch k) :
    execute (toomFixedScheduleTick b number) m (toomFixedScheduleDispatch b number park s)=
      (toomFixedScheduleDispatch b number park (execute flatResumePortTick m s).1,
        (execute flatResumePortTick m s).2) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    simp only [execute.eq_2,toomFixedScheduleDispatchTick,ih]

/-- The local arithmetic backend uses the very same numbered tape bank
as the scheduler. The role permutation is a finite-control field. -/
structure ToomFixedBackendState (k n : Nat) where
  phase : ToomAmbientBackendControl k
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

private abbrev ToomBackendPhaseCode (k : Nat) :=
  Fin 6 ⊕ (FlatBaseReadbackPhase ⊕ (FlatSignedSweepCount k ⊕
    ((Σ u : FlatSignedSweepIndex k, SignedBitPhase (flatSignedSweepRate u)) ⊕
      (NormalizeBitPhase (toomFixedDivisor k) ⊕
        ((Bool × (Fin (toomRoleLoanCount k) → FlatLoanPhase)) ⊕ ContinuationBitPhase Unit)))))

private def toomBackendPhaseEncode {k : Nat} : ToomAmbientBackendControl k → ToomBackendPhaseCode k
  | .signedReady => .inl 0
  | .seek => .inl 1
  | .numeral => .inl 2
  | .empty => .inl 3
  | .reclaim => .inl 4
  | .returned => .inl 5
  | .entered p => .inr (.inl p)
  | .choose i => .inr (.inr (.inl i))
  | .signed u p => .inr (.inr (.inr (.inl ⟨u,p⟩)))
  | .normalize p => .inr (.inr (.inr (.inr (.inl p))))
  | .eraseFirst p => .inr (.inr (.inr (.inr (.inr (.inl (false,p))))))
  | .eraseSecond p => .inr (.inr (.inr (.inr (.inr (.inl (true,p))))))
  | .probe p => .inr (.inr (.inr (.inr (.inr (.inr p)))))

private def toomBackendPhaseDecode {k : Nat} : ToomBackendPhaseCode k → ToomAmbientBackendControl k
  | .inl i => match i.val with
    | 0 => .signedReady | 1 => .seek | 2 => .numeral | 3 => .empty | 4 => .reclaim | _ => .returned
  | .inr (.inl p) => .entered p
  | .inr (.inr (.inl i)) => .choose i
  | .inr (.inr (.inr (.inl ⟨u,p⟩))) => .signed u p
  | .inr (.inr (.inr (.inr (.inl p)))) => .normalize p
  | .inr (.inr (.inr (.inr (.inr (.inl (false,p)))))) => .eraseFirst p
  | .inr (.inr (.inr (.inr (.inr (.inl (true,p)))))) => .eraseSecond p
  | .inr (.inr (.inr (.inr (.inr (.inr p))))) => .probe p

private theorem toomFixedBackendFinite (k : Nat) : Finite (ToomAmbientBackendControl k) := by
  let E : Finite FlatBaseReadbackPhase :=
    @Finite.of_injective _ _ (flatResumeControlFinite k)
      (fun p => FlatResumeControl.readback (Equiv.refl (ToomGlobalRole k)) p)
      (fun _ _ T => (FlatResumeControl.readback.inj T).2)
  let S (c : Int) : Finite (SignedBitPhase c) := by
    obtain ⟨code,decode,inv⟩ := signedBitControl_finite c
    exact Finite.of_injective code (show Function.LeftInverse decode code from inv).injective
  let N : Finite (NormalizeBitPhase (toomFixedDivisor k)) :=
    @Finite.of_injective _ _ (normalizeBitControl_finite (toomFixedDivisor k))
      (fun p => (p,fun _ _ => false)) (fun _ _ T => congrArg Prod.fst T)
  let code : FlatLoanPhase → Fin 4 := fun | .gather => 0 | .wipe => 1 | .probe => 2 | .ready => 3
  let decode : Fin 4 → FlatLoanPhase := fun i =>
    match i.val with | 0 => .gather | 1 => .wipe | 2 => .probe | _ => .ready
  let L : Finite FlatLoanPhase := Finite.of_injective code
    (show Function.LeftInverse decode code from fun p => by cases p <;> rfl).injective
  let P := continuationBitPhase_finite Unit
  let F : Fintype (ToomBackendPhaseCode k) := by
    letI : Fintype FlatBaseReadbackPhase := @Fintype.ofFinite _ E
    letI : ∀ i : FlatSignedSweepIndex k, Fintype (SignedBitPhase (flatSignedSweepRate i)) :=
      fun i => @Fintype.ofFinite _ (S _)
    letI : Fintype (NormalizeBitPhase (toomFixedDivisor k)) := @Fintype.ofFinite _ N
    letI : Fintype FlatLoanPhase := @Fintype.ofFinite _ L
    letI : Fintype (ContinuationBitPhase Unit) := @Fintype.ofFinite _ P
    unfold ToomBackendPhaseCode
    infer_instance
  exact @Finite.of_injective _ _ (@Finite.of_fintype _ F) toomBackendPhaseEncode
    (show Function.LeftInverse toomBackendPhaseDecode toomBackendPhaseEncode from fun p => by cases p <;> rfl).injective

/-- Bounded site/rate carry, fixed-divisor remainder, parallel loan
statuses and unary probe control. Numerator length and frame history
occur only in the tape bank, not in this finite domain. -/
theorem toomFixedBackendReadFinite (k n : Nat) :
    Finite (ToomAmbientBackendControl k × ToomRoleLayout k × (Fin n → Bool)) := by
  have : Finite (ToomAmbientBackendControl k) := toomFixedBackendFinite k
  infer_instance

private structure ToomFixedBackendRow (k : Nat) where
  next : ToomAmbientBackendControl k
  words : ToomGlobalRole k → ReciprocalHighHeadAction := fun _ => .stay
  depth : Option (Bool × ContinuationBitMove) := none

private def toomFixedBackendRow {k : Nat} (a : ToomRoleLayout k) (read : FlatResumeLane k → Bool)
    (p : ToomAmbientBackendControl k) : ToomFixedBackendRow k :=
  match p with
  | .probe q =>
    let g := continuationBitControl toomDepthBitCodec (fun _ => true) q (fun j => read (.inr (.inr j)))
    ⟨.probe g.1,fun _ => .stay,some (g.2.1 (),g.2.2)⟩
  | p =>
    match toomArithmeticHeadPlan a (fun j v => read (.inl (j,v))) p with
    | some g => ⟨g.phase,g.move,none⟩
    | none => {next:=p}

private def toomFixedBackendInstruction {k : Nat} (g : ToomFixedBackendRow k)
    (read : FlatResumeLane k → Bool) : FlatResumeLane k → Option (Bool × ContinuationBitMove)
  | .inl (j,v) => reciprocalHighHeadInstruction (g.words j) (fun x => read (.inl (j,x))) v
  | .inr (.inl _) => none
  | .inr (.inr _) => g.depth

/-- Reuse the original signed, divide and loan dictionary, then the
original unary control, with the same standard row application
as the scheduler. No new arithmetic evaluator is run. -/
def toomFixedBackendTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBackendState k n) :
    ToomFixedBackendState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let g := toomFixedBackendRow s.layout read s.phase
  (⟨g.next,s.layout,toomFixedApplyRow number s.tapes
    (fun j => (toomFixedScheduleRole b j).bind (toomFixedBackendInstruction g read))⟩,[])

def toomFixedBackendEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomAmbientBackendControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedBackendState k n :=
  ⟨p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

private def toomBackendRowRails {k : Nat} (r : FlatResumeRails k) (g : ToomFixedBackendRow k) :
    FlatResumeRails k :=
  ⟨fun i => reciprocalHighHeadApply (g.words i) (r.ordinary i),r.frame,fun j =>
    match g.depth with
    | none => r.depth j
    | some (write,move) => continuationBitStep (r.depth j) write move⟩

private theorem toomBackendRowRail {k : Nat} (r : FlatResumeRails k) (g : ToomFixedBackendRow k)
    (i : FlatResumeLane k) :
    toomFixedScheduleApply (toomStandardBitTape (flatResumeRail r i))
      (toomFixedBackendInstruction g (flatResumeRead r) i)=
        toomStandardBitTape (flatResumeRail (toomBackendRowRails r g) i) := by
  rcases i with ⟨j,v⟩|(j|j)
  · let t := r.ordinary j v
    let m := reciprocalHighHeadInstruction (g.words j) (fun i => (r.ordinary j i).current) v
    change toomFixedScheduleApply (toomStandardBitTape t) m=
      toomStandardBitTape (match m with | none => t | some (write,move) => continuationBitStep t write move)
    cases m with
    | none => rfl
    | some x => exact toomStandardBitInstruction_eq t x.1 x.2
  · rfl
  · cases h : g.depth with
    | none => simp only [toomFixedBackendInstruction,h,toomFixedScheduleApply,toomBackendRowRails,flatResumeRail]
    | some op =>
      simp only [toomFixedBackendInstruction,h,toomFixedScheduleApply,toomBackendRowRails,flatResumeRail]
      exact toomStandardBitInstruction_eq _ op.1 op.2

private theorem toomFixedBackendTick_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomAmbientBackendControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let g := toomFixedBackendRow a (flatResumeRead r) p
    toomFixedBackendTick b number (toomFixedBackendEncode b number park p a r)=
      (toomFixedBackendEncode b number park g.next a (toomBackendRowRails r g),[]) := by
  intro g
  unfold toomFixedBackendTick
  change (let read := fun j => ((toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes
      (number.symm (toomFixedScheduleWire b j))).head
    let g := toomFixedBackendRow a read p
    ((⟨g.next,a,toomFixedApplyRow number _ (fun j =>
      (toomFixedScheduleRole b j).bind (toomFixedBackendInstruction g read))⟩ : ToomFixedBackendState k n),[]))=_
  rw [toomFixedScheduleReadEncode]
  change ((⟨g.next,a,_⟩ : ToomFixedBackendState k n),[]) = ((⟨g.next,a,_⟩ : ToomFixedBackendState k n),[])
  congr 2
  funext i
  cases Q : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases E : b.role j with
    | none => simp only [toomFixedApplyRow,toomFixedBackendEncode,toomFixedScheduleEncode,Q,
        toomFixedScheduleRole,toomFixedScheduleLane,E,Option.map_none,Option.bind_none,toomFixedScheduleApply]
    | some a =>
      simp only [toomFixedApplyRow,toomFixedBackendEncode,toomFixedScheduleEncode,Q,
        toomFixedScheduleRole,toomFixedScheduleLane,E,Option.map_some,Option.bind_some]
      exact toomBackendRowRail r g (.inl (a,v))
  | inr j =>
    simp only [toomFixedApplyRow,toomFixedBackendEncode,toomFixedScheduleEncode,Q,
      toomFixedScheduleRole,toomFixedScheduleLane,Option.bind_some]
    exact toomBackendRowRail r g (.inr j)

private def toomFixedBackendMounted {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k) (a : ToomRoleLayout k)
    (r : FlatResumeRails k) : ToomAmbientRootState k Lane :=
  ⟨p,a,fun j => match b.role j with | some i => r.ordinary i | none => park j,r.frame,r.depth⟩

private theorem toomFixedBackendMountedRead {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomAmbientRootRead b (toomFixedBackendMounted b park p a r)=⟨p,a,r.ordinary,r.frame,r.depth⟩ := by
  change ToomAmbientRootState.mk p a (fun i =>
    match b.role (b.wire i) with | some j => r.ordinary j | none => park (b.wire i)) r.frame r.depth=_
  have E : (fun i => match b.role (b.wire i) with | some j => r.ordinary j | none => park (b.wire i))=
      r.ordinary := by funext i; rw [b.selected]
  rw [E]

private theorem toomFixedBackendPlanSome {k : Nat} (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) (p : ToomAmbientBackendControl k)
    (H : ∀ q, p≠.probe q) : ∃ g, toomArithmeticHeadPlan a rd p=some g := by
  cases p <;> try exact ⟨_,rfl⟩
  case entered p => cases p <;> exact ⟨_,rfl⟩
  case choose c => unfold toomArithmeticHeadPlan; split <;> exact ⟨_,rfl⟩
  case signed u p => cases p <;> exact ⟨_,rfl⟩
  case seek => unfold toomArithmeticHeadPlan; split <;> exact ⟨_,rfl⟩
  case normalize p => cases p <;> exact ⟨_,rfl⟩
  case eraseFirst p => unfold toomArithmeticHeadPlan; split <;> exact ⟨_,rfl⟩
  case probe p => exact False.elim (H p rfl)

private theorem toomFixedBackendRowArithmetic {k : Nat} (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomAmbientBackendControl k) (g : ToomArithmeticHeadPlan k)
    (P : toomArithmeticHeadPlan a (fun i v => (r.ordinary i v).current) p=some g) :
    toomFixedBackendRow a (flatResumeRead r) p=⟨g.phase,g.move,none⟩ := by
  cases p <;> first | contradiction |
    simp only [toomFixedBackendRow,flatResumeRead,flatResumeRail,P]

private theorem toomFixedBackendArithmeticOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomAmbientBackendControl k) (q : ToomArithmeticHeadPlan k)
    (P : toomArithmeticHeadPlan a (fun i v => (r.ordinary i v).current) p=some q) :
    toomFullAmbientTick hk H b (toomFixedBackendMounted b park (.egress p) a r)=
      (toomFixedBackendMounted b park (.egress q.phase) a
        (toomBackendRowRails r ⟨q.phase,q.move,none⟩),[]) := by
  let s := toomFixedBackendMounted b park (.egress p) a r
  have E (i : ToomGlobalRole k) : s.bank (b.wire i)=r.ordinary i := by
    change (match b.role (b.wire i) with
      | some j => r.ordinary j
      | none => park (b.wire i))=_
    rw [b.selected]
  have C : toomArithmeticHeadPlan s.layout (fun i v => (s.bank (b.wire i) v).current) p=some q := by
    change toomArithmeticHeadPlan a (fun i v => (s.bank (b.wire i) v).current) p=some q
    simpa only [E] using P
  change toomFullAmbientTick hk H b ⟨.egress p,a,s.bank,r.frame,r.depth⟩=_
  rw [← toomArithmeticHeadTick_eq hk H b a s.bank r.frame r.depth p]
  change toomArithmeticHeadTick hk H b s p=_
  simp only [toomArithmeticHeadTick,C]
  change ((⟨.egress q.phase,a,fun j => match b.role j with
      | some i => reciprocalHighHeadApply (q.move i) (s.bank (b.wire i))
      | none => s.bank j,r.frame,r.depth⟩ : ToomAmbientRootState k Lane),[]) = _
  unfold toomFixedBackendMounted toomBackendRowRails
  congr 2
  funext j
  cases W : b.role j with
  | none =>
    change (match b.role j with
      | some i => r.ordinary i
      | none => park j)=_
    rw [W]
  | some i =>
    change reciprocalHighHeadApply (q.move i) (s.bank (b.wire i))=
      reciprocalHighHeadApply (q.move i) (r.ordinary i)
    rw [E]

/-- Every arithmetic phase (before unary depth or caller dispatch)
performs the same real step on the original placed pairs and on
standard numbered tapes, preserving the original other pairs and
both continuation carriers. -/
theorem toomFixedBackendArithmeticTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomAmbientBackendControl k) (Ok : ∀ q, p≠.probe q) :
    let s := toomFixedBackendMounted b park (.egress p) a r
    let g := toomFixedBackendRow a (flatResumeRead r) p
    ∃ out, toomFullAmbientTick hk H b s=(toomFixedBackendMounted b park (.egress g.next) a out,[]) ∧
      toomFixedBackendTick b number (toomFixedBackendEncode b number park p a r)=
        (toomFixedBackendEncode b number park g.next a out,[]) := by
  intro s g
  obtain ⟨q,P⟩ := toomFixedBackendPlanSome a (fun i v => (r.ordinary i v).current) p Ok
  have G : g=⟨q.phase,q.move,none⟩ := toomFixedBackendRowArithmetic a r p q P
  refine ⟨toomBackendRowRails r g,?_,toomFixedBackendTick_eq b number park p a r⟩
  rw [G]
  exact toomFixedBackendArithmeticOriginal hk H b park a r p q P

-- Only the existing coordinate conversion and the reference-step
-- equality below are accessed here. Neither is used by the compiled row.
local syntax "backend_ambient_origin " ident : term
macro_rules
  | `(backend_ambient_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomAmbientRootEntry 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private def toomFixedBackendControlOf {k : Nat} : ToomAmbientRootPhase k → ToomAmbientBackendControl k
  | .child (.readback _ p) => .entered p
  | .egress p => p
  | _ => .empty

private def toomFixedBackendLocalEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : ToomRootEntryLocal k) : ToomFixedBackendState k n :=
  toomFixedBackendEncode b number park (toomFixedBackendControlOf s.phase) s.layout ⟨s.bank,s.stack,s.depth⟩

/-- Proof-side observation of the original mounted arithmetic port.
It is not a loader, another backend, or a call to an arithmetic oracle. -/
def toomFixedBackendPortEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : FlatPortRootBackend k) : ToomFixedBackendState k n :=
  toomFixedBackendLocalEncode b number park ((backend_ambient_origin toomBackendSplit) s)

private def toomFixedIdentityWires (k : Nat) : ToomAmbientWires k (ToomGlobalRole k) :=
  ⟨Function.Embedding.refl _,some,fun _ => rfl,fun E => Option.some.inj E⟩

private theorem toomFixedBackendPortArithmetic {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (s : FlatPortRootBackend k)
    (p : ToomAmbientBackendControl k) (v : ToomBaseSixParentBoard k)
    (L : (backend_ambient_origin toomBackendSplit) s=⟨.egress p,v.layout,v.bank,v.stack,v.depth⟩)
    (Ok : ∀ q, p≠.probe q) (A : (backend_ambient_origin toomBackendPopped) s=false) :
    toomFixedBackendTick b number (toomFixedBackendPortEncode b number park s)=
      (toomFixedBackendPortEncode b number park (flatPortRootBackendTick s).1,(flatPortRootBackendTick s).2) := by
  let a := v.layout
  let r : FlatResumeRails k := ⟨v.bank,v.stack,v.depth⟩
  let g := toomFixedBackendRow a (flatResumeRead r) p
  let z := toomFixedIdentityWires k
  let u := flatPortRootBackendTick s
  obtain ⟨q,P⟩ := toomFixedBackendPlanSome a (fun i v => (r.ordinary i v).current) p Ok
  have G : g=⟨q.phase,q.move,none⟩ := toomFixedBackendRowArithmetic a r p q P
  have Step := (backend_ambient_origin toomBackendSplitTick) hk s A
  rw [L] at Step
  have E : (toomFullAmbientTick hk H z (toomFixedBackendMounted z r.ordinary (.egress p) a r))=
      ((backend_ambient_origin toomBackendSplit) u.1,u.2) := by
    change (backend_ambient_origin toomRootReturnControllerLocalTick) hk
      ⟨.egress p,v.layout,v.bank,v.stack,v.depth⟩=_
    exact Step
  rw [toomFixedBackendArithmeticOriginal hk H z r.ordinary a r p q P,← G] at E
  let out := toomBackendRowRails r g
  have B : ((backend_ambient_origin toomBackendSplit) u.1,u.2)=
      ((⟨.egress g.next,a,out.ordinary,out.frame,out.depth⟩ : ToomRootEntryLocal k),[]) := by
    dsimp only [out]
    rw [E.symm,G]
    rfl
  change toomFixedBackendTick b number
      (toomFixedBackendLocalEncode b number park ((backend_ambient_origin toomBackendSplit) s))=
    (fun q : ToomRootEntryLocal k × List Bool => (toomFixedBackendLocalEncode b number park q.1,q.2))
      ((backend_ambient_origin toomBackendSplit) u.1,u.2)
  rw [L,B]
  exact toomFixedBackendTick_eq b number park p a r

private theorem toomFixedBackendProbeRails {k : Nat} (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ContinuationBitPhase Unit) :
    let t := (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨p,r.depth⟩).1
    let g := toomFixedBackendRow a (flatResumeRead r) (.probe p)
    g.next=.probe t.phase ∧ toomBackendRowRails r g=⟨r.ordinary,r.frame,t.tracks⟩ := by
  intro t g
  refine ⟨rfl,?_⟩
  change FlatResumeRails.mk r.ordinary r.frame _ = _
  congr 1

/-- Exact one-step match to the original mounted local backend,
including its real unary probe. The later ambient caller-pop
instruction is not part of this phase group. -/
theorem toomFixedBackendPortTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (s : FlatPortRootBackend k) :
    toomFixedBackendTick b number (toomFixedBackendPortEncode b number park s)=
      (toomFixedBackendPortEncode b number park (flatPortRootBackendTick s).1,(flatPortRootBackendTick s).2) := by
  have Ar p v L Ok A := toomFixedBackendPortArithmetic hk H b number park s p v L Ok A
  cases s with
  | entered s =>
    rcases s with ⟨p,v⟩
    cases p <;> try exact Ar _ _ rfl (fun _ E => by cases E) rfl
    change toomFixedBackendTick b number
        (toomFixedBackendEncode b number park (.entered .interpolate) v.layout ⟨v.bank,v.stack,v.depth⟩)=_
    rw [toomFixedBackendTick_eq]
    rfl
  | sweep s =>
    cases s with
    | interpolate v => cases v <;> exact Ar _ _ rfl (fun _ E => by cases E) rfl
    | _ => exact Ar _ _ rfl (fun _ E => by cases E) rfl
  | normalize s => exact Ar _ _ rfl (fun _ E => by cases E) rfl
  | reclaim s => cases s <;> exact Ar _ _ rfl (fun _ E => by cases E) rfl
  | probe p v =>
    let r : FlatResumeRails k := ⟨v.bank,v.stack,v.depth⟩
    let t := (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨p,v.depth⟩).1
    let g := toomFixedBackendRow v.layout (flatResumeRead r) (.probe p)
    have ⟨Next,Board⟩ := toomFixedBackendProbeRails v.layout r p
    change g.next=.probe t.phase at Next
    change toomBackendRowRails r g=⟨v.bank,v.stack,t.tracks⟩ at Board
    change toomFixedBackendTick b number (toomFixedBackendEncode b number park (.probe p) v.layout r)=
      (toomFixedBackendEncode b number park (.probe t.phase) v.layout ⟨v.bank,v.stack,t.tracks⟩,[])
    rw [toomFixedBackendTick_eq]
    change (toomFixedBackendEncode b number park g.next v.layout (toomBackendRowRails r g),[])=_
    rw [Next,Board]

/-- Every original measured local-backend tick is one step on the
same statically numbered standard tape bank. This does not compile
the front, recursive router, or caller-pop gates. -/
theorem toomFixedBackendExecute_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (m : Nat) (s : FlatPortRootBackend k) :
    execute (toomFixedBackendTick b number) m (toomFixedBackendPortEncode b number park s)=
      (toomFixedBackendPortEncode b number park (execute flatPortRootBackendTick m s).1,
        (execute flatPortRootBackendTick m s).2) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [execute.eq_2,toomFixedBackendPortTick_eq hk H,ih]

end PrimeFieldTapeLedger.ReducedAddTape
