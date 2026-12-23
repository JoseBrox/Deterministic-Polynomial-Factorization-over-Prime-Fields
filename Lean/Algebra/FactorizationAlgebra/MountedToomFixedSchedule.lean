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

abbrev ToomFixedPopControl (k : Nat) := WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)

/-- A finite return subset of the original ambient phase. The Boolean
records base/nonleaf ownership of the original unary exit. -/
inductive ToomFixedReturnControl (k : Nat) where
  | depth (nonleaf : Bool) (p : ContinuationBitPhase Unit)
  | pop (p : ToomFixedPopControl k)
  | resume (p : FlatResumeControl k)

private def toomFixedReturnControlOrigin {k : Nat} : ToomFixedReturnControl k → ToomAmbientRootPhase k
  | .depth false p => .baseDepth p
  | .depth true p => .egress (.probe p)
  | .pop p => .basePop p
  | .resume p => .child p

private def toomFixedReturnControlOf {k : Nat} (nonleaf : Bool) :
    ToomAmbientRootPhase k → ToomFixedReturnControl k
  | .baseDepth p => .depth nonleaf p
  | .egress (.probe p) => .depth true p
  | .basePop p => .pop p
  | .child p => .resume p
  | _ => .depth nonleaf (.retained none)

/-- Tagged restore control is finite at fixed arity. The depth
marker and entire old stack prefix remain physical tape data. -/
theorem toomFixedReturnReadFinite (k n : Nat) :
    Finite (ToomFixedReturnControl k × ToomRoleLayout k × (Fin n → Bool)) := by
  let code : ToomFixedReturnControl k →
      (Bool × ContinuationBitPhase Unit) ⊕ (ToomFixedPopControl k ⊕ FlatResumeControl k)
    | .depth b p => .inl (b,p)
    | .pop p => .inr (.inl p)
    | .resume p => .inr (.inr p)
  let decode : ((Bool × ContinuationBitPhase Unit) ⊕ (ToomFixedPopControl k ⊕ FlatResumeControl k)) →
      ToomFixedReturnControl k
    | .inl (b,p) => .depth b p
    | .inr (.inl p) => .pop p
    | .inr (.inr p) => .resume p
  have : Finite (ContinuationBitPhase Unit) := continuationBitPhase_finite Unit
  have : Finite (ToomFixedPopControl k) :=
    @wordFrameBitPhase_finite (ToomRoleTag k) (toomRoleTagFinite k) _
  have : Finite (FlatResumeControl k) := flatResumeControlFinite k
  have : Finite (ToomFixedReturnControl k) := Finite.of_injective code
    ((show Function.LeftInverse decode code from fun p => by cases p <;> rfl).injective)
  infer_instance

structure ToomFixedReturnState (k n : Nat) where
  phase : ToomFixedReturnControl k
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

private structure ToomFixedReturnRow (k : Nat) where
  next : ToomFixedReturnControl k
  layout : ToomRoleLayout k
  instruction : FlatResumeLane k → Option (Bool × ContinuationBitMove)

private def toomFixedReturnResumeActive {k : Nat} : FlatResumeControl k → Bool
  | .readTag _ | .attach _ _ => true
  | _ => false

private def toomFixedReturnRow {k : Nat} (a : ToomRoleLayout k) (read : FlatResumeLane k → Bool) :
    ToomFixedReturnControl k → ToomFixedReturnRow k
  | .depth nonleaf p =>
    let g : ToomAmbientRootPhase k × _ := toomBaseReturnHeadPlan (read (.inr (.inr ()))) p
    ⟨toomFixedReturnControlOf nonleaf g.1,a,fun | .inr (.inr _) => g.2 | _ => none⟩
  | .pop p =>
    let g := toomAmbientFrameHeadPlan a read p
    ⟨toomFixedReturnControlOf false g.phase,g.layout,flatResumePortInstruction g.ports read⟩
  | .resume p =>
    if toomFixedReturnResumeActive p then
      let g := flatResumePlan read p
      let a' := match g.next with | .attach _ q | .choose _ q => q | _ => Equiv.refl _
      ⟨.resume g.next,a',flatResumePortInstruction g read⟩
    else ⟨.resume p,a,fun _ => none⟩

/-- All operations use the existing unary, frame, and resume
dictionaries. The standard instruction executor and address map
are the same as those of the previous arithmetic and scheduler stages. -/
def toomFixedReturnTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedReturnState k n) :
    ToomFixedReturnState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let g := toomFixedReturnRow s.layout read s.phase
  (⟨g.next,g.layout,toomFixedApplyRow number s.tapes
    (fun j => (toomFixedScheduleRole b j).bind g.instruction)⟩,[])

def toomFixedReturnEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedReturnControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedReturnState k n :=
  ⟨p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

/-- Retype the actual completed backend probe on precisely the same
tapes. Admission/pop is a subsequent paid row, not a free restore. -/
def toomFixedBackendReturnPort {k n : Nat} (s : ToomFixedBackendState k n) : Option (ToomFixedReturnState k n) :=
  match s.phase with
  | .probe p => some ⟨.depth true p,s.layout,s.tapes⟩
  | _ => none

theorem toomFixedBackendReturnPort_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ContinuationBitPhase Unit) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomFixedBackendReturnPort (toomFixedBackendEncode b number park (.probe p) a r)=
      some (toomFixedReturnEncode b number park (.depth true p) a r) := rfl

private def toomReturnPhysicalLane {k : Nat} (r : FlatResumeRails k)
    (act : FlatResumeLane k → Option (Bool × ContinuationBitMove)) (j : FlatResumeLane k) : ContinuationBitTape :=
  match act j with
  | none => flatResumeRail r j
  | some (write,move) => continuationBitStep (flatResumeRail r j) write move

private def toomReturnPhysicalRails {k : Nat} (r : FlatResumeRails k)
    (act : FlatResumeLane k → Option (Bool × ContinuationBitMove)) : FlatResumeRails k :=
  ⟨fun i v => toomReturnPhysicalLane r act (.inl (i,v)),fun i => toomReturnPhysicalLane r act (.inr (.inl i)),
    fun i => toomReturnPhysicalLane r act (.inr (.inr i))⟩

private theorem toomFixedReturnLane_eq {k : Nat} (r : FlatResumeRails k)
    (op : FlatResumeLane k → Option (Bool × ContinuationBitMove)) (j : FlatResumeLane k) :
    toomFixedScheduleApply (toomStandardBitTape (flatResumeRail r j)) (op j)=
      toomStandardBitTape (flatResumeRail (toomReturnPhysicalRails r op) j) := by
  have E : flatResumeRail (toomReturnPhysicalRails r op) j=toomReturnPhysicalLane r op j := by
    rcases j with ⟨_,_⟩|(_|_) <;> rfl
  rw [E,toomReturnPhysicalLane]
  cases h : op j with
  | none => rfl
  | some q => exact toomStandardBitInstruction_eq _ q.1 q.2

/-- The shared row/application diagram: current-bit dictionaries
do not inspect a tape half to select their row. The original zipper
effect is realized on each numbered standard tape, including
literal unselected-tape preservation. -/
private theorem toomFixedMappedRow_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : FlatResumeControl k) (r : FlatResumeRails k)
    (op : FlatResumeLane k → Option (Bool × ContinuationBitMove)) :
    toomFixedApplyRow number (toomFixedScheduleEncode b number park p r).tapes
        (fun j => (toomFixedScheduleRole b j).bind op)=
      (toomFixedScheduleEncode b number park p (toomReturnPhysicalRails r op)).tapes := by
  funext i
  cases Q : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases E : b.role j with
    | none => simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,
        toomFixedScheduleRole,toomFixedScheduleLane,E,Option.map_none,Option.bind_none,toomFixedScheduleApply]
    | some a =>
      simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,
        toomFixedScheduleRole,toomFixedScheduleLane,E,Option.map_some,Option.bind_some]
      exact toomFixedReturnLane_eq r op (.inl (a,v))
  | inr j =>
    simp only [toomFixedApplyRow,toomFixedScheduleEncode,Q,
      toomFixedScheduleRole,toomFixedScheduleLane,Option.bind_some]
    exact toomFixedReturnLane_eq r op (.inr j)

private theorem toomFixedReturnTick_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedReturnControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let g := toomFixedReturnRow a (flatResumeRead r) p
    toomFixedReturnTick b number (toomFixedReturnEncode b number park p a r)=
      (toomFixedReturnEncode b number park g.next g.layout (toomReturnPhysicalRails r g.instruction),[]) := by
  intro g
  unfold toomFixedReturnTick
  change (let read := fun j => ((toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes
      (number.symm (toomFixedScheduleWire b j))).head
    let g := toomFixedReturnRow a read p
    ((⟨g.next,g.layout,toomFixedApplyRow number _ (fun j =>
      (toomFixedScheduleRole b j).bind g.instruction)⟩ : ToomFixedReturnState k n),[]))=_
  rw [toomFixedScheduleReadEncode]
  change ((⟨g.next,g.layout,_⟩ : ToomFixedReturnState k n),[]) =
    ((⟨g.next,g.layout,_⟩ : ToomFixedReturnState k n),[])
  congr 2
  exact toomFixedMappedRow_eq b number park (.readback a .interpolate) r g.instruction

private theorem toomReturnPhysicalResumeRails {k : Nat} (r : FlatResumeRails k) (g : FlatResumePortPlan k) :
    toomReturnPhysicalRails r (flatResumePortInstruction g (flatResumeRead r))=flatResumeApply r g := rfl

local syntax "fixed_pop_origin " ident : term
macro_rules
  | `(fixed_pop_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedReciprocalBatchToomTrial 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private abbrev toomFixedWordFrame (k : Nat) := ToomBaseSixPopFrame k

private def toomFixedPopDone {k : Nat} (s : toomFixedWordFrame k) : Bool :=
  match s.phase with | .main (.popped _) => true | _ => false

private def toomFixedPopEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (s : toomFixedWordFrame k) : ToomFixedReturnState k n :=
  toomFixedReturnEncode b number park (.pop s.phase) a ⟨s.bank,s.stack,d⟩

private def toomFixedResumeEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : ToomBaseSixResume k) : ToomFixedReturnState k n :=
  let r := flatResumeView (.resume s)
  let a := (fixed_pop_origin frameResumeLayout) r.1
  toomFixedReturnEncode b number park (.resume r.1) a r.2

private theorem toomFixedPopHeadMove {k : Nat} (a : ToomRoleLayout k) (d : Unit → ContinuationBitTape)
    (s : toomFixedWordFrame k) (N : toomFixedPopDone s=false) :
    let r : FlatResumeRails k := ⟨s.bank,s.stack,d⟩
    let g := toomFixedReturnRow a (flatResumeRead r) (.pop s.phase)
    let t := (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a) s).1
    g.next=.pop t.phase ∧ g.layout=a ∧
      toomReturnPhysicalRails r g.instruction=⟨t.bank,t.stack,d⟩ := by
  intro r g t
  let v := wordFrameBitControl (toomContinuationCodec k) (toomFrameBitSelect a) s.phase
    (fun j i => (s.bank j i).current) (fun j => (s.stack j).current)
  have E : g=⟨.pop v.phase,a,flatResumePortInstruction ((fixed_pop_origin frameHeadPorts) a v)
      (flatResumeRead r)⟩ := by
    rcases s with ⟨p,bank,z⟩
    cases p with
    | main p => cases p <;> first | contradiction | rfl
    | _ => rfl
  have S : flatResumeApply r ((fixed_pop_origin frameHeadPorts) a v)=⟨t.bank,t.stack,d⟩ :=
    toomFrameHeadPorts_eq a d s
  rw [E,toomReturnPhysicalResumeRails,S]
  exact ⟨rfl,rfl,rfl⟩

private theorem toomFixedPopHeadStep {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (s : toomFixedWordFrame k) (N : toomFixedPopDone s=false) :
    toomFixedReturnTick b number (toomFixedPopEncode b number park a d s)=
      (toomFixedPopEncode b number park a d (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a) s).1,[]) := by
  have ⟨P,L,R⟩ := toomFixedPopHeadMove a d s N
  unfold toomFixedPopEncode
  rw [toomFixedReturnTick_eq,P,L,R]

private theorem toomFixedPopHeadAdopt {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (s : toomFixedWordFrame k) (Y : toomFixedPopDone s=true) :
    toomFixedReturnTick b number (toomFixedPopEncode b number park a d s)=
      (toomFixedResumeEncode b number park (.readTag d s),[]) := by
  rcases s with ⟨p,bank,z⟩
  cases p with
  | main p =>
    cases p <;> try contradiction
    simp only [toomFixedPopEncode,toomFixedReturnTick_eq]
    rfl
  | _ => contradiction

/-- The caller's actual tagged frame is scanned/restored on the
existing standard tapes. The extra charged gate moves the popped
header to the old decoder, without moving any tape. -/
theorem toomFixedPopFrameRun {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) {s t : toomFixedWordFrame k} {m : Nat}
    (Run : execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a)) m s=(t,[]))
    (End : toomFixedPopDone t=true) :
    ChargedSegment (toomFixedReturnTick b number) (toomFixedPopEncode b number park a d s)
      (toomFixedResumeEncode b number park (.readTag d t)) [] (m+1) :=
  toomChargedRoute _ _ toomFixedPopDone (toomFixedPopEncode b number park a d)
    (fun f => toomFixedResumeEncode b number park (.readTag d f))
    (by intro u D; rcases u with ⟨p,_,_⟩; cases p with
        | main p => cases p <;> first | contradiction | rfl
        | _ => contradiction)
    (toomFixedPopHeadStep b number park a d)
    (toomFixedPopHeadAdopt b number park a d)
    Run End

private theorem toomFixedReturnTagStep {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : ToomBaseSixResume k) (N : toomFixedReturnResumeActive (flatResumeView (.resume s)).1=true) :
    toomFixedReturnTick b number (toomFixedResumeEncode b number park s)=
      (toomFixedResumeEncode b number park (toomBaseSixResumeTick s).1,(toomBaseSixResumeTick s).2) := by
  unfold toomFixedResumeEncode
  rw [toomFixedReturnTick_eq]
  cases s with
  | readTag d f =>
    rcases f with ⟨p,bank,z⟩
    cases p with
    | main p => cases p <;> rfl
    | _ => rfl
  | attach i s => rfl
  | choose i s => contradiction

theorem toomFixedReturnTagRun {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (d : Unit → ContinuationBitTape) (f : toomFixedWordFrame k)
    {i : ToomStackTag k} {parent : ToomBaseSixParentBoard k} {tag : ToomRoleTag k}
    (F : f.phase=.main (.popped tag))
    (E : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose i parent,[])) :
    execute (toomFixedReturnTick b number) 2 (toomFixedResumeEncode b number park (.readTag d f))=
      (toomFixedResumeEncode b number park (.choose i parent),[]) := by
  have A := toomFixedReturnTagStep b number park (.readTag d f) rfl
  have B : (toomBaseSixResumeTick (.readTag d f)).1=.attach tag.site ⟨tag.parent,f.bank,f.stack,d⟩ := by
    simp only [toomBaseSixResumeTick,F]
  have C := toomFixedReturnTagStep b number park (toomBaseSixResumeTick (.readTag d f)).1 (by rw [B]; rfl)
  have D := congrArg Prod.fst E
  have T := congrArg Prod.snd E
  simp only [execute.eq_2,execute.eq_1] at D T
  simp only [execute.eq_2,execute.eq_1,A,C,D,T]

private def toomFixedDepthDone (s : ContinuationBitState Unit Unit) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private def toomFixedDepthEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (nonleaf : Bool) (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (s : ContinuationBitState Unit Unit) :
    ToomFixedReturnState k n :=
  toomFixedReturnEncode b number park (.depth nonleaf s.phase) a ⟨bank,z,s.tracks⟩

private theorem toomFixedDepthStep {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (nonleaf : Bool) (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (s : ContinuationBitState Unit Unit)
    (N : toomFixedDepthDone s=false) :
    let t := continuationBitTick toomDepthBitCodec (fun _ => true) s
    toomFixedReturnTick b number (toomFixedDepthEncode b number park nonleaf a bank z s)=
      (toomFixedDepthEncode b number park nonleaf a bank z t.1,t.2) := by
  intro t
  unfold toomFixedDepthEncode
  rw [toomFixedReturnTick_eq]
  rcases s with ⟨p,d⟩
  cases p <;> try rfl
  case inspect =>
    cases O : (d ()).current <;>
      simp only [toomFixedReturnRow,flatResumeRead,flatResumeRail,
        toomBaseReturnHeadPlan,toomFixedReturnControlOf,continuationBitTick,continuationBitControl,toomDepthBitCodec,
        O,Bool.false_eq_true,ite_true,ite_false,toomReturnPhysicalRails,toomReturnPhysicalLane,t]
  case popped _ => contradiction

private theorem toomFixedDepthAdopt {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (nonleaf : Bool) (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (s : ContinuationBitState Unit Unit)
    (Y : toomFixedDepthDone s=true) :
    toomFixedReturnTick b number (toomFixedDepthEncode b number park nonleaf a bank z s)=
      (toomFixedPopEncode b number park a s.tracks ⟨.main (.popChoose (Fin.last _)),bank,z⟩,[]) := by
  rcases s with ⟨p,d⟩
  cases p <;> try contradiction
  rename_i x
  cases x
  unfold toomFixedDepthEncode toomFixedPopEncode
  rw [toomFixedReturnTick_eq]
  rfl

/-- Two original unary ticks and one real admission tick. A true
marker is erased in place before the tagged scanner is entered. -/
theorem toomFixedReturnDepthRun {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (nonleaf : Bool) (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) {d₀ d : Unit → ContinuationBitTape}
    (Run : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
      ⟨.probe,d₀⟩=(⟨.popped (),d⟩,[])) :
    ChargedSegment (toomFixedReturnTick b number)
      (toomFixedDepthEncode b number park nonleaf a bank z ⟨.probe,d₀⟩)
      (toomFixedPopEncode b number park a d ⟨.main (.popChoose (Fin.last _)),bank,z⟩) [] 3 :=
  toomChargedRoute _ _ toomFixedDepthDone (toomFixedDepthEncode b number park nonleaf a bank z)
    (fun s => toomFixedPopEncode b number park a s.tracks ⟨.main (.popChoose (Fin.last _)),bank,z⟩)
    (by intro s Y; rcases s with ⟨p,_⟩; cases p <;> first | contradiction | rfl)
    (toomFixedDepthStep b number park nonleaf a bank z)
    (toomFixedDepthAdopt b number park nonleaf a bank z)
    Run rfl

/-- A genuinely blank depth probe returns to the original blank
frontier in two ticks and cannot enter the tagged frame scanner.
No ordinary or archived bit receives a write or move. -/
theorem toomFixedReturnBlankDepth {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (nonleaf : Bool) (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (Empty : ContinuationBitView toomDepthBitCodec d []) :
    ∃ t, execute (toomFixedReturnTick b number) 2
      (toomFixedDepthEncode b number park nonleaf a bank z ⟨.probe,d⟩)=
      (toomFixedDepthEncode b number park nonleaf a bank z ⟨.retained none,t⟩,[]) ∧
      ContinuationBitView toomDepthBitCodec t [] := by
  let f := continuationBitTick toomDepthBitCodec (fun _ => true)
  let s : ContinuationBitState Unit Unit := ⟨.probe,d⟩
  obtain ⟨t,E,V⟩ := continuationBit_empty toomDepthBitCodec (fun _ => true) d Empty
  have A := toomFixedDepthStep b number park nonleaf a bank z s rfl
  have B := toomFixedDepthStep b number park nonleaf a bank z (f s).1 rfl
  change execute f 2 s=(⟨.retained none,t⟩,[]) at E
  change toomFixedReturnTick b number (toomFixedDepthEncode b number park nonleaf a bank z s)=
    (toomFixedDepthEncode b number park nonleaf a bank z (f s).1,(f s).2) at A
  change toomFixedReturnTick b number (toomFixedDepthEncode b number park nonleaf a bank z (f s).1)=
    (toomFixedDepthEncode b number park nonleaf a bank z (f (f s).1).1,(f (f s).1).2) at B
  have D := congrArg Prod.fst E
  have T := congrArg Prod.snd E
  simp only [execute.eq_2,execute.eq_1] at D T
  refine ⟨t,?_,V⟩
  change execute (toomFixedReturnTick b number) 2 (toomFixedDepthEncode b number park nonleaf a bank z s)=_
  simp only [execute.eq_2,execute.eq_1,A,B,D,T]

/-- Transfer the authentic mounted saved-parent receipt, including
the two original decoded tag/attach gates. No part of the child or
the caller is mounted again. A nonleaf handoff uses exactly the
same tagged scanner as a leaf handoff. -/
theorem toomFixedSavedParentReturn {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair) (nonleaf : Bool)
    {a : ToomRoleLayout k} {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {marks : List Unit} {done : ToomBaseSixState k} {raw : Fin 3 → WordHead}
    {d : Unit → ContinuationBitTape} {scan : ToomBaseSixPopFrame k} {parent : ToomBaseSixParentBoard k}
    (P : ToomBaseSixSavedParentReceipt a i p z marks done raw d scan parent) :
    ChargedSegment (toomFixedReturnTick b number)
      (toomFixedDepthEncode b number park nonleaf done.layout done.bank done.stack ⟨.probe,done.depth⟩)
      (toomFixedResumeEncode b number park (.choose (nextStackSite i) parent)) []
      (toomBaseSixParentPhysicalBudget a i p+1) := by
  have A := toomFixedReturnDepthRun b number park nonleaf done.layout done.bank done.stack P.depthRun
  have B : toomFixedPopDone scan=true := by simp only [toomFixedPopDone,P.tag]
  have C := toomFixedPopFrameRun b number park done.layout d P.scanRun B
  have D : ChargedSegment (toomFixedReturnTick b number) (toomFixedResumeEncode b number park (.readTag d scan))
      (toomFixedResumeEncode b number park (.choose (nextStackSite i) parent)) [] 2 :=
    ⟨2,le_rfl,toomFixedReturnTagRun b number park d scan P.tag P.resume⟩
  have Q : (toomBaseSixPopInput a i p z).phase=.popChoose (Fin.last _) := rfl
  rw [Q] at C
  obtain ⟨m,M,E⟩ := (A.join C).join D
  have Bound (n M cap : Nat) (X : n≤3+(M+1)+2) (Y : 2+1+M+2≤cap) : n≤cap+1 := by omega
  exact ⟨m,Bound _ _ _ M P.physicalBound,by simpa only [List.nil_append] using E⟩

local syntax "fixed_pop_unfold " ident : tactic
macro_rules
  | `(tactic| fixed_pop_unfold $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedReciprocalBatchToomTrial 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `(tactic| unfold $(Lean.mkIdent name):ident)

private theorem toomFixedReturnFrameRails {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (park : Lane → BaseBitPair) (phase : ToomAmbientRootPhase k) (a : ToomRoleLayout k)
    (r : FlatResumeRails k) :
    (fixed_pop_origin toomAmbientFrameHeadRails) b (toomFixedBackendMounted b park phase a r)=r := by
  let s := toomFixedBackendMounted b park phase a r
  change FlatResumeRails.mk (fun i => s.bank (b.wire i)) r.frame r.depth=r
  have B : (fun i => s.bank (b.wire i))=r.ordinary := by
    funext j
    change (match b.role (b.wire j) with
      | some i => r.ordinary i
      | none => park (b.wire j))=_
    rw [b.selected]
  rw [B]

private theorem toomFixedReturnFrameInstall {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (park : Lane → BaseBitPair) (phase : ToomAmbientRootPhase k) (a : ToomRoleLayout k)
    (r : FlatResumeRails k) (g : ToomAmbientFrameHeadPlan k) :
    (fixed_pop_origin toomAmbientFrameHeadInstall) b (toomFixedBackendMounted b park phase a r) g=
      toomFixedBackendMounted b park g.phase g.layout (flatResumeApply r g.ports) := by
  fixed_pop_unfold toomAmbientFrameHeadInstall
  rw [toomFixedReturnFrameRails]
  change ((⟨g.phase,g.layout,fun j => match b.role j with
      | some i => (flatResumeApply r g.ports).ordinary i
      | none => (toomFixedBackendMounted b park phase a r).bank j,
      (flatResumeApply r g.ports).frame,(flatResumeApply r g.ports).depth⟩ : ToomAmbientRootState k Lane))=_
  unfold toomFixedBackendMounted
  congr 1
  funext j
  cases W : b.role j
  · simp only [W]
  · rfl

private def toomFixedReturnIsActive {k : Nat} : ToomFixedReturnControl k → Bool
  | .depth _ _ | .pop _ => true
  | .resume p => toomFixedReturnResumeActive p

private theorem toomFixedReturnOriginDepthPlan {k : Nat} (nonleaf read : Bool) (p : ContinuationBitPhase Unit) :
    let g : ToomAmbientRootPhase k × _ := toomBaseReturnHeadPlan read p
    toomFixedReturnControlOrigin (toomFixedReturnControlOf nonleaf g.1)=
      (if nonleaf then match g.1 with | .baseDepth q => .egress (.probe q) | q => q else g.1) := by
  cases nonleaf <;> cases p <;> try rfl
  · cases read <;> rfl
  · cases read <;> rfl

/-- On every live unary, pop, decoded-header or attach phase, one
standard row is paired with exactly the original ambient tick.
The final chooser is only the handoff, not another scheduled child. -/
theorem toomFixedReturnOriginalTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomFixedReturnControl k) (On : toomFixedReturnIsActive p=true) :
    let s := toomFixedBackendMounted b park (toomFixedReturnControlOrigin p) a r
    let g := toomFixedReturnRow a (flatResumeRead r) p
    ∃ out, toomFullAmbientTick hk H b s=
        (toomFixedBackendMounted b park (toomFixedReturnControlOrigin g.next) g.layout out,[]) ∧
      toomFixedReturnTick b number (toomFixedReturnEncode b number park p a r)=
        (toomFixedReturnEncode b number park g.next g.layout out,[]) := by
  intro s g
  refine ⟨toomReturnPhysicalRails r g.instruction,?_,toomFixedReturnTick_eq b number park p a r⟩
  cases p with
  | depth nl q =>
    let h : ToomAmbientRootPhase k × _ := toomBaseReturnHeadPlan (r.depth ()).current q
    have Plan := toomFixedReturnOriginDepthPlan (k:=k) nl (r.depth ()).current q
    have G : g=⟨toomFixedReturnControlOf nl h.1,a,fun | .inr (.inr _) => h.2 | _ => none⟩ := rfl
    have d : (s.depth ()).current=(r.depth ()).current := rfl
    have S : s=⟨toomFixedReturnControlOrigin (.depth nl q),a,s.bank,r.frame,r.depth⟩ := rfl
    change toomFullAmbientTick hk H b s=_
    rw [G,Plan]
    cases nl with
    | false =>
      change toomFullAmbientTick hk H b ⟨.baseDepth q,a,s.bank,r.frame,r.depth⟩=_
      rw [← toomBaseReturnHeadTick_eq hk H b a s.bank r.frame r.depth q]
      change (fixed_pop_origin toomBaseReturnHeadTick) s q=_
      change _=(toomFixedBackendMounted b park h.1 a _,[])
      fixed_pop_unfold toomBaseReturnHeadTick
      change (({s with phase:=h.1,depth:=(match h.2 with
        | none => r.depth
        | some (write,motion) => fun i => continuationBitStep (r.depth i) write motion)} :
        ToomAmbientRootState k Lane),[]) = _
      cases D : h.2 <;> rfl
    | true =>
      change toomFullAmbientTick hk H b ⟨.egress (.probe q),a,s.bank,r.frame,r.depth⟩=_
      rw [← toomNonleafDepthHeadTick_eq hk H b a s.bank r.frame r.depth q]
      change (fixed_pop_origin toomNonleafDepthHeadTick) s q=_
      fixed_pop_unfold toomNonleafDepthHeadTick
      fixed_pop_unfold toomBaseReturnHeadTick
      change (fixed_pop_origin nonleafDepthPhase)
        (({s with phase:=h.1,depth:=(match h.2 with
          | none => r.depth
          | some (write,motion) => fun i => continuationBitStep (r.depth i) write motion)} :
          ToomAmbientRootState k Lane),[]) = _
      fixed_pop_unfold nonleafDepthPhase
      cases Phase : h.1 <;> cases D : h.2 <;> rfl
  | pop p =>
    let h := toomAmbientFrameHeadPlan a (flatResumeRead r) p
    have Q : toomFixedReturnControlOrigin (toomFixedReturnControlOf false h.phase)=h.phase := by
      cases p with
      | main p => cases p <;> rfl
      | _ => rfl
    change toomFullAmbientTick hk H b ⟨.basePop p,a,s.bank,r.frame,r.depth⟩=_
    rw [← toomAmbientPopHeadTick_eq hk H b a s.bank r.frame r.depth p]
    change (fixed_pop_origin toomAmbientPopHeadTick) b s p=
      (toomFixedBackendMounted b park (toomFixedReturnControlOrigin (toomFixedReturnControlOf false h.phase))
        h.layout (toomReturnPhysicalRails r (flatResumePortInstruction h.ports (flatResumeRead r))),[])
    rw [Q,toomReturnPhysicalResumeRails]
    fixed_pop_unfold toomAmbientPopHeadTick
    rw [toomFixedReturnFrameRails]
    exact congrArg (fun u => (u,[])) (toomFixedReturnFrameInstall b park (.basePop p) a r h)
  | resume p =>
    have V : (∃ f, p=.readTag f) ∨ (∃ i l, p=.attach i l) := by
      cases p <;> first | contradiction | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,_,rfl⟩
    let h := flatResumePlan (flatResumeRead r) p
    let j : ToomAmbientFrameHeadPlan k := ⟨.child h.next,(fixed_pop_origin frameResumeLayout) h.next,h⟩
    have G : g=⟨.resume h.next,j.layout,flatResumePortInstruction h (flatResumeRead r)⟩ := by
      rcases V with (⟨f,rfl⟩|⟨i,l,rfl⟩)
      · cases f with
        | main q => cases q <;> rfl
        | _ => rfl
      · rfl
    change toomFullAmbientTick hk H b ⟨.child p,a,s.bank,r.frame,r.depth⟩=_
    rw [← toomAmbientRestoredTagHeadTick_eq hk H b a s.bank r.frame r.depth p V,G,toomReturnPhysicalResumeRails]
    change toomAmbientChildScheduleHeadTick b s p=(toomFixedBackendMounted b park j.phase j.layout (flatResumeApply r h),[])
    unfold toomAmbientChildScheduleHeadTick
    rw [toomFixedReturnFrameRails]
    exact congrArg (fun u => (u,[])) (toomFixedReturnFrameInstall b park (.child p) a r j)

/-- After a real nonleaf depth pop, the composed interface spends
exactly the existing stationary admission tick. In particular
the other archived columns are not reset or rescanned. -/
theorem toomFixedBackendPoppedAdmit {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    (toomFixedBackendReturnPort (toomFixedBackendEncode b number park (.probe (.popped ())) a r)).map
      (toomFixedReturnTick b number)=
        some (toomFixedReturnEncode b number park (.pop (.main (.popChoose (Fin.last _)))) a r,[]) := by
  rw [toomFixedBackendReturnPort_eq]
  exact congrArg some (toomFixedDepthAdopt b number park true a r.ordinary r.frame ⟨.popped (),r.depth⟩ rfl)

/-- The restored chooser hands back the exact same standard tapes
to its original sibling scheduler. This is a control projection,
not an additional move and not execution of that sibling. -/
def toomFixedReturnSchedulerPort {k n : Nat} (s : ToomFixedReturnState k n) :
    Option (ToomFixedScheduleState k n) :=
  match s.phase with
  | .resume (.choose c a) => some ⟨.choose c a,s.tapes⟩
  | _ => none

theorem toomFixedReturnSchedulerPort_eq {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (i : ToomStackTag k) (parent : ToomBaseSixParentBoard k) :
    toomFixedReturnSchedulerPort (toomFixedResumeEncode b number park (.choose i parent))=
      some (toomFixedScheduleDispatch b number park (.resume (.choose i parent))) := rfl

/-- The original front-control slice. The two terminal constructors
are handoffs, not extra execution of a base leaf or of the first
signed site. Widths and all physical ruler cells live on the tapes. -/
inductive ToomFixedFrontControl (k : Nat) where
  | enter
  | cutoff (p : FlatCutoffBitPhase (toomRecursiveCutoff k))
  | childIssued (l : ToomRoleLayout k) (base : Bool)
  | left (p : FlatRawLeftPhase k)
  | tail (p : FlatRawTailPhase)
  | fan
  | fanRun (p : FlatFanIngressPhase) (q : ToomFanPhase (toomRawBurst k))
  | operand (p : FlatOperandBitPhase)
  | base
  | first

private def toomFixedFrontOrigin {k : Nat} (hk : 0<k) : ToomFixedFrontControl k → ToomAmbientRootPhase k
  | .enter => .enter
  | .cutoff p => .cutoff p
  | .childIssued l q => .child (.cutoff l (.issued q))
  | .left p => .left p
  | .tail p => .tail p
  | .fan => .fan
  | .fanRun p q => .fanRun p q
  | .operand p => .operand p
  | .base => .base
  | .first => .leftSites ⟨0,hk⟩ (.site 0) .site

private def toomFixedFrontOf {k : Nat} : ToomAmbientRootPhase k → ToomFixedFrontControl k
  | .enter => .enter
  | .cutoff p => .cutoff p
  | .child (.cutoff l (.issued q)) => .childIssued l q
  | .left p => .left p
  | .tail p => .tail p
  | .fan => .fan
  | .fanRun p q => .fanRun p q
  | .operand p => .operand p
  | .leftSites _ _ _ => .first
  | _ => .base

def toomFixedFrontActive {k : Nat} : ToomAmbientRootPhase k → Bool
  | .enter | .cutoff _ | .child (.cutoff _ (.issued _)) | .left _ | .tail _
  | .fan | .fanRun _ _ | .operand _ => true
  | _ => false

private theorem toomFixedFrontActiveOrigin {k : Nat} (hk : 0<k) (p : ToomAmbientRootPhase k)
    (V : toomFixedFrontActive p=true) : toomFixedFrontOrigin hk (toomFixedFrontOf p)=p := by
  cases p <;> try rfl
  case child p =>
    cases p <;> try contradiction
    case cutoff l p => cases p <;> first | contradiction | rfl
  all_goals have F : false=true := V; contradiction

private abbrev ToomFixedFrontCode (k : Nat) :=
  Fin 4 ⊕ (FlatCutoffBitPhase (toomRecursiveCutoff k) ⊕ ((ToomRoleLayout k × Bool) ⊕
    (FlatRawLeftPhase k ⊕ (FlatRawTailPhase ⊕
      ((FlatFanIngressPhase × ToomFanPhase (toomRawBurst k)) ⊕ FlatOperandBitPhase)))))

private def toomFixedFrontCode {k : Nat} : ToomFixedFrontControl k → ToomFixedFrontCode k
  | .enter => .inl 0
  | .fan => .inl 1
  | .base => .inl 2
  | .first => .inl 3
  | .cutoff p => .inr (.inl p)
  | .childIssued l p => .inr (.inr (.inl (l,p)))
  | .left p => .inr (.inr (.inr (.inl p)))
  | .tail p => .inr (.inr (.inr (.inr (.inl p))))
  | .fanRun p q => .inr (.inr (.inr (.inr (.inr (.inl (p,q))))))
  | .operand p => .inr (.inr (.inr (.inr (.inr (.inr p)))))

private def toomFixedFrontDecode {k : Nat} : ToomFixedFrontCode k → ToomFixedFrontControl k
  | .inl i => match i.val with | 0 => .enter | 1 => .fan | 2 => .base | _ => .first
  | .inr (.inl p) => .cutoff p
  | .inr (.inr (.inl (l,p))) => .childIssued l p
  | .inr (.inr (.inr (.inl p))) => .left p
  | .inr (.inr (.inr (.inr (.inl p)))) => .tail p
  | .inr (.inr (.inr (.inr (.inr (.inl (p,q)))))) => .fanRun p q
  | .inr (.inr (.inr (.inr (.inr (.inr p))))) => .operand p

/-- At fixed arity, the original cutoff count, residue of the left
scan, fan burst, and operand controls are all finite, even though
the actual source and each emitted ruler may have arbitrary length. -/
theorem toomFixedFrontReadFinite (k n : Nat) :
    Finite (ToomFixedFrontControl k × ToomRoleLayout k × (Fin n → Bool)) := by
  let a := Equiv.refl (ToomGlobalRole k)
  let C : Finite (FlatCutoffBitPhase (toomRecursiveCutoff k)) :=
    @Finite.of_injective _ _ (flatCutoffBitControl_finite k (toomRecursiveCutoff k))
      (fun p => (a,p,fun _ _ => false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  let L : Finite (FlatRawLeftPhase k) :=
    @Finite.of_injective _ _ (flatRawLeftControl_finite k)
      (fun p => (a,p,false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  let T : Finite FlatRawTailPhase :=
    @Finite.of_injective _ _ (flatRawTailControl_finite k)
      (fun p => (a,p,fun _ => false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  let F : Finite (FlatFanIngressPhase × ToomFanPhase (toomRawBurst k)) :=
    @Finite.of_injective _ _ (flatFanIngressControl_finite k)
      (fun q => (a,q.2,q.1,fun _ => false))
      (fun _ _ E => Prod.ext (congrArg (fun x => x.2.2.1) E) (congrArg (fun x => x.2.1) E))
  let O : Finite FlatOperandBitPhase :=
    @Finite.of_injective _ _ (flatOperandBitControl_finite k)
      (fun p => (a,p,fun _ => false,false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  let Code : Fintype (ToomFixedFrontCode k) := by
    letI : Fintype (ToomRoleLayout k) := Fintype.ofFinite _
    letI : Fintype (FlatCutoffBitPhase (toomRecursiveCutoff k)) := @Fintype.ofFinite _ C
    letI : Fintype (FlatRawLeftPhase k) := @Fintype.ofFinite _ L
    letI : Fintype FlatRawTailPhase := @Fintype.ofFinite _ T
    letI : Fintype (FlatFanIngressPhase × ToomFanPhase (toomRawBurst k)) := @Fintype.ofFinite _ F
    letI : Fintype FlatOperandBitPhase := @Fintype.ofFinite _ O
    unfold ToomFixedFrontCode
    infer_instance
  have : Finite (ToomFixedFrontControl k) := @Finite.of_injective _ _ (@Finite.of_fintype _ Code)
    toomFixedFrontCode ((show Function.LeftInverse toomFixedFrontDecode toomFixedFrontCode from
      fun p => by cases p <;> rfl).injective)
  infer_instance

structure ToomFixedFrontState (k n : Nat) where
  phase : ToomFixedFrontControl k
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

private def toomFixedFrontInstruction {k : Nat} (g : ToomFrontHeadPlan k) (read : FlatResumeLane k → Bool) :
    FlatResumeLane k → Option (Bool × ContinuationBitMove)
  | .inl (j,v) => reciprocalHighHeadInstruction (g.move j) (fun u => read (.inl (j,u))) v
  | _ => none

/-- One step of the real front plan on the already-numbered tape
bank. Outside the front the component is stopped; it does not
run any ambient fallback or uncompiled arithmetic. -/
def toomFixedFrontTick {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedFrontState k n) :
    ToomFixedFrontState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  match toomFrontHeadPlan hk s.layout (fun j v => read (.inl (j,v))) (toomFixedFrontOrigin hk s.phase) with
  | none => (s,[])
  | some g =>
    (⟨toomFixedFrontOf g.phase,s.layout,toomFixedApplyRow number s.tapes
      (fun i => (toomFixedScheduleRole b i).bind (toomFixedFrontInstruction g read))⟩,[])

private def toomFixedFrontEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedFrontControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedFrontState k n :=
  ⟨p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

/-- Proof-side observation of the original bank and carriers. -/
def toomFixedFrontAmbient {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomAmbientRootState k Lane) :
    ToomFixedFrontState k n :=
  toomFixedFrontEncode b number s.bank (toomFixedFrontOf s.phase) s.layout
    ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩

private def toomFrontRowRails {k : Nat} (r : FlatResumeRails k) (g : ToomFrontHeadPlan k) : FlatResumeRails k :=
  ⟨fun j => reciprocalHighHeadApply (g.move j) (r.ordinary j),r.frame,r.depth⟩

private theorem toomFixedFrontTickPlan {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedFrontControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k) (g : ToomFrontHeadPlan k)
    (P : toomFrontHeadPlan hk a (fun j v => (r.ordinary j v).current) (toomFixedFrontOrigin hk p)=some g) :
    toomFixedFrontTick hk b number (toomFixedFrontEncode b number park p a r)=
      (toomFixedFrontEncode b number park (toomFixedFrontOf g.phase) a (toomFrontRowRails r g),[]) := by
  have Read : (fun j => ((toomFixedFrontEncode b number park p a r).tapes
      (number.symm (toomFixedScheduleWire b j))).head)=flatResumeRead r :=
    toomFixedScheduleReadEncode b number park (.readback a .interpolate) r
  have P' : toomFrontHeadPlan hk (toomFixedFrontEncode b number park p a r).layout
      (fun j v => flatResumeRead r (.inl (j,v)))
      (toomFixedFrontOrigin hk (toomFixedFrontEncode b number park p a r).phase)=some g := P
  unfold toomFixedFrontTick
  rw [Read]
  simp only [P']
  change ((⟨toomFixedFrontOf g.phase,a,_⟩ : ToomFixedFrontState k n),[]) =
    ((⟨toomFixedFrontOf g.phase,a,_⟩ : ToomFixedFrontState k n),[])
  congr 2
  exact toomFixedMappedRow_eq b number park (.readback a .interpolate) r
    (toomFixedFrontInstruction g (flatResumeRead r))

private theorem toomFixedFrontPlanActive {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) (p : ToomAmbientRootPhase k) (V : toomFixedFrontActive p=true) :
    ∃ g, toomFrontHeadPlan hk a rd p=some g := by
  cases p <;> try contradiction
  case enter => exact ⟨{phase:=.cutoff (.scan ⟨0,by omega⟩)},rfl⟩
  case fan => exact ⟨{phase:=.fanRun .run .scan},rfl⟩
  case cutoff p =>
    cases p <;> try exact ⟨_,rfl⟩
    case issued q => cases q <;> exact ⟨_,rfl⟩
  case left p => cases p <;> exact ⟨_,rfl⟩
  case tail p => cases p <;> exact ⟨_,rfl⟩
  case fanRun p q =>
    cases p <;> try exact ⟨_,rfl⟩
    case run => cases q <;> exact ⟨_,rfl⟩
  case operand p => cases p <;> exact ⟨_,rfl⟩
  case child p =>
    cases p <;> try contradiction
    case cutoff l p =>
      cases p <;> try contradiction
      case issued q => cases q <;> exact ⟨_,rfl⟩

local syntax "fixed_front_unfold " ident : tactic
macro_rules
  | `(tactic| fixed_front_unfold $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedReciprocalBatchToomTrial 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `(tactic| unfold $(Lean.mkIdent name):ident)

private theorem toomFixedFrontLocalPlan {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) (g : ToomFrontHeadPlan k)
    (P : toomFrontHeadPlan hk s.layout (fun i v => (s.bank i v).current) s.phase=some g) :
    toomRootEntryLocalTick hk s=({s with phase:=g.phase,bank:=fun j => reciprocalHighHeadApply (g.move j) (s.bank j)},[]) := by
  rw [← toomFrontHeadLocalTick_eq hk s]
  fixed_front_unfold toomFrontHeadLocalTick
  rw [P]
  rfl

private def toomFixedFrontLocal {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : ToomRootEntryLocal k) : ToomFixedFrontState k n :=
  toomFixedFrontEncode b number park (toomFixedFrontOf s.phase) s.layout ⟨s.bank,s.stack,s.depth⟩

private theorem toomFixedFrontLocalTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (s : ToomRootEntryLocal k) (V : toomFixedFrontActive s.phase=true) :
    toomFixedFrontTick hk b number (toomFixedFrontLocal b number park s)=
      (toomFixedFrontLocal b number park (toomRootEntryLocalTick hk s).1,(toomRootEntryLocalTick hk s).2) := by
  obtain ⟨g,P⟩ := toomFixedFrontPlanActive hk s.layout (fun i v => (s.bank i v).current) s.phase V
  have E := toomFixedFrontLocalPlan hk s g P
  change toomFixedFrontTick hk b number (toomFixedFrontEncode b number park (toomFixedFrontOf s.phase) s.layout
    ⟨s.bank,s.stack,s.depth⟩) = _
  rw [E,toomFixedFrontTickPlan hk b number park _ _ _ g (by rw [toomFixedFrontActiveOrigin hk _ V]; exact P)]
  rfl

private theorem toomFixedFrontInactiveKeeps {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (P : toomFixedFrontActive s.phase=false) :
    toomFixedFrontActive (toomRootEntryLocalTick hk s).1.phase=false := by
  rcases s with ⟨p,a,bank,z,d⟩
  cases p <;> (try first | contradiction | rfl)
  case child p =>
    cases p <;> try rfl
    case cutoff l q => cases q <;> first | contradiction | rfl

private theorem toomFixedFrontParkedCongr {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park out : Lane → BaseBitPair)
    (p : ToomFixedFrontControl k) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (P : ∀ j, b.role j=none → park j=out j) :
    toomFixedFrontEncode b number park p a r=toomFixedFrontEncode b number out p a r := by
  change (⟨p,a,_⟩ : ToomFixedFrontState k n) = ⟨p,a,_⟩
  congr 1
  funext i
  change toomStandardBitTape (toomFixedScheduleLane b r park (number i))=
    toomStandardBitTape (toomFixedScheduleLane b r out (number i))
  cases E : number i with
  | inl u =>
    obtain ⟨j,v⟩ := u
    cases D : b.role j with
    | none => simp only [toomFixedScheduleLane,toomFixedScheduleRole,D,Option.map_none,P j D]
    | some a => simp only [toomFixedScheduleLane,toomFixedScheduleRole,D,Option.map_some]
  | inr j => rfl

/-- The original measured front trace reaches a supported front
control without having left the front. By exact simulation each
of its old paid ticks is one numbered standard tape step. -/
theorem toomFixedFrontExecute_eq {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) {before out : ToomAmbientRootState k Lane} {m : Nat}
    (Run : execute (toomAmbientRootTick hk b) m before=(out,[]))
    (V : toomFixedFrontActive out.phase=true) :
    execute (toomFixedFrontTick hk b number) m (toomFixedFrontAmbient b number before)=
      (toomFixedFrontAmbient b number out,[]) := by
  let park := before.bank
  have Path := (toomAmbientRootSim hk b m before).symm
  rw [Run] at Path
  have Local (n : Nat) {s t : ToomRootEntryLocal k} (R : execute (toomRootEntryLocalTick hk) n s=(t,[]))
      (V : toomFixedFrontActive t.phase=true) :
      execute (toomFixedFrontTick hk b number) n (toomFixedFrontLocal b number park s)=
        (toomFixedFrontLocal b number park t,[]) := by
    induction n generalizing s with
    | zero => cases R; rfl
    | succ n ih =>
      have Dead (m : Nat) (s : ToomRootEntryLocal k) (X : toomFixedFrontActive s.phase=false) :
          toomFixedFrontActive (execute (toomRootEntryLocalTick hk) m s).1.phase=false := by
        induction m generalizing s with
        | zero => exact X
        | succ m ih => exact ih _ (toomFixedFrontInactiveKeeps hk s X)
      have A : toomFixedFrontActive s.phase=true := by
        cases X : toomFixedFrontActive s.phase with
        | true => rfl
        | false =>
          have G := Dead (n+1) s X
          rw [R,V] at G
          contradiction
      let u := toomRootEntryLocalTick hk s
      have X := congrArg Prod.snd R
      change u.2++(execute (toomRootEntryLocalTick hk) n u.1).2=[] at X
      obtain ⟨X₀,X₁⟩ := List.append_eq_nil_iff.mp X
      have Y := congrArg Prod.fst R
      change (execute (toomRootEntryLocalTick hk) n u.1).1=t at Y
      have I := ih (Prod.ext Y X₁)
      rw [execute.eq_2,toomFixedFrontLocalTick_eq hk b number park s A]
      change ((execute (toomFixedFrontTick hk b number) n (toomFixedFrontLocal b number park u.1)).1,
        u.2++(execute (toomFixedFrontTick hk b number) n (toomFixedFrontLocal b number park u.1)).2)=_
      simp only [I,X₀,List.nil_append]
  change execute (toomFixedFrontTick hk b number) m (toomFixedFrontLocal b number park (toomAmbientRootRead b before))=_
  rw [Local m Path V]
  have Park (j : Lane) (N : b.role j=none) : park j=out.bank j := by
    have X := toomAmbientRootOther hk b m before j (fun i E => by rw [E,b.selected i] at N; contradiction)
    rw [Run] at X
    exact X.symm
  exact congrArg (fun u => (u,[])) (toomFixedFrontParkedCongr b number park out.bank
    (toomFixedFrontOf out.phase) out.layout ⟨fun i => out.bank (b.wire i),out.stack,out.depth⟩ Park)

/-- At the original completed operand window, the paid gate moves
no numbered tape. The next live phase is the first signed site. -/
theorem toomFixedFrontFirstHandoff {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomAmbientRootState k Lane)
    (V : s.phase=.operand .site) :
    toomFixedFrontTick hk b number (toomFixedFrontAmbient b number s)=
      ({toomFixedFrontAmbient b number s with phase:=.first},[]) := by
  unfold toomFixedFrontAmbient
  rw [V]
  rw [toomFixedFrontTickPlan hk b number _ _ _ _ _ rfl]
  rfl

/-- The selected front row is exactly the original common ambient
tick, including the final stationary handoff into first signed sites.
This covers real input motion/writes and leaves both carriers and
every nonselected pair at the same physical cursor. -/
theorem toomFixedFrontCommonTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) (V : toomFixedFrontActive s.phase=true) :
    let t := toomFullAmbientTick hk H b s
    toomFixedFrontTick hk b number (toomFixedFrontAmbient b number s)=
      (toomFixedFrontAmbient b number t.1,t.2) := by
  intro t
  let r : FlatResumeRails k := ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩
  obtain ⟨g,P⟩ := toomFixedFrontPlanActive hk s.layout (fun i v => (r.ordinary i v).current) s.phase V
  let r' := toomFrontRowRails r g
  let out := toomFixedBackendMounted b s.bank g.phase s.layout r'
  have O : t=(out,[]) := by
    change toomFullAmbientTick hk H b s=_
    rw [← toomFrontHeadTick_eq hk H b s]
    fixed_front_unfold toomFrontHeadTick
    change (match toomFrontHeadPlan hk s.layout (fun i v => (r.ordinary i v).current) s.phase with
      | none => toomFullAmbientTick hk H b s
      | some q => (_,[])) = _
    rw [P]
    rfl
  change toomFixedFrontTick hk b number (toomFixedFrontEncode b number s.bank (toomFixedFrontOf s.phase) s.layout r)=_
  rw [O,toomFixedFrontTickPlan hk b number _ _ _ _ g (by rw [toomFixedFrontActiveOrigin hk _ V]; exact P)]
  have B : (fun i => out.bank (b.wire i))=r'.ordinary := by
    funext j
    change (match b.role (b.wire j) with
      | some i => r'.ordinary i
      | none => s.bank (b.wire j))=_
    rw [b.selected]
  change (toomFixedFrontEncode b number s.bank (toomFixedFrontOf g.phase) s.layout r',[])=
    (toomFixedFrontEncode b number out.bank (toomFixedFrontOf g.phase) s.layout
      ⟨fun i => out.bank (b.wire i),r'.frame,r'.depth⟩,[])
  rw [B]
  apply congrArg (fun u => (u,[]))
  apply toomFixedFrontParkedCongr
  intro j J
  change _=(match b.role j with
    | some i => r'.ordinary i
    | none => s.bank j)
  rw [J]

end PrimeFieldTapeLedger.ReducedAddTape
