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

private theorem toomFixedReturnOriginalRails {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomFixedReturnControl k) (On : toomFixedReturnIsActive p=true) :
    let s := toomFixedBackendMounted b park (toomFixedReturnControlOrigin p) a r
    let g := toomFixedReturnRow a (flatResumeRead r) p
    toomFullAmbientTick hk H b s=
      (toomFixedBackendMounted b park (toomFixedReturnControlOrigin g.next) g.layout (toomReturnPhysicalRails r g.instruction),[]) := by
  intro s g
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
  exact ⟨_, toomFixedReturnOriginalRails hk H b park a r p On,
    toomFixedReturnTick_eq b number park p a r⟩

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


/-- The bilateral loader's finite control. Bulky scan state lives in
the numbered tapes, not in this cursor-free program state. -/
inductive ToomFixedOperandControl (k : Nat) (hk : 0<k) where
  | initial (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase)
  | bilateral (p : ToomAmbientOperandsControl k hk)
  | rightReady
  | childrenChoose
  | done

private def toomFixedOperandOf {k : Nat} (hk : 0<k) :
    ToomAmbientRootPhase k → ToomFixedOperandControl k hk
  | .leftSites j p q => .initial j p q
  | .bilateral _ p => .bilateral p
  | .childGate .rightReady => .rightReady
  | .childGate .childrenChoose => .childrenChoose
  | _ => .done

private def toomFixedOperandOrigin {k : Nat} {hk : 0<k} (a : ToomRoleLayout k) :
    ToomFixedOperandControl k hk → ToomAmbientRootPhase k
  | .initial j p q => .leftSites j p q
  | .bilateral p => .bilateral hk p
  | .rightReady => .childGate .rightReady
  | .childrenChoose => .childGate .childrenChoose
  | .done => .child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) a)

private structure ToomFixedOperandRow (k : Nat) (hk : 0<k) where
  next : ToomFixedOperandControl k hk
  move : ToomGlobalRole k → ReciprocalHighHeadAction

private def toomFixedOperandStay {k : Nat} {hk : 0<k} (p : ToomFixedOperandControl k hk) :
    ToomFixedOperandRow k hk := ⟨p,fun _ => .stay⟩

private def operandOriginName (ns x : Lean.Name) : Lean.Name :=
  (Lean.Name.num (`_private ++ ns) 0) ++ `PrimeFieldTapeLedger.ReducedAddTape ++ x

local macro "fixed_operand_origin" ns:ident x:ident : term =>
  pure ⟨Lean.mkIdent (operandOriginName ns.getId x.getId)⟩

declare_syntax_cat operandSimpArg
syntax "priv " ident ident : operandSimpArg
syntax ident : operandSimpArg
local macro "operand_simp" "[" args:operandSimpArg,* "]" : tactic => do
  let rules ← args.getElems.mapM fun arg => do
    let arg ← match arg with
      | `(operandSimpArg| priv $ns:ident $x:ident) =>
        pure (Lean.mkIdent (operandOriginName ns.getId x.getId))
      | `(operandSimpArg| $i:ident) => pure i
      | _ => Lean.Macro.throwUnsupported
    `(Lean.Parser.Tactic.simpArg| $arg:ident)
  let base ← `(tactic| simp only [True])
  let separated := rules.foldl (fun (l : Array Lean.Syntax) r =>
      if l.isEmpty then #[r.raw] else (l.push (Lean.mkAtom ",")).push r.raw) #[]
  let rec insert : Lean.Syntax → Lean.Syntax
    | .node i k l =>
      if l.size = 1 && l[0]!.getKind == ``Lean.Parser.Tactic.simpLemma then
        .node i k separated
      else .node i k (l.map insert)
    | x => x
  pure ⟨insert base.raw⟩

set_option linter.unusedVariables false in
private def toomFixedOperandRow {k : Nat} {hk : 0<k} (H : 1<k) (a : ToomRoleLayout k)
    (read : ToomGlobalRole k → Bool → Bool) : ToomFixedOperandControl k hk → ToomFixedOperandRow k hk
  | .initial j p q =>
    let ordinary := fun (_ : Unit) =>
      let g := (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial operandSiteHeadPlan) a read q p
      ⟨.initial j g.1 q,g.2⟩
    match p,q with
    | .site m,.site =>
      if j.val=0 ∧ m.val=toomPointCount k then
        toomFixedOperandStay (.bilateral (.leftTerminal j (.site m) .site))
      else ordinary ()
    | _,_ => ordinary ()
  | .bilateral p =>
    let stay := fun q => toomFixedOperandStay (.bilateral q)
    let side := fun right => if right then flatRightViewLayout a else a
    let site := fun {j : Fin k} right (q : FlatOperandBitPhase) (p : FlatLaterSitesPhase j)
        (next : FlatLaterSitesPhase j → ToomAmbientOperandsControl k hk) =>
      let g := (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial operandSiteHeadPlan)
        (side right) read q p
      ⟨.bilateral (next g.1),g.2⟩
    let window := fun (right : Bool) (q : FlatOperandBitPhase) (next : FlatOperandBitPhase → ToomAmbientOperandsControl k hk) =>
      let sel := flatOperandRole (side right)
      let g := flatOperandBitControl q (fun i => read (sel i) false) (read (sel 0) true)
      ⟨.bilateral (next g.phase),
        (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial frontOperandActions) sel g⟩
    let one := fun lane move next => ⟨.bilateral next,fun i => if i=lane then move else .stay⟩
    let erase := fun (p : FlatLimbErasePhase) (next : FlatLimbErasePhase → ToomAmbientOperandsControl k hk) =>
      let lane := flatOperandRole a 2
      let g := (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomOperandEraseHeadPlan)
        (read lane false) p
      one lane g.2 (next g.1)
    let restore := fun (lane : ToomGlobalRole k) (probe : Bool) (next : Bool → ToomAmbientOperandsControl k hk) =>
      let occ := read lane false
      one lane ((fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomOperandRestoreAction)
        probe occ) (next occ)
    match p with
    | .leftTerminal j (.site m) q =>
      if m.val=toomPointCount k then
        if J : j.val+1<k then stay (.leftErase (flatNextLeftIndex j J) .gather)
        else stay p
      else stay p
    | .rightTerminal j (.site m) q =>
      if m.val=toomPointCount k then
        if J : j.val+1<k then stay (.rightErase (flatNextLeftIndex j J) .gather)
        else stay p
      else stay p
    | .leftTerminal .. | .rightTerminal .. => stay p
    | .leftErase j .limb => stay (.leftWindow j .limb)
    | .leftErase j p => erase p (.leftErase j)
    | .rightErase j .limb => stay (.rightWindow j .limb)
    | .rightErase j p => erase p (.rightErase j)
    | .leftWindow j .site => stay (.leftSites j (.site 0) .site)
    | .leftWindow j q => window false q (.leftWindow j)
    | .rightWindow j .site => stay (.rightSites j (.site 0) .site)
    | .rightWindow j q => window true q (.rightWindow j)
    | .copy .site => stay (.first (.site 0) .site)
    | .copy q => window true q .copy
    | .leftSites j v q =>
      if (match v with | .site m => decide (m.val=toomPointCount k) | .pass .. => false) then
        if j.val+1<k then stay (.leftTerminal j v q) else stay (.leftFinish j .terminalSite q)
      else site false q v (fun p => .leftSites j p q)
    | .rightSites j v q =>
      if (match v with | .site m => decide (m.val=toomPointCount k) | .pass .. => false) then
        if j.val+1<k then stay (.rightTerminal j v q) else stay (.rightLastErase j q .gather)
      else site true q v (fun p => .rightSites j p q)
    | .first v q =>
      if (match v with | .site m => decide (m.val=toomPointCount k) | .pass .. => false) then
        stay (.rightErase (flatSecondLimbIndex H) .gather)
      else site true q v (fun p => .first p q)
    | .leftFinish j .terminalSite q => stay (.leftFinish j (.erase .gather) q)
    | .leftFinish j (.erase .limb) q =>
      stay (.leftFinish j (if j.val+1<k then .nextCopy else .restore) q)
    | .leftFinish j (.erase p) q => erase p (fun e => .leftFinish j (.erase e) q)
    | .leftFinish j .restore q => restore (flatOperandRole a 0) false (fun _ => .leftFinish j .probe q)
    | .leftFinish j .probe q => restore (flatOperandRole a 0) true
        (fun occ => .leftFinish j (if occ then .restore else .leftReady) q)
    | .leftFinish j .leftReady q => stay (.leftFinish j .rightLimb q)
    | .leftFinish j .rightLimb q => stay (.leftFinish j .rightCopy q)
    | .leftFinish _ .rightCopy _ => stay (.copy .copy)
    | .leftFinish _ .nextCopy _ => stay p
    | .rightLastErase j q .limb => stay (.rightRestore j .limb q)
    | .rightLastErase j q p => erase p (.rightLastErase j q)
    | .rightRestore j .limb q =>
      stay (.rightRestore j (if j.val+1=k then .restore else .limb) q)
    | .rightRestore j .restore q => restore (flatRightOperandRole a 0) false
        (fun _ => .rightRestore j .probe q)
    | .rightRestore j .probe q => restore (flatRightOperandRole a 0) true
        (fun occ => .rightRestore j (if occ then .restore else .ready) q)
    | .rightRestore _ .ready _ => toomFixedOperandStay .rightReady
  | .rightReady => toomFixedOperandStay .childrenChoose
  | .childrenChoose | .done => toomFixedOperandStay .done


private def toomFixedOperandInstall {k : Nat} {hk : 0<k} (s : ToomRootEntryLocal k)
    (g : ToomFixedOperandRow k hk) : ToomRootEntryLocal k :=
  ⟨toomFixedOperandOrigin s.layout g.next,s.layout,
    (fun j => reciprocalHighHeadApply (g.move j) (s.bank j)),s.stack,s.depth⟩

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
private theorem toomFixedOperandOne {k : Nat} (a : ToomGlobalRole k) (m : ReciprocalHighHeadAction)
    (bank : ToomGlobalRole k → BaseBitPair) :
    (fun j => reciprocalHighHeadApply (if j=a then m else .stay) (bank j))=
      (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomOperandPairHeadApply) a m bank := by
  cases m <;> (try rfl) <;> funext j <;> by_cases J : j=a <;> operand_simp [J,
    priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomOperandPairHeadApply,
    reciprocalHighHeadApply,ite_true,ite_false] <;> rfl

set_option maxHeartbeats 1400000 in
set_option linter.unusedSimpArgs false in
private theorem toomFixedOperandInitialRow {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase) (V : s.phase=.leftSites j p q) :
    let localTick := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H
    let row := toomFixedOperandRow H s.layout (fun i v => (s.bank i v).current) (.initial j p q : ToomFixedOperandControl k hk)
    localTick s=(toomFixedOperandInstall s row,[]) := by
  rcases s with ⟨ph,a,b,z,d⟩
  cases V
  have Sites : flatLaterSitesTick (⟨p,⟨q,a,b,z,d⟩⟩ : FlatLaterSites k j)=
      toomOperandSiteHeadTick ⟨p,⟨q,a,b,z,d⟩⟩ := (toomOperandSiteHeadTick_eq _).symm
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick]
  cases p with
  | pass i p =>
    simp only [toomAmbientStage,toomRootEntryLocalTick,Sites,toomOperandSiteHeadTick,
      toomRootEntrySites,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandOrigin]
  | site m =>
    cases q <;> simp only [toomAmbientStage,toomRootEntryLocalTick,Sites,toomOperandSiteHeadTick,
      toomRootEntrySites,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandOrigin]
    case site =>
      by_cases E : j.val=0 ∧ m.val=toomPointCount k
      · have J : j.val+1<k := by omega
        operand_simp [toomAmbientStage,E,ite_true,
          priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootBilateralLocalTick,
          flatNodeLeftRoute,J,H,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,
          toomFixedOperandOrigin,and_self,true_and]
        rfl
      · simp only [toomAmbientStage,E,ite_false,toomRootEntryLocalTick,Sites,toomOperandSiteHeadTick,
          toomRootEntrySites,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandOrigin]

private theorem toomFixedOperandBilateralOld {k : Nat} (hk : 0<k) (H : 1<k)
    (s : ToomRootEntryLocal k) (p : ToomAmbientOperandsControl k hk)
    (V : s.phase=.bilateral hk p) (On : toomAmbientStage s.phase=.bilateral) :
    (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H s =
      let t := (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel) H
        ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin) s p)
      ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit) t.1,t.2) := by
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick,On]
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootBilateralLocalTick,V,
    toomBilateralHeadKernel_eq]

set_option maxHeartbeats 2600000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private theorem toomFixedOperandBilateralRow {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (p : ToomAmbientOperandsControl k hk) (V : s.phase=.bilateral hk p) :
    let localTick := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H
    let row := toomFixedOperandRow H s.layout (fun i v => (s.bank i v).current) (.bilateral p)
    localTick s=(toomFixedOperandInstall s row,[]) := by
  rcases s with ⟨ph,a,b,z,d⟩
  cases V
  dsimp only
  cases p with
  | leftTerminal j p q =>
    cases p with
    | pass => rfl
    | site m =>
      by_cases M : m.val=toomPointCount k <;> by_cases J : j.val+1<k <;>
        operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick,
          toomAmbientStage,priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootBilateralLocalTick,
          priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
          flatNodeOperandsTick,flatNodeLeftTick,flatNodeLeftDone,flatNextLeftLimbTick,
          toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,toomFixedOperandOrigin,
          M,J,ite_true,ite_false,dite_true,dite_false] <;> rfl
  | rightTerminal j p q =>
    cases p with
    | pass => rfl
    | site m =>
      by_cases M : m.val=toomPointCount k <;> by_cases J : j.val+1<k <;>
        operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick,
          toomAmbientStage,priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootBilateralLocalTick,
          priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
          flatNodeOperandsTick,flatNodeRightTick,flatNodeRightDone,flatNextRightLimbTick,
          toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,toomFixedOperandOrigin,
          M,J,ite_true,ite_false,dite_true,dite_false] <;> rfl
  | leftSites j p q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p with
    | pass => rfl
    | site m =>
      by_cases M : m.val=toomPointCount k <;> by_cases J : j.val+1<k <;>
        operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
          priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
          flatNodeLeftDone,flatNodeOperandsTick,flatNodeLeftTick,flatNodeLeftRoute,
          toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,toomFixedOperandOrigin,
          M,J,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true] <;> rfl
  | rightSites j p q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p with
    | pass => rfl
    | site m =>
      by_cases M : m.val=toomPointCount k <;> by_cases J : j.val+1<k <;>
        operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
          priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
          flatNodeRightDone,flatNodeOperandsTick,flatNodeRightTick,flatNodeRightRoute,
          toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,toomFixedOperandOrigin,
          M,J,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true] <;> rfl
  | first p q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p with
    | pass => rfl
    | site m =>
      by_cases M : m.val=toomPointCount k <;>
        operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
          priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
          flatNodeRightDone,flatNodeOperandsTick,
          priv FactorizationAlgebra.MountedToomFlatOperandLoopBits nodeBothSitesDone,
          toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,toomFixedOperandOrigin,
          M,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true] <;> rfl
  | leftWindow j q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases q <;> rfl
  | rightWindow j q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases q <;> rfl
  | copy q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases q <;> rfl
  | leftErase j p =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p <;> operand_simp [
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial operandEraseDone,
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
      toomOperandEraseHeadTick,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,
      toomFixedOperandOrigin,toomFixedOperandOne,ite_true,ite_false,Bool.false_eq_true]; rfl
  | rightErase j p =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p <;> operand_simp [
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial operandEraseDone,
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
      toomOperandEraseHeadTick,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,
      toomFixedOperandOrigin,toomFixedOperandOne,ite_true,ite_false,Bool.false_eq_true]; rfl
  | rightLastErase j q p =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p <;> operand_simp [
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
      priv FactorizationAlgebra.MountedReciprocalBatchToomTrial operandEraseDone,
      priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
      toomOperandEraseHeadTick,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandStay,
      toomFixedOperandOrigin,toomFixedOperandOne,ite_true,ite_false,Bool.false_eq_true]; rfl
  | leftFinish j p q =>
    rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
    cases p <;> try rfl
    all_goals try cases ‹FlatLimbErasePhase›
    all_goals
      operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
        priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
        toomOperandLeftExitHeadTick,flatLeftExitTick,toomOperandEraseHeadTick,toomFixedOperandRow,toomFixedOperandInstall,
        toomFixedOperandStay,toomFixedOperandOrigin,toomFixedOperandOne] <;> try rfl
    all_goals (split <;> simp_all <;> rfl)
  | rightRestore j p q =>
    cases p with
    | ready => rfl
    | limb =>
      rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
      by_cases J : j.val+1=k <;> operand_simp [
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
        priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
        toomOperandRightExitHeadTick,flatRightRestoreTick,toomFixedOperandRow,toomFixedOperandInstall,
        toomFixedOperandStay,toomFixedOperandOrigin,J,ite_true,ite_false] <;> rfl
    | restore =>
      rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
      operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
        priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
        toomOperandRightExitHeadTick,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandOrigin,
        toomFixedOperandOne]
    | probe =>
      rw [toomFixedOperandBilateralOld hk H _ _ rfl rfl]
      operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin,
        priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBilateralHeadKernel,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit,
        toomOperandRightExitHeadTick,toomFixedOperandRow,toomFixedOperandInstall,toomFixedOperandOrigin,
        toomFixedOperandOne]


def toomFixedOperandActive {k : Nat} : ToomAmbientRootPhase k → Bool
  | .leftSites .. | .bilateral .. | .childGate .rightReady | .childGate .childrenChoose => true
  | _ => false

private theorem toomFixedOperandLocalRow {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (V : toomFixedOperandActive s.phase=true) :
    let localTick := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H
    let row := toomFixedOperandRow H s.layout (fun i v => (s.bank i v).current) (toomFixedOperandOf hk s.phase)
    localTick s=(toomFixedOperandInstall s row,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  case leftSites j p q => exact toomFixedOperandInitialRow hk H _ j p q rfl
  case bilateral hk' p => exact toomFixedOperandBilateralRow hk H _ p rfl
  case childGate p => cases p <;> first | rfl | contradiction

structure ToomFixedOperandState (k n : Nat) (hk : 0<k) where
  phase : ToomFixedOperandControl k hk
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

private def toomFixedOperandInstruction {k : Nat} {hk : 0<k} (g : ToomFixedOperandRow k hk)
    (read : FlatResumeLane k → Bool) : FlatResumeLane k → Option (Bool × ContinuationBitMove)
  | .inl (j,v) => reciprocalHighHeadInstruction (g.move j) (fun u => read (.inl (j,u))) v
  | _ => none

/-- All signed sites, raw windows and left/right restoring scans
act on the same numbered standard bank. Only occupied/data heads
are read; carriers and unselected lanes issue no instruction. -/
def toomFixedOperandTick {k n : Nat} {Lane : Type} {hk : 0<k} (H : 1<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedOperandState k n hk) :
    ToomFixedOperandState k n hk × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let g := toomFixedOperandRow H s.layout (fun j v => read (.inl (j,v))) s.phase
  (⟨g.next,s.layout,toomFixedApplyRow number s.tapes
    (fun i => (toomFixedScheduleRole b i).bind (toomFixedOperandInstruction g read))⟩,[])

private def toomFixedOperandEncode {k n : Nat} {Lane : Type} {hk : 0<k} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedOperandControl k hk) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedOperandState k n hk :=
  ⟨p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

/-- Original tape contents as numbered standard tapes. Used only in
the simulation statement, not as the implementation of a step. -/
def toomFixedOperandAmbient {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomAmbientRootState k Lane) :
    ToomFixedOperandState k n hk :=
  toomFixedOperandEncode b number s.bank (toomFixedOperandOf hk s.phase) s.layout
    ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩

private theorem toomFixedOperandTickRow {k n : Nat} {Lane : Type} {hk : 0<k} (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (p : ToomFixedOperandControl k hk) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let g := toomFixedOperandRow H a (fun j v => (r.ordinary j v).current) p
    toomFixedOperandTick H b number (toomFixedOperandEncode b number park p a r)=
      (toomFixedOperandEncode b number park g.next a
        ⟨fun j => reciprocalHighHeadApply (g.move j) (r.ordinary j),r.frame,r.depth⟩,[]) := by
  intro g
  have Read : (fun j => ((toomFixedOperandEncode b number park p a r).tapes
      (number.symm (toomFixedScheduleWire b j))).head)=flatResumeRead r :=
    toomFixedScheduleReadEncode b number park (.readback a .interpolate) r
  unfold toomFixedOperandTick
  rw [Read]
  change ((⟨g.next,a,_⟩ : ToomFixedOperandState k n hk),[]) =
    ((⟨g.next,a,_⟩ : ToomFixedOperandState k n hk),[])
  congr 2
  exact toomFixedMappedRow_eq b number park (.readback a .interpolate) r
    (toomFixedOperandInstruction g (flatResumeRead r))

private theorem toomFixedOperandOfOrigin {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (p : ToomFixedOperandControl k hk) :
    toomFixedOperandOf hk (toomFixedOperandOrigin a p)=p := by
  cases p <;> rfl

/-- Each standard operand step is one original live controller step,
including the three stationary transitions after right restore. -/
theorem toomFixedOperandCommonTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) (V : toomFixedOperandActive s.phase=true) :
    let t := toomFullAmbientTick hk H b s
    toomFixedOperandTick H b number (toomFixedOperandAmbient hk b number s)=
      (toomFixedOperandAmbient hk b number t.1,t.2) := by
  intro t
  let r : FlatResumeRails k := ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩
  let p := toomFixedOperandOf hk s.phase
  let g := toomFixedOperandRow H s.layout (fun i v => (r.ordinary i v).current) p
  let r' : FlatResumeRails k := ⟨fun i => reciprocalHighHeadApply (g.move i) (r.ordinary i),r.frame,r.depth⟩
  let out := toomFixedBackendMounted b s.bank (toomFixedOperandOrigin s.layout g.next) s.layout r'
  have O : t=(out,[]) := by
    change toomFullAmbientTick hk H b s=_
    unfold toomFullAmbientTick
    let observe (u : ToomRootEntryLocal k × List Bool) :=
      ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite) b s u.1,u.2)
    change observe ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick)
      hk H (toomAmbientRootRead b s))=_
    rw [toomFixedOperandLocalRow hk H (toomAmbientRootRead b s) V]
    rfl
  change toomFixedOperandTick H b number (toomFixedOperandEncode b number s.bank p s.layout r)=_
  rw [O,toomFixedOperandTickRow H b number]
  have B : (fun i => out.bank (b.wire i))=r'.ordinary := by
    funext j
    change (match b.role (b.wire j) with
      | some i => r'.ordinary i
      | none => s.bank (b.wire j))=_
    rw [b.selected]
  change (toomFixedOperandEncode b number s.bank g.next s.layout r',[])=
    (toomFixedOperandEncode b number out.bank (toomFixedOperandOf hk (toomFixedOperandOrigin s.layout g.next))
      s.layout ⟨fun i => out.bank (b.wire i),r'.frame,r'.depth⟩,[])
  rw [B,toomFixedOperandOfOrigin]
  have E := toomFixedFrontParkedCongr b number s.bank out.bank .first s.layout r' (by
    intro j J
    change _=(match b.role j with | some i => r'.ordinary i | none => s.bank j)
    rw [J])
  exact congrArg (fun u : ToomFixedFrontState k n =>
    ((⟨g.next,s.layout,u.tapes⟩ : ToomFixedOperandState k n hk),([] : List Bool))) E

/-- The preceding front has already paid for its first signed
handoff. This is only a change of proof view of the same tapes. -/
def toomFixedFrontOperandPort {k n : Nat} (hk : 0<k) (s : ToomFixedFrontState k n) :
    Option (ToomFixedOperandState k n hk) :=
  match s.phase with
  | .first => some ⟨.initial ⟨0,hk⟩ (.site 0) .site,s.layout,s.tapes⟩
  | _ => none

theorem toomFixedFrontOperandPort_eq {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) (V : s.phase=.leftSites ⟨0,hk⟩ (.site 0) .site) :
    toomFixedFrontOperandPort hk (toomFixedFrontAmbient b number s)=
      some (toomFixedOperandAmbient hk b number s) := by
  unfold toomFixedFrontAmbient toomFixedOperandAmbient
  rw [V]
  rfl

/-- At the end of the actual three gates the scheduler owns the
same tape family; no reset, scan or remount copies a tape. -/
def toomFixedOperandSchedulePort {k n : Nat} {hk : 0<k} (s : ToomFixedOperandState k n hk) :
    Option (ToomFixedScheduleState k n) :=
  match s.phase with
  | .done => some ⟨.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) s.layout,s.tapes⟩
  | _ => none

theorem toomFixedOperandSchedulePort_eq {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane)
    (V : s.phase=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) s.layout)) :
    toomFixedOperandSchedulePort (toomFixedOperandAmbient hk b number s)=
      some (toomFixedScheduleEncode b number s.bank (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) s.layout)
        ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩) := by
  unfold toomFixedOperandAmbient
  rw [V]
  rfl

set_option linter.style.haveILetI false in
private theorem toomFixedOperandSitesFinite {k : Nat} (j : Fin k) : Finite (FlatLaterSitesPhase j) := by
  let code : FlatLaterSitesPhase j → Fin (toomPointCount k+1) ⊕
      (Σ i : Fin (toomPointCount k), SignedBitPhase (flatLaterOperandRate j i)) :=
    fun | .site m => .inl m | .pass i p => .inr ⟨i,p⟩
  let decode : (Fin (toomPointCount k+1) ⊕
      (Σ i : Fin (toomPointCount k), SignedBitPhase (flatLaterOperandRate j i))) → FlatLaterSitesPhase j := fun | .inl m => .site m | .inr ⟨i,p⟩ => .pass i p
  letI (i : Fin (toomPointCount k)) : Finite (SignedBitPhase (flatLaterOperandRate j i)) := by
    obtain ⟨f,g,E⟩ := signedBitControl_finite (flatLaterOperandRate j i)
    exact Finite.of_injective f (show Function.LeftInverse g f from E).injective
  exact Finite.of_injective code (show Function.LeftInverse decode code from fun p => by cases p <;> rfl).injective

private abbrev ToomFixedOperandCode (k : Nat) :=
  Fin 17 × Option (Fin k) × Option (Σ j : Fin k, FlatLaterSitesPhase j) ×
    Option FlatOperandBitPhase × Option FlatLimbErasePhase × Option FlatLeftExitPhase × Option FlatRightRestorePhase

private def toomFixedOperandCode {k : Nat} {hk : 0<k} : ToomFixedOperandControl k hk → ToomFixedOperandCode k
  | .initial j p q => ⟨0,none,some ⟨j,p⟩,some q,none,none,none⟩
  | .rightReady => ⟨1,none,none,none,none,none,none⟩
  | .childrenChoose => ⟨2,none,none,none,none,none,none⟩
  | .done => ⟨3,none,none,none,none,none,none⟩
  | .bilateral (.leftTerminal j p q) => ⟨4,none,some ⟨j,p⟩,some q,none,none,none⟩
  | .bilateral (.leftErase j p) => ⟨5,some j,none,none,some p,none,none⟩
  | .bilateral (.leftWindow j q) => ⟨6,some j,none,some q,none,none,none⟩
  | .bilateral (.leftSites j p q) => ⟨7,none,some ⟨j,p⟩,some q,none,none,none⟩
  | .bilateral (.leftFinish j p q) => ⟨8,some j,none,some q,none,some p,none⟩
  | .bilateral (.copy q) => ⟨9,none,none,some q,none,none,none⟩
  | .bilateral (.first p q) => ⟨10,none,some ⟨⟨0,hk⟩,p⟩,some q,none,none,none⟩
  | .bilateral (.rightTerminal j p q) => ⟨11,none,some ⟨j,p⟩,some q,none,none,none⟩
  | .bilateral (.rightErase j p) => ⟨12,some j,none,none,some p,none,none⟩
  | .bilateral (.rightWindow j q) => ⟨13,some j,none,some q,none,none,none⟩
  | .bilateral (.rightSites j p q) => ⟨14,none,some ⟨j,p⟩,some q,none,none,none⟩
  | .bilateral (.rightLastErase j q p) => ⟨15,some j,none,some q,some p,none,none⟩
  | .bilateral (.rightRestore j p q) => ⟨16,some j,none,some q,none,none,some p⟩

set_option maxHeartbeats 1300000 in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
/-- Site, coefficient, carry and finite place of each scan are
bounded by the fixed arity. The width and both cursor histories
are deliberately absent from the controller state. -/
theorem toomFixedOperandReadFinite {k n : Nat} (hk : 0<k) :
    Finite (ToomFixedOperandControl k hk × ToomRoleLayout k × (Fin n → Bool)) := by
  letI (j : Fin k) := toomFixedOperandSitesFinite j
  letI : Finite FlatOperandBitPhase := @Finite.of_injective _ _ (flatOperandBitControl_finite k)
    (fun p => (Equiv.refl (ToomGlobalRole k),p,fun _ => false,false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  let erase : FlatLimbErasePhase → Fin 5 :=
    fun | .gather => 0 | .eraseLeft => 1 | .probe => 2 | .cleared => 3 | .limb => 4
  let eraseDecode : Fin 5 → FlatLimbErasePhase :=
    fun i => match i.val with | 0 => .gather | 1 => .eraseLeft | 2 => .probe | 3 => .cleared | _ => .limb
  letI : Finite FlatLimbErasePhase := Finite.of_injective erase
    (show Function.LeftInverse eraseDecode erase from fun p => by cases p <;> rfl).injective
  let left : FlatLeftExitPhase → Fin 7 ⊕ FlatLimbErasePhase :=
    fun | .erase p => .inr p | .terminalSite => .inl 0 | .nextCopy => .inl 1 | .restore => .inl 2
        | .probe => .inl 3 | .leftReady => .inl 4 | .rightLimb => .inl 5 | .rightCopy => .inl 6
  let leftDecode : Fin 7 ⊕ FlatLimbErasePhase → FlatLeftExitPhase :=
    fun | .inr p => .erase p
        | .inl i => match i.val with
          | 0 => .terminalSite | 1 => .nextCopy | 2 => .restore | 3 => .probe
          | 4 => .leftReady | 5 => .rightLimb | _ => .rightCopy
  letI : Finite FlatLeftExitPhase := Finite.of_injective left
    (show Function.LeftInverse leftDecode left from fun p => by cases p <;> rfl).injective
  let right : FlatRightRestorePhase → Fin 4 :=
    fun | .limb => 0 | .restore => 1 | .probe => 2 | .ready => 3
  let rightDecode : Fin 4 → FlatRightRestorePhase :=
    fun i => match i.val with | 0 => .limb | 1 => .restore | 2 => .probe | _ => .ready
  letI : Finite FlatRightRestorePhase := Finite.of_injective right
    (show Function.LeftInverse rightDecode right from fun p => by cases p <;> rfl).injective
  have C : Function.Injective (toomFixedOperandCode (hk:=hk)) := by
    intro u v E
    have D := congrArg (fun z : ToomFixedOperandCode k => z.1.val) E
    cases u <;> cases v
    case bilateral.bilateral u v =>
      cases u <;> cases v <;> first | exact False.elim ((of_decide_eq_false (by rfl)) D) | (cases E; try rfl)
    all_goals
      first
      | exact False.elim ((of_decide_eq_false (by rfl)) D)
      | (cases E; try rfl)
      | cases ‹ToomAmbientOperandsControl k hk› <;> exact False.elim ((of_decide_eq_false (by rfl)) D)
  letI : Finite (ToomFixedOperandControl k hk) := Finite.of_injective toomFixedOperandCode C
  infer_instance


def toomFixedOperandFlatDomain {k : Nat} : ToomAmbientRootPhase k → Prop
  | .leftSites .. | .bilateral .. => True
  | _ => False

private def toomFixedOperandBilateralEnd {k : Nat} : ToomAmbientRootPhase k → Bool
  | .bilateral _ (.rightRestore _ .ready _) => true
  | _ => false

private theorem toomFixedOperandDomainActive {k : Nat} {p : ToomAmbientRootPhase k}
    (S : toomFixedOperandFlatDomain p) : toomFixedOperandActive p=true := by
  cases p <;> first | contradiction | rfl

private theorem toomFixedOperandSplitDomain {k : Nat} {hk : 0<k} (v : FlatNodeOperandsBits k hk) :
    toomFixedOperandFlatDomain
      ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit) v).phase := by
  obtain ⟨p,X,_⟩ := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoinSplit) v
  rw [X]
  trivial

private theorem toomFixedOperandInitialKeeps {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (V : toomFixedOperandFlatDomain s.phase) :
    toomFixedOperandFlatDomain (toomRootEntryLocalTick hk s).1.phase := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> first | contradiction | trivial

private theorem toomFixedOperandBilateralKeeps {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (V : toomFixedOperandFlatDomain s.phase) :
    toomFixedOperandFlatDomain ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry
      toomRootBilateralLocalTick) hk H s).1.phase := by
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomRootBilateralLocalTick]
  split
  · split
    · exact toomFixedOperandSplitDomain _
    · exact toomFixedOperandInitialKeeps hk s V
  · exact toomFixedOperandSplitDomain _
  · exact toomFixedOperandInitialKeeps hk s V

private theorem toomFixedOperandSegmentLift {S U : Type} (old : S → S × List Bool) (next : U → U × List Bool)
    (observe : S → U) (within : S → Prop) (stop : S → Bool)
    (Keep : ∀ s, within s → within (old s).1)
    (Idle : ∀ s, within s → stop s=true → old s=(s,[]))
    (Step : ∀ s, within s → stop s=false → next (observe s)=(observe (old s).1,(old s).2))
    {n : Nat} {s t : S} (V : within s) (Run : execute old n s=(t,[])) :
    ChargedSegment next (observe s) (observe t) [] n := by
  induction n generalizing s with
  | zero =>
    have E : s=t := congrArg Prod.fst Run
    subst t
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    cases D : stop s with
    | true =>
      have I := Idle s V D
      have E (m : Nat) : execute old m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,I,ih,List.nil_append]
      rw [E] at Run
      cases Run
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      let u := old s
      have X := congrArg Prod.snd Run
      change u.2++(execute old n u.1).2=[] at X
      obtain ⟨X₀,X₁⟩ := List.append_eq_nil_iff.mp X
      have F := congrArg Prod.fst Run
      change (execute old n u.1).1=t at F
      obtain ⟨m,M,E⟩ := ih (Keep s V) (Prod.ext F X₁)
      refine ⟨m+1,by omega,?_⟩
      rw [execute.eq_2,Step s V D]
      change ((execute next m (observe u.1)).1,u.2++(execute next m (observe u.1)).2)=_
      change execute next m (observe u.1)=(observe t,[]) at E
      simp only [E,X₀,List.nil_append]

/-- Every paid step of the original signed first-limb pass is a
real standard operand step up to first arrival at the terminal site. -/
theorem toomFixedOperandFirstSitesPhysical {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    {before out : ToomAmbientRootState k Lane} {cap : Nat}
    (V : toomFixedOperandFlatDomain before.phase)
    (Run : ChargedSegment (toomAmbientRootTick hk b) before out [] cap) :
    ChargedSegment (toomFixedOperandTick H b number) (toomFixedOperandAmbient hk b number before)
      (toomFixedOperandAmbient hk b number out) [] cap := by
  let old := toomAmbientRootTick hk b
  let stop := fun s : ToomAmbientRootState k Lane => decide (toomAmbientStage s.phase≠.front)
  have Keep (s : ToomAmbientRootState k Lane) (P : toomFixedOperandFlatDomain s.phase) :
      toomFixedOperandFlatDomain (old s).1.phase :=
    toomFixedOperandInitialKeeps hk (toomAmbientRootRead b s) P
  have Idle (s : ToomAmbientRootState k Lane) (_ : toomFixedOperandFlatDomain s.phase) (D : stop s=true) :
      old s=(s,[]) := by
    have I := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullFrontIdle)
      hk (toomAmbientRootRead b s) (of_decide_eq_true D)
    change ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite)
      b s (toomRootEntryLocalTick hk (toomAmbientRootRead b s)).1,
      (toomRootEntryLocalTick hk (toomAmbientRootRead b s)).2)=(s,[])
    rw [I]
    exact congrArg (fun v => (v,([] : List Bool)))
      ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientWriteRead) b s)
  have Step (s : ToomAmbientRootState k Lane) (P : toomFixedOperandFlatDomain s.phase) (D : stop s=false) :
      toomFixedOperandTick H b number (toomFixedOperandAmbient hk b number s)=
        (toomFixedOperandAmbient hk b number (old s).1,(old s).2) := by
    have G : toomAmbientStage s.phase=.front := Classical.not_not.mp (of_decide_eq_false D)
    have E : toomFullAmbientTick hk H b s=old s := by
      operand_simp [toomFullAmbientTick,priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick,toomAmbientRootRead,G,
        toomAmbientRootTick,old]
    rw [←E]
    exact toomFixedOperandCommonTick_eq hk H b number s (toomFixedOperandDomainActive P)
  obtain ⟨m,M,E⟩ := Run
  obtain ⟨p,P,F⟩ := toomFixedOperandSegmentLift old (toomFixedOperandTick H b number)
    (toomFixedOperandAmbient hk b number) (fun s => toomFixedOperandFlatDomain s.phase) stop Keep Idle Step V E
  exact ⟨p,le_trans P M,F⟩

private theorem toomFixedOperandEndEq {k : Nat} {p : ToomAmbientRootPhase k}
    (Q : toomFixedOperandFlatDomain p) :
    toomFixedOperandBilateralEnd p=decide (toomAmbientStage p=.returning) := by
  cases p <;> try contradiction
  case leftSites j p q =>
    cases p <;> cases q <;> try rfl
    rename_i m
    by_cases D : j.val=0 ∧ m.val=toomPointCount k <;> simp [toomAmbientStage,D,toomFixedOperandBilateralEnd]
  case bilateral h p =>
    cases p <;> try rfl
    case rightRestore j p q => cases p <;> rfl

/-- The measured original bilateral receipt executes on standard
tapes up to its true right-ready port, with no paid idle padding. -/
theorem ToomAmbientBilateralReadyFor.fixedOperandPhysical {B : Type} {k n : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {before out : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    {t : FlatOperandBitState k} {hold : ToomLeftHold B k} {z : ToomRoleStack k} {marks : List Unit}
    (P : ToomAmbientBilateralReadyFor hk H b before out x y w t hold z marks)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (V : toomFixedOperandFlatDomain before.phase) :
    ChargedSegment (toomFixedOperandTick H b number) (toomFixedOperandAmbient hk b number before)
      (toomFixedOperandAmbient hk b number out) [] (toomAmbientBilateralBudget k w x.length y.length) := by
  let old := toomAmbientRootBilateralTick hk H b
  let stop := fun s : ToomAmbientRootState k Lane => toomFixedOperandBilateralEnd s.phase
  have Keep (s : ToomAmbientRootState k Lane) (Q : toomFixedOperandFlatDomain s.phase) :
      toomFixedOperandFlatDomain (old s).1.phase :=
    toomFixedOperandBilateralKeeps hk H (toomAmbientRootRead b s) Q
  have Idle (s : ToomAmbientRootState k Lane) (Q : toomFixedOperandFlatDomain s.phase) (D : stop s=true) :
      old s=(s,[]) := by
    have D' : toomFixedOperandBilateralEnd s.phase=true := D
    have G := of_decide_eq_true ((toomFixedOperandEndEq Q).symm.trans D')
    have I := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullBilateralIdle)
      hk H (toomAmbientRootRead b s) G
    operand_simp [toomAmbientRootBilateralTick,priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue,
      I,priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientWriteRead,old]
  have Step (s : ToomAmbientRootState k Lane) (Q : toomFixedOperandFlatDomain s.phase) (D : stop s=false) :
      toomFixedOperandTick H b number (toomFixedOperandAmbient hk b number s)=
        (toomFixedOperandAmbient hk b number (old s).1,(old s).2) := by
    have D' : toomFixedOperandBilateralEnd s.phase=false := D
    have G := of_decide_eq_false ((toomFixedOperandEndEq Q).symm.trans D')
    have J := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullBilateralStep)
      hk H (toomAmbientRootRead b s) G
    have E : toomFullAmbientTick hk H b s=old s := by
      operand_simp [toomFullAmbientTick,toomAmbientRootBilateralTick,
        priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue,J,old]
    rw [←E]
    exact toomFixedOperandCommonTick_eq hk H b number s (toomFixedOperandDomainActive Q)
  obtain ⟨m,M,E⟩ := P.physical
  obtain ⟨p,Q,F⟩ := toomFixedOperandSegmentLift old (toomFixedOperandTick H b number)
    (toomFixedOperandAmbient hk b number) (fun s => toomFixedOperandFlatDomain s.phase) stop Keep Idle Step V E
  exact ⟨p,le_trans Q M,F⟩

/-- From bilateral right-ready to the original first chooser,
exactly the existing three paid stationary ticks. -/
theorem toomFixedOperandChooser {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) (j : Fin k) (q : FlatOperandBitPhase)
    (V : s.phase=.bilateral hk (.rightRestore j .ready q)) :
    execute (toomFixedOperandTick H b number) 3 (toomFixedOperandAmbient hk b number s)=
      (toomFixedOperandAmbient hk b number
        {s with phase:=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) s.layout)},[]) := by
  rcases s with ⟨p,a,bk,z,d⟩
  cases V
  let r : FlatResumeRails k := ⟨fun i => bk (b.wire i),z,d⟩
  let encode := fun p : ToomFixedOperandControl k hk => toomFixedOperandEncode b number bk p a r
  let start : ToomFixedOperandControl k hk := .bilateral (.rightRestore j .ready q)
  let tick := toomFixedOperandTick (hk:=hk) H b number
  have E₀ : tick (encode start)=(encode .rightReady,[]) := toomFixedOperandTickRow H b number bk start a r
  have E₁ : tick (encode .rightReady)=(encode .childrenChoose,[]) := toomFixedOperandTickRow H b number bk .rightReady a r
  have E₂ : tick (encode .childrenChoose)=(encode .done,[]) := toomFixedOperandTickRow H b number bk .childrenChoose a r
  change execute tick 3 (encode start)=(encode .done,[])
  simp only [execute.eq_2,execute.eq_1,E₀,E₁,E₂,List.nil_append]

/-- The window→signed gate was already paid by the front. Remove
that first observation tick from the original measured site run;
standard tape execution starts at the actual admitted site. -/
theorem ToomAmbientFirstLimbSites.fixedOperandPhysical {k n : Nat} {Lane : Type} {hk : 0<k}
    (H : 1<k) {b : ToomAmbientWires k Lane} {before out : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    (P : ToomAmbientFirstLimbSites hk b before out x y w)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (V : before.phase=.operand .site) :
    let entered := {before with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
    ChargedSegment (toomFixedOperandTick H b number) (toomFixedOperandAmbient hk b number entered)
      (toomFixedOperandAmbient hk b number out) [] (toomAmbientFirstLimbBudget k w-1) := by
  intro entered
  have Gate : toomAmbientRootTick hk b before=(entered,[]) := by
    rcases before with ⟨p,a,bk,z,d⟩
    cases V
    have I := (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientWriteRead)
      b entered
    change ((fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite)
      b entered (toomAmbientRootRead b entered),[])=_
    exact congrArg (fun u => (u,([] : List Bool))) I
  obtain ⟨m,M,E⟩ := P.physical
  cases m with
  | zero =>
    have C : before=out := congrArg Prod.fst E
    rw [C,P.terminal] at V
    contradiction
  | succ m =>
    have F : execute (toomAmbientRootTick hk b) m entered=(out,[]) := by
      simpa only [execute.eq_2,Gate,List.nil_append,Prod.mk.eta] using E
    exact toomFixedOperandFirstSitesPhysical hk H b number (by trivial) ⟨m,by omega,F⟩


/-- The base leaf's finite control, including its two original
stationary boundaries. The actual probe runs in the return driver. -/
inductive ToomFixedBaseControl where
  | enter
  | run (p : ToomBaseSixPhase)
  | probe

private def toomFixedBaseOrigin {k : Nat} : ToomFixedBaseControl → ToomAmbientRootPhase k
  | .enter => .base
  | .run p => .baseRun p
  | .probe => .baseDepth .probe

private def toomFixedBaseDone : ToomBaseSixPhase → Bool
  | .wipe .ready _ => true
  | _ => false

private structure ToomFixedBaseRow (k : Nat) where
  next : ToomFixedBaseControl
  moves : ToomGlobalRole k → ReciprocalHighHeadAction := fun _ => .stay

private def toomFixedBaseMove {k : Nat} (a : ToomRoleLayout k)
    (moves : Fin 6 → Option ReciprocalHighHeadAction) (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  ((toomBaseSixDecode k (a.symm j)).bind moves).getD .stay

private def toomFixedBaseRow {k : Nat} (a : ToomRoleLayout k) (read : FlatResumeLane k → Bool) :
    ToomFixedBaseControl → ToomFixedBaseRow k
  | .enter => {next:=.run (.seed .left)}
  | .probe => {next:=.probe}
  | .run p =>
    if toomFixedBaseDone p then {next:=.probe}
    else match toomBaseLeafHeadPlan (fun i v => read (.inl (toomBaseSixRole a i,v))) p with
    | some g => ⟨.run g.phase,toomFixedBaseMove a g.moves⟩
    | none => {next:=.run p}

private theorem toomFixedBaseDecodeExact {k : Nat} (a : ToomRoleLayout k)
    (j : ToomGlobalRole k) (i : Fin 6) (D : toomBaseSixDecode k (a.symm j)=some i) :
    toomBaseSixRole a i=j := by
  by_cases E : ∃ q, j=toomBaseSixRole a q
  · obtain ⟨q,rfl⟩ := E
    rw [toomBaseSixDecodeRole] at D
    cases D
    rfl
  · have N := (fixed_operand_origin FactorizationAlgebra.MountedToomFlatBaseSixBits toomBaseSixDecodeAway)
      a j (fun q U => E ⟨q,U⟩)
    rw [N] at D
    contradiction

private theorem toomFixedBaseInstall {k : Nat} (s : ToomBaseSixState k) (p : ToomBaseSixPhase)
    (moves : Fin 6 → Option ReciprocalHighHeadAction) :
    (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBaseLeafHeadInstall) s p moves=
      ⟨p,s.layout,fun j => reciprocalHighHeadApply (toomFixedBaseMove s.layout moves j) (s.bank j),s.stack,s.depth⟩ := by
  operand_simp [priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomBaseLeafHeadInstall]
  congr 1
  funext j
  unfold toomFixedBaseMove
  cases D : toomBaseSixDecode k (s.layout.symm j) with
  | none => rfl
  | some i =>
    have J := toomFixedBaseDecodeExact s.layout j i D
    cases M : moves i <;>
      simp only [Option.bind_some,Option.map_none,Option.getD_none,M,Option.map_some,Option.getD_some,
        toomBaseSixCell,J]; rfl

set_option linter.unusedSimpArgs false in
private theorem toomFixedBasePlanExists (read : Fin 6 → Bool → Bool) (p : ToomBaseSixPhase) :
    ∃ g, toomBaseLeafHeadPlan read p=some g := by
  cases p <;> try exact ⟨_,rfl⟩
  case choose => simp only [toomBaseLeafHeadPlan]; split <;> exact ⟨_,rfl⟩
  case add b p => cases p <;> exact ⟨_,rfl⟩
  case delay p => cases p <;> simp only [toomBaseLeafHeadPlan] <;> (try split) <;> exact ⟨_,rfl⟩
  case copy p => cases p <;> simp only [toomBaseLeafHeadPlan] <;> (try split) <;> exact ⟨_,rfl⟩
  case wipe p lanes => cases p <;> simp only [toomBaseLeafHeadPlan] <;> (try split) <;> exact ⟨_,rfl⟩

private def toomFixedBaseRowRails {k : Nat} (r : FlatResumeRails k) (g : ToomFixedBaseRow k) :
    FlatResumeRails k :=
  ⟨fun j => reciprocalHighHeadApply (g.moves j) (r.ordinary j),r.frame,r.depth⟩

private def toomFixedBaseInstruction {k : Nat} (g : ToomFixedBaseRow k) (read : FlatResumeLane k → Bool) :
    FlatResumeLane k → Option (Bool × ContinuationBitMove)
  | .inl (j,v) => reciprocalHighHeadInstruction (g.moves j) (fun u => read (.inl (j,u))) v
  | _ => none

structure ToomFixedBaseState (k n : Nat) where
  phase : ToomFixedBaseControl
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

/-- Apply the original fixed six-pair head plan on the same numbered
tapes as the front and return dispatcher. There is no comparison
execution or new arithmetic table. -/
def toomFixedBaseTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBaseState k n) :
    ToomFixedBaseState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let g := toomFixedBaseRow s.layout read s.phase
  (⟨g.next,s.layout,toomFixedApplyRow number s.tapes
    (fun i => (toomFixedScheduleRole b i).bind (toomFixedBaseInstruction g read))⟩,[])

def toomFixedBaseEncode {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedBaseControl) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedBaseState k n :=
  ⟨p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

private theorem toomFixedBaseTickRow {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomFixedBaseControl) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let g := toomFixedBaseRow a (flatResumeRead r) p
    toomFixedBaseTick b number (toomFixedBaseEncode b number park p a r)=
      (toomFixedBaseEncode b number park g.next a (toomFixedBaseRowRails r g),[]) := by
  intro g
  have Read : (fun j => ((toomFixedBaseEncode b number park p a r).tapes
      (number.symm (toomFixedScheduleWire b j))).head)=flatResumeRead r :=
    toomFixedScheduleReadEncode b number park (.readback a .interpolate) r
  unfold toomFixedBaseTick
  rw [Read]
  change ((⟨g.next,a,_⟩ : ToomFixedBaseState k n),[]) = ((⟨g.next,a,_⟩ : ToomFixedBaseState k n),[])
  congr 2
  exact toomFixedMappedRow_eq b number park (.readback a .interpolate) r
    (toomFixedBaseInstruction g (flatResumeRead r))

private theorem toomFixedBaseLiveLocal {k : Nat} (s : ToomBaseSixState k)
    (V : toomFixedBaseDone s.phase=false) :
    let r : FlatResumeRails k := ⟨s.bank,s.stack,s.depth⟩
    let g := toomFixedBaseRow s.layout (flatResumeRead r) (.run s.phase)
    let t := toomFixedBaseRowRails r g
    ∃ q, g.next=.run q ∧ toomBaseSixTick s=(⟨q,s.layout,t.ordinary,t.frame,t.depth⟩,[]) := by
  intro r g t
  obtain ⟨m,M⟩ := toomFixedBasePlanExists (fun i v => (toomBaseSixCell s i v).current) s.phase
  have M' : toomBaseLeafHeadPlan (fun i v => flatResumeRead r (.inl (toomBaseSixRole s.layout i,v))) s.phase=
      some m := M
  have E : g=⟨.run m.phase,toomFixedBaseMove s.layout m.moves⟩ := by
    simp only [g,toomFixedBaseRow,V,Bool.false_eq_true,ite_false,M']
  refine ⟨m.phase,by rw [E],?_⟩
  rw [← toomBaseLeafHeadTick_eq]
  operand_simp [toomBaseLeafHeadTick,M,toomFixedBaseInstall]
  dsimp only [t]
  rw [E]
  rfl

private theorem toomFixedBaseAmbientLeaf {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k)
    (r : FlatResumeRails k) (p : ToomBaseSixPhase) (V : toomFixedBaseDone p=false) :
    let s := toomFixedBackendMounted b park (.baseRun p) a r
    let t := toomBaseSixTick ⟨p,a,r.ordinary,r.frame,r.depth⟩
    toomFullAmbientTick hk H b s=
      (toomFixedBackendMounted b park (.baseRun t.1.phase) t.1.layout ⟨t.1.bank,t.1.stack,t.1.depth⟩,t.2) := by
  intro s t
  have Read : (fun i => s.bank (b.wire i))=r.ordinary := by
    funext j
    change (match b.role (b.wire j) with | some i => r.ordinary i | none => park (b.wire j))=_
    rw [b.selected]
  have Park (j : Lane) (N : b.role j=none) : s.bank j=park j := by
    change (match b.role j with | some i => r.ordinary i | none => park j)=_
    rw [N]
  have Finish :
      (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomLeafHeadWrite) b s t.1=
        toomFixedBackendMounted b park (.baseRun t.1.phase) t.1.layout ⟨t.1.bank,t.1.stack,t.1.depth⟩ := by
    operand_simp [priv FactorizationAlgebra.MountedReciprocalBatchToomTrial toomLeafHeadWrite,toomFixedBackendMounted]
    congr 1
    funext j
    change (match b.role j with | some i => t.1.bank i | none => s.bank j)=
      (match b.role j with | some i => t.1.bank i | none => park j)
    cases J : b.role j
    · simpa only [J] using Park j J
    · rfl
  rw [← toomFullAmbientLeafHeadTick_eq,← Finish]
  have S : toomFullAmbientLeafHeadTick hk H b s=
      let u := toomBaseLeafHeadTick ⟨p,a,(fun i => s.bank (b.wire i)),r.frame,r.depth⟩
      ((fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial toomLeafHeadWrite) b s u.1,u.2) := by
    cases p <;> try rfl
    case wipe p e => cases p <;> first | rfl | contradiction
  rw [S,Read,toomBaseLeafHeadTick_eq]

private theorem toomFixedBaseOriginalRails {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomFixedBaseControl) (Live : p≠.probe) :
    let s := toomFixedBackendMounted b park (toomFixedBaseOrigin p) a r
    let g := toomFixedBaseRow a (flatResumeRead r) p
    toomFullAmbientTick hk H b s=
      (toomFixedBackendMounted b park (toomFixedBaseOrigin g.next) a (toomFixedBaseRowRails r g),[]) := by
  intro s g
  have Read (q : ToomAmbientRootPhase k) :
      toomAmbientRootRead b (toomFixedBackendMounted b park q a r)=⟨q,a,r.ordinary,r.frame,r.depth⟩ := by
    unfold toomAmbientRootRead toomFixedBackendMounted
    congr 1
    funext j
    change (match b.role (b.wire j) with | some i => r.ordinary i | none => park (b.wire j))=_
    rw [b.selected]
  have Stationary (i o : ToomAmbientRootPhase k)
      (R : (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick)
        hk H ⟨i,a,r.ordinary,r.frame,r.depth⟩=(⟨o,a,r.ordinary,r.frame,r.depth⟩,[])) :
      toomFullAmbientTick hk H b (toomFixedBackendMounted b park i a r)=
        (toomFixedBackendMounted b park o a r,[]) := by
    unfold toomFullAmbientTick
    operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue,Read,R]
    operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite,toomFixedBackendMounted]
    congr 2
    funext j
    cases E : b.role j <;> rfl
  cases p with
  | probe => contradiction
  | enter => exact Stationary .base (.baseRun (.seed .left)) rfl
  | run p =>
    cases V : toomFixedBaseDone p with
    | true =>
      have P : ∃ e, p=.wipe .ready e := by
        cases p <;> try contradiction
        case wipe p e => cases p <;> first | contradiction | exact ⟨_,rfl⟩
      obtain ⟨e,rfl⟩ := P
      exact Stationary (.baseRun (.wipe .ready e)) (.baseDepth .probe) rfl
    | false =>
      obtain ⟨q,Q,T⟩ := toomFixedBaseLiveLocal (⟨p,a,r.ordinary,r.frame,r.depth⟩ : ToomBaseSixState k) V
      have A := toomFixedBaseAmbientLeaf hk H b park a r p V
      rw [T] at A
      change g.next=.run q at Q
      exact Q ▸ A


/-- Seed admission, all live arithmetic, and the actual final
stationary transfer to the already-compiled unary return. Each row
costs exactly one original ambient step, with the old carriers. -/
theorem toomFixedBaseOriginalTick_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k)
    (p : ToomFixedBaseControl) (Live : p≠.probe) :
    let s := toomFixedBackendMounted b park (toomFixedBaseOrigin p) a r
    let g := toomFixedBaseRow a (flatResumeRead r) p
    ∃ out, toomFullAmbientTick hk H b s=
        (toomFixedBackendMounted b park (toomFixedBaseOrigin g.next) a out,[]) ∧
      toomFixedBaseTick b number (toomFixedBaseEncode b number park p a r)=
        (toomFixedBaseEncode b number park g.next a out,[]) := by
  intro s g
  exact ⟨_, toomFixedBaseOriginalRails hk H b park a r p Live,
    toomFixedBaseTickRow b number park p a r⟩

/-- The issued cutoff and the base seed are adjacent controls of
the same physical bank, not a reconstruction of selected inputs. -/
def toomFixedScheduleFrontPort {k n : Nat} (s : ToomFixedScheduleState k n) :
    Option (ToomFixedFrontState k n) :=
  match s.control with
  | .cutoff a (.issued q) => some ⟨.childIssued a q,a,s.tapes⟩
  | _ => none

def toomFixedFrontBasePort {k n : Nat} (s : ToomFixedFrontState k n) :
    Option (ToomFixedBaseState k n) :=
  match s.phase with
  | .base => some ⟨.enter,s.layout,s.tapes⟩
  | _ => none

/-- The genuine issued-base front consumes its existing stationary
tick before the ordinary base seed gate can run. -/
theorem toomFixedScheduleIssuedBaseGate {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let start := toomFixedScheduleEncode b number park (.cutoff a (.issued true)) r
    let finish := toomFixedFrontEncode b number park .base a r
    (toomFixedScheduleFrontPort start).map (toomFixedFrontTick hk b number)=some (finish,[]) ∧
    toomFixedFrontBasePort finish=some (toomFixedBaseEncode b number park .enter a r) := by
  intro start finish
  refine ⟨?_,rfl⟩
  change some (toomFixedFrontTick hk b number
    (toomFixedFrontEncode b number park (.childIssued a true) a r))=some (finish,[])
  exact congrArg some (toomFixedFrontTickPlan hk b number park (.childIssued a true) a r ⟨.base,fun _ => .stay⟩ rfl)

def toomFixedBaseReturnPort {k n : Nat} (s : ToomFixedBaseState k n) :
    Option (ToomFixedReturnState k n) :=
  match s.phase with
  | .probe => some ⟨.depth false .probe,s.layout,s.tapes⟩
  | _ => none

theorem toomFixedBaseReturnPort_eq {k n : Nat} {Lane : Type}
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomFixedBaseReturnPort (toomFixedBaseEncode b number park .probe a r)=
      some (toomFixedReturnEncode b number park (.depth false .probe) a r) := rfl

/-- Transfer an actual measured six-pair run. Its old ready state
is absorbing locally, so only first arrival is used. Add one seed
admission and one ready-to-probe tick; neither reads another pair. -/
theorem toomFixedBaseReachedProbe {k n : Nat} {Lane : Type}
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) {s t : ToomBaseSixState k} {cap : Nat}
    (Start : s.phase=.seed .left) (End : ∃ e, t.phase=.wipe .ready e)
    (Run : ChargedSegment toomBaseSixTick s t [] cap) :
    ChargedSegment (toomFixedBaseTick b number)
      (toomFixedBaseEncode b number park .enter s.layout ⟨s.bank,s.stack,s.depth⟩)
      (toomFixedBaseEncode b number park .probe t.layout ⟨t.bank,t.stack,t.depth⟩) [] (1+cap+1) := by
  let enc (u : ToomBaseSixState k) :=
    toomFixedBaseEncode b number park (.run u.phase) u.layout ⟨u.bank,u.stack,u.depth⟩
  let tick := toomFixedBaseTick b number
  have Step (u : ToomBaseSixState k) (_ : True) (L : toomFixedBaseDone u.phase=false) :
      tick (enc u)=(enc (toomBaseSixTick u).1,(toomBaseSixTick u).2) := by
    obtain ⟨q,Q,E⟩ := toomFixedBaseLiveLocal u L
    change toomFixedBaseTick b number
      (toomFixedBaseEncode b number park (.run u.phase) u.layout ⟨u.bank,u.stack,u.depth⟩)=_
    rw [toomFixedBaseTickRow,E,Q]
  have Idle (u : ToomBaseSixState k) (_ : True) (L : toomFixedBaseDone u.phase=true) :
      toomBaseSixTick u=(u,[]) :=
    (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry rootBaseDoneIdle) u L
  obtain ⟨m,M,E⟩ := Run
  obtain ⟨n,N,B⟩ := toomFixedOperandSegmentLift toomBaseSixTick tick enc (fun _ => True)
    (fun u => toomFixedBaseDone u.phase) (fun _ _ => trivial) Idle Step (by trivial) E
  have P₁ : ChargedSegment tick
      (toomFixedBaseEncode b number park .enter s.layout ⟨s.bank,s.stack,s.depth⟩) (enc s) [] 1 := by
    refine ⟨1,le_rfl,?_⟩
    have T : tick (toomFixedBaseEncode b number park .enter s.layout ⟨s.bank,s.stack,s.depth⟩)=(enc s,[]) := by
      unfold tick enc
      rw [toomFixedBaseTickRow,Start]
      rfl
    simp only [execute.eq_2,execute.eq_1,T,List.nil_append]
  have P₂ : ChargedSegment tick (enc s) (enc t) [] cap := ⟨n,le_trans N M,B⟩
  have P₃ : ChargedSegment tick (enc t)
      (toomFixedBaseEncode b number park .probe t.layout ⟨t.bank,t.stack,t.depth⟩) [] 1 := by
    obtain ⟨e,R⟩ := End
    refine ⟨1,le_rfl,?_⟩
    have T : tick (enc t)=(toomFixedBaseEncode b number park .probe t.layout ⟨t.bank,t.stack,t.depth⟩,[]) := by
      unfold tick enc
      rw [toomFixedBaseTickRow,R]
      rfl
    simp only [execute.eq_2,execute.eq_1,T,List.nil_append]
  simpa only [List.nil_append] using (P₁.join P₂).join P₃


private abbrev ToomFixedBaseCode :=
  Fin 3 ⊕ Fin 5 ⊕ (Σ b : Bool, SignedBitPhase (flatBaseMixedRate b)) ⊕ Fin 4 ⊕ Fin 5 ⊕
    (Bool × (Fin 4 → Fin 5))

private def toomFixedBaseSeedCode : FlatBaseSeedPhase → Fin 5
  | .left => 0 | .right => 1 | .back => 2 | .probe => 3 | .ready => 4

private def toomFixedBaseLaneCode : FlatBaseWipeLanePhase → Fin 5
  | .gather => 0 | .erase => 1 | .rewindStart => 2 | .rewind => 3 | .ready => 4

private def toomFixedBaseLaneDecode (i : Fin 5) : FlatBaseWipeLanePhase :=
  match i.val with | 0 => .gather | 1 => .erase | 2 => .rewindStart | 3 => .rewind | _ => .ready

private def toomFixedBaseDelayCode : FlatBaseDelayPhase → Fin 4
  | .seek => 0 | .back => 1 | .probe => 2 | .ready => 3

private def toomFixedBaseCopyCode : FlatBaseCopyPhase → Fin 5
  | .copy => 0 | .back => 1 | .probe => 2 | .ready => 3 | .wipe => 4

private def toomFixedBaseCode : ToomFixedBaseControl → ToomFixedBaseCode
  | .enter => .inl 0
  | .probe => .inl 1
  | .run .choose => .inl 2
  | .run (.seed p) => .inr (.inl (toomFixedBaseSeedCode p))
  | .run (.add b p) => .inr (.inr (.inl ⟨b,p⟩))
  | .run (.delay p) => .inr (.inr (.inr (.inl (toomFixedBaseDelayCode p))))
  | .run (.copy p) => .inr (.inr (.inr (.inr (.inl (toomFixedBaseCopyCode p)))))
  | .run (.wipe p e) => .inr (.inr (.inr (.inr (.inr
      ((match p with | .wipe => false | .ready => true),fun i => toomFixedBaseLaneCode (e i))))))

private def toomFixedBaseDecode : ToomFixedBaseCode → ToomFixedBaseControl
  | .inl i => match i.val with | 0 => .enter | 1 => .probe | _ => .run .choose
  | .inr (.inl i) => .run (.seed (match i.val with
      | 0 => .left | 1 => .right | 2 => .back | 3 => .probe | _ => .ready))
  | .inr (.inr (.inl ⟨b,p⟩)) => .run (.add b p)
  | .inr (.inr (.inr (.inl i))) => .run (.delay (match i.val with
      | 0 => .seek | 1 => .back | 2 => .probe | _ => .ready))
  | .inr (.inr (.inr (.inr (.inl i)))) => .run (.copy (match i.val with
      | 0 => .copy | 1 => .back | 2 => .probe | 3 => .ready | _ => .wipe))
  | .inr (.inr (.inr (.inr (.inr (b,e))))) =>
      .run (.wipe (if b then .ready else .wipe) (fun i => toomFixedBaseLaneDecode (e i)))

set_option linter.style.haveILetI false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Fixed-arithmetic controls store a multiplier bit, its finite
carry, or the four parallel wipe statuses, not input width. -/
theorem toomFixedBaseReadFinite (k n : Nat) :
    Finite (ToomFixedBaseControl × ToomRoleLayout k × (Fin n → Bool)) := by
  letI (b : Bool) : Finite (SignedBitPhase (flatBaseMixedRate b)) := by
    obtain ⟨enc,dec,E⟩ := signedBitControl_finite (flatBaseMixedRate b)
    exact Finite.of_injective enc (show Function.LeftInverse dec enc from E).injective
  have E : Function.LeftInverse toomFixedBaseDecode toomFixedBaseCode := by
    intro c
    cases c <;> try rfl
    rename_i c
    cases c <;> try rfl
    case seed p => cases p <;> rfl
    case delay p => cases p <;> rfl
    case copy p => cases p <;> rfl
    case wipe p e =>
      have A : (fun i => toomFixedBaseLaneDecode (toomFixedBaseLaneCode (e i)))=e := by
        funext i
        cases e i <;> rfl
      cases p <;> simp only [toomFixedBaseCode,toomFixedBaseDecode,ite_true,ite_false,Bool.false_eq_true,A]
  have : Finite ToomFixedBaseControl := Finite.of_injective toomFixedBaseCode E.injective
  infer_instance


/-- The unified product program chooses one of the existing
finite head plans. Tags and role permutations belong to control;
occupied words, cursors and arbitrarily old frames stay on the
one numbered tape family. -/
inductive ToomFixedProductControl (k : Nat) (hk : 0<k) where
  | front (p : ToomFixedFrontControl k)
  | operands (p : ToomFixedOperandControl k hk)
  | schedule (p : FlatResumeControl k)
  | base (p : ToomFixedBaseControl)
  | backend (p : ToomAmbientBackendControl k)
  | returning (p : ToomFixedReturnControl k)
  | readback (a : ToomRoleLayout k)
  | gate (p : FlatFirstChildGate)

private def toomFixedProductOf {k : Nat} (hk : 0<k) : ToomAmbientRootPhase k → ToomFixedProductControl k hk
  | .enter => .front .enter
  | .cutoff p => .front (.cutoff p)
  | .child (.cutoff a (.issued q)) => .front (.childIssued a q)
  | .left p => .front (.left p)
  | .tail p => .front (.tail p)
  | .fan => .front .fan
  | .fanRun p q => .front (.fanRun p q)
  | .operand p => .front (.operand p)
  | .leftSites j p q => .operands (.initial j p q)
  | .bilateral _ p => .operands (.bilateral p)
  | .childGate .rightReady => .operands .rightReady
  | .childGate .childrenChoose => .operands .childrenChoose
  | .childGate p => .gate p
  | .child (.readTag p) => .returning (.resume (.readTag p))
  | .child (.attach j a) => .returning (.resume (.attach j a))
  | .child (.readback a .interpolate) => .readback a
  | .child p => .schedule p
  | .base => .base .enter
  | .baseRun p => .base (.run p)
  | .baseDepth p => .returning (.depth false p)
  | .basePop p => .returning (.pop p)
  | .egress (.probe p) => .returning (.depth true p)
  | .egress p => .backend p

private structure ToomFixedProductRow (k : Nat) where
  phase : ToomAmbientRootPhase k
  layout : ToomRoleLayout k
  instruction : FlatResumeLane k → Option (Bool × ContinuationBitMove) := fun _ => none

private def toomFixedProductGate {k : Nat} (hk : 0<k) (a : ToomRoleLayout k) :
    FlatFirstChildGate → ToomFixedProductRow k
  | .rightReady => ⟨.childGate .childrenChoose,a,fun _ => none⟩
  | .childrenChoose =>
    ⟨.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) a),a,fun _ => none⟩
  | .roleChoose => ⟨.childGate .callSite,a,fun _ => none⟩
  | .callSite => ⟨.childGate .frame,toomChildRoleLayout a (flatOperandFirstPoint hk),fun _ => none⟩
  | .saved => ⟨.childGate .packet,a,fun _ => none⟩
  | .packet => ⟨.childGate .request,a,fun _ => none⟩
  | .frame => ⟨.childGate .frame,a,fun _ => none⟩
  | .request => ⟨.childGate .request,a,fun _ => none⟩

private def toomFixedProductBackend {k : Nat} (a : ToomRoleLayout k) (read : FlatResumeLane k → Bool)
    (p : ToomAmbientBackendControl k) : ToomFixedProductRow k :=
  let g := toomFixedBackendRow a read p
  ⟨.egress g.next,a,toomFixedBackendInstruction g read⟩

private def toomFixedProductRow {k : Nat} (hk : 0<k) (H : 1<k) (a : ToomRoleLayout k)
    (read : FlatResumeLane k → Bool) : ToomFixedProductControl k hk → ToomFixedProductRow k
  | .front p =>
    let origin := toomFixedFrontOrigin hk p
    match toomFrontHeadPlan hk a (fun j v => read (.inl (j,v))) origin with
    | some g => ⟨g.phase,a,toomFixedFrontInstruction g read⟩
    | none => ⟨origin,a,fun _ => none⟩
  | .operands p =>
    let g := toomFixedOperandRow H a (fun j v => read (.inl (j,v))) p
    ⟨toomFixedOperandOrigin a g.next,a,toomFixedOperandInstruction g read⟩
  | .schedule p =>
    let g := flatResumePlan read p
    ⟨.child g.next,(fixed_pop_origin frameResumeLayout) g.next,flatResumePortInstruction g read⟩
  | .base p =>
    let g := toomFixedBaseRow a read p
    ⟨toomFixedBaseOrigin g.next,a,toomFixedBaseInstruction g read⟩
  | .backend p => toomFixedProductBackend a read p
  | .readback _ => toomFixedProductBackend a read (.entered .interpolate)
  | .returning p =>
    let g := toomFixedReturnRow a read p
    ⟨toomFixedReturnControlOrigin g.next,g.layout,g.instruction⟩
  | .gate p => toomFixedProductGate hk a p

structure ToomFixedProductState (k n : Nat) (hk : 0<k) where
  control : ToomFixedProductControl k hk
  layout : ToomRoleLayout k
  tapes : Fin n → Turing.Tape Bool

/-- Select exactly one existing head plan and apply one standard
simultaneous row. A phase change merely retags its result, without
a second tape application, admission delay or bank reconstruction. -/
def toomFixedProductTick {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedProductState k n hk) :
    ToomFixedProductState k n hk × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let g := toomFixedProductRow hk H s.layout read s.control
  (⟨toomFixedProductOf hk g.phase,g.layout,toomFixedApplyRow number s.tapes
    (fun j => (toomFixedScheduleRole b j).bind g.instruction)⟩,[])

private def toomFixedProductEncode {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (park : Lane → BaseBitPair)
    (p : ToomAmbientRootPhase k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    ToomFixedProductState k n hk :=
  ⟨toomFixedProductOf hk p,a,(toomFixedScheduleEncode b number park (.readback a .interpolate) r).tapes⟩

/-- Comparison of the full original board with its standard tape
representation. It is not called by the product transition. -/
def toomFixedProductAmbient {k n : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomAmbientRootState k Lane) :
    ToomFixedProductState k n hk :=
  toomFixedProductEncode hk b number s.bank s.phase s.layout ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩

private theorem toomFixedProductStandardRow {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    let g := toomFixedProductRow hk H a (flatResumeRead r) (toomFixedProductOf hk p)
    toomFixedProductTick hk H b number (toomFixedProductEncode hk b number park p a r)=
      (toomFixedProductEncode hk b number park g.phase g.layout (toomReturnPhysicalRails r g.instruction),[]) := by
  intro g
  have Read : (fun j => ((toomFixedProductEncode hk b number park p a r).tapes
      (number.symm (toomFixedScheduleWire b j))).head)=flatResumeRead r :=
    toomFixedScheduleReadEncode b number park (.readback a .interpolate) r
  unfold toomFixedProductTick
  rw [Read]
  change ((⟨toomFixedProductOf hk g.phase,g.layout,_⟩ : ToomFixedProductState k n hk),[]) =
    ((⟨toomFixedProductOf hk g.phase,g.layout,_⟩ : ToomFixedProductState k n hk),[])
  congr 2
  exact toomFixedMappedRow_eq b number park (.readback a .interpolate) r g.instruction


private theorem toomFixedProductMountedRead {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k) (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomAmbientRootRead b (toomFixedBackendMounted b park p a r)=⟨p,a,r.ordinary,r.frame,r.depth⟩ := by
  unfold toomAmbientRootRead toomFixedBackendMounted
  congr 1
  funext j
  change (match b.role (b.wire j) with | some i => r.ordinary i | none => park (b.wire j))=_
  rw [b.selected]

private def toomFixedProductRowCorrect {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (g : ToomFixedProductRow k) : Prop :=
  toomFullAmbientTick hk H b (toomFixedBackendMounted b park p a r)=
    (toomFixedBackendMounted b park g.phase g.layout (toomReturnPhysicalRails r g.instruction),[])

private theorem toomFixedProductLiftLocal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (g : ToomFixedProductRow k)
    (E : (fixed_operand_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick)
      hk H ⟨p,a,r.ordinary,r.frame,r.depth⟩=
        let t := toomReturnPhysicalRails r g.instruction
        (⟨g.phase,g.layout,t.ordinary,t.frame,t.depth⟩,[])) :
    toomFixedProductRowCorrect hk H b park p a r g := by
  unfold toomFixedProductRowCorrect toomFullAmbientTick
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue,
    toomFixedProductMountedRead,E]
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite,toomFixedBackendMounted]
  congr 2
  funext j
  cases J : b.role j <;> rfl

private theorem toomFixedProductFrontOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : toomFixedFrontActive p=true) :
    toomFixedProductRowCorrect hk H b park p a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.front (toomFixedFrontOf p))) := by
  obtain ⟨g,G⟩ := toomFixedFrontPlanActive hk a (fun j v => (r.ordinary j v).current) p V
  have P : toomFrontHeadPlan hk a (fun j v => flatResumeRead r (.inl (j,v)))
      (toomFixedFrontOrigin hk (toomFixedFrontOf p))=some g := by
    rw [toomFixedFrontActiveOrigin hk p V]
    exact G
  have S := (fixed_operand_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial frontHeadPlanStage)
    hk a (fun j v => (r.ordinary j v).current) p g G
  have E := toomFixedFrontLocalPlan hk ⟨p,a,r.ordinary,r.frame,r.depth⟩ g G
  simp only [toomFixedProductRow,P]
  apply toomFixedProductLiftLocal
  operand_simp [priv FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick]
  change (match toomAmbientStage p with | .front => _ | .bilateral => _ | .returning => _)=_
  rw [S,E]
  rfl

private theorem toomFixedProductOperandsOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : toomFixedOperandActive p=true) :
    toomFixedProductRowCorrect hk H b park p a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.operands (toomFixedOperandOf hk p))) :=
  toomFixedProductLiftLocal hk H b park p a r _ (toomFixedOperandLocalRow hk H ⟨p,a,r.ordinary,r.frame,r.depth⟩ V)

private theorem toomFixedProductScheduleOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : FlatResumeControl k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : toomAmbientChildScheduleActive p=true) :
    toomFixedProductRowCorrect hk H b park (.child p) a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.schedule p)) := by
  let s := toomFixedBackendMounted b park (.child p) a r
  let g := flatResumePlan (flatResumeRead r) p
  let j : ToomAmbientFrameHeadPlan k := ⟨.child g.next,(fixed_pop_origin frameResumeLayout) g.next,g⟩
  change toomFullAmbientTick hk H b ⟨.child p,a,s.bank,r.frame,r.depth⟩=
    (toomFixedBackendMounted b park j.phase j.layout
      (toomReturnPhysicalRails r (flatResumePortInstruction g (flatResumeRead r))),[])
  rw [← toomAmbientChildScheduleHeadTick_eq hk H b a s.bank r.frame r.depth p V,toomReturnPhysicalResumeRails]
  change toomAmbientChildScheduleHeadTick b s p=(toomFixedBackendMounted b park j.phase j.layout (flatResumeApply r g),[])
  unfold toomAmbientChildScheduleHeadTick
  rw [toomFixedReturnFrameRails]
  exact congrArg (fun u => (u,[])) (toomFixedReturnFrameInstall b park (.child p) a r j)

private theorem toomFixedProductBaseOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomFixedBaseControl)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : p≠.probe) :
    toomFixedProductRowCorrect hk H b park (toomFixedBaseOrigin p) a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.base p)) :=
  toomFixedBaseOriginalRails hk H b park a r p V

private theorem toomFixedProductBackendOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientBackendControl k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : ∀ q, p≠.probe q) :
    toomFixedProductRowCorrect hk H b park (.egress p) a r
      (toomFixedProductBackend a (flatResumeRead r) p) := by
  obtain ⟨g,G⟩ := toomFixedBackendPlanSome a (fun i v => (r.ordinary i v).current) p V
  unfold toomFixedProductRowCorrect toomFixedProductBackend
  rw [toomFixedBackendRowArithmetic a r p g G]
  exact toomFixedBackendArithmeticOriginal hk H b park a r p g G

private theorem toomFixedProductCompletedChildren {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (l a : ToomRoleLayout k)
    (r : FlatResumeRails k) :
    toomFixedProductRowCorrect hk H b park (.child (.readback l .interpolate)) a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.readback l)) :=
  toomFixedProductBackendOriginal hk H b park (.entered .interpolate) a r (by intro q E; cases E)

private theorem toomFixedProductReturnOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomFixedReturnControl k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) (V : toomFixedReturnIsActive p=true) :
    toomFixedProductRowCorrect hk H b park (toomFixedReturnControlOrigin p) a r
      (toomFixedProductRow hk H a (flatResumeRead r) (.returning p)) :=
  toomFixedReturnOriginalRails hk H b park a r p V

private theorem toomFixedProductGateOriginal {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : FlatFirstChildGate)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomFixedProductRowCorrect hk H b park (.childGate p) a r (toomFixedProductGate hk a p) := by
  apply toomFixedProductLiftLocal
  cases p <;> rfl

set_option maxHeartbeats 1300000 in
private theorem toomFixedProductOriginalRow {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (park : Lane → BaseBitPair) (p : ToomAmbientRootPhase k)
    (a : ToomRoleLayout k) (r : FlatResumeRails k) :
    toomFixedProductRowCorrect hk H b park p a r
      (toomFixedProductRow hk H a (flatResumeRead r) (toomFixedProductOf hk p)) := by
  have Front q (R : toomFixedFrontActive q=true) := toomFixedProductFrontOriginal hk H b park q a r R
  have Operands q (R : toomFixedOperandActive q=true) := toomFixedProductOperandsOriginal hk H b park q a r R
  have Schedule q (R : toomAmbientChildScheduleActive q=true) := toomFixedProductScheduleOriginal hk H b park q a r R
  have Base q (R : q≠.probe) := toomFixedProductBaseOriginal hk H b park q a r R
  have Return q (R : toomFixedReturnIsActive q=true) := toomFixedProductReturnOriginal hk H b park q a r R
  cases p <;> try exact Front _ rfl
  all_goals try exact Operands _ rfl
  case base => exact Base .enter (by intro E; cases E)
  case baseRun q => exact Base (.run q) (by intro E; cases E)
  case baseDepth q => exact Return (.depth false q) rfl
  case basePop q => exact Return (.pop q) rfl
  case childGate q =>
    cases q <;> first | exact Operands _ rfl | exact toomFixedProductGateOriginal hk H b park _ a r
  case child q =>
    cases q with
    | readTag p => exact Return (.resume (.readTag p)) rfl
    | attach i l => exact Return (.resume (.attach i l)) rfl
    | choose c l => exact Schedule (.choose c l) rfl
    | gates t p l => exact Schedule (.gates t p l) rfl
    | saving t l p => exact Schedule (.saving t l p) rfl
    | cutoff l p => cases p <;> first | exact Front _ rfl | exact Schedule _ rfl
    | readback l p => cases p <;> first
      | exact Schedule _ rfl
      | exact toomFixedProductCompletedChildren hk H b park l a r
  case egress q =>
    cases q <;> first
      | exact Return (.depth true _) rfl
      | exact toomFixedProductBackendOriginal hk H b park _ a r (by intro _ E; cases E)


private theorem toomFixedProductMountedSelf {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) :
    toomFixedBackendMounted b s.bank s.phase s.layout ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩=s := by
  rcases s with ⟨p,a,bank,z,d⟩
  unfold toomFixedBackendMounted
  congr 1
  funext j
  change (match b.role j with | some i => bank (b.wire i) | none => bank j)=bank j
  cases E : b.role j with
  | none => rfl
  | some i => exact congrArg bank (b.exactRole E).symm

/-- The selected finite row acts on the original common ambient
step for every phase, including terminal readback, occupied cutoff
and saved-frame continuation. No path is given a free handoff tick. -/
theorem toomFixedProductStep_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) :
    let t := toomFullAmbientTick hk H b s
    toomFixedProductTick hk H b number (toomFixedProductAmbient hk b number s)=
      (toomFixedProductAmbient hk b number t.1,t.2) := by
  intro t
  let r : FlatResumeRails k := ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩
  let g := toomFixedProductRow hk H s.layout (flatResumeRead r) (toomFixedProductOf hk s.phase)
  let r' := toomReturnPhysicalRails r g.instruction
  let out := toomFixedBackendMounted b s.bank g.phase g.layout r'
  have O : t=(out,[]) := by
    have E := toomFixedProductOriginalRow hk H b s.bank s.phase s.layout r
    change toomFullAmbientTick hk H b (toomFixedBackendMounted b s.bank s.phase s.layout r)=(out,[]) at E
    rw [toomFixedProductMountedSelf] at E
    exact E
  change toomFixedProductTick hk H b number (toomFixedProductEncode hk b number s.bank s.phase s.layout r)=_
  rw [O,toomFixedProductStandardRow]
  have B : (fun i => out.bank (b.wire i))=r'.ordinary := by
    funext j
    change (match b.role (b.wire j) with | some i => r'.ordinary i | none => s.bank (b.wire j))=_
    rw [b.selected]
  change (toomFixedProductEncode hk b number s.bank g.phase g.layout r',[])=
    (toomFixedProductEncode hk b number out.bank g.phase g.layout
      ⟨fun i => out.bank (b.wire i),r'.frame,r'.depth⟩,[])
  rw [B]
  have E := toomFixedFrontParkedCongr b number s.bank out.bank .first g.layout r' (by
    intro j J
    change _=(match b.role j with | some i => r'.ordinary i | none => s.bank j)
    rw [J])
  exact congrArg (fun u : ToomFixedFrontState k n =>
    ((⟨toomFixedProductOf hk g.phase,g.layout,u.tapes⟩ : ToomFixedProductState k n hk),([] : List Bool))) E

/-- One induction transports any original run, including arbitrary
recursive activations and their real charged stack steps. This is
the common product, not the surrounding reciprocal batch. -/
theorem toomFixedProductExecute_eq {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (m : Nat) (s : ToomAmbientRootState k Lane) :
    let t := execute (toomFullAmbientTick hk H b) m s
    execute (toomFixedProductTick hk H b number) m (toomFixedProductAmbient hk b number s)=
      (toomFixedProductAmbient hk b number t.1,t.2) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [execute.eq_2,toomFixedProductStep_eq,ih]

theorem toomFixedProductCharged {k n : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    {s t : ToomAmbientRootState k Lane} {bits : List Bool} {cap : Nat}
    (Run : ChargedSegment (toomFullAmbientTick hk H b) s t bits cap) :
    ChargedSegment (toomFixedProductTick hk H b number)
      (toomFixedProductAmbient hk b number s) (toomFixedProductAmbient hk b number t) bits cap := by
  obtain ⟨m,M,E⟩ := Run
  refine ⟨m,M,?_⟩
  rw [toomFixedProductExecute_eq,E]


private def toomFixedProductDone {k : Nat} {hk : 0<k} : ToomFixedProductControl k hk → Bool
  | .returning (.depth _ (.retained none)) => true
  | _ => false

private def toomAmbientProductDone {k : Nat} : ToomAmbientRootPhase k → Bool
  | .baseDepth (.retained none) | .egress (.probe (.retained none)) => true
  | _ => false

private theorem toomFixedProductDone_eq {k : Nat} (hk : 0<k) (p : ToomAmbientRootPhase k) :
    toomFixedProductDone (toomFixedProductOf hk p)=toomAmbientProductDone p := by
  cases p <;> try rfl
  case childGate p => cases p <;> rfl
  case child p =>
    cases p <;> try rfl
    case cutoff l q => cases q <;> rfl
    case readback l q => cases q <;> rfl
  case baseDepth p =>
    cases p <;> try rfl
    case retained p => cases p <;> rfl
  case egress p =>
    cases p <;> try rfl
    case probe p =>
      cases p <;> try rfl
      case retained p => cases p <;> rfl

private theorem toomAmbientProductDone_output {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) (s : ToomAmbientRootState k Lane) :
    toomFullAmbientRootOutput b a s=
      if toomAmbientProductDone s.phase then some (s.bank (b.wire (a (.inl 2)))) else none := by
  rcases s with ⟨p,l,r,z,d⟩
  cases p <;> try rfl
  case baseDepth p =>
    cases p <;> try rfl
    case retained p => cases p <;> rfl
  case egress p =>
    cases p <;> try rfl
    case probe p =>
      cases p <;> try rfl
      case retained p => cases p <;> rfl

/-- At the original blank-depth root exit the result is still the
literal pair of numbered occupied/data tapes, not a readback copy. -/
def toomFixedProductOutput {k n : Nat} {Lane : Type} {hk : 0<k} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (a : ToomRoleLayout k) (s : ToomFixedProductState k n hk) :
    Option (Bool → Turing.Tape Bool) :=
  if toomFixedProductDone s.control then
    some (fun v => s.tapes (number.symm (.inl (b.wire (a (.inl 2)),v))))
  else none

theorem toomFixedProductOutput_eq {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (a : ToomRoleLayout k)
    (s : ToomAmbientRootState k Lane) :
    toomFixedProductOutput b number a (toomFixedProductAmbient hk b number s)=
      (toomFullAmbientRootOutput b a s).map (fun q v => toomStandardBitTape (q v)) := by
  have P (v : Bool) :
      (toomFixedProductAmbient hk b number s).tapes (number.symm (.inl (b.wire (a (.inl 2)),v)))=
        toomStandardBitTape (s.bank (b.wire (a (.inl 2))) v) := by
    change toomStandardBitTape (toomFixedScheduleLane b
      ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩ s.bank (number (number.symm _)))=_
    simp only [Equiv.apply_symm_apply,toomFixedScheduleLane,toomFixedScheduleRole,b.selected,Option.map_some]
    rfl
  unfold toomFixedProductOutput
  change (if toomFixedProductDone (toomFixedProductOf hk s.phase) then some _ else none)=_
  rw [toomFixedProductDone_eq,toomAmbientProductDone_output]
  split <;> simp only [Option.map_none,Option.map_some,funext P]


private abbrev ToomFixedProductCode (k : Nat) (hk : 0<k) :=
  ToomFixedFrontControl k ⊕ ToomFixedOperandControl k hk ⊕ FlatResumeControl k ⊕ ToomFixedBaseControl ⊕
    ToomAmbientBackendControl k ⊕ ToomFixedReturnControl k ⊕ ToomRoleLayout k ⊕ FlatFirstChildGate

private def toomFixedProductCode {k : Nat} {hk : 0<k} : ToomFixedProductControl k hk → ToomFixedProductCode k hk
  | .front p => .inl p
  | .operands p => .inr (.inl p)
  | .schedule p => .inr (.inr (.inl p))
  | .base p => .inr (.inr (.inr (.inl p)))
  | .backend p => .inr (.inr (.inr (.inr (.inl p))))
  | .returning p => .inr (.inr (.inr (.inr (.inr (.inl p)))))
  | .readback a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
  | .gate p => .inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))

private def toomFixedProductDecode {k : Nat} {hk : 0<k} : ToomFixedProductCode k hk → ToomFixedProductControl k hk
  | .inl p => .front p
  | .inr (.inl p) => .operands p
  | .inr (.inr (.inl p)) => .schedule p
  | .inr (.inr (.inr (.inl p))) => .base p
  | .inr (.inr (.inr (.inr (.inl p)))) => .backend p
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .returning p
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .readback a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => .gate p

set_option linter.style.haveILetI false in
/-- Fixed arity and fixed numbered ports give a finite control/read
domain for the unified product. It contains no bounds on tape
contents, recursive depth, or positions of any head. -/
theorem toomFixedProductReadFinite {k : Nat} (hk : 0<k) (n : Nat) :
    Finite (ToomFixedProductControl k hk × ToomRoleLayout k × (Fin n → Bool)) := by
  let a := Equiv.refl (ToomGlobalRole k)
  let zero := fun _ : Fin 0 => false
  letI : Finite (ToomFixedFrontControl k) :=
    @Finite.of_injective _ _ (toomFixedFrontReadFinite k 0) (fun p => (p,a,zero)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite (ToomFixedOperandControl k hk) := @Finite.of_injective _ _ (toomFixedOperandReadFinite (n:=0) hk)
    (fun p => (p,a,zero)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite (FlatResumeControl k) := flatResumeControlFinite k
  letI : Finite ToomFixedBaseControl :=
    @Finite.of_injective _ _ (toomFixedBaseReadFinite k 0) (fun p => (p,a,zero)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite (ToomAmbientBackendControl k) := toomFixedBackendFinite k
  letI : Finite (ToomFixedReturnControl k) :=
    @Finite.of_injective _ _ (toomFixedReturnReadFinite k 0) (fun p => (p,a,zero)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite FlatFirstChildGate := Finite.of_injective
    (fun p => FlatResumeControl.gates ⟨compactToomRoleLayout a,flatOperandFirstPoint hk⟩ p a)
    (fun _ _ E => (FlatResumeControl.gates.inj E).2.1)
  have L : Function.LeftInverse (toomFixedProductDecode (hk:=hk)) toomFixedProductCode := by
    intro p
    cases p <;> rfl
  have : Finite (ToomFixedProductControl k hk) := Finite.of_injective toomFixedProductCode L.injective
  infer_instance


/-- The zipper view and the standard tape have exactly the same
word contents and head. Their only representational difference is
a trailing run of blank bits, quotiented by the standard tape. -/
theorem toomStandardWordTape_eq {t : BaseBitPair} {w : WordHead} (V : WordBitView t w) (v : Bool) :
    toomStandardBitTape (t v)=toomStandardBitTape (wordBitMount w v) := by
  have Expand (l : List Bool) (Z : bitZeroTail l) : l=List.replicate l.length false := by
    induction l with
    | nil => rfl
    | cons h t ih =>
      have A : h=false := Z h (by simp)
      have B : bitZeroTail t := fun b E => Z b (List.mem_cons_of_mem _ E)
      rw [List.length_cons,List.replicate_succ,A,← ih B]
  have Blank (target xs : List Bool) (P : ∃ tail, target=xs++tail ∧ bitZeroTail tail) :
      Turing.ListBlank.mk target=Turing.ListBlank.mk xs := by
    obtain ⟨tail,E,Z⟩ := P
    exact Quotient.sound (Or.inr ⟨tail.length,E.trans (congrArg (xs++·) (Expand tail Z))⟩ : Turing.BlankRel _ _)
  change (⟨(t v).current,Turing.ListBlank.mk (t v).left,Turing.ListBlank.mk (t v).right⟩ :
    Turing.Tape Bool)=⟨wordBitRead w.rest v,Turing.ListBlank.mk (w.past.map (fun b => wordBitCode b v)),
      Turing.ListBlank.mk (w.rest.tail.map (fun b => wordBitCode b v))⟩
  rw [V.current v,Blank _ _ (V.left v),Blank _ _ (V.right v)]


/-- The nonmultiplication controller stores no count, word or cursor.
Its per-stage flags only select the existing head plans. -/
inductive ToomFixedBatchCorrection where
  | count (p : FlatBaseWipeLanePhase) (offset : FlatOperandBitPhase)
  | choose (offset : FlatOperandBitPhase)
  | copy (trial : Bool) (p : FlatOperandBitPhase)
  | work (p : FlatCorrectionBitPhase)
  | clearStart (p : FlatCorrectionBitPhase)
  | clear (p : FlatBaseWipeLanePhase) (work : FlatCorrectionBitPhase)
  | done (offset : FlatOperandBitPhase)
  | bad (offset : FlatOperandBitPhase)
  | rewind (p : FlatBaseWipeLanePhase) (offset : FlatOperandBitPhase)
  | ready (offset : FlatOperandBitPhase)

inductive ToomFixedBatchControl (k : Nat) (hk : 0<k) where
  | product (trial : Bool) (phase : ToomFixedProductControl k hk) (layout : ToomRoleLayout k)
  | high (phase : ReciprocalHighHeadControl)
  | highDone (phase : ReciprocalHighHeadControl)
  | quotient (phase : FlatBaseWipeLanePhase) (high : Bool) (slot : FlatReciprocalShiftBitPhase)
  | legacyIdle
  | correction (phase : ToomFixedBatchCorrection)

structure ToomFixedBatchState (k n : Nat) (hk : 0<k) where
  control : ToomFixedBatchControl k hk
  tapes : Fin n → Turing.Tape Bool

private abbrev FixedBatchWordOps (Lane : Type) := Lane → ReciprocalHighHeadAction

private def fixedBatchAction {Lane : Type} [DecidableEq Lane] :
    List (Lane × ReciprocalHighHeadAction) → FixedBatchWordOps Lane
  | [] => fun _ => .stay
  | (lane,a)::todo => fun j => if j=lane then a else fixedBatchAction todo j

private def fixedBatchPhysical {Lane : Type} [DecidableEq Lane] (bank : Lane → BaseBitPair) :
    List (Lane × ReciprocalHighHeadAction) → Lane → BaseBitPair
  | [] => bank
  | (lane,a)::todo => fun j => if j=lane then reciprocalHighHeadApply a (bank lane) else fixedBatchPhysical bank todo j

private theorem fixedBatchApplyActions {Lane : Type} [DecidableEq Lane] (bank : Lane → BaseBitPair)
    (todo : List (Lane × ReciprocalHighHeadAction)) (j : Lane) :
    reciprocalHighHeadApply (fixedBatchAction todo j) (bank j)=fixedBatchPhysical bank todo j := by
  induction todo with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨l,a⟩
    by_cases E : j=l
    · subst j
      simp only [fixedBatchAction,fixedBatchPhysical,ite_true]
    · simp only [fixedBatchAction,fixedBatchPhysical,ite_eq_right E,ih]

private def fixedBatchTape {k : Nat} {Lane : Type} (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape) :
    ToomFixedScheduleAddr k Lane → ContinuationBitTape
  | .inl (j,v) => bank j v
  | .inr (.inl j) => z j
  | .inr (.inr j) => d j

private def fixedBatchEncode {k n : Nat} {Lane : Type} {hk : 0<k}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p : ToomFixedBatchControl k hk)
    (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) : ToomFixedBatchState k n hk :=
  ⟨p,fun i => toomStandardBitTape (fixedBatchTape bank z d (number i))⟩

private def fixedBatchRead {k n : Nat} {Lane : Type}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (tapes : Fin n → Turing.Tape Bool)
    (j : Lane) (v : Bool) : Bool :=
  (tapes (number.symm (.inl (j,v)))).head

private def fixedBatchWordRow {k n : Nat} {Lane : Type}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (tapes : Fin n → Turing.Tape Bool)
    (action : FixedBatchWordOps Lane) : Fin n → Turing.Tape Bool :=
  toomFixedApplyRow number tapes fun
    | .inl (j,v) => reciprocalHighHeadInstruction (action j) (fixedBatchRead number tapes j) v
    | .inr _ => none

private theorem fixedBatchReadEncode {k n : Nat} {Lane : Type} {hk : 0<k}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p : ToomFixedBatchControl k hk)
    (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) :
    fixedBatchRead number (fixedBatchEncode number p bank z d).tapes=fun j v => (bank j v).current := by
  funext j v
  simp only [fixedBatchRead,fixedBatchEncode,fixedBatchTape,Equiv.apply_symm_apply]
  rfl

private theorem fixedBatchWordRow_eq {k n : Nat} {Lane : Type} {hk : 0<k}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p p' : ToomFixedBatchControl k hk)
    (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) (action : FixedBatchWordOps Lane) :
    ⟨p',fixedBatchWordRow number (fixedBatchEncode number p bank z d).tapes action⟩=
      fixedBatchEncode number p' (fun j => reciprocalHighHeadApply (action j) (bank j)) z d := by
  congr 1
  funext i
  unfold fixedBatchWordRow toomFixedApplyRow
  rw [fixedBatchReadEncode]
  cases A : number i with
  | inl a =>
    rcases a with ⟨j,v⟩
    simp only [fixedBatchEncode,fixedBatchTape,A]
    change toomFixedScheduleApply (toomStandardBitTape (bank j v))
      (reciprocalHighHeadInstruction (action j) (fun u => (bank j u).current) v)=_
    unfold reciprocalHighHeadApply
    generalize reciprocalHighHeadInstruction (action j) (fun u => (bank j u).current) v=cmd
    cases cmd with
    | none => rfl
    | some a => exact toomStandardBitInstruction_eq _ _ _
  | inr j => cases j <;> simp only [fixedBatchEncode,fixedBatchTape,A,toomFixedScheduleApply]

private theorem fixedBatchProductTapes {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) (trial : Bool) :
    (fixedBatchEncode number (.product trial (toomFixedProductOf hk s.phase) s.layout) s.bank s.stack s.depth).tapes=
      (toomFixedProductAmbient hk b number s).tapes := by
  funext i
  unfold fixedBatchEncode toomFixedProductAmbient toomFixedProductEncode toomFixedScheduleEncode
  simp only
  cases E : number i with
  | inr j => cases j <;> rfl
  | inl a =>
    rcases a with ⟨j,v⟩
    simp only [fixedBatchTape,toomFixedScheduleLane,toomFixedScheduleRole]
    cases F : b.role j with
    | none => rfl
    | some l => simp only [Option.map_some,flatResumeRail,b.exactRole F]

private def fixedBatchCorrOf {k : Nat} {Lane : Type} : BatchCorrectionEgressState k Lane →
    ToomFixedBatchCorrection × (Lane → BaseBitPair) × (ToomContinuationLane k → ContinuationBitTape) × (Unit → ContinuationBitTape)
  | .loop (.rewindCount p s) => (.count p s.phase,s.bank,s.stack,s.depth)
  | .loop (.choose s) => (.choose s.phase,s.bank,s.stack,s.depth)
  | .loop (.slot (.copy v s)) => (.copy v s.phase,s.bank,s.stack,s.depth)
  | .loop (.slot (.work s)) => (.work s.phase,s.bank,s.stack,s.depth)
  | .loop (.clear (.start s)) => (.clearStart s.phase,s.bank,s.stack,s.depth)
  | .loop (.clear (.erase p s)) => (.clear p s.phase,s.bank,s.stack,s.depth)
  | .loop (.done s) => (.done s.phase,s.bank,s.stack,s.depth)
  | .loop (.bad s) => (.bad s.phase,s.bank,s.stack,s.depth)
  | .rewind p s => (.rewind p s.phase,s.bank,s.stack,s.depth)
  | .ready s => (.ready s.phase,s.bank,s.stack,s.depth)

/-- Observation of the complete original batch board. The actual
standard transition never calls this projection or mounts any tape. -/
def toomFixedBatchAmbient {k n : Nat} {Lane : Type} (hk : 0<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) :
    ReciprocalBatchToomCorrectionState k Lane → ToomFixedBatchState k n hk
  | .products (.first (.product s)) =>
    fixedBatchEncode number (.product false (toomFixedProductOf hk s.phase) s.layout) s.bank s.stack s.depth
  | .products (.trial (.product s)) =>
    fixedBatchEncode number (.product true (toomFixedProductOf hk s.phase) s.layout) s.bank s.stack s.depth
  | .products (.first (.high ⟨p,s⟩)) => fixedBatchEncode number (.high (p,s.high,s.phase)) s.bank s.stack s.depth
  | .products (.trial (.prepare (.highDone ⟨p,s⟩))) =>
    fixedBatchEncode number (.highDone (p,s.high,s.phase)) s.bank s.stack s.depth
  | .products (.trial (.prepare (.rewind p s))) =>
    fixedBatchEncode number (.quotient p s.high s.phase) s.bank s.stack s.depth
  | .products (.trial (.prepare (.multiply s))) =>
    fixedBatchEncode number .legacyIdle s.bank s.stack s.depth
  | .correction s =>
    let v := fixedBatchCorrOf s
    fixedBatchEncode number (.correction v.1) v.2.1 v.2.2.1 v.2.2.2

private def fixedBatchCorrWork {Lane : Type} (b : BatchCorrectionWires Lane)
    [DecidableEq Lane] (read : Lane → Bool → Bool) (p : FlatCorrectionBitPhase) :
    ToomFixedBatchCorrection × FixedBatchWordOps Lane × List Bool :=
  let l : Fin 8 → Lane := ![b 5,b 6,b 4,b 2,b 3,b 7,b 8,b 9]
  let g := reciprocalCorrectionHeadPlan (fun i => read (l i)) p
  (.work g.next,fixedBatchAction
    [(l 0,g.block),(l 1,g.trial),(l 2,g.divisor),(l 3,g.width),(l 4,g.outWidth),
      (l 5,g.diff0),(l 6,g.diff1),(l 7,g.output)],g.emit.toList)

private def fixedBatchCorrStep {Lane : Type} [DecidableEq Lane] (b : BatchCorrectionWires Lane)
    (count : Lane) (read : Lane → Bool → Bool) :
    ToomFixedBatchCorrection → ToomFixedBatchCorrection × FixedBatchWordOps Lane × List Bool
  | .count .ready p => (.choose p,fun _ => .stay,[])
  | .count q p =>
    let g := correctionWipeHeadPlan (read count false) q
    (.count g.1 p,fixedBatchAction [(count,g.2)],[])
  | .choose p =>
    if read count false then
      if read count true then (.copy false p,fixedBatchAction [(count,.keep .right)],[])
      else (.bad p,fun _ => .stay,[])
    else (.done p,fun _ => .stay,[])
  | .copy true .site => (.work (.main (.scan false false)),fun _ => .stay,[])
  | .copy false .site => (.copy true .copy,fun _ => .stay,[])
  | .copy v p =>
    let l := if v then batchCorrectionTrialWire b else batchCorrectionRawWire b
    let g := correctionOffsetHeadPlan p (fun i => read (l i))
    (.copy v g.1,fixedBatchAction [(l 0,g.2 0),(l 1,g.2 1),(l 2,g.2 2)],[])
  | .work (.main .ready) => (.clearStart (.main .ready),fun _ => .stay,[])
  | .work p => fixedBatchCorrWork b read p
  | .clearStart (.main .ready) => (.clear .gather (.main .ready),fun _ => .stay,[])
  | .clearStart p => (.clearStart p,fun _ => .stay,[])
  | .clear .ready _ => (.choose .copy,fun _ => .stay,[])
  | .clear q p =>
    let g := correctionWipeHeadPlan (read (b 6) false) q
    (.clear g.1 p,fixedBatchAction [(b 6,g.2)],[])
  | .done p => (.rewind .rewindStart p,fun _ => .stay,[])
  | .rewind .ready p => (.ready p,fun _ => .stay,[])
  | .rewind q p =>
    let g := correctionWipeHeadPlan (read (b 9) false) q
    (.rewind g.1 p,fixedBatchAction [(b 9,g.2)],[])
  | p => (p,fun _ => .stay,[])

private def fixedBatchScanned {k n : Nat} {Lane : Type}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (heads : Fin n → Bool) (j : Lane) (v : Bool) : Bool :=
  heads (number.symm (.inl (j,v)))

private theorem fixedBatchScannedEncode {k n : Nat} {Lane : Type} {hk : 0<k}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (p : ToomFixedBatchControl k hk)
    (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) :
    fixedBatchScanned number (fun i => ((fixedBatchEncode number p bank z d).tapes i).head)=
      (fun j v => (bank j v).current) :=
  fixedBatchReadEncode number p bank z d

private structure FixedBatchRow (k n : Nat) (hk : 0<k) (Addr : Type) where
  control : ToomFixedBatchControl k hk
  instruction : Addr → Option (Bool × ContinuationBitMove)
  emitted : List Bool

/-- All input-dependent decisions factor through this exact fixed head
tuple. The static numbering is shared by the shell and both products. -/
private def toomFixedBatchRow {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (heads : Fin n → Bool)
    (s : ToomFixedBatchControl k hk) : FixedBatchRow k n hk (ToomFixedScheduleAddr k Lane) :=
  let read := fixedBatchScanned number heads
  let row := fun (p : ToomFixedBatchControl k hk) (op : FixedBatchWordOps Lane) (bits : List Bool) =>
    (⟨p,(fun | .inl (j,v) => reciprocalHighHeadInstruction (op j) (read j) v
              | .inr _ => none),bits⟩ : FixedBatchRow k n hk (ToomFixedScheduleAddr k Lane))
  let gate := fun p => (⟨p,fun _ => none,[]⟩ : FixedBatchRow k n hk (ToomFixedScheduleAddr k Lane))
  match s with
  | .product trial p a =>
    if toomFixedProductDone p then
      if trial then gate (.correction (.count .rewindStart .copy))
      else gate (.high (.choose,false,.skip))
    else
      let cab := if trial then w.products.trial.ambient else w.products.first.ambient
      let g := toomFixedProductRow hk H a (fun j => heads (number.symm (toomFixedScheduleWire cab j))) p
      ⟨.product trial (toomFixedProductOf hk g.phase) g.layout,
        fun j => (toomFixedScheduleRole cab j).bind g.instruction,[]⟩
  | .high (.done,h,p) => gate (.highDone (.done,h,p))
  | .high p =>
    let g := reciprocalHighHeadPlan (fun i => read (reciprocalHighHeadLane b count i)) p
    row (.high g.next) (fixedBatchAction [(b 0,g.source),(b 1,g.ruler),(b 2,g.compact),(count,g.count)]) []
  | .highDone (.done,h,p) => gate (.quotient .rewindStart h p)
  | .highDone _ | .legacyIdle => gate s
  | .quotient .ready _ _ => gate (.product true (toomFixedProductOf hk .enter) a₂)
  | .quotient p h q =>
    let j := w.products.trial.old.wire 0
    let g := correctionWipeHeadPlan (read j false) p
    row (.quotient g.1 h q) (fixedBatchAction [(j,g.2)]) []
  | .correction p =>
    let g := fixedBatchCorrStep w.corr count read p
    row (.correction g.1) g.2.1 g.2.2

/-- Actual counted reciprocal batch on one bank of numbered
standard bit tapes, including both calls of the same product row.
Stationary gates retain their original ticks. -/
def toomFixedBatchTick {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBatchState k n hk) :
    ToomFixedBatchState k n hk × List Bool :=
  let g := toomFixedBatchRow hk H w number (fun j => (s.tapes j).head) s.control
  (⟨g.control,toomFixedApplyRow number s.tapes g.instruction⟩,g.emitted)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
private theorem fixedBatchCorrectionPhysical {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : BatchCorrectionEgressState k Lane) :
    let v := fixedBatchCorrOf s
    let g := fixedBatchCorrStep b count (fun j i => (v.2.1 j i).current) v.1
    let t := batchCorrectionEgressHeadTick b count s
    (fixedBatchCorrOf t.1,t.2)=
      ((g.1,(fun j => reciprocalHighHeadApply (g.2.1 j) (v.2.1 j)),v.2.2.1,v.2.2.2),g.2.2) := by
  have P (q : FlatCorrectionBitPhase)
      (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
      (d : Unit → ContinuationBitTape) :
      let s : BatchCorrectionBoard k Lane := ⟨q,bank,z,d⟩
      let g := fixedBatchCorrWork b (fun j i => (bank j i).current) q
      let t := reciprocalCorrectionHeadMountedTick b s
      ((ToomFixedBatchCorrection.work t.1.phase,t.1.bank,t.1.stack,t.1.depth),t.2)=
        ((g.1,(fun j => reciprocalHighHeadApply (g.2.1 j) (bank j)),z,d),g.2.2) := by
    intro s g t
    change ((_ ,_,_,_),_)=((_,_,_,_),_)
    dsimp [t,g,reciprocalCorrectionHeadMountedTick,reciprocalCorrectionHeadLocalTick,
      fixedBatchCorrWork,reciprocalCorrectionHeadReads,batchCorrectionRead]
    congr 3
    funext j
    rw [fixedBatchApplyActions]
    rfl
  have Q (p : FlatOperandBitPhase) (v : Bool)
      (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
      (d : Unit → ContinuationBitTape) :
      let l := if v then batchCorrectionTrialWire b else batchCorrectionRawWire b
      let g := correctionOffsetHeadPlan p (fun i j => (bank (l i) j).current)
      let t := correctionOffsetHeadTick l (⟨p,bank,z,d⟩ : FlatAttachedRadixState k Lane)
      t.1.bank=(fun j => reciprocalHighHeadApply
        (fixedBatchAction [(l 0,g.2 0),(l 1,g.2 1),(l 2,g.2 2)] j) (bank j)) := by
    intro l g t
    funext j
    rw [fixedBatchApplyActions]
    rfl
  cases s with
  | ready s => rfl
  | rewind q s =>
    cases q <;> simp only [batchCorrectionEgressHeadTick,fixedBatchCorrOf,fixedBatchCorrStep,correctionWipeHeadTick]
    all_goals first | rfl | (congr 3; funext j; rw [fixedBatchApplyActions]; rfl)
  | loop s =>
    cases s with
    | done s => rfl
    | bad s => rfl
    | rewindCount q s =>
      cases q <;> simp only [batchCorrectionEgressHeadTick,batchCorrectionLoopHeadTick,fixedBatchCorrOf,
        fixedBatchCorrStep,correctionWipeHeadTick]
      all_goals first | rfl | (congr 3; funext j; rw [fixedBatchApplyActions]; rfl)
    | choose s =>
      simp only [batchCorrectionEgressHeadTick,batchCorrectionLoopHeadTick,fixedBatchCorrOf,fixedBatchCorrStep]
      by_cases O : (s.bank count false).current=true
      · by_cases S : (s.bank count true).current=true
        · simp only [O,S,ite_true]
          congr 3
          funext j
          rw [fixedBatchApplyActions]
          rfl
        · simp only [O,S,ite_true]
          rfl
      · simp only [O]
        rfl
    | slot s =>
      cases s with
      | copy v s =>
        rcases s with ⟨p,bank,z,d⟩
        cases v <;> cases p <;> simp only [batchCorrectionEgressHeadTick,batchCorrectionLoopHeadTick,
          fixedBatchCorrOf,fixedBatchCorrStep,batchCorrectionAdmit]
        all_goals first | rfl | (congr 3; first | exact Q _ false bank z d | exact Q _ true bank z d)
      | work s =>
        rcases s with ⟨p,bank,z,d⟩
        cases p with
        | main p =>
          cases p <;> first | rfl | exact P _ bank z d
        | checkBack | checkErase => exact P _ bank z d
    | clear s =>
      cases s with
      | start s =>
        rcases s with ⟨p,bank,z,d⟩
        cases p with
        | main p => cases p <;> rfl
        | checkBack | checkErase => rfl
      | erase q s =>
        cases q <;> simp only [batchCorrectionEgressHeadTick,batchCorrectionLoopHeadTick,
          fixedBatchCorrOf,fixedBatchCorrStep,correctionWipeHeadTick]
        all_goals first | rfl | (congr 3; funext j; rw [fixedBatchApplyActions]; rfl)

private theorem fixedBatchProductStep {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (trial : Bool) (s : ToomAmbientRootState k Lane) :
    let cab := if trial then w.products.trial.ambient else w.products.first.ambient
    let a := if trial then a₂ else a₁
    let v := toomFullAmbientTick hk H cab s
    let pro := fun r : ToomAmbientRootState k Lane => fixedBatchEncode number
      (.product trial (toomFixedProductOf hk r.phase) r.layout) r.bank r.stack r.depth
    toomFixedBatchTick hk H w number (pro s)=
      if (toomFullAmbientRootOutput cab a s).isSome then
        if trial then (fixedBatchEncode number (.correction (.count .rewindStart .copy)) s.bank s.stack s.depth,[])
        else (fixedBatchEncode number (.high (.choose,false,.skip)) s.bank s.stack s.depth,[])
      else (pro v.1,v.2) := by
  intro cab a v pro
  have E : (toomFullAmbientRootOutput cab a s).isSome=toomFixedProductDone (toomFixedProductOf hk s.phase) := by
    rw [toomFixedProductDone_eq,toomAmbientProductDone_output]
    cases X : toomAmbientProductDone s.phase <;> rfl
  rw [E]
  let p : ToomFixedBatchControl k hk := .product trial (toomFixedProductOf hk s.phase) s.layout
  let row := toomFixedBatchRow hk H w number (fun j => ((pro s).tapes j).head) p
  change ((⟨row.control,toomFixedApplyRow number (pro s).tapes row.instruction⟩ : ToomFixedBatchState k n hk),row.emitted)=_
  dsimp only [row,p]
  cases D : toomFixedProductDone (toomFixedProductOf hk s.phase)
  · have A (r : ToomAmbientRootState k Lane) : (pro r).tapes=(toomFixedProductAmbient hk cab number r).tapes :=
      fixedBatchProductTapes hk cab number r trial
    simp only [toomFixedBatchRow,D,Bool.false_eq_true,ite_false]
    rw [A s]
    change (let t := toomFixedProductTick hk H cab number (toomFixedProductAmbient hk cab number s)
      ((⟨.product trial t.1.control t.1.layout,t.1.tapes⟩ : ToomFixedBatchState k n hk),t.2))=_
    rw [toomFixedProductStep_eq]
    change ((⟨.product trial (toomFixedProductOf hk v.1.phase) v.1.layout,
      (toomFixedProductAmbient hk cab number v.1).tapes⟩ : ToomFixedBatchState k n hk),v.2)=_
    rw [← A v.1]
    rfl
  · simp only [toomFixedBatchRow,D,ite_true]
    cases trial <;> rfl


private theorem fixedBatchHighStep {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (u : ReciprocalHighPassBoard k Lane) (N : u.phase≠.done) :
    let v := reciprocalHighHeadTick b count u
    toomFixedBatchTick hk H w number (toomFixedBatchAmbient hk number (.products (.first (.high u))))=
      (toomFixedBatchAmbient hk number (.products (.first (.high v.1))),v.2) := by
  rcases u with ⟨p,h,q,bank,z,d⟩
  let c : ReciprocalHighHeadControl := (p,h,q)
  let g := reciprocalHighHeadPlan (fun i j => (bank (reciprocalHighHeadLane b count i) j).current) c
  let moves : FixedBatchWordOps Lane := fixedBatchAction [(b 0,g.source),(b 1,g.ruler),(b 2,g.compact),(count,g.count)]
  have Row := fixedBatchWordRow_eq (hk:=hk) number (.high c) (.high g.next) bank z d moves
  cases p <;> try contradiction
  all_goals
    change ((⟨.high _,fixedBatchWordRow number _ _⟩ : ToomFixedBatchState k n hk),([] : List Bool))=_
    dsimp only [toomFixedBatchAmbient]
    rw [fixedBatchScannedEncode]
    change ((⟨.high g.next,fixedBatchWordRow number _ moves⟩ : ToomFixedBatchState k n hk),([] : List Bool))=_
    rw [Row]
    congr 2
    funext j
    dsimp only [moves]
    rw [fixedBatchApplyActions]
    change _ = (if j=b 0 then reciprocalHighHeadApply g.source (bank j)
      else if j=b 1 then reciprocalHighHeadApply g.ruler (bank j)
      else if j=b 2 then reciprocalHighHeadApply g.compact (bank j)
      else if j=count then reciprocalHighHeadApply g.count (bank j)
      else bank j)
    simp only [fixedBatchPhysical]
    split_ifs with A B C D <;> (subst_vars; rfl)


/-- Uniform one-step simulation of the complete original mounted
batch, retaining stationary admissions, count/blank decisions and
the physically emitted bits. -/
theorem toomFixedBatchStep_eq {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ReciprocalBatchToomCorrectionState k Lane) :
    let t := reciprocalBatchToomCorrectionTick hk H w s
    toomFixedBatchTick hk H w number (toomFixedBatchAmbient hk number s)=
      (toomFixedBatchAmbient hk number t.1,t.2) := by
  rw [← reciprocalBatchToomShellHeadTick_eq hk H w]
  cases s with
  | correction s =>
    let v := fixedBatchCorrOf s
    let g := fixedBatchCorrStep w.corr count (fun j i => (v.2.1 j i).current) v.1
    have B := fixedBatchCorrectionPhysical w.corr count s
    let u : ToomFixedBatchState k n hk := fixedBatchEncode number (.correction v.1) v.2.1 v.2.2.1 v.2.2.2
    let row := toomFixedBatchRow hk H w number (fun j => (u.tapes j).head) (.correction v.1)
    have Row : toomFixedApplyRow number u.tapes (fun
      | .inl (j,i) => reciprocalHighHeadInstruction (g.2.1 j) (fun v' => (v.2.1 j v').current) i
      | .inr _ => none)=fixedBatchWordRow number u.tapes g.2.1 := by
      unfold fixedBatchWordRow
      dsimp only [u]
      rw [fixedBatchReadEncode]
    change ((⟨row.control,toomFixedApplyRow number u.tapes row.instruction⟩ : ToomFixedBatchState k n hk),row.emitted)=_
    dsimp only [row,u,toomFixedBatchRow]
    rw [fixedBatchScannedEncode,Row]
    rw [fixedBatchWordRow_eq]
    change _ = (let t := (fixedBatchCorrOf (batchCorrectionEgressHeadTick w.corr count s).1,
          (batchCorrectionEgressHeadTick w.corr count s).2)
      (fixedBatchEncode number (.correction t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2,t.2))
    rw [B]
  | products s =>
    cases s with
    | first s =>
      cases s with
      | product s =>
        rw [show toomFixedBatchAmbient hk number (.products (.first (.product s)))=
          fixedBatchEncode number (.product false (toomFixedProductOf hk s.phase) s.layout) s.bank s.stack s.depth from rfl,
          fixedBatchProductStep hk H w number false s]
        simp only [Bool.false_eq_true,ite_false]
        change _=(let t : ReciprocalBatchToomFirstState k Lane × List Bool :=
          if (toomFullAmbientRootOutput w.products.first.ambient a₁ s).isSome then
            (.high ⟨.choose,reciprocalBatchToomFirstHighStart s⟩,[])
          else
            let u := toomFullAmbientTick hk H w.products.first.ambient s
            (.product u.1,u.2)
          (toomFixedBatchAmbient hk number (.products (.first t.1)),t.2))
        generalize (toomFullAmbientRootOutput w.products.first.ambient a₁ s).isSome=t
        cases t <;> rfl
      | high s =>
        rcases s with ⟨p,s⟩
        cases p <;> first | rfl | exact fixedBatchHighStep hk H w number _ (by intro E; cases E)
    | trial s =>
      cases s with
      | product s =>
        rw [show toomFixedBatchAmbient hk number (.products (.trial (.product s)))=
          fixedBatchEncode number (.product true (toomFixedProductOf hk s.phase) s.layout) s.bank s.stack s.depth from rfl,
          fixedBatchProductStep hk H w number true s]
        simp only [ite_true]
        change _=(let t : ReciprocalBatchToomCorrectionState k Lane × List Bool :=
          if (toomFullAmbientRootOutput w.products.trial.ambient a₂ s).isSome then
            (.correction (.loop (.rewindCount .rewindStart (reciprocalBatchToomCorrectionStart s))),[])
          else
            let u := toomFullAmbientTick hk H w.products.trial.ambient s
            (.products (.trial (.product u.1)),u.2)
          (toomFixedBatchAmbient hk number t.1,t.2))
        generalize (toomFullAmbientRootOutput w.products.trial.ambient a₂ s).isSome=t
        cases t <;> rfl
      | prepare s =>
        cases s with
        | highDone s => rcases s with ⟨p,s⟩; cases p <;> rfl
        | multiply s => rfl
        | rewind q s =>
          cases q <;> try rfl
          all_goals
            change ((⟨.quotient _ s.high s.phase,fixedBatchWordRow number _ _⟩ : ToomFixedBatchState k n hk),([] : List Bool))=_
            dsimp only [toomFixedBatchAmbient]
            rw [fixedBatchScannedEncode,fixedBatchWordRow_eq]
            congr 2
            funext i
            rw [fixedBatchApplyActions]
            rfl

theorem toomFixedBatchExecute_eq {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (m : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    let t := execute (reciprocalBatchToomCorrectionTick hk H w) m s
    execute (toomFixedBatchTick hk H w number) m (toomFixedBatchAmbient hk number s)=
      (toomFixedBatchAmbient hk number t.1,t.2) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [execute.eq_2,toomFixedBatchStep_eq,ih]

/-- At the true ready gate after the paid rewind, the output
is the original correction pair, not a second readback run. -/
def toomFixedBatchOutput {k n : Nat} {Lane : Type} {hk : 0<k} (b : BatchCorrectionWires Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBatchState k n hk) :
    Option (Bool → Turing.Tape Bool) :=
  match s.control with
  | .correction (.ready _) => some (fun v => s.tapes (number.symm (.inl (b 9,v))))
  | _ => none

theorem toomFixedBatchOutput_ready {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : BatchCorrectionWires Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : FlatAttachedRadixState k Lane) :
    toomFixedBatchOutput b number (toomFixedBatchAmbient hk number (.correction (.ready s)))=
      some (fun v => toomStandardBitTape (s.bank (b 9) v)) := by
  simp only [toomFixedBatchOutput,toomFixedBatchAmbient,fixedBatchCorrOf,fixedBatchEncode,
    Equiv.apply_symm_apply,fixedBatchTape]

private abbrev FixedBatchCorrCode :=
  Fin 10 × FlatBaseWipeLanePhase × FlatOperandBitPhase × FlatCorrectionBitPhase × Bool

private def fixedBatchCorrCode : ToomFixedBatchCorrection → FixedBatchCorrCode
  | .count q p => (0,q,p,.main .ready,false)
  | .choose p => (1,.ready,p,.main .ready,false)
  | .copy v p => (2,.ready,p,.main .ready,v)
  | .work p => (3,.ready,.site,p,false)
  | .clearStart p => (4,.ready,.site,p,false)
  | .clear q p => (5,q,.site,p,false)
  | .done p => (6,.ready,p,.main .ready,false)
  | .bad p => (7,.ready,p,.main .ready,false)
  | .rewind q p => (8,q,p,.main .ready,false)
  | .ready p => (9,.ready,p,.main .ready,false)

private def fixedBatchCorrDecode : FixedBatchCorrCode → ToomFixedBatchCorrection
  | (tag,q,p,w,v) => match tag.val with
    | 0 => .count q p | 1 => .choose p | 2 => .copy v p | 3 => .work w | 4 => .clearStart w
    | 5 => .clear q w | 6 => .done p | 7 => .bad p | 8 => .rewind q p | _ => .ready p

private abbrev FixedBatchCode (k : Nat) (hk : 0<k) :=
  (Bool × ToomFixedProductControl k hk × ToomRoleLayout k) ⊕
    (Bool × ReciprocalHighHeadControl) ⊕
    Option ((FlatBaseWipeLanePhase × Bool × FlatReciprocalShiftBitPhase) ⊕ ToomFixedBatchCorrection)

private def fixedBatchCode {k : Nat} {hk : 0<k} : ToomFixedBatchControl k hk → FixedBatchCode k hk
  | .product v p a => .inl (v,p,a)
  | .high p => .inr (.inl (false,p))
  | .highDone p => .inr (.inl (true,p))
  | .quotient q h p => .inr (.inr (some (.inl (q,h,p))))
  | .legacyIdle => .inr (.inr none)
  | .correction p => .inr (.inr (some (.inr p)))

private def fixedBatchDecode {k : Nat} {hk : 0<k} : FixedBatchCode k hk → ToomFixedBatchControl k hk
  | .inl (v,p,a) => .product v p a
  | .inr (.inl (false,p)) => .high p
  | .inr (.inl (true,p)) => .highDone p
  | .inr (.inr (some (.inl (q,h,p)))) => .quotient q h p
  | .inr (.inr none) => .legacyIdle
  | .inr (.inr (some (.inr p))) => .correction p

set_option linter.style.haveILetI false in
/-- Fixed physical addresses and bounded control suffice, uniformly
in tape extent, number of marks and stack depth. -/
theorem toomFixedBatchReadFinite {k : Nat} (hk : 0<k) (n : Nat) :
    Finite (ToomFixedBatchControl k hk × (Fin n → Bool)) := by
  let a := Equiv.refl (ToomGlobalRole k)
  letI : Finite (ToomFixedProductControl k hk) := @Finite.of_injective _ _ (toomFixedProductReadFinite hk 0)
    (fun p => (p,a,fun _ => false)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite ReciprocalHighHeadControl := Finite.of_injective reciprocalHighHeadControlCode
    reciprocalHighHeadControlCode_injective
  letI : Finite FlatReciprocalShiftBitPhase := Finite.of_injective
    (fun p => ((.choose,false,p) : ReciprocalHighHeadControl)) (fun _ _ E => congrArg (fun x => x.2.2) E)
  letI : Finite FlatOperandBitPhase := @Finite.of_injective _ _ (flatOperandBitControl_finite k)
    (fun p => (a,p,fun _ => false,false)) (fun _ _ E => congrArg (fun x => x.2.1) E)
  letI : Finite FlatCorrectionBitPhase := Finite.of_injective reciprocalCorrectionHeadCode
    reciprocalCorrectionHeadCode_injective
  let wipe : FlatBaseWipeLanePhase → Fin 5 :=
    fun | .gather => 0 | .erase => 1 | .rewindStart => 2 | .rewind => 3 | .ready => 4
  let unWipe : Fin 5 → FlatBaseWipeLanePhase :=
    fun t => match t.val with | 0 => .gather | 1 => .erase | 2 => .rewindStart | 3 => .rewind | _ => .ready
  letI : Finite FlatBaseWipeLanePhase := Finite.of_injective wipe
    (show Function.LeftInverse unWipe wipe from fun q => by cases q <;> rfl).injective
  letI : Finite ToomFixedBatchCorrection := Finite.of_injective fixedBatchCorrCode
    (show Function.LeftInverse fixedBatchCorrDecode fixedBatchCorrCode from fun p => by cases p <;> rfl).injective
  have : Finite (ToomFixedBatchControl k hk) := Finite.of_injective fixedBatchCode
    (show Function.LeftInverse fixedBatchDecode fixedBatchCode from fun p => by cases p <;> rfl).injective
  infer_instance

/-- A deterministic fixed multitape machine with Boolean tape alphabet
and blank false. A row is indexed by the finite control and the tuple of
scanned symbols. It halts, or selects the next finite control together
with one write and one left/right/stay move per tape. -/
structure FixedBitMultitape (Q : Type) (n : Nat) where
  controlFinite : Finite Q
  transition : Q → (Fin n → Bool) → Option (Q × (Fin n → Bool × Option Turing.Dir))

namespace FixedBitMultitape

abbrev Config (Q : Type) (n : Nat) := Q × (Fin n → Turing.Tape Bool)

theorem finiteTable {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    (Set.range (fun u : Q × (Fin n → Bool) => (u,M.transition u.1 u.2))).Finite := by
  have : Finite Q := M.controlFinite
  exact Set.finite_range _

def step {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (s : Config Q n) : Option (Config Q n) :=
  (M.transition s.1 (fun i => (s.2 i).head)).map fun (p,row) =>
    (p,fun i =>
      let w := (s.2 i).write (row i).1
      match (row i).2 with | none => w | some d => w.move d)

/-- Proof convention: after halting, a powered run observes the same
configuration. These observations are not additional charged steps. -/
def advance {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (s : Config Q n) : Config Q n :=
  (M.step s).getD s

def run {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Nat → Config Q n → Config Q n
  | 0,s => s
  | m+1,s => M.run m (M.advance s)

/-- Execute at most the allowed number of physical transitions, returning
the first halt and the exact number of transitions actually performed. -/
def runToHalt {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Nat → Config Q n → Option (Nat × Config Q n)
  | 0,s => match M.step s with | none => some (0,s) | some _ => none
  | m+1,s => match M.step s with
    | none => some (0,s)
    | some t => (M.runToHalt m t).map fun (i,c) => (i+1,c)

private theorem run_absorb {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (s : Config Q n) (E : M.step s=none) (m : Nat) : M.run m s=s := by
  induction m with
  | zero => rfl
  | succ m ih => simpa only [run,advance,E,Option.getD_none] using ih

theorem runToHalt_of_run {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (s : Config Q n) (m : Nat) (E : M.step (M.run m s)=none) :
    ∃ i ≤ m, M.runToHalt m s=some (i,M.run m s) := by
  induction m generalizing s with
  | zero =>
    change M.step s=none at E
    exact ⟨0,le_rfl,by rw [runToHalt,E]; rfl⟩
  | succ m ih =>
    cases V : M.step s with
    | none => exact ⟨0,Nat.zero_le _,by rw [run_absorb M s V,runToHalt,V]⟩
    | some t =>
      have A : M.run (m+1) s=M.run m t := by simp only [run,advance,V,Option.getD_some]
      obtain ⟨i,I,J⟩ := ih t (by simpa only [A] using E)
      refine ⟨i+1,Nat.succ_le_succ I,?_⟩
      rw [A,runToHalt,V]
      change (M.runToHalt m t).map (fun c => (c.1+1,c.2))=_
      rw [J]
      rfl

/-- The returned index is exact: it counts genuine transitions,
and no earlier configuration has halted. -/
theorem runToHalt_spec {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (s : Config Q n) (m i : Nat) (out : Config Q n)
    (E : M.runToHalt m s=some (i,out)) :
    M.run i s=out ∧ M.step out=none ∧ ∀ j < i, M.step (M.run j s)≠none := by
  induction m generalizing s i out with
  | zero =>
    cases V : M.step s with
    | none =>
      have A : (0,s)=(i,out) := Option.some.inj (by simpa only [runToHalt,V] using E)
      cases A
      exact ⟨rfl,V,fun j J => (Nat.not_lt_zero j J).elim⟩
    | some t =>
      simp only [runToHalt,V] at E
      cases E
  | succ m ih =>
    cases V : M.step s with
    | none =>
      have A : (0,s)=(i,out) := Option.some.inj (by simpa only [runToHalt,V] using E)
      cases A
      exact ⟨rfl,V,fun j J => (Nat.not_lt_zero j J).elim⟩
    | some t =>
      cases F : M.runToHalt m t with
      | none =>
        simp only [runToHalt,V,F,Option.map_none] at E
        cases E
      | some p =>
        rcases p with ⟨q,c⟩
        have A : (q+1,c)=(i,out) := Option.some.inj (by simpa only [runToHalt,V,F,Option.map_some] using E)
        cases A
        obtain ⟨B,C,D⟩ := ih t q out F
        refine ⟨by simpa only [run,advance,V,Option.getD_some] using B,C,?_⟩
        intro j J
        cases j with
        | zero =>
          rw [show M.run 0 s=s from rfl,V]
          intro Z
          cases Z
        | succ j =>
          simpa only [run,advance,V,Option.getD_some] using D j (Nat.lt_of_succ_lt_succ J)

end FixedBitMultitape

private def toomFixedBatchSettled {k : Nat} {hk : 0<k} : ToomFixedBatchControl k hk → Bool
  | .correction (.ready _) => true
  | _ => false

private def toomConventionalAction (head : Bool) :
    Option (Bool × ContinuationBitMove) → Bool × Option Turing.Dir
  | none => (head,none)
  | some (w,.stay) => (w,none)
  | some (w,.left) => (w,some .left)
  | some (w,.right) => (w,some .right)

private theorem toomConventionalAction_eq (t : Turing.Tape Bool) (cmd : Option (Bool × ContinuationBitMove)) :
    let a := toomConventionalAction t.head cmd
    (match a.2 with | none => t.write a.1 | some d => (t.write a.1).move d)=toomFixedScheduleApply t cmd := by
  cases cmd with
  | none => exact Turing.Tape.write_self t
  | some row => rcases row with ⟨w,d⟩; cases d <;> rfl

/-- Conventional machine for the original mounted batch. Its sole
transition table is the same verified row selector, using a fixed
layout, finite addresses and the tuple of scanned symbols. No encoded
input loading, output copy or two-tape simulation is implicit here. -/
def toomReciprocalMultitape {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) : FixedBitMultitape (ToomFixedBatchControl k hk) n where
  controlFinite := @Finite.of_injective _ _ (toomFixedBatchReadFinite hk 0)
    (fun p => (p,fun _ => false)) (fun _ _ E => congrArg Prod.fst E)
  transition p heads :=
    if toomFixedBatchSettled p then none else
    let row := toomFixedBatchRow hk H w number heads p
    some (row.control,fun i => toomConventionalAction (heads i) (row.instruction (number i)))

abbrev toomFixedBatchConfig {k n : Nat} {hk : 0<k} (s : ToomFixedBatchState k n hk) :
    FixedBitMultitape.Config (ToomFixedBatchControl k hk) n := (s.control,s.tapes)

private theorem toomFixedBatchSettled_idle {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomFixedBatchState k n hk) (E : toomFixedBatchSettled s.control=true) :
    toomFixedBatchTick hk H w number s=(s,[]) := by
  rcases s with ⟨p,t⟩
  cases p <;> try contradiction
  case correction p =>
    cases p <;> try contradiction
    simp only [toomFixedBatchTick,toomFixedBatchRow,fixedBatchCorrStep,reciprocalHighHeadInstruction]
    congr 2
    funext j
    unfold toomFixedApplyRow
    cases number j with
    | inr _ => rfl
    | inl a => rcases a with ⟨_,_⟩; rfl

theorem toomReciprocalMultitape_advance_eq {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBatchState k n hk) :
    (toomReciprocalMultitape hk H w number).advance (toomFixedBatchConfig s)=
      toomFixedBatchConfig (toomFixedBatchTick hk H w number s).1 := by
  by_cases E : toomFixedBatchSettled s.control=true
  · rw [toomFixedBatchSettled_idle hk H w number s E]
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,toomReciprocalMultitape,E,ite_true,
      Option.map_none,Option.getD_none]
  · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,toomReciprocalMultitape,ite_eq_right E,
      Option.map_some,Option.getD_some]
    change (_,fun i => _)=_
    unfold toomFixedBatchTick
    congr 1
    funext i
    exact toomConventionalAction_eq _ _

/-- No extra simulation ticks. The old recorded emission is not used
as a control field: its actual output pair is present on the same tapes. -/
theorem toomReciprocalMultitape_run_eq {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (m : Nat) (s : ToomFixedBatchState k n hk) :
    (toomReciprocalMultitape hk H w number).run m (toomFixedBatchConfig s)=
      toomFixedBatchConfig (execute (toomFixedBatchTick hk H w number) m s).1 := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [FixedBitMultitape.run,toomReciprocalMultitape_advance_eq,execute.eq_2,ih]

theorem toomReciprocalMultitape_halt_iff {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBatchState k n hk) :
    (toomReciprocalMultitape hk H w number).step (toomFixedBatchConfig s)=none ↔
      (toomFixedBatchOutput w.corr number s).isSome=true := by
  have O : (toomFixedBatchOutput w.corr number s).isSome=toomFixedBatchSettled s.control := by
    rcases s with ⟨p,t⟩
    cases p <;> try rfl
    case correction p => cases p <;> rfl
  rw [O]
  unfold FixedBitMultitape.step toomReciprocalMultitape
  change (Option.map _ (if toomFixedBatchSettled s.control then none else some _)=none) ↔ _
  by_cases E : toomFixedBatchSettled s.control=true
  · simp only [E,ite_true,Option.map_none]
  · simp only [E,Bool.false_eq_true,ite_false,Option.map_some,Option.some_ne_none]

/-- The conventional machine transports the whole original mounted
execution, not merely a new machine with the same numerical answer.
The layout and count/ruler tapes are part of the original board. -/
theorem toomReciprocalMultitape_mountedRun {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (H : 1<k)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (m : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    let t := execute (reciprocalBatchToomCorrectionTick hk H w) m s
    (toomReciprocalMultitape hk H w number).run m (toomFixedBatchConfig (toomFixedBatchAmbient hk number s))=
      toomFixedBatchConfig (toomFixedBatchAmbient hk number t.1) := by
  rw [toomReciprocalMultitape_run_eq,toomFixedBatchExecute_eq]



/-- We distinguish an escaped Boolean digit from a frame delimiter
using only the current head of the single ordinary input tape.
A valid field has a 1 before each data bit, and a final 0 tag. -/
def prepackedField : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::prepackedField bs

def prepackedFieldTicks (bs : List Bool) : Nat := 3*bs.length+4

inductive PrepackedLoadPhase where
  | tag | digit | back (p : FlatBaseWipeLanePhase)

abbrev PrepackedControl (m : Nat) (Q : Type) := (Fin m × PrepackedLoadPhase) ⊕ Q

private def prepackedPhaseCode : PrepackedLoadPhase → Fin 7
  | .tag => 0 | .digit => 1 | .back .gather => 2 | .back .erase => 3
  | .back .rewindStart => 4 | .back .rewind => 5 | .back .ready => 6

private def prepackedPhaseDecode (i : Fin 7) : PrepackedLoadPhase :=
  match i.val with
  | 0 => .tag | 1 => .digit | 2 => .back .gather | 3 => .back .erase
  | 4 => .back .rewindStart | 5 => .back .rewind | _ => .back .ready

private theorem prepackedLoadPhaseFinite : Finite PrepackedLoadPhase :=
  Finite.of_injective prepackedPhaseCode
    (show Function.LeftInverse prepackedPhaseDecode prepackedPhaseCode from
      fun p => by cases p with | tag | digit => rfl | back q => cases q <;> rfl).injective

def prepackedNext {m : Nat} {Q : Type} (start : Q) (i : Fin m) : PrepackedControl m Q :=
  if H : i.val+1<m then .inl (⟨i.val+1,H⟩,.tag) else .inr start

private def prepackedPlan (read occupied : Bool) :
    PrepackedLoadPhase → PrepackedLoadPhase × Bool × ReciprocalHighHeadAction
  | .tag => (if read then .digit else .back .rewindStart,true,.stay)
  | .digit => (.tag,true,.append read)
  | .back p =>
    let g := correctionWipeHeadPlan occupied p
    (.back g.1,false,g.2)

private def prepackedPairAction {n : Nat} (addr : Bool → Fin n) (a : ReciprocalHighHeadAction)
    (read : Fin n → Bool) (i : Fin n) : Bool × Option Turing.Dir :=
  if i=addr false then toomConventionalAction (read i)
    (reciprocalHighHeadInstruction a (fun v => read (addr v)) false)
  else if i=addr true then toomConventionalAction (read i)
    (reciprocalHighHeadInstruction a (fun v => read (addr v)) true)
  else (read i,none)

/-- Add one ordinary Boolean input tape without renumbering any
work lane relative to the original machine. Index zero is the
input; address i of the old machine is address i.succ. Fields
are routed by a fixed finite port map and copied into the existing
occupied/data pairs. The last ready gate enters the original
machine on those same tapes. -/
def prepackedMultitape {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) :
    FixedBitMultitape (PrepackedControl m Q) (n+1) where
  controlFinite := by
    have : Finite Q := M.controlFinite
    have : Finite PrepackedLoadPhase := prepackedLoadPhaseFinite
    infer_instance
  transition control heads := match control with
    | .inr q => (M.transition q (fun i => heads i.succ)).map fun (p,row) =>
        (.inr p,Fin.cases (heads 0,none) row)
    | .inl (i,.back .ready) => some (prepackedNext start i,fun j => (heads j,none))
    | .inl (i,p) =>
      let g := prepackedPlan (heads 0) (heads (ports i false).succ) p
      some (.inl (i,g.1),
        Fin.cases (heads 0,if g.2.1 then some .right else none)
          (prepackedPairAction (ports i) g.2.2 (fun j => heads j.succ)))

/-- The caller starts with one ordinary input tape and blank
work tapes, not a pre-installed collection of packed fields. -/
def prepackedInitial {m n : Nat} {Q : Type} (first : Fin m) (wire : List Bool) :
    FixedBitMultitape.Config (PrepackedControl m Q) (n+1) :=
  (.inl (first,.tag),Fin.cases (Turing.Tape.mk₁ wire) (fun _ => Turing.Tape.mk₁ []))

def prepackedLift {m n : Nat} {Q : Type} (source : Turing.Tape Bool)
    (s : FixedBitMultitape.Config Q n) : FixedBitMultitape.Config (PrepackedControl m Q) (n+1) :=
  (.inr s.1,Fin.cases source s.2)

theorem prepackedMultitape_liftStep {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (source : Turing.Tape Bool)
    (s : FixedBitMultitape.Config Q n) :
    (prepackedMultitape M start ports).step (prepackedLift source s)=
      (M.step s).map (prepackedLift source) := by
  let row := M.transition s.1 (fun i => (s.2 i).head)
  change (row.map _).map _=(row.map _).map _
  cases E : row with
  | none => rfl
  | some r =>
    rcases r with ⟨p,op⟩
    simp only [Option.map_some]
    apply congrArg some
    refine Prod.ext rfl ?_
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact Turing.Tape.write_self source

theorem prepackedMultitape_liftRun {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (source : Turing.Tape Bool)
    (s : FixedBitMultitape.Config Q n) (t : Nat) :
    (prepackedMultitape M start ports).run t (prepackedLift source s)=
      prepackedLift source (M.run t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have E : (prepackedMultitape M start ports).advance (prepackedLift source s)=
        prepackedLift source (M.advance s) := by
      unfold FixedBitMultitape.advance
      rw [prepackedMultitape_liftStep]
      cases M.step s <;> rfl
    simp only [FixedBitMultitape.run,E,ih]

/-- Proof-side description of two loaded tape positions; the loader
itself only uses the current input symbol and the selected heads. -/
def prepackedInstall {n : Nat} (addr : Bool → Fin n) (dst : Bool → Turing.Tape Bool)
    (park : Fin n → Turing.Tape Bool) : Fin n → Turing.Tape Bool :=
  fun i => if i=addr false then dst false else if i=addr true then dst true else park i

private theorem prepackedInstall_at {n : Nat} (addr : Bool → Fin n) (I : Function.Injective addr)
    (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) (v : Bool) :
    prepackedInstall addr dst park (addr v)=dst v := by
  cases v
  · simp only [prepackedInstall,ite_true]
  · have E : addr true≠addr false := fun N => Bool.noConfusion (I N)
    simp only [prepackedInstall,ite_eq_right E,ite_true]

private def prepackedFocus {m n : Nat} {Q : Type} (ports : Fin m → Bool → Fin n)
    (i : Fin m) (p : PrepackedLoadPhase) (src : Turing.Tape Bool)
    (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    FixedBitMultitape.Config (PrepackedControl m Q) (n+1) :=
  (.inl (i,p),Fin.cases src (prepackedInstall (ports i) dst park))

private def prepackedApply {n : Nat} (t : Fin n → Turing.Tape Bool)
    (row : Fin n → Bool × Option Turing.Dir) : Fin n → Turing.Tape Bool :=
  fun i => match (row i).2 with
    | none => (t i).write (row i).1
    | some d => ((t i).write (row i).1).move d

private theorem prepackedApply_pair {n : Nat} (addr : Bool → Fin n) (I : Function.Injective addr)
    (a : ReciprocalHighHeadAction) (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    let t := prepackedInstall addr dst park
    prepackedApply t (prepackedPairAction addr a (fun i => (t i).head))=
      prepackedInstall addr (fun i => toomFixedScheduleApply (dst i)
        (reciprocalHighHeadInstruction a (fun j => (dst j).head) i)) park := by
  intro t
  have At (v : Bool) : t (addr v)=dst v := prepackedInstall_at addr I dst park v
  funext i
  unfold prepackedApply prepackedPairAction
  by_cases A : i=addr false
  · subst i
    simp only [ite_true,At,prepackedInstall_at addr I]
    exact toomConventionalAction_eq _ _
  · by_cases B : i=addr true
    · subst i
      simp only [ite_eq_right A,ite_true,At,prepackedInstall_at addr I]
      exact toomConventionalAction_eq _ _
    · simp only [ite_eq_right A,ite_eq_right B,prepackedInstall,Turing.Tape.write_self]
      change prepackedInstall addr dst park i=park i
      simp only [prepackedInstall,ite_eq_right A,ite_eq_right B]

private theorem prepackedFocusAdvance {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (p : PrepackedLoadPhase) (R : p≠.back .ready) (src : Turing.Tape Bool)
    (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    let g := prepackedPlan src.head (dst false).head p
    (prepackedMultitape M start ports).advance (prepackedFocus ports i p src dst park)=
      prepackedFocus ports i g.1 (if g.2.1 then src.move .right else src)
        (fun v => toomFixedScheduleApply (dst v) (reciprocalHighHeadInstruction g.2.2 (fun j => (dst j).head) v)) park := by
  intro g
  let t := prepackedInstall (ports i) dst park
  have S : t (ports i false)=dst false := prepackedInstall_at _ I _ _ _
  have E : (prepackedMultitape M start ports).advance (prepackedFocus (Q:=Q) ports i p src dst park)=
      (.inl (i,g.1),prepackedApply (Fin.cases src t)
        (Fin.cases (src.head,if g.2.1 then some .right else none)
          (prepackedPairAction (ports i) g.2.2 (fun j => (t j).head)))) := by
    have A : (fun j => ((Fin.cases src t : Fin (n+1) → Turing.Tape Bool) j.succ).head)=
        fun j => (t j).head := funext fun _ => rfl
    cases p with
    | tag | digit => rfl
    | back q =>
      cases q <;> try contradiction
      all_goals
        refine Prod.ext ?_ ?_
        · change (Sum.inl (i,PrepackedLoadPhase.back
            (correctionWipeHeadPlan (t (ports i false)).head _).1) : PrepackedControl m Q)=_
          rw [S]
          rfl
        · change prepackedApply _ (Fin.cases (src.head,none) (prepackedPairAction _
            (correctionWipeHeadPlan (t (ports i false)).head _).2 _))=_
          rw [S]
          rfl
  rw [E]
  congr 1
  funext j
  refine Fin.cases ?_ (fun u => ?_) j
  · change (match (if g.2.1 then some Turing.Dir.right else none) with
      | none => src.write src.head | some d => (src.write src.head).move d)=_
    rw [Turing.Tape.write_self]
    cases g.2.1 <;> rfl
  · exact congrFun (prepackedApply_pair (ports i) I g.2.2 dst park) u

private theorem prepackedReadyAdvance {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m)
    (src : Turing.Tape Bool) (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).advance (prepackedFocus ports i (.back .ready) src dst park)=
      (prepackedNext start i,Fin.cases src (prepackedInstall (ports i) dst park)) := by
  congr 1

theorem FixedBitMultitape.run_add {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (a b : Nat) (s : FixedBitMultitape.Config Q n) : M.run (a+b) s=M.run b (M.run a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add,FixedBitMultitape.run,FixedBitMultitape.run,ih]

private theorem prepackedMoveRight (p rs : List Bool) (x : Bool) :
    (Turing.Tape.mk₂ p (x::rs)).move .right = Turing.Tape.mk₂ (x::p) rs := by
  simp only [Turing.Tape.mk₂,Turing.Tape.move_right_mk',Turing.ListBlank.head_mk,
    Turing.ListBlank.tail_mk,Turing.ListBlank.cons_mk,List.headI_cons,List.tail_cons]

private theorem prepackedMoveLeft (p rs : List Bool) (x : Bool) :
    (Turing.Tape.mk₂ (x::p) rs).move .left = Turing.Tape.mk₂ p (x::rs) := by
  simp only [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.head_mk,
    Turing.ListBlank.tail_mk,Turing.ListBlank.cons_mk,List.headI_cons,List.tail_cons]

def prepackedWordTape (p r : List Bool) (v : Bool) : Turing.Tape Bool :=
  Turing.Tape.mk₂ (p.map (fun x => wordBitCode x v)) (r.map (fun x => wordBitCode x v))

theorem prepackedWordTape_eq (p r : List Bool) (v : Bool) :
    prepackedWordTape p r v=toomStandardBitTape (wordBitMount ⟨p,r⟩ v) := by
  cases r <;> rfl

private theorem prepackedAppend (p : List Bool) (x v : Bool) :
    ((prepackedWordTape p [] v).write (wordBitCode x v)).move .right=prepackedWordTape (x::p) [] v := by
  simp only [prepackedWordTape,List.map_cons,List.map_nil,Turing.Tape.mk₂,Turing.Tape.mk',
    Turing.Tape.write,Turing.Tape.move,Turing.ListBlank.cons_mk]
  rfl

private theorem prepackedOccupiedLeft (p rs : List Bool) (x v : Bool) :
    (prepackedWordTape (x::p) rs v).move .left=prepackedWordTape p (x::rs) v :=
  prepackedMoveLeft _ _ _

private theorem prepackedBlankLeft (rs : List Bool) :
    ((prepackedWordTape [] rs false).move .left).head=false := rfl

private theorem prepackedControlTag {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (p rs : List Bool) (x : Bool) (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).advance (prepackedFocus ports i .tag (Turing.Tape.mk₂ p (x::rs)) dst park)=
      prepackedFocus ports i (if x then .digit else .back .rewindStart) (Turing.Tape.mk₂ (x::p) rs) dst park := by
  rw [prepackedFocusAdvance M start ports i I .tag (by intro Z; cases Z)]
  change prepackedFocus ports i _ ((Turing.Tape.mk₂ p (x::rs)).move .right) dst park=_
  rw [prepackedMoveRight]
  rfl

private theorem prepackedControlDigit {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (p rs dstPast : List Bool) (x : Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).advance
      (prepackedFocus ports i .digit (Turing.Tape.mk₂ p (x::rs)) (prepackedWordTape dstPast []) park)=
      prepackedFocus ports i .tag (Turing.Tape.mk₂ (x::p) rs) (prepackedWordTape (x::dstPast) []) park := by
  rw [prepackedFocusAdvance M start ports i I .digit (by intro Z; cases Z)]
  change prepackedFocus ports i .tag ((Turing.Tape.mk₂ p (x::rs)).move .right)
    (fun v => ((prepackedWordTape dstPast [] v).write (wordBitCode x v)).move .right) park=_
  rw [prepackedMoveRight,funext (prepackedAppend dstPast x)]

private theorem prepackedCopySegment {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (bs p rs dstPast : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).run (2*bs.length+1)
      (prepackedFocus ports i .tag (Turing.Tape.mk₂ p (prepackedField bs++rs)) (prepackedWordTape dstPast []) park)=
      prepackedFocus ports i (.back .rewindStart) (Turing.Tape.mk₂ ((prepackedField bs).reverse++p) rs)
        (prepackedWordTape (bs.reverse++dstPast) []) park := by
  induction bs generalizing p dstPast with
  | nil => exact prepackedControlTag M start ports i I p rs false _ _
  | cons x bs ih =>
    rw [show 2*(x::bs).length+1 = (2*bs.length+1)+1+1 by simp only [List.length_cons]; omega]
    simp only [prepackedField,List.cons_append]
    rw [FixedBitMultitape.run,prepackedControlTag M start ports i I]
    change (prepackedMultitape M start ports).run ((2*bs.length+1)+1)
      (prepackedFocus ports i .digit (Turing.Tape.mk₂ (true::p) (x::(prepackedField bs++rs)))
        (prepackedWordTape dstPast []) park)=_
    rw [FixedBitMultitape.run]
    have D := prepackedControlDigit M start ports i I (true::p) (prepackedField bs++rs) dstPast x park
    rw [D,ih]
    simp only [List.reverse_cons,List.append_assoc,List.cons_append]
    rfl

private theorem prepackedRewind {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (src : Turing.Tape Bool) (p rs : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).run (p.length+1)
      (prepackedFocus ports i (.back .rewind) src (fun v => (prepackedWordTape p rs v).move .left) park)=
      prepackedFocus ports i (.back .ready) src (prepackedWordTape [] (p.reverse++rs)) park := by
  induction p generalizing rs with
  | nil =>
    rw [List.length_nil,Nat.zero_add,FixedBitMultitape.run]
    change (prepackedMultitape M start ports).advance _=_
    rw [prepackedFocusAdvance M start ports i I _ (by intro Z; cases Z)]
    change prepackedFocus ports i (.back .ready) src
      (fun v => ((prepackedWordTape [] rs v).move .left).move .right) park=_
    simp only [Turing.Tape.move_left_right,List.reverse_nil,List.nil_append]
  | cons x p ih =>
    rw [funext (prepackedOccupiedLeft p rs x)]
    rw [List.length_cons,FixedBitMultitape.run,
      prepackedFocusAdvance M start ports i I _ (by intro Z; cases Z)]
    change (prepackedMultitape M start ports).run (p.length+1)
      (prepackedFocus ports i (.back .rewind) src (fun v => (prepackedWordTape p (x::rs) v).move .left) park)=_
    rw [ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Paid load of one entire escaped field at an arbitrary actual input
cursor. The next finite control is the next static field, or the real
batch entry; all other work tapes remain parked. -/
theorem prepackedMultitape_field {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (i : Fin m) (I : Function.Injective (ports i))
    (bs p rs : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedMultitape M start ports).run (prepackedFieldTicks bs)
      (prepackedFocus ports i .tag (Turing.Tape.mk₂ p (prepackedField bs++rs)) (prepackedWordTape [] []) park)=
      (prepackedNext start i,Fin.cases (Turing.Tape.mk₂ ((prepackedField bs).reverse++p) rs)
        (prepackedInstall (ports i) (prepackedWordTape [] bs) park)) := by
  let L := prepackedMultitape M start ports
  rw [show prepackedFieldTicks bs=(2*bs.length+1)+(1+(bs.length+1)+1) by unfold prepackedFieldTicks; omega,
    FixedBitMultitape.run_add,prepackedCopySegment M start ports i I]
  simp only [List.append_nil]
  rw [show 1+(bs.length+1)+1=(bs.length+1)+1+1 by omega,FixedBitMultitape.run]
  rw [prepackedFocusAdvance M start ports i I _ (by intro Z; cases Z)]
  change L.run (bs.length+1+1)
    (prepackedFocus ports i (.back .rewind) (Turing.Tape.mk₂ ((prepackedField bs).reverse++p) rs)
      (fun v => (prepackedWordTape bs.reverse [] v).move .left) park)=_
  dsimp only [L]
  rw [FixedBitMultitape.run_add,← (List.length_reverse (as:=bs)),prepackedRewind M start ports i I]
  simp only [List.reverse_reverse,List.append_nil]
  exact prepackedReadyAdvance M start ports i _ _ _

def prepackedStream {m : Nat} (fields : List (Fin m × List Bool)) : List Bool :=
  fields.flatMap (fun x => prepackedField x.2)

def prepackedTicks {m : Nat} (fields : List (Fin m × List Bool)) : Nat :=
  (fields.map (fun x => prepackedFieldTicks x.2)).sum

/-- Proof-only route from a sequentially authenticated field stream to
the mounted bank. It checks each selected pair was blank and has the
correct next finite field; no bank or route witness is used at runtime. -/
inductive PrepackedLoadRoute {m n : Nat} {Q : Type} (ports : Fin m → Bool → Fin n) (start : Q) :
    List (Fin m × List Bool) → PrepackedControl m Q →
      (Fin n → Turing.Tape Bool) → (Fin n → Turing.Tape Bool) → Prop where
  | done (park) : PrepackedLoadRoute ports start [] (.inr start) park park
  | more (i : Fin m) (bs) (tail) (park out)
      (distinct : Function.Injective (ports i))
      (blank : ∀ v, park (ports i v)=prepackedWordTape [] [] v)
      (next : PrepackedLoadRoute ports start tail (prepackedNext start i)
        (prepackedInstall (ports i) (prepackedWordTape [] bs) park) out) :
      PrepackedLoadRoute ports start ((i,bs)::tail) (.inl (i,.tag)) park out

private theorem prepackedInstall_same {n : Nat} (addr : Bool → Fin n)
    (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool)
    (E : ∀ v, park (addr v)=dst v) : prepackedInstall addr dst park=park := by
  funext i
  simp only [prepackedInstall,← E]
  split
  · rename_i h
    rw [h]
  · split
    · rename_i h
      rw [h]
    · rfl

/-- Concatenation of authentic input fields, with the original input
cursor history, exact charged steps and one direct admission to the
conventional mounted machine. -/
theorem prepackedMultitape_load {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) {fields : List (Fin m × List Bool)} {p : PrepackedControl m Q}
    {park out : Fin n → Turing.Tape Bool} (R : PrepackedLoadRoute ports start fields p park out)
    (past rest : List Bool) :
    (prepackedMultitape M start ports).run (prepackedTicks fields)
      (p,Fin.cases (Turing.Tape.mk₂ past (prepackedStream fields++rest)) park)=
    prepackedLift (Turing.Tape.mk₂ ((prepackedStream fields).reverse++past) rest) (start,out) := by
  induction R generalizing past with
  | done park => rfl
  | more i bs tail park out I Blank _ ih =>
    simp only [prepackedTicks,List.map_cons,List.sum_cons,prepackedStream,List.flatMap_cons,List.append_assoc]
    change (prepackedMultitape M start ports).run (prepackedFieldTicks bs+prepackedTicks tail)
      ((.inl (i,.tag) : PrepackedControl m Q),
        Fin.cases (Turing.Tape.mk₂ past (prepackedField bs++(prepackedStream tail++rest))) park)=
      prepackedLift (Turing.Tape.mk₂ ((prepackedField bs++prepackedStream tail).reverse++past) rest) (start,out)
    rw [FixedBitMultitape.run_add]
    have L := prepackedMultitape_field M start ports i I bs past (prepackedStream tail++rest) park
    unfold prepackedFocus at L
    rw [prepackedInstall_same _ _ _ Blank] at L
    rw [L,ih]
    simp only [List.reverse_append,List.append_assoc]

theorem prepackedMultitape_loadInitial {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (ports : Fin m → Bool → Fin n) (fields : List (Fin m × List Bool)) (first : Fin m)
    (out : Fin n → Turing.Tape Bool)
    (R : PrepackedLoadRoute ports start fields (.inl (first,.tag)) (fun _ => Turing.Tape.mk₁ []) out) :
    (prepackedMultitape M start ports).run (prepackedTicks fields) (prepackedInitial first (prepackedStream fields))=
      prepackedLift (Turing.Tape.mk₂ (prepackedStream fields).reverse []) (start,out) := by
  simpa only [List.append_nil,prepackedInitial,Turing.Tape.mk₁] using
    prepackedMultitape_load M start ports R [] []

theorem toomFixedBatchFirstTape {k n : Nat} {Lane : Type} (hk : 0<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomAmbientRootState k Lane)
    (addr : ToomFixedScheduleAddr k Lane) :
    (toomFixedBatchAmbient hk number (.products (.first (.product s)))).tapes (number.symm addr)=
      toomStandardBitTape (match addr with
        | .inl (j,v) => s.bank j v
        | .inr (.inl j) => s.stack j
        | .inr (.inr j) => s.depth j) := by
  simp only [toomFixedBatchAmbient,fixedBatchEncode,Equiv.apply_symm_apply,fixedBatchTape]


/-- A fixed output port encodes one occupied digit as two Boolean
symbols, using the same escape/delimiter convention as the loader. -/
inductive PrepackedDrainPhase where
  | tag | digit | back | check | probe | home | done

private def prepackedDrainCode : PrepackedDrainPhase → Fin 7
  | .tag => 0 | .digit => 1 | .back => 2 | .check => 3 | .probe => 4 | .home => 5 | .done => 6

private def prepackedDrainDecode (i : Fin 7) : PrepackedDrainPhase :=
  match i.val with | 0 => .tag | 1 => .digit | 2 => .back | 3 => .check | 4 => .probe | 5 => .home | _ => .done

private theorem prepackedDrainFinite : Finite PrepackedDrainPhase :=
  Finite.of_injective prepackedDrainCode
    (show Function.LeftInverse prepackedDrainDecode prepackedDrainCode from fun p => by cases p <;> rfl).injective

private def prepackedDrainPlan (head occ data : Bool) :
    PrepackedDrainPhase → PrepackedDrainPhase × (Bool × Option Turing.Dir) × ReciprocalHighHeadAction
  | .tag => if occ then (.digit,(true,some .right),.stay) else (.back,(false,none),.stay)
  | .digit => (.tag,(data,some .right),.keep .right)
  | .back => (.check,(head,some .left),.keep .left)
  | .check => (.probe,(head,some .left),.stay)
  | .probe =>
    if head then (.check,(head,some .left),.keep .left)
    else (.home,(head,some .right),.keep .right)
  | .home => (.done,(head,some .right),.stay)
  | .done => (.done,(head,none),.stay)

/-- A single conventional machine with one fresh Boolean output tape.
The old input and work tapes keep their relative numbering. The old
machine's first halt becomes one paid stationary drain-admission
transition; no computation is replayed. -/
def prepackedOutputMultitape {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) : FixedBitMultitape (Q ⊕ PrepackedDrainPhase) (n+1) where
  controlFinite := by
    have : Finite Q := M.controlFinite
    have : Finite PrepackedDrainPhase := prepackedDrainFinite
    infer_instance
  transition control heads := match control with
    | .inl q =>
      match M.transition q (fun i => heads i.succ) with
      | none => some (.inr .tag,fun i => (heads i,none))
      | some (p,row) => some (.inl p,Fin.cases (heads 0,none) row)
    | .inr .done => none
    | .inr p =>
      let g := prepackedDrainPlan (heads 0) (heads (addr false).succ) (heads (addr true).succ) p
      some (.inr g.1,Fin.cases g.2.1 (prepackedPairAction addr g.2.2 (fun i => heads i.succ)))

def prepackedOutputLift {Q : Type} {n : Nat} (out : Turing.Tape Bool) (s : FixedBitMultitape.Config Q n) :
    FixedBitMultitape.Config (Q ⊕ PrepackedDrainPhase) (n+1) :=
  (.inl s.1,Fin.cases out s.2)

def prepackedDrainBoard {Q : Type} {n : Nat} (p : PrepackedDrainPhase) (out : Turing.Tape Bool)
    (bank : Fin n → Turing.Tape Bool) : FixedBitMultitape.Config (Q ⊕ PrepackedDrainPhase) (n+1) :=
  (.inr p,Fin.cases out bank)

theorem prepackedOutput_liftStep {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (out : Turing.Tape Bool) (s : FixedBitMultitape.Config Q n) :
    (prepackedOutputMultitape M addr).step (prepackedOutputLift out s)=
      some (match M.step s with
        | none => prepackedDrainBoard .tag out s.2
        | some t => prepackedOutputLift out t) := by
  let row := M.transition s.1 (fun i => (s.2 i).head)
  let heads := fun i : Fin (n+1) => (Fin.cases out s.2 i : Turing.Tape Bool).head
  let arms : Option ((Q ⊕ PrepackedDrainPhase) × (Fin (n+1) → Bool × Option Turing.Dir)) :=
    match row with
    | none => some (.inr .tag,fun i => (heads i,none))
    | some (p,g) => some (.inl p,Fin.cases (heads 0,none) g)
  have Esq : (prepackedOutputMultitape M addr).transition (.inl s.1) heads=arms := rfl
  have Eold : M.step s=row.map (fun t => (t.1,prepackedApply s.2 t.2)) := rfl
  change Option.map (fun t => (t.1,prepackedApply (Fin.cases out s.2) t.2))
    ((prepackedOutputMultitape M addr).transition (.inl s.1) heads)=_
  rw [Esq,Eold]
  dsimp only [arms]
  cases E : row with
  | none =>
    apply congrArg some
    refine Prod.ext rfl ?_
    funext j
    exact Turing.Tape.write_self _
  | some r =>
    rcases r with ⟨_,_⟩
    apply congrArg some
    refine Prod.ext rfl ?_
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact Turing.Tape.write_self out

theorem prepackedOutput_runOld {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (out : Turing.Tape Bool) (s : FixedBitMultitape.Config Q n) (m : Nat)
    (Live : ∀ j < m, M.step (M.run j s)≠none) :
    (prepackedOutputMultitape M addr).run m (prepackedOutputLift out s)=
      prepackedOutputLift out (M.run m s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    cases E : M.step s with
    | none => exact (Live 0 (Nat.zero_lt_succ _) E).elim
    | some t =>
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,prepackedOutput_liftStep,E,Option.getD_some]
      apply ih
      intro j J
      have A : M.run j t=M.run (j+1) s := by
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
      rw [A]
      exact Live _ (Nat.succ_lt_succ J)

private def prepackedDrainFocus {Q : Type} {n : Nat} (addr : Bool → Fin n) (p : PrepackedDrainPhase)
    (out : Turing.Tape Bool) (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    FixedBitMultitape.Config (Q ⊕ PrepackedDrainPhase) (n+1) :=
  prepackedDrainBoard p out (prepackedInstall addr dst park)

private def prepackedDrainWrite (out : Turing.Tape Bool) (a : Bool × Option Turing.Dir) : Turing.Tape Bool :=
  match a.2 with | none => out.write a.1 | some d => (out.write a.1).move d

private theorem prepackedDrainAdvance {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (p : PrepackedDrainPhase) (N : p≠.done)
    (out : Turing.Tape Bool) (dst : Bool → Turing.Tape Bool) (park : Fin n → Turing.Tape Bool) :
    let g := prepackedDrainPlan out.head (dst false).head (dst true).head p
    (prepackedOutputMultitape M addr).advance (prepackedDrainFocus addr p out dst park)=
      prepackedDrainFocus addr g.1 (prepackedDrainWrite out g.2.1)
        (fun v => toomFixedScheduleApply (dst v) (reciprocalHighHeadInstruction g.2.2 (fun j => (dst j).head) v)) park := by
  intro g
  let t := prepackedInstall addr dst park
  let r := prepackedDrainPlan out.head (t (addr false)).head (t (addr true)).head p
  have E : (prepackedOutputMultitape M addr).advance (prepackedDrainFocus (Q:=Q) addr p out dst park)=
      (.inr r.1,prepackedApply (Fin.cases out t)
        (Fin.cases r.2.1 (prepackedPairAction addr r.2.2 (fun j => (t j).head)))) := by
    cases p <;> first | contradiction | rfl
  have R : r=g := by
    dsimp only [r,g,t]
    rw [prepackedInstall_at addr I,prepackedInstall_at addr I]
  rw [E,R]
  congr 1
  funext j
  refine Fin.cases rfl (fun u => ?_) j
  exact congrFun (prepackedApply_pair addr I g.2.2 dst park) u

private def prepackedOutputHistory (p : List Bool) : List Bool :=
  p.flatMap (fun x => [x,true])

private theorem prepackedOutputPush (p : List Bool) (x : Bool) :
    ((Turing.Tape.mk₂ p []).write x).move .right=Turing.Tape.mk₂ (x::p) [] := by
  simp only [Turing.Tape.mk₂,Turing.Tape.mk',Turing.Tape.write,Turing.Tape.move,Turing.ListBlank.cons_mk]
  rfl

private theorem prepackedWordRight (p rs : List Bool) (x v : Bool) :
    (prepackedWordTape p (x::rs) v).move .right=prepackedWordTape (x::p) rs v :=
  prepackedMoveRight _ _ _

private theorem prepackedDrainTag {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (p rs : List Bool) (x : Bool)
    (park : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).advance
      (prepackedDrainFocus addr .tag (Turing.Tape.mk₂ (prepackedOutputHistory p) [])
        (prepackedWordTape p (x::rs)) park)=
      prepackedDrainFocus addr .digit (Turing.Tape.mk₂ (true::prepackedOutputHistory p) [])
        (prepackedWordTape p (x::rs)) park := by
  rw [prepackedDrainAdvance M addr I .tag (by intro Z; cases Z)]
  change prepackedDrainFocus addr .digit (((Turing.Tape.mk₂ (prepackedOutputHistory p) []).write true).move .right)
    (prepackedWordTape p (x::rs)) park=_
  rw [prepackedOutputPush]

private theorem prepackedDrainDigit {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (p rs : List Bool) (x : Bool)
    (park : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).advance
      (prepackedDrainFocus addr .digit (Turing.Tape.mk₂ (true::prepackedOutputHistory p) [])
        (prepackedWordTape p (x::rs)) park)=
      prepackedDrainFocus addr .tag (Turing.Tape.mk₂ (prepackedOutputHistory (x::p)) [])
        (prepackedWordTape (x::p) rs) park := by
  rw [prepackedDrainAdvance M addr I .digit (by intro Z; cases Z)]
  change prepackedDrainFocus addr .tag (((Turing.Tape.mk₂ (true::prepackedOutputHistory p) []).write x).move .right)
    (fun v => (((prepackedWordTape p (x::rs) v).write (prepackedWordTape p (x::rs) v).head).move .right)) park=_
  simp only [prepackedOutputPush,Turing.Tape.write_self,prepackedWordRight]
  rfl

private theorem prepackedDrainForward {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (r p : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).run (2*r.length+1)
      (prepackedDrainFocus addr .tag (Turing.Tape.mk₂ (prepackedOutputHistory p) [])
        (prepackedWordTape p r) park)=
      prepackedDrainFocus addr .back (Turing.Tape.mk₂ (prepackedOutputHistory (r.reverse++p)) [false])
        (prepackedWordTape (r.reverse++p) []) park := by
  induction r generalizing p with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add,FixedBitMultitape.run]
    change (prepackedOutputMultitape M addr).advance _=_
    rw [prepackedDrainAdvance M addr I .tag (by intro Z; cases Z)]
    rfl
  | cons x r ih =>
    rw [show 2*(x::r).length+1=(2*r.length+1)+1+1 by simp only [List.length_cons]; omega,
      FixedBitMultitape.run,prepackedDrainTag M addr I,FixedBitMultitape.run,prepackedDrainDigit M addr I,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private def prepackedOutputProbe {Q : Type} {n : Nat} (addr : Bool → Fin n)
    (p r : List Bool) (park : Fin n → Turing.Tape Bool) :
    FixedBitMultitape.Config (Q ⊕ PrepackedDrainPhase) (n+1) :=
  prepackedDrainFocus addr .probe
    (((Turing.Tape.mk₂ (prepackedOutputHistory p) (prepackedField r)).move .left).move .left)
    (fun v => (prepackedWordTape p r v).move .left) park

private theorem prepackedProbeOccupied (p r : List Bool) (x : Bool) :
    (((Turing.Tape.mk₂ (prepackedOutputHistory (x::p)) (prepackedField r)).move .left).move .left)=
      Turing.Tape.mk₂ (prepackedOutputHistory p) (prepackedField (x::r)) := by
  change (((Turing.Tape.mk₂ (x::true::prepackedOutputHistory p) (prepackedField r)).move .left).move .left)=_
  rw [prepackedMoveLeft,prepackedMoveLeft]
  rfl

private theorem prepackedProbeBlank (r : List Bool) :
    (((Turing.Tape.mk₂ [] (prepackedField r)).move .left).move .left).head=false := rfl

private theorem prepackedDrainProbeRun {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (p r : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).run (2*p.length+2) (prepackedOutputProbe addr p r park)=
      prepackedDrainFocus addr .done (Turing.Tape.mk₁ (prepackedField (p.reverse++r)))
        (prepackedWordTape [] (p.reverse++r)) park := by
  induction p generalizing r with
  | nil =>
    dsimp only [prepackedOutputProbe,List.length_nil,List.reverse_nil,List.nil_append]
    rw [Nat.mul_zero,Nat.zero_add,FixedBitMultitape.run,FixedBitMultitape.run]
    change (prepackedOutputMultitape M addr).advance ((prepackedOutputMultitape M addr).advance _)=_
    rw [prepackedDrainAdvance M addr I .probe (by intro Z; cases Z)]
    have B := prepackedProbeBlank r
    simp only [prepackedDrainPlan,prepackedOutputHistory,List.flatMap_nil,B,Bool.false_eq_true,ite_false,
      prepackedDrainWrite,reciprocalHighHeadInstruction,toomFixedScheduleApply,toomStandardBitInstruction,
      Turing.Tape.write_self,Turing.Tape.move_left_right]
    rw [prepackedDrainAdvance M addr I .home (by intro Z; cases Z)]
    simp only [prepackedDrainPlan,prepackedDrainWrite,reciprocalHighHeadInstruction,toomFixedScheduleApply,
      Turing.Tape.write_self,Turing.Tape.mk₁]
    have W : (((Turing.Tape.mk₂ [] (prepackedField r)).move .left).move .left).write false=
        ((Turing.Tape.mk₂ [] (prepackedField r)).move .left).move .left := by
      simpa only [B] using Turing.Tape.write_self
        (((Turing.Tape.mk₂ [] (prepackedField r)).move .left).move .left)
    rw [W,Turing.Tape.move_left_right,Turing.Tape.move_left_right]
  | cons x p ih =>
    unfold prepackedOutputProbe
    rw [prepackedProbeOccupied,funext (prepackedOccupiedLeft p r x)]
    rw [show 2*(x::p).length+2=(2*p.length+2)+1+1 by simp only [List.length_cons]; omega,
      FixedBitMultitape.run,prepackedDrainAdvance M addr I .probe (by intro Z; cases Z)]
    change (prepackedOutputMultitape M addr).run ((2*p.length+2)+1)
      (prepackedDrainFocus addr .check ((Turing.Tape.mk₂ (prepackedOutputHistory p) (prepackedField (x::r))).move .left)
        (fun v => ((prepackedWordTape p (x::r) v).write (prepackedWordTape p (x::r) v).head).move .left) park)=_
    simp only [Turing.Tape.write_self]
    rw [FixedBitMultitape.run,prepackedDrainAdvance M addr I .check (by intro Z; cases Z)]
    change (prepackedOutputMultitape M addr).run (2*p.length+2)
      (prepackedOutputProbe addr p (x::r) park)=_
    rw [ih]
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

/-- The scan emits exactly two bits for every occupied cell,
then one delimiter. The parity-guided output rewind simultaneously
restores the original residue heads, costing no extra tape pass. -/
theorem prepackedDrainRun {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (r : List Bool) (park : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).run (4*r.length+5)
      (prepackedDrainFocus addr .tag (Turing.Tape.mk₁ []) (prepackedWordTape [] r) park)=
    prepackedDrainFocus addr .done (Turing.Tape.mk₁ (prepackedField r)) (prepackedWordTape [] r) park := by
  rw [show 4*r.length+5=(2*r.length+1)+((2*r.length+2)+1+1) by omega,
    FixedBitMultitape.run_add]
  have F := prepackedDrainForward M addr I r [] park
  change (prepackedOutputMultitape M addr).run ((2*r.length+2)+1+1)
    ((prepackedOutputMultitape M addr).run (2*r.length+1)
      (prepackedDrainFocus addr .tag (Turing.Tape.mk₂ (prepackedOutputHistory []) [])
        (prepackedWordTape [] r) park))=_
  rw [F,List.append_nil,FixedBitMultitape.run,prepackedDrainAdvance M addr I .back (by intro Z; cases Z)]
  simp only [prepackedDrainPlan,prepackedDrainWrite,reciprocalHighHeadInstruction,toomFixedScheduleApply,
    toomStandardBitInstruction,Turing.Tape.write_self]
  rw [FixedBitMultitape.run,prepackedDrainAdvance M addr I .check (by intro Z; cases Z)]
  change (prepackedOutputMultitape M addr).run (2*r.length+2) (prepackedOutputProbe addr r.reverse [] park)=_
  rw [← (List.length_reverse (as:=r)),prepackedDrainProbeRun M addr I]
  simp only [List.reverse_reverse,List.append_nil]

/-- At the original arithmetic halt, including all previous input
and work tapes, pay one admission tick and the exact linear drain.
The ordinary output is rewound and the whole old bank is restored. -/
theorem prepackedOutput_serialize {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (I : Function.Injective addr) (s : FixedBitMultitape.Config Q n)
    (r : List Bool) (Halt : M.step s=none)
    (V : ∀ v, s.2 (addr v)=prepackedWordTape [] r v) :
    (prepackedOutputMultitape M addr).run (4*r.length+6) (prepackedOutputLift (Turing.Tape.mk₁ []) s)=
      prepackedDrainBoard .done (Turing.Tape.mk₁ (prepackedField r)) s.2 := by
  have E := prepackedInstall_same addr (prepackedWordTape [] r) s.2 V
  have R := prepackedDrainRun M addr I r s.2
  unfold prepackedDrainFocus at R
  rw [E] at R
  rw [show 4*r.length+6=(4*r.length+5)+1 by omega,FixedBitMultitape.run,FixedBitMultitape.advance,
    prepackedOutput_liftStep,Halt]
  exact R

theorem prepackedOutput_done {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (addr : Bool → Fin n) (out : Turing.Tape Bool) (bank : Fin n → Turing.Tape Bool) :
    (prepackedOutputMultitape M addr).step (prepackedDrainBoard .done out bank)=none := rfl

theorem toomFixedBatchOutput_pair {k n : Nat} {Lane : Type} {hk : 0<k} (b : BatchCorrectionWires Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedBatchState k n hk)
    (out : Bool → Turing.Tape Bool) (R : toomFixedBatchOutput b number s=some out) (v : Bool) :
    s.tapes (number.symm (.inl (b 9,v)))=out v := by
  unfold toomFixedBatchOutput at R
  split at R
  · exact congrFun (Option.some.inj R) v
  · cases R

end PrimeFieldTapeLedger.ReducedAddTape
