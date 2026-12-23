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

/-- One step reads the heads of a fixed vector, evaluates the
original physical instruction table and writes/moves each named tape
once. The numbering and injection are immutable machine parameters. -/
def toomFixedScheduleTick {k n : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (s : ToomFixedScheduleState k n) :
    ToomFixedScheduleState k n × List Bool :=
  let read := fun j => (s.tapes (number.symm (toomFixedScheduleWire b j))).head
  let p := flatResumePlan read s.control
  (⟨p.next,fun i => toomFixedScheduleApply (s.tapes i)
    ((toomFixedScheduleRole b (number i)).bind (flatResumePortInstruction p read))⟩,[])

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
    | none => simp only [toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,E,
        Option.map_none,Option.bind_none,toomFixedScheduleApply]
    | some a =>
      simp only [toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,E,
        Option.map_some,Option.bind_some]
      exact toomFixedScheduleApplyRail r g (.inl (a,v))
  | inr j =>
    simp only [toomFixedScheduleEncode,Q,toomFixedScheduleRole,toomFixedScheduleLane,Option.bind_some]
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

end PrimeFieldTapeLedger.ReducedAddTape
