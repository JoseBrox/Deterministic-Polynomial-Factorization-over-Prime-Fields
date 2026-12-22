import FactorizationAlgebra.MountedToomFlatBasePrefixBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The extra schedule count is the actual non-issuing child sentinel. -/
def flatBaseReadbackEnd (k : Nat) : ToomStackTag k :=
  flatBasePrefixCount k (toomPointCount k) (Nat.le_refl _)

inductive FlatBaseReadbackPhase where
  | terminal | sitesReady | childrenReady | interpolate
  deriving DecidableEq

structure FlatBaseReadbackBits (k : Nat) where
  phase : FlatBaseReadbackPhase
  board : ToomBaseSixParentBoard k

/-- With the real parent-return state as input, admit exactly the
terminal count. A genuine next site remains owned by the dispatcher. -/
def flatBaseReadbackEnter {k : Nat} (s : ToomBaseSixResume k) :
    Option (FlatBaseReadbackBits k) :=
  match s with
  | .choose count b =>
    if count.val=toomPointCount k then some ⟨.terminal,b⟩ else none
  | _ => none

/-- Three control-only bit ticks. Retag the same physical bank: there
are no scans, writes, moves, new heads or fresh stacks at these gates. -/
def flatBaseReadbackBitTick {k : Nat} (s : FlatBaseReadbackBits k) :
    FlatBaseReadbackBits k × List Bool :=
  let v := match s.phase with
    | .terminal => FlatBaseReadbackPhase.sitesReady
    | .sitesReady => .childrenReady
    | .childrenReady => .interpolate
    | .interpolate => .interpolate
  (⟨v,s.board⟩,[])

theorem flatBaseReadbackNonterminal {k : Nat} (c : ToomStackTag k) (s : ToomBaseSixParentBoard k)
    (H : c.val<toomPointCount k) : flatBaseReadbackEnter (.choose c s)=none := by
  simp [flatBaseReadbackEnter, Nat.ne_of_lt H]

abbrev FlatBaseReadbackHandoff (k : Nat) := ToomBaseSixResume k ⊕ FlatBaseReadbackBits k

/-- Fuse the zero-cost representation change at the sentinel with
the first real control tick. On the way to a parent choice, the
existing tag reader and reattachment run unchanged. -/
def flatBaseReadbackHandoffTick {k : Nat} :
    FlatBaseReadbackHandoff k → FlatBaseReadbackHandoff k × List Bool
  | .inl s => match flatBaseReadbackEnter s with
    | none =>
      let v := toomBaseSixResumeTick s
      (.inl v.1,v.2)
    | some t =>
      let v := flatBaseReadbackBitTick t
      (.inr v.1,v.2)
  | .inr s =>
    let v := flatBaseReadbackBitTick s
    (.inr v.1,v.2)

theorem flatBaseReadbackHandoffChoose {k : Nat} (s : ToomBaseSixParentBoard k) :
    execute flatBaseReadbackHandoffTick 3 (.inl (.choose (flatBaseReadbackEnd k) s))=
      (.inr ⟨.interpolate,s⟩,[]) := by
  have E : flatBaseReadbackEnter (.choose (flatBaseReadbackEnd k) s)=some ⟨.terminal,s⟩ := by
    simp [flatBaseReadbackEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  simp only [execute.eq_2,flatBaseReadbackHandoffTick,E,flatBaseReadbackBitTick]
  rfl

theorem flatBaseReadbackHandoffTag {k : Nat} (d : Unit → ContinuationBitTape)
    (f : ToomBaseSixPopFrame k) (s : ToomBaseSixParentBoard k)
    (H : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd k) s,[])) :
    execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d f))=(.inr ⟨.interpolate,s⟩,[]) := by
  let start : ToomBaseSixResume k := .readTag d f
  have E : flatBaseReadbackEnter (toomBaseSixResumeTick start).1=none := by
    simp only [start,toomBaseSixResumeTick]
    split <;> rfl
  have Lift (x : ToomBaseSixResume k) (U : flatBaseReadbackEnter x=none) :
      flatBaseReadbackHandoffTick (.inl x) =
        (.inl (toomBaseSixResumeTick x).1,(toomBaseSixResumeTick x).2) := by
    rw [flatBaseReadbackHandoffTick,U]
  have B : execute flatBaseReadbackHandoffTick 2 (.inl (.readTag d f)) =
      (.inl (.choose (flatBaseReadbackEnd k) s),[]) := by
    have Q := congrArg (fun v => (Sum.inl v.1,v.2) : ToomBaseSixResume k × List Bool →
      FlatBaseReadbackHandoff k × List Bool) H
    simpa only [← show start=.readTag d f from rfl,execute.eq_2,execute.eq_1,
      Lift start rfl, Lift _ E] using Q
  rw [show (5:Nat)=2+3 from rfl,execute_add,B]
  change ((execute flatBaseReadbackHandoffTick 3 (.inl (.choose (flatBaseReadbackEnd k) s))).1,
    []++(execute flatBaseReadbackHandoffTick 3 (.inl (.choose (flatBaseReadbackEnd k) s))).2)=_
  rw [flatBaseReadbackHandoffChoose]
  rfl

/-- The delay coordinate is exactly the frame's original delay tape. -/
def flatBaseReadbackDelay {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    ToomGlobalRole k :=
  a (.inr (Fin.castAdd 9 (Fin.natAdd (toomStackSlots k) i)))

def flatBaseReadbackBank {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) :
    ToomSampleBank (toomPointCount k) :=
  let f := fun j => p (a j)
  ⟨(toomRolePointBank f).product,(toomRolePending f).finish.delays⟩

/-- No ordering is supplied by the caller: the role decoder's product
coordinate is exactly the physical product of that same site. -/
theorem flatBaseReadbackOrdered {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) :
    (flatBaseReadbackBank a p).samples i=p (flatBasePrefixSlot a i 2) := by
  change p (a (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k)
    (Fin.natAdd (toomPointCount k+toomPointCount k) i))))) = p (a (toomRolePoint i 2))
  congr 2
  apply congrArg Sum.inr
  apply Fin.ext
  change toomPointCount k+toomPointCount k+i.val=i.val+2*toomPointCount k
  omega

/-- This is the original global controller's first readback choice,
with its existing schedule, retained rails, ruling and output. -/
def flatBaseReadbackChooseRef {B : Type} {k : Nat} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) : ToomFlatState B k :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback
    (.interpolate (.choose 0 (flatBaseReadbackBank a p) h.finish.accumulator)
      h.finish.ruler h.finish.scratch h.finish.output)
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

private def flatBaseReadbackSitesReadyRef {B : Type} {k : Nat} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) : ToomFlatState B k :=
  ⟨.toom (.layer (.sites (.ready bank a p z))),marks⟩

theorem flatBaseReadbackReferenceGates {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) :
    execute (toomFlatTick hk) 3 (flatBasePrefixChooseRef bank marks a p z (flatBaseReadbackEnd k)) =
      (flatBaseReadbackChooseRef bank marks a p z,[]) := by
  have E : toomFlatTick hk (flatBasePrefixChooseRef bank marks a p z (flatBaseReadbackEnd k)) =
      (flatBaseReadbackSitesReadyRef bank marks a p z,[]) := by
    have Step {S : Type} (P : ToomGlobalChild B S k) :
        toomRoleArithmeticTick P (.choose (flatBaseReadbackEnd k) bank a p z) = (.ready bank a p z,[]) := by
      simp [toomRoleArithmeticTick,flatBaseReadbackEnd,flatBasePrefixCount]
    change ((⟨.toom (.layer (.sites
      (@toomRoleArithmeticTick B _ k _ (.choose (flatBaseReadbackEnd k) bank a p z)).1)),marks⟩ : ToomFlatState B k),
      (@toomRoleArithmeticTick B _ k _ (.choose (flatBaseReadbackEnd k) bank a p z)).2)=_
    rw [Step]
    rfl
  have F : execute (toomFlatTick hk) 2 (flatBaseReadbackSitesReadyRef bank marks a p z) =
      (flatBaseReadbackChooseRef bank marks a p z,[]) := rfl
  rw [show (3:Nat)=1+2 from rfl,execute_add]
  have E' : execute (toomFlatTick hk) 1 (flatBasePrefixChooseRef bank marks a p z (flatBaseReadbackEnd k)) =
      (flatBaseReadbackSitesReadyRef bank marks a p z,[]) := by
    simp only [execute.eq_2,execute.eq_1,E,List.nil_append]
  rw [E']
  change ((execute (toomFlatTick hk) 2 (flatBaseReadbackSitesReadyRef bank marks a p z)).1,
    []++(execute (toomFlatTick hk) 2 (flatBaseReadbackSitesReadyRef bank marks a p z)).2)=_
  rw [F]
  rfl

/-- Original terminal-bit entry and exact original reference both
retain the entire mounted bank, not only its decoded output list. -/
structure FlatBaseReadbackReceipt {B : Type} {k : Nat} (hk : 0<k) (bank : B)
    (marks : List Unit) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (s : ToomBaseSixParentBoard k) : Prop where
  enter : flatBaseReadbackEnter (.choose (flatBaseReadbackEnd k) s)=some ⟨.terminal,s⟩
  gates : execute flatBaseReadbackBitTick 3 ⟨.terminal,s⟩=(⟨.interpolate,s⟩,[])
  joined : execute flatBaseReadbackHandoffTick 3 (.inl (.choose (flatBaseReadbackEnd k) s))=
    (.inr ⟨.interpolate,s⟩,[])
  reference : execute (toomFlatTick hk) 3 (flatBasePrefixChooseRef bank marks a p z (flatBaseReadbackEnd k)) =
    (flatBaseReadbackChooseRef bank marks a p z,[])
  samples : ∀ i, WordBitView (s.bank (s.layout (toomRolePoint i 2))) ((flatBaseReadbackBank a p).samples i)
  delays : ∀ i, WordBitView (s.bank (flatBaseReadbackDelay s.layout i)) ((flatBaseReadbackBank a p).delays i)
  owned : FlatBasePrefixOwned a p z marks s

theorem mountedToomFlatBaseReadback {B : Type} {k : Nat} (hk : 0<k) (bank : B)
    (marks : List Unit) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (s : ToomBaseSixParentBoard k) (S : FlatBasePrefixOwned a p z marks s) :
    FlatBaseReadbackReceipt hk bank marks a p z s := by
  refine ⟨?_,rfl,flatBaseReadbackHandoffChoose s,flatBaseReadbackReferenceGates hk bank marks a p z,?_,?_,S⟩
  · simp [flatBaseReadbackEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  · intro i
    rw [S.layout,flatBaseReadbackOrdered a p]
    exact S.words _
  · intro i
    rw [S.layout]
    exact S.words _

/-- Extend an actual nonempty prefix ending at the sentinel. Earlier
sites keep their already authenticated products, newly reached sites
contribute their real base products, and the next phase is the original
interpolation controller, not an externally requested child. -/
theorem mountedToomFlatBasePrefixReadback {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {z : ToomRoleStack k} {lo m : Nat} {H : lo+(m+1)≤toomPointCount k}
    {p q : ToomPhysicalPorts k} {s u : ToomBaseSixParentBoard k} {P R : Nat}
    (F : FlatBasePrefixResult hk bank marks a z lo (m+1) H p q s u P R)
    (End : lo+(m+1)=toomPointCount k) :
    (∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k),
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd k) u,[]) ∧
      execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d f))=(.inr ⟨.interpolate,u⟩,[])) ∧
    FlatBaseReadbackReceipt hk bank marks a q z u ∧
    (∀ i : Fin (toomPointCount k), (flatBaseReadbackBank a q).samples i =
      if lo ≤ i.val then flatBasePrefixProduct a p i else p (flatBasePrefixSlot a i 2)) ∧
    ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
      (flatBaseReadbackChooseRef bank marks a q z) [] (R+3) := by
  have E : flatBasePrefixCount k (lo+(m+1)) H=flatBaseReadbackEnd k := Fin.ext End
  have T := F.trace.lastChoose H
  rw [E] at T
  have Q := mountedToomFlatBaseReadback hk bank marks a q z u F.board
  obtain ⟨d,f,W⟩ := T
  refine ⟨⟨d,f,W,flatBaseReadbackHandoffTag d f u W⟩,Q,?_,?_⟩
  · intro i
    rw [flatBaseReadbackOrdered a q]
    by_cases I : lo ≤ i.val
    · rw [ite_eq_left I]
      have J := i.isLt
      exact F.products i I (by omega)
    · rw [ite_eq_right I]
      apply F.stable
      intro j J _
      exact flatBasePrefixSlotApart a i j 2 2 (Or.inl (fun V => by
        have L := congrArg Fin.val V
        omega))
  · have V := F.ref
    rw [E] at V
    exact V.join ⟨3,Nat.le_refl _,Q.reference⟩

end PrimeFieldTapeLedger.ReducedAddTape
