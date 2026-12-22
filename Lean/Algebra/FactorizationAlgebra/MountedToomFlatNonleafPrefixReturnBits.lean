import FactorizationAlgebra.MountedToomFlatNonleafGrandchildrenBits
import FactorizationAlgebra.MountedToomFlatActiveNonleafPopBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The arithmetic receipt starts at the reached product sentinel
and ends at the original normalization-ready board. The three
charges describe consecutive executions, not a fresh arithmetic mount. -/
structure FlatNonleafPrefixNormalizeReceipt {B : Type} {k : Nat} (hk : 0<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (z : ToomRoleStack k) (w width : Nat) (ruler : List Bool)
    (s seek first : ToomBaseSixParentBoard k) (bit : Bool) (tail : List Bool)
    (out : FlatMountedNormalizeState k) : Prop where
  readback : FlatBaseReadbackReceipt hk bank marks a p z s
  lastTag : ∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k),
    execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d f))=(.inr ⟨.interpolate,s⟩,[])
  sweep : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail
  normalize : ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out []
    (8*(bit::tail).length+4*ruler.length+16)
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatBaseReadbackEnd k))
    (flatMountedNormalizeRef bank marks a p z (mountedFinishReady k ruler (flatMountedNormalizeProduct a p))) []
    (3+(toomPointCount k*toomPointCount k*(2*toomAccumulatorWidth (toomPointCount k) w width+4)+3)+
      (4*(bit::tail).length+2*ruler.length+8))
  complete : FlatMountedNormalizeCompleted out a ruler (flatMountedNormalizeProduct a p)
  keep : FlatMountedNormalizeKeep first out.board
  frame : ContinuationBitView (toomContinuationCodec k) out.board.stack z
  depth : ContinuationBitView toomDepthBitCodec out.board.depth marks

/-- Run actual terminal readback, the whole signed sweep and timed
division on the literally reached product bank. The supplied child
identities constrain the already computed output rows, not their execution. -/
theorem mountedToomFlatNonleafPrefixNormalize {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {z : ToomRoleStack k} {lo m : Nat} {H : lo+(m+1)≤toomPointCount k}
    {p q : ToomPhysicalPorts k} {s u : ToomBaseSixParentBoard k} {P T : Nat}
    (F : FlatBasePrefixResult hk bank marks a z lo (m+1) H p q s u P T)
    (End : lo+(m+1)=toomPointCount k)
    (w width : Nat) (ruler : List Bool)
    (Fit : FlatSignedSweepFit a q w width) (C : FlatFullReadbackChildren a q w) (Clean : FlatFullReadbackClean a q)
    (Zero : q (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩)
    (X : (q (a (.inl 0))).rest.length≤k*w) (Y : (q (a (.inl 1))).rest.length≤k*w)
    (Ru : q (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(q (a (.inl 0))).rest.length+(q (a (.inl 1))).rest.length) :
    ∃ seek first bit tail out, FlatNonleafPrefixNormalizeReceipt hk bank marks a q z w width ruler u seek first bit tail out := by
  obtain ⟨⟨d,f,_,Tag⟩,R,_,_⟩ := mountedToomFlatBasePrefixReadback F End
  obtain ⟨seek,first,bit,tail,D⟩ := mountedToomFlatFullReadback R w width Fit Clean Zero
  obtain ⟨out,Run,Ref,Complete,Keep⟩ := mountedToomFlatNormalizeSameBoard D C Clean X Y ruler Ru Width
  have Gate : ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank marks a q z (flatBaseReadbackEnd k))
      (flatBaseReadbackChooseRef bank marks a q z) [] 3 := ⟨3,Nat.le_refl _,R.reference⟩
  refine ⟨seek,first,bit,tail,out,⟨R,⟨d,f,Tag⟩,D,Run,(Gate.join D.refRun).join Ref,Complete,Keep,?_,?_⟩⟩
  · rw [Keep.stack,D.firstStack,D.keep.stack]
    exact R.owned.stack
  · rw [Keep.depth,D.firstDepth,D.keep.depth]
    exact R.owned.depth

/-- The real normalized nonleaf is reclaimed and returned on the
existing saved frame. No representation of a completed base case
is manufactured. The result remains on the original raw pair. -/
theorem mountedToomFlatNonleafPrefixReattach {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {ports q : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {ruler : List Bool}
    {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool} {out : FlatMountedNormalizeState k}
    (N : FlatNonleafPrefixNormalizeReceipt hk bank (()::marks) (toomChildRoleLayout a i) q
      (toomRoleImage a i ports z) w width ruler s seek first bit tail out)
    (R : ∀ j, (ports j).past=[]) :
    let b := toomChildRoleLayout a i
    let img := toomRoleImage a i ports z
    let product := canonicalBits ruler.length (flatMountedNormalizeProduct b q)
    ∃ (done : ToomBaseSixParentBoard k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
      (parent : ToomBaseSixParentBoard k),
      FlatActiveReclaimReceipt hk bank (()::marks) b q img ruler product (flatActiveReclaimCap b q ruler) out.board done ∧
      FlatActiveNonleafPopReceipt hk bank marks a i ports z q product done d f parent := by
  intro b img product
  obtain ⟨done,_Enter,E,S,D⟩ := mountedToomFlatActiveReturnFromNormalize N.readback N.sweep N.complete N.keep
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatActiveNonleafPop a i ports z E S D R
  exact ⟨done,d,f,parent,E,P⟩

/-- All arithmetic auxiliaries of the previously evaluated arity-two
child are located on their original ready-bank rails. -/
theorem flatNestedReadbackInitialWords2 {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (ext : WordHead) :
    let p := flatFreshChildNestedBank a h xs ys ruler ext
    p (a (.inl 0))=⟨[],xs⟩ ∧ p (a (.inl 1))=⟨[],ys⟩ ∧
    p (flatFullReadbackOutput a)=h.product ∧ p (flatFullReadbackScratch a)=⟨[],[]⟩ ∧
    p (flatFullReadbackRuler a)=ext ∧
    p (flatSignedSweepAccumulator a)=⟨[],List.replicate (flatFanIngressAnchor 2 ruler.length) false⟩ ∧
    ∀ j, p (flatSignedSweepDelay a j)=⟨[],List.replicate (ruler.length*j.val) false⟩ := by
  intro p
  let f := flatFanPreparedState (k:=2) ruler
  have W := flatFanPreparedWidths (k:=2) ruler
  have Acc : p (flatSignedSweepAccumulator a)=f.ports .accumulator := by
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatSignedSweepAccumulator,Equiv.symm_apply_apply]
    rfl
  have Delay (j : Fin (toomPointCount 2)) : p (flatSignedSweepDelay a j)=f.ports (.delay j) := by
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatSignedSweepDelay,flatBaseReadbackDelay,Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  refine ⟨?_,?_,?_,?_,?_,Acc.trans (W ⟨0,by decide⟩).2.2.2,fun j => (Delay j).trans (W j).2.2.1⟩
  · simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  · simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  · simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatFullReadbackOutput,Equiv.symm_apply_apply]
    rfl
  · simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatFullReadbackScratch,Equiv.symm_apply_apply]
    rfl
  · simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatFullReadbackRuler,Equiv.symm_apply_apply]
    rfl

theorem flatNestedPrefixReadbackStable2 {B : Type} {hk : 0<2} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {z : ToomRoleStack 2} {p q : ToomPhysicalPorts 2}
    {s u : ToomBaseSixParentBoard 2} {P T : Nat}
    (F : FlatBasePrefixResult hk bank marks a z 0 3 (by decide) p q s u P T) :
    (∀ i : Fin 3, q (a (.inl i))=p (a (.inl i))) ∧
    (∀ j : Fin (toomRoleLoanCount 2), 9≤j.val → q (a (.inr j))=p (a (.inr j))) := by
  refine ⟨?_,?_⟩
  · intro j
    apply F.stable
    intro i _ _ E
    have H := a.injective E
    cases H
  · intro j J
    apply F.stable
    intro i _ _ E
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change j.val=i.val+2*3 at H
    have I : i.val<3 := i.isLt
    omega

end PrimeFieldTapeLedger.ReducedAddTape
