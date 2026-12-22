import FactorizationAlgebra.MountedToomFlatSignedSweepBits
import FactorizationAlgebra.MountedToomNormalizeBits

namespace PrimeFieldTapeLedger.ReducedAddTape

def flatFullReadbackRuler (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (4 : Fin 9)))

def flatFullReadbackScratch (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (5 : Fin 9)))

def flatFullReadbackOutput (a : ToomRoleLayout k) : ToomGlobalRole k := a (.inl 2)

def flatFullReadbackEnd (k : Nat) : FlatSignedSweepCount k :=
  ⟨toomPointCount k*toomPointCount k,Nat.lt_succ_self _⟩

private theorem fullReadbackAuxDistinct (a : ToomRoleLayout k) (j : Fin 9) (J : 4≤j.val) :
    let x := a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) j))
    x≠flatSignedSweepAccumulator a ∧ (∀ r, x≠flatSignedSweepDelay a r) ∧
      (∀ i, x≠flatSignedSweepSample a i) := by
  intro x
  refine ⟨?_,?_,?_⟩
  · intro E
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomStackSlots k+toomPointCount k+j.val=toomStackSlots k+toomPointCount k+3 at H
    omega
  · intro r E
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomStackSlots k+toomPointCount k+j.val=toomStackSlots k+r.val at H
    have R := r.isLt
    omega
  · intro i E
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomStackSlots k+toomPointCount k+j.val=i.val+2*toomPointCount k at H
    have I := i.isLt
    unfold toomStackSlots at H
    omega

private theorem fullReadbackRawDistinct (a : ToomRoleLayout k) (r : Fin 3) :
    a (.inl r)≠flatSignedSweepAccumulator a ∧ (∀ j, a (.inl r)≠flatSignedSweepDelay a j) ∧
      (∀ i, a (.inl r)≠flatSignedSweepSample a i) := by
  refine ⟨?_,?_,?_⟩
  · intro E
    have H := a.injective E
    cases H
  · intro _ E
    have H := a.injective E
    cases H
  · intro _ E
    have H := a.injective E
    cases H

private theorem fullReadbackRulerScratch (a : ToomRoleLayout k) :
    flatFullReadbackRuler a≠flatFullReadbackScratch a := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+toomPointCount k+4=toomStackSlots k+toomPointCount k+5 at H
  omega

private theorem fullReadbackOutputScratch (a : ToomRoleLayout k) :
    flatFullReadbackOutput a≠flatFullReadbackScratch a := by
  intro E
  have H := a.injective E
  cases H

/-- After the original terminal slot, the original readback engine
selects the numerator, quotient scratch, ruler and output on the
existing board. The first seek column moves just two of those pairs. -/
def flatFullReadbackFirstMove (s : ToomBaseSixParentBoard k) : ToomBaseSixParentBoard k :=
  let a := flatSignedSweepAccumulator s.layout
  let q := flatFullReadbackScratch s.layout
  {s with bank := fun j =>
    if j=a then wordBitKeep (s.bank j) .right
    else if j=q then wordBitMove (s.bank j) (wordBitCode false) .right
    else s.bank j}

inductive FlatFullReadbackState (k : Nat) where
  | interpolate (s : FlatSignedSweepState k)
  | seek (board : ToomBaseSixParentBoard k)
  | first (board : ToomBaseSixParentBoard k)
  | empty (board : ToomBaseSixParentBoard k)

def flatFullReadbackTick : FlatFullReadbackState k → FlatFullReadbackState k × List Bool
  | .interpolate (.ready s) => (.seek s,[])
  | .interpolate s => let t := flatSignedSweepTick s; (.interpolate t.1,t.2)
  | .seek s =>
    if (s.bank (flatSignedSweepAccumulator s.layout) false).current then (.first (flatFullReadbackFirstMove s),[])
    else (.empty s,[])
  | s@(.first _) | s@(.empty _) => (s,[])

private def fullReadbackDone : FlatSignedSweepState k → Bool
  | .ready _ => true
  | _ => false

private def fullReadbackEnter : FlatSignedSweepState k → FlatFullReadbackState k
  | .ready s => .seek s
  | s => .interpolate s

private theorem fullReadbackIdle (s : FlatSignedSweepState k) (H : fullReadbackDone s=true) :
    flatSignedSweepTick s=(s,[]) := by
  cases s <;> first | rfl | contradiction

theorem flatFullReadbackJoin {s : FlatSignedSweepState k} {out : ToomBaseSixParentBoard k} {cap : Nat}
    (H : ChargedSegment flatSignedSweepTick s (.choose (flatFullReadbackEnd k) out) [] cap) :
    ChargedSegment flatFullReadbackTick (.interpolate s) (.seek out) [] (cap+2) := by
  obtain ⟨n,C,E⟩ := H
  have K : execute flatSignedSweepTick (n+1) s=(.ready out,[]) := by
    rw [execute_add,E]
    simp [execute,flatSignedSweepTick,flatFullReadbackEnd]
  obtain ⟨m,M,F⟩ := toomChargedRoute flatSignedSweepTick flatFullReadbackTick fullReadbackDone
    .interpolate fullReadbackEnter fullReadbackIdle
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction) K rfl
  exact ⟨m,by omega,F⟩

/-- The divider requests blank real scratch and output, not computed
readback. This is checked against the originally mounted word views. -/
structure FlatFullReadbackClean (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) : Prop where
  scratch : p (flatFullReadbackScratch a)=⟨[],[]⟩
  output : p (flatFullReadbackOutput a)=⟨[],[]⟩

structure FlatFullReadbackAux (s : ToomBaseSixParentBoard k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (q : WordHead) : Prop where
  ruler : WordBitView (s.bank (flatFullReadbackRuler a)) (p (flatFullReadbackRuler a))
  scratch : WordBitView (s.bank (flatFullReadbackScratch a)) q
  output : WordBitView (s.bank (flatFullReadbackOutput a)) ⟨[],[]⟩

theorem flatFullReadbackAuxTransport {a : ToomRoleLayout k} {s t : ToomBaseSixParentBoard k}
    {p : ToomPhysicalPorts k} (K : FlatSignedSweepKeep a s t) (V : FlatFullReadbackAux s a p ⟨[],[]⟩) :
    FlatFullReadbackAux t a p ⟨[],[]⟩ := by
  have R := fullReadbackAuxDistinct a 4 (by decide)
  have S := fullReadbackAuxDistinct a 5 (by decide)
  have O := fullReadbackRawDistinct a 2
  exact ⟨(K.other _ R.1 R.2.1 R.2.2).symm ▸ V.ruler,
    (K.other _ S.1 S.2.1 S.2.2).symm ▸ V.scratch,(K.other _ O.1 O.2.1 O.2.2).symm ▸ V.output⟩

theorem flatFullReadbackFirstColumn {s : ToomBaseSixParentBoard k} {a : ToomRoleLayout k}
    {p : ToomPhysicalPorts k} (bit : Bool) (rest : List Bool) (L : s.layout=a)
    (V : WordBitView (s.bank (flatSignedSweepAccumulator a)) ⟨[],bit::rest⟩)
    (A : FlatFullReadbackAux s a p ⟨[],[]⟩) :
    flatFullReadbackTick (.seek s)=(.first (flatFullReadbackFirstMove s),[]) ∧
    WordBitView ((flatFullReadbackFirstMove s).bank (flatSignedSweepAccumulator a)) ⟨[bit],rest⟩ ∧
    FlatFullReadbackAux (flatFullReadbackFirstMove s) a p ⟨[false],[]⟩ ∧
    (∀ j, j≠flatSignedSweepAccumulator a → j≠flatFullReadbackScratch a → (flatFullReadbackFirstMove s).bank j=s.bank j) := by
  have Occ : (s.bank (flatSignedSweepAccumulator a) false).current=true := V.current false
  have K (j : ToomGlobalRole k) (A : j≠flatSignedSweepAccumulator a) (Q : j≠flatFullReadbackScratch a) :
      (flatFullReadbackFirstMove s).bank j=s.bank j := by
    simp only [flatFullReadbackFirstMove,L,ite_eq_right A,ite_eq_right Q]
  refine ⟨by simp only [flatFullReadbackTick,L,Occ,ite_true],?_,⟨?_,?_,?_⟩,K⟩
  · simp only [flatFullReadbackFirstMove,L,ite_true,wordBitKeep]
    have W (i : Bool) := V.current i
    change ∀ i, (s.bank (flatSignedSweepAccumulator a) i).current=wordBitCode bit i at W
    simp only [W]
    exact wordBitView_writeRight _ ⟨[],bit::rest⟩ bit V
  · have R : flatFullReadbackRuler a≠flatSignedSweepAccumulator a :=
      (fullReadbackAuxDistinct a 4 (by decide)).1
    rw [K _ R (fullReadbackRulerScratch a)]
    exact A.ruler
  · have Q : flatFullReadbackScratch a≠flatSignedSweepAccumulator a :=
      (fullReadbackAuxDistinct a 5 (by decide)).1
    simp only [flatFullReadbackFirstMove,L,ite_eq_right Q,ite_true]
    exact wordBitView_writeRight _ ⟨[],[]⟩ false A.scratch
  · have O : flatFullReadbackOutput a≠flatSignedSweepAccumulator a := (fullReadbackRawDistinct a 2).1
    rw [K _ O (fullReadbackOutputScratch a)]
    exact A.output

def flatFullReadbackRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : FixedDivideState (toomFixedDivisor k)) : ToomFlatState B k :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback
    (.normalize (.division s (p (flatFullReadbackRuler a)) (p (flatFullReadbackOutput a))) (flatSignedSweepMantle a p))
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

theorem flatFullReadbackGatesRef {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (num : List Bool) :
    execute (toomFlatTick hk) 2 (flatSignedSweepChooseRef bank marks a p z (flatFullReadbackEnd k) num) =
      (flatFullReadbackRef bank marks a p z ⟨.seek,⟨[],num⟩,p (flatFullReadbackScratch a)⟩,[]) := by
  let n := toomPointCount k
  let b := flatSignedSweepMantle a p
  let s := flatSignedSweepShell bank marks a p z
  have E : toomFlatTick hk (flatSignedSweepChooseRef bank marks a p z (flatFullReadbackEnd k) num) =
      (s (.ready b ⟨[],num⟩),[]) := by
    change (let v := toomInterpolationTick (frozenToomWeights n) (.choose (flatFullReadbackEnd k) b ⟨[],num⟩)
      (s v.1,v.2))=_
    simp [toomInterpolationTick,flatFullReadbackEnd,n]
  simp only [execute.eq_2,execute.eq_1,E,List.nil_append]
  rfl

theorem flatFullReadbackFirstRef {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (bit : Bool) (rest : List Bool)
    (C : FlatFullReadbackClean a p) :
    execute (toomFlatTick hk) 3 (flatSignedSweepChooseRef bank marks a p z (flatFullReadbackEnd k) (bit::rest))=
      (flatFullReadbackRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩,[]) := by
  rw [show (3:Nat)=2+1 from rfl,execute_add,flatFullReadbackGatesRef,C.scratch]
  rfl

theorem flatFullReadbackMask (n w : Nat) (samples : Nat → Int) :
    toomMaskedSum n w samples (toomPrefixMask n (n*n))=toomScaledWord n w samples := by
  unfold toomMaskedSum toomScaledWord
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have J := Finset.mem_range.mp hj
  have I := Finset.mem_range.mp hi
  have R : j*n+i<n*n := calc
    j*n+i < j*n+n := Nat.add_lt_add_left I _
    _ = (j+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
  simp [toomPrefixMask,R]

/-- Same-bank handoff to the actual normalizer (not a fresh mount).
The arithmetic receipt leaves the real carried archive in place. -/
def flatFullReadbackNormalize (s : ToomBaseSixParentBoard k) : NormalizeBitState (toomFixedDivisor k) :=
  let a := s.layout
  ⟨.seek,⟨s.bank (flatSignedSweepAccumulator a),s.bank (flatFullReadbackScratch a),
    s.bank (flatFullReadbackRuler a),s.bank (flatFullReadbackOutput a)⟩⟩

theorem flatFullReadbackNormalizeView {a : ToomRoleLayout k} {p : ToomPhysicalPorts k}
    {s : ToomBaseSixParentBoard k} (L : s.layout=a) (bit : Bool) (rest : List Bool)
    (N : WordBitView (s.bank (flatSignedSweepAccumulator a)) ⟨[bit],rest⟩)
    (A : FlatFullReadbackAux s a p ⟨[false],[]⟩) :
    NormalizeBitView (flatFullReadbackNormalize s)
      (.division ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩ (p (flatFullReadbackRuler a)) ⟨[],[]⟩) := by
  simp only [flatFullReadbackNormalize,L]
  exact ⟨rfl,N,A.scratch,A.ruler,A.output,⟨rfl,rfl⟩⟩

structure FlatFullReadbackReceipt {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (w width : Nat) (s seek out : ToomBaseSixParentBoard k) (bit : Bool) (rest : List Bool) : Prop where
  bitRun : ChargedSegment flatFullReadbackTick (.interpolate (.choose 0 s)) (.first out) []
    (toomPointCount k*toomPointCount k*(4*toomAccumulatorWidth (toomPointCount k) w width+6)+3)
  refRun : ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef bank marks a p z)
    (flatFullReadbackRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩) []
    (toomPointCount k*toomPointCount k*(2*toomAccumulatorWidth (toomPointCount k) w width+4)+3)
  full : signedWordValue (bit::rest) = toomScaledWord (toomPointCount k) w (flatSignedSweepValue a p)
  widthEq : (bit::rest).length = toomAccumulatorWidth (toomPointCount k) w width
  seekView : FlatSignedSweepView seek a p (bit::rest)
  keep : FlatSignedSweepKeep a s seek
  firstAct : execute flatFullReadbackTick 1 (.seek seek)=(.first out,[])
  firstLayout : out.layout=seek.layout
  firstStack : out.stack=seek.stack
  firstDepth : out.depth=seek.depth
  firstKeep : ∀ j, j≠flatSignedSweepAccumulator a → j≠flatFullReadbackScratch a → out.bank j=seek.bank j
  normalize : NormalizeBitView (flatFullReadbackNormalize out)
    (.division ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩ (p (flatFullReadbackRuler a)) ⟨[],[]⟩)

theorem mountedToomFlatFullReadback {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : FlatBaseReadbackReceipt hk bank marks a p z s) (w width : Nat)
    (fit : FlatSignedSweepFit a p w width) (C : FlatFullReadbackClean a p)
    (Z : p (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩) :
    ∃ (seek out : ToomBaseSixParentBoard k) (bit : Bool) (rest : List Bool),
      FlatFullReadbackReceipt hk bank marks a p z w width s seek out bit rest := by
  let n := toomPointCount k
  obtain ⟨seek,acc,_Enter,P,R,W,K,Len,V⟩ := mountedToomFlatSignedSweepFromReadback Q w width (n*n) (by rfl) fit Z
  have Aux : FlatFullReadbackAux seek a p ⟨[],[]⟩ := by
    apply flatFullReadbackAuxTransport K
    refine ⟨Q.owned.words _,?_,?_⟩
    · rw [← C.scratch]; exact Q.owned.words _
    · rw [← C.output]; exact Q.owned.words _
  cases acc with
  | nil => simp [toomAccumulatorWidth] at Len
  | cons bit rest =>
    let out := flatFullReadbackFirstMove seek
    obtain ⟨Step,First,EndAux,Stable⟩ := flatFullReadbackFirstColumn bit rest W.layout W.accumulator Aux
    have One : execute flatFullReadbackTick 1 (.seek seek)=(.first out,[]) := by simp [execute,Step,out]
    have Bits := (flatFullReadbackJoin P).join (show ChargedSegment flatFullReadbackTick (.seek seek) (.first out) [] 1
      from ⟨1,Nat.le_refl _,One⟩)
    have Ref := R.join (show ChargedSegment (toomFlatTick hk)
      (flatSignedSweepChooseRef bank marks a p z (flatFullReadbackEnd k) (bit::rest))
      (flatFullReadbackRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩) [] 3
      from ⟨3,Nat.le_refl _,flatFullReadbackFirstRef hk bank marks a p z bit rest C⟩)
    refine ⟨seek,out,bit,rest,⟨?_,Ref,V.trans (flatFullReadbackMask n w _),Len,W,K,One,rfl,rfl,rfl,
      Stable,flatFullReadbackNormalizeView (s:=out) W.layout bit rest First EndAux⟩⟩
    exact Bits

/-- The first reader action changes neither the saved sample/delay
heads nor the original caller's raw-role words. -/
theorem flatFullReadbackArchives {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {s seek out : ToomBaseSixParentBoard k} {bit : Bool} {rest : List Bool}
    (E : FlatFullReadbackReceipt hk bank marks a p z w width s seek out bit rest) :
    (∀ i, WordBitView (out.bank (flatSignedSweepSample out.layout i)) ((flatSignedSweepMantle a p).samples i)) ∧
    (∀ j, WordBitView (out.bank (flatSignedSweepDelay out.layout j)) ((flatSignedSweepMantle a p).delays j)) ∧
    (∀ r : Fin 2, out.bank (a (.inl (Fin.castAdd 1 r)))=s.bank (a (.inl (Fin.castAdd 1 r)))) := by
  have Layout := E.firstLayout.trans E.seekView.layout
  have Q : ∀ i, flatFullReadbackScratch a≠flatSignedSweepSample a i := (fullReadbackAuxDistinct a 5 (by decide)).2.2
  have D : ∀ j, flatFullReadbackScratch a≠flatSignedSweepDelay a j := (fullReadbackAuxDistinct a 5 (by decide)).2.1
  refine ⟨?_,?_,?_⟩
  · intro i
    have N : flatSignedSweepSample a i≠flatSignedSweepAccumulator a := by
      intro Eq
      have H := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
      change i.val+2*toomPointCount k=toomStackSlots k+toomPointCount k+3 at H
      have I := i.isLt
      unfold toomStackSlots at H
      omega
    rw [Layout,E.firstKeep _ N (Q i).symm]
    exact E.seekView.sample i
  · intro j
    have N : flatSignedSweepDelay a j≠flatSignedSweepAccumulator a := by
      intro Eq
      have H := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
      change toomStackSlots k+j.val=toomStackSlots k+toomPointCount k+3 at H
      have J := j.isLt
      omega
    rw [Layout,E.firstKeep _ N (D j).symm]
    exact E.seekView.delay j
  · intro r
    let x := a (.inl (Fin.castAdd 1 r))
    have O := fullReadbackRawDistinct a (Fin.castAdd 1 r)
    have S : x≠flatFullReadbackScratch a := by
      intro Eq
      have H := a.injective Eq
      cases H
    exact (E.firstKeep x O.1 S).trans (E.keep.other x O.1 O.2.1 O.2.2)

/-- The retained sample words are evaluation products of the exact
original raw input ports. No sampler runs in the numerator proof. -/
def FlatFullReadbackChildren (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (w : Nat) : Prop :=
  ∀ i : Fin (toomPointCount k),
    represented id ((flatSignedSweepMantle a p).samples i).rest =
      represented id (toomNodeWord w k i.val (p (a (.inl 0))).rest) *
      represented id (toomNodeWord w k i.val (p (a (.inl 1))).rest)

private def fullReadbackProductWord (a b : List Bool) : List Bool :=
  canonicalBits (a.length+b.length) (represented id a * represented id b)

private theorem fullReadbackProductWordValue (a b : List Bool) :
    represented id (fullReadbackProductWord a b)=represented id a * represented id b := by
  have P : represented id a * represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold fullReadbackProductWord canonicalBits
  rw [represented_map]
  exact (encode_read (a.length+b.length) _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Under the actual child-value identities the completed signed
numerator can be read unsigned, with no conversion or copy. This does
not execute any division. -/
theorem flatFullReadbackNumeratorValue (hk : 0<k) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (w : Nat) (num : List Bool) (C : FlatFullReadbackChildren a p w)
    (X : (p (a (.inl 0))).rest.length≤k*w) (Y : (p (a (.inl 1))).rest.length≤k*w)
    (V : signedWordValue num=toomScaledWord (toomPointCount k) w (flatSignedSweepValue a p)) :
    signedWordValue num=(toomFixedDivisor k : Int)*
      (represented id (p (a (.inl 0))).rest * represented id (p (a (.inl 1))).rest : Nat) ∧
    represented id num=toomFixedDivisor k*
      (represented id (p (a (.inl 0))).rest * represented id (p (a (.inl 1))).rest) := by
  let x := (p (a (.inl 0))).rest
  let y := (p (a (.inl 1))).rest
  let saved := toomSamples fullReadbackProductWord w k x y
  have Samples : flatSignedSweepValue a p=(fun i => ((saved[i]?.getD 0 : Nat) : Int)) := by
    funext i
    by_cases H : i<toomPointCount k
    · have R := C ⟨i,H⟩
      have A : i<2*k-1 := H
      simp only [flatSignedSweepValue,dite_eq_left H,saved,toomSamples,List.getElem?_map,
        List.getElem?_range A,Option.map_some,Option.getD_some,fullReadbackProductWordValue]
      exact_mod_cast R
    · have A : ¬ i<2*k-1 := H
      simp [flatSignedSweepValue,H,A,saved,toomSamples]
  have D : (toomFixedDivisor k : Int)=toomScale (2*k-1) := Int.toNat_of_nonneg (toomScale_pos _).le
  have A := toomUnsignedNumeratorExact fullReadbackProductWord w k x y hk X Y
    (fun a b _ _ => fullReadbackProductWordValue a b)
  have S : signedWordValue num=(toomFixedDivisor k : Int)*(represented id x * represented id y : Nat) := by
    rw [V,Samples,D]
    exact A
  have N : 0 ≤ signedWordValue num := by
    rw [S]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine ⟨S,?_⟩
  exact_mod_cast (signedWordNonnegative num N).symm.trans S

end PrimeFieldTapeLedger.ReducedAddTape
