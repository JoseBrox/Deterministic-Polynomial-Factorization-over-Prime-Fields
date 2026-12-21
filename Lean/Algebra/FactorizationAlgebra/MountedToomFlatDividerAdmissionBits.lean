import FactorizationAlgebra.MountedToomFlatInterpolationSweepBits

namespace PrimeFieldTapeLedger.ReducedAddTape

def flatDividerRuler (a : ToomRoleLayout 2) : ToomGlobalRole 2 := a (.inr ⟨16,by decide⟩)
def flatDividerScratch (a : ToomRoleLayout 2) : ToomGlobalRole 2 := a (.inr ⟨17,by decide⟩)
def flatDividerOutput (a : ToomRoleLayout 2) : ToomGlobalRole 2 := a (.inl 2)

private theorem dividerAS (a : ToomRoleLayout 2) : flatSweepAccumulator a≠flatDividerScratch a := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2) ≠ .inr ⟨17,by decide⟩) (a.injective E)

/-- The selected numerator and local quotient scratch are physically
advanced together by the first real occupied-input seek instruction. -/
def flatDividerFirstMove (s : FlatBaseBitBank) : FlatBaseBitBank :=
  let a := flatSweepAccumulator s.layout
  let q := flatDividerScratch s.layout
  {s with bank := fun j =>
    if j=a then wordBitKeep (s.bank j) .right
    else if j=q then wordBitMove (s.bank j) (wordBitCode false) .right
    else s.bank j}

inductive FlatDividerAdmission where
  | interpolate (s : FlatSweepState)
  | seek (board : FlatBaseBitBank)
  | first (board : FlatBaseBitBank)
  | empty (board : FlatBaseBitBank)

/-- An interpolation projection admits the literal divider on the same
board, and lowers its first actual seek column, not any later remainder. -/
def flatDividerAdmissionTick : FlatDividerAdmission → FlatDividerAdmission × List Bool
  | .interpolate (.ready s) => (.seek s,[])
  | .interpolate s => let t := flatSweepTick s; (.interpolate t.1,t.2)
  | .seek s =>
    if (s.bank (flatSweepAccumulator s.layout) false).current then (.first (flatDividerFirstMove s),[])
    else (.empty s,[])
  | s@(.first _) | s@(.empty _) => (s,[])

private def dividerInterpDone : FlatSweepState → Bool
  | .ready _ => true
  | _ => false

private def dividerEnter : FlatSweepState → FlatDividerAdmission
  | .ready s => .seek s
  | s => .interpolate s

private theorem dividerInterpIdle (s : FlatSweepState) (H : dividerInterpDone s=true) : flatSweepTick s=(s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem dividerJoinBit {s : FlatSweepState} {out : FlatBaseBitBank} {cap : Nat}
    (H : ChargedSegment flatSweepTick s (.choose 9 out) [] cap) :
    ChargedSegment flatDividerAdmissionTick (.interpolate s) (.seek out) [] (cap+2) := by
  obtain ⟨n,C,E⟩ := H
  have K : execute flatSweepTick (n+1) s=(.ready out,[]) := by
    rw [execute_add,E]
    rfl
  obtain ⟨m,M,F⟩ := toomChargedRoute flatSweepTick flatDividerAdmissionTick dividerInterpDone .interpolate dividerEnter
    dividerInterpIdle
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction) K rfl
  exact ⟨m,by omega,F⟩

structure FlatDividerAuxView (s : FlatBaseBitBank) (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Prop where
  ruler : WordBitView (s.bank (flatDividerRuler a)) (p (flatDividerRuler a))
  scratch : WordBitView (s.bank (flatDividerScratch a)) ⟨[],[]⟩
  output : WordBitView (s.bank (flatDividerOutput a)) ⟨[],[]⟩

structure FlatDividerMoveView (t : FlatBaseBitBank) (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (bit : Bool) (rest : List Bool) : Prop where
  numerator : WordBitView (t.bank (flatSweepAccumulator a)) ⟨[bit],rest⟩
  scratch : WordBitView (t.bank (flatDividerScratch a)) ⟨[false],[]⟩
  ruler : WordBitView (t.bank (flatDividerRuler a)) (p (flatDividerRuler a))
  output : WordBitView (t.bank (flatDividerOutput a)) ⟨[],[]⟩

theorem flatDividerAuxTransport {a : ToomRoleLayout 2} {s t : FlatBaseBitBank} {p : ToomPhysicalPorts 2}
    (K : FlatSweepKeep a s t) (V : FlatDividerAuxView s a p) : FlatDividerAuxView t a p := by
  have side (i : Fin 21) (H : 16 ≤ i.val) : t.bank (a (.inr i))=s.bank (a (.inr i)) := by
    apply K.other
    · intro E
      have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
      change i.val=15 at Z
      omega
    · intro j E
      have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
      change i.val=9+j.val at Z
      omega
    · intro j E
      have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
      change i.val=j.val+2*3 at Z
      omega
  have raw : t.bank (flatDividerOutput a)=s.bank (flatDividerOutput a) := by
    apply K.other
    · intro E
      have O : (Sum.inl 2 : ToomGlobalRole 2)=.inr ⟨15,by decide⟩ := a.injective E
      cases O
    · intro j E
      have O : (Sum.inl 2 : ToomGlobalRole 2)=.inr ⟨9+j.val,by change 9+j.val<21; have := j.isLt; omega⟩ := a.injective E
      cases O
    · intro j E
      have O : (Sum.inl 2 : ToomGlobalRole 2)=@toomRolePoint 2 j 2 := a.injective E
      cases O
  have rulerEq : t.bank (flatDividerRuler a)=s.bank (flatDividerRuler a) := side ⟨16,by decide⟩ (by decide)
  have scratchEq : t.bank (flatDividerScratch a)=s.bank (flatDividerScratch a) := side ⟨17,by decide⟩ (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [rulerEq]; exact V.ruler
  · rw [scratchEq]; exact V.scratch
  · rw [raw]; exact V.output

private theorem dividerFirstColumn {s : FlatBaseBitBank} {a : ToomRoleLayout 2} {p : ToomPhysicalPorts 2}
    (bit : Bool) (rest : List Bool) (L : s.layout=a)
    (V : WordBitView (s.bank (flatSweepAccumulator a)) ⟨[],bit::rest⟩) (A : FlatDividerAuxView s a p) :
    flatDividerAdmissionTick (.seek s)=(.first (flatDividerFirstMove s),[]) ∧
      FlatDividerMoveView (flatDividerFirstMove s) a p bit rest ∧
      (∀ j, j≠flatSweepAccumulator a → j≠flatDividerScratch a → (flatDividerFirstMove s).bank j=s.bank j) := by
  have Occ : (s.bank (flatSweepAccumulator a) false).current=true := V.current false
  have K (j : ToomGlobalRole 2) (A : j≠flatSweepAccumulator a) (Q : j≠flatDividerScratch a) :
      (flatDividerFirstMove s).bank j=s.bank j := by
    simp only [flatDividerFirstMove,L,ite_eq_right A,ite_eq_right Q]
  refine ⟨by simp only [flatDividerAdmissionTick,L,Occ,ite_true],⟨?_,?_,?_,?_⟩,K⟩
  · simp only [flatDividerFirstMove,L,ite_true,wordBitKeep]
    have W (i : Bool) := V.current i
    change ∀ i, (s.bank (flatSweepAccumulator a) i).current=wordBitCode bit i at W
    simp only [W]
    exact wordBitView_writeRight _ ⟨[],bit::rest⟩ bit V
  · simp only [flatDividerFirstMove,L,(dividerAS a).symm,ite_true,ite_false]
    exact wordBitView_writeRight _ ⟨[],[]⟩ false A.scratch
  · have E := K (flatDividerRuler a)
      (fun H => (by decide : (Sum.inr ⟨16,by decide⟩ : ToomGlobalRole 2) ≠ .inr ⟨15,by decide⟩) (a.injective H))
      (fun H => (by decide : (Sum.inr ⟨16,by decide⟩ : ToomGlobalRole 2) ≠ .inr ⟨17,by decide⟩) (a.injective H))
    rw [E]
    exact A.ruler
  · have E := K (flatDividerOutput a)
      (fun H => (by decide : (Sum.inl 2 : ToomGlobalRole 2) ≠ .inr ⟨15,by decide⟩) (a.injective H))
      (fun H => (by decide : (Sum.inl 2 : ToomGlobalRole 2) ≠ .inr ⟨17,by decide⟩) (a.injective H))
    rw [E]
    exact A.output

def flatDividerRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : FixedDivideState (toomFixedDivisor 2)) : ToomFlatState B 2 :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback
    (.normalize (.division s (p (flatDividerRuler a)) (p (flatDividerOutput a))) (flatSweepMantle a p))
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

private theorem dividerGatesRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (num : List Bool) :
    execute (toomFlatTick (by decide : 0 < 2)) 2 (flatSweepChooseRef bank marks a p z 9 num) =
      (flatDividerRef bank marks a p z ⟨.seek,⟨[],num⟩,p (flatDividerScratch a)⟩,[]) := rfl

private theorem dividerStepRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (bit : Bool) (rest : List Bool)
    (H : p (flatDividerScratch a)=⟨[],[]⟩) :
    execute (toomFlatTick (by decide : 0 < 2)) 3 (flatSweepChooseRef bank marks a p z 9 (bit::rest)) =
      (flatDividerRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩,[]) := by
  rw [show (3:Nat)=2+1 from rfl,execute_add,dividerGatesRef,H]
  rfl

/-- The caller's original operands and exact output-width rail really
belong to this normalization; both writable output/scratch heads are blank. -/
structure FlatDividerReferenceFit (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Prop where
  leftOrigin : (p (a (.inl 0))).past=[]
  rightOrigin : (p (a (.inl 1))).past=[]
  rulerOrigin : (p (flatDividerRuler a)).past=[]
  rulerLength : (p (flatDividerRuler a)).rest.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length
  scratchBlank : p (flatDividerScratch a)=⟨[],[]⟩
  outputBlank : p (flatDividerOutput a)=⟨[],[]⟩

def flatDividerOriginalValue (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Nat :=
  represented id (p (a (.inl 0))).rest * represented id (p (a (.inl 1))).rest

/-- The three physical sample words are the genuine products of the
selected point evaluations of the original mounted operands. -/
def FlatDividerChildren (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (w : Nat) : Prop :=
  ∀ i : Fin 3,
    represented id ((flatSweepMantle a p).samples i).rest =
      represented id (toomNodeWord w 2 i.val (p (a (.inl 0))).rest) *
      represented id (toomNodeWord w 2 i.val (p (a (.inl 1))).rest)

private def dividerProductWord (a b : List Bool) : List Bool :=
  canonicalBits (a.length+b.length) (represented id a * represented id b)

private theorem dividerProductWordValue (a b : List Bool) :
    represented id (dividerProductWord a b)=represented id a * represented id b := by
  have P : represented id a * represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold dividerProductWord canonicalBits
  rw [represented_map]
  exact (encode_read (a.length+b.length) _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem dividerMaskFull (w : Nat) (samples : Nat → Int) :
    toomMaskedSum 3 w samples (toomPrefixMask 3 9)=toomScaledWord 3 w samples := by
  unfold toomMaskedSum toomScaledWord
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have J := Finset.mem_range.mp hj
  have I := Finset.mem_range.mp hi
  have R : j*3+i<9 := by omega
  simp [toomPrefixMask,R]

/-- The signed terminal receipt is really a nonnegative exact multiple
of the fixed divisor, for the actual three authentication-checked child
products. No extra product buffer or sampler is run in this proof. -/
theorem flatDividerNumeratorValue (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (w : Nat) (num : List Bool) (C : FlatDividerChildren a p w)
    (X : (p (a (.inl 0))).rest.length≤2*w) (Y : (p (a (.inl 1))).rest.length≤2*w)
    (V : signedWordValue num=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 9)) :
    signedWordValue num=(toomFixedDivisor 2 : Int)*(flatDividerOriginalValue a p : Int) ∧
      represented id num=toomFixedDivisor 2*flatDividerOriginalValue a p := by
  let x := (p (a (.inl 0))).rest
  let y := (p (a (.inl 1))).rest
  let saved := toomSamples dividerProductWord w 2 x y
  have Samples : flatSweepValue a p=(fun i => ((saved[i]?.getD 0 : Nat) : Int)) := by
    funext i
    by_cases H : i<3
    · have R := C ⟨i,H⟩
      simp only [flatSweepValue,dite_eq_left H,saved,toomSamples,show 2*2-1=3 by decide,
        List.getElem?_map,List.getElem?_range H,Option.map_some,Option.getD_some,dividerProductWordValue]
      exact_mod_cast R
    · simp [flatSweepValue,H,saved,toomSamples]
  have D : (toomFixedDivisor 2 : Int)=toomScale 3 := Int.toNat_of_nonneg (toomScale_pos 3).le
  have A := toomUnsignedNumeratorExact dividerProductWord w 2 x y (by decide) X Y
    (fun a b _ _ => dividerProductWordValue a b)
  have S : signedWordValue num=(toomFixedDivisor 2 : Int)*(flatDividerOriginalValue a p : Int) := by
    rw [V,dividerMaskFull,Samples,D]
    exact A
  have N : 0 ≤ signedWordValue num := by
    rw [S]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine ⟨S,?_⟩
  exact_mod_cast (signedWordNonnegative num N).symm.trans S

structure FlatDividerAdmissionReceipt {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (first count : Nat) (H : first+count=9)
    (s : FlatBaseBitBank) (acc : List Bool) (ready : FlatBaseBitBank) (bit : Bool) (rest : List Bool) : Prop where
  bitRun : ChargedSegment flatDividerAdmissionTick (.interpolate (.choose ⟨first,by omega⟩ s))
    (.first (flatDividerFirstMove ready)) [] (count*(4*acc.length+6)+3)
  refRun : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatSweepChooseRef bank marks a p z ⟨first,by omega⟩ acc)
    (flatDividerRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩) [] (count*(2*acc.length+4)+3)
  width : (bit::rest).length=acc.length
  signed : signedWordValue (bit::rest)=(toomFixedDivisor 2 : Int)*(flatDividerOriginalValue a p : Int)
  unsigned : represented id (bit::rest)=toomFixedDivisor 2*flatDividerOriginalValue a p
  before : FlatSweepView ready a p (bit::rest)
  aux : FlatDividerAuxView ready a p
  keep : FlatSweepKeep a s ready
  firstView : FlatDividerMoveView (flatDividerFirstMove ready) a p bit rest
  unchanged : ∀ j, j≠flatSweepAccumulator a → j≠flatDividerScratch a → (flatDividerFirstMove ready).bank j=ready.bank j

/-- Complete the same mounted interpolation, run the two control-only
terminal gates, then execute the literal first occupied-input divide
seek column. The original signed accumulator pair is the live numerator;
there is no re-encoding, extra mount or validation scan. -/
theorem mountedToomFlatThroughDividerFirst {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (w width first count : Nat)
    (H : first+count=9) (s : FlatBaseBitBank) (acc : List Bool) (fit : FlatSweepFit a p w width)
    (M : FlatSweepView s a p acc) (L : acc.length=toomAccumulatorWidth 3 w width)
    (value : signedWordValue acc=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 first))
    (aux : FlatDividerAuxView s a p) (ports : FlatDividerReferenceFit a p) (C : FlatDividerChildren a p w)
    (X : (p (a (.inl 0))).rest.length≤2*w) (Y : (p (a (.inl 1))).rest.length≤2*w) :
    ∃ (ready : FlatBaseBitBank) (bit : Bool) (rest : List Bool),
      FlatDividerAdmissionReceipt bank marks a p z first count H s acc ready bit rest := by
  obtain ⟨ready,num,Bits,Ref,Board,Keep,N,Value⟩ := mountedToomFlatInterpolationSweep bank marks a p z w width
    first count H.le s acc fit M L value
  have Eq : (⟨first+count,by omega⟩ : FlatSweepCount)=9 := Fin.ext H
  rw [Eq] at Bits Ref
  rw [H] at Value
  obtain ⟨Signed,Unsigned⟩ := flatDividerNumeratorValue a p w num C X Y Value
  have Aux := flatDividerAuxTransport Keep aux
  have Admitted := dividerJoinBit Bits
  cases num with
  | nil =>
    rw [List.length_nil,L,toomAccumulatorWidth] at N
    omega
  | cons bit rest =>
    obtain ⟨E,V,K⟩ := dividerFirstColumn bit rest Board.layout Board.accumulator Aux
    have Step : ChargedSegment flatDividerAdmissionTick (.seek ready) (.first (flatDividerFirstMove ready)) [] 1 :=
      ⟨1,by omega,by simpa only [execute.eq_2,execute.eq_1,List.append_nil] using E⟩
    have RefStep : ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatSweepChooseRef bank marks a p z 9 (bit::rest))
      (flatDividerRef bank marks a p z ⟨.seek,⟨[bit],rest⟩,⟨[false],[]⟩⟩) [] 3 :=
      ⟨3,by omega,dividerStepRef bank marks a p z bit rest ports.scratchBlank⟩
    obtain ⟨b,BC,BR⟩ := Admitted.join Step
    obtain ⟨n,NC,NR⟩ := Ref.join RefStep
    exact ⟨ready,bit,rest,⟨⟨b,by omega,BR⟩,⟨n,NC,NR⟩,N,Signed,Unsigned,Board,Aux,Keep,V,K⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
