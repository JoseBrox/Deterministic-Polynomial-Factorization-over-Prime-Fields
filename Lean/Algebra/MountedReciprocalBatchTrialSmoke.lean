import FactorizationAlgebra.MountedToomFixedSchedule
import FactorizationAlgebra.MountedReciprocalBatchToomTrial

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ReciprocalBatchTrialFixture

private def wdata : List Bool := packFixedBlocks 14 [36,42,10]
private def raw : List Bool := packFixedBlocks 7 [36,42,10]
private def mu : List Bool := canonicalBits 7 18
private def divisor : List Bool := canonicalBits 4 7
private def ruler : List Bool := List.replicate 7 false
private def wide : List Bool := canonicalBits 49 (represented id wdata * represented id mu)
private def quotient : List Bool := packFixedBlocks 7 [5,5,1]
private def trial : List Bool := canonicalBits 25 119203
private def blank : BaseBitPair := wordBitMount ⟨[],[]⟩

private def fw (i : Fin 6) : Fin 12 := (![0,1,2,6,7,8] : Fin 6 → Fin 12) i
private def sw (i : Fin 6) : Fin 12 := (![3,9,10,6,7,8] : Fin 6 → Fin 12) i
private def hw (i : Fin 3) : Fin 12 := (![2,4,3] : Fin 3 → Fin 12) i
private def first : Fin 6 ↪ Fin 12 :=
  ⟨fw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def second : Fin 6 ↪ Fin 12 :=
  ⟨sw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def high : Fin 3 ↪ Fin 12 :=
  ⟨hw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def count : Fin 12 := 5
private def wire : ReciprocalBatchTrialWiring high count :=
  ⟨second,rfl,by intro i; fin_cases i <;> decide,by
    intro i
    constructor
    · intro j; fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> decide⟩

private def start : WiredSchoolbookState 3 (Fin 12) :=
  ⟨.seed .left,![wordBitMount ⟨[],wdata⟩,wordBitMount ⟨[],mu⟩,blank,blank,wordBitMount ⟨[],ruler⟩,
    wordBitMount ⟨[],[true,true,true]⟩,blank,blank,blank,wordBitMount ⟨[],divisor⟩,blank,wordBitMount ⟨[],raw⟩],
    continuationBitMount (toomContinuationCodec 3) [.data false],continuationBitMount toomDepthBitCodec [()]⟩

private def liftFirst (s : WiredSchoolbookState 3 (Fin 12)) : ReciprocalHighSlotBoard 3 (Fin 12) :=
  ⟨false,.skip,s.bank,s.stack,s.depth⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- One actual first schoolbook product, three real count marks and
one quotient rewind feed the second schoolbook product on the same
bank. The first result is 49 cells; its seven occupied top zeros
and the original raw compact convolution lane are not touched by
the second call. -/
theorem actual_f7_mounted_trial :
    ∃ (firstOut : WiredSchoolbookState 3 (Fin 12)) (highOut : ReciprocalHighSlotBoard 3 (Fin 12))
      (inlet out : WiredSchoolbookState 3 (Fin 12)),
      WiredSchoolbookReceipt first start firstOut wdata mu ∧
      ReciprocalHighPassReceipt high count 3 wide ruler [] [] [] (liftFirst firstOut) highOut ∧
      ReciprocalBatchTrialReceipt second highOut inlet out quotient divisor ∧
      WordBitView (inlet.bank (second 0)) ⟨[],quotient⟩ ∧
      WordBitView (out.bank (second 2)) ⟨[],trial⟩ ∧
      represented id trial=119203 ∧
      WordBitView (out.bank (high 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      (out.bank (high 0) false).current=true ∧ (out.bank (high 0) true).current=false ∧
      out.bank (high 0)=highOut.bank (high 0) ∧ out.bank (high 1)=highOut.bank (high 1) ∧
      out.bank count=highOut.bank count ∧ out.bank 11=start.bank 11 ∧
      out.stack=start.stack ∧ out.depth=start.depth := by
  have B (i : Fin 4) : WordBitView (start.bank (first (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i <;> exact wordBitMount_view _
  obtain ⟨firstOut,A⟩ := mountedWiredSchoolbookProduct first start wdata mu rfl
    (wordBitMount_view _) (wordBitMount_view _) B
  let s := liftFirst firstOut
  have K (j : Fin 12) (N : ∀ i, j≠first i) : firstOut.bank j=start.bank j := A.other j N
  have R₀ : WordBitView (s.bank (high 0)) ⟨[],wide⟩ := A.product
  have R₁ : WordBitView (s.bank (high 1)) ⟨[],ruler⟩ := by
    change WordBitView (firstOut.bank 4) _
    rw [K 4 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have R₂ : WordBitView (s.bank (high 2)) ⟨[],[]⟩ := by
    change WordBitView (firstOut.bank 3) _
    rw [K 3 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have M : WordBitView (s.bank count) ⟨[],List.replicate 3 true⟩ := by
    change WordBitView (firstOut.bank 5) _
    rw [K 5 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  obtain ⟨highOut,F⟩ := mountedReciprocalHighPass high count wire.countApart 3 s wide ruler [] [] [] R₀ R₁ R₂ M
  have D : WordBitView (s.bank (wire.wire 1)) ⟨[],divisor⟩ := by
    change WordBitView (firstOut.bank 9) _
    rw [K 9 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have W (i : Fin 4) : WordBitView (s.bank (wire.wire (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i
    · change WordBitView (firstOut.bank 10) _
      rw [K 10 (by intro i; fin_cases i <;> decide)]
      exact wordBitMount_view _
    · exact A.clean 0
    · exact A.clean 1
    · exact A.clean 2
  obtain ⟨inlet,out,T,E₀,E₁,EC⟩ := mountedReciprocalBatchTrial wire F divisor D W
  have Qword : reciprocalHighBlocks ruler.length 3 wide=quotient := by decide
  rw [Qword] at T
  have ProdWord : flatBaseMixedProduct quotient divisor=trial := by decide
  have Val : represented id trial=119203 := by decide
  have Tail : wide.drop 42=List.replicate 7 false := by decide
  have Source : WordBitView (out.bank (high 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    rw [E₀]
    have S := F.source
    change WordBitView (highOut.bank (high 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at S
    simpa only [List.append_nil,Tail] using S
  have Hold : out.bank 11=highOut.bank 11 := T.other 11 (by intro i; fin_cases i <;> decide)
  have Keep : highOut.bank 11=s.bank 11 := F.other 11 (by decide) (by intro i; fin_cases i <;> decide)
  exact ⟨firstOut,highOut,inlet,out,A,F,T,T.admission.quotient,ProdWord ▸ T.product.product,Val,Source,
    Source.current false,Source.current true,E₀,E₁,EC,Hold.trans (Keep.trans (K 11 (by intro i; fin_cases i <;> decide))),
    T.stack.trans (F.stack.trans A.stack),T.depth.trans (F.depth.trans A.depth)⟩

private abbrev TrialLane := Fin 12 ⊕ Fin (toomRoleLoanCount 2)

private def literalLane : Fin 12 ↪ TrialLane := ⟨Sum.inl,fun _ _ E => Sum.inl.inj E⟩
private def first' := first.trans literalLane
private def second' := second.trans literalLane
private def high' := high.trans literalLane
private def count' : TrialLane := literalLane count

private def ambientRaw (r : Fin 3) : Fin 12 := (![3,9,10] : Fin 3 → Fin 12) r

private def ambientWire : ToomGlobalRole 2 → TrialLane
  | .inl r => .inl (ambientRaw r)
  | .inr j => .inr j

private def ambientRole : TrialLane → Option (ToomGlobalRole 2)
  | .inr j => some (.inr j)
  | .inl j => if j=3 then some (.inl 0) else if j=9 then some (.inl 1) else if j=10 then some (.inl 2) else none

private def trialAmbient : ToomAmbientWires 2 TrialLane :=
  ⟨⟨ambientWire,by
    intro i j E
    cases i with
    | inl i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> first | rfl | contradiction
      | inr j => contradiction
    | inr i =>
      cases j with
      | inl j => contradiction
      | inr j => exact congrArg Sum.inr (Sum.inr.inj E)⟩,ambientRole,by
    intro i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr j => rfl,by
    intro j i E
    cases j with
    | inr j => exact congrArg ambientWire (Option.some.inj E)
    | inl j =>
      dsimp only [ambientRole] at E
      split at E
      · rename_i J
        obtain rfl := Option.some.inj E.symm
        exact congrArg Sum.inl J
      · split at E
        · rename_i J
          obtain rfl := Option.some.inj E.symm
          exact congrArg Sum.inl J
        · split at E
          · rename_i J
            obtain rfl := Option.some.inj E.symm
            exact congrArg Sum.inl J
          · contradiction⟩

private def trialLayout : ToomRoleLayout 2 := Equiv.refl _

private def trialToomWires : ReciprocalBatchToomTrialWires high' count' trialLayout := by
  refine ⟨⟨second',rfl,?_,?_⟩,trialAmbient,rfl,rfl,rfl,?_,?_,?_⟩
  · intro j E
    exact wire.countApart j (literalLane.injective E)
  · intro i
    exact ⟨fun j E => (wire.newPorts i).1 j (literalLane.injective E),
      fun E => (wire.newPorts i).2 (literalLane.injective E)⟩
  all_goals
    intro j
    cases j with
    | inl j => fin_cases j <;> decide
    | inr j => intro E; cases E

/-- All added work rails and the empty root carriers are present
from batch initialization. The first twelve ordinary rails have
the original fixture data; the old fixture's nonempty continuation
is not substituted into or erased for the root call. -/
private def toomTrialInitial : WiredSchoolbookState 2 TrialLane :=
  ⟨.seed .left,Sum.elim start.bank (fun _ => blank),continuationBitMount (toomContinuationCodec 2) [],
    continuationBitMount toomDepthBitCodec []⟩

private def liftFirst' (s : WiredSchoolbookState 2 TrialLane) : ReciprocalHighSlotBoard 2 TrialLane :=
  ⟨false,.skip,s.bank,s.stack,s.depth⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
/-- The actual F7 first product and marked high pass produce 21
occupied compact quotient bits. The reused rewind feeds the
genuine above-cutoff Toom root for 17029 times 7, yielding the
same 25-bit trial on the resident lane. The original source
retains its occupied zero tail and original cursor. -/
theorem actual_f7_mounted_metered_toom_trial :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : WiredSchoolbookState 2 TrialLane) (highOut : ReciprocalHighSlotBoard 2 TrialLane)
      (inlet out : ToomAmbientRootState 2 TrialLane),
      WiredSchoolbookReceipt first' toomTrialInitial firstOut wdata mu ∧
      ReciprocalHighPassReceipt high' count' 3 wide ruler [] [] [] (liftFirst' firstOut) highOut ∧
      ReciprocalBatchToomTrialReceipt hk H trialToomWires highOut inlet out quotient divisor
        (toomFullAmbientRootPhysicalBudget 2 quotient.length divisor.length) ∧
      (represented id quotient=17029 ∧ out.phase=.egress (.probe (.retained none))) ∧
      WordBitView (out.bank (second' 2)) ⟨[],trial⟩ ∧
      represented id trial=119203 ∧
      WordBitView (out.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      (out.bank (high' 0) false).current=true ∧ (out.bank (high' 0) true).current=false ∧
      out.bank (literalLane 11)=toomTrialInitial.bank (literalLane 11) := by
  intro hk H
  have B (i : Fin 4) : WordBitView (toomTrialInitial.bank (first' (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i <;> exact wordBitMount_view _
  obtain ⟨firstOut,A⟩ := mountedWiredSchoolbookProduct first' toomTrialInitial wdata mu rfl
    (wordBitMount_view _) (wordBitMount_view _) B
  let s := liftFirst' firstOut
  have K (j : Fin 12) (N : ∀ i, j≠first i) : firstOut.bank (literalLane j)=toomTrialInitial.bank (literalLane j) :=
    A.other _ (fun i E => N i (literalLane.injective E))
  have R₀ : WordBitView (s.bank (high' 0)) ⟨[],wide⟩ := A.product
  have R₁ : WordBitView (s.bank (high' 1)) ⟨[],ruler⟩ := by
    change WordBitView (firstOut.bank (literalLane 4)) _
    rw [K 4 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have R₂ : WordBitView (s.bank (high' 2)) ⟨[],[]⟩ := by
    change WordBitView (firstOut.bank (literalLane 3)) _
    rw [K 3 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have Count : WordBitView (s.bank count') ⟨[],List.replicate 3 true⟩ := by
    change WordBitView (firstOut.bank (literalLane 5)) _
    rw [K 5 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  obtain ⟨highOut,F⟩ := mountedReciprocalHighPass high' count' trialToomWires.old.countApart 3 s wide ruler [] [] [] R₀ R₁ R₂ Count
  have P : WordBitView (s.bank (trialToomWires.old.wire 1)) ⟨[],divisor⟩ := by
    change WordBitView (firstOut.bank (literalLane 9)) _
    rw [K 9 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have O : WordBitView (s.bank (trialToomWires.old.wire 2)) ⟨[],[]⟩ := by
    change WordBitView (firstOut.bank (literalLane 10)) _
    rw [K 10 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have Loans (j : Fin (toomRoleLoanCount 2)) :
      WordBitView (s.bank (trialToomWires.ambient.wire (trialLayout (.inr j)))) ⟨[],[]⟩ := by
    change WordBitView (firstOut.bank (.inr j)) ⟨[],[]⟩
    rw [A.other _ (by intro i E; cases E)]
    exact wordBitMount_view _
  have Stack : ContinuationBitView (toomContinuationCodec 2) s.stack [] := by
    change ContinuationBitView _ firstOut.stack []
    rw [A.stack]
    exact continuationBitMount_view _ _
  have Depth : ContinuationBitView toomDepthBitCodec s.depth [] := by
    change ContinuationBitView _ firstOut.depth []
    rw [A.depth]
    exact continuationBitMount_view _ _
  obtain ⟨inlet,out,T⟩ := mountedReciprocalBatchToomTrialMetered hk H trialToomWires F divisor P O Loans Stack Depth (by decide)
  have Qword : reciprocalHighBlocks ruler.length 3 wide=quotient := by decide
  rw [Qword] at T
  have ProdWord : flatBaseMixedProduct quotient divisor=trial := by decide
  have Tail : wide.drop 42=List.replicate 7 false := by decide
  have Source : WordBitView (out.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    rw [T.source]
    have V := F.source
    change WordBitView (highOut.bank (high' 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at V
    simpa only [List.append_nil,Tail] using V
  have Hold : out.bank (literalLane 11)=highOut.bank (literalLane 11) :=
    T.other _ (by intro i; cases i with | inl j => fin_cases j <;> decide | inr j => intro E; cases E)
  have Keep : highOut.bank (literalLane 11)=s.bank (literalLane 11) :=
    F.other _ (by decide) (by intro i; fin_cases i <;> decide)
  refine ⟨firstOut,highOut,inlet,out,A,F,T,⟨by decide,?_⟩,ProdWord ▸ T.trial,by decide,Source,
    Source.current false,Source.current true,Hold.trans (Keep.trans (K 11 (by intro i; fin_cases i <;> decide)))⟩
  have Phase := T.phase
  rw [ite_eq_right (by decide : ¬ quotient.length≤toomRecursiveCutoff 2)] at Phase
  exact Phase

/-- The same mounted run also supplies the legacy existential clock. -/
theorem actual_f7_mounted_toom_trial :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : WiredSchoolbookState 2 TrialLane) (highOut : ReciprocalHighSlotBoard 2 TrialLane)
      (inlet out : ToomAmbientRootState 2 TrialLane) (productTicks : Nat),
      WiredSchoolbookReceipt first' toomTrialInitial firstOut wdata mu ∧
      ReciprocalHighPassReceipt high' count' 3 wide ruler [] [] [] (liftFirst' firstOut) highOut ∧
      ReciprocalBatchToomTrialReceipt hk H trialToomWires highOut inlet out quotient divisor productTicks ∧
      (represented id quotient=17029 ∧ out.phase=.egress (.probe (.retained none))) ∧
      WordBitView (out.bank (second' 2)) ⟨[],trial⟩ ∧
      represented id trial=119203 ∧
      WordBitView (out.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      (out.bank (high' 0) false).current=true ∧ (out.bank (high' 0) true).current=false ∧
      out.bank (literalLane 11)=toomTrialInitial.bank (literalLane 11) := by
  intro hk H
  obtain ⟨firstOut,highOut,inlet,out,A,F,T,E,P,V,S,Occ,Zero,Keep⟩ := actual_f7_mounted_metered_toom_trial
  exact ⟨firstOut,highOut,inlet,out,_,A,F,T,E,P,V,S,Occ,Zero,Keep⟩

/-- For the first call, reuse exactly the same physical loan lanes;
the static permutation selects the original packed word, reciprocal
and wide result pairs rather than the second call's three pairs. -/
private def firstLaneSwap : TrialLane ≃ TrialLane :=
  (Equiv.swap (literalLane 3) (literalLane 0)).trans
    ((Equiv.swap (literalLane 9) (literalLane 1)).trans
      (Equiv.swap (literalLane 10) (literalLane 2)))

private def firstAmbient : ToomAmbientWires 2 TrialLane :=
  ⟨trialAmbient.wire.trans firstLaneSwap.toEmbedding,fun j => trialAmbient.role (firstLaneSwap.symm j),
    by intro i; change trialAmbient.role (firstLaneSwap.symm (firstLaneSwap (trialAmbient.wire i)))=_
       rw [firstLaneSwap.symm_apply_apply,trialAmbient.selected],
    by intro j i E
       have T := trialAmbient.exactRole E
       change j=firstLaneSwap (trialAmbient.wire i)
       rw [← T,firstLaneSwap.apply_symm_apply]⟩

private def firstToomWires : ReciprocalBatchToomFirstWires high' count' trialLayout := by
  refine ⟨firstAmbient,rfl,?_,?_,?_,trialToomWires.old.countApart⟩
  all_goals
    intro i
    cases i with
    | inl i => fin_cases i <;> decide
    | inr i => intro E; cases E

private def firstToomInitial : ToomAmbientRootState 2 TrialLane :=
  ⟨.enter,trialLayout,toomTrialInitial.bank,toomTrialInitial.stack,toomTrialInitial.depth⟩

private theorem firstToomInput : ToomAmbientRootInput firstAmbient firstToomInitial wdata mu := by
  refine ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,?_,
    continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  intro j
  change WordBitView (firstToomInitial.bank (.inr j)) ⟨[],[]⟩
  exact wordBitMount_view _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- Genuine original F7 first call: the common root consumes the
42-bit wide raw list and the 7-bit reciprocal, enters the actual
three-mark high pass, and leaves 21 compact quotient bits. The
49-bit first product retains its occupied high zero tail at the
original cursor, and the separately parked raw coefficients do
not move. The audited route does not call the old schoolbook. -/
theorem actual_f7_mounted_toom_first :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (out : ToomAmbientRootState 2 TrialLane) (done : ReciprocalHighSlotBoard 2 TrialLane),
      ReciprocalBatchToomFirstReceipt hk H firstToomWires 3 wdata mu ruler [] [] firstToomInitial out done ∧
      out.phase=.egress (.probe (.retained none)) ∧
      WordBitView (out.bank (high' 0)) ⟨[],wide⟩ ∧ represented id wide=48330769032 ∧
      WordBitView (done.bank (high' 2)) ⟨quotient.reverse,[]⟩ ∧
      WordBitView (done.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      (done.bank (high' 0) false).current=true ∧ (done.bank (high' 0) true).current=false ∧
      WordBitView (done.bank count') ⟨[true,true,true],[]⟩ ∧ represented id quotient=17029 ∧
      done.bank (literalLane 11)=firstToomInitial.bank (literalLane 11) := by
  intro hk H
  obtain ⟨out,done,F⟩ := mountedReciprocalBatchToomFirst hk H firstToomWires 3 firstToomInput rfl (by decide)
    (wordBitMount_view ⟨[],ruler⟩) (wordBitMount_view ⟨[],[]⟩)
    (wordBitMount_view ⟨[],[true,true,true]⟩)
  have Word : flatBaseMixedProduct wdata mu=wide := by decide
  have Q : reciprocalHighBlocks ruler.length 3 wide=quotient := by decide
  have Tail : wide.drop 42=List.replicate 7 false := by decide
  have Source : WordBitView (done.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    have V := F.high.source
    rw [Word] at V
    change WordBitView (done.bank (high' 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at V
    simpa only [List.append_nil,Tail] using V
  have Compact := F.high.compact
  rw [Word,Q,List.append_nil] at Compact
  have Phase := F.root.phase
  rw [ite_eq_right (by decide : ¬ wdata.length≤toomRecursiveCutoff 2)] at Phase
  have Keep : done.bank (literalLane 11)=firstToomInitial.bank (literalLane 11) :=
    F.other _ (by intro i; cases i with | inl j => fin_cases j <;> decide | inr j => intro E; cases E)
      (by decide) (by intro i; fin_cases i <;> decide)
  exact ⟨out,done,F,Phase,Word ▸ F.root.product,by decide,Compact,Source,Source.current false,Source.current true,
    F.high.countDone,by decide,Keep⟩

private def productToomWires : ReciprocalBatchToomProductWires high' count' trialLayout trialLayout := by
  refine ⟨firstToomWires,trialToomWires,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => fin_cases i <;> decide
    | inr i => intro E; cases E
  · intro i
    cases i with
    | inl i => fin_cases i <;> decide
    | inr i => intro E; cases E
  · intro j
    exact ⟨j,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
/-- The genuine F7 mounted input executes both above-cutoff Toom
roots and exactly the original three marked high halves on one
bank. The second returned trial is physically readable without
altering the first product's seven occupied high zeros, restored
ruler/count or the original raw compact convolution. -/
theorem actual_f7_mounted_toom_products :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : ToomAmbientRootState 2 TrialLane) (highOut : ReciprocalHighSlotBoard 2 TrialLane)
      (inlet out : ToomAmbientRootState 2 TrialLane),
      ReciprocalBatchToomProductsReceipt hk H productToomWires 3 wdata mu ruler divisor
        firstToomInitial firstOut highOut inlet out ∧
      firstOut.phase=.egress (.probe (.retained none)) ∧ out.phase=.egress (.probe (.retained none)) ∧
      WordBitView (firstOut.bank (high' 0)) ⟨[],wide⟩ ∧ represented id wide=48330769032 ∧
      WordBitView (out.bank (high' 2)) ⟨[],quotient⟩ ∧ represented id quotient=17029 ∧
      toomFullAmbientRootOutput trialAmbient trialLayout out=some (out.bank (second' 2)) ∧
      WordBitView (out.bank (second' 2)) ⟨[],trial⟩ ∧ represented id trial=119203 ∧
      WordBitView (out.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      (out.bank (high' 0) false).current=true ∧ (out.bank (high' 0) true).current=false ∧
      WordBitView (out.bank count') ⟨[true,true,true],[]⟩ ∧
      out.bank (literalLane 11)=firstToomInitial.bank (literalLane 11) := by
  intro hk H
  obtain ⟨firstOut,highOut,inlet,out,F⟩ := mountedReciprocalBatchToomProducts hk H productToomWires 3
    firstToomInput rfl (by decide) (by decide : divisor.length≤3*ruler.length)
    (wordBitMount_view ⟨[],ruler⟩) (wordBitMount_view ⟨[],[]⟩)
    (wordBitMount_view ⟨[],[true,true,true]⟩) (wordBitMount_view ⟨[],divisor⟩) (wordBitMount_view ⟨[],[]⟩)
  have Word : flatBaseMixedProduct wdata mu=wide := by decide
  have Q : reciprocalHighBlocks ruler.length 3 wide=quotient := by decide
  have TrialWord : flatBaseMixedProduct quotient divisor=trial := by decide
  have Tail : wide.drop 42=List.replicate 7 false := by decide
  have FirstPhase := F.first.root.phase
  rw [ite_eq_right (by decide : ¬ wdata.length≤toomRecursiveCutoff 2)] at FirstPhase
  have TrialPhase := F.trial.phase
  rw [Word,Q,ite_eq_right (by decide : ¬ quotient.length≤toomRecursiveCutoff 2)] at TrialPhase
  have Compact := F.trial.quotient
  rw [Word,Q] at Compact
  have Product := F.trial.trial
  rw [Word,Q,TrialWord] at Product
  have Source : WordBitView (out.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    rw [F.trial.source]
    have V := F.first.high.source
    rw [Word] at V
    change WordBitView (highOut.bank (high' 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at V
    simpa only [List.append_nil,Tail] using V
  have Count : WordBitView (out.bank count') ⟨[true,true,true],[]⟩ := by
    rw [F.trial.count]
    exact F.first.high.countDone
  have Keep : out.bank (literalLane 11)=firstToomInitial.bank (literalLane 11) := by
    apply F.other
    · intro i; cases i with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
    · intro i; cases i with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
    · decide
    · intro i; fin_cases i <;> decide
  exact ⟨firstOut,highOut,inlet,out,F,FirstPhase,TrialPhase,Word ▸ F.first.root.product,by decide,Compact,by decide,
    F.trial.port,Product,by decide,Source,Source.current false,Source.current true,Count,Keep⟩

private abbrev CorrLane := TrialLane ⊕ Fin 3

private def corrLift : TrialLane ↪ CorrLane := ⟨Sum.inl,fun _ _ E => Sum.inl.inj E⟩
private def corrHigh := high'.trans corrLift
private def corrCount : CorrLane := corrLift count'
private def corrAmbient (b : ToomAmbientWires 2 TrialLane) : ToomAmbientWires 2 CorrLane :=
  ⟨b.wire.trans corrLift,Sum.elim b.role (fun _ => none),
    b.selected,by
      intro j i E
      cases j with
      | inl j => exact congrArg Sum.inl (b.exactRole E)
      | inr j => contradiction⟩

private def corrProducts : ReciprocalBatchToomProductWires corrHigh corrCount trialLayout trialLayout := by
  let f := firstToomWires
  let t := trialToomWires
  refine ⟨⟨corrAmbient f.ambient,congrArg Sum.inl f.source,
        fun i E => f.rulerApart i (Sum.inl.inj E),fun i E => f.compactApart i (Sum.inl.inj E),
        fun i E => f.countApart i (Sum.inl.inj E),fun i E => f.countSeparate i (Sum.inl.inj E)⟩,
      ⟨⟨t.old.wire.trans corrLift,congrArg Sum.inl t.old.quotient,
          fun i E => t.old.countApart i (Sum.inl.inj E),fun i =>
            ⟨fun j E => (t.old.newPorts i).1 j (Sum.inl.inj E),fun E => (t.old.newPorts i).2 (Sum.inl.inj E)⟩⟩,
        corrAmbient t.ambient,congrArg Sum.inl t.quotient,congrArg Sum.inl t.divisor,congrArg Sum.inl t.trial,
        fun i E => t.sourceApart i (Sum.inl.inj E),fun i E => t.rulerApart i (Sum.inl.inj E),
        fun i E => t.countApart i (Sum.inl.inj E)⟩,?_,?_,?_⟩
  · intro i E
    exact productToomWires.divisorApart i (Sum.inl.inj E)
  · intro i E
    exact productToomWires.trialApart i (Sum.inl.inj E)
  · intro j
    exact ⟨j,rfl⟩

private def corrPorts : Fin 10 → CorrLane :=
  ![corrLift (literalLane 11),corrLift (literalLane 10),corrLift (literalLane 4),.inr 0,
    corrLift (literalLane 9),corrLift (literalLane 6),corrLift (literalLane 7),corrLift (literalLane 8),
    .inr 2,.inr 1]

private def corrWire : BatchCorrectionWires CorrLane :=
  ⟨corrPorts,by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def correctionToomWires : ReciprocalBatchToomCorrectionWires corrHigh corrCount trialLayout trialLayout := by
  refine ⟨corrProducts,corrWire,rfl,rfl,rfl,?_,?_⟩
  · intro i; fin_cases i <;> decide
  · intro i A B C
    fin_cases i <;> try contradiction
    all_goals
      refine ⟨?_,?_,?_⟩
      · intro j; cases j with | inl r => fin_cases r <;> decide | inr j => intro E; cases E
      · intro j; cases j with | inl r => fin_cases r <;> decide | inr j => intro E; cases E
      · intro j; fin_cases j <;> decide

private def corrOutWidth : List Bool := List.replicate 3 false
private def corrResidues : List Bool := packFixedBlocks 3 [1,0,3]

/-- The extra correction pairs are parked at the original batch
mount, not installed after one of the multiplications. -/
private def correctionInitial : ToomAmbientRootState 2 CorrLane :=
  ⟨.enter,trialLayout,Sum.elim firstToomInitial.bank (fun i =>
      if i=0 then wordBitMount ⟨[],corrOutWidth⟩ else blank),
    firstToomInitial.stack,firstToomInitial.depth⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
/-- Genuine combined F7 receipt: both real above-cutoff Toom calls,
the spent count rewind, mixed correction choices, and one output
rewind. The returned nine occupied residue bits encode 193;
the original two product tails remain physically occupied. -/
theorem actual_f7_mounted_toom_correction :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : ToomAmbientRootState 2 CorrLane) (highOut : ReciprocalHighSlotBoard 2 CorrLane)
      (inlet arithmetic : ToomAmbientRootState 2 CorrLane)
      (ready stop out : FlatAttachedRadixState 2 CorrLane),
      ReciprocalBatchToomCorrectionReceipt hk H correctionToomWires 3 wdata mu divisor ruler corrOutWidth raw [] corrResidues
        correctionInitial firstOut highOut inlet arithmetic ready stop out ∧
      firstOut.phase=.egress (.probe (.retained none)) ∧ arithmetic.phase=.egress (.probe (.retained none)) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 ∧
      WordBitView (out.bank (corrWire 0)) ⟨raw.reverse,[]⟩ ∧
      WordBitView (out.bank (corrWire 1)) ⟨(trial.take 21).reverse,List.replicate 4 false⟩ ∧
      WordBitView (out.bank (corrHigh 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      WordBitView (out.bank corrCount) ⟨[true,true,true],[]⟩ := by
  intro hk H
  have I : ToomAmbientRootInput corrProducts.first.ambient correctionInitial wdata mu :=
    ⟨rfl,firstToomInput.left,firstToomInput.right,firstToomInput.product,firstToomInput.loans,
      firstToomInput.stack,firstToomInput.depth⟩
  obtain ⟨firstOut,highOut,inlet,arithmetic,T⟩ := mountedReciprocalBatchToomProducts hk H corrProducts 3 I rfl
    (by decide) (by decide : divisor.length≤3*ruler.length)
    (wordBitMount_view ⟨[],ruler⟩) (wordBitMount_view ⟨[],[]⟩) (wordBitMount_view ⟨[],[true,true,true]⟩)
    (wordBitMount_view ⟨[],divisor⟩) (wordBitMount_view ⟨[],[]⟩)
  have Small : corrOutWidth.length+1≤ruler.length := by decide
  have Cert : ReciprocalCertificate 7 ruler.length (represented id mu) := ⟨by decide,by decide⟩
  have Fit (n : Nat) (N : n∈([36,42,10] : List Nat)) : n<2^ruler.length := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at N
    rcases N with e|e|e <;> subst n <;> decide
  have Blank (i : Fin 10) (A : 5 ≤ i.val) (B : i.val ≤ 8) :
      WordBitView (correctionInitial.bank (corrWire i)) ⟨[],[]⟩ := by
    fin_cases i <;> first | exact wordBitMount_view _ | contradiction
  have T' : ReciprocalBatchToomProductsReceipt hk H correctionToomWires.products ([36,42,10] : List Nat).length
      (packFixedBlocks (2*ruler.length) [36,42,10]) mu ruler divisor correctionInitial firstOut highOut inlet arithmetic := T
  obtain ⟨ready,stop,out,F⟩ := mountedReciprocalBatchToomCorrection hk H correctionToomWires [36,42,10]
    (p:=7) (recip:=mu) (div:=divisor) (ruler:=ruler) (ow:=corrOutWidth) (raw:=raw) (past:=[]) T' Fit
    rfl Small (by decide) (by decide) (by decide) Cert (wordBitMount_view ⟨[],raw⟩)
    (wordBitMount_view ⟨[],corrOutWidth⟩) Blank (wordBitMount_view ⟨[],[]⟩)
  have Word : flatBaseMixedProduct wdata mu=wide := by decide
  have Q : reciprocalHighBlocks ruler.length 3 wide=quotient := by decide
  have TrialWord : flatBaseMixedProduct quotient divisor=trial := by decide
  have Old : out.bank (corrHigh 0)=highOut.bank (corrHigh 0) :=
    (F.other _ (by decide) (by intro i; fin_cases i <;> decide)).trans T.trial.source
  have Source : WordBitView (out.bank (corrHigh 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    rw [Old]
    have V := T.first.high.source
    rw [Word] at V
    change WordBitView (highOut.bank (corrHigh 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at V
    simpa only [List.append_nil,show wide.drop 42=List.replicate 7 false by decide] using V
  have A : WordBitView (out.bank (corrWire 0)) ⟨raw.reverse,[]⟩ := by
    rw [F.egress.other _ (by decide : corrWire 0≠corrWire 9)]
    have V := F.corrected.working.raw
    change WordBitView (stop.bank (corrWire 0)) ⟨(raw.take 21).reverse++[],raw.drop 21⟩ at V
    simpa only [List.append_nil,show raw.take 21=raw by decide,show raw.drop 21=[] by decide] using V
  have V : WordBitView (out.bank (corrWire 1)) ⟨(trial.take 21).reverse,List.replicate 4 false⟩ := by
    rw [F.egress.other _ (by decide : corrWire 1≠corrWire 9)]
    have H := F.corrected.working.trial
    change WordBitView (stop.bank (corrWire 1)) ⟨((flatBaseMixedProduct
      (reciprocalHighBlocks ruler.length 3 (flatBaseMixedProduct wdata mu)) divisor).take 21).reverse++[],
      (flatBaseMixedProduct (reciprocalHighBlocks ruler.length 3 (flatBaseMixedProduct wdata mu)) divisor).drop 21⟩ at H
    simpa only [Word,Q,TrialWord,List.append_nil,show trial.drop 21=List.replicate 4 false by decide] using H
  have Count : WordBitView (out.bank corrCount) ⟨[true,true,true],[]⟩ := by
    rw [F.egress.other _ (by decide : corrCount≠corrWire 9)]
    exact F.corrected.countDone
  have Phase₁ := T.first.root.phase
  rw [ite_eq_right (by decide : ¬ wdata.length≤toomRecursiveCutoff 2)] at Phase₁
  have Phase₂ := T.trial.phase
  rw [Word,Q,ite_eq_right (by decide : ¬ quotient.length≤toomRecursiveCutoff 2)] at Phase₂
  exact ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,F,Phase₁,Phase₂,F.egress.output,by decide,A,V,Source,Count⟩

private def reclaimRaw := (Equiv.swap (0 : Fin 10) 9).toEmbedding.trans corrWire

/-- Clear the actual consumed raw lane after the genuine F7 correction
run, without touching its residue, spent count, or any other pair.
The local clock starts after selection; this does not relaunch a job. -/
theorem actual_f7_mounted_raw_reclaim :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : ToomAmbientRootState 2 CorrLane) (highOut : ReciprocalHighSlotBoard 2 CorrLane)
      (inlet arithmetic : ToomAmbientRootState 2 CorrLane)
      (ready stop out clean : FlatAttachedRadixState 2 CorrLane),
      ReciprocalBatchToomCorrectionReceipt hk H correctionToomWires 3 wdata mu divisor ruler corrOutWidth raw [] corrResidues
        correctionInitial firstOut highOut inlet arithmetic ready stop out ∧
      ChargedSegment (batchCorrectionEgressTick reclaimRaw corrCount)
        (.rewind .gather out) (.ready clean) [] 24 ∧
      WordBitView (clean.bank (corrWire 0)) ⟨[],[]⟩ ∧
      WordBitView (clean.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 ∧
      clean.phase=out.phase ∧ clean.stack=out.stack ∧ clean.depth=out.depth ∧
      ∀ j, j≠corrWire 0 → clean.bank j=out.bank j := by
  intro hk H
  obtain ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,F,_,_,V,A,P,_,_,_⟩ :=
    actual_f7_mounted_toom_correction
  have K : reclaimRaw 9 = corrWire 0 := by decide
  obtain ⟨clean,R,Blank,Ph,S,D,Keep⟩ := mountedReciprocalBatchCorrectionErase reclaimRaw corrCount
    out raw.reverse [] (K.symm ▸ P)
  have E : raw.reverse.length+2*([ ] : List Bool).length+3=24 := by decide
  rw [E] at R
  rw [K] at Blank Keep
  have Y := Keep (corrWire 9) (by decide)
  exact ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,clean,F,R,Blank,Y.symm ▸ V,A,Ph,S,D,Keep⟩

/-- The actual F7 batch's original raw pair is cleared and its original
three marks rewound under one finite continuation. Rearmed is absorbing:
a partial reset cannot restart correction. -/
theorem actual_f7_mounted_two_rail_reset :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : ToomAmbientRootState 2 CorrLane) (highOut : ReciprocalHighSlotBoard 2 CorrLane)
      (inlet arithmetic : ToomAmbientRootState 2 CorrLane)
      (ready stop out warm : FlatAttachedRadixState 2 CorrLane),
      ReciprocalBatchToomCorrectionReceipt hk H correctionToomWires 3 wdata mu divisor ruler corrOutWidth raw [] corrResidues
        correctionInitial firstOut highOut inlet arithmetic ready stop out ∧
      ChargedSegment (batchTwoRailResetTick corrWire reclaimRaw corrCount)
        (.original (.ready out)) (.rearmed warm) [] 32 ∧
      WordBitView (warm.bank (corrWire 0)) ⟨[],[]⟩ ∧
      WordBitView (warm.bank corrCount) ⟨[],[true,true,true]⟩ ∧
      WordBitView (warm.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 ∧
      warm.phase=out.phase ∧ warm.stack=out.stack ∧ warm.depth=out.depth ∧
      (∀ j, j≠corrWire 0 → j≠corrCount → warm.bank j=out.bank j) ∧
      batchTwoRailResetTick corrWire reclaimRaw corrCount (.rearmed warm)=(.rearmed warm,[]) := by
  intro hk H
  obtain ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,clean,F,R,Blank,V,Value,Ph,St,Dep,Keep⟩ :=
    actual_f7_mounted_raw_reclaim
  have Count : WordBitView (clean.bank corrCount) ⟨List.replicate 3 true,[]⟩ := by
    rw [Keep corrCount (by decide),F.egress.other corrCount (by decide)]
    exact F.corrected.countDone
  obtain ⟨warm,Trace,WCount,WPh,WSt,WDep,WKeep⟩ :=
    mountedReciprocalBatchTwoRailReset corrWire reclaimRaw corrCount out clean 24 3 R Count
  have Off (j : CorrLane) (A : j≠corrWire 0) (B : j≠corrCount) : warm.bank j=out.bank j :=
    (WKeep j B).trans (Keep j A)
  refine ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,warm,F,Trace,?_,WCount,?_,Value,
    WPh.trans Ph,WSt.trans St,WDep.trans Dep,Off,rfl⟩
  · rw [WKeep (corrWire 0) (by decide)]
    exact Blank
  · rw [WKeep (corrWire 9) (by decide)]
    exact V

/-- Lift the true F7 mounted emission itself, not just a numerical
budget computed independently of the real run. No arithmetic or
stage is replayed. The mounted packed aperture is 21 bits and
the single power envelope is evaluated at 43. -/
theorem actual_f7_mounted_toom_correction_power :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (n : Nat) (out : FlatAttachedRadixState 2 CorrLane),
      (n:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute (reciprocalBatchToomCorrectionTick hk H correctionToomWires) n
        (.products (.first (.product correctionInitial)))=(.correction (.ready out),corrResidues) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 := by
  intro hk H
  obtain ⟨firstOut,highOut,inlet,arithmetic,ready,stop,out,F,_,_,V,C,_,_,_,_⟩ :=
    actual_f7_mounted_toom_correction
  have F' : ReciprocalBatchToomCorrectionReceipt hk H correctionToomWires ([36,42,10] : List Nat).length
      (packFixedBlocks (2*ruler.length) [36,42,10]) mu divisor ruler corrOutWidth raw [] corrResidues
      correctionInitial firstOut highOut inlet arithmetic ready stop out := F
  obtain ⟨n,B,Run⟩ := F'.physicalPower
  exact ⟨n,out,B,Run,V,C⟩

private def headFixturePorts : Fin 3 ↪ Fin 5 :=
  ⟨(![2,4,0] : Fin 3 → Fin 5),
    by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def headFixtureStart (marks : List Bool) : ReciprocalHighSlotBoard 2 (Fin 5) :=
  ⟨false,.skip,![blank,wordBitMount ⟨[],[true]⟩,wordBitMount ⟨[],[true,true,false]⟩,
    wordBitMount ⟨[],marks⟩,wordBitMount ⟨[],[false,false]⟩],
    continuationBitMount (toomContinuationCodec 2) [.data true],continuationBitMount toomDepthBitCodec [()]⟩

/-- Nonidentity live board: the two high cells are an occupied zero
followed by a blank. Both destination positions become occupied
zero, but only the occupied original grows the source history.
A literal occupied false count is rejected, not exhausted. -/
theorem actual_high_head_short_and_bad_mark :
    ∃ stop : ReciprocalHighSlotBoard 2 (Fin 5),
      ChargedSegment (reciprocalHighHeadTick headFixturePorts 3) ⟨.choose,headFixtureStart [true]⟩ ⟨.done,stop⟩ [] 22 ∧
      WordBitView (stop.bank (headFixturePorts 0)) ⟨[false,true,true],[]⟩ ∧
      WordBitView (stop.bank (headFixturePorts 2)) ⟨[false,false],[]⟩ ∧
      WordBitView (stop.bank 3) ⟨[true],[]⟩ ∧
      stop.bank 1=(headFixtureStart [true]).bank 1 ∧
      stop.stack=(headFixtureStart [true]).stack ∧ stop.depth=(headFixtureStart [true]).depth ∧
      reciprocalHighHeadTick headFixturePorts 3 ⟨.choose,headFixtureStart [false,true]⟩=
        (⟨.bad,headFixtureStart [false,true]⟩,[]) := by
  have Sep (i : Fin 3) : headFixturePorts i≠3 := by fin_cases i <;> decide
  obtain ⟨stop,F⟩ := mountedReciprocalHighPass headFixturePorts 3 Sep 1 (headFixtureStart [true])
    [true,true,false] [false,false] [] [] [] (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _)
  obtain ⟨n,C,E⟩ := F.physical
  refine ⟨stop,⟨n,C,(reciprocalHighHeadExecute_eq headFixturePorts 3 Sep n _).trans E⟩,F.source,F.compact,
    F.countDone,F.other 1 (by decide) (by intro i; fin_cases i <;> decide),F.stack,F.depth,?_⟩
  rw [reciprocalHighHeadTick_eq _ _ Sep]
  exact reciprocalHighPassBadMark _ _ _ rfl rfl

/-- The exact high pass already reached by the original F7 physical
first multiplication also admits the eight-track table, on the same
mounted bank and with the original 154-tick cap. -/
theorem actual_f7_mounted_high_head_trace :
    ∃ (out : ToomAmbientRootState 2 TrialLane) (done : ReciprocalHighSlotBoard 2 TrialLane),
      ChargedSegment (reciprocalHighHeadTick high' count') ⟨.choose,reciprocalBatchToomFirstHighStart out⟩
        ⟨.done,done⟩ [] 154 ∧
      WordBitView (done.bank (high' 2)) ⟨quotient.reverse,[]⟩ ∧
      WordBitView (done.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
  obtain ⟨out,done,F,_,_,_,Q,Source,_,_,_,_,_⟩ := actual_f7_mounted_toom_first
  obtain ⟨n,C,E⟩ := F.high.physical
  exact ⟨out,done,⟨n,C,(reciprocalHighHeadExecute_eq high' count' firstToomWires.countSeparate n _).trans E⟩,Q,Source⟩

private def correctionEmitProbe (strip : List Bool) : BatchCorrectionBoard 2 CorrLane :=
  ⟨.main (.emit true),fun j =>
      if j=corrWire 3 then wordBitMount ⟨[],[false]⟩
      else if j=corrWire 7 then wordBitMount ⟨[],strip⟩
      else if j=corrWire 8 then wordBitMount ⟨[],[true]⟩
      else correctionInitial.bank j,
    correctionInitial.stack,correctionInitial.depth⟩

/-- Occupied false on the selected strip physically emits one
occupied zero, while a blank strip against the same live ruler
is malformed and must leave the underlying parked raw lane alone. -/
theorem actual_correction_heads_emit_zero_and_reject_blank :
    let good := reciprocalCorrectionHeadMountedTick corrWire (correctionEmitProbe [false])
    let bad := reciprocalCorrectionHeadMountedTick corrWire (correctionEmitProbe [])
    good.2=[false] ∧ WordBitView (good.1.bank (corrWire 9)) ⟨[false],[]⟩ ∧
      bad.1.phase=.main .bad ∧ bad.2=[] ∧
      bad.1.bank (corrWire 0)=correctionInitial.bank (corrWire 0) := by
  dsimp only
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  change WordBitView (wordBitMove blank (wordBitCode false) .right) ⟨[false],[]⟩
  exact wordBitView_writeRight blank ⟨[],[]⟩ false (wordBitMount_view _)

/-- The actual original mounted F7 execution passes through the
new arithmetic dispatch with the identical witness clock, both
genuine products, and the same three emitted residues. -/
theorem actual_f7_mounted_toom_correction_head_trace :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (n : Nat) (out : FlatAttachedRadixState 2 CorrLane),
      (n:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute (reciprocalBatchToomCorrectionHeadTick hk H correctionToomWires) n
        (.products (.first (.product correctionInitial)))=(.correction (.ready out),corrResidues) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 := by
  intro hk H
  obtain ⟨n,out,N,E,V,R⟩ := actual_f7_mounted_toom_correction_power
  exact ⟨n,out,N,(reciprocalBatchToomCorrectionHeadExecute_eq hk H correctionToomWires n _).trans E,V,R⟩

private def correctionShortCopy : FlatAttachedRadixState 2 (Fin 5) :=
  let v := headFixtureStart [true]
  ⟨.copy,fun j => if j=headFixturePorts 0 then wordBitMount ⟨[true],[false]⟩ else v.bank j,v.stack,v.depth⟩

/-- An actual nonorigin offset copy: one occupied zero and one
physical blank make two occupied zeros in the destination. Only
the occupied source moves, and the original count/carriers stay. -/
theorem actual_correction_offset_head_short :
    ∃ out : FlatAttachedRadixState 2 (Fin 5),
      execute (correctionOffsetHeadTick headFixturePorts) 9 correctionShortCopy=(out,[]) ∧
      out.phase=.windowReady ∧ WordBitView (out.bank (headFixturePorts 0)) ⟨[false,true],[]⟩ ∧
      WordBitView (out.bank (headFixturePorts 2)) ⟨[],[false,false]⟩ ∧
      out.bank 3=correctionShortCopy.bank 3 ∧ out.stack=correctionShortCopy.stack ∧ out.depth=correctionShortCopy.depth := by
  obtain ⟨out,F⟩ := flatAttachedRadixExecuteAt headFixturePorts correctionShortCopy [false,false] [false] [true]
    rfl (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _)
  have E : execute (correctionOffsetHeadTick headFixturePorts) 9 correctionShortCopy=(out,[]) := by
    rw [funext (correctionOffsetHeadTick_eq headFixturePorts)]
    exact F.physical
  exact ⟨out,E,F.phase,F.product,F.window,F.other 3 (by intro i; fin_cases i <;> decide),F.stack,F.depth⟩

private def correctionCountProbe (marks : List Bool) : FlatAttachedRadixState 2 CorrLane :=
  let v := reciprocalBatchToomCorrectionStart correctionInitial
  {v with bank:=fun j => if j=corrCount then wordBitMount ⟨[],marks⟩ else v.bank j}

/-- The real correction chooser distinguishes a physical blank from
an occupied false marker, through the actual finite head dispatch. -/
theorem actual_correction_loop_head_blank_and_bad_mark :
    batchCorrectionLoopHeadTick corrWire corrCount (.choose (correctionCountProbe []))=
      (.done (correctionCountProbe []),[]) ∧
    batchCorrectionLoopHeadTick corrWire corrCount (.choose (correctionCountProbe [false,true]))=
      (.bad (correctionCountProbe [false,true]),[]) := ⟨rfl,rfl⟩

/-- The same genuine F7 run through the completely head-local
correction branch, including paid count rewind, both offset copies,
all arithmetic, per-slot clear, and one final output rewind. -/
theorem actual_f7_mounted_correction_egress_head_trace :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (n : Nat) (out : FlatAttachedRadixState 2 CorrLane),
      (n:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute (reciprocalBatchToomEgressHeadTick hk H correctionToomWires) n
        (.products (.first (.product correctionInitial)))=(.correction (.ready out),corrResidues) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 := by
  intro hk H
  obtain ⟨n,out,N,E,V,R⟩ := actual_f7_mounted_toom_correction_power
  exact ⟨n,out,N,(reciprocalBatchToomEgressHeadExecute_eq hk H correctionToomWires n _).trans E,V,R⟩

/-- The actual first Toom result and three real high-pass marks
produce the original compact word. Its head-local admission takes
exactly 25 ticks, retaining the current original source tail,
ruler, spent count, and parked raw pair. -/
theorem actual_f7_mounted_compact_head_admission :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (firstOut : ToomAmbientRootState 2 TrialLane) (highOut t : ReciprocalHighSlotBoard 2 TrialLane),
      ReciprocalBatchToomFirstReceipt hk H firstToomWires 3 wdata mu ruler [] [] firstToomInitial firstOut highOut ∧
      execute (reciprocalBatchToomTrialHeadTick hk H trialToomWires) 25 (.prepare (.highDone ⟨.done,highOut⟩))=
        (.product ⟨.enter,trialLayout,t.bank,t.stack,t.depth⟩,[]) ∧
      WordBitView (t.bank (high' 2)) ⟨[],quotient⟩ ∧
      WordBitView (t.bank (high' 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      t.bank (high' 1)=highOut.bank (high' 1) ∧ t.bank count'=highOut.bank count' ∧
      t.bank (literalLane 11)=firstToomInitial.bank (literalLane 11) ∧
      t.stack=highOut.stack ∧ t.depth=highOut.depth := by
  intro hk H
  obtain ⟨firstOut,highOut,F,_,_,_,Q,Source,_,_,_,_,Park⟩ := actual_f7_mounted_toom_first
  obtain ⟨t,E,R⟩ := mountedReciprocalBatchToomCompactHeadAdmission hk H trialToomWires highOut quotient Q
  have K : (high' 0)≠high' 2 := by decide
  exact ⟨firstOut,highOut,t,F,E,R.word,(R.other _ K).symm ▸ Source,
    R.other _ (by decide),R.other _ (by decide),(R.other _ (by decide)).trans Park,R.stack,R.depth⟩

private def compactHeadProbe (past : List Bool) : ReciprocalHighSlotBoard 2 TrialLane :=
  ⟨true,.ready,fun j => if j=high' 2 then wordBitMount ⟨past,[]⟩ else firstToomInitial.bank j,
    firstToomInitial.stack,firstToomInitial.depth⟩

/-- Blank pays only the two probe moves and two gates. One
occupied zero costs one more movement and stays occupied at the
actual second-product input. -/
theorem actual_compact_head_blank_and_zero_clock :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    (∃ t : ReciprocalHighSlotBoard 2 TrialLane,
      execute (reciprocalBatchToomTrialHeadTick hk H trialToomWires) 4 (.prepare (.highDone ⟨.done,compactHeadProbe []⟩))=
        (.product ⟨.enter,trialLayout,t.bank,t.stack,t.depth⟩,[]) ∧ (t.bank (high' 2) false).current=false) ∧
    (∃ t : ReciprocalHighSlotBoard 2 TrialLane,
      execute (reciprocalBatchToomTrialHeadTick hk H trialToomWires) 5 (.prepare (.highDone ⟨.done,compactHeadProbe [false]⟩))=
        (.product ⟨.enter,trialLayout,t.bank,t.stack,t.depth⟩,[]) ∧
      (t.bank (high' 2) false).current=true ∧ (t.bank (high' 2) true).current=false) := by
  intro hk H
  obtain ⟨e,E,V⟩ := mountedReciprocalBatchToomCompactHeadAdmission hk H trialToomWires (compactHeadProbe []) []
    (wordBitMount_view _)
  obtain ⟨z,Z,U⟩ := mountedReciprocalBatchToomCompactHeadAdmission hk H trialToomWires (compactHeadProbe [false]) [false]
    (wordBitMount_view _)
  exact ⟨⟨e,E,V.word.current false⟩,⟨z,Z,U.word.current false,U.word.current true⟩⟩

/-- The already verified F7 batch now runs with all its non-root
stages on the checked head tables; the same actual multipliers
supply both roots, and the original physical result is unchanged. -/
theorem actual_f7_mounted_toom_shell_head_trace :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (n : Nat) (out : FlatAttachedRadixState 2 CorrLane),
      (n:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute (reciprocalBatchToomShellHeadTick hk H correctionToomWires) n
        (.products (.first (.product correctionInitial)))=(.correction (.ready out),corrResidues) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 := by
  intro hk H
  obtain ⟨n,out,N,E,V,R⟩ := actual_f7_mounted_toom_correction_power
  exact ⟨n,out,N,(reciprocalBatchToomShellHeadExecute_eq hk H correctionToomWires n _).trans E,V,R⟩

private def baseLeafX : List Bool := canonicalBits 5 19
private def baseLeafY : List Bool := canonicalBits 3 5
private def baseLeafProduct : List Bool := canonicalBits 8 95

private def baseLeafInitial : ToomAmbientRootState 2 TrialLane :=
  ⟨.enter,trialLayout,fun j =>
    if j=literalLane 3 then wordBitMount ⟨[],baseLeafX⟩
    else if j=literalLane 9 then wordBitMount ⟨[],baseLeafY⟩
    else firstToomInitial.bank j,firstToomInitial.stack,firstToomInitial.depth⟩

/-- A real nonidentity below-cutoff root. Its occupied multiplier
bits 1,0,1 drive the live six-pair head path, not a padded-one
test. The unrelated original packed input stays parked. -/
theorem actual_mounted_toom_leaf_head_19_by_5 :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (out : ToomAmbientRootState 2 TrialLane),
      ChargedSegment (toomFullAmbientLeafHeadTick hk H trialAmbient) baseLeafInitial out []
        (toomFullAmbientRootPhysicalBudget 2 5 3) ∧
      out.phase=.baseDepth (.retained none) ∧
      WordBitView (out.bank (literalLane 10)) ⟨[],baseLeafProduct⟩ ∧ represented id baseLeafProduct=95 ∧
      WordBitView (out.bank (literalLane 3)) ⟨[],baseLeafX⟩ ∧ WordBitView (out.bank (literalLane 9)) ⟨[],baseLeafY⟩ ∧
      out.bank (literalLane 0)=baseLeafInitial.bank (literalLane 0) := by
  intro hk H
  have I : ToomAmbientRootInput trialAmbient baseLeafInitial baseLeafX baseLeafY := by
    refine ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,?_,firstToomInput.stack,firstToomInput.depth⟩
    intro j
    change WordBitView (baseLeafInitial.bank (.inr j)) ⟨[],[]⟩
    exact wordBitMount_view _
  obtain ⟨out,F⟩ := mountedToomFullAmbientMeteredRoot hk H I (by decide)
  obtain ⟨n,N,E⟩ := F.physical
  exact ⟨out,⟨n,N,by rw [funext (toomFullAmbientLeafHeadTick_eq hk H trialAmbient)]; exact E⟩,
    F.phase,F.product,by decide,F.left,F.right,
    F.other _ (by intro i; cases i with | inl j => fin_cases j <;> decide | inr j => intro E; cases E)⟩

/-- The genuine complete F7 batch now runs both common multiplier
calls with the same base-leaf refinement, at the exact same
witness clock and with the original rewound result. -/
theorem actual_f7_mounted_toom_leaf_head_trace :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    ∃ (n : Nat) (out : FlatAttachedRadixState 2 CorrLane),
      (n:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute (reciprocalBatchToomLeafHeadTick hk H correctionToomWires) n
        (.products (.first (.product correctionInitial)))=(.correction (.ready out),corrResidues) ∧
      WordBitView (out.bank (corrWire 9)) ⟨[],corrResidues⟩ ∧ represented id corrResidues=193 := by
  intro hk H
  obtain ⟨n,out,N,E,V,R⟩ := actual_f7_mounted_toom_correction_power
  exact ⟨n,out,N,(reciprocalBatchToomLeafHeadExecute_eq hk H correctionToomWires n _).trans E,V,R⟩

set_option maxRecDepth 8000 in
/-- The third source digit of the genuine width-five operand is
an occupied zero, not blank. Three real seed ticks leave three
occupied zeros in the accumulator history and three true ruler cells. -/
theorem actual_seed_heads_occupied_zero :
    let s : ToomAmbientRootState 2 TrialLane := {baseLeafInitial with phase:=.baseRun (.seed .left)}
    let t := (execute (toomFullAmbientLeafHeadTick (by decide) (by decide) trialAmbient) 3 s).1
    let a := t.bank (trialAmbient.wire (toomBaseSixRole trialLayout 3))
    let g := t.bank (trialAmbient.wire (toomBaseSixRole trialLayout 4))
    t.phase=.baseRun (.seed .left) ∧ (a false).left=[true,true,true] ∧
      (a true).left=[false,false,false] ∧ (g false).left=[true,true,true] ∧
      (g true).left=[true,true,true] ∧ t.stack=s.stack ∧ t.depth=s.depth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Two live markers exercise the *positive* unary return path.
The inspected top marker is erased, the older marker and every
literal archived frame are retained, and the original frame pop
is admitted only after the third physical tick. -/
theorem actual_mounted_toom_seed_depth_positive
    (z : ToomContinuationLane 2 → ContinuationBitTape) :
    let s : ToomAmbientRootState 2 TrialLane := {baseLeafInitial with
      phase:=.baseDepth .probe, stack:=z, depth:=continuationBitMount toomDepthBitCodec [(),()]}
    let t := (execute (toomFullAmbientLeafHeadTick (by decide) (by decide) trialAmbient) 3 s).1
    t.phase=.basePop (.main (.popChoose (Fin.last _))) ∧ t.bank=s.bank ∧ t.stack=z ∧
      t.depth ()=⟨[true],false,[false]⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def f7FrontNumber : Fin 656 ≃ ToomFixedScheduleAddr 2 CorrLane :=
  let trial : TrialLane ≃ Fin (12+toomRoleLoanCount 2) := finSumFinEquiv
  let corr : CorrLane ≃ Fin ((12+toomRoleLoanCount 2)+3) :=
    (Equiv.sumCongr trial (Equiv.refl (Fin 3))).trans finSumFinEquiv
  toomFixedScheduleNumber (k:=2) corr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The first real multiplication of the coupled F7 batch starts
with its original 42-bit packed word, seven-bit reciprocal, and
parked correction rails. Its standard front copies precisely the
first 21 occupied bits (688164) and reaches the paid first-site
handoff. Neither product is executed by this fixture. -/
theorem actual_f7_mounted_fixed_standard_front :
    let hk : 0<2 := by decide
    let b := corrProducts.first.ambient
    ∃ ready,
      ChargedSegment (toomFixedFrontTick hk b f7FrontNumber)
        (toomFixedFrontAmbient b f7FrontNumber correctionInitial)
        ({toomFixedFrontAmbient b f7FrontNumber ready with phase:=.first}) []
        (toomAmbientRootFanBudget 2 42 7+(flatFanIngressBitBudget 2 21+2+flatOperandIngressBitBudget 21)+1) ∧
      ready.phase=.operand .site ∧
      WordBitView (ready.bank (b.wire (flatOperandRole ready.layout 2))) ⟨[],canonicalBits 21 688164⟩ ∧
      ready.bank (.inr 0)=correctionInitial.bank (.inr 0) := by
  intro hk b
  have I : ToomAmbientRootInput b correctionInitial wdata mu :=
    ⟨rfl,firstToomInput.left,firstToomInput.right,firstToomInput.product,firstToomInput.loans,
      firstToomInput.stack,firstToomInput.depth⟩
  obtain ⟨w,before,Front,_⟩ := mountedToomAmbientRootFanIngress hk I (by decide)
  have L := Front.lo
  have U := Front.hi
  change 42≤2*w at L
  change 2*w<42+2 at U
  have W : w=21 := by omega
  subst w
  obtain ⟨_,ready,_,S,F⟩ := mountedToomAmbientRootFanAndFirstSite hk I Front (by decide)
  have Full := Front.physical.join F
  obtain ⟨m,M,E⟩ := Full
  have V : toomFixedFrontActive ready.phase=true := by rw [S.phase]; rfl
  have P₀ : ChargedSegment (toomFixedFrontTick hk b f7FrontNumber)
      (toomFixedFrontAmbient b f7FrontNumber correctionInitial) (toomFixedFrontAmbient b f7FrontNumber ready) []
      (toomAmbientRootFanBudget 2 42 7+(flatFanIngressBitBudget 2 21+2+flatOperandIngressBitBudget 21)) :=
    ⟨m,M,toomFixedFrontExecute_eq hk b f7FrontNumber (by simpa only [List.nil_append] using E) V⟩
  have P₁ : ChargedSegment (toomFixedFrontTick hk b f7FrontNumber) (toomFixedFrontAmbient b f7FrontNumber ready)
      ({toomFixedFrontAmbient b f7FrontNumber ready with phase:=.first}) [] 1 :=
    ⟨1,le_rfl,by simpa only [execute.eq_2,execute.eq_1,List.append_nil] using
      toomFixedFrontFirstHandoff hk b f7FrontNumber ready S.phase⟩
  have Copy := S.words 2
  change WordBitView (ready.bank (b.wire (flatOperandRole ready.layout 2))) ⟨[],paddedWindow 21 wdata⟩ at Copy
  rw [show paddedWindow 21 wdata=canonicalBits 21 688164 by decide] at Copy
  have Keep := toomAmbientRootOther hk b m correctionInitial (.inr 0) (by intro i A; cases A)
  rw [E] at Keep
  exact ⟨ready,by simpa only [List.nil_append] using P₀.join P₁,S.phase,Copy,Keep⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual first product of the coupled F7 machine uses the
standard signed loader on its original 656 tapes. Both input
cursors are restored and the next chooser sees the genuine points. -/
theorem actual_f7_mounted_fixed_standard_operands :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    let b := corrProducts.first.ambient
    ∃ (site done : ToomAmbientRootState 2 CorrLane),
      let entered := {site with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
      ChargedSegment (toomFixedOperandTick H b f7FrontNumber)
        (toomFixedOperandAmbient hk b f7FrontNumber entered)
        (toomFixedOperandAmbient hk b f7FrontNumber done) []
        ((toomAmbientFirstLimbBudget 2 21-1)+toomAmbientBilateralBudget 2 21 42 7+3) ∧
      done.phase=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) done.layout) ∧
      (∀ i, WordBitView (done.bank (b.wire (flatFanRole done.layout (.left i))))
        ⟨[],canonicalBits (toomPointWidth 21 2)
          ((![688164,689444,690724] : Fin (toomPointCount 2) → Nat) i)⟩) ∧
      (∀ i, WordBitView (done.bank (b.wire (flatFanRole done.layout (.right i))))
        ⟨[],canonicalBits (toomPointWidth 21 2) 18⟩) ∧
      WordBitView (done.bank (b.wire (done.layout (.inl 0)))) ⟨[],wdata⟩ ∧
      WordBitView (done.bank (b.wire (done.layout (.inl 1)))) ⟨[],mu⟩ ∧
      done.bank (.inr 0)=correctionInitial.bank (.inr 0) := by
  intro hk H b
  have I : ToomAmbientRootInput b correctionInitial wdata mu :=
    ⟨rfl,firstToomInput.left,firstToomInput.right,firstToomInput.product,firstToomInput.loans,
      firstToomInput.stack,firstToomInput.depth⟩
  obtain ⟨w,before,Front,_⟩ := mountedToomAmbientRootFanIngress hk I (by decide)
  have L := Front.lo
  have U := Front.hi
  change 42≤2*w at L
  change 2*w<42+2 at U
  have W : w=21 := by omega
  subst w
  obtain ⟨layer,site,F,S,Run⟩ := mountedToomAmbientRootFanAndFirstSite hk I Front (by decide)
  obtain ⟨mid,Q⟩ := mountedToomAmbientRootFirstLimbSites hk F S
  obtain ⟨ready,t,B⟩ := mountedToomAmbientRootBilateral hk H F S Q
  let entered := {site with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
  let done := {ready with phase:=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) ready.layout)}
  let enc := toomFixedOperandAmbient hk b f7FrontNumber
  let tick := toomFixedOperandTick (hk:=hk) H b f7FrontNumber
  have P₁ : ChargedSegment tick (enc entered) (enc mid) [] (toomAmbientFirstLimbBudget 2 21-1) :=
    Q.fixedOperandPhysical H f7FrontNumber S.phase
  have P₂ : ChargedSegment tick (enc mid) (enc ready) [] (toomAmbientBilateralBudget 2 21 42 7) :=
    B.fixedOperandPhysical f7FrontNumber (by rw [Q.terminal]; trivial)
  have P₃ : ChargedSegment tick (enc ready) (enc done) [] 3 :=
    ⟨3,le_rfl,toomFixedOperandChooser hk H b f7FrontNumber ready _ _ B.terminal⟩
  have A : ready.layout=t.layout := congrArg FlatOperandBitState.layout B.board
  have Field (j : ToomGlobalRole 2) : ready.bank (b.wire j)=t.bank j :=
    congrArg (fun u : FlatOperandBitState 2 => u.bank j) B.board
  have Left (i : Fin (toomPointCount 2)) :
      flatNodeLeftPoints 2 (List.replicate 21 false) wdata i=
        ⟨[],canonicalBits (toomPointWidth 21 2)
          ((![688164,689444,690724] : Fin (toomPointCount 2) → Nat) i)⟩ := by
    have V : flatOperandPrefix 21 2 wdata 2 i.val=
        (![688164,689444,690724] : Fin (toomPointCount 2) → Nat) i := by fin_cases i <;> decide
    simp only [flatNodeLeftPoints,flatLaterPointBank,List.length_replicate,ite_eq_left i.isLt,V]
  have Right (i : Fin (toomPointCount 2)) :
      flatLastRightPoints 2 (List.replicate 21 false) mu i=⟨[],canonicalBits (toomPointWidth 21 2) 18⟩ := by
    have V : flatOperandPrefix 21 2 mu 2 i.val=18 := by fin_cases i <;> decide
    simp only [flatLastRightPoints,flatLaterPointBank,List.length_replicate,Nat.not_lt_zero,ite_false,V]
  refine ⟨site,done,by simpa only [List.nil_append] using (P₁.join P₂).join P₃,rfl,?_,?_,?_,?_,?_⟩
  · intro i
    change WordBitView (ready.bank (b.wire (flatFanRole ready.layout (.left i)))) _
    rw [A,Field,← Left]
    exact B.loop.leftPoints i
  · intro i
    change WordBitView (ready.bank (b.wire (flatFanRole ready.layout (.right i)))) _
    rw [A,Field,← Right]
    exact B.loop.rightPoints i
  · change WordBitView (ready.bank (b.wire (ready.layout (.inl 0)))) _
    rw [A,Field]
    exact B.loop.leftSource
  · change WordBitView (ready.bank (b.wire (ready.layout (.inl 1)))) _
    rw [A,Field]
    exact B.loop.rightSource
  · have N : ∀ i, (Sum.inr 0 : CorrLane)≠b.wire i := by intro i E; cases E
    obtain ⟨m,_,K⟩ := Front.physical.join Run
    have Keep := toomAmbientRootOther hk b m correctionInitial (.inr 0) N
    rw [K] at Keep
    exact (B.other _ N).trans ((Q.other _ N).trans Keep)

/-- The two original products, counted high pass, compact rewind,
all three corrections and the final rewind now run on the same
numbered standard bank. The accepted F7 output is the literal
rewound occupied/data pair, at the exact original charge. -/
theorem actual_f7_mounted_fixed_standard_batch :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    let tick := toomFixedBatchTick hk H correctionToomWires f7FrontNumber
    let enter := toomFixedBatchAmbient hk f7FrontNumber (.products (.first (.product correctionInitial)))
    ∃ (m : Nat) (out : ToomFixedBatchState 2 656 hk),
      (m:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      execute tick m enter=(out,corrResidues) ∧
      toomFixedBatchOutput corrWire f7FrontNumber out=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],corrResidues⟩ v)) ∧
      represented id corrResidues=193 := by
  intro hk H tick enter
  obtain ⟨m,s,Cap,E,V,R⟩ := actual_f7_mounted_toom_correction_power
  let out := toomFixedBatchAmbient hk f7FrontNumber (.correction (.ready s))
  refine ⟨m,out,Cap,?_,?_,R⟩
  · dsimp only [tick,enter,out]
    rw [toomFixedBatchExecute_eq,E]
  · dsimp only [out]
    rw [toomFixedBatchOutput_ready]
    exact congrArg some (funext fun v => toomStandardWordTape_eq V v)

/-- The genuine mounted F7 board halts in the conventional model,
not just a controller with a host-provided product. The output is read
from the same occupied/data pair of the accepting configuration. -/
theorem actual_f7_mounted_conventional_multitape :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    let M := toomReciprocalMultitape hk H correctionToomWires f7FrontNumber
    let enter := toomFixedBatchAmbient hk f7FrontNumber (.products (.first (.product correctionInitial)))
    ∃ (m i : Nat) (out : FixedBitMultitape.Config (ToomFixedBatchControl 2 hk) 656),
      (m:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      i≤m ∧ M.runToHalt m (toomFixedBatchConfig enter)=some (i,out) ∧
      toomFixedBatchOutput corrWire f7FrontNumber ⟨out.1,out.2⟩=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],corrResidues⟩ v)) ∧
      represented id corrResidues=193 := by
  intro hk H M enter
  obtain ⟨m,out,Cap,Run,V,R⟩ := actual_f7_mounted_fixed_standard_batch
  have Run' : M.run m (toomFixedBatchConfig enter)=toomFixedBatchConfig out := by
    dsimp only [M,enter]
    rw [toomReciprocalMultitape_run_eq,Run]
  have Halt : M.step (toomFixedBatchConfig out)=none :=
    (toomReciprocalMultitape_halt_iff hk H correctionToomWires f7FrontNumber out).2 (by
      change (toomFixedBatchOutput corrWire f7FrontNumber out).isSome=true
      rw [V]
      rfl)
  obtain ⟨i,I,J⟩ := M.runToHalt_of_run (toomFixedBatchConfig enter) m (Run'.symm ▸ Halt)
  exact ⟨m,i,toomFixedBatchConfig out,Cap,I,Run' ▸ J,V,R⟩

private def f7LoadLane (i : Fin 7) : CorrLane :=
  (![corrLift (literalLane 0),corrLift (literalLane 1),corrLift (literalLane 11),
    corrLift (literalLane 9),corrLift (literalLane 4),corrCount,.inr 0] : Fin 7 → CorrLane) i

private def f7LoadAddress (i : Fin 7) (v : Bool) : Fin 656 :=
  f7FrontNumber.symm (.inl (f7LoadLane i,v))

private theorem f7LoadAddress_inj (i : Fin 7) : Function.Injective (f7LoadAddress i) := by
  intro v u E
  exact congrArg Prod.snd (Sum.inl.inj (f7FrontNumber.symm.injective E))

private def f7LoadFields : List (Fin 7 × List Bool) :=
  [(0,wdata),(1,mu),(2,raw),(3,divisor),(4,ruler),(5,[true,true,true]),(6,corrOutWidth)]

private def f7LoadedBank : Fin 656 → Turing.Tape Bool :=
  f7LoadFields.foldl (fun w (i,bs) => prepackedInstall (f7LoadAddress i) (prepackedWordTape [] bs) w)
    (fun _ => Turing.Tape.mk₁ [])

private theorem f7LoadedRoute {Q : Type} (start : Q) :
    PrepackedLoadRoute f7LoadAddress start f7LoadFields (.inl (0,.tag))
      (fun _ => Turing.Tape.mk₁ []) f7LoadedBank := by
  unfold f7LoadFields f7LoadedBank
  repeat' first | apply PrepackedLoadRoute.more | exact f7LoadAddress_inj _ |
    (intro v; cases v <;> rfl) | exact PrepackedLoadRoute.done _

private theorem f7LoadedBank_eq (hk : 0<2) :
    f7LoadedBank=(toomFixedBatchAmbient hk f7FrontNumber (.products (.first (.product correctionInitial)))).tapes := by
  funext i
  rw [← Equiv.symm_apply_apply f7FrontNumber i,toomFixedBatchFirstTape]
  generalize E : f7FrontNumber i=addr
  simp only [f7LoadedBank,f7LoadFields,List.foldl_cons,List.foldl_nil,prepackedInstall,f7LoadAddress,
    f7FrontNumber.symm.injective.eq_iff]
  have Loan (j : Fin (toomRoleLoanCount 2)) (v u : Bool) (slot : Fin 7) :
      f7FrontNumber.symm (.inl (.inl (.inr j),v)) ≠ f7FrontNumber.symm (.inl (f7LoadLane slot,u)) := by
    intro N
    have B := congrArg Prod.fst (Sum.inl.inj (f7FrontNumber.symm.injective N))
    fin_cases slot <;> cases B
  have Carrier (j : ToomContinuationLane 2 ⊕ Unit) (slot : Fin 7) (v : Bool) :
      f7FrontNumber.symm (.inr j) ≠ f7FrontNumber.symm (.inl (f7LoadLane slot,v)) := by
    intro N
    cases f7FrontNumber.symm.injective N
  rcases addr with ⟨j,v⟩|⟨j|j⟩
  · rcases j with ⟨j|j⟩|j
    · fin_cases j <;> cases v <;> rfl
    · simp only [Loan,ite_false]
      rfl
    · fin_cases j <;> cases v <;> rfl
  · simp only [Carrier,ite_false]
    rfl
  · rfl

set_option maxRecDepth 10000 in
/-- Literal ordinary input, with every work tape initially blank. The
seven prepacked fields really consume 289 transitions, and the same
conventional reciprocal machine then returns its original rewound
occupied/data pair. No ordinary one-tape output copy is asserted. -/
theorem actual_f7_mounted_prepacked_input :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    let M := toomReciprocalMultitape hk H correctionToomWires f7FrontNumber
    let enter := toomFixedBatchAmbient hk f7FrontNumber (.products (.first (.product correctionInitial)))
    let L := prepackedMultitape M enter.control f7LoadAddress
    let src := prepackedStream f7LoadFields
    src.length=181 ∧
    ∃ (m i : Nat) (out : FixedBitMultitape.Config (PrepackedControl 7 (ToomFixedBatchControl 2 hk)) 657),
      (m:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      i≤289+m ∧ L.runToHalt (289+m) (prepackedInitial 0 src)=some (i,out) ∧
      ∃ (p : ToomFixedBatchControl 2 hk), out.1=.inr p ∧
        toomFixedBatchOutput corrWire f7FrontNumber ⟨p,fun j => out.2 j.succ⟩=
          some (fun v => toomStandardBitTape (wordBitMount ⟨[],corrResidues⟩ v)) ∧
        represented id corrResidues=193 := by
  intro hk H M enter L src
  have Load := prepackedMultitape_loadInitial M enter.control f7LoadAddress f7LoadFields 0 f7LoadedBank
    (f7LoadedRoute enter.control)
  have Budget : prepackedTicks f7LoadFields=289 := by decide
  rw [Budget,f7LoadedBank_eq hk] at Load
  obtain ⟨cap,j,o,C,J,Run,Result,R⟩ := actual_f7_mounted_conventional_multitape
  obtain ⟨At,Stop,_⟩ := M.runToHalt_spec (toomFixedBatchConfig enter) cap j o Run
  have E : L.run (289+j) (prepackedInitial 0 src)=prepackedLift (Turing.Tape.mk₂ src.reverse []) o := by
    rw [FixedBitMultitape.run_add]
    change L.run j (L.run 289 (prepackedInitial 0 (prepackedStream f7LoadFields)))=_
    rw [Load]
    change L.run j (prepackedLift (Turing.Tape.mk₂ src.reverse []) (toomFixedBatchConfig enter))=_
    rw [prepackedMultitape_liftRun,At]
  have Stopped : L.step (L.run (289+j) (prepackedInitial 0 src))=none := by
    rw [E,prepackedMultitape_liftStep,Stop]
    rfl
  obtain ⟨i,I,End⟩ := L.runToHalt_of_run (prepackedInitial 0 src) (289+j) Stopped
  rw [E] at End
  have SourceSize : (prepackedStream f7LoadFields).length=181 := by decide
  refine ⟨SourceSize,j,i,prepackedLift (Turing.Tape.mk₂ src.reverse []) o,?_,I,End,
    o.1,rfl,?_,R⟩
  · exact (Nat.cast_le.mpr J).trans C
  · exact Result

private def f7DrainAddress (v : Bool) : Fin 657 :=
  (f7FrontNumber.symm (.inl (corrWire 9,v))).succ

private theorem f7DrainAddress_injective : Function.Injective f7DrainAddress := by
  intro v u E
  exact congrArg Prod.snd (Sum.inl.inj (f7FrontNumber.symm.injective (Fin.succ_inj.mp E)))

set_option maxRecDepth 10000 in
/-- The same conventional load-compute run reaches the first genuine
residue-ready state; forty-two further physical transitions place the
literal escaped F7 output on an ordinary blank-to-rewound Boolean
tape. Its original 657 tapes and their cursors are retained exactly. -/
theorem actual_f7_mounted_ordinary_output :
    let hk : 0<2 := by decide
    let H : 1<2 := by decide
    let M := toomReciprocalMultitape hk H correctionToomWires f7FrontNumber
    let enter := toomFixedBatchAmbient hk f7FrontNumber (.products (.first (.product correctionInitial)))
    let L := prepackedMultitape M enter.control f7LoadAddress
    let machine := prepackedOutputMultitape L f7DrainAddress
    let input := prepackedInitial 0 (prepackedStream f7LoadFields)
    let serial := Turing.Tape.mk₁ (prepackedField corrResidues)
    (prepackedStream f7LoadFields).length=181 ∧ prepackedTicks f7LoadFields=289 ∧
    ∃ (m i j : Nat) (ready : FixedBitMultitape.Config (PrepackedControl 7 (ToomFixedBatchControl 2 hk)) 657),
      (m:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      i≤289+m ∧ L.runToHalt (289+m) input=some (i,ready) ∧
      j ≤ i+42 ∧ machine.runToHalt (i+42) (prepackedOutputLift (Turing.Tape.mk₁ []) input)=
        some (j,prepackedDrainBoard .done serial ready.2) ∧
      prepackedField corrResidues=[true,true,true,false,true,false,true,false,true,false,
        true,false,true,true,true,true,true,false,false] ∧ represented id corrResidues=193 := by
  intro hk H M enter L machine input serial
  obtain ⟨Input,m,i,ready,Cap,I,Reached,p,Phase,Result,Val⟩ := actual_f7_mounted_prepacked_input
  obtain ⟨At,Stop,Live⟩ := L.runToHalt_spec input (289+m) i ready Reached
  have P (v : Bool) : ready.2 (f7DrainAddress v)=prepackedWordTape [] corrResidues v := by
    rw [prepackedWordTape_eq]
    exact toomFixedBatchOutput_pair corrWire f7FrontNumber ⟨p,fun j => ready.2 j.succ⟩ _ Result v
  have E : machine.run (i+42) (prepackedOutputLift (Turing.Tape.mk₁ []) input)=
      prepackedDrainBoard .done serial ready.2 := by
    rw [FixedBitMultitape.run_add]
    change (prepackedOutputMultitape L f7DrainAddress).run 42
      ((prepackedOutputMultitape L f7DrainAddress).run i (prepackedOutputLift (Turing.Tape.mk₁ []) input))=_
    rw [prepackedOutput_runOld L f7DrainAddress _ input i Live,At]
    exact prepackedOutput_serialize L f7DrainAddress f7DrainAddress_injective ready corrResidues Stop P
  have Finished : machine.step (machine.run (i+42) (prepackedOutputLift (Turing.Tape.mk₁ []) input))=none := by
    rw [E]
    exact prepackedOutput_done L f7DrainAddress serial ready.2
  obtain ⟨j,J,Out⟩ := machine.runToHalt_of_run _ (i+42) Finished
  rw [E] at Out
  exact ⟨Input,by decide,m,i,j,ready,Cap,I,Reached,J,Out,by decide,Val⟩

end ReciprocalBatchTrialFixture
