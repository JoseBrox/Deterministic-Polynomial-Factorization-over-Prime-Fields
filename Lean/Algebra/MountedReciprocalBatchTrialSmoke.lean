import FactorizationAlgebra.MountedReciprocalBatchTrial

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

end ReciprocalBatchTrialFixture
