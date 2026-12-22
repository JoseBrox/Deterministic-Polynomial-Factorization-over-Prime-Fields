import FactorizationAlgebra.MountedReciprocalBatchHighSlot

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ReciprocalHighSlotFixture

private def extra : BaseBitPair := wordBitMount ⟨[true,false],[false,true,false]⟩
private def ruler : List Bool := List.replicate 7 false
private def incoming : List Bool :=
  canonicalBits 36 (represented id (packFixedBlocks 14 [36,42,10])*18)
private def compactFive : List Bool := canonicalBits 7 5
private def compactOne : List Bool := canonicalBits 7 1

private def chart (i : Fin 3) : Fin 4 := (![2,0,3] : Fin 3 → Fin 4) i
private def ports : Fin 3 ↪ Fin 4 :=
  ⟨chart,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def seed : ReciprocalHighSlotBoard 3 (Fin 4) :=
  ⟨false,.skip,![wordBitMount ⟨[],ruler⟩,extra,wordBitMount ⟨[],incoming⟩,wordBitMount ⟨[],[]⟩],
    continuationBitMount (toomContinuationCodec 3) [.data false],continuationBitMount toomDepthBitCodec [()]⟩

private def again (s : ReciprocalHighSlotBoard 3 (Fin 4)) : ReciprocalHighSlotBoard 3 (Fin 4) :=
  {s with high:=false,phase:=.skip}

set_option maxHeartbeats 1300000 in
/-- The F7 first returned word has exactly eight occupied cells in
its last slot. The original source head reaches that tail by two
real earlier transactions. The third appends one selected digit and
six occupied zero pads to the already resident quotient prefix. -/
theorem actual_f7_last_high_slot :
    ∃ (s₁ s₂ t : ReciprocalHighSlotBoard 3 (Fin 4)),
      ReciprocalHighSlotReceipt ports incoming ruler [] [] seed s₁ ∧
      execute reciprocalHighSlotAgainTick 1 s₁=(again s₁,[]) ∧
      ReciprocalHighSlotReceipt ports (incoming.drop 14) ruler (incoming.take 14).reverse
        compactFive.reverse (again s₁) s₂ ∧
      execute reciprocalHighSlotAgainTick 1 s₂=(again s₂,[]) ∧
      ReciprocalHighSlotReceipt ports (incoming.drop 28) ruler (incoming.take 28).reverse
        (compactFive.reverse++compactFive.reverse) (again s₂) t ∧
      (incoming.drop 28).length=8 ∧
      WordBitView ((again s₂).bank (ports 0)) ⟨(incoming.take 28).reverse,incoming.drop 28⟩ ∧
      WordBitView (t.bank (ports 0)) ⟨incoming.reverse,[]⟩ ∧
      WordBitView (t.bank (ports 1)) ⟨[],ruler⟩ ∧
      WordBitView (t.bank (ports 2)) ⟨compactOne.reverse++compactFive.reverse++compactFive.reverse,[]⟩ ∧
      (∀ j, (t.bank (ports 2) j).left =
        compactOne.reverse.map (fun x => wordBitCode x j)++(s₂.bank (ports 2) j).left) ∧
      t.bank 1=seed.bank 1 ∧ t.depth=seed.depth ∧ t.stack=seed.stack := by
  have P₀ : WordBitView (seed.bank (ports 0)) ⟨[],incoming⟩ := wordBitMount_view _
  have W₀ : WordBitView (seed.bank (ports 1)) ⟨[],ruler⟩ := wordBitMount_view _
  have Q₀ : WordBitView (seed.bank (ports 2)) ⟨[],[]⟩ := wordBitMount_view _
  obtain ⟨s₁,A⟩ := mountedReciprocalHighSlot ports seed incoming ruler [] [] rfl rfl P₀ W₀ Q₀
  have G₁ := reciprocalHighSlotAgain s₁ A.phase.1 A.phase.2
  have P₁ : WordBitView ((again s₁).bank (ports 0)) ⟨(incoming.take 14).reverse,incoming.drop 14⟩ := A.source
  have Q₁ : WordBitView ((again s₁).bank (ports 2)) ⟨compactFive.reverse,[]⟩ := A.compact
  obtain ⟨s₂,B⟩ := mountedReciprocalHighSlot ports (again s₁) _ ruler _ _ rfl rfl P₁ A.rulerRestored Q₁
  have G₂ := reciprocalHighSlotAgain s₂ B.phase.1 B.phase.2
  have P₂ : WordBitView ((again s₂).bank (ports 0)) ⟨(incoming.take 28).reverse,incoming.drop 28⟩ := B.source
  have Q₂ : WordBitView ((again s₂).bank (ports 2)) ⟨compactFive.reverse++compactFive.reverse,[]⟩ := B.compact
  obtain ⟨t,C⟩ := mountedReciprocalHighSlot ports (again s₂) _ ruler _ _ rfl rfl P₂ B.rulerRestored Q₂
  have N : ∀ i, (1:Fin 4)≠ports i := by intro i; fin_cases i <;> decide
  have D₁ : s₂.bank 1=s₁.bank 1 := B.other 1 N
  have D₂ : t.bank 1=s₂.bank 1 := C.other 1 N
  exact ⟨s₁,s₂,t,A,G₁,B,G₂,C,rfl,P₂,C.source,C.rulerRestored,C.compact,C.compactHistory,
    D₂.trans (D₁.trans (A.other 1 N)),C.depth.trans (B.depth.trans A.depth),C.stack.trans (B.stack.trans A.stack)⟩

end ReciprocalHighSlotFixture
