import FactorizationAlgebra.MountedReciprocalBatchHighPass

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ReciprocalHighPassFixture

private def extra : BaseBitPair := wordBitMount ⟨[true,false],[false,true,false]⟩
private def ruler : List Bool := List.replicate 7 false
private def incoming : List Bool :=
  canonicalBits 36 (represented id (packFixedBlocks 14 [36,42,10])*18)
private def compact : List Bool := packFixedBlocks 7 [5,5,1]

private def chart (i : Fin 3) : Fin 5 := (![2,0,3] : Fin 3 → Fin 5) i
private def ports : Fin 3 ↪ Fin 5 :=
  ⟨chart,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def counter : Fin 5 := 4

private def seed (marks : List Bool) : ReciprocalHighSlotBoard 3 (Fin 5) :=
  ⟨true,.probe,![wordBitMount ⟨[],ruler⟩,extra,wordBitMount ⟨[],incoming⟩,wordBitMount ⟨[],[]⟩,
    wordBitMount ⟨[],marks⟩],
    continuationBitMount (toomContinuationCodec 3) [.data false],continuationBitMount toomDepthBitCodec [()]⟩

set_option maxHeartbeats 1300000 in
/-- Three literal requests on one board, not three reinitialized
windows. The final source slot has only eight occupied cells; all
six selected padding cells nonetheless become occupied zeros. -/
theorem actual_f7_marked_high_pass :
    ∃ t,
      ReciprocalHighPassReceipt ports counter 3 incoming ruler [] [] [] (seed [true,true,true]) t ∧
      (incoming.drop 28).length=8 ∧
      WordBitView (t.bank (ports 0)) ⟨incoming.reverse,[]⟩ ∧
      WordBitView (t.bank (ports 2)) ⟨compact.reverse,[]⟩ ∧
      (∀ j, (t.bank (ports 2) j).left=compact.reverse.map (fun x => wordBitCode x j)) ∧
      WordBitView (t.bank counter) ⟨[true,true,true],[]⟩ ∧
      t.bank 1=(seed [true,true,true]).bank 1 ∧
      t.depth=(seed [true,true,true]).depth ∧ t.stack=(seed [true,true,true]).stack := by
  let s := seed [true,true,true]
  have N : ∀ i, ports i≠counter := by intro i; fin_cases i <;> decide
  have P : WordBitView (s.bank (ports 0)) ⟨[],incoming⟩ := wordBitMount_view _
  have W : WordBitView (s.bank (ports 1)) ⟨[],ruler⟩ := wordBitMount_view _
  have Q : WordBitView (s.bank (ports 2)) ⟨[],[]⟩ := wordBitMount_view _
  have M : WordBitView (s.bank counter) ⟨[],List.replicate 3 true⟩ := wordBitMount_view _
  obtain ⟨t,H⟩ := mountedReciprocalHighPass ports counter N 3 s incoming ruler [] [] [] P W Q M
  have Source : WordBitView (t.bank (ports 0)) ⟨incoming.reverse,[]⟩ := H.source
  have Out : WordBitView (t.bank (ports 2)) ⟨compact.reverse,[]⟩ := H.compact
  have Hist (j : Bool) : (t.bank (ports 2) j).left=compact.reverse.map (fun x => wordBitCode x j) := by
    have X := H.compactHistory j
    exact X.trans (by
      change compact.reverse.map (fun x => wordBitCode x j)++[]=_
      rw [List.append_nil])
  have K : ∀ i, (1:Fin 5)≠ports i := by intro i; fin_cases i <;> decide
  exact ⟨t,H,rfl,Source,Out,Hist,H.countDone,H.other 1 (by decide) K,H.depth,H.stack⟩

/-- Literal blank halts without touching any lane; occupied zero is
not the blank sentinel and rejects without touching any lane. -/
theorem actual_blank_and_false_count :
    reciprocalHighPassTick ports counter ⟨.choose,seed []⟩=(⟨.done,seed []⟩,[]) ∧
    reciprocalHighPassTick ports counter ⟨.choose,seed [false,true]⟩=(⟨.bad,seed [false,true]⟩,[]) :=
  ⟨reciprocalHighPassBlank _ _ _ rfl,reciprocalHighPassBadMark _ _ _ rfl rfl⟩

end ReciprocalHighPassFixture
