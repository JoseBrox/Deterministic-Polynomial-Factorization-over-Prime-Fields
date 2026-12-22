import FactorizationAlgebra.MountedToomFlatRootTrialBits
import MountedToomFlatRootQuotientBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootTrialFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false
private def radixCaller (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[],ruler⟩ else wordBitMount ⟨[],[]⟩
private def start (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) :
    FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) :=
  ⟨.choose,flatRootRadixEnter done track radixCaller,wordBitMount ⟨[],[true,false]⟩,wordBitMount ⟨[],[]⟩⟩
private def mu := canonicalBits 40 157073089682
private def divisor := canonicalBits 4 7
private def outWidth := List.replicate 3 false
private def z := canonicalBits 80 331176200820412122
private def q := canonicalBits 40 301202
private def parked (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => mu | 1 => divisor | 2 => ruler | 3 => outWidth | _ => []⟩

/-- The actual root quotient controls the second multiply. First the
original 80-cell temporary pair is physically cleared to its left
boundary. The same pair then receives the actual 44-bit trial
product 301202 * 7. The quotient and original raw result are retained. -/
theorem realRootReciprocalTrialProduct :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
      (first : FlatReciprocalFirstState 2) (quotient : FlatAttachedRadixState 2 (FlatRootReciprocalLane 2))
      (wiped : FlatReciprocalWipeBoard 2) (out : WiredSchoolbookState 2 (FlatRootReciprocalLane 2)),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (start root track)=(admitted,[]) ∧
      FlatReciprocalQuotientReceipt first quotient z ruler ∧
      execute flatReciprocalWipeBoardTick 82 ⟨.gather,quotient⟩=(wiped,[]) ∧
      WordBitView (wiped.board.bank (.inr 4)) ⟨[],[]⟩ ∧
      wiped.board.bank (.inr 5)=quotient.bank (.inr 5) ∧
      ChargedSegment flatReciprocalTrialTick (.copy quotient first.count first.output)
        (.correction out first.count first.output) [] 1315 ∧
      WordBitView (out.bank (.inr 4)) ⟨[],canonicalBits 44 2108414⟩ ∧
      WordBitView (out.bank (.inr 5)) ⟨[],q⟩ ∧
      WordBitView (out.bank (.inr 1)) ⟨[],divisor⟩ ∧
      out.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      WordBitView first.output ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] := by
  obtain ⟨root,track,admitted,entry,first,quotient,Product,Run,Enter,R,_Product,_High,_Low,C,_Copy,_Q,_Z,Old,Output,Stack,Depth⟩ :=
    ToomFlatRootQuotientFixture.realRootFirstReciprocalQuotient
  have E : flatRootReciprocalFirstEnter admitted parked=some entry := Enter
  have EntryDivisor : entry.schoolbook.bank (.inr 1)=parked 1 := by
    unfold flatRootReciprocalFirstEnter at E
    split at E
    · cases E
      rfl
    · cases E
  have DivKeep : first.schoolbook.bank (.inr 1)=parked 1 :=
    (R.schoolbook.other _ (by intro j; fin_cases j <;> decide)).trans EntryDivisor
  have Div : WordBitView (quotient.bank (.inr 1)) ⟨[],divisor⟩ := by
    have H := C.other (.inr 1) (by intro j; fin_cases j <;> decide)
    rw [H,DivKeep]
    exact wordBitMount_view _
  have Blank (i : Fin 3) : WordBitView (quotient.bank (.inr (Fin.natAdd 6 i))) ⟨[],[]⟩ := by
    fin_cases i
    · change WordBitView (quotient.bank (.inr 6)) _
      rw [C.other (.inr 6) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 0
    · change WordBitView (quotient.bank (.inr 7)) _
      rw [C.other (.inr 7) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 1
    · change WordBitView (quotient.bank (.inr 8)) _
      rw [C.other (.inr 8) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 2
  obtain ⟨wiped,out,T⟩ := mountedToomFlatReciprocalTrial C divisor Div Blank
  have Q : paddedWindow 40 (z.drop 40)=q := by decide
  have Value : flatBaseMixedProduct (paddedWindow 40 (z.drop 40)) divisor=canonicalBits 44 2108414 := by decide
  have X := T.schoolbook.product
  change WordBitView (out.bank (.inr 4)) ⟨[],flatBaseMixedProduct (paddedWindow 40 (z.drop 40)) divisor⟩ at X
  rw [Value] at X
  have Y := T.schoolbook.left
  change WordBitView (out.bank (.inr 5)) ⟨[],paddedWindow 40 (z.drop 40)⟩ at Y
  rw [Q] at Y
  have Keep : out.bank (.inl (.inl (a (.inl 2))))=quotient.bank (.inl (.inl (a (.inl 2)))) := by
    apply T.other
    intro i H
    fin_cases i <;> cases H
  exact ⟨root,track,admitted,first,quotient,wiped,out,Product,Run,C,T.wipe,T.blank,T.wipeKeep.other _ (by decide),
    T.steps,X,Y,T.schoolbook.right,Keep.trans Old,Output,T.stack.symm ▸ Stack,T.depth.symm ▸ Depth⟩

end ToomFlatRootTrialFixture
