import FactorizationAlgebra.ReciprocalBatchSlots

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ReciprocalBatchSlotsFixture

private def xWord := packFixedBlocks 7 [6,5]
private def yWord := packFixedBlocks 7 [6,2]

private def rawWord :=
  canonicalBits 18 (represented id xWord*represented id yWord)

private def raw := List.ofFn (fun j : Fin 3 => represented id (reciprocalBatchWindow 7 rawWord j.val))

private def wideSeed := canonicalBits 7 18
private def divisor := canonicalBits 3 7

private def first :=
  canonicalBits 36 (represented id (packFixedBlocks 14 raw)*represented id wideSeed)

private def quot := reciprocalBatchQuotients 7 raw.length first

private def trial :=
  canonicalBits 17 (represented id (packFixedBlocks 7 quot)*represented id divisor)

private def correctedAt (j : Fin 3) : List Bool :=
  (selectedReciprocalBits (reciprocalScan 7 (reciprocalBatchWindow 7 rawWord j.val)
    (reciprocalBatchWindow 7 trial j.val) divisor false false)).take 3

private def result := (List.ofFn correctedAt).flatten
private def middle : Fin 3 := ⟨1,by decide⟩

set_option maxHeartbeats 1800000 in
/-- The F7 input coefficient words are multiplied first. The numerical
product receipts are checked for shortened returned words, and the
original correction scan consumes the three actual trial windows.
The middle value 42 has tentative remainder seven and corrects to zero. -/
theorem actual_f7_batched_slots :
    raw=[36,42,10] ∧
    List.ofFn (fun j : Fin 3 => represented id (reciprocalBatchWindow 14 first j.val))=[648,756,180] ∧
    quot=[5,5,1] ∧
    List.ofFn (fun j : Fin 3 => represented id (reciprocalBatchWindow 7 trial j.val))=[35,35,7] ∧
    (∀ i : Fin raw.length, ReciprocalBatchSlotReceipt 7 7 18 raw[i.val]
      (reciprocalBatchWindow 14 first i.val) (reciprocalBatchWindow 7 trial i.val)) ∧
    (∀ j : Fin 3, correctedAt j=canonicalBits 3 ((![1,0,3] : Fin 3 → Nat) j)) ∧
    represented id (reciprocalBatchWindow 7 rawWord middle.val) -
      represented id (reciprocalBatchWindow 7 trial middle.val)=7 ∧
    (reciprocalScan 7 (reciprocalBatchWindow 7 rawWord middle.val)
      (reciprocalBatchWindow 7 trial middle.val) divisor false false).2.2=false ∧
    first.length=36 ∧ trial.length=17 ∧ result.length=9 ∧ represented id result=193 := by
  have Base : raw=[36,42,10] := rfl
  have Fit (n : Nat) (N : n∈raw) : n<2^7 := by
    rw [Base] at N
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at N
    rcases N with N|N|N <;> (subst n; decide)
  have W : represented id first=represented id (packFixedBlocks 14 raw)*18 := rfl
  have T : represented id trial=represented id (packFixedBlocks 7 quot)*7 := rfl
  have Slots := reciprocalBatchSlots (p:=7) (w:=7) (mu:=18) (by decide)
    (by unfold ReciprocalCertificate; decide : ReciprocalCertificate 7 7 18) raw first trial Fit W T
  have Correct (j : Fin 3) : correctedAt j=canonicalBits 3 ((![1,0,3] : Fin 3 → Nat) j) := by
    let i : Fin raw.length := ⟨j.val,by simpa only [raw,List.length_ofFn] using j.isLt⟩
    have B : represented id (reciprocalBatchWindow 7 rawWord j.val)=raw[i.val] := by
      fin_cases j <;> rfl
    have A := (Slots i).scanCanonical (m:=3) (by decide) (by decide) (by decide) (by decide)
      (Fit _ (List.getElem_mem i.isLt)) (reciprocalBatchWindow 7 rawWord j.val) divisor B rfl
    change correctedAt j=canonicalBits 3 ((![1,0,3] : Fin 3 → Nat) j)
    calc
      correctedAt j = canonicalBits 3 (raw[i.val]%7) := A.2
      _ = _ := by
        apply congrArg (canonicalBits 3)
        have D : raw[j.val]?.getD 0 % 7 = ((![1,0,3] : Fin 3 → Nat) j) := by
          rw [Base]
          fin_cases j <;> decide
        rwa [List.getElem?_eq_getElem (show j.val<raw.length from i.isLt),Option.getD_some] at D
  exact ⟨Base,rfl,rfl,rfl,Slots,Correct,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ReciprocalBatchSlotsFixture
