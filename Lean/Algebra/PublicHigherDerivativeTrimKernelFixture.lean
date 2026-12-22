import FactorizationAlgebra.PublicHigherDerivativeTrim
import PublicHigherDerivativeRowsKernelFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

namespace PublicHigherDerivativeTrimKernelFixture

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def record2 : List PackedCell := packet [true,false]
private def zero2 : List PackedCell := packet [false,false]
private def source2 : List PackedCell := record2++zero2
private def norm2 : List PackedCell := record2++record2++record2
private def regular7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def rawBits7 : List Bool := [true,false,false,false,true,false,true,true,false]

/-- Independently reduce two terminal zero records on the literal head;
the first occupied record is returned byte-for-byte, including its sep. -/
theorem clearTwo2 :
    execute trimTick 37 ⟨.seek,⟨[],record2++zero2++zero2⟩⟩ =
      (⟨.done,⟨[],record2⟩⟩,[]) := rfl

private theorem parse2 : readPadded (p := 2) record2=some (0,1) := by
  have H := readPadded_padded ([1] : List (ZMod 2)) (Or.inl rfl)
  have C : ofDense ([1] : List (ZMod 2))=1 := by
    ext j
    rw [coeff_one]
    change ([1] : List (ZMod 2))[j]?.getD 0=_
    cases j <;> simp
  rw [C] at H
  exact H

private theorem parse7 : readPadded (p := 7) regular7=some (1,C 3+C 2*X) := by
  have H := readPadded_padded ([3,2] : List (ZMod 7)) (Or.inr ⟨by decide,by decide⟩)
  have E : ofDense ([3,2] : List (ZMod 7))=C 3+C 2*X := by
    ext j
    rw [coeff_add,coeff_C_mul_X,coeff_C]
    change ([3,2] : List (ZMod 7))[j]?.getD 0=_
    cases j with
    | zero => simp
    | succ j => cases j <;> simp
  rw [E] at H
  exact H

/-- Literal F₂ raw 1+X+X²: reuse the previously checked padded physical
derivative [1,0] and actually clear the zero record. The original
normalized dividend and modulus stay in exactly the old row. -/
theorem raw2 :
    ∃ t ≤ 2225, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherDerivativeTrim.tick t (fromRaw 2 [true,true,true])=(.ready r ⟨[],record2⟩,events) ∧
      r.input=⟨[],norm2⟩ ∧ r.output=⟨[],norm2⟩ ∧ r.frame.modulus=⟨[],[false,true]⟩ ∧
      readPadded (p := 2) record2=some (0,1) := by
  obtain ⟨t,ht,r,events,H,input,out,modulus,_,_⟩ := PublicHigherDerivativeRowsKernelFixture.regular2
  have prior : ChargedSegment PublicHigherDerivativeRows.tick
      (PublicHigherDerivativeRows.fromRaw 2 [true,true,true])
      (.regular r ⟨[],paddedCoefficients ((([] : List (ZMod 2))++[1])++List.replicate 1 0)⟩) events 2200 :=
    ⟨t,ht,H⟩
  have S := mounted_trim _ r ([] : List (ZMod 2)) 1 (by decide) 1 events 2200 prior
  obtain ⟨s,hs,T⟩ := S
  exact ⟨s,hs,r,events,T,input,out,modulus,parse2⟩

/-- Literal F₇ derivative [3,2] has no zero high word; the real probe
rewinds both records intact, so the canonical parser sees 3+2X. -/
theorem raw7 :
    ∃ t ≤ 6025, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherDerivativeTrim.tick t (fromRaw 7 rawBits7)=(.ready r ⟨[],regular7⟩,events) ∧
      r.frame.modulus=⟨[],[true,true,true,false]⟩ ∧
      readPadded (p := 7) regular7=some (1,C 3+C 2*X) := by
  obtain ⟨t,ht,r,events,H,modulus,_⟩ := PublicHigherDerivativeRowsKernelFixture.regular7
  have prior : ChargedSegment PublicHigherDerivativeRows.tick
      (PublicHigherDerivativeRows.fromRaw 7 rawBits7)
      (.regular r ⟨[],paddedCoefficients ((([3] : List (ZMod 7))++[2])++List.replicate 0 0)⟩) events 6000 :=
    ⟨t,ht,H⟩
  have S := mounted_trim _ r ([3] : List (ZMod 7)) 2 (by decide) 0 events 6000 prior
  obtain ⟨s,hs,T⟩ := S
  exact ⟨s,hs,r,events,T,modulus,parse7⟩

end PublicHigherDerivativeTrimKernelFixture
