import FactorizationAlgebra.PublicHigherNormalizeRows

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherNormalizeRows hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec

namespace PublicHigherNormalizeRowsKernelFixture

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def exponent7 : List Bool := [false,true,false,true]
private def original7 : List PackedCell :=
  packet [true,false,false,false]++packet [false,true,false,false]++packet [true,true,false,false]
private def normalized7 : List PackedCell :=
  packet [true,false,true,false]++packet [true,true,false,false]++packet [true,false,false,false]

private theorem inverseThree : (3 : ZMod 7)⁻¹ = 5 := by
  have hn : (3 : ZMod 7) ≠ 0 := by decide
  have hv : (3 : ZMod 7)*5 = 1 := by decide
  calc
    _ = (3 : ZMod 7)⁻¹*(3*5) := by rw [hv,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

private theorem packet7 :
    packetResult ([1,2] : List (ZMod 7)) 3 = normalized7 := by
  unfold packetResult
  rw [inverseThree]
  have h : (([1,2] : List (ZMod 7))++[3]).map (fun c => c*5) = [5,3,1] := by decide
  rw [h]
  rfl

/-- The actual raw F7 1+2X+3X² traverses the old higher capture/inverse
and three successive same-bank products. The original source heads
restore, and the same real master still reads 5. All three normalized
physical rows are present from the continuous controller. -/
theorem normalized_run7 :
    ∃ t ≤ 2861, ∃ (r : CycleFrame) (master : WordHead) (out : List Bool),
      execute PublicHigherNormalizeRows.tick t (fromRaw 7 raw7) =
        (.ready ⟨r,master,⟨[],original7⟩,⟨[],normalized7⟩,
          ⟨⟨raw7.reverse,[]⟩,⟨[],[true,true]⟩,⟨[],[true,true,false,false]⟩,⟨exponent7.reverse,[]⟩⟩⟩,out) ∧
      master.rest = [true,false,true,false] ∧ r.modulus = ⟨[],[true,true,true,false]⟩ := by
  obtain ⟨e,l,last,master,out,hExp,hL,hM,t,ht,hT⟩ :=
    raw_normalized ([1,2] : List (ZMod 7)) (3 : ZMod 7) (by decide) (by decide)
  have heBits : e.reverse = exponent7.reverse := by
    apply sameBits
    · rw [List.length_reverse,List.length_reverse,hL]
      decide
    · have h := PublicNonmonicPowerIngress.reverseExponent e.reverse 0
      rw [List.reverse_reverse,Nat.mul_zero,Nat.zero_add,hExp] at h
      rw [← h]
      rfl
  have heEq : e = exponent7 := by
    simpa only [List.reverse_reverse] using congrArg List.reverse heBits
  subst e
  have ht' : t ≤ 2861 := ht
  rw [packet7] at hT
  rw [inverseThree] at hM
  refine ⟨t,ht',l.frame 4 7 last [],master,out,hT,hM,?_⟩
  rw [PublicNonmonicNormalizedLower.liveModulus]
  rfl

/-- Read the emitted padded packet through the original reference
decoder: the three genuine words are 5, 3, 1, in that order. -/
theorem normalized_parse7 :
    readPadded (p := 7) normalized7 = some (2, C 5+C 3*X+X^2) := by
  have H := readPadded_padded ([5,3,1] : List (ZMod 7)) (Or.inr ⟨by decide,by decide⟩)
  have he : PublicFactorOutputCodec.ofDense ([5,3,1] : List (ZMod 7)) = C 5+C 3*X+X^2 := by
    ext j
    change ([5,3,1] : List (ZMod 7))[j]?.getD 0 = (C 5+C 3*X+X^2 : (ZMod 7)[X]).coeff j
    rw [coeff_add,coeff_add,coeff_C_mul_X,coeff_X_pow,coeff_C]
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp
        | succ j => simp
  rw [he] at H
  exact H

end PublicHigherNormalizeRowsKernelFixture
