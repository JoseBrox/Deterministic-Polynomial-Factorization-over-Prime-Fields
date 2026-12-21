import FactorizationAlgebra.PublicNonmonicNormalizedLower

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicNormalizedLower hiding tick
open PrimeFieldFactorization

namespace PublicNonmonicNormalizedLowerKernelFixture

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def raw7 : List Bool := [true,true,false,false,true,false]
private def exponent7 : List Bool := [false,true,false,true]

set_option maxRecDepth 8192 in
/-- Replay the physical low-word overwrite on an occupied old exponent
lane with an actual next word and unread extra suffix. -/
theorem literal_load :
    execute loadTick 11
      ⟨.copying,⟨[],packet [true,true,false,false]++packet [false,true,false,false]++[.data true]⟩,
        ⟨[],[true,false,true,false]⟩⟩ =
      (⟨.ready,⟨[],packet [true,true,false,false]++packet [false,true,false,false]++[.data true]⟩,
        ⟨[],[true,true,false,false]⟩⟩,[]) := rfl

/-- Instantiation on the real raw input 2X+3. This kernel trace uses the
actual inverse and a second closed multiplier after a charged loan.
Its exact final lower word is 5, while the original leading word and
modulus are still live, the packed source is restored, and output blank. -/
theorem normalized7 :
    ∃ t ≤ 2163, ∃ r out,
      execute PublicNonmonicNormalizedLower.tick t (fromRaw 7 raw7) =
        (.multiplying (.done r ⟨[],[true,true,false,false]⟩)
          ⟨⟨⟨⟨raw7.reverse,[]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,
            ⟨[],[false,true,false,false]⟩,⟨exponent7.reverse,[]⟩⟩,
            ⟨[],packet [true,true,false,false]++packet [false,true,false,false]⟩⟩,out) ∧
      (selectRoles r.roles r.tapes).t0.rest = [true,false,true,false] ∧
      r.modulus = ⟨[],[true,true,true,false]⟩ := by
  obtain ⟨e,l,out,he,hL,t,ht,hRun⟩ := raw_normalized
    (3 : ZMod 7) (2 : ZMod 7) (by decide) (by decide)
  have heBits : e.reverse = exponent7.reverse := by
    apply sameBits
    · rw [List.length_reverse,List.length_reverse,hL]
      decide
    · have h := PublicNonmonicPowerIngress.reverseExponent e.reverse 0
      rw [List.reverse_reverse,Nat.mul_zero,Nat.zero_add,he] at h
      rw [← h]
      rfl
  have heEq : e = exponent7 := by
    simpa only [List.reverse_reverse] using congrArg List.reverse heBits
  subst e
  have ht' : t ≤ 2163 := ht
  let r := l.frame 4 7 5 []
  have hv : ((3 : ZMod 7)*(2 : ZMod 7)⁻¹).val = 5 := by
    have hu : (2 : ZMod 7) ≠ 0 := by decide
    have hh : (2 : ZMod 7)*4 = 1 := by decide
    have h4 : (2 : ZMod 7)⁻¹ = 4 := by
      calc
        _ = (2 : ZMod 7)⁻¹*(2*4) := by rw [hh,mul_one]
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
    rw [h4]
    decide
  rw [hv] at hRun
  refine ⟨t,ht',r,out,hRun,?_,?_⟩
  · rw [show r = l.frame 4 7 5 [] from rfl,liveWord]
    rfl
  · rw [show r = l.frame 4 7 5 [] from rfl,liveModulus]
    rfl

end PublicNonmonicNormalizedLowerKernelFixture
