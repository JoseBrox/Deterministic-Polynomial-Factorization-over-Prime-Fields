import FactorizationAlgebra.PublicHigherLeadingInverse

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingInverse hiding tick

namespace PublicHigherLeadingInverseKernelFixture

private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def exponent7 : List Bool := [false,true,false,true]
private def held7 : Held :=
  ⟨⟨⟨⟨raw7.reverse,[]⟩,⟨[],[true,true]⟩,⟨[],[]⟩⟩,
      ⟨[],packet [true,false,false,false]++packet [false,true,false,false]++packet [true,true,false,false]⟩⟩,
    ⟨[],exponent7.reverse⟩⟩

set_option maxRecDepth 8192 in
/-- Actual 1+2X+3X² over F7, including its original captured b=3,
boots the old arithmetic bank and literal power exponent 5. -/
theorem ready7 :
    execute PublicHigherLeadingInverse.tick 201 (fromRaw 7 raw7) =
      (.powering held7
        (.scan (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] [])
          ⟨[],[true,true,false,false]⟩ ⟨[],exponent7⟩),[]) := rfl

/-- Actual same-clock continuation from the raw F7 higher input computes
the inverse of its captured leading coefficient, namely 5. -/
theorem inverse7 :
    ∃ t ≤ 1916, ∃ r out,
      execute PublicHigherLeadingInverse.tick t (fromRaw 7 raw7) =
        (.powering held7 (.done r ⟨[],[true,true,false,false]⟩ ⟨exponent7.reverse,[]⟩),out) ∧
      (selectRoles r.roles r.tapes).t0.rest = [true,false,true,false] := by
  obtain ⟨r,out,hr,hV,k,hk,E⟩ :=
    ResultReissue.square_and_multiply .abc 4 7 3 [] [] [] [] [] [] [] exponent7
      (by decide) (by decide) (by decide)
  have hc : k ≤ 1715 := hk
  refine ⟨201+k,by omega,r,out,?_,?_⟩
  · rw [execute_add,ready7]
    change (let z := execute PublicHigherLeadingInverse.tick k (.powering held7 (.scan (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] []) ⟨[],canonicalBits 4 3⟩ ⟨[],exponent7⟩)); (z.1,[]++z.2)) = _
    rw [liftPower,E]
    rfl
  · exact sameBits hr hV

set_option maxRecDepth 8192 in
/-- The higher monic F2 route uses its real captured 1 and exponent
zero, while the older genuine monic-linear output still bypasses this
higher-only controller. -/
theorem monic2 :
    execute PublicHigherLeadingInverse.tick 131 (fromRaw 2 [true,false,true]) =
      (.powering ⟨⟨⟨⟨[true,false,true],[]⟩,⟨[],[true,true]⟩,⟨[],[]⟩⟩,
        ⟨[],packet [true,false]++packet [false,false]++packet [true,false]⟩⟩,⟨[],[false,false]⟩⟩
        (.scan (cycleFrameAt .abc 2 1 0 2 [] [] [] [] [] []) ⟨[],[true,false]⟩
          ⟨[],[false,false]⟩),[]) ∧
    execute PublicHigherLeadingInverse.tick 150 (fromRaw 2 [true,true]) =
      (let z := execute PublicHigherLeadingCapture.tick 150 (PublicHigherLeadingCapture.fromRaw 2 [true,true]);
        (State.input z.1,z.2)) := ⟨rfl,rfl⟩

end PublicHigherLeadingInverseKernelFixture
