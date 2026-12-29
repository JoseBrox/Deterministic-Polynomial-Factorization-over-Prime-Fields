module

public import CslibFrontier.Algorithms.PolynomialArithmetic.FastHalfGCD
import all CslibFrontier.Algorithms.PolynomialArithmetic.FastHalfGCD

/-!
# One algebraic step of the pinned polynomial Half-GCD

This file exposes the literal equation of Frontier's existing
well-founded definition, not an implementation or a time bound.
The public `hgcd_spec` remains the degree and determinant contract.
-/

public section

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.HalfGCDSemantics

open Polynomial Cslib.Algorithms.PolynomialArithmetic

/-- Only the outer node is unfolded. The two possible child calls are
the original `hgcd` on their exact high parts. In particular the
quotient and remainder use the applied full pair, not the high parts. -/
theorem hgcd_pinned_node {p : ℕ} [Fact p.Prime] (A B : (ZMod p)[X]) :
    let d := A.natDegree
    let m := (d+1)/2
    hgcd A B =
      if _base : d≤1 ∨ B=0 ∨ B.natDegree<m then PolyMat2.one
      else
        let a₀ : (ZMod p)[X] := A / X^m
        let a₁ : (ZMod p)[X] := B / X^m
        let M := hgcd a₀ a₁
        let (b₀,b₁) := M.apply A B
        if b₁=0 ∨ b₁.natDegree<m then M
        else
          let q := b₀ / b₁
          let b₂ := b₀ % b₁
          let M₁ := (PolyMat2.euclidStep q).mul M
          if b₂=0 ∨ b₂.natDegree<m then M₁
          else if _guard : b₁.natDegree<m+(d-m+1)/2 then
            let l := 2*m-b₁.natDegree
            let c₀ : (ZMod p)[X] := b₁ / X^l
            let c₁ : (ZMod p)[X] := b₂ / X^l
            (hgcd c₀ c₁).mul M₁
          else M₁ := by
  dsimp only
  conv_lhs => unfold hgcd

/-- A base call returns the literal identity matrix. An inner constant
second component is not a terminal unit result for the full input. -/
theorem hgcd_pinned_base {p : ℕ} [Fact p.Prime] (A B : (ZMod p)[X])
    (base : A.natDegree≤1 ∨ B=0 ∨ B.natDegree<(A.natDegree+1)/2) :
    hgcd A B=PolyMat2.one := by
  rw [hgcd_pinned_node,dite_eq_left base]

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.HalfGCDSemantics
