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

/-- The reached tiny positive left child needs one Euclidean quotient.
Its quotient is already the quotient of the original full pair, so an
ordinary parent div/rem can supply both the child matrix and its application. -/
theorem hgcd_pinned_tiny_left_child {p : ℕ} [Fact p.Prime] (A B : (ZMod p)[X])
    (e : ℕ) (hA : A.natDegree = e+1) (hB : B.natDegree = e)
    (tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2) :
    let m := e/2+1
    let U := A / X^m
    let V := B / X^m
    A / B = U / V ∧ hgcd U V = PolyMat2.euclidStep (A / B) ∧
      (hgcd U V).apply A B = (B,A % B) := by
  intro m U V
  let d := e-m
  have ht : d=1 ∨ d=2 := tiny
  have dp : 0<d := by rcases ht with H | H <;> omega
  have hm : 0<m := by
    change 0<e/2+1
    omega
  have he : m≤e := by
    have H : 0<e-m := dp
    omega
  have span : d+m=e := Nat.sub_add_cancel he
  have highDegree (P : (ZMod p)[X]) (j : ℕ) :
      (P / X^j).natDegree=P.natDegree-j := by
    rw [← divByMonic_eq_div P (monic_X_pow j),
      natDegree_divByMonic P (monic_X_pow j), natDegree_X_pow]
  have du : U.natDegree=d+1 := by
    change (A / X^m).natDegree=d+1
    rw [highDegree,hA]
    omega
  have dv : V.natDegree=d := by
    change (B / X^m).natDegree=e-m
    rw [highDegree,hB]
  have vn : V≠0 := by
    intro H
    rw [H,natDegree_zero] at dv
    omega
  have dq : (U / V).natDegree≤1 := by
    rw [Polynomial.div_def]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_divByMonic U (monic_mul_leadingCoeff_inv vn),
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr vn)),du,dv]; omega
  have rv : (U % V).natDegree<d := by
    rw [← dv]
    exact Polynomial.natDegree_mod_lt U (by omega)
  let R : (ZMod p)[X] := (U % V)*X^m + (A % X^m - (U / V)*(B % X^m))
  have smallLo (P : (ZMod p)[X]) : (P % X^m).natDegree<m := by
    have H : (X^m : (ZMod p)[X]).natDegree≠0 := by
      simpa only [natDegree_X_pow] using hm.ne'
    simpa only [natDegree_X_pow] using Polynomial.natDegree_mod_lt P H
  have hi : ((U % V)*X^m).natDegree<e := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    omega
  have lo : (A % X^m - (U / V)*(B % X^m)).natDegree≤m := by
    have H : ((U / V)*(B % X^m)).natDegree≤(U / V).natDegree+(B % X^m).natDegree :=
      natDegree_mul_le
    have HB := smallLo B
    exact (natDegree_sub_le _ _).trans (max_le (smallLo A).le (by omega))
  have rSmall : R.natDegree<B.natDegree := by
    change ((U % V)*X^m + (A % X^m - (U / V)*(B % X^m))).natDegree<B.natDegree
    rw [hB]
    exact (natDegree_add_le _ _).trans_lt (max_lt hi (by omega))
  have aSplit : U*X^m+A % X^m=A := EuclideanDomain.div_add_mod' _ _
  have bSplit : V*X^m+B % X^m=B := EuclideanDomain.div_add_mod' _ _
  have split : (U / V)*B+R=A := by
    calc
      _ = (U / V)*(V*X^m+B % X^m)+R :=
        congrArg (fun T => (U / V)*T+R) bSplit.symm
      _ = ((U / V)*V+U % V)*X^m+A % X^m := by dsimp only [R]; ring
      _ = A := by rw [EuclideanDomain.div_add_mod',aSplit]
  have quotient : A / B=U / V := by
    calc
      A / B = (((U / V)*B+R) / B) := congrArg (fun T => T / B) split.symm
      _ = U / V := Polynomial.mul_add_div_of_degree_lt (Polynomial.degree_lt_degree rSmall)
  have cut : (U.natDegree+1)/2=d := by
    rw [du]
    rcases ht with H | H <;> omega
  have base : hgcd (U / X^d) (V / X^d)=PolyMat2.one := by
    refine hgcd_pinned_base _ _ (Or.inl ?_)
    rw [highDegree,du]
    omega
  have enter : ¬ (U.natDegree≤1 ∨ V=0 ∨ V.natDegree<d) := by
    rintro (H | H | H)
    · omega
    · exact vn H
    · omega
  have keep : ¬ (V=0 ∨ V.natDegree<d) := by
    rintro (H | H)
    · exact vn H
    · omega
  have stop : U % V=0 ∨ (U % V).natDegree<d := Or.inr rv
  have child : hgcd U V=PolyMat2.euclidStep (U / V) := by
    rw [hgcd_pinned_node]
    dsimp only
    rw [cut,dite_eq_right enter,base,PolyMat2.apply_one]
    simp only [ite_eq_right keep,ite_eq_left stop,PolyMat2.mul,PolyMat2.one,mul_zero,
      mul_one,zero_add,add_zero]
  have same : hgcd U V=PolyMat2.euclidStep (A / B) :=
    child.trans (congrArg (fun q : (ZMod p)[X] => PolyMat2.euclidStep q) quotient.symm)
  exact ⟨quotient,same,by rw [same,PolyMat2.apply_euclidStep]⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.HalfGCDSemantics
