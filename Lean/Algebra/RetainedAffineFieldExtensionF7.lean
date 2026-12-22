module

public import FactorizationAlgebra.RetainedAffineFieldExtension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-! A closed F7 fibre with residue degree two becomes two distinct
rational points over the quadratic field. This exact fixture is on
the actual monic chart (the one used by the affine-map theorem). -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.AffineFieldExtensionF7
open AffineFieldExtension

noncomputable section

local instance extensionF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "k" => ZMod 7

def radicand : k[X] := X^2-1

def constantModulus : k[X] := X^2-C 3

theorem modulus_monic : constantModulus.Monic := monic_X_pow_sub_C _ (by decide)

theorem modulus_irreducible : Irreducible constantModulus := by
  have hd : constantModulus.natDegree = 2 := natDegree_X_pow_sub_C _
  apply (modulus_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; decide)).2
  rw [roots_eq_zero_iff_not_isRoot modulus_monic.ne_zero]
  intro a ha
  have H : ∀ i : Fin 7, ((i.val : ℕ) : k)^2 ≠ 3 := by decide
  apply H ⟨a.val,ZMod.val_lt a⟩
  rw [ZMod.natCast_zmod_val]
  have h : a^2-(3:k) = 0 := by simpa [IsRoot,constantModulus] using ha
  exact sub_eq_zero.mp h

local instance extensionF49fact : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩

abbrev K49 := AdjoinRoot constantModulus

def e : k →+* K49 := AdjoinRoot.of constantModulus

def u : K49 := AdjoinRoot.root constantModulus

theorem degree_two : Module.finrank k K49 = 2 := by
  change Module.finrank k (k[X] ⧸ Ideal.span {constantModulus}) = 2
  rw [finrank_quotient_span_eq_natDegree]
  exact natDegree_X_pow_sub_C _

theorem radicand_at_two : radicand.eval (2:k) = 3 := by
  simp only [radicand,eval_sub,eval_pow,eval_X,eval_one]
  decide

theorem source_specialization : fibrePoly radicand 2 (2:k) = constantModulus := by
  rw [fibrePoly,radicand_at_two,constantModulus]

theorem square_u : u^2 = e 3 := by
  apply sub_eq_zero.mp
  have H := AdjoinRoot.eval₂_root constantModulus
  change (X^2-C (3:k) : k[X]).eval₂ e u = 0 at H
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
  exact H

theorem new_specialization : (radicand.map e).eval (e 2) = e 3 := by
  rw [eval_map]
  change (X^2-(1:k[X])).eval₂ e (e (2:k)) = _
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,← map_pow e,← map_one e,← map_sub e]
  exact congrArg e (by decide : (2:k)^2-1 = 3)

theorem positive_point : u^2 = (radicand.map e).eval (e 2) := square_u.trans new_specialization.symm

theorem negative_point : (-u)^2 = (radicand.map e).eval (e 2) := by
  rw [neg_sq,positive_point]

theorem points_distinct : u ≠ -u := by
  intro h
  have h₀ : u+u = 0 := (congrArg (u+·) h).trans (add_neg_cancel u)
  have ht : (2 : K49) ≠ 0 := by
    intro ht
    apply (by decide : (2:k) ≠ 0)
    apply e.injective
    exact ((map_natCast e 2).trans ht).trans e.map_zero.symm
  have hu : u = 0 := (mul_eq_zero.mp (by simpa [two_mul] using h₀ : (2:K49)*u = 0)).resolve_left ht
  have h₁ : e (3:k) = 0 := by rw [← square_u,hu,zero_pow (by decide)]
  exact (by decide : (3:k) ≠ 0) (e.injective (h₁.trans e.map_zero.symm))

theorem exact_factorization :
    fibrePoly (radicand.map e) 2 (e 2) = (X-C u)*(X-C (-u)) := by
  rw [fibrePoly,new_specialization,← square_u,map_pow,map_neg]
  ring

/-- The extension of the old maximal chart ideal is not prime.
Its exact factors are the distinct evaluation kernels at u and −u,
with both multiplicities one and no omitted place in this fibre. -/
theorem inert_fibre_splits :
    let I := rationalFibre radicand 2 (2:k)
    let Ia := rationalPoint (radicand.map e) 2 (e 2) u positive_point
    let Ib := rationalPoint (radicand.map e) 2 (e 2) (-u) negative_point
    I.IsMaximal ∧ Ia.IsMaximal ∧ Ib.IsMaximal ∧ Ia ≠ Ib ∧
      I.map (chartMap e radicand 2) = Ia*Ib ∧
      ¬ (I.map (chartMap e radicand 2)).IsPrime := by
  dsimp only
  let Ia := rationalPoint (radicand.map e) 2 (e 2) u positive_point
  let Ib := rationalPoint (radicand.map e) 2 (e 2) (-u) negative_point
  have hOld := rationalFibre_maximal radicand 2 (2:k) (source_specialization.symm ▸ modulus_irreducible)
  have ha : Ia.IsMaximal := rationalPoint_maximal _ _ _ _ positive_point
  have hb : Ib.IsMaximal := rationalPoint_maximal _ _ _ _ negative_point
  have hne : Ia ≠ Ib := rationalPoint_distinct _ _ _ _ _ positive_point negative_point points_distinct
  have hProd : (rationalFibre radicand 2 (2:k)).map (chartMap e radicand 2) = Ia*Ib :=
    (chartMap_rationalFibre e radicand 2 (2:k)).trans
      (rationalFibre_two _ _ _ _ _ positive_point negative_point points_distinct exact_factorization)
  refine ⟨hOld,ha,hb,hne,hProd,?_⟩
  rw [hProd]
  intro h
  rcases h.mul_le.mp (le_refl (Ia*Ib)) with hx | hx
  · exact hne (ha.eq_of_le hb.ne_top (hx.trans (Ideal.mul_le_inf.trans inf_le_right)))
  · exact hne (hb.eq_of_le ha.ne_top (hx.trans (Ideal.mul_le_inf.trans inf_le_left))).symm

end
end PrimeFieldFactorization.RiemannRoch.AffineFieldExtensionF7
