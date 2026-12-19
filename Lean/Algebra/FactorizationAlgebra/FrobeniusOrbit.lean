module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrimeFieldFactorization

/-- Over a finite field, the class of X in the irreducible quotient has
the original polynomial as its Frobenius orbit polynomial. -/
theorem map_eq_frobenius_orbit {K : Type*} [Field K] [Fintype K]
    (f : K[X]) (hm : f.Monic) (hi : Irreducible f) :
    f.map (AdjoinRoot.of f) =
      ∏ i : Fin f.natDegree,
        (X - C ((AdjoinRoot.root f) ^ (Fintype.card K ^ (i : ℕ)))) := by
  classical
  let L := AdjoinRoot f
  let : Fact (Irreducible f) := ⟨hi⟩
  let : Module.Finite K L := hm.finite_adjoinRoot
  let : Finite L := Finite.of_injective _ (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun.injective
  have hd : Module.finrank K L = f.natDegree := finrank_quotient_span_eq_natDegree
  rw [← hd]
  let g (i : Fin (Module.finrank K L)) : L →ₐ[K] L :=
    FiniteField.frobeniusAlgHom K L ^ (i : ℕ)
  let a (i : Fin (Module.finrank K L)) : L := g i (AdjoinRoot.root f)
  have ha : Function.Injective a := by
    intro i j hij
    exact (FiniteField.bijective_frobeniusAlgHom_pow K L).1 (AdjoinRoot.algHom_ext hij)
  have ha_pow (i : Fin (Module.finrank K L)) :
      a i = (AdjoinRoot.root f) ^ (Fintype.card K ^ (i : ℕ)) := by
    simp only [a, g, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  simp_rw [← ha_pow]
  let e : Fin (Module.finrank K L) ↪ L := ⟨a, ha⟩
  let S : Finset L := Finset.univ.map e
  have hroot (x : L) (hx : x ∈ S) : x ∈ (f.map (AdjoinRoot.of f)).roots := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    apply (Polynomial.mem_roots (hm.map (AdjoinRoot.of f)).ne_zero).2
    change IsRoot (f.map (AdjoinRoot.of f)) (g i (AdjoinRoot.root f))
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← AdjoinRoot.algebraMap_eq,
      ← Polynomial.aeval_def]
    exact AdjoinRoot.aeval_algHom_eq_zero f (g i)
  have hle : S.val ≤ (f.map (AdjoinRoot.of f)).roots :=
    (Multiset.le_iff_subset S.nodup).2 fun x hx => hroot x hx
  have hdvd : (∏ x ∈ S, (X - C x : L[X])) ∣ f.map (AdjoinRoot.of f) :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots (hm.map (AdjoinRoot.of f)).ne_zero S.val).2 hle
  have hmon (x : L) : (X - C x : L[X]).Monic := monic_X_sub_C x
  have hdeg : (∏ x ∈ S, (X - C x : L[X])).natDegree = f.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic (h := fun x _ => hmon x)]
    simp [S, hd]
  calc
    f.map (AdjoinRoot.of f) = ∏ x ∈ S, (X - C x : L[X]) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_prod_of_monic _ _ (fun x _ => hmon x))
        (hm.map (AdjoinRoot.of f)) hdvd (by
          rw [hdeg]
          exact Polynomial.natDegree_map_le)
    _ = ∏ i : Fin (Module.finrank K L), (X - C (a i) : L[X]) := by
      exact Finset.prod_map Finset.univ e (fun x => X - C x)

/-- Specialization of the orbit product in the quotient by an equal-degree block.
The divisibility witness need not be known to the algorithm. -/
theorem orbit_specializes {p : ℕ} [Fact p.Prime] (h f : (ZMod p)[X])
    (hdiv : f ∣ h) (hm : f.Monic) (hi : Irreducible f) :
    Polynomial.map (AdjoinRoot.algHomOfDvd (ZMod p) h f hdiv).toRingHom
      (∏ i : Fin f.natDegree, (X - C ((AdjoinRoot.root h) ^ (p ^ (i : ℕ))))) =
      f.map (AdjoinRoot.of f) := by
  classical
  rw [map_eq_frobenius_orbit f hm hi]
  simp [ZMod.card, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, AdjoinRoot.algHomOfDvd_root]

end PrimeFieldFactorization

