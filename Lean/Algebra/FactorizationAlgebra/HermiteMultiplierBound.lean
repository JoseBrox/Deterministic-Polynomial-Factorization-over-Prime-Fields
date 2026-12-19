module

public import FactorizationAlgebra.HermiteInfinityMeet
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

open scoped BigOperators Polynomial Matrix
open Polynomial Matrix

namespace PrimeFieldFactorization.RiemannRoch

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Column-degree bounds add in the Leibniz formula, with or without
cancellation. No claim that leading terms survive is needed. -/
theorem det_natDegree_le_sum_columns (B : Matrix I I K[X]) (d : I → ℕ)
    (hd : ∀ i j, (B i j).natDegree ≤ d j) :
    B.det.natDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro e he
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro σ _
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt _ he
  have hp : (∏ j, B (σ j) j).natDegree ≤ ∑ j, d j :=
    (natDegree_prod_le Finset.univ _).trans (Finset.sum_le_sum (fun j _ => hd _ j))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hp
  · simpa only [h, Units.neg_smul, one_smul, natDegree_neg] using hp

/-- Adjugate identity with the original numerator on the right. Written
as a replaced column so all unchanged column bounds remain visible. -/
theorem det_mul_multiplier (B : Matrix I I K[X]) (p n : I → K[X])
    (h : B *ᵥ p = n) (i : I) :
    B.det * p i = (B.updateCol i n).det := by
  have hvec : B.cramer n = B.det • p := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hvec i).symm

/-- An exactly zero cleared numerator cannot hide nonzero multipliers. -/
theorem multiplier_eq_zero_of_zero_numerator
    (B : Matrix I I K[X]) (hdet : B.det ≠ 0) (p : I → K[X])
    (h : B *ᵥ p = 0) : p = 0 := by
  funext i
  have hm := det_mul_multiplier B p 0 h i
  have hzero : (B.updateCol i 0).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    simp
  exact (mul_eq_zero.mp (hm.trans hzero)).resolve_left hdet

/-- The guarded degree inequality is stronger than a saturated subtraction:
if the bound is below deg(det B), the multiplier is forced to zero. -/
theorem multiplier_natDegree_add_det_le
    (B : Matrix I I K[X]) (d : I → ℕ) (L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ d j)
    (hdet : B.det ≠ 0) (p n : I → K[X])
    (h : B *ᵥ p = n) (hn : ∀ r, (n r).natDegree ≤ L)
    (i : I) (hi : p i ≠ 0) :
    (p i).natDegree + B.det.natDegree ≤ L + ∑ j ∈ Finset.univ.erase i, d j := by
  have hm := det_natDegree_le_sum_columns (B.updateCol i n)
    (fun j => if j = i then L else d j) (by
      intro r j
      by_cases hj : j = i
      · subst j
        simpa [Matrix.updateCol_apply] using hn r
      · simpa [Matrix.updateCol_apply, hj] using hd r j)
  have he : (∑ j, if j = i then L else d j) = L + ∑ j ∈ Finset.univ.erase i, d j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hs : (∑ j ∈ Finset.univ.erase i, if j = i then L else d j) =
        ∑ j ∈ Finset.univ.erase i, d j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hs]
    simp [add_comm]
  rw [← det_mul_multiplier B p n h i, natDegree_mul hdet hi, he, add_comm B.det.natDegree] at hm
  exact hm

/-- The uniform manuscript expression uses q−1 surviving columns. -/
theorem multiplier_uniform_natDegree_add_det_le
    (B : Matrix I I K[X]) (D L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ D)
    (hdet : B.det ≠ 0) (p n : I → K[X])
    (h : B *ᵥ p = n) (hn : ∀ r, (n r).natDegree ≤ L)
    (i : I) (hi : p i ≠ 0) :
    (p i).natDegree + B.det.natDegree ≤ L + (Fintype.card I - 1) * D := by
  refine (multiplier_natDegree_add_det_le B (fun _ => D) L hd hdet p n h hn i hi).trans ?_
  simp

/-- Literal subtraction form of the manuscript's uniform bound, for
nonzero multipliers. The additive form also certifies forced zero. -/
theorem multiplier_uniform_natDegree_le
    (B : Matrix I I K[X]) (D L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ D)
    (hdet : B.det ≠ 0) (p n : I → K[X])
    (h : B *ᵥ p = n) (hn : ∀ r, (n r).natDegree ≤ L)
    (i : I) (hi : p i ≠ 0) :
    (p i).natDegree ≤ L + (Fintype.card I - 1) * D - B.det.natDegree := by
  have hm := multiplier_uniform_natDegree_add_det_le B D L hd hdet p n h hn i hi
  omega

/-- One plus the signed upper bound, clipped at zero. In particular
if det has degree larger than the Cramer bound, width is zero, not one. -/
noncomputable def hermiteMultiplierWidth
    (B : Matrix I I K[X]) (d : I → ℕ) (L : ℕ) (i : I) : ℕ :=
  (L + ∑ j ∈ Finset.univ.erase i, d j) + 1 - B.det.natDegree

theorem multiplier_coeff_eq_zero_of_width
    (B : Matrix I I K[X]) (d : I → ℕ) (L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ d j)
    (hdet : B.det ≠ 0) (p n : I → K[X])
    (h : B *ᵥ p = n) (hn : ∀ r, (n r).natDegree ≤ L)
    (i : I) (e : ℕ) (he : hermiteMultiplierWidth B d L i ≤ e) :
    (p i).coeff e = 0 := by
  by_cases hi : p i = 0
  · simp [hi]
  · have hm := multiplier_natDegree_add_det_le B d L hd hdet p n h hn i hi
    apply coeff_eq_zero_of_natDegree_lt
    unfold hermiteMultiplierWidth at he
    omega

/-- Drop-in `hbound` for `meets_existence_iff`. The finite chart
supplies actual polynomial multipliers and the numerator-pole theorem
bounds the actual common-denominator numerator B*p of any section. -/
theorem hermiteMeet_hbound_of_numerator_pole
    {F P J : Type*} [Field F] [Algebra K F]
    (x : F) (basis : I → F) (B : Matrix I I K[X]) (d : I → ℕ) (L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ d j) (hdet : B.det ≠ 0)
    (finiteVal : P → F → ℤ) (finiteReq : P → ℤ)
    (inftyVal : J → F → ℤ) (inftyReq : J → ℤ)
    (finiteChart : ∀ g : F, g ≠ 0 → (∀ P, finiteReq P ≤ finiteVal P g) →
      ∃ p : I → K[X], g = hermiteEval x basis p)
    (numeratorPole : ∀ (g : F) (p : I → K[X]), g ≠ 0 →
      g = hermiteEval x basis p → (∀ j, inftyReq j ≤ inftyVal j g) →
      ∀ r, ((B *ᵥ p) r).natDegree ≤ L) :
    ∀ g : F, g ≠ 0 → (∀ P, finiteReq P ≤ finiteVal P g) →
      (∀ j, inftyReq j ≤ inftyVal j g) →
      ∃ p : I → K[X], g = hermiteEval x basis p ∧
        ∀ i e, hermiteMultiplierWidth B d L i ≤ e → (p i).coeff e = 0 := by
  intro g hne hfin hinf
  obtain ⟨p,hp⟩ := finiteChart g hne hfin
  exact ⟨p, hp, fun i e he => multiplier_coeff_eq_zero_of_width B d L hd hdet p
    (B *ᵥ p) rfl (numeratorPole g p hne hp hinf) i e he⟩

/-- The prior meet theorem now takes a numerator pole bound rather than
assuming a bound on the hidden multiplier coordinates. -/
theorem hermite_pole_certified_meets_existence_iff
    {F P J : Type*} [Field F] [Algebra K F]
    (x : F) (basis : I → F) (B : Matrix I I K[X]) (d : I → ℕ) (L : ℕ)
    (hd : ∀ r j, (B r j).natDegree ≤ d j) (hdet : B.det ≠ 0)
    (hfree : ∀ p : I → K[X], hermiteEval x basis p = 0 → p = 0)
    (finiteVal : P → F → ℤ) (finiteReq : P → ℤ)
    (hfinite : ∀ p : I → K[X], hermiteEval x basis p ≠ 0 →
      ∀ P, finiteReq P ≤ finiteVal P (hermiteEval x basis p))
    (inftyVal : J → F → ℤ) (inftyReq : J → ℤ) (shift order : J → ℕ)
    (horder : ∀ j, (order j : ℤ) = inftyReq j + shift j)
    (S : J → (CoeffIndex (hermiteMultiplierWidth B d L) → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex (hermiteMultiplierWidth B d L) → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (hS : ∀ u j, sectionValue x basis (hermiteMultiplierWidth B d L) u ≠ 0 →
      S j u ≠ 0 ∧ ((S j u).order.toNat : ℤ) =
        inftyVal j (sectionValue x basis (hermiteMultiplierWidth B d L) u) + shift j)
    (finiteChart : ∀ g : F, g ≠ 0 → (∀ P, finiteReq P ≤ finiteVal P g) →
      ∃ p : I → K[X], g = hermiteEval x basis p)
    (numeratorPole : ∀ (g : F) (p : I → K[X]), g ≠ 0 →
      g = hermiteEval x basis p → (∀ j, inftyReq j ≤ inftyVal j g) →
      ∀ r, ((B *ᵥ p) r).natDegree ≤ L) :
    (∃ u : CoeffIndex (hermiteMultiplierWidth B d L) → K,
      u ≠ 0 ∧ ∀ r, jetMatrix (hermiteMultiplierWidth B d L) order jet u r = 0) ↔
      ∃ g : F, g ≠ 0 ∧ (∀ P, finiteReq P ≤ finiteVal P g) ∧
        (∀ j, inftyReq j ≤ inftyVal j g) :=
  meets_existence_iff x basis (hermiteMultiplierWidth B d L) hfree
    finiteVal finiteReq hfinite inftyVal inftyReq shift order horder S jet hauth hS
    (hermiteMeet_hbound_of_numerator_pole x basis B d L hd hdet
      finiteVal finiteReq inftyVal inftyReq finiteChart numeratorPole)

end PrimeFieldFactorization.RiemannRoch
