module

public import FactorizationAlgebra.RetainedNormRankOneCoefficients
public import FactorizationAlgebra.RetainedBranchNormOrder

/-! The converse marked-place transport. A fractional ideal element
attaining the true local cutoff gives a unit multiple of the
literal completed monomial basis. No density or orbit-size premise
is required. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K
local notation "κ" => algebraMap Kb L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

/-- The trace retraction verified on the actual finite fractional
ideal gives genuine stability of each global test, including zero. -/
theorem normRankOne_affine_stable (E₀ : V) (a s t : Lˣ)
    (hs : ∀ p : P, -E₀ (.inl p) ≤ ord (s : L) p)
    (ht : ∀ x : L, (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) →
      ∃ f : Ap, algebraMap Ap Kb f = Algebra.trace Kb L ((t : L)*x))
    (x : L) (hx : x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) :
    let y := n4SplitAct σ (a : L) (normRankOneCyclicCoeffs D a s t) x
    y = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord y p := by
  let R : P →₀ ℤ := -Finsupp.comapDomain Sum.inl E₀ Sum.inl_injective.injOn
  have hR (p : P) : R p = -E₀ (.inl p) := by simp [R]
  obtain ⟨z,hz,hval⟩ := (correctedAffineIdeal_fraction_iff R (s : L)).mp
    (Or.inr (by simpa only [hR] using hs))
  obtain ⟨f,hf⟩ := ht x hx
  dsimp only
  rw [normRankOne_cyclic_trace D a s t x,← hf,hval]
  have H := (correctedAffineIdeal_fraction_iff R
    (algebraMap B L (z * algebraMap Ap B f) / algebraMap Ap L (affineNegativeDenominator R))).mpr
      ⟨_,Ideal.mul_mem_right _ _ hz,rfl⟩
  rw [map_mul,← IsScalarTower.algebraMap_apply Ap B L,IsScalarTower.algebraMap_apply Ap Kb L] at H
  rw [div_eq_mul_inv,mul_right_comm] at H
  simpa only [hR,div_eq_mul_inv] using H

section Local

variable (t : K) [Fact (Irreducible (branchLocalEquation F (n+1) t))]

local notation "Lₜ" => BranchLocalField F (n+1) t
local notation "e" => branchCoverMap F (n+1) t
local notation "τ" => branchLocalDeck F (n+1) t D.zeta D.zeta_pow_eq_one
local notation "pb" => branchLocalPowerBasis F (n+1) t
local notation "ν" => Algebra.norm T
local notation "fₜ" => branchRatFuncMap t (coverRadicand F)

local instance : FiniteDimensional T Lₜ := Module.Finite.of_basis (branchLocalPowerBasis F (n+1) t)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normCRT_norm_order_div (x y : Lₜ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (ν (x/y)).order = (ν x).order - (ν y).order := by
  have hx' := (Algebra.norm_ne_zero_iff (R := T)).mpr hx
  have hy' := (Algebra.norm_ne_zero_iff (R := T)).mpr hy
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,HahnSeries.order_mul hx' (inv_ne_zero hy')]
  have H := HahnSeries.order_mul hy' (inv_ne_zero hy')
  rw [mul_inv_cancel₀ hy',HahnSeries.order_one] at H
  omega

/-- If the real global cyclic map preserves the genuine corrected
finite fractional ideal, its actual Hensel-normalized marked action
preserves the literal order-zero basis. The cutoff is precisely the
one dictated by the already proved local Hilbert–90 conjugator. -/
theorem normCRT_local_basis_of_affine (E₀ : V) (a : Lˣ) (c : J → L) (r : Lₜ) (z : Lₜˣ)
    (hs : F.Separable) (ht : F.IsRoot t) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hm : -E₀ (.inl (markedAffineCenter hs t ht)) = (ν (z : Lₜ)).order)
    (hconj : ∀ x : L, e (n4SplitAct σ (a : L) c x) =
      (z : Lₜ) * n4SplitAct τ r (fun j => e (c j)) (e x / (z : Lₜ)))
    (hAff : ∀ x : L, (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) →
      let y := n4SplitAct σ (a : L) c x
      y = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord y p)
    (j : J) : 0 ≤ (ν (n4SplitAct τ r (fun b => e (c b)) (pb j))).order := by
  classical
  let p₀ : P := markedAffineCenter (q := (n+1)) hs t ht
  let R : P →₀ ℤ := -Finsupp.comapDomain Sum.inl E₀ Sum.inl_injective.injOn
  have hR (p : P) : R p = -E₀ (.inl p) := by simp [R]
  obtain ⟨u,hu,hu0,hup⟩ := normSlope_affine_attains R p₀
  let x₀ : L := algebraMap B L u / algebraMap Ap L (affineNegativeDenominator R)
  let ρ := e x₀ / (z : Lₜ)
  have hρ0 : ρ ≠ 0 := div_ne_zero (((map_ne_zero e).mpr hu0)) z.ne_zero
  have hcompare (v : L) (hv : v ≠ 0) :
      (ν (e v / (z : Lₜ))).order = ord v p₀ - (ν (z : Lₜ)).order := by
    rw [normCRT_norm_order_div t (e v) (z : Lₜ) ((map_ne_zero e).mpr hv) z.ne_zero]
    have H := markedGluing_order_map hs t ht D (Units.mk0 v hv)
    change ord v p₀ = (ν (e v)).order at H
    rw [H]
  have hρ : (ν ρ).order = 0 := by
    unfold ρ
    rw [hcompare x₀ hu0]
    change ord x₀ p₀ = R p₀ at hup
    rw [hup,hR]
    exact sub_eq_zero.mpr hm
  let A := n4SplitAct τ r (fun j => e (c j))
  have htest (j : J) : 0 ≤ (ν (A (ρ * pb j))).order := by
    let x := x₀ * Y₀^j.val
    let b := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree j
    have H : x = algebraMap B L (u*b) / algebraMap Ap L (affineNegativeDenominator R) := by
      unfold x x₀
      rw [map_mul,affineMonomialBasis_value D.zeta (splitInfinity_primitive D) hq hs.squarefree j]
      change (algebraMap B L u / algebraMap Ap L (affineNegativeDenominator R)) * Y₀^j.val =
        (algebraMap B L u * Y₀^j.val) / algebraMap Ap L (affineNegativeDenominator R)
      ring
    have hx := (correctedAffineIdeal_fraction_iff R x).mpr ⟨_,Ideal.mul_mem_right _ _ hu,H⟩
    have hy := hAff x (by simpa only [hR] using hx)
    let y := n4SplitAct σ (a : L) c x
    have he : A (ρ * pb j) = e y / (z : Lₜ) := by
      have hh : e x / (z : Lₜ) = ρ * pb j := by
        unfold x ρ
        rw [map_mul,map_pow,branchCoverMap_y,branchLocalPowerBasis_apply]
        ring
      rw [← hh]
      apply (eq_div_iff z.ne_zero).mpr
      rw [mul_comm]
      exact (hconj x).symm
    rw [he]
    change y = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord y p at hy
    rcases hy with he | ho
    · simp [he]
    · by_cases hy0 : y = 0
      · simp [hy0]
      rw [hcompare y hy0,sub_nonneg,← hm]
      exact ho p₀
  have hpb : 0 ≤ (ν (pb j)).order := by
    apply (branchNorm_order_nonneg_iff F (n+1) t hs ht _).mpr
    intro k
    rw [Module.Basis.repr_self]
    by_cases h : k = j
    · subst k
      rw [Finsupp.single_eq_same]
      exact Subring.one_mem _
    · rw [Finsupp.single_eq_of_ne h]
      exact Subring.zero_mem _
  let w := pb j / ρ
  have hw : 0 ≤ (ν w).order := by
    unfold w
    rw [normCRT_norm_order_div t (pb j) ρ ((pb).ne_zero j) hρ0,hρ,sub_zero]
    exact hpb
  apply (branchNorm_order_nonneg_iff F (n+1) t hs ht _).mpr
  intro i
  have hf (k : J) := (branchNorm_order_nonneg_iff F (n+1) t hs ht _).mp hw k
  have he : pb j = ∑ k : J, ((pb).repr w k) • (ρ * pb k) := by
    conv_rhs => simp only [← mul_smul_comm,← Finset.mul_sum,Module.Basis.sum_repr]
    change _ = ρ * (pb j / ρ)
    field_simp [hρ0]
  change (((pb).repr (A (pb j))) i) ∈ branchNormRegular
  rw [he,map_sum,map_sum,sum_apply]
  apply Subring.sum_mem
  intro k _
  rw [map_smul,map_smul,smul_apply,smul_eq_mul]
  exact Subring.mul_mem _ (hf k) ((branchNorm_order_nonneg_iff F (n+1) t hs ht _).mp (htest k) i)

private theorem normCRT_mon_row_injective (j : J) : Function.Injective (fun s : J => n2MonomialRow s j) := by
  intro s t H
  apply Fin.ext
  have He := congrArg Fin.val H
  have hs := s.isLt
  have ht := t.isLt
  change (n2MonomialRow s j).val = (n2MonomialRow t j).val at He
  by_cases hsLe : s.val ≤ j.val <;> by_cases htLe : t.val ≤ j.val <;>
    simp only [n2MonomialRow,hsLe,htLe,dite_true,dite_false] at He <;> omega

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- True order-zero stability of the local basis forces the literal
wrapped coefficient to vanish modulo the actual simple radicand. -/
theorem normCRT_local_wrap_necessary (r : Lₜ) (c : J → L)
    (hs : F.Separable) (ht : F.IsRoot t)
    (hlocal : ∀ j : J, 0 ≤ (ν (n4SplitAct τ r (fun b => e (c b)) (pb j))).order)
    (s j : J) (hjs : j.val < s.val) :
    (branchNorm_weightColumn F (n+1) t D.zeta D.zeta_pow_eq_one r c s j).coeff 0 = 0 := by
  classical
  have ho : (fₜ).order = 1 := branchRadicand_order F t hs ht
  have hF : fₜ ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at ho; exact zero_ne_one ho
  have H := (branchNorm_order_nonneg_iff F (n+1) t hs ht _).mp (hlocal j) (n2MonomialRow s j)
  rw [n4SplitAct_apply,branchNorm_action_repr_exact F (n+1) t D.zeta D.zeta_pow_eq_one hF,
    map_sum,sum_apply,Finset.sum_eq_single s] at H
  · rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,
      ite_eq_right (not_le_of_gt hjs)] at H
    let w := branchNorm_weightColumn F (n+1) t D.zeta D.zeta_pow_eq_one r c s j
    change w.coeff 0 = 0
    rw [← div_mul_cancel₀ w hF,normRankOne_coeff _ _ H ((branchNormRegular_iff _).mpr (by rw [ho]; omega)),
      HahnSeries.coeff_eq_zero_of_lt_order (x := fₜ) (by rw [ho]; omega),mul_zero]
  · intro k _ hks
    rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_eq_of_ne]
    · simp
    · exact fun h => hks ((normCRT_mon_row_injective j h.symm))
  · simp

end Local
end
end PrimeFieldFactorization.RiemannRoch
