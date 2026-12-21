module

public import FactorizationAlgebra.RetainedNormCRTLocal
public import FactorizationAlgebra.RetainedBranchNormOrder

/-! At a simple cubic mark, a norm-one quotient with monomial
constant residue one gives the prescribed Hilbert–90 sum and
has a conjugator of actual local norm order zero. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {t : K}
variable [Fact (Irreducible (branchLocalEquation F (2+1) t))]
local notation "B" => LaurentSeries K
local notation "L" => BranchLocalField F (2+1) t
local notation "J" => Fin (2+1)
local notation "κ" => algebraMap B L
local notation "rad" => branchRatFuncMap t (coverRadicand F)
local notation "Y" => AdjoinRoot.root (branchLocalEquation F (2+1) t)
local notation "pb" => branchLocalPowerBasis F (2+1) t
local notation "cv" => Module.Basis.repr (branchLocalPowerBasis F (2+1) t)
local instance cubicUnitConjugatorFinite : FiniteDimensional B L := Module.Finite.of_basis pb

def cubicLocalRegular (x : L) : Prop := ∀ j : J, cv x j ∈ branchNormRegular

def cubicLocalResidue (x : L) : K := (cv x 0).coeff 0

theorem cubicLocalCoeff_monomial (u : B) (i j : J) :
    cv (κ u * Y^i.val) j = if i=j then u else 0 := by
  rw [← branchLocalPowerBasis_apply F (2+1) t i,← Algebra.smul_def,map_smul,
    Module.Basis.repr_self,smul_apply,Finsupp.single_apply,smul_eq_mul]
  by_cases h : i=j <;> simp [h,eq_comm]

theorem cubicLocalRegular_add {x y : L} (hx : cubicLocalRegular x) (hy : cubicLocalRegular y) :
    cubicLocalRegular (x+y) := by
  intro i
  rw [map_add,add_apply]
  exact Subring.add_mem _ (hx i) (hy i)

theorem cubicLocalResidue_add (x y : L) :
    cubicLocalResidue (x+y) = cubicLocalResidue x + cubicLocalResidue y := by
  rw [cubicLocalResidue,cubicLocalResidue,cubicLocalResidue,map_add,add_apply,HahnSeries.coeff_add]

theorem cubicLocalRegular_monomial (u : B) (i : J) (hu : u ∈ branchNormRegular) :
    cubicLocalRegular (κ u * Y^i.val) := by
  intro j
  rw [cubicLocalCoeff_monomial]
  split
  · exact hu
  · exact Subring.zero_mem _

theorem cubicLocalResidue_monomial (u : B) (i : J) :
    cubicLocalResidue (κ u * Y^i.val) = if i = 0 then u.coeff 0 else 0 := by
  unfold cubicLocalResidue
  rw [cubicLocalCoeff_monomial]
  split <;> simp

theorem cubicLocalRegular_one : cubicLocalRegular (1 : L) := by
  simpa only [Fin.val_zero,pow_zero,map_one,mul_one] using
    cubicLocalRegular_monomial (F := F) (t := t) (1 : B) (0 : J) (Subring.one_mem _)

theorem cubicLocalResidue_one : cubicLocalResidue (1 : L) = 1 := by
  simpa using
    cubicLocalResidue_monomial (F := F) (t := t) (1 : B) (0 : J)

theorem cubicLocalRegular_mul (hs : F.Separable) (ht : F.IsRoot t)
    {x y : L} (hx : cubicLocalRegular x) (hy : cubicLocalRegular y) :
    cubicLocalRegular (x*y) := by
  by_cases hx0 : x = 0
  · simp [cubicLocalRegular,hx0,branchNormRegular]
  by_cases hy0 : y = 0
  · simp [cubicLocalRegular,hy0,branchNormRegular]
  apply (branchNorm_order_nonneg_iff F (2+1) t hs ht _).mp
  rw [map_mul,HahnSeries.order_mul (Algebra.norm_ne_zero_iff.mpr hx0) (Algebra.norm_ne_zero_iff.mpr hy0)]
  exact add_nonneg ((branchNorm_order_nonneg_iff F (2+1) t hs ht _).mpr hx)
    ((branchNorm_order_nonneg_iff F (2+1) t hs ht _).mpr hy)

set_option maxHeartbeats 650000 in
theorem cubicLocalResidue_mul (hs : F.Separable) (ht : F.IsRoot t)
    {x y : L} (hx : cubicLocalRegular x) (hy : cubicLocalRegular y) :
    cubicLocalResidue (x*y) = cubicLocalResidue x * cubicLocalResidue y := by
  let A (j : J) := Algebra.leftMulMatrix pb x 0 j
  have H (j : J) : A j = cv x (0-j) * (if j ≤ 0 then 1 else rad) :=
    branchNorm_mulMatrix F (2+1) t x 0 j
  have hRad : rad ∈ branchNormRegular :=
    (branchNormRegular_iff _).mpr (by rw [branchRadicand_order F t hs ht]; decide)
  have hR0 : (rad).coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [branchRadicand_order F t hs ht]; decide)
  have hA (j : J) : A j ∈ branchNormRegular := by
    rw [H]
    apply Subring.mul_mem _ (hx _)
    split
    · exact Subring.one_mem _
    · exact hRad
  have hTerms : cv (x*y) 0 = ∑ j : J, cv y j * A j := by
    conv_lhs => rw [← (pb).sum_repr y]
    rw [Finset.mul_sum,map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm,map_smul,smul_apply,smul_eq_mul]
    rw [show A j = cv (x * (pb j)) 0 from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _]
  unfold cubicLocalResidue
  rw [hTerms,HahnSeries.coeff_sum,Finset.sum_eq_single 0]
  · rw [normRankOne_coeff _ _ (hy 0) (hA 0),H]
    simp only [sub_zero,le_refl,ite_true,mul_one]
    exact mul_comm _ _
  · intro j _ hj
    rw [normRankOne_coeff _ _ (hy j) (hA j),H,ite_eq_right (not_le_of_gt (pos_iff_ne_zero.mpr hj)),
      normRankOne_coeff _ _ (hx _) hRad,hR0,mul_zero,mul_zero]
  · simp

variable (ζ : K) (hz : ζ^(2+1) = 1)
local notation "τ" => branchLocalDeck F (2+1) t ζ hz

theorem cubicLocalDeck_coeff (x : L) (i : J) :
    cv (τ x) i = cv x i * (infinityConst ζ)^i.val := by
  conv_lhs => rw [← (pb).sum_repr x]
  rw [map_sum,map_sum,sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Algebra.smul_def,map_mul,AlgEquiv.commutes,branchLocalPowerBasis_apply F (2+1) t i,
      map_pow,branchLocalDeck_y,mul_pow,← map_pow,← mul_assoc,← map_mul]
    rw [cubicLocalCoeff_monomial,ite_eq_left rfl]
  · intro j _ hj
    rw [Algebra.smul_def,map_mul,AlgEquiv.commutes,branchLocalPowerBasis_apply F (2+1) t j,
      map_pow,branchLocalDeck_y,mul_pow,← map_pow,← mul_assoc,← map_mul]
    rw [cubicLocalCoeff_monomial,ite_eq_right hj]
  · simp

theorem cubicLocalDeck_regular {x : L} (hx : cubicLocalRegular x) :
    cubicLocalRegular (τ x) := by
  intro i
  rw [cubicLocalDeck_coeff]
  apply Subring.mul_mem _ (hx i)
  apply Subring.pow_mem
  exact ⟨PowerSeries.C ζ,rfl⟩

theorem cubicLocalDeck_residue (x : L) :
    cubicLocalResidue (τ x) = cubicLocalResidue x := by
  simp only [cubicLocalResidue,cubicLocalDeck_coeff,Fin.val_zero,pow_zero,mul_one]

variable (hp : IsPrimitiveRoot ζ (2+1))
local notation "τ₀" => branchLocalDeck F (2+1) t ζ hp.pow_eq_one

private theorem cubicLocal_norm_product [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
    (x : L) : κ (Algebra.norm B x) = x * τ₀ x * τ₀ (τ₀ x) := by
  let _ : IsGalois B L := branchLocal_galois F (2+1) t ζ hp
  have hg := markedGluing_localGenerator F 2 t ζ hp
  have hc : Nat.card (L ≃ₐ[B] L) = 2+1 :=
    (IsGalois.card_aut_eq_finrank B L).trans (branchLocal_degree F (2+1) t)
  have ho : orderOf τ₀ = 2+1 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hc
  have hi : Function.Injective (fun j : J => τ₀^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := τ₀) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simp [ho]
    · simp [ho]
  have hb : Function.Bijective (fun j : J => τ₀^j.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨hi,by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]⟩
  let e := Equiv.ofBijective _ hb
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i : (L ≃ₐ[B] L), i x) = _
  rw [← e.prod_comp,Fin.prod_univ_three]
  change (τ₀^0) x * (τ₀^1) x * (τ₀^2) x = _
  rw [pow_zero,AlgEquiv.one_apply,pow_one,pow_two,AlgEquiv.mul_apply]

set_option maxHeartbeats 650000 in
/-- Literal cubic Hilbert–90 sum. In particular its cutoff is
zero, not a shift obtained from an arbitrary global choice. -/
theorem cubicLocalUnitConjugator [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
    (hs : F.Separable) (ht : F.IsRoot t) (h3 : (3 : K) ≠ 0)
    (k : L) (hkN : Algebra.norm B k = 1)
    (hk : cubicLocalRegular k) (hk0 : cubicLocalResidue k = 1) :
    ∃ S : Lˣ, (S : L) = 1+k+k*τ₀ k ∧
      k * τ₀ (S : L) = (S : L) ∧ (Algebra.norm B (S : L)).order = 0 := by
  let s := 1+k+k*τ₀ k
  have hτ := cubicLocalDeck_regular ζ hp.pow_eq_one hk
  have hReg : cubicLocalRegular s := cubicLocalRegular_add
    (cubicLocalRegular_add cubicLocalRegular_one hk) (cubicLocalRegular_mul hs ht hk hτ)
  have hRes : cubicLocalResidue s = (3 : K) := by
    rw [show s = 1+k+k*τ₀ k from rfl,cubicLocalResidue_add,cubicLocalResidue_add,cubicLocalResidue_one,
      cubicLocalResidue_mul hs ht hk hτ,cubicLocalDeck_residue,hk0]
    ring
  have hcv : (cv s 0).coeff 0 ≠ 0 := by
    change cubicLocalResidue s ≠ 0
    rwa [hRes]
  have hcv0 : cv s 0 ≠ 0 := by intro H; exact hcv (by rw [H,HahnSeries.coeff_zero])
  have hs0 : s ≠ 0 := by intro H; exact hcv0 (by simp [H])
  have hc0 : (cv s 0).order = 0 := le_antisymm
    (le_of_not_gt (fun h => hcv (HahnSeries.coeff_eq_zero_of_lt_order h)))
    ((branchNormRegular_iff _).mp (hReg 0))
  obtain ⟨j,hj,hOrd,hMin⟩ := branchNorm_order_min F (2+1) t hs ht s hs0
  have hUpper : (Algebra.norm B s).order ≤ 0 := by
    rw [hOrd]
    simpa [branchNorm_weight,hc0] using hMin 0 hcv0
  have hLower : 0 ≤ (Algebra.norm B s).order :=
    (branchNorm_order_nonneg_iff F (2+1) t hs ht s).mpr hReg
  have hP := cubicLocal_norm_product ζ hp k
  rw [hkN,map_one] at hP
  refine ⟨Units.mk0 s hs0,rfl,?_,le_antisymm hUpper hLower⟩
  change k*τ₀ s = s
  rw [show s = 1+k+k*τ₀ k from rfl,map_add,map_add,map_one,map_mul]
  linear_combination -hP

end
end PrimeFieldFactorization.RiemannRoch
