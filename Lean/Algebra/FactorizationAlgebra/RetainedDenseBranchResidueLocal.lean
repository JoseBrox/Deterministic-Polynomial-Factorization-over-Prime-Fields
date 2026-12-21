module

public import FactorizationAlgebra.RetainedDenseBranchResidueScalar

/-! Actual normalization of the dense common fraction in the original
ramified chart. The deck prefix contributes positive binomial phase.
The central coefficient removes every other Y-coordinate. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q : ℕ} [NeZero q] {t : K}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (branchLocalEquation F q t))]
variable (ζ : K) (hζ : ζ^q = 1)
local notation "B" => LaurentSeries K
local notation "Y" => AdjoinRoot.root (branchLocalEquation F q t)
local notation "L" => BranchLocalField F q t
local notation "κ" => algebraMap B L
local notation "τ" => branchLocalDeck F q t ζ hζ
local notation "fₜ" => branchRatFuncMap t (coverRadicand F)
local notation "β" => branchLocalPowerBasis F q t

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem branchDenseRoot_ne (hf : fₜ ≠ 0) : (Y : L) ≠ 0 := by
  intro hy
  have H := branchLocal_root_pow F q t
  rw [hy,zero_pow (NeZero.ne q)] at H
  exact (map_ne_zero κ).mpr hf H.symm

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
set_option maxHeartbeats 1000000 in
/-- The factor indexed by i in the actual deck prefix is ζ^(wi).
Multiplication uses +w*binom(b,2), not its negative. -/
theorem branchDenseTwist_exact (hf : fₜ ≠ 0) (g : B) (w : ℤ) (b : ℕ) :
    n4Twist τ (κ g * Y^w) b =
      κ (infinityConst (ζ^(w*((Nat.choose b 2 : ℕ) : ℤ)))*g^b) * Y^(w*(b : ℤ)) := by
  have hY := branchDenseRoot_ne (F := F) (q := q) (t := t) hf
  have hζn : ζ ≠ 0 := by intro h; rw [h,zero_pow (NeZero.ne q)] at hζ; exact zero_ne_one hζ
  induction b with
  | zero => simp [n4Twist]
  | succ b ih =>
    rw [n4Twist_succ,ih,map_mul τ,AlgEquiv.commutes,
      show τ (Y^(w*(b : ℤ))) = (τ Y)^(w*(b : ℤ)) from map_zpow₀ (τ).toRingHom _ _,
      branchLocalDeck_y F q t ζ hζ,mul_zpow,← map_zpow₀ κ]
    have hb : ((b+1).choose 2 : ℕ) = b.choose 2 + b := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      exact add_comm _ _
    have hPhase : ζ^(w * (((b+1).choose 2 : ℕ) : ℤ)) =
        ζ^(w*((b.choose 2 : ℕ) : ℤ)) * ζ^(w*(b : ℤ)) := by
      rw [hb,Nat.cast_add,mul_add,zpow_add₀ hζn]
    have hP : (infinityConst (K := K) ζ)^(w*(b : ℤ)) =
        infinityConst (ζ^(w*(b : ℤ))) := (map_zpow₀ infinityConst _ _).symm
    rw [hP,hPhase,map_mul,pow_succ]
    rw [show (w*((b+1 : ℕ) : ℤ)) = w*(b : ℤ)+w by push_cast; ring,zpow_add₀ hY]
    simp only [map_mul]
    ring

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem branchDenseCentral_basis (s j : Fin q) :
    branchCentralCoeff F q t s ((β) j) =
      if j = -s then if s = 0 then 1 else fₜ else 0 := by
  by_cases hs : s = 0
  · subst s
    by_cases hj : j = 0 <;> simp [branchCentralCoeff,Module.Basis.repr_self,hj,eq_comm]
  · by_cases hj : j = -s <;> simp [branchCentralCoeff,hs,Module.Basis.repr_self,
      hj,eq_comm]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem branchDenseCentral_scalar (s : Fin q) (x : B) (v : L) :
    branchCentralCoeff F q t s (κ x*v) = x*branchCentralCoeff F q t s v := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem branchDenseCentral_neg (hf : fₜ ≠ 0) (s : Fin q) :
    branchCentralCoeff F q t s (Y^(-(s.val : ℤ))) = 1 := by
  have hY := branchDenseRoot_ne (F := F) (q := q) (t := t) hf
  by_cases hs : s = 0
  · subst s
    rw [show -((0 : Fin q).val : ℤ) = 0 from rfl,zpow_zero]
    have hB : (β) (0 : Fin q) = 1 := by rw [branchLocalPowerBasis_apply]; simp
    rw [← hB,branchDenseCentral_basis]
    simp
  · have hsval : (-s).val = q - s.val := by rw [Fin.val_neg,ite_eq_right hs]
    have hExp : (-((s.val : ℤ))) = (-(q : ℤ)) + (((-s).val : ℕ) : ℤ) := by
      rw [hsval,Int.ofNat_sub s.isLt.le]
      ring
    rw [hExp,zpow_add₀ hY,zpow_neg,zpow_natCast,zpow_natCast,branchLocal_root_pow,← map_inv₀,
      ← branchLocalPowerBasis_apply,branchDenseCentral_scalar,branchDenseCentral_basis]
    have H : branchPolynomialMap t F ≠ 0 := by
      rwa [coverRadicand,branchRatFuncMap_poly] at hf
    simp [hs,H]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- At the matching exponent the signed central projection is exactly
the given signed power of the completed radicand. -/
theorem branchDenseCentral_match (hf : fₜ ≠ 0) (s : Fin q) (k e : ℤ)
    (hk : k + (s.val : ℤ) = (q : ℤ)*e) :
    branchCentralCoeff F q t s (Y^k) = fₜ^e := by
  have hY := branchDenseRoot_ne (F := F) (q := q) (t := t) hf
  rw [show k = (q : ℤ)*e - (s.val : ℤ) by omega,zpow_sub₀ hY,zpow_mul,zpow_natCast,
    branchLocal_root_pow,← map_zpow₀,div_eq_mul_inv,← zpow_neg,
    branchDenseCentral_scalar,branchDenseCentral_neg hf,mul_one]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Every mismatched Laurent power is killed by the original central
coefficient functional, also when the input exponent is negative. -/
theorem branchDenseCentral_miss (hf : fₜ ≠ 0) (s : Fin q) (k : ℤ)
    (hk : ∀ e : ℤ, k + (s.val : ℤ) ≠ (q : ℤ)*e) :
    branchCentralCoeff F q t s (Y^k) = 0 := by
  have hY := branchDenseRoot_ne (F := F) (q := q) (t := t) hf
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let r := k % (q : ℤ)
  have hlo : 0 ≤ r := Int.emod_nonneg _ hq
  have hhi : r < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos q)
  let j : Fin q := ⟨r.toNat,by exact_mod_cast (Int.toNat_of_nonneg hlo).symm ▸ hhi⟩
  let d := k / (q : ℤ)
  have hR : (j.val : ℤ) = r := Int.toNat_of_nonneg hlo
  have hd : (q : ℤ)*d + (j.val : ℤ) = k := by
    rw [hR,add_comm]
    exact Int.emod_add_mul_ediv _ _
  rw [← hd,zpow_add₀ hY,zpow_mul,zpow_natCast,zpow_natCast,
    branchLocal_root_pow,← map_zpow₀,← branchLocalPowerBasis_apply,
    branchDenseCentral_scalar,branchDenseCentral_basis]
  have hJ : j ≠ -s := by
    intro he
    by_cases hs : s = 0
    · subst s
      simp only [neg_zero] at he
      simp [he] at hd
      exact hk d (by simpa using hd.symm)
    · have hJv : j.val = q-s.val := by rw [he,Fin.val_neg,ite_eq_right hs]
      have hsum : (j.val : ℤ) + (s.val : ℤ) = q := by
        rw [hJv,Int.ofNat_sub s.isLt.le]
        ring
      apply hk (d+1)
      rw [← hd,add_assoc,hsum,mul_add,mul_one]
  rw [ite_eq_right hJ,mul_zero]

/-- Semantic value of the actual dense common fraction, with no choice
of a second numerator or denominator. -/
def denseMarkedBranchValue (P : DenseMarkedBranchColumn K q) : CoverFunctionField F q :=
  coverNumerator F q (fun j => denseCertificatePolynomial (P.num j)) /
    coverPolynomial F q (denseCertificatePolynomial P.den)

omit [NeZero q] in
theorem denseMarkedBranchValue_at (P : DenseMarkedBranchColumn K q) :
    branchCoverMap F q t (denseMarkedBranchValue (F := F) P) =
      (∑ i : Fin q, κ (denseBranchPoly (P.num i) t) * Y^i.val) / κ (denseBranchPoly P.den t) := by
  have H (a : K[X]) : branchCoverMap F q t (coverPolynomial F q a) = κ (branchPolynomialMap t a) := by
    change branchCoverMap F q t (AdjoinRoot.of (coverKummerPolynomial F q)
      (algebraMap K[X] (RatFunc K) a)) = _
    rw [branchCoverMap_of,branchRatFuncMap_poly]
  unfold denseMarkedBranchValue
  rw [map_div₀,H,coverNumerator,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,H,map_pow]
  change κ (denseBranchPoly (P.num i) t) *
    branchCoverMap F q t (coverBranchCoordinate (F := F) (q := q)) ^ i.val = _
  rw [branchCoverMap_y]

set_option maxHeartbeats 1300000 in
/-- Central readback of the genuine normalized column reduces exactly
to the one selected original numerator row times the specified Laurent
factor. The proof neither compares with a different scale nor assumes
the readback formula. -/
theorem denseMarkedBranchNormalizedCoeff (hf : fₜ ≠ 0) (g : PowerSeries K) (w : ℤ)
    (c : Fin q → CoverFunctionField F q) (s b : Fin q) (P : DenseMarkedBranchColumn K q)
    (hP : c b = denseMarkedBranchValue (F := F) P) :
    let r := denseBranchRowExponent w s b
    branchNormalizedCoeff F q t ζ hζ (branchCyclicScale F q t g w) c s b =
      (infinityConst (ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ))) * (infinityPS g)^b.val *
        fₜ^r.2 / denseBranchPoly P.den t) * denseBranchPoly (P.num r.1) t := by
  dsimp only
  let r := denseBranchRowExponent w s b
  let θ := infinityConst (ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ))) * (infinityPS g)^b.val
  change _ = (θ * fₜ^r.2 / denseBranchPoly P.den t) * denseBranchPoly (P.num r.1) t
  have hY := branchDenseRoot_ne (F := F) (q := q) (t := t) hf
  unfold branchNormalizedCoeff branchCyclicScale
  have hsum : (∑ i : Fin q, κ (denseBranchPoly (P.num i) t) * Y^i.val) /
      κ (denseBranchPoly P.den t) = ∑ i : Fin q,
        (κ (denseBranchPoly (P.num i) t)*Y^i.val) / κ (denseBranchPoly P.den t) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [hP,denseMarkedBranchValue_at,branchDenseTwist_exact ζ hζ hf,hsum,Finset.sum_mul,map_sum]
  have HT (i : Fin q) : (branchCentralCoeff F q t s)
      ((κ (denseBranchPoly (P.num i) t)*Y^i.val)/κ (denseBranchPoly P.den t) *
        (κ θ * Y^(w*(b.val : ℤ)))) =
      (denseBranchPoly (P.num i) t * θ / denseBranchPoly P.den t) *
        branchCentralCoeff F q t s (Y^((i.val : ℤ)+w*(b.val : ℤ))) := by
    rw [← branchDenseCentral_scalar]
    congr 1
    simp only [div_eq_mul_inv,map_mul,map_inv₀,zpow_add₀ hY,zpow_natCast]
    ring
  change (∑ i : Fin q, (branchCentralCoeff F q t s)
    ((κ (denseBranchPoly (P.num i) t)*Y^i.val)/κ (denseBranchPoly P.den t) *
      (κ θ * Y^(w*(b.val : ℤ))))) = _
  simp_rw [HT]
  rw [Finset.sum_eq_single r.1]
  · rw [branchDenseCentral_match hf _ _ _ (by
      have h := (denseBranchRowExponent_exact w s b).1
      simpa [r,add_assoc] using h)]
    ring
  · intro j _ hj
    rw [branchDenseCentral_miss hf _ _ (fun e he =>
      hj ((denseBranchRowExponent_exact w s b).2 j e (by simpa [add_assoc] using he)).1)]
    exact mul_zero _
  · simp

end
end PrimeFieldFactorization.RiemannRoch
