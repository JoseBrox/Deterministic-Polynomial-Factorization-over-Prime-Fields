module

public import FactorizationAlgebra.RetainedFirstRoundedOrbitRows

/-! Replace each scalar-marked ideal membership of the first orbit
maximum with literal polynomial row divisibility. All row moduli
divide one base polynomial, whose multiples lie in the same ideal. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks IsDedekindDomain
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}

noncomputable def firstRoundedRowModulus (c : K[X]) (t : K) (j : ℕ) (k : Fin q) : K[X] :=
  c^j * (X-C t)^markedLevelExponent j k

noncomputable def firstRoundedCommonModulus (c : K[X]) (t : K) : K[X] :=
  c^(q-1) * (X-C t)

theorem firstRoundedRowModulus_dvd (c : K[X]) (t : K) (j k : Fin q) :
    firstRoundedRowModulus c t j.val k ∣ firstRoundedCommonModulus (q := q) c t := by
  apply mul_dvd_mul
  · exact pow_dvd_pow c (by have := j.isLt; omega)
  · have H : j.val/q = 0 := Nat.div_eq_of_lt j.isLt
    have H' : markedLevelExponent j.val k ≤ 1 := by
      unfold markedLevelExponent
      rw [H,zero_add]
      split <;> decide
    simpa only [pow_one] using (pow_dvd_pow (X-C t) H')

noncomputable section

variable [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "A" => K[X]
local notation "ι" => algebraMap B L
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "p₀" => markedAffineCenter (q := q) hs t ht

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem roundedRow_scale (a : A) (x : B) (k : Fin q) :
    (b₀).repr (algebraMap A B a * x) k = a * (b₀).repr x k := by
  rw [← Algebra.smul_def,map_smul]
  rfl

theorem firstRoundedScalarMarked_mem_rows (c : A) (j : ℕ) (x : B) :
    x ∈ Ideal.span {algebraMap A B (c^j)} * (p₀).asIdeal^j ↔
      ∀ k, firstRoundedRowModulus c t j k ∣ (b₀).repr x k := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨y,hy,rfl⟩ k
    rw [roundedRow_scale D hs hq,firstRoundedRowModulus]
    exact mul_dvd_mul (dvd_refl _) ((markedPrimePow_mem_rows D (splitInfinity_primitive D)
      hq hs t ht j y).mp hy k)
  · intro H
    choose v hv using H
    let y := (b₀).equivFun.symm (fun k => (X-C t)^markedLevelExponent j k * v k)
    have hy (k : Fin q) : (b₀).repr y k = (X-C t)^markedLevelExponent j k * v k := by
      change (b₀).equivFun ((b₀).equivFun.symm _) k = _
      rw [LinearEquiv.apply_symm_apply]
    refine ⟨y,?_,?_⟩
    · apply (markedPrimePow_mem_rows D (splitInfinity_primitive D) hq hs t ht j y).mpr
      intro k
      rw [hy]
      exact dvd_mul_right _ _
    · apply (b₀).repr.injective
      apply Finsupp.ext
      intro k
      rw [roundedRow_scale D hs hq,hy,hv k,firstRoundedRowModulus,mul_assoc]

/-- The orbit maximum is exactly the finite family of q² row
congruences on products with the deck numerator prefixes. -/
theorem firstRoundedOrbit_membership_rows (g x : B) (c : A) (hc : c ≠ 0)
    (h : Lˣ) (hr : ι g = algebraMap A L c * (h : L)) :
    x ∈ effectiveAffineIdeal (roundedOrbitExponents
      (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h))) ↔
      ∀ j k : Fin q, firstRoundedRowModulus c t j.val k ∣
        (b₀).repr (firstRoundedNumeratorPrefix D g j.val * x) k := by
  rw [firstRoundedOrbitIdeal_membership D hs t ht g x c hc h hr]
  simp_rw [firstRoundedScalarMarked_mem_rows D hs hq t ht]

include hq in
/-- Multiples of the same single modulus vanish in every prefix row
test. This is a containment in the actual finite ideal, not a basis
chosen from a finite nullspace. -/
theorem firstRoundedOrbit_contains_modulus (g x : B) (c : A) (hc : c ≠ 0)
    (h : Lˣ) (hr : ι g = algebraMap A L c * (h : L)) :
    algebraMap A B (firstRoundedCommonModulus (q := q) c t) * x ∈
      effectiveAffineIdeal (roundedOrbitExponents
        (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h))) := by
  apply (firstRoundedOrbit_membership_rows D hs hq t ht g _ c hc h hr).mpr
  intro j k
  rw [show firstRoundedNumeratorPrefix D g j.val *
      (algebraMap A B (firstRoundedCommonModulus (q := q) c t) * x) =
        algebraMap A B (firstRoundedCommonModulus (q := q) c t) *
          (firstRoundedNumeratorPrefix D g j.val * x) by ac_rfl,roundedRow_scale D hs hq]
  exact (firstRoundedRowModulus_dvd c t j k).trans (dvd_mul_right _ _)

/-- Finite encoding in the q original power-basis coordinates of
K[X]/M. No basis-finding algorithm is claimed by this representation. -/
def firstRoundedRemainder (c : A) (x : B) : B :=
  (b₀).equivFun.symm (fun k => (b₀).repr x k %ₘ firstRoundedCommonModulus (q := q) c t)

theorem firstRoundedOrbit_modulo (g x : B) (c : A) (hc : c ≠ 0)
    (h : Lˣ) (hr : ι g = algebraMap A L c * (h : L)) :
    x ∈ effectiveAffineIdeal (roundedOrbitExponents
      (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h))) ↔
      firstRoundedRemainder D hs hq t c x ∈ effectiveAffineIdeal (roundedOrbitExponents
        (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h))) := by
  let M := firstRoundedCommonModulus (q := q) c t
  let r := firstRoundedRemainder D hs hq t c x
  let u := (b₀).equivFun.symm (fun k => (b₀).repr x k /ₘ M)
  let a := algebraMap A B M * u
  let I := effectiveAffineIdeal (roundedOrbitExponents
    (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h)))
  have ha : a ∈ I := firstRoundedOrbit_contains_modulus D hs hq t ht g u c hc h hr
  have hr' (k : Fin q) : (b₀).repr r k = (b₀).repr x k %ₘ M := by
    change (b₀).equivFun ((b₀).equivFun.symm _) k = _
    rw [LinearEquiv.apply_symm_apply]
  have hu (k : Fin q) : (b₀).repr u k = (b₀).repr x k /ₘ M := by
    change (b₀).equivFun ((b₀).equivFun.symm _) k = _
    rw [LinearEquiv.apply_symm_apply]
  have he : x = r + a := by
    apply (b₀).repr.injective
    apply Finsupp.ext
    intro k
    unfold a
    rw [map_add,add_apply,roundedRow_scale D hs hq,hr',hu]
    exact (modByMonic_add_div _ _).symm
  change x ∈ I ↔ r ∈ I
  constructor
  · intro hx
    have H := I.sub_mem hx ha
    rwa [he,add_sub_cancel_right] at H
  · intro hy
    rw [he]
    exact I.add_mem hy ha


end
end PrimeFieldFactorization.RiemannRoch
