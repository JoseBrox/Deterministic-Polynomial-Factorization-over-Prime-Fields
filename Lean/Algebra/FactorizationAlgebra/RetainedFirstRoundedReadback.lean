module

public import FactorizationAlgebra.RetainedFirstRoundedRowModuli
public import FactorizationAlgebra.RetainedFirstMarkRootedN4
public import FactorizationAlgebra.RetainedDenseBranchFractions

/-! Clear the rational power-basis coordinates of the very unit
returned by first N4. This reference read-back uses only the existing
coordinates of that value and a product of their base denominators.
It does not rerun N4 or posit a different norm preimage. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "Kb" => RatFunc K
local notation "J" => Fin q
local notation "ι" => algebraMap B L
local notation "rmap" => algebraMap Kb L
local notation "coord" => Module.Basis.repr (coverRatPowerBasis (F := F))

def firstRoundedReadDen (h : L) : A := ∏ j : J, (coord h j).denom

def firstRoundedReadPolys (h : L) (j : J) : A :=
  (coord h j).num * ∏ k ∈ Finset.univ.erase j, (coord h k).denom

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem firstRoundedReadDen_monic (h : L) : (firstRoundedReadDen h).Monic :=
  monic_prod_of_monic _ _ fun j _ => (coord h j).monic_denom

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem firstRoundedReadPolys_exact (h : L) (j : J) :
    algebraMap A Kb (firstRoundedReadPolys h j) =
      algebraMap A Kb (firstRoundedReadDen h) * coord h j := by
  let a := coord h j
  have H : firstRoundedReadDen h = a.denom * ∏ k ∈ Finset.univ.erase j, (coord h k).denom :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  have ha : algebraMap A Kb a.num = a * algebraMap A Kb a.denom :=
    ((eq_div_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom.symm).symm
  change algebraMap A Kb (a.num * _) = algebraMap A Kb _ * a
  rw [H,map_mul,map_mul,ha]
  ring

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem roundedReadRatBasis_value (j : J) :
    coverRatPowerBasis (F := F) j = (AdjoinRoot.root (coverKummerPolynomial F q))^j.val := by
  let hm : (coverKummerPolynomial F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (coverKummerPolynomial F q).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) j = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm j).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

def firstRoundedReadNum (h : L) : B :=
  (b₀).equivFun.symm (firstRoundedReadPolys h)

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem firstRoundedReadNum_exact (h : L) :
    ι (firstRoundedReadNum D hs hq h) = algebraMap A L (firstRoundedReadDen h) * h := by
  let Y : L := AdjoinRoot.root (coverKummerPolynomial F q)
  let x := firstRoundedReadNum D hs hq h
  have hx (j : J) : (b₀).repr x j = firstRoundedReadPolys h j := by
    change (b₀).equivFun ((b₀).equivFun.symm _) j = _
    rw [LinearEquiv.apply_symm_apply]
  have hv : (∑ j : J, rmap (coord h j) * Y^j.val) = h := by
    simpa only [Algebra.smul_def,roundedReadRatBasis_value] using
      (coverRatPowerBasis (F := F)).sum_repr h
  change ι x = _
  rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree x]
  simp_rw [hx]
  unfold coverNumerator
  have hProd := congrArg (fun z : L => algebraMap A L (firstRoundedReadDen h) * z) hv
  rw [← hProd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change rmap (algebraMap A Kb (firstRoundedReadPolys h j)) * Y^j.val =
    algebraMap A L (firstRoundedReadDen h) * (rmap (coord h j) * Y^j.val)
  rw [firstRoundedReadPolys_exact,map_mul,IsScalarTower.algebraMap_apply A Kb L,mul_assoc]

/-- Dense storage read from the same rational coordinates. Computing
the proof-level cover coordinate map is separate from the dense
coefficient read-back. -/
def firstRoundedReadDense (h : L) : DenseMarkedBranchColumn K q :=
  denseBranchFractionOfPolys (firstRoundedReadPolys h) (firstRoundedReadDen h)

include D hs hq in
omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem firstRoundedReadDense_exact (h : L) :
    denseMarkedBranchValue (F := F) (firstRoundedReadDense h) = h := by
  let x := firstRoundedReadNum D hs hq h
  have E := denseBranchFractionOfPolys_exact (firstRoundedReadPolys h) (firstRoundedReadDen h)
  have he (j : J) : (b₀).repr x j = firstRoundedReadPolys h j := by
    change (b₀).equivFun ((b₀).equivFun.symm _) j = _
    rw [LinearEquiv.apply_symm_apply]
  have H := affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree x
  simp_rw [he] at H
  unfold denseMarkedBranchValue firstRoundedReadDense
  rw [E.2]
  have hn : (fun j => denseCertificatePolynomial
      ((denseBranchFractionOfPolys (firstRoundedReadPolys h) (firstRoundedReadDen h)).num j)) =
        firstRoundedReadPolys h := funext E.1
  rw [hn,H,firstRoundedReadNum_exact D hs hq h]
  change algebraMap A L (firstRoundedReadDen h) * h / algebraMap A L (firstRoundedReadDen h) = h
  rw [mul_comm,mul_div_cancel_right₀ _ (basePolynomial_map_ne_zero (firstRoundedReadDen_monic h).ne_zero)]

/-- Pointwise finite ideal membership for the exact actual wrapped
unit, with its own common chart fraction, no supplied numerator. -/
theorem firstRoundedReadUnit_membership (h : Lˣ) (x : B) :
    x ∈ effectiveAffineIdeal (roundedOrbitExponents
      (postNormOrbitMaximum D (firstRamificationLift hs t ht - coverPrincipalFinsupp D h))) ↔
      ∀ j k : J, firstRoundedRowModulus (firstRoundedReadDen (h : L)) t j.val k ∣
        (b₀).repr (firstRoundedNumeratorPrefix D (firstRoundedReadNum D hs hq (h : L)) j.val * x) k :=
  firstRoundedOrbit_membership_rows D hs hq t ht (firstRoundedReadNum D hs hq (h : L)) x
    (firstRoundedReadDen (h : L)) (firstRoundedReadDen_monic (h : L)).ne_zero h
    (firstRoundedReadNum_exact D hs hq (h : L))

end
end PrimeFieldFactorization.RiemannRoch
