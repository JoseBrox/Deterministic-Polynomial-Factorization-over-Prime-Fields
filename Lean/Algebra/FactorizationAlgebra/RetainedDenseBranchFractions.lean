module

public import FactorizationAlgebra.RetainedDenseBranchCRTCaller

/-! Read dense common fractions from the actual corrected ideal matrix.
Numerator rows are copied in the original power basis; the canonical
base denominator is stored unchanged, without normalizing the fraction
or searching for a representation in the function field. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {q : ℕ}

local notation "φ" => denseCertificatePolynomial

/-- This storage convention uses one zero slot for an all-zero column. -/
def denseBranchFractionNumWidth (p : Fin q → K[X]) : ℕ :=
  (Finset.univ.sup fun j => (p j).natDegree) + 1

/-- No cancellation is performed: preserve the caller's common
denominator, even when a particular numerator has a shared factor. -/
def denseBranchFractionOfPolys (p : Fin q → K[X]) (c : K[X]) :
    DenseMarkedBranchColumn K q :=
  ⟨denseBranchFractionNumWidth p,c.natDegree+1,
    fun j => denseMaskFreeze fun l => (p j).coeff l.val,
    denseMaskFreeze fun l => c.coeff l.val⟩

private theorem poly_of_read {w : ℕ} (p : K[X]) (h : p.natDegree < w) :
    φ (denseMaskFreeze fun i : Fin w => p.coeff i.val) = p := by
  ext j
  rw [denseCertificatePolynomial_coeff]
  by_cases hj : j < w
  · simp [denseCertificateRead,hj]
  · have H : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [denseCertificateRead,hj,H]

theorem denseBranchFraction_width_read (p : Fin q → K[X]) (c : K[X]) :
    let a := denseBranchFractionOfPolys p c
    a.nWidth = (Finset.univ.sup fun j => (p j).natDegree)+1 ∧ a.dWidth = c.natDegree+1 ∧
    (∀ j e, denseCertificateRead (a.num j) e = (p j).coeff e) ∧
      ∀ e, denseCertificateRead a.den e = c.coeff e := by
  have hn (j : Fin q) : φ ((denseBranchFractionOfPolys p c).num j) = p j := by
    apply poly_of_read
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k : Fin q => (p k).natDegree) (Finset.mem_univ j))
  have hd : φ (denseBranchFractionOfPolys p c).den = c := poly_of_read c (Nat.lt_succ_self _)
  exact ⟨rfl,rfl,fun j e => (denseCertificatePolynomial_coeff _ _).symm.trans
    (congrArg (fun z : K[X] => z.coeff e) (hn j)),
    fun e => (denseCertificatePolynomial_coeff _ _).symm.trans
      (congrArg (fun z : K[X] => z.coeff e) hd)⟩

theorem denseBranchFractionOfPolys_exact (p : Fin q → K[X]) (c : K[X]) :
    let a := denseBranchFractionOfPolys p c
    (∀ j, φ (a.num j) = p j) ∧ φ a.den = c := by
  have H := denseBranchFraction_width_read p c
  constructor
  · intro j
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro e
    exact (denseCertificatePolynomial_coeff _ _).trans (H.2.2.1 j e)
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro e
    exact (denseCertificatePolynomial_coeff _ _).trans (H.2.2.2 e)

variable [DecidableEq K]

/-- At the polynomial packet boundary a missing numerator block or base
denominator refuses a read; a present zero denominator also refuses it. -/
def readDenseBranchPolynomialFraction (p : Option (Fin q → K[X])) (c : Option K[X]) :
    Option (DenseMarkedBranchColumn K q) := do
  let p ← p
  let c ← c
  if c.leadingCoeff = 0 then none else some (denseBranchFractionOfPolys p c)

theorem readDenseBranchPolynomialFraction_some (p : Fin q → K[X]) (c : K[X]) (hn : c ≠ 0) :
    readDenseBranchPolynomialFraction (some p) (some c) = some (denseBranchFractionOfPolys p c) := by
  change (if c.leadingCoeff = 0 then none else _) = _
  rw [ite_eq_right (leadingCoeff_ne_zero.mpr hn)]

theorem readDenseBranchPolynomialFraction_none_iff
    (p : Option (Fin q → K[X])) (c : Option K[X]) :
    readDenseBranchPolynomialFraction p c = none ↔ p = none ∨ c = none ∨ c = some 0 := by
  cases p <;> cases c <;> simp [readDenseBranchPolynomialFraction,leadingCoeff_eq_zero]

noncomputable section

variable {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]
local notation "L" => CoverFunctionField F (n+1)
local notation "J" => Fin (n+1)

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (tp : Marks → K)
variable {U : SplitCoverDivisor F (n+1)} (row : PostFirstNormRows D hs tp U)

def postFirstDenseNormNumerator (i : J × J) (j : J) : K[X] :=
  affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree (row.basis i.1) j i.2

def postFirstDenseNormDenominator (b : J) : K[X] :=
  affineNegativeDenominator (normFiniteRequirement D U hs b.val)

def postFirstDenseNormFraction (i : J × J) : DenseMarkedBranchColumn K (n+1) :=
  denseBranchFractionOfPolys (postFirstDenseNormNumerator D hs hq tp row i)
    (postFirstDenseNormDenominator D hs (U := U) i.1)

omit [DecidableEq K] [Fintype Marks] [DecidableEq Marks] in
/-- Exact read-back of each physical row and the common denominator
from the actual current selected corrected-ideal basis. -/
theorem postFirstDenseNormFraction_rows (i : J × J) :
    let a := postFirstDenseNormFraction D hs hq tp row i
    (∀ j, φ (a.num j) = postFirstDenseNormNumerator D hs hq tp row i j) ∧
      φ a.den = postFirstDenseNormDenominator D hs (U := U) i.1 :=
  denseBranchFractionOfPolys_exact _ _

omit [DecidableEq K] [DecidableEq Marks] in
theorem postFirstDenseNormDenominator_monic (b : J) :
    (postFirstDenseNormDenominator D hs (U := U) b).Monic :=
  (affineNegativeDenominator_clears _).1

omit [DecidableEq K] [Fintype Marks] [DecidableEq Marks] in
theorem postFirstDenseNormFraction_exact (i : J × J) :
    denseMarkedBranchValue (F := F) (postFirstDenseNormFraction D hs hq tp row i) =
      normCRT_reducedCols D U hs row.basis i := by
  have R := postFirstDenseNormFraction_rows D hs hq tp row i
  unfold denseMarkedBranchValue normCRT_reducedCols affineIdealFractionBasis
  rw [R.2]
  have hn : (fun j => φ ((postFirstDenseNormFraction D hs hq tp row i).num j)) =
      (fun j => (affineMonomialBasis D.zeta (splitInfinity_primitive D)
        hq hs.squarefree).repr (row.basis i.1 i.2).val j) := by
    funext j
    rw [R.1]
    unfold postFirstDenseNormNumerator affineIdealMatrix
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hn,affineMonomialRows_value]
  congr 1

omit [DecidableEq K] [Fintype Marks] [DecidableEq Marks] in
/-- A combination of the emitted columns is the same actual finite
fraction as in the retained basis evaluation, with no reread of a
possibly differently reduced basis. -/
theorem postFirstDenseNormFraction_eval (b : J) (u : J → K[X]) :
    hermiteEval (infinityCoverX F (n+1))
      (fun j => denseMarkedBranchValue (F := F) (postFirstDenseNormFraction D hs hq tp row (b,j))) u =
      algebraMap (CoverAffineIntegral F (n+1)) L ((row.basis b).equivFun.symm u).val /
        algebraMap K[X] L (postFirstDenseNormDenominator D hs (U := U) b) := by
  have H (j : J) := postFirstDenseNormFraction_exact D hs hq tp row (b,j)
  have hh : (fun j => denseMarkedBranchValue (F := F)
      (postFirstDenseNormFraction D hs hq tp row (b,j))) =
      affineIdealFractionBasis (row.basis b) (postFirstDenseNormDenominator D hs (U := U) b) :=
    funext H
  rw [hh]
  exact affineIdealFractionBasis_eval (row.basis b) (postFirstDenseNormDenominator D hs (U := U) b) u

/-- Every cyclic block uses its actual cleared base denominator. The
guard is on those denominators, not on caller-supplied fraction rows. -/
def preparePostFirstDenseNormFractions : Option (J × J → DenseMarkedBranchColumn K (n+1)) :=
  if ∀ b : J, (postFirstDenseNormDenominator D hs (U := U) b).leadingCoeff ≠ 0 then
    some (postFirstDenseNormFraction D hs hq tp row)
  else none

omit [Fintype Marks] [DecidableEq Marks] in
theorem preparePostFirstDenseNormFractions_exact :
    preparePostFirstDenseNormFractions D hs hq tp row =
      some (postFirstDenseNormFraction D hs hq tp row) := by
  unfold preparePostFirstDenseNormFractions
  apply ite_eq_left
  intro b
  rw [postFirstDenseNormDenominator_monic D hs b |>.leadingCoeff]
  exact one_ne_zero

def runPostFirstNormFromBasis (f : DenseMaskRow K v) : Option Lˣ :=
  (preparePostFirstDenseNormFractions D hs hq tp row).bind
    (runDensePostFirstNormUnit D hs tp row f)

theorem runPostFirstNormFromBasis_exact (hp : (n+1).Prime) (ho : Odd (n+1))
    (f : DenseMaskRow K v) (hf : φ f = F) (hv : 1 < v) (hprod : F = ∏ j, (X-C (tp j))) :
    runPostFirstNormFromBasis D hs hq tp row f = runPostFirstNormUnit D hs tp hp row := by
  unfold runPostFirstNormFromBasis
  rw [preparePostFirstDenseNormFractions_exact,Option.bind_some]
  apply runDensePostFirstNormUnit_exact D hs tp hp row ho hq f hf hv hprod
  · exact fun i => (postFirstDenseNormFraction_exact D hs hq tp row i).symm
  · intro i
    rw [(postFirstDenseNormFraction_rows D hs hq tp row i).2]
    exact (postFirstDenseNormDenominator_monic D hs i.1).ne_zero

end
end PrimeFieldFactorization.RiemannRoch
