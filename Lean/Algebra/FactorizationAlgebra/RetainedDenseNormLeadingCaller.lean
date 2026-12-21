module

public import FactorizationAlgebra.RetainedDenseNormLeadingJet

/-! The finite leading reader uses the very same fraction packet as
the finite branch CRT. Keep the actual cyclic rotation, finite gauge
ratio, boundary change and original bounded solver. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks IsDedekindDomain
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]
local notation "L" => CoverFunctionField F (n+1)
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial
local notation "rot" => Equiv.symm (finRotate (n+1))

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (tp : Marks → K)
variable {U : SplitCoverDivisor F (n+1)} (row : PostFirstNormRows D hs tp U)

def postFirstDenseNormLeadingRead (f : DenseMaskRow K v)
    (P : J × J → DenseMarkedBranchColumn K (n+1)) (i : J × J) (j : J) : Option K :=
  denseNormLeadingRead f d (P i) (D.alpha j) (-(row.width i : ℤ))
    (postNormPrefix D U i.1.val (.inr j))

/-- The guarded frame is read in its original (sheet, target sheet)
slots, and the original boundary conversion is applied after that. -/
def preparePostFirstDenseLeadingFrame (f : DenseMaskRow K v)
    (P : J × J → DenseMarkedBranchColumn K (n+1)) :
    Option (((J × J) → K) →ₗ[K] Matrix J J K) :=
  let read := postFirstDenseNormLeadingRead D hs tp row f P
  if ∀ a : (J × J) × J, (read a.1 a.2).isSome then
    let A := Fintype.linearCombination K (fun i j k =>
      if rot^[i.1.val] j = k then
        (read i j).getD 0 *
          normGaugeResidueTwist (row.target.num.leadingCoeff / row.target.denom.leadingCoeff) i.1.val j
      else 0)
    some ((normBoundaryChange (fun _ : J => 1)).comp A)
  else none

omit [DecidableEq K] [Fintype Marks] [DecidableEq Marks] in
private theorem currentCol_ne (i : J × J) : normCRT_reducedCols D U hs row.basis i ≠ 0 := by
  have H : ((row.basis i.1) i.2).val ≠ 0 := fun h => (row.basis i.1).ne_zero i.2 (Subtype.ext h)
  exact div_ne_zero ((map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective
    (CoverAffineIntegral F (n+1)) K[X] L)).mpr H) (affineClearingValue_ne_zero _)

omit [Fintype Marks] [DecidableEq Marks] in
theorem postFirstDenseNormLeadingRead_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (i : J × J) (j : J) :
    postFirstDenseNormLeadingRead D hs tp row f (postFirstDenseNormFraction D hs hq tp row) i j =
      some ((normInfinityScaled D (fun r => postNormPrefix D U i.1.val (.inr r))
        (normCRT_reducedCols D U hs row.basis i) (-(row.width i : ℤ)) j).coeff 0) := by
  let p := postFirstDenseNormFraction D hs hq tp row i
  have hc : φ p.den ≠ 0 := by
    change φ (postFirstDenseNormFraction D hs hq tp row i).den ≠ 0
    rw [(postFirstDenseNormFraction_rows D hs hq tp row i).2]
    exact (postFirstDenseNormDenominator_monic D hs i.1).ne_zero
  have hx : denseMarkedBranchValue (F := F) p = normCRT_reducedCols D U hs row.basis i :=
    postFirstDenseNormFraction_exact D hs hq tp row i
  have hn : denseMarkedBranchValue (F := F) p ≠ 0 := hx.symm ▸ currentCol_ne D hs tp row i
  have hh : normInfinityHeight D (fun r => postNormPrefix D U i.1.val (.inr r))
      (denseMarkedBranchValue (F := F) p) ≤ -(row.width i : ℤ) := hx.symm ▸ (row.exactWidth i).le
  unfold postFirstDenseNormLeadingRead
  change denseNormLeadingRead f d p (D.alpha j) (-(row.width i : ℤ)) _ = _
  rw [denseNormLeadingRead_exact D hq f hf p hc hn _ _ hh j,hx]

omit [Fintype Marks] [DecidableEq Marks] in
theorem preparePostFirstDenseLeadingFrame_exact (f : DenseMaskRow K v) (hf : φ f = F) :
    preparePostFirstDenseLeadingFrame D hs tp row f (postFirstDenseNormFraction D hs hq tp row) =
      some (postFirstN4LeadingFrame D hs tp row) := by
  have h := postFirstDenseNormLeadingRead_exact D hs hq tp row f hf
  unfold preparePostFirstDenseLeadingFrame
  rw [ite_eq_left (fun a => by rw [h]; rfl)]
  change some (_ : ((J × J) → K) →ₗ[K] Matrix J J K) = _
  unfold postFirstN4LeadingFrame normGaugeFiniteLeadingFrame
  simp only [h,Option.getD_some]
  apply congrArg some
  apply congrArg ((normBoundaryChange (fun _ : J => 1)).comp)
  apply congrArg (Fintype.linearCombination K)
  funext i j k
  split_ifs <;> rfl

/-- Same actual columns trigger both guarded readers. Enter the unchanged
bounded N4 call at most once, after preparing the two exact frames. -/
def runPostFirstNormDenseFrames (f : DenseMaskRow K v) : Option Lˣ := do
  let P ← preparePostFirstDenseNormFractions D hs hq tp row
  let C ← denseBranchSourceCRT (n := n) f tp (fun j => (row.source j).w)
    (fun j => (row.source j).residueRoot) D.zeta P
  let A ← preparePostFirstDenseLeadingFrame D hs tp row f P
  solveBoundedNormN4Power D row.width (fun sb i => φ (C sb i))
    (n2KernelCols D.zeta) A row.target (postFirstN4Pack D hs tp row)

theorem runPostFirstNormDenseFrames_exact (hp : (n+1).Prime) (ho : Odd (n+1))
    (f : DenseMaskRow K v) (hf : φ f = F) (hv : 1 < v) (hprod : F = ∏ j, (X-C (tp j))) :
    runPostFirstNormDenseFrames D hs hq tp row f = runPostFirstNormUnit D hs tp hp row := by
  let P := postFirstDenseNormFraction D hs hq tp row
  obtain ⟨C,hC,hC'⟩ := denseBranchSourceCRT_postFirst D hs tp hp row ho hq f hf hv hprod P
    (fun i => (postFirstDenseNormFraction_exact D hs hq tp row i).symm)
    (fun i => by
      change φ (postFirstDenseNormFraction D hs hq tp row i).den ≠ 0
      rw [(postFirstDenseNormFraction_rows D hs hq tp row i).2]
      exact (postFirstDenseNormDenominator_monic D hs i.1).ne_zero)
  have he : (fun sb i => φ (C sb i)) = postFirstN4FiniteFrame D hs tp hp row :=
    funext fun sb => funext (hC' sb)
  unfold runPostFirstNormDenseFrames
  simp only [preparePostFirstDenseNormFractions_exact]
  change (denseBranchSourceCRT (n := n) f tp (fun j => (row.source j).w)
    (fun j => (row.source j).residueRoot) D.zeta P).bind _ = _
  rw [hC,Option.bind_some]
  change (preparePostFirstDenseLeadingFrame D hs tp row f (postFirstDenseNormFraction D hs hq tp row)).bind _ = _
  rw [preparePostFirstDenseLeadingFrame_exact D hs hq tp row f hf,Option.bind_some,he]
  rfl

end
end PrimeFieldFactorization.RiemannRoch
