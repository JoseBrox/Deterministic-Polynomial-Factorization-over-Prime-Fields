module

public import FactorizationAlgebra.RetainedDenseNormWidth
public import FactorizationAlgebra.RetainedDenseNormLeadingCaller

/-! The retained basis can enter the dual-frame N4 caller without a
supplied width field. An exact finite scan on that basis constructs
the original width packet or rejects if a width is not representable. -/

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
local notation "B" => CoverAffineIntegral F (n+1)
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {U : SplitCoverDivisor F (n+1)}

abbrev PostFirstWidthBasis (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
    (U : SplitCoverDivisor F (n+1)) :=
  ∀ b : J, Module.Basis J K[X]
    ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D U hs b.val)))

variable (basis : PostFirstWidthBasis D hs U)

/-- Read the identical canonical fraction as the retained dense caller,
before the width field of its packet has been filled. -/
def postFirstScanBasisFraction (i : J × J) : DenseMarkedBranchColumn K (n+1) :=
  denseBranchFractionOfPolys
    (fun j => affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree (basis i.1) j i.2)
    (postFirstDenseNormDenominator D hs (U := U) i.1)

omit [DecidableEq K] in
theorem postFirstScanBasisFraction_exact (i : J × J) :
    let p := postFirstScanBasisFraction D hs hq basis i
    φ p.den ≠ 0 ∧ denseMarkedBranchValue (F := F) p = normCRT_reducedCols D U hs basis i ∧
      denseMarkedBranchValue (F := F) p ≠ 0 := by
  let c := postFirstDenseNormDenominator D hs (U := U) i.1
  let a := fun j => affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree (basis i.1) j i.2
  let p := denseBranchFractionOfPolys a c
  have E := denseBranchFractionOfPolys_exact a c
  have hc : φ p.den ≠ 0 :=
    E.2.symm ▸ (postFirstDenseNormDenominator_monic D hs i.1).ne_zero
  have H (j : J) : a j = (affineMonomialBasis D.zeta (splitInfinity_primitive D)
      hq hs.squarefree).repr (basis i.1 i.2).val j := by
    unfold a affineIdealMatrix
    rw [LinearMap.toMatrix_apply]
    rfl
  have he : denseMarkedBranchValue (F := F) p = normCRT_reducedCols D U hs basis i := by
    unfold denseMarkedBranchValue normCRT_reducedCols affineIdealFractionBasis
    rw [E.2]
    have H' : (fun j => φ (p.num j)) = fun j =>
        (affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree).repr
          (basis i.1 i.2).val j := funext fun j => (E.1 j).trans (H j)
    rw [H',affineMonomialRows_value]
    rfl
  have hN : ((basis i.1) i.2).val ≠ 0 := fun h => (basis i.1).ne_zero i.2 (Subtype.ext h)
  refine ⟨hc,he,he.symm ▸ ?_⟩
  exact div_ne_zero ((map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective B K[X] L)).mpr hN)
    (affineClearingValue_ne_zero _)

def postFirstScanOneWidth (f : DenseMaskRow K v) (i : J × J) : Option ℕ :=
  denseNormRecoverWidth f d (postFirstScanBasisFraction D hs hq basis i) D.alpha
    (fun j => postNormPrefix D U i.1.val (.inr j))

theorem postFirstScanOneWidth_exact (f : DenseMaskRow K v) (hf : φ f = F) (i : J × J) :
    let m := normInfinityHeight D (fun r => postNormPrefix D U i.1.val (.inr r))
      (normCRT_reducedCols D U hs basis i)
    postFirstScanOneWidth D hs hq basis f i = if m ≤ 0 then some (-m).toNat else none := by
  obtain ⟨hc,he,hn⟩ := postFirstScanBasisFraction_exact D hs hq basis i
  unfold postFirstScanOneWidth
  have H := denseNormRecoverWidth_exact D hs hq f hf
    (postFirstScanBasisFraction D hs hq basis i) hc hn
    (fun j => postNormPrefix D U i.1.val (.inr j))
  rwa [he] at H

def postFirstScanWidths (f : DenseMaskRow K v) : Option (J × J → ℕ) :=
  let w := postFirstScanOneWidth D hs hq basis f
  if ∀ i, (w i).isSome then some (fun i => (w i).getD 0) else none

theorem postFirstScanWidths_sound (f : DenseMaskRow K v) (hf : φ f = F) (w : J × J → ℕ)
    (h : postFirstScanWidths D hs hq basis f = some w) (i : J × J) :
    normInfinityHeight D (fun r => postNormPrefix D U i.1.val (.inr r))
      (normCRT_reducedCols D U hs basis i) = -(w i : ℤ) := by
  have H := postFirstScanOneWidth_exact D hs hq basis f hf i
  let m := normInfinityHeight D (fun r => postNormPrefix D U i.1.val (.inr r))
    (normCRT_reducedCols D U hs basis i)
  change postFirstScanOneWidth D hs hq basis f i = (if m ≤ 0 then some (-m).toNat else none) at H
  unfold postFirstScanWidths at h
  dsimp only at h
  split_ifs at h with hOk
  · have hwi := congrFun (Option.some.inj h) i
    have hei := hOk i
    rw [H] at hwi hei
    by_cases hm : m ≤ 0
    · simp only [ite_eq_left hm,Option.getD_some] at hwi
      change m = _
      rw [← hwi,Int.toNat_of_nonneg (by omega : 0 ≤ -m)]
      omega
    · rw [ite_eq_right hm] at hei
      contradiction

variable (tp : Marks → K)
variable (row : PostFirstNormRows D hs tp U)

omit [Fintype Marks] [DecidableEq Marks] in
theorem postFirstScanWidths_existing (f : DenseMaskRow K v) (hf : φ f = F) :
    postFirstScanWidths D hs hq row.basis f = some row.width := by
  have H (i : J × J) : postFirstScanOneWidth D hs hq row.basis f i = some (row.width i) := by
    rw [postFirstScanOneWidth_exact D hs hq row.basis f hf i]
    rw [row.exactWidth]
    simp
  unfold postFirstScanWidths
  rw [ite_eq_left (fun i => by rw [H]; rfl)]
  simp only [H,Option.getD_some]

/-- At this entry point the exact reduced basis, source and N0 data are
still inputs. The previous width and exact-width hypothesis are not. -/
def preparePostFirstNormRowsFromScan (target : RatFunc K)
    (source : ∀ t : Marks, MarkedBranchSource F (n+1) target (tp t))
    (reduced : ∀ b : J, LinearIndependent K (fun i : J =>
      normInfinityLead D (fun r => postNormPrefix D U b.val (.inr r))
        (normCRT_reducedCols D U hs basis (b,i))))
    (n0 : ∃ (E₀ : SplitCoverDivisor F (n+1)) (a : Lˣ),
      U = coverPrincipalFinsupp D a + (E₀ - coverPrincipalFinsuppDeck D E₀) ∧
      Algebra.norm (RatFunc K) (a : L) = target)
    (f : DenseMaskRow K v) (hf : φ f = F) : Option (PostFirstNormRows D hs tp U) :=
  (postFirstScanWidths D hs hq basis f).pbind fun w hw =>
    some ⟨target,source,basis,w,reduced,postFirstScanWidths_sound D hs hq basis f hf w hw,n0⟩

omit [Fintype Marks] [DecidableEq Marks] in
theorem preparePostFirstNormRowsFromScan_existing (f : DenseMaskRow K v) (hf : φ f = F) :
    preparePostFirstNormRowsFromScan D hs hq row.basis tp row.target row.source
      row.reduced row.normPromise f hf = some row := by
  unfold preparePostFirstNormRowsFromScan
  rw [Option.pbind_some' (postFirstScanWidths_existing D hs hq tp row f hf)]

end
end PrimeFieldFactorization.RiemannRoch
