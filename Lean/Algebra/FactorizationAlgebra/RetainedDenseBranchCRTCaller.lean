module

public import FactorizationAlgebra.RetainedDenseBranchCRT
public import FactorizationAlgebra.RetainedPostFirstReceivedN4

/-! Enter the actual bounded post-first norm call through guarded dense
finite CRT rows while retaining the original current divisor, target,
grade, infinity frame and N4 read-back. The grade padding is canonical,
so only one common fraction per actual reduced column is needed. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d v : ℕ}

def denseBranchZeroColumn (K : Type) [Zero K] [One K] (q : ℕ) :
    DenseMarkedBranchColumn K q := ⟨0,1,fun _ _ => 0,fun _ => 1⟩

def denseBranchGradePack {I : Type} (b : I → Fin (n+1))
    (p : I → DenseMarkedBranchColumn K (n+1)) :
    I → Fin (n+1) → DenseMarkedBranchColumn K (n+1) :=
  fun i j => if b i = j then p i else denseBranchZeroColumn K (n+1)

variable {Marks : Type} [Fintype Marks]

def denseBranchSourceCRT (f : DenseMaskRow K v) (tp : Marks → K)
    (w : Marks → ℤ) (ρ : Marks → K) (ζ : K)
    (p : Fin (n+1) × Fin (n+1) → DenseMarkedBranchColumn K (n+1)) :
    Option ((Fin (n+1) × Fin (n+1)) → (Fin (n+1) × Fin (n+1)) → DenseMaskRow K v) :=
  denseBranchCRTAssemble f tp (denseBranchSourceResidues f tp w ρ ζ
    (denseBranchGradePack Prod.fst p))

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]

omit [DecidableEq K] in
private theorem denseBranchZeroColumn_value :
    denseMarkedBranchValue (F := F) (denseBranchZeroColumn K (n+1)) = 0 := by
  unfold denseMarkedBranchValue coverNumerator
  have E (i : Fin (n+1)) :
      denseCertificatePolynomial ((denseBranchZeroColumn K (n+1)).num i) = 0 := by
    simp [denseBranchZeroColumn,denseCertificatePolynomial]
  simp only [E,coverPolynomial,map_zero,zero_mul,Finset.sum_const_zero,zero_div]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [DecidableEq Marks]
local notation "L" => CoverFunctionField F (n+1)
local notation "J" => Fin (n+1)

local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (tp : Marks → K)
variable (hp : (n+1).Prime)
variable {U : SplitCoverDivisor F (n+1)} (row : PostFirstNormRows D hs tp U)

/-- Constructor for the finite frame on the exact old post-first packet.
The pole guard is discharged by the actual reduced ideal column, not by a
new assumption about its normalized residue. Off-grade slots need no
matching fraction supplied by the caller. -/
theorem denseBranchSourceCRT_postFirst (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (f : DenseMaskRow K v) (hf : φ f = F) (hv : 1 < v) (hprod : F = ∏ j, (X-C (tp j)))
    (P : J × J → DenseMarkedBranchColumn K (n+1))
    (hP : ∀ i, normCRT_reducedCols D U hs row.basis i = denseMarkedBranchValue (F := F) (P i))
    (hDen : ∀ i, φ (P i).den ≠ 0) :
    ∃ a : (J × J) → (J × J) → DenseMaskRow K v,
      denseBranchSourceCRT (n := n) f tp (fun j => (row.source j).w)
        (fun j => (row.source j).residueRoot) D.zeta P = some a ∧
      ∀ sb i, φ (a sb i) = postFirstN4FiniteFrame D hs tp hp row sb i := by
  let c := postFirstN4Pack D hs tp row
  let P' := denseBranchGradePack Prod.fst P
  have packSame (i : J × J) : c i i.1 = normCRT_reducedCols D U hs row.basis i := by
    simp [c,postFirstN4Pack,normCommonPackedCols]
  have packOther (i : J × J) (b : J) (h : i.1 ≠ b) : c i b = 0 := by
    simp [c,postFirstN4Pack,normCommonPackedCols,Pi.single_eq_of_ne (Ne.symm h)]
  have padSame (i : J × J) : P' i i.1 = P i := by
    change (if i.1 = i.1 then _ else _) = _
    rw [ite_eq_left rfl]
  have padOther (i : J × J) (b : J) (h : i.1 ≠ b) : P' i b = denseBranchZeroColumn K (n+1) := by
    change (if i.1 = b then _ else _) = _
    rw [ite_eq_right h]
  have hcP (i : J × J) (b : J) : c i b = denseMarkedBranchValue (F := F) (P' i b) := by
    by_cases h : i.1 = b
    · subst b
      rw [packSame,padSame]
      exact hP i
    · rw [packOther i b h,padOther i b h,denseBranchZeroColumn_value]
  have hD (i : J × J) (b : J) : φ (P' i b).den ≠ 0 := by
    by_cases h : i.1 = b
    · subst b
      rw [padSame]
      exact hDen i
    · rw [padOther i b h]
      change (∑ i : Fin 1, monomial i.val (1 : K)) ≠ 0
      rw [Fin.sum_univ_one]
      simp
  have hc (i : J × J) (b : J) : c i b = 0 ∨ ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)),
      normFiniteRequirement D U hs b.val p ≤ coverAffinePrincipalCoeff F (n+1) (c i b) p := by
    by_cases h : i.1 = b
    · subst b
      rw [packSame]
      exact (correctedAffineIdeal_fraction_iff (normFiniteRequirement D U hs i.1.val) _).mpr
        ⟨(row.basis i.1 i.2).val,(row.basis i.1 i.2).property,rfl⟩
    · exact Or.inl (packOther i b h)
  obtain ⟨E₀,a,hN0,hG⟩ := row.normPromise
  have hEntries := denseBranchSourceResidues_auth D f hf U E₀ a hN0 row.target hG hp ho hq hs
    tp row.source c P' hcP hD hc
  exact denseBranchCRTAssemble_exact f hf hv D.monic hs tp hprod _ _ hEntries

/-- Only the finite ingress differs from the original post-first norm
call: reject before entering N4 if a requested dense residue is missing;
otherwise keep the same solver, leading frame, target and cyclic columns. -/
def runDensePostFirstNormUnit (f : DenseMaskRow K v)
    (P : J × J → DenseMarkedBranchColumn K (n+1)) : Option Lˣ :=
  (denseBranchSourceCRT (n := n) f tp (fun j => (row.source j).w)
    (fun j => (row.source j).residueRoot) D.zeta P).bind fun a =>
      solveBoundedNormN4Power D row.width (fun sb i => φ (a sb i))
        (n2KernelCols D.zeta) (postFirstN4LeadingFrame D hs tp row)
        row.target (postFirstN4Pack D hs tp row)

omit [DecidableEq Marks] in
theorem runDensePostFirstNormUnit_reject (f : DenseMaskRow K v)
    (P : J × J → DenseMarkedBranchColumn K (n+1))
    (j : Marks) (sb i : J × J)
    (h : denseBranchSourceResidues f tp (fun j => (row.source j).w)
      (fun j => (row.source j).residueRoot) D.zeta (denseBranchGradePack Prod.fst P) j sb i = none) :
    runDensePostFirstNormUnit D hs tp row f P = none := by
  have H := (denseBranchCRTAssemble_none_iff f tp _).2 ⟨j,sb,i,h⟩
  unfold runDensePostFirstNormUnit denseBranchSourceCRT
  rw [H]
  rfl

theorem runDensePostFirstNormUnit_exact (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (f : DenseMaskRow K v) (hf : φ f = F) (hv : 1 < v) (hprod : F = ∏ j, (X-C (tp j)))
    (P : J × J → DenseMarkedBranchColumn K (n+1))
    (hP : ∀ i, normCRT_reducedCols D U hs row.basis i = denseMarkedBranchValue (F := F) (P i))
    (hDen : ∀ i, φ (P i).den ≠ 0) :
    runDensePostFirstNormUnit D hs tp row f P = runPostFirstNormUnit D hs tp hp row := by
  obtain ⟨a,ha,ha'⟩ := denseBranchSourceCRT_postFirst D hs tp hp row ho hq f hf hv hprod P hP hDen
  have he : (fun sb i => φ (a sb i)) = postFirstN4FiniteFrame D hs tp hp row := funext fun sb =>
    funext fun i => ha' sb i
  simp only [runDensePostFirstNormUnit,ha,Option.bind_some,he]
  rfl

end
end PrimeFieldFactorization.RiemannRoch
