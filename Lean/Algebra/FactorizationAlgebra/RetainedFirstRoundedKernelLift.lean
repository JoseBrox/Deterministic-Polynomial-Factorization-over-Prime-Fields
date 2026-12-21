module

public import FactorizationAlgebra.RetainedFirstRoundedCoefficientMap
public import FactorizationAlgebra.RetainedFirstRoundedReadback

/-! Run the checked finite nullspace and lift every projected kernel
column, with the original q tagged M-times-basis columns. Their polynomial
span is exactly the same orbit ideal; neither independence nor a reduced
basis is claimed for this redundant finite generating family. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "A" => K[X]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (c : K[X])
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "M" => firstRoundedCommonModulus (q := q) c t
local notation "N" => firstRoundedSize q (Polynomial.natDegree (firstRoundedCommonModulus (q := q) c t))
local notation "W" => (Polynomial.natDegree (firstRoundedCommonModulus (q := q) c t))

theorem firstRoundedSize_pos (q n : ℕ) : 0 < firstRoundedSize q n := by
  unfold firstRoundedSize
  omega

variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

def runFirstRoundedKernel (g : B) : Option (FirstPassKernel K N) :=
  buildFirstPassKernel (firstRoundedCoefficientMatrix D hs hq t c g) (firstRoundedSize_pos q W)

theorem runFirstRoundedKernel_total (g : B) : ∃ out, runFirstRoundedKernel D hs hq t c g = some out :=
  buildFirstPassKernel_total _ _

omit [DecidableEq K] [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- Projection and lifting on exactly the original unpadded coordinates. -/
def firstRoundedLiftColumn : (Fin N → K) →ₗ[K] B :=
  let take : (Fin N → K) →ₗ[K] (FirstRoundedVars q W → K) :=
    { toFun := firstRoundedTake
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (firstRoundedLift D hs hq t c).comp take

def firstRoundedKernelGenerators (out : FirstPassKernel K N) :
    Fin (N-out.pivots) ⊕ Fin q → B
  | .inl j => firstRoundedLiftColumn D hs hq t c (out.nativeColumn j)
  | .inr k => M • (b₀ k)


variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]

theorem firstRoundedKernelGenerators_span (hc : c.Monic) (ht : F.IsRoot t)
    (g : B) (h : Lˣ) (hr : algebraMap B L g = algebraMap A L c * (h : L))
    (out : FirstPassKernel K N) (ok : runFirstRoundedKernel D hs hq t c g = some out) :
    Submodule.span A (Set.range (firstRoundedKernelGenerators D hs hq t c out)) =
      (effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D
        (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))).restrictScalars A := by
  let I := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D
        (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))
  let s := Submodule.span A (Set.range (firstRoundedKernelGenerators D hs hq t c out))
  let T := firstRoundedCoefficientMatrix D hs hq t c g
  let p := firstRoundedSize_pos q W
  let f := firstRoundedLiftColumn D hs hq t c
  have ok' : buildFirstPassKernel T p = some out := ok
  have hf (z : Fin N → K) : T.mulVec z = 0 ↔ f z ∈ I :=
    firstRoundedCoefficientMatrix_authentic D hs hq t c hc ht g h hr z
  change s = I.restrictScalars A
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | inl j => exact (hf _).mp (affineModular_native_mem T p out ok' j)
    | inr k =>
      change M • b₀ k ∈ I
      rw [Algebra.smul_def]
      exact firstRoundedOrbit_contains_modulus D hs hq t ht g _ c hc.ne_zero h hr
  · intro x hx
    have hx' : x ∈ I := hx
    let r := firstRoundedRemainder D hs hq t c x
    let z := firstRoundedPad (firstRoundedRemainderWord D hs hq t c x)
    have hfr : f z = r := by
      change firstRoundedLift D hs hq t c (firstRoundedTake (firstRoundedPad _)) = _
      rw [firstRoundedTake_pad, firstRoundedLift_remainderWord D hs hq t c hc x]
    have hIz : f z ∈ I := hfr.symm ▸
      (firstRoundedOrbit_modulo D hs hq t ht g x c hc.ne_zero h hr).mp hx'
    have hker := (hf _).mpr hIz
    obtain ⟨a,ha,_⟩ := (buildFirstPassKernel_native_exact T p out ok' z).mp hker
    have hrs : r ∈ s := by
      rw [← hfr,ha,map_sum]
      apply s.sum_mem
      intro j _
      rw [map_smul]
      rw [← IsScalarTower.algebraMap_smul A]
      exact s.smul_mem _ (Submodule.subset_span ⟨Sum.inl j,rfl⟩)
    let u : Fin q → A := fun k => (b₀).repr x k /ₘ M
    have he : x = r + ∑ k, u k • (M • b₀ k) := by
      have hcoord (k : Fin q) : (b₀).repr r k = (b₀).repr x k %ₘ M := by
        change (b₀).equivFun ((b₀).equivFun.symm _) k = _
        rw [LinearEquiv.apply_symm_apply]
      have hsum (k : Fin q) :
          (b₀).repr (∑ i, u i • (M • b₀ i)) k = u k*M := by
        simp_rw [smul_smul]
        exact congrFun ((b₀).repr_sum_self (fun i => u i*M)) k
      apply (b₀).repr.injective
      apply Finsupp.ext
      intro k
      rw [map_add,add_apply,hcoord,hsum,mul_comm (u k)]
      exact (modByMonic_add_div _ _).symm
    rw [he]
    refine s.add_mem hrs (s.sum_mem fun k _ => ?_)
    exact s.smul_mem _ (Submodule.subset_span ⟨Sum.inr k,rfl⟩)

/-- The actual issued unit provides its own denominator/numerator. Run
the same matrix elimination once, retaining the reached kernel and its
literal generator interpretation. -/
def runFirstRoundedIssuedKernel (h : Lˣ) :=
  runFirstRoundedKernel D hs hq t (firstRoundedReadDen (h : L))
    (firstRoundedReadNum D hs hq (h : L))

theorem runFirstRoundedIssuedKernel_exact (ht : F.IsRoot t) (h : Lˣ) :
    ∃ out, runFirstRoundedIssuedKernel D hs hq t h = some out ∧
      Submodule.span A (Set.range (firstRoundedKernelGenerators D hs hq t
        (firstRoundedReadDen (h : L)) out)) =
        (effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D
          (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))).restrictScalars A := by
  obtain ⟨out,ok⟩ := runFirstRoundedKernel_total D hs hq t (firstRoundedReadDen (h : L))
    (firstRoundedReadNum D hs hq (h : L))
  exact ⟨out,ok,firstRoundedKernelGenerators_span D hs hq t _
    (firstRoundedReadDen_monic _) ht _ h (firstRoundedReadNum_exact D hs hq _) out ok⟩

end
end PrimeFieldFactorization.RiemannRoch
