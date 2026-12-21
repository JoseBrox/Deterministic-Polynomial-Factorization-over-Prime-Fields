module

public import FactorizationAlgebra.RetainedFirstRoundedKernelLift
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The pivot count of the very same first rounded coefficient
elimination is the colength of the actual finite orbit ideal.
No further solve, proposed basis, divisor support, or numerical
rank witness is needed. The weighted divisor degree is separate. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel

namespace PrimeFieldFactorization.NativeKernel

variable {K V : Type} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

noncomputable section

/-- Count a quotient of the actual native kernel from the returned
pivot field. The padding contributes only to the same kernel. -/
theorem firstPassKernel_pivots_eq_finrank (T : Matrix (Fin n) (Fin n) K)
    (hn : 0 < n) (out : FirstPassKernel K n) (ok : buildFirstPassKernel T hn = some out)
    (f : (Fin n → K) →ₗ[K] V) (hsurj : Function.Surjective f)
    (hker : ∀ z, T.mulVec z = 0 ↔ f z = 0) :
    out.pivots = Module.finrank K V := by
  let comb := Fintype.linearCombination K out.nativeColumn
  have hc (v : Fin (n-out.pivots) → K) : comb v = ∑ j, v j • out.nativeColumn j :=
    Fintype.linearCombination_apply _ _ _
  have hm (j : Fin (n-out.pivots)) : out.nativeColumn j ∈ f.ker :=
    (hker _).mp (PrimeFieldFactorization.RiemannRoch.affineModular_native_mem T hn out ok j)
  let E : (Fin (n-out.pivots) → K) →ₗ[K] f.ker :=
    comb.codRestrict _ (fun v => by
      rw [hc]
      exact f.ker.sum_mem fun j _ => f.ker.smul_mem _ (hm j))
  have hE : Function.Bijective E := by
    constructor
    · intro a b hab
      have eq := congrArg Subtype.val hab
      change comb a = comb b at eq
      have ha := (E a).property
      change f (comb a) = 0 at ha
      obtain ⟨c,_,hu⟩ := (buildFirstPassKernel_native_exact T hn out ok _).mp ((hker _).mpr ha)
      exact (hu a (hc a)).trans (hu b (eq.trans (hc b))).symm
    · intro z
      have hz := z.property
      change f (z : Fin n → K) = 0 at hz
      obtain ⟨a,ha,_⟩ := (buildFirstPassKernel_native_exact T hn out ok _).mp ((hker _).mpr hz)
      exact ⟨a,Subtype.ext ((hc a).trans ha.symm)⟩
  have hk : Module.finrank K f.ker = n-out.pivots := by
    rw [← (LinearEquiv.ofBijective E hE).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hbound : out.pivots ≤ n := by
    have H := Fintype.card_congr (Equiv.ofBijective out.colMap
      (buildFirstPassKernel_exact T hn out ok).2.1)
    change Fintype.card (Fin out.pivots ⊕ Fin (n-out.pivots)) = Fintype.card (Fin n) at H
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at H
    omega
  have H := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective hsurj).finrank_eq,hk,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at H
  omega

end
end PrimeFieldFactorization.NativeKernel

namespace PrimeFieldFactorization.RiemannRoch

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "A" => K[X]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (c : K[X])
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "M" => firstRoundedCommonModulus (q := q) c t
local notation "W" => (Polynomial.natDegree (firstRoundedCommonModulus (q := q) c t))
local notation "N" => firstRoundedSize q (Polynomial.natDegree (firstRoundedCommonModulus (q := q) c t))

/-- The same finite padded coefficient vector maps onto any affine
quotient containing M times every original chart row. -/
def firstRoundedQuotientColumn (I : Ideal B) :
    (Fin N → K) →ₗ[K] (B ⧸ I) :=
  (Ideal.Quotient.mkₐ K I).toLinearMap.comp (firstRoundedLiftColumn D hs hq t c)

theorem firstRoundedQuotientColumn_surjective (hc : c.Monic) (I : Ideal B)
    (hM : ∀ x : B, algebraMap A B M * x ∈ I) :
    Function.Surjective (firstRoundedQuotientColumn D hs hq t c I) := by
  intro v
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  let r := firstRoundedRemainder D hs hq t c x
  let z := firstRoundedPad (firstRoundedRemainderWord D hs hq t c x)
  have hz : firstRoundedLiftColumn D hs hq t c z = r := by
    change firstRoundedLift D hs hq t c (firstRoundedTake (firstRoundedPad _)) = _
    rw [firstRoundedTake_pad, firstRoundedLift_remainderWord D hs hq t c hc]
  let u := (b₀).equivFun.symm (fun k => (b₀).repr x k /ₘ M)
  have he : x = r + M • u := by
    apply (b₀).equivFun.injective
    funext k
    simp only [map_add,Pi.add_apply, map_smul, Pi.smul_apply, u, r, firstRoundedRemainder,
      LinearEquiv.apply_symm_apply, smul_eq_mul]
    exact (modByMonic_add_div _ _).symm
  refine ⟨z,?_⟩
  change Ideal.Quotient.mk I (firstRoundedLiftColumn D hs hq t c z) = Ideal.Quotient.mk I x
  rw [hz,Ideal.Quotient.mk_eq_mk_iff_sub_mem,he,sub_add_eq_sub_sub,sub_self,zero_sub]
  exact I.neg_mem (by simpa only [Algebra.smul_def] using hM u)

variable [DecidableEq K] [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]

/-- Colength is read from the exact elimination's returned pivot count. -/
theorem firstRoundedKernel_pivots_colength (hc : c.Monic) (ht : F.IsRoot t)
    (g : B) (h : Lˣ) (hr : algebraMap B L g = algebraMap A L c * (h : L))
    (out : FirstPassKernel K N) (ok : runFirstRoundedKernel D hs hq t c g = some out) :
    out.pivots = Module.finrank K (B ⧸ effectiveAffineIdeal
      (roundedOrbitExponents (postNormOrbitMaximum D
        (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))) := by
  let I := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D
    (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))
  let f := firstRoundedQuotientColumn D hs hq t c I
  let T := firstRoundedCoefficientMatrix D hs hq t c g
  let p := firstRoundedSize_pos q W
  have ok' : buildFirstPassKernel T p = some out := ok
  have hsurj := firstRoundedQuotientColumn_surjective D hs hq t c hc I
    (fun x => firstRoundedOrbit_contains_modulus D hs hq t ht g x c hc.ne_zero h hr)
  apply firstPassKernel_pivots_eq_finrank T p out ok' f hsurj
  intro z
  change T.mulVec z = 0 ↔ Ideal.Quotient.mk I (firstRoundedLiftColumn D hs hq t c z) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact firstRoundedCoefficientMatrix_authentic D hs hq t c hc ht g h hr z

theorem firstRoundedIssuedKernel_pivots_colength (ht : F.IsRoot t) (h : Lˣ)
    (out : FirstPassKernel K (firstRoundedSize q
      ((firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t).natDegree)))
    (ok : runFirstRoundedIssuedKernel D hs hq t h = some out) :
    out.pivots = Module.finrank K (B ⧸ effectiveAffineIdeal
      (roundedOrbitExponents (postNormOrbitMaximum D
        (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)))) :=
  firstRoundedKernel_pivots_colength D hs hq t _ (firstRoundedReadDen_monic _) ht _ h
    (firstRoundedReadNum_exact D hs hq _) out ok

end
end PrimeFieldFactorization.RiemannRoch
