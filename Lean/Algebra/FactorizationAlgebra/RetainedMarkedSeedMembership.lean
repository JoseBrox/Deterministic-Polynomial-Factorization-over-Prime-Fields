import FactorizationAlgebra.RetainedMountedOwnerSeal

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseRefreshFinal

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- The literal marked finish places every returned generator in the
selected prime power. Only containment is needed: the incoming bank
does not have to span a supplied ideal, and no norm is used. -/
theorem finish_marked_mem (hn : 1 < Q) (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (t : K) (ht : F.IsRoot t) (pre : DensePivotRun.State K Q u) (shift : J → ℕ)
    (out : DensePivotRun.State K Q (width (DenseRefreshMarked.width u s) shift))
    (credit : ℕ) (inf : ℤ)
    (hFinish : finish f t pre shift = some (out,credit,inf)) (j : J) :
    DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows out j) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ DenseOrbitTarget.markedPower pre := by
  obtain ⟨pkt,hPkt,hPower,hColumns⟩ := DenseRefreshMarked.build_exact f t pre
  obtain ⟨v,k,hRun,_,_,_,_,hSpan,_⟩ :=
    DensePivotRun.run_exact shift (words pkt shift) (words_key pkt shift)
  have he : (v,k,infinityCoeff pre) = (out,credit,inf) := by
    apply Option.some.inj
    simpa [finish,hPkt,run_exact,hRun] using hFinish
  have heq : v = out := congrArg Prod.fst he
  subst v
  have hr : pkt.power.val = DenseOrbitTarget.markedPower pre := hPower
  let I : Ideal B := (markedAffineCenter (q := Q) hs t ht).asIdeal ^ pkt.power.val
  let U : Submodule A (J → A) := (I.restrictScalars A).comap (β).equivFun.symm.toLinearMap
  have hb (a : J) : (β) a = (β) (⟨1,hn⟩ : J)^a.val := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [map_pow,affineMonomialBasis_value,affineMonomialBasis_value,pow_one]
  have hPair : I =
      Ideal.span {algebraMap A B (X-C t),(β) pkt.power} := by
    rw [show I = (markedAffineCenter (q := Q) hs t ht).asIdeal ^ pkt.power.val from rfl,
      DenseRefreshMarked.mark_power_pair D hs hq hn t ht pkt.power.val pkt.power.isLt.le,
      ← hb pkt.power]
  have hContain : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words pkt shift)) ≤ U := by
    rw [words_read,StreamingPivotBank.spanList]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    change DenseRefreshMod.read D hs hq (pkt.columns (index i)) ∈ I
    rw [hColumns]
    rcases hIdx : index i with ⟨b,a⟩
    cases b
    · rw [DenseRefreshMarked.product_linear D hs hq]
      apply Ideal.mul_mem_right
      rw [hPair]
      exact Ideal.subset_span (by simp)
    · rw [DenseRefreshMarked.product_fold D hs hq f hf]
      apply Ideal.mul_mem_right
      rw [hPair]
      exact Ideal.subset_span (by simp)
  have hJ : DensePivotIdeal.bankColumn out j ∈ StreamingPivotBank.spanList
      (DensePivotRun.revealInputs (words pkt shift)) :=
    hSpan ▸ Submodule.subset_span (Set.mem_range_self j)
  have H := hContain hJ
  change (β).equivFun.symm (DensePivotIdeal.bankColumn out j) ∈ I at H
  rw [← hr]
  simpa only [I,DenseRefreshMod.read,DenseRefreshPivot.rows_read] using H

/-- Read the same containment directly from an actual mounted owner
seal. The packed exponent and bank are the ones returned by that seal. -/
theorem sealOwner_marked_mem {l : ℕ} (hn : 1 < Q) (f : DenseMaskRow K s)
    (hf : denseCertificatePolynomial f = F) (ζ : K) (t : K) (ht : F.IsRoot t)
    (w : J × J → ℕ)
    (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w)
    (h : MountedOwnerSeal.sealOwner F f ζ d t w data = some cell) (j : J) :
    DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows cell.2.seed j) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ cell.2.r := by
  unfold MountedOwnerSeal.sealOwner at h
  obtain ⟨out,hFinish,hCell⟩ := Option.map_eq_some_iff.mp h
  subst cell
  unfold FinishedFieldHandoff.finish at hFinish
  obtain ⟨⟨seed,spare,inf⟩,hBank,hOut⟩ := Option.map_eq_some_iff.mp hFinish
  subst out
  exact finish_marked_mem D hs hq hn f hf t ht _ _ seed spare inf hBank j

end
end DenseRefreshFinal
end PrimeFieldFactorization.RiemannRoch
