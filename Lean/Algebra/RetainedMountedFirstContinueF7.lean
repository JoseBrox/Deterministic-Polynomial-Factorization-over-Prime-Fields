module

public import FactorizationAlgebra.RetainedMountedFirstContinue
public import RetainedMountedFirstSolveF7
public import FactorizationAlgebra.RetainedFirstAlternateF7SecondN4

/-! The original mounted first run, rather than an independently
prepared seed, supplies the literal next target and all its rows.
The genuine second witness is used only after proving target equality. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstContinueF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open DenseReducedGradesF7 (alphaWords alphaWords_exact)

local instance mountedContinueF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedContinueF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedContinueF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedContinueF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2600000 in
/-- The selected first roots are [1,6,1]. Its own ordered pre-bank
produces the second actual nonmonic target and all three grades; the
unchanged second runner reaches [1,1,6] on exactly that target. -/
theorem alternate_first_to_second :
    ∃ old first x p ker pre spare out target,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some old ∧ old.roots = #v[1,6,1] ∧
      MountedFirstContinue.run F alternatePort (by decide : 1 < Q) fRows (2 : k) 1 alphaWords 0 tp =
        some ⟨⟨⟨first,x,p⟩,ker,pre,spare⟩,out,0,target⟩ ∧
      φ target = alternateNextNormPolynomial ∧
      ∃ (second : DenseReducedN4Leading.Input k Q 3 4), ∃ y raw ker₂ pre₂ spare₂,
        MountedFirstContinue.runBoth F alternatePort (by decide : 1 < Q) fRows (2 : k) 1 alphaWords 0 tp =
          some ⟨⟨⟨first,x,p⟩,ker,pre,spare⟩,⟨out,0,target,second,⟨(y,raw),ker₂,pre₂,spare₂⟩⟩⟩ ∧
        second.finite.roots = #v[1,1,6] ∧ second.finite.rows = out.rows ∧ second.finite.stages = 2 := by
  obtain ⟨old,first,x,p,ker,pre,spare,A₀,_,_,_,out,r,target,hOld,_,hRun,hAfin,had,_,hOut,
    _,hSel,hInf,hEff,hSem,hStages,_,hR,hTarget,hg,hDiv⟩ :=
    MountedFirstContinue.run_exact D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide)
      alternateMarkedRoot tp F_prod hp (by decide : Odd Q) hsplit (by decide) E₀ a a_N0 a_norm
  obtain ⟨prior,hPrior,hRoots,_,_,hu⟩ := alternateFirstIssued_exactVectorUnit
  have he : prior = old := Option.some.inj (hPrior.symm.trans hOld)
  subst prior
  obtain ⟨_,hR₀,hLift⟩ := alternateRounded_exact old.unit hu
  change r = (nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD old.unit))).toNat at hR
  have hr : r = 0 := by simpa [hR₀] using hR
  rw [hr] at hRun hOut hR
  change algebraMap k[X] Kb (φ target) = nextNormTargetFromReached D hsep h3 0 ht
    (postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E old.unit) at hTarget
  have hExact : φ target = alternateNextNormPolynomial := by
    apply RatFunc.algebraMap_injective k
    exact hTarget.trans (by rw [hLift,alternateRounded_exactTarget old.unit hu])
  have ha : Algebra.norm Kb (alternateVectorUnit : Lf) = algebraMap k[X] Kb (φ target) := by
    rw [hExact]
    exact alternateVector_exact_norm
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨second,_,y,raw,ker₂,pre₂,spare₂,_,_,hSecond,hRead,_,hRows,hStages',_⟩ :=
    MountedReachedN4.run_exact D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide)
      tp hp (by decide : Odd Q) hsplit F_prod hinj alternateMarkedRoot ht E A₀ old.unit hAfin had pre
      out 0 target hOut hSel hInf hSem hEff hg.ne_zero hDiv hR hTarget alternateVectorUnit ha
      (fun i : J => i.val*1)
  have hRoots₂ := Option.some.inj (hRead.symm.trans (alternateSecondRootTable target hExact))
  change MountedFirstContinue.run F alternatePort (by decide : 1 < Q) fRows (2 : k) 1 D.alpha 0 tp =
    some ⟨⟨⟨first,x,p⟩,ker,pre,spare⟩,out,0,target⟩ at hRun
  change MountedReachedN4.run (F := F) alternatePort (by decide : 1 < Q) fRows (2 : k) 1 D.alpha 0 tp pre
    (fun i : J => i.val*1) = some ⟨out,0,target,second,⟨(y,raw),ker₂,pre₂,spare₂⟩⟩ at hSecond
  rw [← alphaWords_exact] at hRun hSecond
  have hBoth := MountedFirstContinue.runBoth_exact_of_returns F alternatePort (by decide : 1 < Q)
    fRows (2 : k) 1 alphaWords 0 tp _ out 0 target second _ hRun hOut hSecond
  exact ⟨old,first,x,p,ker,pre,spare,out,target,hOld,hRoots,hRun,hExact,
    second,y,raw,ker₂,pre₂,spare₂,hBoth,hRoots₂,hRows,hStages'.trans hStages⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstContinueF7
