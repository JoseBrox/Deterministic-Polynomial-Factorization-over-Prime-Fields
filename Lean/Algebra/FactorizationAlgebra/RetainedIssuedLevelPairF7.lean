module

public import FactorizationAlgebra.RetainedIssuedLevelPair
public import FactorizationAlgebra.RetainedMountedOwnerLiveF7
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! The genuine F7 owner-zero reached divisor has its own live seed.
The exact Hasse-issued next norm and its explicit witness enter the
restricted level-three class, not an all-owner positive run. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedLevelPairF7

open FirstMarkPositiveF7 FirstAlternateF7 IssuedLevelPair

noncomputable section

local instance issuedLevelPairF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedLevelPairF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedLevelPairF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedLevelPairF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "W" => alternateRoundedSigned
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "η" => terminalInfinitySeed D

set_option maxHeartbeats 1700000 in
theorem actual_owner_zero_level_three :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (G : k[X]) (row : DenseMaskRow k (G.natDegree+1))
      (c : numerator D 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
      old.roots = #v[1,6,1] ∧
      readRoundedHasseTarget (roundedHasseDense F) (roundedHasseDense G) 0 0 = some row ∧
      Algebra.norm Kb (alternateVectorUnit : Lf) =
        algebraMap k[X] Kb (denseCertificatePolynomial row) ∧
      (c.val).2 = η ∧ W = λ₀ (c.val).1 + divD alternateVectorUnit ∧
      toAmbient D 3 (QuotientAddGroup.mk' (levelRelations D 3) c) =
        QuotientAddGroup.mk' (FixedPairPrincipal.relations D 3) c.val := by
  obtain ⟨old,_,hRun,hRoots,_,_,_,_,_,e,b,_,row,hRead,hRow⟩ := alternateFirstIssued_exactHasseTarget
  let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLive,_⟩ := MountedOwnerLiveF7.actual_owner_zero_two_edges
  let target := algebraMap k[X] Kb (denseCertificatePolynomial row)
  have hn : Algebra.norm Kb (alternateVectorUnit : Lf) = target := by
    dsimp only [target]
    rw [hRow]
    exact alternateVector_exact_norm
  let b₀ := Units.mk0 (coverPolynomial F (2+1) alternateNextNormPolynomial)
    (basePolynomial_map_ne_zero alternateNextNormPolynomial_ne_zero)
  have hb₀ : (b₀ : Lf) = algebraMap Kb Lf target := by
    dsimp only [target]
    rw [hRow]
    rfl
  have he : W = λ₀ alternateNextInfinityFrame + divD alternateVectorUnit := by
    rw [alternateNextInfinityFrame_exact,alternateRoundedSigned,add_comm]
  have hO : postNormPrefix D W (2+1) = divD b₀ := by
    rw [he]
    change nextNormOrbitSumHom D (λ₀ alternateNextInfinityFrame + divD alternateVectorUnit) = _
    rw [map_add]
    change postNormPrefix D (λ₀ alternateNextInfinityFrame) (2+1) +
      postNormPrefix D (divD alternateVectorUnit) (2+1) = _
    rw [postNormPrefix_lambda,postNormDeck_period,sub_self,zero_add,reachedNorm_divisor D _ _ (by rw [hb₀,hn])]
  obtain ⟨c,hc,hSigned,hClass⟩ := admit_norm D hsep 3 (by decide) 0 ht W hLive
    target alternateVectorUnit b₀ hn hb₀ hO
  exact ⟨old,G,row,c,hRun,hRoots,hRead,hn,congrArg Prod.snd hc,by rw [hc]; exact hSigned,
    toAmbient_mk D 3 c⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedLevelPairF7
