module

public import FactorizationAlgebra.RetainedLevelDeckOrbit
public import FactorizationAlgebra.RetainedIssuedLevelPairF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelDeckOrbitF7
noncomputable section

open FirstMarkPositiveF7 FirstAlternateF7 IssuedLevelPair

local instance levelOrbitSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance levelOrbitThreePrime : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local instance levelOrbitIrreducible : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance levelOrbitFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance levelOrbitGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "η" => terminalInfinitySeed D
local notation "W" => alternateRoundedSigned
local notation "LC" => LevelClass D 3
local notation "R" => AddMonoid.End (LevelClass D 3)

theorem seed_at_owner : η (.inr (0:Fin (2+1))) = -1 := by
  rw [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
  change (Finsupp.single (.inr (0:Fin (2+1))) (1:ℤ) : SplitCoverDivisor F (2+1))
      (.inr ((finRotate (2+1)).symm 0)) -
    (Finsupp.single (.inr (0:Fin (2+1))) (1:ℤ) : SplitCoverDivisor F (2+1)) (.inr 0) = -1
  have H : (Sum.inr ((finRotate (2+1)).symm 0) : CoverPrincipalPlace F (2+1)) ≠ .inr 0 :=
    fun h => (by decide : (finRotate (2+1)).symm (0:Fin (2+1)) ≠ 0) (Sum.inr.inj h)
  rw [Finsupp.single_eq_of_ne H,Finsupp.single_eq_same,zero_sub]

/-- On the genuinely issued level-three owner-zero F7 pair, the
second divisor is nonzero at its original infinity sheet. Its full
class deck orbit vanishes and the same class satisfies the integral
3/lambda² factorization. No nonzero-class claim is made. -/
theorem actual_owner_orbit_and_scalar :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (c : numerator D 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
      old.roots = #v[1,6,1] ∧ c.val.2 (.inr (0:Fin (2+1))) = -1 ∧
      let x : LC := QuotientAddGroup.mk' (levelRelations D 3) c
      (∑ j ∈ Finset.range (2+1), (LevelDeckOrbit.classDeck D 3)^j) x = 0 ∧
      ∃ P : ℤ[X], (LevelDeckOrbit.classLambda D 3^2 *
        P.eval₂ (Int.castRingHom R) (LevelDeckOrbit.classDeck D 3)) x = 3 • x := by
  obtain ⟨old,G,row,c,hRun,hRoots,hRead,hNorm,hc,hSigned,hClass⟩ :=
    IssuedLevelPairF7.actual_owner_zero_level_three
  let x : LC := QuotientAddGroup.mk' (levelRelations D 3) c
  have hOrbit := DFunLike.congr_fun (LevelDeckOrbit.orbit_sum_zero D h3 hsep hsplit 3) x
  have hC : c.val.2 (.inr (0:Fin (2+1))) = -1 := by rw [hc,seed_at_owner]
  obtain ⟨P,hP⟩ := LevelDeckOrbit.prime_scalar_factor D h3 hsep hsplit 3
  have H := DFunLike.congr_fun hP x
  refine ⟨old,c,hRun,hRoots,hC,hOrbit, P,?_⟩
  simpa only [AddMonoid.End.natCast_apply] using H

end
end PrimeFieldFactorization.RiemannRoch.LevelDeckOrbitF7
