module

public import FactorizationAlgebra.RetainedBottomPairNormal
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The original owner-zero lift has second coordinate the one-sheet
seed. A nontrivial verified principal correction may be retained
and the normalization may read at a different original mark. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.BottomPairNormalF7

open FirstMarkPositiveF7

noncomputable section

local instance bottomPairF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance bottomPairF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance bottomPairF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance bottomPairF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "η" => terminalInfinitySeed D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "Z" => divD a + firstRamificationLift hsep 0 ht

theorem original_lift_with_real_principal :
    divD (initialLambdaUnit D a) = lam Z - η ∧
    ∃ (g : Lfˣ) (Ω : V) (c : F.roots.toFinset → ℤ),
      Ω ∈ FixedPairPrincipal.infinityLattice F (2+1) ∧
      Z = divD g+Ω+∑ i : F.roots.toFinset, c i • firstRamificationLift hsep i.val (firstMarkReferenceRoot D i) ∧
      η = lam Ω+(∑ i : F.roots.toFinset, c i) • η := by
  have he : divD (initialLambdaUnit D a) = lam Z - η := by
    change coverPrincipalFinsupp D (initialLambdaUnit D a) = _
    rw [initialLambdaUnit_divisor D a,map_add,firstRamificationLift_lambda D,add_sub_cancel_right]
  have hD : splitCoverDivisorDegree Z = 0 := by
    rw [map_add,splitCoverDegree_principal D,zero_add]
    change splitCoverDivisorDegree (postNormMark hsep 0 ht-(Finsupp.single (.inr 0) 1 : V)) = 0
    rw [map_sub,postNormMark_degree D h3 (splitInfinity_primitive D)]
    change 1-(Finsupp.single (.inr 0) (1:ℤ) : V).sum (fun p c => coverPlaceDegree p * c) = 0
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  have hOne : F.IsRoot (1 : k) := by simp [IsRoot,F,eval_pow]
  exact ⟨he,BottomPairNormal.lambda_one_pair_normalForm D hsep hsplit 1 hOne _
    η hD (IssuedLevelPair.seed_mem D) (initialLambdaUnit D a) he⟩

end
end PrimeFieldFactorization.RiemannRoch.BottomPairNormalF7
