module

public import FactorizationAlgebra.RetainedMarkedGreedyPivot

/-! Exact original mark fixture for a mixed rank pivot. -/
@[expose] public section

open scoped Polynomial Matrix
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

@[local instance] theorem routedRankFixturePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F₅ := ZMod 5
def routedRankFixtureMarks : F₅[X] := X * (X-C 1)
def routedRankFixturePivot : MarkedMatrix F₅ 2 := !![1, 1; 1, 1+X]

/-- At the two genuine marks the first pivot is 1. The updated word, not
an original entry, is exactly X at the second candidate. -/
theorem restored_rank_fixture_updated_word :
    markedPivotMatrix routedRankFixtureMarks routedRankFixturePivot 0 0 1 1 1 = X %ₘ routedRankFixtureMarks := by
  simp [markedPivotMatrix,routedRankFixturePivot]

/-- The actual active rank controller returns the original marked factor pair.
This fixture starts with a mixed first pivot, so it does not pretend to replay
the historical two-test fixture. -/
theorem resumed_rank_fixture_mixed :
    runMarkedGreedyPivot routedRankFixtureMarks (!![X, 1; 0, 0] : MarkedMatrix F₅ 2) =
      .mixed 0 0 X X (X-C 1) 1 := by
  have Hgd : normalize (EuclideanDomain.gcd routedRankFixtureMarks (X : F₅[X])) = X := by
    conv_rhs => rw [← monic_X.normalize_eq_self]
    apply normalize_eq_normalize_iff.mpr
    exact ⟨EuclideanDomain.gcd_dvd_right _ _,EuclideanDomain.dvd_gcd ⟨_,rfl⟩ dvd_rfl⟩
  have Hn : (X : F₅[X]) ≠ routedRankFixtureMarks := by
    intro E
    have H := congrArg (eval (1 : F₅)) E
    simp [routedRankFixtureMarks] at H
  have HG : markedGuard routedRankFixtureMarks (X : F₅[X]) = .mixed X (X-C 1) := by
    unfold markedGuard
    dsimp only
    rw [Hgd,ite_eq_right Hn,ite_eq_right (by simpa only [C_1] using (X_ne_C (1 : F₅)))]
    rw [routedRankFixtureMarks,mul_divByMonic_cancel_left _ monic_X]
  simp [runMarkedGreedyPivot,markedGreedyLoop,markedScanColumn,HG,List.finRange_succ]

end
end PrimeFieldFactorization.RiemannRoch
