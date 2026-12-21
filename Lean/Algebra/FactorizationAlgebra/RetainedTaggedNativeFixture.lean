module

public import FactorizationAlgebra.RetainedTaggedNativeDriver
public import FactorizationAlgebra.RetainedMarkedNativeTowerF5
public import FactorizationAlgebra.RetainedMarkedNativeTowerF7

/-! Kernel fixtures for the actual shared continuation. F5 runs the
existing genuine greedy mixed pivot and preserves the exact early tag;
the F7 actual first post-norm W reaches the regular receiver unchanged
at the zero-depth boundary. These do not assert acquired compact marked
frames, a positive-depth F7 run, or a full canonical F7 factorization. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

local instance taggedFixturePrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The genuine F5 pivot is not conjured by the outer tagged fixture.
The actual early output is copied by the very same continuation used
in the acquired driver, despite the deliberately unavailable receiver. -/
theorem taggedNativeF5_early_handoff :
    finishMarkedNativeTower (runNativeMarkedTowerCore 5 markedNativeTowerF5Step (fun _ => ()) 3)
      (fun _ _ => (none : Option Unit)) =
      some (.inl (0,.rank 0 0 X X (X-C 1) 1)) :=
  finishMarkedNativeTower_early _ _ markedNativeTowerF5_actual_early

/-- The preserved guard of that exact reached F5 tag gives both original
root predicates, not just an equal-looking pair of degree-one words. -/
theorem taggedNativeF5_early_original_labels :
    NativeMarkedEarlyValid (K := ZMod 5) 5 routedRankFixtureMarks
      (.rank 0 0 X X (X-C 1) 1) := by
  let H : (ZMod 5)[X] := routedRankFixtureMarks
  have hh : H = X*(X-C 1) := rfl
  have hM : H.Monic := by rw [hh]; exact monic_X.mul (monic_X_sub_C 1)
  have hPro : ProperSplit H X (X-C 1) :=
    properSplit_of_hit_miss hM monic_X hh.symm (a := 0) (b := 1)
      (by simp) (by simp) (by simp [hh])
  refine ⟨hPro,?_,⟨0,by simp [routedRankFixtureMarks]⟩,⟨1,by simp [routedRankFixtureMarks]⟩⟩
  intro x hx
  have hu : x = 0 ∨ x = 1 := by
    change H.eval x = 0 at hx
    rw [hh,eval_mul,eval_X,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hx
    exact hx
  rcases hu with rfl | rfl <;> simp

end
end PrimeFieldFactorization.RiemannRoch

namespace PrimeFieldFactorization.TaggedNativeFixtureF7
open FirstMarkPositiveF7 MarkedNativeTowerF7 RiemannRoch
noncomputable section

local instance taggedFixturePrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance taggedFixtureF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance taggedFixtureF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance taggedFixtureF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

/-- The real first norm's rounded W reaches the same regular dispatch
without substituting an independent start. This is only the actual
regular boundary, not a manufactured complete canonical trace. -/
theorem taggedNativeF7_regular_boundary :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3) (W : V),
      runFirstMarkPostNorm D hsep h3 port tp F_prod hp fi₀ = some (out,W) ∧
      let start : F.roots.toFinset → V :=
        fun i => if i = fi₀ then W else firstMarkReferenceDividend D hsep i
      finishMarkedNativeTower
        (runPostFirstMarkedNativeTower 7 D hsep h3 tp hp reader noPrepare start 0)
          (fun tr _ => some (tr.level 0 fi₀)) = some (.inr W) ∧
      E = principalLambda (AddEquiv.toAddMonoidHom deckD) W + divD out.unit := by
  obtain ⟨out,W,hFirst,hTower,hSigned⟩ := genuine_first_boundary
  obtain ⟨tr,hRun,hRead⟩ := hTower
  refine ⟨out,W,hFirst,?_,hSigned⟩
  rw [finishMarkedNativeTower_regular _ _ hRun]
  simp [hRead]

end
end PrimeFieldFactorization.TaggedNativeFixtureF7
