module

public import FactorizationAlgebra.RetainedMarkedNativeTowerTrace
public import FactorizationAlgebra.RetainedMarkedPivotFixture

/-! A kernel check of the actual mixed-pivot input to the shared
marked dispatcher and tower control. The pivot really runs on the
two original native roots. This is not a geometric post-norm frame
or a positive-depth regular N4 fixture. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

local instance markedNativeTowerF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "k" => ZMod 5
local notation "H" => (routedRankFixtureMarks : k[X])

def markedNativeTowerF5Reader : PrimeFieldScalarReader (K := k) 5 := ⟨id,by simp⟩

private theorem markedNativeTowerF5Reader_exact (g : k[X]) :
    readPrimeFieldPolynomial 5 markedNativeTowerF5Reader g = g := by
  unfold readPrimeFieldPolynomial
  exact sum_monomial_eq g

/-- This invokes the real pivot; no tag is supplied as fixture input.
The same native dispatcher is used by the post-first stage. Its
regular receiver is deliberately unavailable in this early test. -/
def markedNativeTowerF5Step (stage : ℕ) (_ : Unit → Unit) :
    Option (NativeMarkedTowerEarly k 5 ⊕ (ℕ × (Unit → Option (Unit × Unit)))) :=
  if stage = 0 then
    match runMarkedGreedyPivot H (!![X, 1; 0, 0] : MarkedMatrix k 2) with
    | .mixed r j a g c checks =>
      dispatchNativeMarkedStage 5 markedNativeTowerF5Reader (.rank r j a g c checks) (fun _ _ => none)
    | .regular _ => none
  else none

/-- The actual mixed first pivot of a split chart selects (X,X-1).
That native tag prevents both later stages, which otherwise fail. -/
theorem markedNativeTowerF5_actual_early :
    runNativeMarkedTowerCore 5 markedNativeTowerF5Step (fun _ => ()) 3 =
      some (.inl (0,.rank 0 0 X X (X-C 1) 1)) := by
  have H0 : runNativeMarkedTowerCore 5 markedNativeTowerF5Step (fun _ => ()) 1 =
      some (.inl (0,.rank 0 0 X X (X-C 1) 1)) := by
    change (markedNativeTowerF5Step 0 (fun _ => ())).bind _ = _
    simp only [markedNativeTowerF5Step,ite_true,resumed_rank_fixture_mixed,
      dispatchNativeMarkedStage,markedNativeTowerF5Reader_exact,Option.bind_some]
    rfl
  exact runNativeMarkedTowerCore_stops 5 markedNativeTowerF5Step (fun _ => ()) 1 2 _ H0

end
end PrimeFieldFactorization.RiemannRoch
