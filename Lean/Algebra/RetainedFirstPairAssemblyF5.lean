module

public import FactorizationAlgebra.RetainedFirstPairAssembly
public import FactorizationAlgebra.RetainedScheduledFirstOwners
public import RetainedFirstNativePhaseF5

/-! A true first mounted owner traversal on the prescribed e=2 F25
chart. Its old finite/leading ingress is compared to the new direct
pair grid without evaluating a large nested interpreter or the
selector's branch. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstPairAssemblyF5

open FirstNativePhaseF5 ScheduledFirstWindow ScheduledFirstOwners
open FirstPairAssembly

local instance pairAssemblyFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance pairAssemblyThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
noncomputable local instance pairAssemblyFintype : Fintype E := Fintype.ofFinite E
noncomputable local instance pairAssemblyDecEq : DecidableEq E := Classical.decEq E

def native : Fin 3 → k := ![0,1,4]
noncomputable def tp : Fin 3 → E := fun j => algebraMap k E (native j)

theorem product : G = ∏ j, (X-C (native j)) := by
  rw [Fin.prod_univ_three]
  change X^3-X = (X-C (0:k)) * (X-C (1:k)) * (X-C (4:k))
  rw [show (4:k) = -1 by decide,map_zero,map_neg,map_one]
  ring

theorem hsep : G.Separable := by
  rw [product]
  exact separable_prod_X_sub_C_iff.mpr (by decide : ∀ i j : Fin 3, native i = native j → i=j)

theorem hsplit : G.Splits := by
  rw [product]
  exact Splits.prod (fun _ _ => Splits.X_sub_C _)

theorem base_product : G.map (algebraMap k E) = ∏ j, (X-C (tp j)) := by
  rw [product,Polynomial.map_prod]
  simp [tp]

theorem he : 1 < orderOf ((5 : ℕ) : ZMod (2+1)) := by
  change 1 < orderOf (5 : ZMod 3)
  rw [exact_order]
  decide

noncomputable def original (ζ : E) (hζ : IsPrimitiveRoot ζ (2+1)) : Original 5 2 1 E where
  source := G
  monic := (monic_X_pow 3).sub_of_left (by simp)
  separable := hsep
  splits := hsplit
  degree := by unfold G; rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  degree_pos := by decide
  odd := by decide
  base_rank := exact_rank.trans exact_order.symm
  zeta := ζ
  primitive := hζ
  mark := 1
  root := root_one

/-- Proof-only fallback for the unrelated nonnative cases of the old
scalar-port type. The authenticated first fibres never use it. -/
noncomputable def fallback : RetainedScalarRootPort E (2+1) := by
  classical
  refine ⟨fun c => if h : ∃ γ : E, γ^(2+1) = c then some h.choose else none,?_,?_⟩
  · intro c γ hrun
    split at hrun <;> rename_i h
    · rw [← Option.some.inj hrun]
      exact h.choose_spec
    · cases hrun
  · intro c _ hc
    exact ⟨hc.choose,dite_eq_left hc⟩

noncomputable def policy : RetainedScalarRootPort E (2+1) :=
  compatiblePolicy (p := 5) (by decide : (2+1).Prime) he fallback

noncomputable def ctx (ζ : E) (hζ : IsPrimitiveRoot ζ (2+1)) :
    MountedOwnerLoop.Chart E 2 4 3 :=
  callbackChart (original ζ hζ) tp policy f 0

set_option maxHeartbeats 1300000 in
/-- The actual old first prepare succeeds on the original labels.
The new entry reaches the same old bounded normalizer observation.
Neither run's selected/rank/empty tag is numerically identified. -/
theorem actual_first_ingress (ζ : E) (hζ : IsPrimitiveRoot ζ (2+1)) :
    let c := ctx ζ hζ
    ∃ inputs, MountedOwnerLoop.prepareFirst c = some inputs ∧
      run c.F c.cover 5 25 c.d c.zeta c.order c.alpha c.owner =
      MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start := by
  let S := original ζ hζ
  let c := ctx ζ hζ
  have hp : S.source.map (algebraMap k E) = ∏ j, (X-C (tp j)) := base_product
  obtain ⟨inputs,H,_⟩ := ScheduledFirstOwners.prepare_first S tp policy f f_exact (by decide) hp 0
  change MountedOwnerLoop.prepareFirst c = some inputs at H
  have Each := (MountedOwnerTraverse.traverse_exact _ _).mp H
  refine ⟨inputs,H,?_⟩
  change run F f 5 25 1 (chart S).zeta c.order (chart S).alpha (owner S tp) =
    MountedOwnerNormalize.run F f (chart S).zeta (owner S tp) inputs c.start
  exact run_exact f f_exact (by decide) hmonic (lifted_separable S) hdeg (algebraMap k E) rfl hsplit
    (by decide) he fallback c.order 1 (chart S).zeta (chart S).alpha (owner S tp)
    (mapped_label_product S tp hp) 25 exact_card.symm inputs Each c.start

theorem actual_deck_ingress :
    ∃ ζ : E, ∃ hζ : IsPrimitiveRoot ζ (2+1),
      let c := ctx ζ hζ
      ∃ inputs, MountedOwnerLoop.prepareFirst c = some inputs ∧
        run c.F c.cover 5 25 c.d c.zeta c.order c.alpha c.owner =
        MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start := by
  obtain ⟨ζ,hζ⟩ := deck_exists
  exact ⟨ζ,hζ,actual_first_ingress ζ hζ⟩

end PrimeFieldFactorization.RiemannRoch.FirstPairAssemblyF5
