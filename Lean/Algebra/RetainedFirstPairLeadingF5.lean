module

public import FactorizationAlgebra.RetainedFirstPairLeading
public import RetainedFirstPairAssemblyF5

/-! The genuine F25 scheduled first ingress with both root-list-free
tables, and a small executable F7 leading-only affine probe. Neither
fixture evaluates the large shared normalizer's selected branch. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FirstPairLeadingF5

open FirstNativePhaseF5 FirstPairAssemblyF5 ScheduledFirstWindow ScheduledFirstOwners
open FirstPairLeading

local instance pairLeadingFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance pairLeadingThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
noncomputable local instance pairLeadingFintype : Fintype E := Fintype.ofFinite E
noncomputable local instance pairLeadingDecEq : DecidableEq E := Classical.decEq E

set_option maxHeartbeats 1300000 in
theorem actual_no_owner_ingress (ζ : E) (hζ : IsPrimitiveRoot ζ (2+1)) :
    let c := ctx ζ hζ
    ∃ inputs, MountedOwnerLoop.prepareFirst c = some inputs ∧
      run c.F c.cover 5 25 c.d c.zeta c.order c.alpha =
      MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start := by
  let S := original ζ hζ
  let c := ctx ζ hζ
  obtain ⟨inputs,H,_⟩ := actual_first_ingress ζ hζ
  change MountedOwnerLoop.prepareFirst c = some inputs at H
  have Each := (MountedOwnerTraverse.traverse_exact _ _).mp H
  have hp : S.source.map (algebraMap k E) = ∏ j, (X-C (tp j)) := base_product
  refine ⟨inputs,H,?_⟩
  change run F f 5 25 1 (chart S).zeta c.order (chart S).alpha =
    MountedOwnerNormalize.run F f (chart S).zeta (owner S tp) inputs c.start
  exact run_exact f f_exact (by decide) hmonic (lifted_separable S) hdeg (by decide) he fallback
    c.order 1 (chart S).zeta (chart S).alpha (owner S tp) (mapped_label_product S tp hp)
    25 inputs exact_card.symm (algebraMap k E) (show G.map _ = F from rfl) hsplit Each c.start

theorem actual_deck_no_owner_ingress :
    ∃ ζ : E, ∃ hζ : IsPrimitiveRoot ζ (2+1),
      let c := ctx ζ hζ
      ∃ inputs, MountedOwnerLoop.prepareFirst c = some inputs ∧
        run c.F c.cover 5 25 c.d c.zeta c.order c.alpha =
        MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start := by
  obtain ⟨ζ,hζ⟩ := deck_exists
  exact ⟨ζ,hζ,actual_no_owner_ingress ζ hζ⟩

local instance pairLeadingSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Grade one, column two and sheet zero of X³−X has a genuinely
moving first Laurent residue. This tests only the leading packet,
not the e>1 phase rule on F7. -/
def moving : Sample (ZMod 7) :=
  samples (by decide : 1 < 2+1) (![0,6,0,1] : DenseMaskRow (ZMod 7) 4) 1 2
    (fun j => (2 : ZMod 7)⁻¹^j.val) (1,2) 0

set_option maxHeartbeats 900000 in
theorem moving_values : moving.ok = true ∧ moving.values = (0,1) := by
  decide +kernel

end PrimeFieldFactorization.RiemannRoch.FirstPairLeadingF5
