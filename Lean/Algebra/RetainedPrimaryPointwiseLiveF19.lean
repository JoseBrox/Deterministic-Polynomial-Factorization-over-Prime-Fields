module

public import FactorizationAlgebra.RetainedPrimaryPointwiseLive
public import RetainedPrimaryAnchoredDriveF19

/-! On the actual authenticated F19 first chart, reconstruct a single
aggregate from the same three individual signed witnesses. The continued
fixture is conditional on the real callback returning its bank vector. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPointwiseLiveF19
noncomputable section

open MountedOwnerLive (Live LiveAt)
open PrimaryWindowChart (chart Coeff source separable)
open PrimaryAnchoredDriveF19 (labels originalWord original_exact original_labels)
local instance pointwiseNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance pointwiseThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "A" => PrimaryPacketF19.first
local notation "K" => Coeff A 2
local notation "F" => source A 2
local notation "D" => chart A 2
local notation "L" => CoverFunctionField F (2+1)

local instance pointwiseCover : Fact (Irreducible (coverKummerPolynomial F (2+1))) :=
  PrimaryWindowChart.coverFact A 2
local instance pointwiseDim : FiniteDimensional (RatFunc K) L := PrimaryWindowChart.coverFiniteDim A 2
local instance pointwiseGal : IsGalois (RatFunc K) L := PrimaryWindowChart.coverGalois A 2

/-- The three original labels, in their literal order, give the
initial aggregate without a history or a selected branch premise. -/
theorem first_reference_aggregate :
    let e := PrimaryFirstOwners.ownerEquiv A labels original_labels
    Live D 0 (∑ i, firstMarkReferenceDividend D (separable A 2) (e.symm i)) := by
  let e := PrimaryFirstOwners.ownerEquiv A labels original_labels
  exact PrimaryPointwiseLive.of_product D (PrimaryAnchoredDrive.owners A 2 labels)
    (PrimaryWindowChart.labels A 2 labels original_labels) 0
    (fun i => firstMarkReferenceDividend D (separable A 2) (e.symm i))
    (fun i => MountedIndividualLive.reference_initial D (separable A 2) (e.symm i))

/-- The real first reply supplies the same bank dividends and chosen
units, not proposed replacements. The earlier aggregate proof in
the existing first receipt is deliberately not used. -/
theorem sealed_individual_aggregate (port : RetainedScalarRootPort K 3)
    (bank : MountedOwnerLoop.Banks K 2 4 3)
    (h : MountedOwnerLoop.first (PrimaryFirstOwners.callback A labels port originalWord (1 : Fin 3)) =
      some (.inr bank)) :
    ∃ W : Fin 3 → SplitCoverDivisor F 3,
      (∀ i, MountedOwnerSeal.RoundedBank D (separable A 2) (PrimaryWindowChart.tame A 2)
        (MountedOwnerSeal.aggregatePacket (bank i).2) (W i)) ∧
      (∀ i, LiveAt D (terminalInfinitySeed D) 1 (W i)) ∧ Live D 1 (∑ i, W i) := by
  let _ : Fact (Irreducible (coverKummerPolynomial (PrimaryFirstWindow.polynomial A) (2+1))) :=
    ⟨PrimaryFirstWindow.cover_irreducible A⟩
  obtain ⟨r,hR,hExact⟩ := PrimaryFirstOwners.first_issued A labels port originalWord original_exact
    (by decide) original_labels (1 : Fin 3)
  have he : r = .inr bank := Option.some.inj (hR.symm.trans h)
  subst r
  obtain ⟨W,unit,hBanks,_⟩ := hExact
  let e := PrimaryFirstOwners.ownerEquiv A labels original_labels
  have H (i : Fin 3) : LiveAt D (terminalInfinitySeed D) 1 (W i) :=
    MountedIndividualLive.first_edge D (separable A 2) (e.symm i) (W i) (unit i).unit
      (hBanks i).2.2.2.1
  exact ⟨W,fun i => (hBanks i).2.1,H,
    PrimaryPointwiseLive.of_product D (PrimaryAnchoredDrive.owners A 2 labels)
      (PrimaryWindowChart.labels A 2 labels original_labels) 1 W H⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPointwiseLiveF19
