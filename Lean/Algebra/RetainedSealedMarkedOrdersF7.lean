module

public import FactorizationAlgebra.RetainedSealedMarkedOrders
public import FactorizationAlgebra.RetainedMountedFirstLiveF7
public import FactorizationAlgebra.RetainedFirstAlternateF7Rounded

/-! The actual owner-zero F7 first word and seal give all three marked
orders in their original chart. This is not a full scheduled round. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SealedMarkedOrdersF7
noncomputable section

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows weights)
open MountedOwnerWrapF7 (packControl)

local instance markedOrdersSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance markedOrdersIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance markedOrdersFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance markedOrdersGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "Q" => (2+1)
local notation "sh" => (MountedOwnerSeal.shift 2 1)

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1500000 in
/-- The selected r=0 and the other marks' orders are certified on the
same low-width sealed bank from the genuine first owner-zero call. -/
theorem first_actual_mark_orders :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (W : V)
      (w : (Fin Q × Fin Q) → ℕ)
      (data : MountedFirstShared.Received k 2 4 F w sh)
      (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
      MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
      old.roots = #v[1,6,1] ∧ cell.2.selected = 0 ∧ cell.2.r = 0 ∧
      SealedMarkedOrders.Exact hsep cell.2 W ∧
      ∀ (x : k) (hx : F.IsRoot x), W (.inl (markedAffineCenter (q := Q) hsep x hx)) = 0 := by
  have H := MountedFirstSharedF7.first_issued_owner_refresh
  have hw : weights = sh := by
    funext j
    simp [weights,MountedOwnerSeal.shift]
  rw [hw] at H
  obtain ⟨input,_,_,x,data,_,_,hRecv,hData⟩ := H
  let w := MountedFirstSolve.width input
  obtain ⟨cell,old,W,hCell,hStep,hSigned,_,hBank,_⟩ := MountedFirstLive.seal_received D hsep h3
    alternatePort tp F_prod hp (by decide) fRows fRows_exact alternateMarkedRoot input w
    (packControl w x) data hRecv hData
  have hOrder := SealedMarkedOrders.first D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot
    fRows w data cell W old hStep hBank hSigned
  have hSelected : cell.2.selected = 0 := hBank.2.2.2.2.1
  obtain ⟨old',_,hStep',hRoots,_,_,hR⟩ := alternateFirstIssued_exactRound
  have ho : old' = old := congrArg Prod.fst (Option.some.inj (hStep'.symm.trans hStep))
  subst old'
  have hr : cell.2.r = 0 := by
    rw [hBank.2.2.2.2.2.1]
    change (nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD old.unit))).toNat = 0
    rw [hR]
    rfl
  refine ⟨old,W,w,data,cell,hStep,hCell,hRoots,hSelected,hr,hOrder,?_⟩
  intro t ht
  simp only [hOrder t ht,hr,Nat.cast_zero,ite_self]

end
end PrimeFieldFactorization.RiemannRoch.SealedMarkedOrdersF7
