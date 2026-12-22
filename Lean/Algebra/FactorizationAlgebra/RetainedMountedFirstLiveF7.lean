module

public import FactorizationAlgebra.RetainedMountedFirstLive
public import FactorizationAlgebra.RetainedMountedFirstSharedF7

/-! The fixture exercises the exact first seal of the real owner
at zero, using its genuine selected word in a shared index control.
It makes no claim that the other original F7 owners admit. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstLiveF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows weights)
open MountedOwnerWrapF7 (packControl)

local instance mountedFirstLiveF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedFirstLiveF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedFirstLiveF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedFirstLiveF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "sh" => (MountedOwnerSeal.shift 2 1)

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 650000 in
/-- The actual first receive is sealed on the same returned pre-bank,
and its same unit advances the one-owner signed invariant. -/
theorem sourced_first_owner_live :
    ∃ (input : DenseReducedN4Leading.Input k Q 3 4),
      MountedFirstFrame.runMountedFirstFrame alternatePort (by decide : 1 < Q) fRows
        (2 : k) 1 D.alpha 0 tp = some input ∧ input.finite.roots = #v[1,6,1] ∧
      let w := MountedFirstSolve.width input
      ∃ (x : MountedFirstSolve.Selected F input)
        (data : MountedFirstShared.Received k 2 4 F w sh)
        (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w)
        (old : FirstMarkRootedN4Result k Lf 2 3) (W : V),
        MountedFirstShared.receiveSelected F (by decide : 1 < Q) fRows (2 : k) 0 input sh w
          (packControl w x) = some data ∧
        MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
        runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
        MountedOwnerSeal.BankExact D hsep h3 fRows alternateMarkedRoot E W old.unit w data cell ∧
        PostFirstUniform W ∧ TerminalRoundedDenominator.NoInertSupport D W ∧
        MountedOwnerLive.LiveAt D (terminalInfinitySeed D) 1 W := by
  have hOld := MountedFirstSharedF7.first_issued_owner_refresh
  have hw : weights = sh := by
    funext j
    simp [weights,MountedOwnerSeal.shift]
  rw [hw] at hOld
  obtain ⟨input,hInput,hRoots,x,data,_,_,hRecv,hData⟩ := hOld
  let w := MountedFirstSolve.width input
  have hRecv' : MountedFirstShared.receiveSelected F (by decide : 1 < Q) fRows D.zeta
      (alternateMarkedRoot : k) input sh w (packControl w x) = some data := hRecv
  have hData' : MountedFirstShared.OwnerExact D hsep h3 alternatePort tp F_prod hp fRows alternateMarkedRoot
      input sh w (packControl w x) data := hData
  obtain ⟨cell,old,W,hCell,hStep,hSigned,hU,hBank,hNo⟩ := MountedFirstLive.seal_received D hsep h3 alternatePort
    tp F_prod hp (by decide) fRows fRows_exact alternateMarkedRoot input w
    (packControl w x) data hRecv' hData'
  have hI : MountedOwnerLive.LiveAt D (terminalInfinitySeed D) 0 E := by
    refine ⟨1,?_⟩
    change coverPrincipalFinsupp D (1 : Lfˣ) =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
        (firstRamificationLift hsep (0 : k) ht) - terminalInfinitySeed D
    rw [firstRamificationLift_lambda D hsep 0 ht,sub_self]
    exact congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_one)
  exact ⟨input,hInput,hRoots,x,data,cell,old,W,hRecv,hCell,hStep,hBank,hU,hNo,
    (MountedOwnerLive.live_edge D _ E W 0 old.unit hSigned).mp hI⟩

end PrimeFieldFactorization.RiemannRoch.MountedFirstLiveF7
