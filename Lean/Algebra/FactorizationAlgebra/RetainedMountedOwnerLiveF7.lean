module

public import FactorizationAlgebra.RetainedMountedOwnerLive
public import FactorizationAlgebra.RetainedMountedReachedN4F7

/-! The all-original F7 initial sum is authentic. The positive
progress regression is deliberately only for original owner zero,
whose genuine mounted second read follows its genuine first one. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerLiveF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLive

local instance mountedOwnerLiveF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOwnerLiveF7QPrime : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local instance mountedOwnerLiveF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOwnerLiveF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOwnerLiveF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "W" => alternateRoundedSigned
local notation "Q" => (2+1)
local notation "η" => terminalInfinitySeed D

theorem actual_initial_sum :
    Live D 0 (∑ t : F.roots.toFinset, firstMarkReferenceDividend D hsep t) :=
  initial_live D hsep hsplit

set_option maxHeartbeats 1600000 in
/-- The selected original owner at zero transports its own one-mark
seed twice. This is not a successful simultaneous three-owner run. -/
theorem actual_owner_zero_two_edges :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      ∃ (u v : ℕ) (out : DenseOrbitAllGrades.Output k Q u v) (target : DenseMaskRow k v)
        (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W),
      MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 D.alpha tp out 0 target = some input ∧
      input.finite.roots = #v[1,1,6] ∧
      ∃ x raw kernel bank spare, ∃ (W' : V) (h : Lfˣ),
        MountedReachedN4.receive (F := F) (by decide) fRows (2 : k) target out
          (fun i : Fin Q => i.val*1) input = some ⟨(x,raw),kernel,bank,spare⟩ ∧
        runPostFirstNormStep D hsep h3 tp hp alternateMarkedRoot row = some (W',h) ∧
        LiveAt D η 1 W ∧ LiveAt D η 2 W' := by
  obtain ⟨first,hFirst,hRoots,_,_,_,out,_,target,_,_,input,row,hMounted,hRoots',
    x,raw,kernel,bank,spare,W',h,hRecv,_,hStep,_,_⟩ := MountedReachedN4F7.alternate_received_prebank
  have promise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨old,W₁,_,hOld,_,_,_,_,hS₁,_,_⟩ := runFirstMarkPostNorm_exact D hsep h3 alternatePort tp F_prod
    hp alternateMarkedRoot (by decide) (by decide : Odd Q) hsplit promise
  obtain ⟨eOld,eW₁⟩ := Prod.mk.inj (Option.some.inj (hOld.symm.trans hFirst))
  subst old
  subst W₁
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨W₂,h₂,_,hRun,_,_,_,_,hS₂,_,_⟩ :=
    runPostFirstNormStep_exact D hsep h3 tp hp (by decide : Odd Q) hsplit F_prod hinj alternateMarkedRoot row
  obtain ⟨eW₂,eh₂⟩ := Prod.mk.inj (Option.some.inj (hRun.symm.trans hStep))
  subst W₂
  subst h₂
  have hI : LiveAt D η 0 (firstMarkReferenceDividend D hsep alternateMarkedRoot) := by
    refine ⟨1,?_⟩
    change coverPrincipalFinsupp D (1 : Lfˣ) =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
        (firstRamificationLift hsep (0 : k) ht) - η
    rw [firstRamificationLift_lambda D hsep 0 ht,sub_self]
    exact congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_one)
  have hL₁ := (live_edge D η _ _ 0 first.unit hS₁).mp hI
  have hL₂ := (live_edge D η _ _ 1 h hS₂).mp hL₁
  exact ⟨first,hFirst,hRoots,_,_,out,target,input,row,hMounted,hRoots',x,raw,kernel,bank,spare,
    W',h,hRecv,hStep,hL₁,hL₂⟩

end PrimeFieldFactorization.RiemannRoch.MountedOwnerLiveF7
