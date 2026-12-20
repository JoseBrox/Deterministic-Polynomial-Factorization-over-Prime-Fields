import FactorizationAlgebra.MountedToomGlobalNonleaf

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Fixed physical width cutoff for an arity, absorbing its evaluation-word slack. -/
def toomRecursiveCutoff (k : Nat) : Nat := 2*toomSlack k+1

/-- The arithmetic width in the cost formula, not a length inspection inside a tick. -/
def toomRecursiveLimbWidth (k N : Nat) : Nat := (N+k-1)/k

theorem toomRecursiveLimbWidth_spec {k : Nat} (hk : 0 < k) (N : Nat) :
    N ≤ k*toomRecursiveLimbWidth k N ∧ k*toomRecursiveLimbWidth k N < N+k := by
  let v := N+k-1
  let w := v/k
  have K : w*k ≤ v := Nat.div_mul_le_self v k
  have S : v < (w+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self w)
  rw [Nat.add_mul, Nat.one_mul] at S
  change N ≤ k*w ∧ k*w < N+k
  rw [Nat.mul_comm k w]
  dsimp only [v] at K S
  omega

/-- Every evaluated child receives width `w + slack` on both actual
input rails. Above this cutoff even that padded width is strictly
smaller than the parent's own scanned width. -/
theorem toomRecursivePointWidth_lt {k N w : Nat} (hk : 2 ≤ k)
    (wide : toomRecursiveCutoff k < N) (minimal : k*w < N+k) :
    toomPointWidth w k < N := by
  have half : 2*w ≤ N+1 := by
    cases w with
    | zero => omega
    | succ u =>
      rw [Nat.mul_succ] at minimal
      have K := Nat.mul_le_mul_right u hk
      rw [Nat.mul_succ]
      omega
  unfold toomRecursiveCutoff at wide
  unfold toomPointWidth
  omega

private def toomBoundedReject (B : Type) (k : Nat) : ToomGlobalChild B Unit k where
  enter _ _ _ := ()
  tick s := (s,[])
  leave _ := none

/-- A structural family of bounded controllers. Each member reuses
the same physical role bank and tagged stack, not a fresh bank at
each invocation. The host state type is still indexed by the depth
capacity: this is not a finite-state flattening of all capacities. -/
def ToomBoundedGlobalState (B : Type) (k : Nat) : Nat → Type
  | 0 => ToomWidthDispatchState B (ToomRoleBaseState B k) Unit k (toomRecursiveCutoff k)
  | f+1 => ToomWidthDispatchState B (ToomRoleBaseState B k)
      (ToomGlobalNonleafState B (ToomBoundedGlobalState B k f) k) k (toomRecursiveCutoff k)

/-- All sites are issued internally by the real global layer.
Zero capacity still performs the physical cutoff scan, rejecting
non-base input rather than silently accepting it via schoolbook. -/
def mountedToomBoundedGlobal (B : Type) (k : Nat) (hk : 0 < k) :
    (fuel : Nat) → ToomGlobalChild B (ToomBoundedGlobalState B k fuel) k
  | 0 => toomWidthDispatchedChild (toomRecursiveCutoff k) (mountedToomRoleBase B k) (toomBoundedReject B k)
  | f+1 => toomWidthDispatchedChild (toomRecursiveCutoff k) (mountedToomRoleBase B k)
      (mountedToomGlobalNonleaf (mountedToomBoundedGlobal B k hk f) hk)

def toomBoundedGlobalBudget (k : Nat) : Nat → Nat → Nat
  | 0, N => schoolbookBaseBudget N N+2*min N (toomRecursiveCutoff k)+3
  | f+1, N =>
    let T := toomRecursiveCutoff k
    let w := toomRecursiveLimbWidth k N
    (if N ≤ T then schoolbookBaseBudget N N else
      mountedToomGlobalNonleafBudget k N w (toomBoundedGlobalBudget k f (toomPointWidth w k)))+
      2*min N T+3

private theorem toomNonleafIdle {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (hk : 0 < k) (s : ToomGlobalNonleafState B S k)
    (H : ((mountedToomGlobalNonleaf P hk).leave s).isSome = true) :
    (mountedToomGlobalNonleaf P hk).tick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

/-- The actual width guard cannot exhaust this capacity on valid
inputs. All recursively issued calls are to verified smaller
controllers, not supplied multiplication outcomes. The returned
product, raw heads, layout, older stack and reusable blank loans
are governed by the real mounted-child contract. The budget counts
the compositional transition semantics only. -/
theorem mountedToomBoundedGlobalBound (B : Type) (k : Nat) (hk : 2 ≤ k)
    (bank : B) (fuel N : Nat) (enough : N ≤ toomRecursiveCutoff k+fuel) :
    ToomGlobalChildBound (mountedToomBoundedGlobal B k (by omega) fuel) bank N
      (toomBoundedGlobalBudget k fuel N) := by
  have hp : 0 < k := by omega
  let T := toomRecursiveCutoff k
  let P := mountedToomRoleBase B k
  induction fuel generalizing N with
  | zero =>
    have H : N ≤ T := by simpa only [T,Nat.add_zero] using enough
    change ToomGlobalChildBound (toomWidthDispatchedChild T P (toomBoundedReject B k)) bank N
      (schoolbookBaseBudget N N+2*min N T+3)
    have MP : ToomGlobalChildBound P bank N (schoolbookBaseBudget N N) :=
      mountedToomRoleBaseBound B k N bank
    exact mountedToomWidthDispatchBound T P (toomBoundedReject B k) bank N _
      (fun _ => MP) (fun A => False.elim (Nat.not_lt_of_ge H A)) MP.idle (fun _ h => by contradiction)
  | succ f ih =>
    let w := toomRecursiveLimbWidth k N
    let M := mountedToomBoundedGlobal B k hp f
    let Q := mountedToomGlobalNonleaf M hp
    let C := if N ≤ T then schoolbookBaseBudget N N else
      mountedToomGlobalNonleafBudget k N w (toomBoundedGlobalBudget k f (toomPointWidth w k))
    change ToomGlobalChildBound (toomWidthDispatchedChild T P Q) bank N (C+2*min N T+3)
    have MP : ToomGlobalChildBound P bank N (schoolbookBaseBudget N N) :=
      mountedToomRoleBaseBound B k N bank
    apply mountedToomWidthDispatchBound T P Q bank N C ?_ ?_ MP.idle (toomNonleafIdle M hp)
    · intro a
      simpa only [C,ite_eq_left a] using MP
    · intro a
      have W := toomRecursiveLimbWidth_spec hp N
      have D : toomPointWidth w k < N := toomRecursivePointWidth_lt hk a W.2
      have R : toomPointWidth w k ≤ toomRecursiveCutoff k+f := by
        unfold T at a
        omega
      have H : ToomGlobalChildBound M bank (toomPointWidth w k)
          (toomBoundedGlobalBudget k f (toomPointWidth w k)) := ih _ R
      simpa only [Q,C,ite_eq_right (Nat.not_le_of_lt a)] using
        mountedToomGlobalNonleafBound M hp bank N w _ W.1 W.2 H

/-- On a completely prepared arithmetic activation, every issued
site uses two literal evaluation words of the guarded width. This
holds after any earlier products were written, in any finite global
role layout; it does not depend on represented values or trim zero
digits. -/
theorem toomBoundedPreparedCallWidth {k N w : Nat} (hk : 2 ≤ k)
    (wide : toomRecursiveCutoff k < N) (minimal : k*w < N+k)
    (xs ys : List Bool) (zs : Fin (toomPointCount k) → List Bool)
    (a : ToomRoleLayout k) (h : ToomPendingReadback k) (parking : ToomCallRails)
    (i : Fin (toomPointCount k)) :
    let slots := toomChildSlotsOfWords (fun j => toomNodeWord w k j.val xs)
      (fun j => toomNodeWord w k j.val ys) zs
    let p := toomGlobalMountedFrame a slots h parking
    (p (a (toomRolePoint i 0))).past = [] ∧ (p (a (toomRolePoint i 1))).past = [] ∧
    (p (a (toomRolePoint i 0))).rest.length = toomPointWidth w k ∧
    (p (a (toomRolePoint i 1))).rest.length = toomPointWidth w k ∧
    toomPointWidth w k < N := by
  intro sl p
  have H := toomRoleFrameSite sl h parking i
  have X : p (a (toomRolePoint i 0)) = ⟨[],toomNodeWord w k i.val xs⟩ := by
    simpa only [p,toomGlobalMountedFrame,Equiv.symm_apply_apply,sl,toomChildSlotsOfWords] using H.1
  have Y : p (a (toomRolePoint i 1)) = ⟨[],toomNodeWord w k i.val ys⟩ := by
    simpa only [p,toomGlobalMountedFrame,Equiv.symm_apply_apply,sl,toomChildSlotsOfWords] using H.2.1
  rw [X,Y]
  exact ⟨rfl,rfl,canonicalBits_length _ _,canonicalBits_length _ _,toomRecursivePointWidth_lt hk wide minimal⟩

end PrimeFieldTapeLedger.ReducedAddTape
