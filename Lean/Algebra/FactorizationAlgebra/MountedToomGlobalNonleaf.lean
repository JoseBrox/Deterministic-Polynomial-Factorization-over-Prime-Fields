import FactorizationAlgebra.MountedToomGlobalLayer
import FactorizationAlgebra.MountedToomRawFrame

namespace PrimeFieldTapeLedger.ReducedAddTape

structure ToomGlobalReclaim (B : Type) (k : Nat) where
  workspace : B
  active : ToomCallRails
  layout : ToomRoleLayout k
  stack : ToomRoleStack k
  loans : Fin (toomRoleLoanCount k) → EraseHead Bool

inductive ToomGlobalNonleafState (B S : Type) (k : Nat) where
  | prepare (s : ToomRawPrepareState B Unit k) (layout : ToomRoleLayout k) (stack : ToomRoleStack k)
  | layer (s : ToomGlobalLayerState B S k)
  | reclaim (s : ToomGlobalReclaim B k)
  | returned (ports : ReusableProductPorts (ToomGlobalChildBank B k))
      (layout : ToomRoleLayout k) (stack : ToomRoleStack k)
  | malformed

private def globalLoanErase (p : WordHead) : EraseHead Bool := ⟨.gather,p.past,p.rest⟩
private def globalLoanErased : EraseHead Bool := ⟨.ready,[],[]⟩
private def globalLoanWord (p : EraseHead Bool) : WordHead := ⟨p.past,p.rest⟩

private def globalLoanClean (p : EraseHead Bool) : Bool :=
  match p.phase with
  | .ready => p.past.isEmpty && p.rest.isEmpty
  | _ => false

private def globalReclaimDone {B : Type} {k : Nat} (s : ToomGlobalReclaim B k) : Bool :=
  (List.ofFn (fun j => globalLoanClean (s.loans j))).all id

/-- Each borrowed physical head is parked separately only in the
finite bank, and is erased at one cell per simultaneous transition.
The active raw triple and the single actual stack stay stationary. -/
def toomGlobalReclaimTick {B : Type} {k : Nat} (s : ToomGlobalReclaim B k) : ToomGlobalReclaim B k × List Bool :=
  ({s with loans := fun j => (eraseHeadTick (s.loans j)).1},[])

/-- Reinterpret the actual child owns exactly its global logical
raw triple and live loaned heads. The legacy preparation phase's
empty stack field is an inert placeholder; no operation runs on it.
The sole physical stack with global role tags is retained by the
preparation controller and handed into the actual global layer. -/
def startToomGlobalNonleaf {B S : Type} {k : Nat} (hk : 0 < k)
    (p : ReusableProductPorts (ToomGlobalChildBank B k)) (a : ToomRoleLayout k)
    (stack : ToomRoleStack k) : ToomGlobalNonleafState B S k :=
  let raw (j : Fin 3) : WordHead := match j.val with | 0 => p.left | 1 => p.right | _ => p.product
  let f : ToomPhysicalPorts k := Sum.elim raw p.bank.2
  let pts := toomRolePointBank f
  let hold := toomRolePending f
  .prepare
    (.width (toomWidthInput k hk p.left p.right hold.rails.ruler hold.finish.ruler)
      (fun
        | .left j => pts.left j
        | .right j => pts.right j
        | .delay j => hold.finish.delays j
        | .accumulator => hold.finish.accumulator)
      ⟨p.bank.1,pts.product,hold.rails.scratch,hold.rails.delay,hold.finish.scratch,p.product,toomRoleParking f,[]⟩)
    a stack

private def globalRawDone {B : Type} {k : Nat} (s : ToomRawPrepareState B Unit k) : Bool :=
  match s with | .ready _ => true | _ => false

private theorem globalRawIdle {B : Type} {k : Nat} (s : ToomRawPrepareState B Unit k)
    (H : globalRawDone s = true) : toomRawPrepareTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def toomGlobalIngress {B S : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (s : ToomRawPrepareState B Unit k) : ToomGlobalNonleafState B S k :=
  match s with
  | .ready (.live live parking _) => .layer (.live live parking a stack)
  | _ => .malformed

private def toomGlobalEgress {B S : Type} {k : Nat} (s : ToomGlobalLayerState B S k) :
    Option (ToomGlobalReclaim B k) :=
  match s with
  | .live (.readback (.normalize (.ready acc scratch ruler out) samples) hold) parking a stack =>
    let slots : ToomChildSlots k := ⟨hold.leftOperands,hold.rightOperands,samples.samples⟩
    let retained : ToomPendingReadback k := ⟨hold.rails,⟨samples.delays,acc,ruler,scratch,out⟩⟩
    let heads := toomRoleFrameHeads slots retained parking
    some ⟨hold.workspace,⟨hold.rails.leftSource,hold.rails.rightSource,out⟩,a,stack,
      fun i => globalLoanErase (heads (.inr i))⟩
  | _ => none

private theorem globalEgressIdle {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (s : ToomGlobalLayerState B S k) (H : (toomGlobalEgress s).isSome = true) :
    toomGlobalLayerTick P s = (s,[]) := by
  cases s with
  | sites s => contradiction
  | live s parking a stack =>
    cases s with
    | left _ _ => contradiction
    | right _ _ => contradiction
    | children _ _ => contradiction
    | readback v h =>
      cases v with
      | interpolate _ _ _ _ => contradiction
      | normalize v samples => cases v <;> first | rfl | contradiction

private def finishGlobalReclaim {B S : Type} {k : Nat} (s : ToomGlobalReclaim B k) :
    ToomGlobalNonleafState B S k :=
  .returned ⟨(s.workspace,fun j => globalLoanWord (s.loans j)),s.active.left,s.active.right,s.active.product⟩
    s.layout s.stack

/-- The non-leaf engine itself runs actual raw preparation, complete
global site ownership and readback, and physical reclaim; it is not
given a non-leaf outcome. Only its subcalls use the child interface. -/
def toomGlobalNonleafTick {B S : Type} {k : Nat} (P : ToomGlobalChild B S k) :
    ToomGlobalNonleafState B S k → ToomGlobalNonleafState B S k × List Bool
  | .prepare s a stack =>
    if globalRawDone s then (toomGlobalIngress a stack s,[])
    else let v := toomRawPrepareTick s; (.prepare v.1 a stack,v.2)
  | .layer s =>
    match toomGlobalEgress s with
    | some f => (.reclaim f,[])
    | none => let v := toomGlobalLayerTick P s; (.layer v.1,v.2)
  | .reclaim s =>
    if globalReclaimDone s then (finishGlobalReclaim s,[])
    else let v := toomGlobalReclaimTick s; (.reclaim v.1,v.2)
  | s@(.returned _ _ _) | s@.malformed => (s,[])

def mountedToomGlobalNonleaf {B S : Type} {k : Nat} (P : ToomGlobalChild B S k) (hk : 0 < k) :
    ToomGlobalChild B (ToomGlobalNonleafState B S k) k where
  enter p a stack := startToomGlobalNonleaf hk p a stack
  tick := toomGlobalNonleafTick P
  leave
    | .returned p a stack => some (p,a,stack)
    | _ => none

private theorem globalReclaimLift {B : Type} {k : Nat} (t : Nat) (s : ToomGlobalReclaim B k) :
    execute toomGlobalReclaimTick t s =
      (⟨s.workspace,s.active,s.layout,s.stack,fun j => (execute eraseHeadTick t (s.loans j)).1⟩,[]) := by
  induction t generalizing s with
  | zero => cases s; rfl
  | succ t ih => simp only [execute.eq_2,toomGlobalReclaimTick,ih,List.nil_append]

theorem mountedToomGlobalReclaim {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (s : ToomGlobalReclaim B k) (t : Nat)
    (H : ∀ j, (s.loans j).phase = .gather ∧ eraseCost (s.loans j).past (s.loans j).rest ≤ t) :
    ChargedSegment (toomGlobalNonleafTick P) (.reclaim s)
      (.returned ⟨(s.workspace,toomRoleBlankLoans k),s.active.left,s.active.right,s.active.product⟩ s.layout s.stack)
      [] (t+1) := by
  let stop := {s with loans := fun _ => globalLoanErased}
  have E : execute toomGlobalReclaimTick t s = (stop,[]) := by
    rw [globalReclaimLift]
    have X (j : Fin (toomRoleLoanCount k)) : (execute eraseHeadTick t (s.loans j)).1 = globalLoanErased := by
      have K := eraseHeadAtCap (s.loans j).past (s.loans j).rest t (H j).2
      have J : (⟨.gather,(s.loans j).past,(s.loans j).rest⟩ : EraseHead Bool) = s.loans j := by rw [← (H j).1]
      rw [J] at K
      exact congrArg Prod.fst K
    simp only [X,stop]
  have idle (a : ToomGlobalReclaim B k) (h : globalReclaimDone a = true) : toomGlobalReclaimTick a = (a,[]) := by
    have H (q : EraseHead Bool) (hc : globalLoanClean q = true) : eraseHeadTick q = (q,[]) := by
      rcases q with ⟨phase,_,_⟩
      cases phase <;> first | rfl | contradiction
    have X (j : Fin (toomRoleLoanCount k)) : globalLoanClean (a.loans j) = true :=
      List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    rcases a with ⟨_,_,_,_,_⟩
    simp only [toomGlobalReclaimTick,H _ (X _)]
  have End : globalReclaimDone stop = true := by
    simp [globalReclaimDone,stop,globalLoanClean,globalLoanErased]
  have R := toomChargedRoute toomGlobalReclaimTick (toomGlobalNonleafTick P) globalReclaimDone
    (.reclaim) finishGlobalReclaim idle
    (fun s h => by simp [toomGlobalNonleafTick,h]) (fun s h => by simp [toomGlobalNonleafTick,h]) E End
  exact R

private theorem widthUnique (k a b N : Nat)
    (al : N ≤ k*a) (au : k*a < N+k) (bl : N ≤ k*b) (bu : k*b < N+k) : a=b := by
  by_contra H
  rcases Nat.lt_or_gt_of_ne H with H|H
  · have D := Nat.mul_le_mul_left k (Nat.succ_le_of_lt H)
    rw [Nat.mul_succ] at D
    omega
  · have D := Nat.mul_le_mul_left k (Nat.succ_le_of_lt H)
    rw [Nat.mul_succ] at D
    omega

private theorem blankGlobalNonleafStart {B S : Type} {k : Nat} (bank : B) (hk : 0 < k)
    (xs ys : List Bool) (a : ToomRoleLayout k) (stack : ToomRoleStack k) :
    startToomGlobalNonleaf (S := S) hk
      ⟨(bank,toomRoleBlankLoans k),⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩ a stack =
      .prepare (mountedToomRawInput bank k hk xs ys []) a stack := by
  let f : ToomPhysicalPorts k :=
    Sum.elim (fun (j : Fin 3) => match j.val with | 0 => ⟨[],xs⟩ | 1 => ⟨[],ys⟩ | _ => ⟨[],[]⟩)
      (toomRoleBlankLoans k)
  have E : (fun t : ToomRawTarget k =>
      match t with
      | .left i => (toomRolePointBank f).left i
      | .right i => (toomRolePointBank f).right i
      | .delay i => (toomRolePending f).finish.delays i
      | .accumulator => (toomRolePending f).finish.accumulator)
      = fun _ => (⟨[],[]⟩ : WordHead) := by
    funext t
    cases t <;> rfl
  unfold startToomGlobalNonleaf mountedToomRawInput
  change ToomGlobalNonleafState.prepare (S := S) (.width _ (fun t =>
    match t with
    | .left i => (toomRolePointBank f).left i
    | .right i => (toomRolePointBank f).right i
    | .delay i => (toomRolePending f).finish.delays i
    | .accumulator => (toomRolePending f).finish.accumulator) _) a stack = _
  rw [E]
  rfl


private theorem globalFlattenDecode {k : Nat} (p : Fin (toomStackSlots k) → WordHead) :
    toomChildStackSlots (toomChildUnstackSlots p) = p := by
  let n := toomPointCount k
  funext i
  refine Fin.addCases (m := n+n) (n := n) (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := n) (n := n) (fun j => ?_) (fun j => ?_) j
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
      rfl
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
      rfl
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_right]
    rfl

private def globalFinishedHold (w k : Nat) (x y record : List Bool) : ToomPendingReadback k :=
  ⟨⟨⟨[],x⟩,⟨[],y⟩,⟨[],List.replicate w false⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
    ⟨fun i => ⟨[],List.replicate (w*i.val) false⟩,⟨[],[]⟩,⟨[],List.replicate (x.length+y.length) false⟩,
      ⟨[],[]⟩,⟨[],record⟩⟩⟩

private def globalFinishedSlots (w k : Nat) (x y : List Bool)
    (zs : Fin (toomPointCount k) → List Bool) : ToomChildSlots k :=
  toomChildSlotsOfWords (fun j => toomNodeWord w k j.val x) (fun j => toomNodeWord w k j.val y) zs

private theorem globalFinishedLoansBound (w k : Nat) (x y record : List Bool)
    (zs : Fin (toomPointCount k) → List Bool) (hx : x.length ≤ k*w) (hy : y.length ≤ k*w)
    (hz : ∀ i, (zs i).length ≤ 2*toomPointWidth w k)
    (j : Fin (toomRoleLoanCount k)) :
    let p := toomRoleFrameHeads (globalFinishedSlots w k x y zs) (globalFinishedHold w k x y record)
      blankToomCallRails (.inr j)
    p.past=[] ∧ p.rest.length ≤ toomGlobalPreparedCap w k := by
  let n := toomPointCount k
  let m := toomStackSlots k
  let q := toomPointWidth w k
  let L := toomAccumulatorWidth n w (2*q)
  let D := toomGlobalPreparedCap w k
  let h := globalFinishedHold w k x y record
  let slots := globalFinishedSlots w k x y zs
  let p := toomRoleFrameHeads slots h blankToomCallRails
  let W (a : WordHead) := a.past=[] ∧ a.rest.length ≤ D
  change W (p (.inr j))
  have DC : D=2*q+(k*w+k*w)+L+w := rfl
  have K : toomRolePointBank p = slots ∧ toomRolePending p = h ∧ toomRoleParking p = blankToomCallRails :=
    toomRoleDecodeFrame slots h blankToomCallRails
  have WP : (fun t : Fin m => p (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) = toomChildStackSlots slots := by
    have H := congrArg toomChildStackSlots K.1
    unfold toomRolePointBank at H
    rw [globalFlattenDecode] at H
    exact H
  have R : W ⟨[],List.replicate w false⟩ := ⟨rfl,by
    change (List.replicate w false).length ≤ D
    rw [List.length_replicate]; omega⟩
  have O : W ⟨[],List.replicate (x.length+y.length) false⟩ := ⟨rfl,by
    change (List.replicate (x.length+y.length) false).length ≤ D
    rw [List.length_replicate]; omega⟩
  have Z : W ⟨[],[]⟩ := ⟨rfl,Nat.zero_le _⟩
  have Delay (t : Fin n) : W ⟨[],List.replicate (w*t.val) false⟩ := ⟨rfl,by
    change (List.replicate (w*t.val) false).length ≤ D
    have H : t.val ≤ n-1 := by have := t.isLt; omega
    have F := Nat.mul_le_mul_left w H
    rw [List.length_replicate]
    have G : w*(n-1)≤L := by unfold L toomAccumulatorWidth; omega
    omega⟩
  refine Fin.addCases (m := m+n) (n := 9) (fun u => ?_) (fun u => ?_) j
  · refine Fin.addCases (m := m) (n := n) (fun t => ?_) (fun t => ?_) u
    · change W ((fun t : Fin m => p (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) t)
      rw [WP]
      refine Fin.addCases (m := n+n) (n := n) (fun v => ?_) (fun v => ?_) t
      · refine Fin.addCases (m := n) (n := n) (fun v => ?_) (fun v => ?_) v
        · dsimp only [n]
          rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
          refine ⟨rfl,?_⟩
          change (toomNodeWord w k v.val x).length ≤ D
          rw [show (toomNodeWord w k v.val x).length=q from canonicalBits_length _ _]
          omega
        · dsimp only [n]
          rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
          refine ⟨rfl,?_⟩
          change (toomNodeWord w k v.val y).length ≤ D
          rw [show (toomNodeWord w k v.val y).length=q from canonicalBits_length _ _]
          omega
      · dsimp only [n]
        rw [toomChildStackSlots,Fin.append_right]
        exact ⟨rfl,(hz v).trans (by change 2*q ≤ D; omega)⟩
    · change W ((toomRolePending p).finish.delays t)
      rw [K.2.1]
      exact Delay t
  · fin_cases u
    · change W (toomRolePending p).rails.ruler
      rw [K.2.1]; exact R
    · change W (toomRolePending p).rails.scratch
      rw [K.2.1]; exact Z
    · change W (toomRolePending p).rails.delay
      rw [K.2.1]; exact Z
    · change W (toomRolePending p).finish.accumulator
      rw [K.2.1]; exact Z
    · change W (toomRolePending p).finish.ruler
      rw [K.2.1]; exact O
    · change W (toomRolePending p).finish.scratch
      rw [K.2.1]; exact Z
    · change W (toomRoleParking p).left
      rw [K.2.2]; exact Z
    · change W (toomRoleParking p).right
      rw [K.2.2]; exact Z
    · change W (toomRoleParking p).product
      rw [K.2.2]; exact Z

def mountedToomGlobalNonleafBudget (k N w C : Nat) : Nat :=
  let D := toomGlobalPreparedCap w k
  mountedToomRawBudget k w (N+N)+mountedToomGlobalLayerBudget w k D C N N (N+N)+2*D+5

/-- A non-leaf with paid raw-width preparation, active global-layer
execution and physical reclaim. It satisfies the reusable child
contract for every incoming finite layout and old stack, with the
same loaned bank blank on return. Only the smaller site products
remain supplied, at precisely the derived padded width. -/
theorem mountedToomGlobalNonleafBound {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (hk : 0 < k) (bank : B) (N w C : Nat) (lo : N ≤ k*w) (hi : k*w < N+k)
    (M : ToomGlobalChildBound P bank (toomPointWidth w k) C) :
    ToomGlobalChildBound (mountedToomGlobalNonleaf P hk) bank N (mountedToomGlobalNonleafBudget k N w C) := by
  constructor
  · intro s h
    cases s <;> first | rfl | contradiction
  · intro x y X Y layout stack
    obtain ⟨a,_,al,au,t,ht,T⟩ := mountedToomRawPrepare (S := Unit) bank k hk x y []
    have H : a=w := widthUnique k a w N (by simpa only [X] using al) (by simpa only [X] using au) lo hi
    subst a
    let n := toomPointCount k
    let D := toomGlobalPreparedCap w k
    let limb := List.replicate w false
    let extent := List.replicate (x.length+y.length) false
    let delays (i : Fin n) := List.replicate (w*i.val) false
    let entry : ToomGlobalNonleafState B S k :=
      startToomGlobalNonleaf hk ⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ layout stack
    let start : ToomGlobalLayerState B S k :=
      mountedToomGlobalLayerInput bank w k x y limb extent delays layout stack
    have A : ChargedSegment (toomGlobalNonleafTick P) entry (.layer start) [] (t+1) := by
      have K := toomChargedRoute toomRawPrepareTick (toomGlobalNonleafTick P) globalRawDone
        (fun s => .prepare s layout stack) (toomGlobalIngress layout stack) globalRawIdle
        (fun s h => by simp [toomGlobalNonleafTick,h]) (fun s h => by simp [toomGlobalNonleafTick,h]) T rfl
      unfold entry
      rw [blankGlobalNonleafStart]
      exact K
    have HX : x.length ≤ k*w := by rw [X]; exact lo
    have HY : y.length ≤ k*w := by rw [Y]; exact lo
    have W : 2*toomPointWidth w k ≤ D := by
      change 2*toomPointWidth w k ≤ 2*toomPointWidth w k+(k*w+k*w)+
        toomAccumulatorWidth n w (2*toomPointWidth w k)+w
      omega
    have Fit := toomGlobalPreparedSiteCap w k x y limb extent delays HX HY
      (List.length_replicate ..) (List.length_replicate ..) (fun _ => List.length_replicate ..)
    obtain ⟨zs,good,u,hu,U⟩ := mountedToomGlobalLayer P bank w x y limb extent delays layout stack hk HX HY
      (List.length_replicate ..) (List.length_replicate ..) (fun _ => List.length_replicate ..) W Fit M
    let record := canonicalBits (x.length+y.length) (represented id x*represented id y)
    let hold := globalFinishedHold w k x y record
    let slots := globalFinishedSlots w k x y zs
    let stop : ToomGlobalLayerState B S k := .live (.readback
      (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],extent⟩ ⟨[],record⟩)
        (preparedToomSampleBank zs delays)) ⟨bank,hold.rails,slots.left,slots.right⟩)
      blankToomCallRails layout stack
    let reclaim : ToomGlobalReclaim B k := ⟨bank,⟨⟨[],x⟩,⟨[],y⟩,⟨[],record⟩⟩,layout,stack,
      fun i => globalLoanErase (toomRoleFrameHeads slots hold blankToomCallRails (.inr i))⟩
    have RR : toomGlobalEgress stop = some reclaim := rfl
    change execute (toomGlobalLayerTick P) u start = (stop,[]) at U
    have G := toomChargedRoute (toomGlobalLayerTick P) (toomGlobalNonleafTick P)
      (fun r => (toomGlobalEgress r).isSome) (.layer)
      (fun r => match toomGlobalEgress r with | some f => .reclaim f | none => .layer r)
      (globalEgressIdle P)
      (fun r h => by cases E : toomGlobalEgress r <;> simp [toomGlobalNonleafTick,E] at h ⊢)
      (fun r h => by cases E : toomGlobalEgress r <;> simp [toomGlobalNonleafTick,E] at h ⊢)
      U (by rw [RR]; rfl)
    rw [RR] at G
    have Clean := mountedToomGlobalReclaim P reclaim (2*D+2) (fun i => by
      let head := toomRoleFrameHeads slots hold blankToomCallRails (.inr i)
      have H := globalFinishedLoansBound w k x y record zs HX HY (fun j => (good j).2) i
      have HP : head.past = [] := H.1
      have HL : head.rest.length ≤ D := H.2
      refine ⟨rfl,?_⟩
      change eraseCost head.past head.rest ≤ _
      rw [eraseCost,HP,List.length_nil,Nat.zero_add]
      omega)
    obtain ⟨cost,J,E⟩ := (A.join G).join Clean
    have FitRecord : represented id x*represented id y < 2^(x.length+y.length) := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ (represented_lt id x).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (represented_lt id y) (Nat.two_pow_pos _))
    have R : represented id record = represented id x*represented id y := by
      unfold record canonicalBits
      rw [represented_map]
      exact (encode_read _ _ 0 0 FitRecord (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    refine ⟨cost,?_,record,?_,?_,R,by simp [record,canonicalBits_length,X,Y,Nat.two_mul]⟩
    · simp only [X,Y] at ht
      simp only [extent,List.length_replicate,X,Y] at hu
      change cost ≤ mountedToomRawBudget k w (N+N)+mountedToomGlobalLayerBudget w k D C N N (N+N)+2*D+5
      omega
    · have C := congrArg Prod.fst E
      simpa only [mountedToomGlobalNonleaf,reclaim] using
        congrArg (fun s => (mountedToomGlobalNonleaf P hk).leave s) C
    · exact congrArg Prod.snd E

/-- Concrete non-leaf using the actual loaned schoolbook base for its
inner sites. The parent cutoff can dispatch to it without a supplied
non-leaf execution. This is one non-leaf refinement, not a proof of
arbitrary-depth flattened recursion. -/
theorem mountedToomGlobalNonleafWithBaseBound (B : Type) (k : Nat) (hk : 0 < k)
    (bank : B) (N w : Nat) (lo : N ≤ k*w) (hi : k*w < N+k) :
    ToomGlobalChildBound (mountedToomGlobalNonleaf (mountedToomRoleBase B k) hk) bank N
      (mountedToomGlobalNonleafBudget k N w
        (schoolbookBaseBudget (toomPointWidth w k) (toomPointWidth w k))) :=
  mountedToomGlobalNonleafBound (mountedToomRoleBase B k) hk bank N w _ lo hi
    (mountedToomRoleBaseBound B k (toomPointWidth w k) bank)


abbrev ToomGlobalTwoTierState (B : Type) (k T : Nat) :=
  ToomWidthDispatchState B (ToomRoleBaseState B k) (ToomGlobalNonleafState B (ToomRoleBaseState B k) k) k T

/-- The actual width dispatcher whose small branch is the loaned
schoolbook leaf and whose large branch is one real global Toom
activation (with schoolbook leaves). -/
def mountedToomGlobalTwoTier (B : Type) (k T : Nat) (hk : 0 < k) :
    ToomGlobalChild B (ToomGlobalTwoTierState B k T) k :=
  toomWidthDispatchedChild T (mountedToomRoleBase B k) (mountedToomGlobalNonleaf (mountedToomRoleBase B k) hk)

private theorem globalChildCostRelax {B S : Type} {k : Nat} {P : ToomGlobalChild B S k}
    {bank : B} {q C C' : Nat} (M : ToomGlobalChildBound P bank q C) (h : C ≤ C') :
    ToomGlobalChildBound P bank q C' := by
  refine ⟨M.idle,?_⟩
  intro x y X Y a stack
  obtain ⟨t,ht,prod,H⟩ := M.run x y X Y a stack
  exact ⟨t,ht.trans h,prod,H⟩

def mountedToomGlobalTwoTierBudget (k T N w : Nat) : Nat :=
  let q := toomPointWidth w k
  max (schoolbookBaseBudget N N) (mountedToomGlobalNonleafBudget k N w (schoolbookBaseBudget q q)) +
    2*min N T+3

theorem mountedToomGlobalTwoTierBound (B : Type) (k T : Nat) (hk : 0 < k) (bank : B)
    (N w : Nat) (lo : N ≤ k*w) (hi : k*w < N+k) :
    ToomGlobalChildBound (mountedToomGlobalTwoTier B k T hk) bank N (mountedToomGlobalTwoTierBudget k T N w) := by
  have P := mountedToomRoleBaseBound B k N bank
  have Q := mountedToomGlobalNonleafWithBaseBound B k hk bank N w lo hi
  exact mountedToomWidthDispatchBound T _ _ bank N _
    (fun _ => globalChildCostRelax P (le_max_left _ _))
    (fun _ => globalChildCostRelax Q (le_max_right _ _)) P.idle Q.idle

/-- Parent integration uses the concrete width branch engine, not a
nonleaf outcome premise. All non-selected caller sample and side
heads, positions, global layout and the original stack survive. -/
theorem mountedToomGlobalNonleafSite {B : Type} {k : Nat} (hk : 0 < k) (T : Nat) (bank : B)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    {q D : Nat} (w : Nat) (lo : q ≤ k*w) (hi : k*w < q+k)
    (x y : List Bool) (X : x.length=q) (Y : y.length=q)
    (HX : p (a (toomRolePoint i 0)) = ⟨[],x⟩) (HY : p (a (toomRolePoint i 1)) = ⟨[],y⟩)
    (HZ : p (a (toomRolePoint i 2)) = ⟨[],[]⟩)
    (rewound : ∀ j, (p j).past=[]) (fit : ∀ j, (p j).rest.length ≤ D) :
    ∃ record,
      represented id record = represented id x*represented id y ∧ record.length ≤ 2*q ∧
      let out := fun j => if j = a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j
      ChargedSegment (toomRoleArithmeticTick (mountedToomGlobalTwoTier B k T hk))
        (.choose ⟨i.val,by have := i.isLt; omega⟩ bank a p older)
        (.choose (nextStackSite i) bank a out older)
        [] (toomRoleArithmeticSiteBudget k D (mountedToomGlobalTwoTierBudget k T q w)) :=
  mountedToomRoleArithmeticSite (mountedToomGlobalTwoTier B k T hk) bank a i p older x y X Y
    HX HY HZ rewound fit (mountedToomGlobalTwoTierBound B k T hk bank q w lo hi)

end PrimeFieldTapeLedger.ReducedAddTape
