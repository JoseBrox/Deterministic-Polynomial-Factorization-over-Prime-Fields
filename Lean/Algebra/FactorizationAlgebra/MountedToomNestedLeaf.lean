import FactorizationAlgebra.MountedToomThreadedCall
import FactorizationAlgebra.MountedToomRawFrame

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev ToomNestedBank (B : Type) (k : Nat) := ToomDescentBank (B × ToomTailPorts k) k

private abbrev Raw (B : Type) (k : Nat) := ToomRawProductState B (ToomTailLeafState B k) k

/-- All roles come from the parent loan: its old raw/return rails
become the three transient parking heads, and current selected site
ports are the child's raw inputs and final output. Other ports retain
their ordinary Toom role. No new tape or input bank is mounted. -/
def startToomNestedRaw {B : Type} {k : Nat} (hk : 0 < k)
    (p : ReusableProductPorts (ToomNestedBank B k)) (stack : ToomLiveStack k) : Raw B k :=
  let slots := toomChildUnstackSlots p.bank.2
  let host := toomTailResume p.bank.1.2
  .prepare (.width (toomWidthInput k hk p.left p.right host.rails.ruler host.finish.ruler)
    (fun
      | .left i => slots.left i
      | .right i => slots.right i
      | .delay i => host.finish.delays i
      | .accumulator => host.finish.accumulator)
    ⟨p.bank.1.1,slots.product,host.rails.scratch,host.rails.delay,host.finish.scratch,p.product,
      ⟨host.rails.leftSource,host.rails.rightSource,host.finish.output⟩,stack⟩)

structure NestedReclaim (B : Type) (k : Nat) where
  workspace : B
  active : ToomCallRails
  stack : ToomLiveStack k
  points : Fin (toomStackSlots k) → EraseHead Bool
  side : Fin (toomTailSlotCount k) → EraseHead Bool

private def nestedErase (p : WordHead) : EraseHead Bool := ⟨.gather,p.past,p.rest⟩
private def nestedErased : EraseHead Bool := ⟨.ready,[],[]⟩
private def nestedWord (p : EraseHead Bool) : WordHead := ⟨p.past,p.rest⟩

private def nestedClean (p : EraseHead Bool) : Bool :=
  match p.phase with
  | .ready => p.past.isEmpty && p.rest.isEmpty
  | _ => false

private def reclaimDone {B : Type} {k : Nat} (s : NestedReclaim B k) : Bool :=
  (List.ofFn (fun i => nestedClean (s.points i))).all id &&
  (List.ofFn (fun i => nestedClean (s.side i))).all id

/-- Return every borrowed tape to a blank origin through real local
erasure. The child's two inputs, exact output and stack do not move. -/
def toomNestedReclaimTick {B : Type} {k : Nat} (s : NestedReclaim B k) : NestedReclaim B k × List Bool :=
  ({s with points := fun i => (eraseHeadTick (s.points i)).1,side := fun i => (eraseHeadTick (s.side i)).1},[])

private def beginReclaim {B : Type} {k : Nat} (s : Raw B k) : Option (NestedReclaim B k) :=
  match s with
  | .layer (.live (.readback (.normalize (.ready acc scratch extent out) samples) hold) parking stack) =>
    let bank : ToomChildSlots k := ⟨hold.leftOperands,hold.rightOperands,samples.samples⟩
    let tail : ToomPendingReadback k :=
      ⟨⟨parking.left,parking.right,hold.rails.ruler,hold.rails.scratch,hold.rails.delay⟩,
        ⟨samples.delays,acc,extent,scratch,parking.product⟩⟩
    some ⟨hold.workspace,⟨hold.rails.leftSource,hold.rails.rightSource,out⟩,stack,
      fun i => nestedErase (toomChildStackSlots bank i),fun i => nestedErase (toomTailPorts tail i)⟩
  | _ => none

private def finishReclaim {B : Type} {k : Nat} (s : NestedReclaim B k) :
    ReusableProductPorts (ToomNestedBank B k) × ToomLiveStack k :=
  (⟨((s.workspace,fun i => nestedWord (s.side i)),fun i => nestedWord (s.points i)),
    s.active.left,s.active.right,s.active.product⟩,s.stack)

inductive ToomNestedLeafState (B : Type) (k : Nat) where
  | calculate (s : Raw B k)
  | reclaim (s : NestedReclaim B k)
  | returned (ports : ReusableProductPorts (ToomNestedBank B k)) (stack : ToomLiveStack k)

/-- A genuine inner raw-to-Toom layer whose own child calls are the
physical schoolbook leaf. The one live stack starts at the caller's
saved top, is passed through the inner layer's site calls, and is
returned by physical reclamation of exactly the loaned word heads. -/
def toomNestedLeafTick {B : Type} {k : Nat} :
    ToomNestedLeafState B k → ToomNestedLeafState B k × List Bool
  | .calculate s =>
    match beginReclaim s with
    | some w => (.reclaim w,[])
    | none => let v := toomRawProductTick (mountedToomTailLeaf B k) s; (.calculate v.1,v.2)
  | .reclaim s =>
    if reclaimDone s then
      let v := finishReclaim s
      (.returned v.1 v.2,[])
    else let v := toomNestedReclaimTick s; (.reclaim v.1,v.2)
  | s@(.returned _ _) => (s,[])

def mountedToomNestedLeaf (B : Type) (k : Nat) (hk : 0 < k) :
    StackMountedProduct (ToomNestedBank B k) (ToomNestedLeafState B k) k where
  enter p stack := .calculate (startToomNestedRaw hk p stack)
  tick := toomNestedLeafTick
  leave
    | .returned p stack => some (p,stack)
    | _ => none

private theorem toomReclaimProgress {B : Type} {k : Nat} (s : NestedReclaim B k) (t : Nat) :
    execute toomNestedReclaimTick t s =
      (⟨s.workspace,s.active,s.stack,
        fun i => (execute eraseHeadTick t (s.points i)).1,
        fun i => (execute eraseHeadTick t (s.side i)).1⟩,[]) := by
  induction t generalizing s with
  | zero => cases s; rfl
  | succ t ih => simp only [execute.eq_2,toomNestedReclaimTick,ih,List.nil_append]

theorem mountedToomNestedReclaim {B : Type} {k : Nat} (s : NestedReclaim B k) (t : Nat)
    (P : ∀ i, (s.points i).phase = .gather ∧ eraseCost (s.points i).past (s.points i).rest ≤ t)
    (T : ∀ i, (s.side i).phase = .gather ∧ eraseCost (s.side i).past (s.side i).rest ≤ t) :
    ChargedSegment toomNestedLeafTick (.reclaim s)
      (.returned ⟨((s.workspace,toomTailBlank k),toomBankBlank k),s.active.left,s.active.right,s.active.product⟩ s.stack)
      [] (t+1) := by
  let stop := {s with points := fun _ => nestedErased,side := fun _ => nestedErased}
  have E : execute toomNestedReclaimTick t s = (stop,[]) := by
    rw [toomReclaimProgress]
    have X (i : Fin (toomStackSlots k)) : (execute eraseHeadTick t (s.points i)).1 = nestedErased := by
      have K := eraseHeadAtCap (s.points i).past (s.points i).rest t (P i).2
      have H : (⟨.gather,(s.points i).past,(s.points i).rest⟩ : EraseHead Bool) = s.points i := by rw [← (P i).1]
      rw [H] at K
      exact congrArg Prod.fst K
    have Y (i : Fin (toomTailSlotCount k)) : (execute eraseHeadTick t (s.side i)).1 = nestedErased := by
      have K := eraseHeadAtCap (s.side i).past (s.side i).rest t (T i).2
      have H : (⟨.gather,(s.side i).past,(s.side i).rest⟩ : EraseHead Bool) = s.side i := by rw [← (T i).1]
      rw [H] at K
      exact congrArg Prod.fst K
    simp only [X,Y,stop]
  have idle (a : NestedReclaim B k) (h : reclaimDone a = true) : toomNestedReclaimTick a = (a,[]) := by
    have both := Bool.and_eq_true_iff.mp h
    have H (q : EraseHead Bool) (hq : nestedClean q = true) : eraseHeadTick q = (q,[]) := by
      rcases q with ⟨phase,_,_⟩
      cases phase <;> first | rfl | contradiction
    have X (i : Fin (toomStackSlots k)) : nestedClean (a.points i) = true :=
      List.all_eq_true.mp both.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have Y (i : Fin (toomTailSlotCount k)) : nestedClean (a.side i) = true :=
      List.all_eq_true.mp both.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rcases a with ⟨_,_,_,_,_⟩
    simp only [toomNestedReclaimTick,H _ (X _),H _ (Y _)]
  have End : reclaimDone stop = true := by
    simp [reclaimDone,stop,nestedClean,nestedErased]
  have R := toomChargedRoute toomNestedReclaimTick (@toomNestedLeafTick B k) reclaimDone
    (ToomNestedLeafState.reclaim) (fun s => let v := finishReclaim s; .returned v.1 v.2) idle
    (fun a h => by simp [toomNestedLeafTick,h]) (fun a h => by simp [toomNestedLeafTick,h]) E End
  exact R

private def prepDone {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k) : Bool :=
  match s with | .ready _ => true | _ => false

private theorem prepIdle {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k)
    (H : prepDone s = true) : toomRawPrepareTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def prepExit {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k) : ToomRawProductState B S k :=
  match s with | .ready a => .layer a | _ => .prepare s

private theorem rawLayerLift {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomNestedBank B k) S) (u : Nat) (s : ToomStackLayerState B S k) :
    execute (toomRawProductTick P) u (.layer s) =
      let v := execute (toomStackLayerTick P) u s
      (.layer v.1,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih => simp only [execute.eq_2,toomRawProductTick,ih]

private theorem rawReclaimIdle {B : Type} {k : Nat} (s : Raw B k) (h : (beginReclaim s).isSome = true) :
    toomRawProductTick (mountedToomTailLeaf B k) s = (s,[]) := by
  cases s with
  | prepare s => contradiction
  | layer s =>
    cases s with
    | call s => contradiction
    | live s parking stack =>
      cases s with
      | left s h' => contradiction
      | right s h' => contradiction
      | children s h' => contradiction
      | readback s h' =>
        cases s with
        | interpolate s a b c => contradiction
        | normalize s b => cases s <;> first | rfl | contradiction

private theorem widthUnique (k a b N : Nat) (_hk : 0 < k)
    (al : N ≤ k*a) (au : k*a < N+k) (bl : N ≤ k*b) (bu : k*b < N+k) : a=b := by
  by_contra H
  rcases Nat.lt_or_gt_of_ne H with H|H
  · have D := Nat.mul_le_mul_left k (Nat.succ_le_of_lt H)
    rw [Nat.mul_succ] at D
    omega
  · have D := Nat.mul_le_mul_left k (Nat.succ_le_of_lt H)
    rw [Nat.mul_succ] at D
    omega

private theorem blankNestedEntry {B : Type} {k : Nat} (bank : B) (hk : 0 < k)
    (xs ys : List Bool) (stack : ToomLiveStack k) :
    startToomNestedRaw hk ⟨((bank,toomTailBlank k),toomBankBlank k),⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩ stack =
      .prepare (mountedToomRawInput bank k hk xs ys stack) := by
  unfold startToomNestedRaw mountedToomRawInput
  have E : (fun a : ToomRawTarget k =>
    match a with
    | .left i => (toomChildUnstackSlots (toomBankBlank k)).left i
    | .right i => (toomChildUnstackSlots (toomBankBlank k)).right i
    | .delay i => (toomTailResume (toomTailBlank k)).finish.delays i
    | .accumulator => (toomTailResume (toomTailBlank k)).finish.accumulator) = fun _ => ⟨[],[]⟩ := by
    funext a
    cases a <;> rfl
  simp only [E]
  rfl

def toomNestedReclaimWidth (k N w : Nat) : Nat :=
  let q := toomPointWidth w k
  let L := toomAccumulatorWidth (toomPointCount k) w (2*q)
  2*q+(N+N)+L+w

def mountedToomNestedLeafBudget (k N w : Nat) : Nat :=
  let q := toomPointWidth w k
  mountedToomRawBudget k w (N+N)+mountedToomStackLayerBudget w k (schoolbookBaseBudget q q) N N (N+N)+
    2*toomNestedReclaimWidth k N w+7

/-- This actual non-leaf child runs raw preparation, all inner Toom
sites, interpolation/division, and physical reclaim. It satisfies the
shared-stack contract for every older cursor and existing stack.
The argument w is proof data only (the unique minimal limb width);
the machine recovers it from the real operand bits. -/
theorem mountedToomNestedLeafBound (B : Type) (k : Nat) (hk : 0 < k) (bank : B)
    (N w : Nat) (lo : N ≤ k*w) (hi : k*w < N+k) :
    StackMountedProductBound (mountedToomNestedLeaf B k hk) ((bank,toomTailBlank k),toomBankBlank k)
      N N (mountedToomNestedLeafBudget k N w) := by
  constructor
  · intro s h
    cases s <;> first | rfl | contradiction
  · intro x y X Y older
    obtain ⟨a,_,al,au,t,ht,T⟩ := mountedToomRawPrepare (S := ToomTailLeafState B k) bank k hk x y older
    have H : a=w := widthUnique k a w N hk (by simpa only [X] using al) (by simpa only [X] using au) lo hi
    subst a
    let n := toomPointCount k
    let q := toomPointWidth w k
    let L := toomAccumulatorWidth n w (2*q)
    let limb := List.replicate w false
    let extent := List.replicate (x.length+y.length) false
    let delays (i : Fin n) := List.replicate (w*i.val) false
    let child := mountedToomTailLeaf B k
    let start := mountedToomStackLayerInput (S := ToomTailLeafState B k) bank w k x y limb extent delays older
    have A : ChargedSegment (toomRawProductTick child)
        (startToomNestedRaw hk ⟨((bank,toomTailBlank k),toomBankBlank k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ older)
        (.layer start) [] (t+1) := by
      have K := toomChargedRoute toomRawPrepareTick (toomRawProductTick child) prepDone (.prepare) prepExit prepIdle
        (fun s h => by cases s <;> first | rfl | contradiction)
        (fun s h => by cases s <;> first | rfl | contradiction) T rfl
      rw [blankNestedEntry]
      exact K
    have HX : x.length ≤ k*w := by rw [X]; exact lo
    have HY : y.length ≤ k*w := by rw [Y]; exact lo
    obtain ⟨zs,good,u,hu,U⟩ := mountedToomStackLayer child bank w x y limb extent delays older hk HX HY
      (List.length_replicate ..) (List.length_replicate ..) (fun _ => List.length_replicate ..)
      (mountedToomTailLeafBound B k q q bank)
    let record := canonicalBits (x.length+y.length) (represented id x*represented id y)
    let rails : ToomOperandReturns := ⟨⟨[],x⟩,⟨[],y⟩,⟨[],limb⟩,⟨[],[]⟩,⟨[],[]⟩⟩
    let xb : ToomPoints k := fun i => ⟨[],toomNodeWord w k i.val x⟩
    let yb : ToomPoints k := fun i => ⟨[],toomNodeWord w k i.val y⟩
    let stop : Raw B k := .layer (.live (.readback
      (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],extent⟩ ⟨[],record⟩)
        (preparedToomSampleBank zs delays)) ⟨bank,rails,xb,yb⟩) blankToomCallRails older)
    have Layer : ChargedSegment (toomRawProductTick child) (.layer start) stop [] u := by
      refine ⟨u,Nat.le_refl _,?_⟩
      change execute (toomRawProductTick child) u (.layer (mountedToomStackLayerInput bank w k x y limb extent delays older)) = _
      rw [rawLayerLift,U]
    let points : ToomChildSlots k := ⟨xb,yb,fun i => ⟨[],zs i⟩⟩
    let tail : ToomPendingReadback k :=
      ⟨⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],limb⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
       ⟨fun i => ⟨[],delays i⟩,⟨[],[]⟩,⟨[],extent⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩
    let reclaim : NestedReclaim B k := ⟨bank,⟨⟨[],x⟩,⟨[],y⟩,⟨[],record⟩⟩,older,
      fun i => nestedErase (toomChildStackSlots points i),fun i => nestedErase (toomTailPorts tail i)⟩
    have RR : beginReclaim stop = some reclaim := rfl
    obtain ⟨v,hv,V⟩ := A.join Layer
    have H' := toomChargedRoute (toomRawProductTick child) (@toomNestedLeafTick B k)
      (fun r => (beginReclaim r).isSome) (.calculate)
      (fun r => match beginReclaim r with | some f => .reclaim f | none => .calculate r)
      rawReclaimIdle
      (fun r h => by cases E : beginReclaim r <;> simp [toomNestedLeafTick,E,child] at h ⊢)
      (fun r h => by cases E : beginReclaim r <;> simp [toomNestedLeafTick,E] at h ⊢)
      (by simpa only [List.nil_append] using V) (by rw [RR]; rfl)
    rw [RR] at H'
    let cap := toomNestedReclaimWidth k N w
    have CAP : cap = 2*q+(N+N)+L+w := rfl
    have Point (i : Fin (toomStackSlots k)) :
        ∃ bs, toomChildStackSlots points i = ⟨[],bs⟩ ∧ bs.length ≤ 2*q := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine ⟨toomNodeWord w k j.val x,?_,?_⟩
          · simp only [toomChildStackSlots,Fin.append_left,points,xb]
          · rw [show (toomNodeWord w k j.val x).length = q from canonicalBits_length _ _]
            omega
        · refine ⟨toomNodeWord w k j.val y,?_,?_⟩
          · simp only [toomChildStackSlots,Fin.append_left,Fin.append_right,points,yb]
          · rw [show (toomNodeWord w k j.val y).length = q from canonicalBits_length _ _]
            omega
      · refine ⟨zs j,?_,(good j).2⟩
        simp only [toomChildStackSlots,Fin.append_right,points]
    have Side (i : Fin (toomTailSlotCount k)) :
        ∃ bs, toomTailPorts tail i = ⟨[],bs⟩ ∧ bs.length ≤ cap := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine ⟨delays j,by rw [toomTailPorts,Fin.append_left],?_⟩
        have J : j.val ≤ n-1 := by have := j.isLt; omega
        have E := Nat.mul_le_mul_left w J
        have F : w*(n-1) ≤ L := by
          unfold L toomAccumulatorWidth
          omega
        simp only [delays,List.length_replicate]
        omega
      · rw [toomTailPorts,Fin.append_right]
        have Wl : limb.length ≤ cap := by simp only [limb,List.length_replicate]; omega
        have We : extent.length ≤ cap := by simp only [extent,List.length_replicate,X,Y]; omega
        fin_cases j <;> first
          | exact ⟨[],rfl,Nat.zero_le cap⟩
          | exact ⟨limb,rfl,Wl⟩
          | exact ⟨extent,rfl,We⟩
    have Clean := mountedToomNestedReclaim reclaim (2*cap+2)
      (fun i => by
        obtain ⟨bs,Eq,Bd⟩ := Point i
        change (nestedErase (toomChildStackSlots points i)).phase = .gather ∧
          eraseCost (toomChildStackSlots points i).past (toomChildStackSlots points i).rest ≤ _
        rw [Eq]; simp [nestedErase,eraseCost]; omega)
      (fun i => by
        obtain ⟨bs,Eq,Bd⟩ := Side i
        change (nestedErase (toomTailPorts tail i)).phase = .gather ∧
          eraseCost (toomTailPorts tail i).past (toomTailPorts tail i).rest ≤ _
        rw [Eq]; simp [nestedErase,eraseCost,Bd])
    obtain ⟨cost,G,E⟩ := H'.join Clean
    have Fit : represented id x*represented id y < 2^(x.length+y.length) := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ (represented_lt id x).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (represented_lt id y) (Nat.two_pow_pos _))
    have R : represented id record = represented id x*represented id y := by
      unfold record canonicalBits
      rw [represented_map]
      exact (encode_read _ _ 0 0 Fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    refine ⟨cost,?_,record,?_,?_,R,by simp [record,canonicalBits_length,X,Y]⟩
    · simp only [X,Y] at ht
      simp only [extent,List.length_replicate,X,Y] at hu
      change cost ≤ mountedToomRawBudget k w (N+N)+
        mountedToomStackLayerBudget w k (schoolbookBaseBudget q q) N N (N+N)+2*cap+7
      omega
    · have C := congrArg Prod.fst E
      simpa only [mountedToomNestedLeaf,reclaim] using congrArg (fun s => (mountedToomNestedLeaf B k hk).leave s) C
    · exact congrArg Prod.snd E

/-- One genuine nested call of a mounted parent into an actual raw
Toom layer. Its children are the mounted reusable schoolbook leaves.
All of this runs on exactly the parent's physical loaned port bank
and stack; the former cursor and original data are returned. This
is a two-level execution result, not an arbitrary-depth recurrence. -/
theorem mountedToomTwoLevelCall {B : Type} {k : Nat} (hk : 0 < k) (bank : B)
    (i : Fin (toomPointCount k)) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (hold : ToomPendingReadback k) (older : ToomLiveStack k) {q F : Nat} (w : Nat)
    (lo : q ≤ k*w) (hi : k*w < q+k)
    (X : ∀ j, (xs j).length = q) (Y : ∀ j, (ys j).length = q)
    (Z : ∀ j, (zs j).length ≤ 2*q) (blank : zs i = [])
    (rewound : ∀ j, (toomTailPorts hold j).past = [])
    (side : ∀ j, (toomTailPorts hold j).rest.length ≤ F) :
    ∃ record,
      represented id record = represented id (xs i)*represented id (ys i) ∧
      record.length ≤ 2*q ∧
      ChargedSegment (toomThreadedFullCallTick (mountedToomNestedLeaf B k hk))
        (.begin (.children (.choose ⟨i.val,by have := i.isLt; omega⟩ bank (toomChildSlotsOfWords xs ys zs)) hold)
          blankToomCallRails older)
        (.returned (.children (.choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record))) hold)
          blankToomCallRails older)
        [] (mountedToomFullStackCallBudget k q F (mountedToomNestedLeafBudget k q w)) :=
  mountedToomThreadedFullCall (mountedToomNestedLeaf B k hk) bank i xs ys zs hold older
    X Y Z blank rewound side (mountedToomNestedLeafBound B k hk bank q w lo hi)

end PrimeFieldTapeLedger.ReducedAddTape
