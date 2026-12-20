import FactorizationAlgebra.MountedToomLayer

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Each slot is a real mounted head. At fixed arity, the whole bank is a
fixed product of one-head sweeps, not a bulk operation on one tape. -/
structure ToomRecycleWipe (k : Nat) where
  left : Fin (toomPointCount k) → EraseHead Bool
  right : Fin (toomPointCount k) → EraseHead Bool
  products : Fin (toomPointCount k) → EraseHead Bool

private def eraseStart (p : WordHead) : EraseHead Bool := ⟨.gather,p.past,p.rest⟩
private def erasePort (p : EraseHead Bool) : WordHead := ⟨p.past,p.rest⟩
private def erased : EraseHead Bool := ⟨.ready,[],[]⟩

private def cleanHead (p : EraseHead Bool) : Bool :=
  match p.phase with
  | .ready => true
  | _ => false

private def sweepDone {k : Nat} (s : ToomRecycleWipe k) : Bool :=
  (List.ofFn (fun i => cleanHead (s.left i) && cleanHead (s.right i) && cleanHead (s.products i))).all id

/-- Each active component sweeps or erases only its own adjacent cell.
The tape count is fixed once the arity is fixed. -/
def toomRecycleWipeTick {k : Nat} (s : ToomRecycleWipe k) : ToomRecycleWipe k × List Bool :=
  (⟨fun i => (eraseHeadTick (s.left i)).1,fun i => (eraseHeadTick (s.right i)).1,
    fun i => (eraseHeadTick (s.products i)).1⟩,[])

private theorem localEraseIdle (p : EraseHead Bool) (H : cleanHead p = true) :
    eraseHeadTick p = (p,[]) := by
  cases p with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

private theorem toomRecycleWipeIdle {k : Nat} (s : ToomRecycleWipe k) (H : sweepDone s = true) :
    toomRecycleWipeTick s = (s,[]) := by
  have K (i : Fin (toomPointCount k)) :
      (cleanHead (s.left i) = true ∧ cleanHead (s.right i) = true) ∧ cleanHead (s.products i) = true := by
    have V := List.all_eq_true.mp H _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa only [id_eq,Bool.and_eq_true] using V
  have L : (fun i => (eraseHeadTick (s.left i)).1) = s.left := by
    funext i; rw [localEraseIdle _ (K i).1.1]
  have R : (fun i => (eraseHeadTick (s.right i)).1) = s.right := by
    funext i; rw [localEraseIdle _ (K i).1.2]
  have Z : (fun i => (eraseHeadTick (s.products i)).1) = s.products := by
    funext i; rw [localEraseIdle _ (K i).2]
  simp [toomRecycleWipeTick,L,R,Z]

private theorem sweepExecute {k : Nat} (u : Nat) (s : ToomRecycleWipe k) :
    execute toomRecycleWipeTick u s =
      (⟨fun i => (execute eraseHeadTick u (s.left i)).1,
        fun i => (execute eraseHeadTick u (s.right i)).1,
        fun i => (execute eraseHeadTick u (s.products i)).1⟩,[]) := by
  induction u generalizing s with
  | zero => cases s; rfl
  | succ u ih => simp only [execute.eq_2,toomRecycleWipeTick,ih,List.nil_append]

def toomWipeStart {k : Nat} (left right products : ToomPoints k) : ToomRecycleWipe k :=
  ⟨fun i => eraseStart (left i),fun i => eraseStart (right i),fun i => eraseStart (products i)⟩

/-- All three actual banks can be erased under one common physical cap. -/
theorem mountedToomBankWipe {k : Nat} (left right products : Fin (toomPointCount k) → List Bool)
    (q : Nat) (l : ∀ i, (left i).length ≤ q) (r : ∀ i, (right i).length ≤ q)
    (p : ∀ i, (products i).length ≤ 2*q) :
    execute toomRecycleWipeTick (4*q+2)
      (toomWipeStart (fun i => ⟨[],left i⟩) (fun i => ⟨[],right i⟩) (fun i => ⟨[],products i⟩)) =
      (⟨fun _ => erased,fun _ => erased,fun _ => erased⟩,[]) := by
  have H (bits : List Bool) (bound : bits.length ≤ 2*q) :
      (execute eraseHeadTick (4*q+2) ⟨.gather,[],bits⟩).1 = erased := by
    rw [eraseHeadAtCap [] bits _ (by unfold eraseCost; simp only [List.length_nil,Nat.zero_add]; omega)]
    rfl
  have L (i) : (left i).length ≤ 2*q := by have := l i; omega
  have R (i) : (right i).length ≤ 2*q := by have := r i; omega
  simp only [sweepExecute,toomWipeStart,eraseStart,H _ (L _),H _ (R _),H _ (p _)]

inductive ToomSeedPhase where
  | write | rewind | ready

/-- Index the separate fixed output tapes of one physical zeroing pass.
The actual width master is moved, not measured by host code. -/
structure ToomSeedGroup (I : Type) where
  phase : ToomSeedPhase
  master : WordHead
  outputs : I → WordHead

private def writeZeroRight (s : WordHead) : WordHead := ⟨false::s.past,s.rest.tail⟩

private def backOne (s : WordHead) : WordHead :=
  match s.past with
  | [] => s
  | b::bs => ⟨bs,b::s.rest⟩

def toomSeedTick {I : Type} (s : ToomSeedGroup I) : ToomSeedGroup I × List Bool :=
  match s.phase with
  | .write =>
    match s.master.rest with
    | [] => ({s with phase := .rewind},[])
    | b::bs => (⟨.write,s.master.advance b bs,fun i => writeZeroRight (s.outputs i)⟩,[])
  | .rewind =>
    match s.master.past with
    | [] => ({s with phase := .ready},[])
    | _::_ => (⟨.rewind,backOne s.master,fun i => backOne (s.outputs i)⟩,[])
  | .ready => (s,[])

private def seedDone {I : Type} (s : ToomSeedGroup I) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem seedIdle {I : Type} (s : ToomSeedGroup I) (h : seedDone s = true) :
    toomSeedTick s = (s,[]) := by
  cases s with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

private theorem fanWrite {I : Type} (src pre past : List Bool) :
    execute toomSeedTick (src.length+1) (⟨.write,⟨pre,src⟩,fun _ => ⟨past,[]⟩⟩ : ToomSeedGroup I) =
      (⟨.rewind,⟨src.reverse++pre,[]⟩,fun _ => ⟨List.replicate src.length false++past,[]⟩⟩,[]) := by
  induction src generalizing pre past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [toomSeedTick,WordHead.advance,writeZeroRight,List.tail_nil,List.nil_append,ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem fanBack {I : Type} (past rest out : List Bool) :
    execute toomSeedTick (past.length+1)
      (⟨.rewind,⟨past,rest⟩,fun _ => ⟨List.replicate past.length false,out⟩⟩ : ToomSeedGroup I) =
      (⟨.ready,⟨[],past.reverse++rest⟩,fun _ => ⟨[],List.replicate past.length false++out⟩⟩,[]) := by
  induction past generalizing rest out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [toomSeedTick,List.replicate_succ,backOne,List.nil_append,ih]
    have E : List.replicate bs.length false++false::out = false::(List.replicate bs.length false++out) := by
      change List.replicate bs.length false++([false]++out) = _
      rw [← List.append_assoc,← List.replicate_succ',List.replicate_succ]
      rfl
    simp only [List.reverse_cons,List.append_assoc,E,List.cons_append,List.nil_append]

/-- Seed each real blank target tape in precisely the width of the
actual mounted master, then restore both master and targets to origin.
This is used only with fixed finite sets of target tapes. -/
theorem mountedToomZeroGroup {I : Type} (ruler : List Bool) :
    execute toomSeedTick (2*ruler.length+2)
      (⟨.write,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩ : ToomSeedGroup I) =
      (⟨.ready,⟨[],ruler⟩,fun _ => ⟨[],List.replicate ruler.length false⟩⟩,[]) := by
  rw [show 2*ruler.length+2 = (ruler.length+1)+(ruler.length+1) by omega,execute_add,fanWrite]
  have E := fanBack (I := I) ruler.reverse [] []
  simpa only [List.append_nil,List.nil_append,List.length_reverse,List.reverse_reverse] using E

/-- No element of this record is zeroed, copied, or reset by recycling.
In particular the previous result is still the actual output head. -/
structure ToomRecycleRetained (B : Type) (k : Nat) where
  workspace : B
  rails : ToomOperandReturns
  delays : ToomPoints k
  outRuler : WordHead
  dividerScratch : WordHead
  previousResult : WordHead

abbrev ToomPointSeedSlot (k : Nat) := Fin (toomPointCount k) ⊕ Fin (toomPointCount k)

structure ToomRecycled (B : Type) (k : Nat) where
  retain : ToomRecycleRetained B k
  leftZeros : ToomPoints k
  rightZeros : ToomPoints k
  products : ToomPoints k
  accumulator : WordHead
  pointMaster : WordHead
  accumulatorMaster : WordHead

inductive ToomFrameRecycleState (B : Type) (k : Nat) where
  | wipe (s : ToomRecycleWipe k) (acc : WordHead) (retain : ToomRecycleRetained B k)
      (pointMaster accumulatorMaster : WordHead)
  | points (s : ToomSeedGroup (ToomPointSeedSlot k)) (acc : WordHead) (products : ToomPoints k)
      (retain : ToomRecycleRetained B k) (accumulatorMaster : WordHead)
  | accumulator (s : ToomSeedGroup Unit) (leftZeros rightZeros products : ToomPoints k)
      (retain : ToomRecycleRetained B k) (pointMaster : WordHead)
  | ready (f : ToomRecycled B k)

private def wipeExit {B : Type} {k : Nat} (acc : WordHead) (p : ToomRecycleRetained B k)
    (qMaster LMaster : WordHead) (s : ToomRecycleWipe k) : ToomFrameRecycleState B k :=
  .points ⟨.write,qMaster,fun i => match i with
      | .inl j => erasePort (s.left j)
      | .inr j => erasePort (s.right j)⟩ acc
    (fun j => erasePort (s.products j)) p LMaster

private def pointsExit {B : Type} {k : Nat} (acc : WordHead) (products : ToomPoints k)
    (p : ToomRecycleRetained B k) (LMaster : WordHead) (s : ToomSeedGroup (ToomPointSeedSlot k)) :
    ToomFrameRecycleState B k :=
  .accumulator ⟨.write,LMaster,fun _ => acc⟩ (fun i => s.outputs (.inl i))
    (fun i => s.outputs (.inr i)) products p s.master

private def accExit {B : Type} {k : Nat} (a b z : ToomPoints k) (p : ToomRecycleRetained B k)
    (qMaster : WordHead) (s : ToomSeedGroup Unit) : ToomFrameRecycleState B k :=
  .ready ⟨p,a,b,z,s.outputs (),qMaster,s.master⟩

/-- The prior result, original input heads, and frame rulers remain
mounted while the no-longer-needed point/product banks are cleared and
the existing blank accumulator and point tapes are zero-filled. -/
def toomFrameRecycleTick {B : Type} {k : Nat} :
    ToomFrameRecycleState B k → ToomFrameRecycleState B k × List Bool
  | .wipe s acc p qMaster LMaster =>
    if sweepDone s then (wipeExit acc p qMaster LMaster s,[])
    else let v := toomRecycleWipeTick s; (.wipe v.1 acc p qMaster LMaster,v.2)
  | .points s acc products p LMaster =>
    if seedDone s then (pointsExit acc products p LMaster s,[])
    else let v := toomSeedTick s; (.points v.1 acc products p LMaster,v.2)
  | .accumulator s a b z p qMaster =>
    if seedDone s then (accExit a b z p qMaster s,[])
    else let v := toomSeedTick s; (.accumulator v.1 a b z p qMaster,v.2)
  | s@(.ready _) => (s,[])

def toomRecycleInput {B : Type} {k : Nat} (p : ToomRecycleRetained B k)
    (acc : WordHead) (left right products : ToomPoints k)
    (qMaster LMaster : WordHead) : ToomFrameRecycleState B k :=
  .wipe (toomWipeStart left right products) acc p qMaster LMaster

/-- Dispatch directly from the actual completed mounted layer endpoint.
The blank numerator accumulator comes from the fixed divider's cleanup;
the previous output port is protected, not recycled by assumption. -/
def beginToomFrameRecycle {B S : Type} {k : Nat} (s : MountedToomLayerState B S k)
    (qMaster LMaster : WordHead) : Option (ToomFrameRecycleState B k) :=
  match s with
  | .readback (.normalize (.ready acc scratch ruler output) samples) p =>
    some (toomRecycleInput ⟨p.workspace,p.rails,samples.delays,ruler,scratch,output⟩
      acc p.leftOperands p.rightOperands samples.samples qMaster LMaster)
  | _ => none

def toomFrameRecycleBudget (q L : Nat) : Nat := 6*q+2*L+9


def recycledToomFrame {B : Type} {k : Nat} (p : ToomRecycleRetained B k)
    (qMaster LMaster : List Bool) : ToomRecycled B k :=
  ⟨p,fun _ => ⟨[],List.replicate qMaster.length false⟩,
    fun _ => ⟨[],List.replicate qMaster.length false⟩,
    fun _ => ⟨[],[]⟩,⟨[],List.replicate LMaster.length false⟩,⟨[],qMaster⟩,⟨[],LMaster⟩⟩

/-- Physically reclaim the mounted point and product banks and re-seed
the same physical point tapes and signed accumulator with zero words.
The accumulator is blank from the completed divider. Two already
mounted read-only masters prescribe the destination widths. The old
result, original sources, child bank and other rulers are untouched. -/
theorem mountedToomFrameRecycle {B : Type} {k : Nat} (p : ToomRecycleRetained B k)
    (left right products : Fin (toomPointCount k) → List Bool)
    (qMaster LMaster : List Bool)
    (l : ∀ i, (left i).length ≤ qMaster.length)
    (r : ∀ i, (right i).length ≤ qMaster.length)
    (z : ∀ i, (products i).length ≤ 2*qMaster.length) :
    ChargedSegment toomFrameRecycleTick
      (toomRecycleInput p ⟨[],[]⟩ (fun i => ⟨[],left i⟩) (fun i => ⟨[],right i⟩)
        (fun i => ⟨[],products i⟩) ⟨[],qMaster⟩ ⟨[],LMaster⟩)
      (.ready (recycledToomFrame p qMaster LMaster)) []
      (toomFrameRecycleBudget qMaster.length LMaster.length) := by
  let q := qMaster.length
  let L := LMaster.length
  let points0 : ToomSeedGroup (ToomPointSeedSlot k) := ⟨.write,⟨[],qMaster⟩,fun _ => ⟨[],[]⟩⟩
  let acc0 : ToomSeedGroup Unit := ⟨.write,⟨[],LMaster⟩,fun _ => ⟨[],[]⟩⟩
  let cleared : ToomRecycleWipe k := ⟨fun _ => erased,fun _ => erased,fun _ => erased⟩
  have W := mountedToomBankWipe left right products q l r z
  have WD : sweepDone cleared = true := by
    simp [sweepDone,cleared,cleanHead,erased]
  have A : ChargedSegment toomFrameRecycleTick
      (toomRecycleInput p ⟨[],[]⟩ (fun i => ⟨[],left i⟩) (fun i => ⟨[],right i⟩)
        (fun i => ⟨[],products i⟩) ⟨[],qMaster⟩ ⟨[],LMaster⟩)
      (.points points0 ⟨[],[]⟩ (fun _ => ⟨[],[]⟩) p ⟨[],LMaster⟩) [] (4*q+3) := by
    have H := toomChargedRoute toomRecycleWipeTick toomFrameRecycleTick sweepDone
      (fun s => .wipe s ⟨[],[]⟩ p ⟨[],qMaster⟩ ⟨[],LMaster⟩)
      (wipeExit ⟨[],[]⟩ p ⟨[],qMaster⟩ ⟨[],LMaster⟩) toomRecycleWipeIdle
      (fun s h => by simp [toomFrameRecycleTick,h]) (fun s h => by simp [toomFrameRecycleTick,h])
      (stop := cleared) W WD
    have E : wipeExit ⟨[],[]⟩ p ⟨[],qMaster⟩ ⟨[],LMaster⟩ cleared =
        .points points0 ⟨[],[]⟩ (fun _ => ⟨[],[]⟩) p ⟨[],LMaster⟩ := by
      have U : (fun i : ToomPointSeedSlot k => match i with
        | .inl _ => erasePort erased | .inr _ => erasePort erased) = (fun _ => (⟨[],[]⟩ : WordHead)) := by
        funext i; cases i <;> rfl
      simp only [wipeExit,cleared,points0]
      rw [U]; rfl
    rw [E] at H
    exact H
  let pt : ToomPoints k := fun _ => ⟨[],List.replicate q false⟩
  let products : ToomPoints k := fun _ => ⟨[],[]⟩
  have B' : ChargedSegment toomFrameRecycleTick
      (.points points0 ⟨[],[]⟩ products p ⟨[],LMaster⟩)
      (.accumulator acc0 pt pt products p ⟨[],qMaster⟩) [] (2*q+3) := by
    exact toomChargedRoute toomSeedTick toomFrameRecycleTick seedDone
      (fun s => .points s ⟨[],[]⟩ products p ⟨[],LMaster⟩)
      (pointsExit ⟨[],[]⟩ products p ⟨[],LMaster⟩) seedIdle
      (fun s h => by simp [toomFrameRecycleTick,h]) (fun s h => by simp [toomFrameRecycleTick,h])
      (mountedToomZeroGroup qMaster) rfl
  have C : ChargedSegment toomFrameRecycleTick
      (.accumulator acc0 pt pt products p ⟨[],qMaster⟩)
      (.ready (recycledToomFrame p qMaster LMaster)) [] (2*L+3) := by
    exact toomChargedRoute toomSeedTick toomFrameRecycleTick seedDone
      (fun s => .accumulator s pt pt products p ⟨[],qMaster⟩)
      (accExit pt pt products p ⟨[],qMaster⟩) seedIdle
      (fun s h => by simp [toomFrameRecycleTick,h]) (fun s h => by simp [toomFrameRecycleTick,h])
      (mountedToomZeroGroup LMaster) rfl
  obtain ⟨t,ht,E⟩ := (A.join B').join C
  refine ⟨t,?_,E⟩
  change t ≤ 6*q+2*L+9
  omega

/-- These are returned to the calling frame, not discarded or erased.
The next output destination is a distinct passed-in actual head. -/
structure ToomReleasedPorts where
  leftSource : WordHead
  rightSource : WordHead
  previousResult : WordHead
  pointMaster : WordHead
  accumulatorMaster : WordHead

/-- A stationary port handoff. No tape contents are synthesized: the
next layer gets the actual zeroed heads, preserved rulers, and blank
scratch, while the caller receives the old inputs/result and masters. -/
def restartToomSibling {B S : Type} {k : Nat} (s : ToomFrameRecycleState B k)
    (left right output : WordHead) : Option (ToomReleasedPorts × MountedToomLayerState B S k) :=
  match s with
  | .ready f =>
    let p := f.retain
    let r := p.rails
    some (⟨r.leftSource,r.rightSource,p.previousResult,f.pointMaster,f.accumulatorMaster⟩,
      .left (.limb ⟨0,by omega⟩ f.leftZeros ⟨left,r.ruler⟩ r.scratch r.delay)
        ⟨p.workspace,right,f.rightZeros,f.products,⟨p.delays,f.accumulator,p.outRuler,p.dividerScratch,output⟩⟩)
  | _ => none

private theorem toomReplicateZero (n : Nat) :
    canonicalBits n 0 = List.replicate n false := by
  have V (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · simp [canonicalBits_length]
  · unfold canonicalBits
    rw [represented_map,V]
    exact (encode_read _ 0 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Direct sibling-reuse theorem for the real mounted Toom terminal.
The previous normalized product is handed back intact. The next sibling
takes the reset same-width tapes through the existing layer entry,
using a separately supplied blank product port. Initial master creation,
depth-changing ruler generation, and recursive push/pop are not claimed. -/
theorem mountedToomSiblingFrame {B S : Type} (bank : B) (w k : Nat)
    (oldX oldY nextX nextY limbRuler outRuler oldResult qMaster LMaster : List Bool)
    (samples delays : Fin (toomPointCount k) → List Bool)
    (sq : qMaster.length = toomPointWidth w k)
    (sL : LMaster.length = toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k))
    (bounded : ∀ i, (samples i).length ≤ 2*toomPointWidth w k) :
    let terminal : MountedToomLayerState B S k :=
      .readback (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩ ⟨[],oldResult⟩)
        (preparedToomSampleBank samples delays))
        ⟨bank,⟨⟨[],oldX⟩,⟨[],oldY⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
          fun i => ⟨[],toomNodeWord w k i.val oldX⟩,fun i => ⟨[],toomNodeWord w k i.val oldY⟩⟩
    ∃ start ready : ToomFrameRecycleState B k,
      beginToomFrameRecycle terminal ⟨[],qMaster⟩ ⟨[],LMaster⟩ = some start ∧
      ChargedSegment toomFrameRecycleTick start ready [] (toomFrameRecycleBudget qMaster.length LMaster.length) ∧
      restartToomSibling (S := S) ready ⟨[],nextX⟩ ⟨[],nextY⟩ ⟨[],[]⟩ =
        some (⟨⟨[],oldX⟩,⟨[],oldY⟩,⟨[],oldResult⟩,⟨[],qMaster⟩,⟨[],LMaster⟩⟩,
          mountedToomLayerInput bank w k nextX nextY limbRuler outRuler delays) := by
  let p : ToomRecycleRetained B k :=
    ⟨bank,⟨⟨[],oldX⟩,⟨[],oldY⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
      fun i => ⟨[],delays i⟩,⟨[],outRuler⟩,⟨[],[]⟩,⟨[],oldResult⟩⟩
  let xs (i : Fin (toomPointCount k)) := toomNodeWord w k i.val oldX
  let ys (i : Fin (toomPointCount k)) := toomNodeWord w k i.val oldY
  have X (i) : (xs i).length ≤ qMaster.length := by rw [sq]; exact (canonicalBits_length _ _).le
  have Y (i) : (ys i).length ≤ qMaster.length := by rw [sq]; exact (canonicalBits_length _ _).le
  have Z (i) : (samples i).length ≤ 2*qMaster.length := by rw [sq]; exact bounded i
  have A := mountedToomFrameRecycle p xs ys samples qMaster LMaster X Y Z
  refine ⟨_,_,rfl,A,?_⟩
  simp only [restartToomSibling,recycledToomFrame,p,sq,sL,← toomReplicateZero (toomPointWidth w k)]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
