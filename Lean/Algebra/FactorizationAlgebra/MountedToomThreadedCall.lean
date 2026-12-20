import FactorizationAlgebra.MountedToomFullStackCall

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All activations share one physical stack tape. The list is the
nearest-first cells left of the current cursor; its other side is
blank at a call boundary. -/
abbrev ToomLiveStack (k : Nat) := List (WordFrameCell (ToomStackTag k))

structure StackMountedProduct (B S : Type) (k : Nat) where
  enter : ReusableProductPorts B → ToomLiveStack k → S
  tick : S → S × List Bool
  leave : S → Option (ReusableProductPorts B × ToomLiveStack k)

/-- A reusable child receives ownership of the one stack head and
returns it at exactly its entry cursor. Intermediate transitions may
operate on that same stack. -/
structure StackMountedProductBound {B S : Type} {k : Nat} (P : StackMountedProduct B S k)
    (bank : B) (X Y budget : Nat) : Prop where
  idle : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[])
  run : ∀ (x y : List Bool), x.length = X → y.length = Y → ∀ (stack : ToomLiveStack k),
    ∃ t ≤ budget, ∃ prod : List Bool,
      P.leave (execute P.tick t (P.enter ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ stack)).1 =
        some (⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],prod⟩⟩,stack) ∧
      (execute P.tick t (P.enter ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ stack)).2 = [] ∧
      represented id prod = represented id x * represented id y ∧
      prod.length ≤ X+Y

private abbrev DescentFrame (k : Nat) := WordFrameState (ToomStackTag k) (toomStackSlots k)
private abbrev DescentStack (k : Nat) := ToomLiveStack k
private abbrev TailState (k : Nat) := WordFrameState (ToomStackTag k) (toomTailSlotCount k)
private abbrev TailStack (k : Nat) := ToomLiveStack k
private abbrev ChildHoldBank (B : Type) (k : Nat) := B × ToomTailPorts k

/-- There is no suspended copy of the stack in the child phase:
the child is the unique owner of the actual tape head. -/
inductive ToomThreadedDescentState (B S : Type) (k : Nat) where
  | dispatch (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (older : DescentStack k)
  | push (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails) (frame : DescentFrame k)
  | child (site : Fin (toomPointCount k)) (s : S)
  | pop (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails) (frame : DescentFrame k)
  | returned (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (older : DescentStack k)
  | bad

inductive ToomThreadedFullCallState (B S : Type) (k : Nat) where
  | begin (parent : MountedToomLayerState B Unit k) (parking : ToomCallRails) (older : TailStack k)
  | save (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (f : TailState k)
  | descend (s : ToomThreadedDescentState (ChildHoldBank B k) S k)
  | restore (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (f : TailState k)
  | returned (parent : MountedToomLayerState B Unit k) (parking : ToomCallRails) (older : TailStack k)
  | bad

private def toomTailWords {k : Nat} (h : ToomPendingReadback k) (j : Nat) : List Bool :=
  if v : j < toomTailSlotCount k then (toomTailPorts h ⟨j,v⟩).rest else []

private def pushDone {k : Nat} (f : DescentFrame k) : Bool :=
  match f.phase with
  | .pushed => true
  | _ => false

private def popDone {k : Nat} (f : DescentFrame k) : Bool :=
  match f.phase with
  | .popped _ => true
  | _ => false

private theorem pushIdle {k : Nat} (f : DescentFrame k) (h : pushDone f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨f,_,_⟩
  cases f <;> first | rfl | contradiction

private theorem popIdle {k : Nat} (f : DescentFrame k) (h : popDone f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨f,_,_⟩
  cases f <;> first | rfl | contradiction

private def enterStackChild {B S : Type} {k : Nat} (P : StackMountedProduct (ToomDescentBank B k) S k)
    (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails)
    (f : DescentFrame k) : ToomThreadedDescentState B S k :=
  .child site (P.enter ⟨(bank,f.slots),active.left,active.right,active.product⟩ f.stack)

private def leaveStackChild {B S : Type} {k : Nat} (P : StackMountedProduct (ToomDescentBank B k) S k)
    (site : Fin (toomPointCount k)) (s : S) : ToomThreadedDescentState B S k :=
  match P.leave s with
  | none => .child site s
  | some (p,saved) => .pop site p.bank.1 ⟨p.left,p.right,p.product⟩ (wordFramePopInput p.bank.2 saved)

private def returnFromPop {B S : Type} {k : Nat} (site : Fin (toomPointCount k)) (bank : B)
    (active : ToomCallRails) (f : DescentFrame k) : ToomThreadedDescentState B S k :=
  match resumeToomChildPop (S := Unit) bank f with
  | some (.choose count bank slots,older) =>
    if count.val = site.val then
      .returned (.choose (nextStackSite site) bank (toomSwapSite slots site active))
        (toomSiteRails slots site) older
    else .bad
  | _ => .bad

/-- One priced call and return on a fixed set of heads: park the
selected site, suspend the remaining site bank, run the supplied
physical child on the selected sites and the newly freed work bank,
pop the same frame onto those returned heads, and resume the parent.
The child owns the actual live saved cursor. Return passes its actual
restored cursor directly into physical pop. -/
def toomThreadedDescentTick {B S : Type} {k : Nat} (P : StackMountedProduct (ToomDescentBank B k) S k) :
    ToomThreadedDescentState B S k → ToomThreadedDescentState B S k × List Bool
  | .dispatch (.choose count bank slots) parking older =>
    if h : count.val < toomPointCount k then
      let i : Fin (toomPointCount k) := ⟨count.val,h⟩
      let parked := toomSwapSite slots i parking
      (.push i bank (toomSiteRails slots i)
        (wordFramePushInput count (toomChildStackSlots parked) older),[])
    else (.bad,[])
  | .dispatch _ _ _ => (.bad,[])
  | .push i bank active f =>
    if pushDone f then (enterStackChild P i bank active f,[])
    else let v := wordFrameTick f; (.push i bank active v.1,v.2)
  | .child i s =>
    if (P.leave s).isSome then (leaveStackChild P i s,[])
    else let v := P.tick s; (.child i v.1,v.2)
  | .pop i bank active f =>
    if popDone f then (returnFromPop i bank active f,[])
    else let v := wordFrameTick f; (.pop i bank active v.1,v.2)
  | s@(.returned _ _ _) | s@.bad => (s,[])

private theorem putRestore {k : Nat} (xs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) :
    toomPut (toomPut xs i []) i (xs i) = xs := by
  funext j
  by_cases H : j=i
  · subst j; simp [toomPut]
  · simp [toomPut,H]

private theorem putTwice {k : Nat} (xs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) (z : List Bool) :
    toomPut (toomPut xs i []) i z = toomPut xs i z := by
  funext j
  by_cases H : j=i <;> simp [toomPut,H]

private theorem swapWords {k : Nat} (xs ys zs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) (x y z : List Bool) :
    toomSwapSite (toomChildSlotsOfWords xs ys zs) i ⟨⟨[],x⟩,⟨[],y⟩,⟨[],z⟩⟩ =
      toomChildSlotsOfWords (toomPut xs i x) (toomPut ys i y) (toomPut zs i z) := by
  have E (w : Fin (toomPointCount k) → List Bool) (a : List Bool) :
      (fun j => (if j=i then ⟨[],a⟩ else ⟨[],w j⟩ : WordHead)) =
        fun j => ⟨[],toomPut w i a j⟩ := by
    funext j
    by_cases H : j=i <;> simp [toomPut,H]
  simp only [toomSwapSite,toomChildSlotsOfWords,E]

private theorem parkedWidth {k : Nat} (xs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) {q : Nat} (h : ∀ j, (xs j).length ≤ q) :
    ∀ j, (toomPut xs i [] j).length ≤ q := by
  intro j
  by_cases H : j=i <;> simp [toomPut,H,h]

/-- Actual charged physical dispatch and return at one site, with a
supplied reusable child on the same released bank. The result replaces
only that site's blank product, the original inputs and other products
are preserved, and all three parking heads and the old stack cursor
are restored. No separate child-sized word bank is allocated by this
controller. -/
theorem mountedToomThreadedDescent {B S : Type} {k : Nat}
    (P : StackMountedProduct (ToomDescentBank B k) S k) (bank : B)
    (i : Fin (toomPointCount k)) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (older : DescentStack k) {q C : Nat} (X : ∀ j, (xs j).length = q)
    (Y : ∀ j, (ys j).length = q) (Z : ∀ j, (zs j).length ≤ 2*q) (blank : zs i = [])
    (M : StackMountedProductBound P (bank,toomBankBlank k) q q C) :
    ∃ record,
      represented id record = represented id (xs i)*represented id (ys i) ∧
      record.length ≤ 2*q ∧
      ChargedSegment (toomThreadedDescentTick P)
        (.dispatch (.choose ⟨i.val,by have := i.isLt; omega⟩ bank (toomChildSlotsOfWords xs ys zs))
          blankToomCallRails older)
        (.returned (.choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record)))
          blankToomCallRails older)
        [] (mountedToomStackDescentBudget k q C) := by
  let count : ToomStackTag k := ⟨i.val,by have := i.isLt; omega⟩
  let x := toomPut xs i []
  let y := toomPut ys i []
  let z := toomPut zs i []
  let parked := toomChildSlotsOfWords x y z
  let active : ToomCallRails := ⟨⟨[],xs i⟩,⟨[],ys i⟩,⟨[],[]⟩⟩
  let push := wordFramePushInput count (toomChildStackSlots parked) older
  obtain ⟨p,f,E,U,V,R⟩ := mountedToomChildStack (S := Unit) bank count x y z older q
    (parkedWidth xs i (fun j => (X j).le)) (parkedWidth ys i (fun j => (Y j).le)) (parkedWidth zs i Z)
  have PE : p = push := by
    change some (bank,push) = some (bank,p) at E
    exact (congrArg Prod.snd (Option.some.inj E)).symm
  subst p
  obtain ⟨u,hu,HU⟩ := U
  -- Pointwise fields below name the actual cursor obtained by this run.
  let saved := (execute wordFrameTick u push).1.stack
  let post : DescentFrame k := ⟨.pushed,toomBankBlank k,saved⟩
  have PEnd : execute wordFrameTick u push = (post,[]) := by
    change execute wordFrameTick u push = (⟨.pushed,toomBankBlank k,_⟩,[]) at HU
    have H := congrArg (fun r : DescentFrame k × List Bool => r.1.stack) HU
    simpa only [post,saved,H] using HU
  have Pop : ChargedSegment wordFrameTick (wordFramePopInput (toomBankBlank k) saved) f []
      (toomChildPopBudget k q) := by
    change ChargedSegment wordFrameTick
      (wordFramePopInput (fun _ => ⟨[],[]⟩) ((execute wordFrameTick u push).1.stack)) f []
      (toomChildPopBudget k q)
    rw [HU]
    exact V
  have A : ChargedSegment (toomThreadedDescentTick P)
      (.dispatch (.choose count bank (toomChildSlotsOfWords xs ys zs)) blankToomCallRails older)
      (.push i bank active push) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    have H : toomSwapSite (toomChildSlotsOfWords xs ys zs) i blankToomCallRails = parked :=
      swapWords xs ys zs i [] [] []
    have J : toomSiteRails (toomChildSlotsOfWords xs ys zs) i = active := by
      simp only [toomSiteRails,toomChildSlotsOfWords,active,blank]
    simp only [execute,toomThreadedDescentTick,count,i.isLt,dite_true,H,J,push,List.append_nil]
  have FullPush := toomChargedRoute wordFrameTick (toomThreadedDescentTick P) pushDone
    (fun s => .push i bank active s) (enterStackChild P i bank active) pushIdle
    (fun s h => by simp [toomThreadedDescentTick,h]) (fun s h => by simp [toomThreadedDescentTick,h]) PEnd rfl
  let start := P.enter ⟨(bank,toomBankBlank k),active.left,active.right,active.product⟩ saved
  change ChargedSegment (toomThreadedDescentTick P) (.push i bank active push) (.child i start) [] (u+1)
    at FullPush
  obtain ⟨c,hc,record,HC,ZC,Value,Width⟩ := M.run (xs i) (ys i) (X i) (Y i) saved
  change P.leave (execute P.tick c start).1 =
    some (⟨(bank,toomBankBlank k),⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩,saved) at HC
  change (execute P.tick c start).2 = [] at ZC
  have ChildRun : execute P.tick c start = ((execute P.tick c start).1,[]) := Prod.ext rfl ZC
  have FullChild := toomChargedRoute P.tick (toomThreadedDescentTick P) (fun s => (P.leave s).isSome)
    (.child i) (leaveStackChild P i) M.idle
    (fun s h => by simp [toomThreadedDescentTick,h]) (fun s h => by simp [toomThreadedDescentTick,h])
    ChildRun (by rw [HC]; rfl)
  let result : ToomCallRails := ⟨⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩
  have Child : ChargedSegment (toomThreadedDescentTick P) (.child i start)
      (.pop i bank result (wordFramePopInput (toomBankBlank k) saved)) [] (c+1) := by
    simpa only [leaveStackChild,HC,result] using FullChild
  obtain ⟨v,hv,HV⟩ := Pop
  have F : popDone f = true := by
    rcases f with ⟨phase,slots,tape⟩
    cases phase <;> first | rfl | (change none = some _ at R; exact nomatch R)
  have FullPop := toomChargedRoute wordFrameTick (toomThreadedDescentTick P) popDone
    (fun s => .pop i bank result s) (returnFromPop i bank result) popIdle
    (fun s h => by simp [toomThreadedDescentTick,h]) (fun s h => by simp [toomThreadedDescentTick,h]) HV F
  have Rest : returnFromPop (S := S) i bank result f =
      .returned (.choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record)))
        blankToomCallRails older := by
    have H : toomSwapSite parked i result = toomChildSlotsOfWords xs ys (toomPut zs i record) := by
      change toomSwapSite (toomChildSlotsOfWords x y z) i ⟨⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩ = _
      rw [swapWords]
      simp only [x,y,z,putRestore,putTwice]
    have J : toomSiteRails parked i = blankToomCallRails := by
      simp [parked,toomSiteRails,toomChildSlotsOfWords,x,y,z,toomPut,blankToomCallRails]
    change resumeToomChildPop bank f = some (.choose count bank parked,older) at R
    simp only [returnFromPop,R,count,H,J,ite_true]
  rw [Rest] at FullPop
  obtain ⟨cost,cap,run⟩ := ((A.join FullPush).join Child).join FullPop
  refine ⟨record,Value,by omega,cost,?_,run⟩
  unfold mountedToomStackDescentBudget
  omega

private def tailPushed {k : Nat} (f : TailState k) : Bool :=
  match f.phase with
  | .pushed => true
  | _ => false

private def tailPopped {k : Nat} (f : TailState k) : Bool :=
  match f.phase with
  | .popped _ => true
  | _ => false

private theorem tailPushedIdle {k : Nat} (f : TailState k) (H : tailPushed f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem tailPoppedIdle {k : Nat} (f : TailState k) (H : tailPopped f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private def innerReturned {B S : Type} {k : Nat}
    (s : ToomThreadedDescentState (ChildHoldBank B k) S k) : Bool :=
  match s with
  | .returned _ _ _ => true
  | _ => false

private theorem innerReturnedIdle {B S : Type} {k : Nat}
    (P : StackMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S k)
    (s : ToomThreadedDescentState (ChildHoldBank B k) S k) (H : innerReturned s = true) :
    toomThreadedDescentTick P s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def toomAfterTailSave {B S : Type} {k : Nat} (parent : ToomChildrenState B Unit k)
    (parking : ToomCallRails) (f : TailState k) : ToomThreadedFullCallState B S k :=
  match parent with
  | .choose count bank slots =>
    .descend (.dispatch (.choose count (bank,f.slots) slots) parking f.stack)
  | _ => .bad

private def toomAfterInnerCall {B S : Type} {k : Nat}
    (s : ToomThreadedDescentState (ChildHoldBank B k) S k) : ToomThreadedFullCallState B S k :=
  match s with
  | .returned (.choose count (bank,tail) slots) parking stack =>
    .restore (.choose count bank slots) parking (wordFramePopInput tail stack)
  | _ => .bad

private def toomAfterTailRestore {B S : Type} {k : Nat} (parent : ToomChildrenState B Unit k)
    (parking : ToomCallRails) (f : TailState k) : ToomThreadedFullCallState B S k :=
  match f.phase with
  | .popped tag =>
    if tag.val = toomPointCount k then
      .returned (.children parent (toomTailResume f.slots)) parking f.stack
    else .bad
  | _ => .bad

/-- Save the suspended parent's actual raw operands, rulers, delays,
accumulator and all readback heads to the same stack. The child
receives exactly those newly blank heads in addition to the freed
point bank. Pop the parent side frame using the actual returned
heads. A child may use different prepared widths, subject to its
supplied reusable-kernel contract. -/
def toomThreadedFullCallTick {B S : Type} {k : Nat}
    (P : StackMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S k) :
    ToomThreadedFullCallState B S k → ToomThreadedFullCallState B S k × List Bool
  | .begin (.children parent@(.choose _ _ _) h) parking older =>
    (.save parent parking (wordFramePushInput (toomTailTag k) (toomTailPorts h) older),[])
  | .begin _ _ _ => (.bad,[])
  | .save parent parking f =>
    if tailPushed f then (toomAfterTailSave parent parking f,[])
    else let v := wordFrameTick f; (.save parent parking v.1,v.2)
  | .descend s =>
    if innerReturned s then (toomAfterInnerCall s,[])
    else let v := toomThreadedDescentTick P s; (.descend v.1,v.2)
  | .restore parent parking f =>
    if tailPopped f then (toomAfterTailRestore parent parking f,[])
    else let v := wordFrameTick f; (.restore parent parking v.1,v.2)
  | s@(.returned _ _ _) | s@.bad => (s,[])

/-- A complete interruption of a mounted parent child boundary.
All live non-child heads and prior products return exactly in place,
while the charged child sees one blank reusable physical frame bank,
not a new family of tapes at each level. This theorem concerns one
boundary crossing and assumes the child contract; it gives no
arbitrary-depth machine or recurrence by itself. -/
theorem mountedToomThreadedFullCall {B S : Type} {k : Nat}
    (P : StackMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S k)
    (bank : B) (i : Fin (toomPointCount k)) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (hold : ToomPendingReadback k) (older : TailStack k)
    {q F C : Nat} (X : ∀ j, (xs j).length = q) (Y : ∀ j, (ys j).length = q)
    (Z : ∀ j, (zs j).length ≤ 2*q) (blank : zs i = [])
    (rewound : ∀ j, (toomTailPorts hold j).past = [])
    (side : ∀ j, (toomTailPorts hold j).rest.length ≤ F)
    (M : StackMountedProductBound P ((bank,toomTailBlank k),toomBankBlank k) q q C) :
    ∃ record,
      represented id record = represented id (xs i)*represented id (ys i) ∧
      record.length ≤ 2*q ∧
      ChargedSegment (toomThreadedFullCallTick P)
        (.begin (.children (.choose ⟨i.val,by have := i.isLt; omega⟩ bank (toomChildSlotsOfWords xs ys zs)) hold)
          blankToomCallRails older)
        (.returned (.children (.choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record))) hold)
          blankToomCallRails older)
        [] (mountedToomFullStackCallBudget k q F C) := by
  let m := toomTailSlotCount k
  let tag := toomTailTag k
  let words := toomTailWords hold
  let count : ToomStackTag k := ⟨i.val,by have := i.isLt; omega⟩
  let parent : ToomChildrenState B Unit k := .choose count bank (toomChildSlotsOfWords xs ys zs)
  let push := wordFramePushInput tag (toomTailPorts hold) older
  let saved := wordFrameImage words m tag older
  let pushed : TailState k := ⟨.pushed,toomTailBlank k,saved⟩
  let popped : TailState k := ⟨.popped tag,toomTailPorts hold,older⟩
  let W := wordFramePayload words m
  have E : (fun j : Fin m => (⟨[],words j.val⟩ : WordHead)) = toomTailPorts hold := by
    funext j
    have H := j.isLt
    have R := rewound j
    unfold words toomTailWords
    rw [dite_eq_left H]
    cases G : toomTailPorts hold j
    simp only [G] at R
    simp only [R]
  have HW : W ≤ m*F := by
    apply wordFramePayloadBound
    intro j hj
    unfold words toomTailWords
    rw [dite_eq_left hj]
    exact side ⟨j,hj⟩
  have U : execute wordFrameTick (2*W+3*m+2) push = (pushed,[]) := by
    have H := mountedWordFramePush m words tag older
    rw [E] at H
    exact H
  have V : execute wordFrameTick (2*W+3*m+1) (wordFramePopInput (toomTailBlank k) saved) =
      (popped,[]) := by
    have H := mountedWordFramePop m words tag older
    rw [E] at H
    exact H
  have A : ChargedSegment (toomThreadedFullCallTick P) (.begin (.children parent hold) blankToomCallRails older)
      (.save parent blankToomCallRails push) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have B' := toomChargedRoute wordFrameTick (toomThreadedFullCallTick P) tailPushed
    (.save parent blankToomCallRails) (toomAfterTailSave parent blankToomCallRails) tailPushedIdle
    (fun s h => by simp [toomThreadedFullCallTick,h]) (fun s h => by simp [toomThreadedFullCallTick,h]) U rfl
  change ChargedSegment (toomThreadedFullCallTick P) (.save parent blankToomCallRails push)
     (.descend (.dispatch (.choose count (bank,toomTailBlank k) (toomChildSlotsOfWords xs ys zs))
       blankToomCallRails saved)) [] _ at B'
  obtain ⟨record,HV,HL,t,ht,T⟩ := mountedToomThreadedDescent P (bank,toomTailBlank k) i xs ys zs saved X Y Z blank M
  have C' := toomChargedRoute (toomThreadedDescentTick P) (toomThreadedFullCallTick P) innerReturned
    (.descend) toomAfterInnerCall (innerReturnedIdle P)
    (fun s h => by simp [toomThreadedFullCallTick,h]) (fun s h => by simp [toomThreadedFullCallTick,h]) T rfl
  let after : ToomChildrenState B Unit k :=
    .choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record))
  change ChargedSegment (toomThreadedFullCallTick P)
    (.descend (.dispatch (.choose count (bank,toomTailBlank k) (toomChildSlotsOfWords xs ys zs))
      blankToomCallRails saved))
    (.restore after blankToomCallRails (wordFramePopInput (toomTailBlank k) saved)) [] _ at C'
  have D' := toomChargedRoute wordFrameTick (toomThreadedFullCallTick P) tailPopped
    (.restore after blankToomCallRails) (toomAfterTailRestore after blankToomCallRails) tailPoppedIdle
    (fun s h => by simp [toomThreadedFullCallTick,h]) (fun s h => by simp [toomThreadedFullCallTick,h]) V rfl
  have End : toomAfterTailRestore (S := S) after blankToomCallRails popped =
      .returned (.children after hold) blankToomCallRails older := by
    simp [toomAfterTailRestore,popped,tag,toomTailTag,toomTailResumePorts]
  rw [End] at D'
  obtain ⟨cost,H,T⟩ := ((A.join B').join C').join D'
  refine ⟨record,HV,HL,cost,?_,T⟩
  change cost ≤ mountedToomStackDescentBudget k q C+4*(m*F)+6*m+7
  omega

end PrimeFieldTapeLedger.ReducedAddTape
