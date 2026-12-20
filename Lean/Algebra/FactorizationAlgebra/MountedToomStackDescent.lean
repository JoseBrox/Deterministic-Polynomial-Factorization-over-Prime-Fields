import FactorizationAlgebra.MountedToomChildStack

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The selected physical tapes are neither copied nor moved. A finite
port multiplexer exchanges them with three parked heads while the
remaining bank is pushed to the stack. -/
structure ToomCallRails where
  left : WordHead
  right : WordHead
  product : WordHead

def blankToomCallRails : ToomCallRails := ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩

def toomSiteRails {k : Nat} (s : ToomChildSlots k) (i : Fin (toomPointCount k)) : ToomCallRails :=
  ⟨s.left i,s.right i,s.product i⟩

def toomSwapSite {k : Nat} (s : ToomChildSlots k) (i : Fin (toomPointCount k))
    (p : ToomCallRails) : ToomChildSlots k :=
  ⟨fun j => if j=i then p.left else s.left j,
   fun j => if j=i then p.right else s.right j,
   fun j => if j=i then p.product else s.product j⟩

abbrev ToomDescentBank (B : Type) (k : Nat) :=
  B × (Fin (toomStackSlots k) → WordHead)

def toomBankBlank (k : Nat) : Fin (toomStackSlots k) → WordHead :=
  fun _ => ⟨[],[]⟩

private abbrev DescentStack (k : Nat) := List (WordFrameCell (ToomStackTag k))
private abbrev DescentFrame (k : Nat) := WordFrameState (ToomStackTag k) (toomStackSlots k)

/-- The selected site is a finite routing register. Active phases carry
a permutation determined by this one register, not a stored list of
physical addresses or arbitrary port reassignment. -/
inductive ToomStackDescentState (B S : Type) (k : Nat) where
  | dispatch (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (older : DescentStack k)
  | push (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails) (frame : DescentFrame k)
  | child (site : Fin (toomPointCount k)) (s : S) (savedStack : DescentStack k)
  | pop (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails) (frame : DescentFrame k)
  | returned (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (older : DescentStack k)
  | bad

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

private def enterStackChild {B S : Type} {k : Nat} (P : ReusableMountedProduct (ToomDescentBank B k) S)
    (site : Fin (toomPointCount k)) (bank : B) (active : ToomCallRails)
    (f : DescentFrame k) : ToomStackDescentState B S k :=
  .child site (P.enter ⟨(bank,f.slots),active.left,active.right,active.product⟩) f.stack

private def leaveStackChild {B S : Type} {k : Nat} (P : ReusableMountedProduct (ToomDescentBank B k) S)
    (site : Fin (toomPointCount k)) (saved : DescentStack k) (s : S) : ToomStackDescentState B S k :=
  match P.leave s with
  | none => .child site s saved
  | some p => .pop site p.bank.1 ⟨p.left,p.right,p.product⟩ (wordFramePopInput p.bank.2 saved)

def nextStackSite {k : Nat} (i : Fin (toomPointCount k)) : ToomStackTag k :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private def returnFromPop {B S : Type} {k : Nat} (site : Fin (toomPointCount k)) (bank : B)
    (active : ToomCallRails) (f : DescentFrame k) : ToomStackDescentState B S k :=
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
During the child only the stack cursor is held stationary. -/
def toomStackDescentTick {B S : Type} {k : Nat} (P : ReusableMountedProduct (ToomDescentBank B k) S) :
    ToomStackDescentState B S k → ToomStackDescentState B S k × List Bool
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
  | .child i s saved =>
    if (P.leave s).isSome then (leaveStackChild P i saved s,[])
    else let v := P.tick s; (.child i v.1 saved,v.2)
  | .pop i bank active f =>
    if popDone f then (returnFromPop i bank active f,[])
    else let v := wordFrameTick f; (.pop i bank active v.1,v.2)
  | s@(.returned _ _ _) | s@.bad => (s,[])

def toomPut {k : Nat} (xs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) (x : List Bool) : Fin (toomPointCount k) → List Bool :=
  fun j => if j=i then x else xs j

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

def mountedToomStackDescentBudget (k q childCost : Nat) : Nat :=
  toomChildPushBudget k q + childCost + toomChildPopBudget k q + 4

/-- Actual charged physical dispatch and return at one site, with a
supplied reusable child on the same released bank. The result replaces
only that site's blank product, the original inputs and other products
are preserved, and all three parking heads and the old stack cursor
are restored. No separate child-sized word bank is allocated by this
controller. -/
theorem mountedToomStackDescent {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank B k) S) (bank : B)
    (i : Fin (toomPointCount k)) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (older : DescentStack k) {q C : Nat} (X : ∀ j, (xs j).length = q)
    (Y : ∀ j, (ys j).length = q) (Z : ∀ j, (zs j).length ≤ 2*q) (blank : zs i = [])
    (M : ReusableMountedProductBound P (bank,toomBankBlank k) q q C) :
    ∃ record,
      represented id record = represented id (xs i)*represented id (ys i) ∧
      record.length ≤ 2*q ∧
      ChargedSegment (toomStackDescentTick P)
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
  have A : ChargedSegment (toomStackDescentTick P)
      (.dispatch (.choose count bank (toomChildSlotsOfWords xs ys zs)) blankToomCallRails older)
      (.push i bank active push) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    have H : toomSwapSite (toomChildSlotsOfWords xs ys zs) i blankToomCallRails = parked :=
      swapWords xs ys zs i [] [] []
    have J : toomSiteRails (toomChildSlotsOfWords xs ys zs) i = active := by
      simp only [toomSiteRails,toomChildSlotsOfWords,active,blank]
    simp only [execute,toomStackDescentTick,count,i.isLt,dite_true,H,J,push,List.append_nil]
  have FullPush := toomChargedRoute wordFrameTick (toomStackDescentTick P) pushDone
    (fun s => .push i bank active s) (enterStackChild P i bank active) pushIdle
    (fun s h => by simp [toomStackDescentTick,h]) (fun s h => by simp [toomStackDescentTick,h]) PEnd rfl
  let start := P.enter ⟨(bank,toomBankBlank k),active.left,active.right,active.product⟩
  change ChargedSegment (toomStackDescentTick P) (.push i bank active push) (.child i start saved) [] (u+1)
    at FullPush
  obtain ⟨c,hc,record,HC,ZC,Value,Width⟩ := M.run (xs i) (ys i) (X i) (Y i)
  change P.leave (execute P.tick c start).1 =
    some ⟨(bank,toomBankBlank k),⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩ at HC
  change (execute P.tick c start).2 = [] at ZC
  have ChildRun : execute P.tick c start = ((execute P.tick c start).1,[]) := Prod.ext rfl ZC
  have FullChild := toomChargedRoute P.tick (toomStackDescentTick P) (fun s => (P.leave s).isSome)
    (fun s => .child i s saved) (leaveStackChild P i saved) M.idle
    (fun s h => by simp [toomStackDescentTick,h]) (fun s h => by simp [toomStackDescentTick,h])
    ChildRun (by rw [HC]; rfl)
  let result : ToomCallRails := ⟨⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩
  have Child : ChargedSegment (toomStackDescentTick P) (.child i start saved)
      (.pop i bank result (wordFramePopInput (toomBankBlank k) saved)) [] (c+1) := by
    simpa only [leaveStackChild,HC,result] using FullChild
  obtain ⟨v,hv,HV⟩ := Pop
  have F : popDone f = true := by
    rcases f with ⟨phase,slots,tape⟩
    cases phase <;> first | rfl | (change none = some _ at R; exact nomatch R)
  have FullPop := toomChargedRoute wordFrameTick (toomStackDescentTick P) popDone
    (fun s => .pop i bank result s) (returnFromPop i bank result) popIdle
    (fun s h => by simp [toomStackDescentTick,h]) (fun s h => by simp [toomStackDescentTick,h]) HV F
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

/-- Use a real fixed base kernel at a leaf. It leaves the freed
point bank stationary and uses only the existing base workspace. -/
def toomSeparateBase {B S : Type} (P : ReusableMountedProduct B S) (k : Nat) :
    ReusableMountedProduct (ToomDescentBank B k) (S × (Fin (toomStackSlots k) → WordHead)) where
  enter p := (P.enter ⟨p.bank.1,p.left,p.right,p.product⟩,p.bank.2)
  tick s := let r := P.tick s.1; ((r.1,s.2),r.2)
  leave s := (P.leave s.1).map fun p => ⟨(p.bank,s.2),p.left,p.right,p.product⟩

private theorem toomSeparateBaseRun {B S : Type} (P : ReusableMountedProduct B S) (k t : Nat)
    (s : S) (ports : Fin (toomStackSlots k) → WordHead) :
    execute (toomSeparateBase P k).tick t (s,ports) =
      let r := execute P.tick t s
      ((r.1,ports),r.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [execute.eq_2]
    have H := ih (P.tick s).1
    simp only [toomSeparateBase] at H ⊢
    rw [H]

theorem toomSeparateBaseBound {B S : Type} (P : ReusableMountedProduct B S)
    (bank : B) (k X Y C : Nat) (ports : Fin (toomStackSlots k) → WordHead)
    (M : ReusableMountedProductBound P bank X Y C) :
    ReusableMountedProductBound (toomSeparateBase P k) (bank,ports) X Y C := by
  constructor
  · intro s h
    obtain ⟨s,ports⟩ := s
    have H : (P.leave s).isSome = true := by simpa [toomSeparateBase] using h
    simp [toomSeparateBase,M.idle s H]
  · intro x y hx hy
    obtain ⟨u,hu,record,A,D,V,L⟩ := M.run x y hx hy
    let entered := P.enter ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩
    have R := toomSeparateBaseRun P k u entered ports
    refine ⟨u,hu,record,?_,?_,V,L⟩
    · change (P.leave (execute (toomSeparateBase P k).tick u (entered,ports)).1.1).map
        (fun p => (⟨(p.bank,(execute (toomSeparateBase P k).tick u (entered,ports)).1.2),
          p.left,p.right,p.product⟩ : ReusableProductPorts (ToomDescentBank B k))) = _
      rw [R]
      simp only [entered,A,Option.map_some]
    · change (execute (toomSeparateBase P k).tick u (entered,ports)).2 = []
      rw [R]
      exact D

end PrimeFieldTapeLedger.ReducedAddTape
