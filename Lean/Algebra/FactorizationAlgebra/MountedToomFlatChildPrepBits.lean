import FactorizationAlgebra.MountedToomFlatFirstChildBits
import FactorizationAlgebra.MountedToomFlatRightFirstBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def childPrepBlank : WordHead := ⟨[],[]⟩

/-- This is the fresh borrowed frame actually produced by the paid
parent save. Its result word remains on the original raw output pair. -/
def flatFreshChildFixed {B : Type} {k : Nat} (h : ToomCutoffHold B k) : ToomRawFixed B k :=
  ⟨h.bank.1,fun _ => childPrepBlank,childPrepBlank,childPrepBlank,childPrepBlank,h.product,blankToomCallRails,[]⟩

theorem flatFreshChildPrepIngressRef {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (Loan : h.bank.2 = toomRoleBlankLoans k) (Right : h.right = ⟨[],ys⟩) :
    (⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩ : ToomFlatState B k) =
      flatRawLeftRef h.layout h.stack marks (fun _ => childPrepBlank) (flatFreshChildFixed h)
        (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ childPrepBlank childPrepBlank) := by
  rcases h with ⟨⟨workspace,loans⟩,right,product,a,z⟩
  change loans = toomRoleBlankLoans k at Loan
  change right = ⟨[],ys⟩ at Right
  subst loans right
  simp only [flatCutoffHeir,Bool.false_eq_true,ite_false,startToomGlobalNonleaf,flatCutoffPorts,
    flatFreshChildFixed,flatRawLeftRef,toomRolePointBank,toomChildUnstackSlots,toomRolePending,
    toomRoleParking,blankToomCallRails,toomRolePark,childPrepBlank]
  congr 4
  funext t
  cases t <;> rfl

private theorem childLeftCutLoop {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatRawLeftBitState k) (z : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (xs pre : List Bool) (r : Fin k) (y limb extent : WordHead)
    (V : FlatRawLeftBitView s ⟨.left r,⟨pre,xs⟩,y,limb,extent⟩) :
    let w : ToomWidthState k := ⟨.left r,⟨pre,xs⟩,y,limb,extent⟩
    let u := (execute toomWidthTick (xs.length+1) w).1
    ∃ (out : FlatRawLeftBitState k),
      execute flatRawLeftBitTick (xs.length+1) s = (out,[]) ∧
      execute (toomFlatTick hk) (xs.length+1) (flatRawLeftRef s.layout z marks targets fixed w) =
        (flatRawLeftRef s.layout z marks targets fixed u,[]) ∧ FlatRawLeftBitView out u := by
  induction xs generalizing s pre r limb extent with
  | nil =>
    intro w u
    obtain ⟨t,A,T⟩ := flatRawLeftBitStep s r ⟨pre,[]⟩ y limb extent V
    have Ref := flatRawLeftRef_step hk s.layout z marks targets fixed r ⟨pre,[]⟩ y limb extent
    refine ⟨t,A,?_,T⟩
    change execute (toomFlatTick hk) 1 (flatRawLeftRef s.layout z marks targets fixed w) = _
    simp only [execute.eq_2,execute.eq_1,w,Ref]
    rfl
  | cons h t ih =>
    intro w u
    obtain ⟨s',A,P⟩ := flatRawLeftBitStep s r ⟨pre,h::t⟩ y limb extent V
    have Keep := flatRawLeftBitPreserved s 1
    rw [A] at Keep
    have Lay : s'.layout = s.layout := Keep.layout
    have Ref := flatRawLeftRef_step hk s.layout z marks targets fixed r ⟨pre,h::t⟩ y limb extent
    have next (r' : Fin k) (l e : WordHead)
        (H : toomWidthTick w = (⟨.left r',⟨h::pre,t⟩,y,l,e⟩,[])) :
        ∃ (out : FlatRawLeftBitState k),
          execute flatRawLeftBitTick ((h::t).length+1) s = (out,[]) ∧
          execute (toomFlatTick hk) ((h::t).length+1) (flatRawLeftRef s.layout z marks targets fixed w) =
            (flatRawLeftRef s.layout z marks targets fixed u,[]) ∧ FlatRawLeftBitView out u := by
      change FlatRawLeftBitView s' (toomWidthTick w).1 at P
      rw [H] at P
      obtain ⟨out,E,F,G⟩ := ih s' (h::pre) r' l e P
      change execute (toomFlatTick hk) (t.length+1) (flatRawLeftRef s'.layout z marks targets fixed
        ⟨.left r',⟨h::pre,t⟩,y,l,e⟩) = _ at F
      rw [Lay] at F
      have U : u = (execute toomWidthTick (t.length+1) ⟨.left r',⟨h::pre,t⟩,y,l,e⟩).1 := by
        change (execute toomWidthTick (t.length+1+1) w).1 = _
        rw [execute.eq_2,H]
      have RR : toomFlatTick hk (flatRawLeftRef s.layout z marks targets fixed w) =
          (flatRawLeftRef s.layout z marks targets fixed ⟨.left r',⟨h::pre,t⟩,y,l,e⟩,[]) := by
        change toomFlatTick hk (flatRawLeftRef s.layout z marks targets fixed w) =
          (flatRawLeftRef s.layout z marks targets fixed (toomWidthTick w).1,(toomWidthTick w).2) at Ref
        rw [Ref,H]
      refine ⟨out,?_,?_,U.symm ▸ G⟩
      · rw [List.length_cons,show t.length+1+1=1+(t.length+1) by omega,execute_add,A]
        simp only [E,List.nil_append]
      · rw [List.length_cons,show t.length+1+1=1+(t.length+1) by omega,execute_add]
        have R1 : execute (toomFlatTick hk) 1 (flatRawLeftRef s.layout z marks targets fixed w) =
            (flatRawLeftRef s.layout z marks targets fixed ⟨.left r',⟨h::pre,t⟩,y,l,e⟩,[]) := by
          simp only [execute.eq_2,execute.eq_1,RR,List.nil_append]
        simp only [R1,F,U,List.nil_append]
    by_cases C : r.val+1=k
    · exact next ⟨0,hk⟩ ⟨false::limb.past,limb.rest.tail⟩ ⟨false::extent.past,extent.rest.tail⟩
        (by simp only [w,toomWidthTick,dite_eq_left C]; rfl)
    · exact next ⟨r.val+1,by omega⟩ limb ⟨false::extent.past,extent.rest.tail⟩
        (by simp only [w,toomWidthTick,dite_eq_right C]; rfl)

theorem flatFreshChildFullLeftCut {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatRawLeftBitState k) (z : ToomRoleStack k) (marks : List Unit)
    (fixed : ToomRawFixed B k) (xs ys : List Bool)
    (V : FlatRawLeftBitView s (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ childPrepBlank childPrepBlank)) :
    ∃ (out : FlatRawLeftBitState k),
      execute flatRawLeftBitTick (xs.length+1) s = (out,[]) ∧
      execute (toomFlatTick hk) (xs.length+1)
        (flatRawLeftRef s.layout z marks (fun _ => childPrepBlank) fixed
          (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ childPrepBlank childPrepBlank)) =
        (flatRawLeftRef s.layout z marks (fun _ => childPrepBlank) fixed (rawWidthRightCut k hk xs ys),[]) ∧
      FlatRawLeftBitView out (rawWidthRightCut k hk xs ys) ∧ FlatRawLeftPreserved s out := by
  obtain ⟨out,A,R,W⟩ := childLeftCutLoop hk s z marks (fun _ => childPrepBlank) fixed xs [] ⟨0,hk⟩
    ⟨[],ys⟩ childPrepBlank childPrepBlank V
  have P := flatRawLeftBitPreserved s (xs.length+1)
  rw [A] at P
  exact ⟨out,A,R,W,P⟩


private theorem childPrepTailRetains {k : Nat} {s : FlatRawLeftBitState k} {t : FlatRawTailBitState k}
    (H : flatRawTailEnter s = some t) : t.layout=s.layout ∧ t.bank=s.bank ∧ t.stack=s.stack ∧ t.depth=s.depth := by
  rcases s with ⟨p,_,_,_,_⟩
  cases p with
  | left _ => contradiction
  | right =>
    simp only [flatRawTailEnter,Option.some.injEq] at H
    subst t
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem childOutputAwayWidth {k : Nat} (a : ToomRoleLayout k) (v : Fin 4) :
    a (.inl 2) ≠ flatRawWidthSelect a v := by
  intro E
  fin_cases v
  · have H := Sum.inl.inj (a.injective E)
    exact (by decide : (2:Fin 3) ≠ 0) H
  · have H := Sum.inl.inj (a.injective E)
    exact (by decide : (2:Fin 3) ≠ 1) H
  · have H := a.injective E; cases H
  · have H := a.injective E; cases H

private theorem childOutputAwayWindow {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    a (.inl 2) ≠ flatOperandRole a v := by
  intro E
  fin_cases v
  · have H := Sum.inl.inj (a.injective E)
    exact (by decide : (2:Fin 3) ≠ 0) H
  · have H := a.injective E; cases H
  · have H := a.injective E; cases H

private theorem childRightAwayWindow {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    a (.inl 1) ≠ flatOperandRole a v := by
  intro E
  fin_cases v
  · have H := Sum.inl.inj (a.injective E)
    exact (by decide : (1:Fin 3) ≠ 0) H
  · have H := a.injective E; cases H
  · have H := a.injective E; cases H

private theorem childCutoffRail {B : Type} {k : Nat} (h : ToomCutoffHold B k) (x : WordHead)
    (j : Fin 3) :
    flatCutoffWords h x (h.layout (.inl j)) = if j=0 then x else if j=1 then h.right else h.product := by
  simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
  fin_cases j <;> rfl

private theorem childCutoffLoan {B : Type} {k : Nat} (h : ToomCutoffHold B k) (x : WordHead)
    (j : Fin (toomRoleLoanCount k)) : flatCutoffWords h x (h.layout (.inr j)) = h.bank.2 j := by
  simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inr]

def flatFreshChildLeftHold {B : Type} {k : Nat} (h : ToomCutoffHold B k) (ruler : List Bool) (extent : WordHead) :
    ToomLeftHold B k :=
  let w := flatFanPreparedState (k := k) ruler
  let f := flatFreshChildFixed h
  ⟨f.workspace,h.right,fun i => w.ports (.right i),f.products,
     ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,f.divScratch,f.output⟩⟩

def flatFreshChildFirstIssuedRef {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ruler : List Bool) (extent : WordHead) : ToomFlatState B k :=
  let w := flatFanPreparedState (k := k) ruler
  let c := flatOperandPreparedWindow ruler xs
  let j : Fin k := ⟨0,hk⟩
  let i := flatOperandFirstPoint hk
  let q := toomPointWidth ruler.length k
  flatFirstOperandRef h.layout h.stack marks (flatFreshChildLeftHold h ruler extent) blankToomCallRails
    (flatLaterSignedAdd j i (fun t => w.ports (.left t)) ⟨c.product,c.width⟩
      (fixedContributionInput (flatLaterOperandRate j i) (List.replicate q false) [] c.chunk.rest))

/-- The arithmetic-ready physical cursors at the paid child issue.
This records every mounted point, not just the first selected word. -/
structure FlatFreshChildSignedReady {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (xs ruler : List Bool) : Prop where
  phase : s.phase = .scan (fixedCarryZero (flatLaterOperandRate j i))
  stage : s.board.phase = .site
  points : ∀ t, WordBitView (s.board.bank (flatFanRole s.board.layout (.left t)))
    ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩
  delay : WordBitView (s.board.bank (flatOperandDelayRole s.board.layout)) ⟨[],[]⟩
  sample : WordBitView (s.board.bank (flatOperandRole s.board.layout 2)) (flatOperandPreparedWindow ruler xs).chunk

/-- Actual frame lanes read at the next recursive dispatch. Untouched
lanes are related to the prior paid blank-loan packet, not remounted. -/
structure FlatFreshChildPrepFrameAux {B : Type} {k : Nat} (s : FlatOperandBitState k)
    (h : ToomCutoffHold B k) (marks : List Unit) (ruler : List Bool) (extent : WordHead) : Prop where
  target : ∀ t, (∀ v, flatFanRole s.layout t ≠ flatOperandRole s.layout v) →
    WordBitView (s.bank (flatFanRole s.layout t)) ((flatFanPreparedState ruler).ports t)
  extentView : WordBitView (s.bank (flatRawExtentRole s.layout)) extent
  blankLoan : ∀ j : Fin (toomRoleLoanCount k),
    (∀ v, s.layout (.inr j) ≠ flatRawWidthSelect s.layout v) →
    flatFanRoleDecode (.inr j) = none →
    (∀ v, s.layout (.inr j) ≠ flatOperandRole s.layout v) →
    WordBitView (s.bank (s.layout (.inr j))) ⟨[],[]⟩
  output : WordBitView (s.bank (s.layout (.inl 2))) h.product
  stack : ContinuationBitView (toomContinuationCodec k) s.stack h.stack
  depth : ContinuationBitView toomDepthBitCodec s.depth marks

private theorem childExtentAwayWindow {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    flatRawExtentRole a ≠ flatOperandRole a v := by
  intro E
  fin_cases v
  · have H := a.injective E
    cases H
  · have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomStackSlots k + toomPointCount k + 4 = toomStackSlots k + toomPointCount k + 0 at H
    omega
  · have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomStackSlots k + toomPointCount k + 4 = toomStackSlots k + toomPointCount k + 1 at H
    omega

/-- The issued nonleaf child uses the actual saved parent's tagged
frame and the same borrowed physical bank. Its real raw width scans,
all fan bursts and rewind, and the first actual local window/issue
are charged. No first signed arithmetic scan is performed. -/
theorem mountedToomFlatFreshChildPrepFrameReady {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase = .issued false) (L : s.layout = h.layout)
    (Loan : h.bank.2 = toomRoleBlankLoans k) (Right : h.right = ⟨[],ys⟩)
    (W : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let ext : WordHead := ⟨[],List.replicate (xs.length+ys.length) false⟩
    ∃ (w : Nat) (left mid : FlatRawLeftBitState k) (tailIn tail : FlatRawTailBitState k)
      (m : Nat) (fan fanOut : FlatFanBitState k) (windowIn windowOut : FlatOperandBitState k)
      (issued : FlatLaterOperandIssue k j i),
      xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      flatRawLeftEnter hk s = some left ∧ left.bank=s.bank ∧
      execute flatRawLeftBitTick (xs.length+1) left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 2*(xs.length+2*ys.length+2)+1 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick (flatFanIngressBitBudget k w) ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick (3*w+5) windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput
        (flatLaterOperandRate j i) (List.replicate (toomPointWidth w k) false) [] (paddedWindow w xs)) ∧
      issued.board.layout=s.layout ∧ issued.board.stack=s.stack ∧ issued.board.depth=s.depth ∧
      issued.board.bank (s.layout (.inl 2))=s.bank (s.layout (.inl 2)) ∧
      WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],ys⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
        ⟨(xs.take w).reverse,xs.drop w⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],List.replicate w false⟩ ∧
      FlatFreshChildSignedReady issued xs (List.replicate w false) ∧
      (∀ t, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right t)))
        ⟨[],List.replicate (toomPointWidth w k) false⟩) ∧
      FlatFreshChildPrepFrameAux issued.board h marks (List.replicate w false) ext ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
        (flatFreshChildFirstIssuedRef hk h marks xs (List.replicate w false) ext)
        [] ((xs.length+1)+(xs.length+2*ys.length+3)+flatFanIngressReferenceBudget k w+(2*w+4)+1) := by
  intro j i ext
  let f := flatFreshChildFixed h
  let blankTargets : ToomRawTarget k → WordHead := fun _ => childPrepBlank
  obtain ⟨left,_,_,Enter,_,V,LL,LB,LS,UD⟩ := flatRawLeftBitIngress hk h marks ⟨[],xs⟩ s I L W S U
  have B0 : left.stack=s.stack ∧ left.depth=s.depth := by
    have H := Enter
    simp only [flatRawLeftEnter,I,Option.some.injEq] at H
    exact ⟨congrArg FlatRawLeftBitState.stack H.symm,congrArg FlatRawLeftBitState.depth H.symm⟩
  have Fresh : flatRawLeftInitialWord hk h ⟨[],xs⟩ =
      toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ childPrepBlank childPrepBlank := by
    simp only [flatRawLeftInitialWord,Loan,Right,toomRoleBlankLoans,childPrepBlank]
  rw [Fresh] at V
  obtain ⟨mid,A,AR,MV,K0⟩ := flatFreshChildFullLeftCut hk left h.stack marks f xs ys V
  have RightIn : WordBitView (left.bank (flatRawWidthSelect left.layout 1)) ⟨[],ys⟩ := by
    change WordBitView (left.bank (left.layout (.inl 1))) _
    rw [LL,LB]
    have H := W (h.layout (.inl 1))
    rw [childCutoffRail,ite_eq_right (by decide : (1:Fin 3) ≠ 0),ite_eq_left rfl,Right] at H
    exact H
  obtain ⟨w,_,Wlo,Whi,TR,tailIn,tail,m,TI,TB,Cap,T,TPh,K1,TW,_,TS,TD⟩ :=
    mountedToomFlatRawTailBits hk left mid h.stack marks blankTargets f xs ys MV K0 RightIn
      (by rw [K0.stack]; exact LS) (by rw [K0.depth]; exact UD)
  let ruler := List.replicate w false
  let extent : WordHead := ext
  let fan : FlatFanBitState k := ⟨.scan,tail.layout,tail.bank,tail.stack,tail.depth⟩
  have Q1 := childPrepTailRetains TI
  have TL : tail.layout=h.layout := K1.layout.trans (Q1.1.trans (K0.layout.trans LL))
  have Target (t : ToomRawTarget k) : WordBitView (left.bank (flatFanRole left.layout t)) childPrepBlank := by
    rw [LL,LB]
    have H := W (flatFanRole h.layout t)
    rw [flatFanInitialTargets_mounted,flatFanInitialTargets,Loan] at H
    exact H
  have TailTarget := flatFanTargetsRetained left mid tailIn tail blankTargets K0 TI K1 Target
  have FV : FlatFanBitView fan ⟨.scan,⟨[],ruler⟩,blankTargets⟩ := ⟨rfl,TW 2,TailTarget⟩
  have X : WordBitView (fan.bank (fan.layout (.inl 0))) ⟨[],xs⟩ := TW 0
  have Y : WordBitView (fan.bank (fan.layout (.inl 1))) ⟨[],ys⟩ := TW 1
  have Z : WordBitView (fan.bank (flatRawExtentRole fan.layout)) extent := TW 3
  have CarriersL : tail.stack=s.stack ∧ tail.depth=s.depth :=
    ⟨K1.stack.trans (Q1.2.2.1.trans (K0.stack.trans B0.1)),K1.depth.trans (Q1.2.2.2.trans (K0.depth.trans B0.2))⟩
  have StillPrep (x : ToomGlobalRole k) (N : ∀ i, x ≠ flatRawWidthSelect h.layout i) :
      fan.bank x = s.bank x := by
    have ML : mid.layout=h.layout := K0.layout.trans LL
    have H := K1.other x (by rw [Q1.1,ML]; exact N)
    have H' := K0.other x (by rw [LL]; exact N 0) (by rw [LL]; exact N 2) (by rw [LL]; exact N 3)
    change tail.bank x = s.bank x
    rw [H,TB,H',LB]
  have FanEnter : flatFanEnter tail = some fan := by simp only [flatFanEnter,TPh,fan]
  obtain ⟨fanOut,Fan,FR,FO,K2,FS,FD⟩ := mountedToomFlatFanIngressBits hk fan h.stack marks
    ⟨[],xs⟩ ⟨[],ys⟩ extent f ruler FV TS TD
  have FL : fanOut.layout=h.layout := K2.layout.trans TL
  have FRaw := flatFanIngressRawViews K2 _ _ _ X Y Z
  have Scratch : WordBitView (fanOut.bank (flatOperandRole fanOut.layout 2)) f.opScratch := by
    rw [flatOperandScratchPreservedByFan K2,show fan.layout=h.layout from TL,
      StillPrep _ (flatOperandScratchAwayWidth h.layout)]
    have H := W (h.layout (.inr (flatOperandScratchSlot k)))
    rw [childCutoffLoan,Loan] at H
    exact H
  have Delay : WordBitView (fanOut.bank (flatOperandDelayRole fanOut.layout)) ⟨[],[]⟩ := by
    rw [flatOperandDelayPreservedByFan K2,show fan.layout=h.layout from TL,
      StillPrep _ (flatOperandDelayAwayWidth h.layout)]
    let j : Fin (toomRoleLoanCount k) := Fin.natAdd (toomStackSlots k+toomPointCount k) (2:Fin 9)
    have H := W (h.layout (.inr j))
    have R : flatCutoffWords h ⟨[],xs⟩ (h.layout (.inr j)) = ⟨[],[]⟩ := by
      rw [childCutoffLoan h ⟨[],xs⟩ j,Loan]; rfl
    rw [R] at H
    exact H
  obtain ⟨windowIn,windowOut,WI,WB,Window,WR,Stage,OW,K3,_,_⟩ :=
    mountedToomFlatOperandIngressBits hk ⟨.layer,fanOut⟩ h.stack marks xs ruler ⟨[],ys⟩ extent f
      rfl rfl FO FRaw.1 Scratch FS FD
  have WinIn : windowIn = ⟨.limb,fanOut.layout,fanOut.bank,fanOut.stack,fanOut.depth⟩ := by
    simpa only [flatOperandEnter,Option.some.injEq] using WI.symm
  have WinLayout : windowIn.layout=h.layout := (congrArg FlatOperandBitState.layout WinIn).trans FL
  have OL : windowOut.layout=h.layout := K3.layout.trans WinLayout
  let p := (flatFanPreparedState (k := k) ruler).ports
  let c := flatOperandPreparedWindow ruler xs
  let acc := List.replicate (toomPointWidth w k) false
  have Width : ruler.length=w := List.length_replicate
  have P₀ : p (.left i)=⟨[],acc⟩ := by
    have E := (flatFanPreparedWidths ruler i).1
    rw [Width] at E
    exact E
  have AllZero (t : Fin (toomPointCount k)) :
      WordBitView (windowOut.bank (flatFanRole windowOut.layout (.left t))) ⟨[],acc⟩ := by
    have H := FO.targets (.left t)
    have E := (flatFanPreparedWidths ruler t).1
    rw [Width] at E
    rw [show (flatFanPreparedState ruler).ports (.left t)=⟨[],acc⟩ from E] at H
    have N := K3.other (flatFanRole windowIn.layout (.left t)) (flatFirstLimbPointAwayWindow windowIn.layout t)
    rw [K3.layout,N,WB,show windowIn.layout=fanOut.layout from congrArg FlatOperandBitState.layout WinIn]
    exact H
  have A₀ : WordBitView (windowOut.bank (flatFanRole windowOut.layout (.left i))) ⟨[],acc⟩ :=
    AllZero i
  have AllRightZero (t : Fin (toomPointCount k)) :
      WordBitView (windowOut.bank (flatFanRole windowOut.layout (.right t))) ⟨[],acc⟩ := by
    have H := FO.targets (.right t)
    have E := (flatFanPreparedWidths ruler t).2.1
    rw [Width] at E
    rw [show (flatFanPreparedState ruler).ports (.right t)=⟨[],acc⟩ from E] at H
    have N := K3.other (flatFanRole windowIn.layout (.right t)) (flatRightPointAwayWindow windowIn.layout t)
    rw [K3.layout,N,WB,show windowIn.layout=fanOut.layout from congrArg FlatOperandBitState.layout WinIn]
    exact H
  have D₀ : WordBitView (windowOut.bank (flatOperandDelayRole windowOut.layout)) ⟨[],[]⟩ := by
    have N := K3.other (flatOperandDelayRole windowIn.layout) (flatOperandDelayAwayWindow windowIn.layout)
    rw [K3.layout,N,WB,show windowIn.layout=fanOut.layout from congrArg FlatOperandBitState.layout WinIn]
    exact Delay
  let issued : FlatLaterOperandIssue k j i := ⟨true,.scan (fixedCarryZero (flatLaterOperandRate j i)),windowOut⟩
  have Hhold : flatFreshChildLeftHold h ruler extent =
      ⟨f.workspace,⟨[],ys⟩,fun i => p (.right i),f.products,
          ⟨fun i => p (.delay i),p .accumulator,extent,f.divScratch,f.output⟩⟩ := by
    unfold flatFreshChildLeftHold
    rw [Right]
  have TailRef := TR
  rw [show mid.layout=h.layout from K0.layout.trans LL] at TailRef
  rw [show fan.layout=h.layout from TL,Width] at FR
  have FanRef : ChargedSegment (toomFlatTick hk)
      (flatRawTailFanRef h.layout h.stack marks blankTargets f (rawWidthReady (k := k) xs ys w))
      (flatFanGlobalEntry h.layout h.stack marks ⟨[],xs⟩ ⟨[],ys⟩ extent f (flatFanPreparedState ruler))
      [] (flatFanIngressReferenceBudget k w) := ⟨_,Nat.le_refl _,FR⟩
  rw [FL,Width] at WR
  rw [Width] at Window Fan
  have WinRef : ChargedSegment (toomFlatTick hk)
      (flatFanGlobalEntry h.layout h.stack marks ⟨[],xs⟩ ⟨[],ys⟩ extent f (flatFanPreparedState ruler))
      (flatOperandFirstSiteRef hk h.layout h.stack marks xs ruler ⟨[],ys⟩ extent f) [] (2*w+4) :=
    ⟨_,Nat.le_refl _,WR⟩
  obtain ⟨Issue,SV,RefI⟩ := mountedToomFlatLaterOperandIssue hk windowOut h.stack marks
    (flatFreshChildLeftHold h ruler extent) blankToomCallRails j i (fun t => p (.left t))
    ⟨c.product,c.width⟩ acc [] c.chunk.rest Stage P₀ A₀ D₀ (OW 2)
  rw [OL,Hhold] at RefI
  have IssueRef : ChargedSegment (toomFlatTick hk)
      (flatOperandFirstSiteRef hk h.layout h.stack marks xs ruler ⟨[],ys⟩ extent f)
      (flatFreshChildFirstIssuedRef hk h marks xs ruler extent) [] 1 := by
    have E : toomFlatTick hk (flatOperandFirstSiteRef hk h.layout h.stack marks xs ruler ⟨[],ys⟩ extent f) =
        (flatFreshChildFirstIssuedRef hk h marks xs ruler extent,[]) := by
      unfold flatFreshChildFirstIssuedRef
      rw [Hhold,Width]
      exact RefI
    exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,E,List.nil_append]⟩
  rw [LL,← flatFreshChildPrepIngressRef hk h marks xs ys Loan Right] at AR
  have ARef : ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
      (flatRawLeftRef h.layout h.stack marks blankTargets f (rawWidthRightCut k hk xs ys)) [] (xs.length+1) :=
    ⟨_,Nat.le_refl _,AR⟩
  have Pro0 : fanOut.bank (h.layout (.inl 2)) = s.bank (h.layout (.inl 2)) := by
    have E := K2.other (h.layout (.inl 2))
      (by rw [show fan.layout=h.layout from TL]; exact childOutputAwayWidth h.layout 2)
      (by rw [show fan.layout=h.layout from TL,Equiv.symm_apply_apply]; rfl)
    exact E.trans (StillPrep _ (childOutputAwayWidth h.layout))
  have Pro : windowOut.bank (s.layout (.inl 2))=s.bank (s.layout (.inl 2)) := by
    rw [L]
    have E := K3.other (h.layout (.inl 2)) (by rw [WinLayout]; exact childOutputAwayWindow h.layout)
    exact E.trans ((congrFun WB _).trans Pro0)
  have KeepR : WordBitView (windowOut.bank (windowOut.layout (.inl 1))) ⟨[],ys⟩ := by
    rw [OL]
    have E := K3.other (h.layout (.inl 1)) (by rw [WinLayout]; exact childRightAwayWindow h.layout)
    rw [E,WB,← FL]
    exact FRaw.2.1
  have Xend := OW 0
  have RulerEnd := OW 1
  change WordBitView _ (flatOperandPreparedWindow ruler xs).product at Xend
  rw [show (flatOperandPreparedWindow ruler xs).product = ⟨(xs.take w).reverse,xs.drop w⟩ from
    by simp only [flatOperandPreparedWindow,Width]] at Xend
  have AX : issued.board.layout=s.layout := OL.trans L.symm
  have AS : issued.board.stack=s.stack := K3.stack.trans ((congrArg FlatOperandBitState.stack WinIn).trans
    (K2.stack.trans CarriersL.1))
  have AD : issued.board.depth=s.depth := K3.depth.trans ((congrArg FlatOperandBitState.depth WinIn).trans
    (K2.depth.trans CarriersL.2))
  have Aux : FlatFreshChildPrepFrameAux issued.board h marks ruler ext := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro t A
      change WordBitView (windowOut.bank (flatFanRole windowOut.layout t)) _
      have N := K3.other (flatFanRole windowIn.layout t) (by rw [WinLayout,← OL]; exact A)
      rw [K3.layout,N,WB,show windowIn.layout=fanOut.layout from congrArg FlatOperandBitState.layout WinIn]
      exact FO.targets t
    · change WordBitView (windowOut.bank (flatRawExtentRole windowOut.layout)) _
      rw [K3.layout,K3.other _ (childExtentAwayWindow windowIn.layout),WB,
        show windowIn.layout=fanOut.layout from congrArg FlatOperandBitState.layout WinIn]
      exact FRaw.2.2
    · intro j A B C
      change WordBitView (windowOut.bank (windowOut.layout (.inr j))) _
      have AA : ∀ v, h.layout (.inr j) ≠ flatRawWidthSelect h.layout v := by rw [← OL]; exact A
      have CC : ∀ v, h.layout (.inr j) ≠ flatOperandRole windowIn.layout v := by rw [WinLayout,← OL]; exact C
      have K := K2.other (h.layout (.inr j)) (by rw [show fan.layout = h.layout from TL]; exact AA 2)
        (by rw [show fan.layout = h.layout from TL,Equiv.symm_apply_apply]; exact B)
      rw [OL,K3.other _ CC,WB,K,StillPrep _ AA]
      have H := W (h.layout (.inr j))
      rw [childCutoffLoan,Loan] at H
      exact H
    · change WordBitView (windowOut.bank (windowOut.layout (.inl 2))) _
      rw [OL,K3.other _ (by rw [WinLayout]; exact childOutputAwayWindow h.layout),WB,Pro0]
      have H := W (h.layout (.inl 2))
      rw [childCutoffRail,ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
        ite_eq_right (by decide : (2 : Fin 3) ≠ 1)] at H
      exact H
    · rw [AS]; exact S
    · rw [AD]; exact U
  refine ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,Wlo,Whi,Enter,LB,A,TI,TB,Cap,T,
    FanEnter,rfl,Fan,WI,WB,Window,Issue,rfl,rfl,?_,AX,AS,AD,Pro,KeepR,Xend,RulerEnd,?_,AllRightZero,Aux,?_⟩
  · simpa only [c,flatOperandPreparedWindow,Width] using SV
  · refine ⟨rfl,Stage,?_,D₀,OW 2⟩
    intro t
    change WordBitView (windowOut.bank (flatFanRole windowOut.layout (.left t)))
      ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩
    rw [Width]
    exact AllZero t
  · obtain ⟨n,C,E⟩ := (((ARef.join TailRef).join FanRef).join WinRef).join IssueRef
    exact ⟨n,by omega,E⟩

/-- The prior physical left and right point receipt keeps its original API. -/
theorem mountedToomFlatFreshChildPrepBothReady {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase = .issued false) (L : s.layout = h.layout)
    (Loan : h.bank.2 = toomRoleBlankLoans k) (Right : h.right = ⟨[],ys⟩)
    (W : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let ext : WordHead := ⟨[],List.replicate (xs.length+ys.length) false⟩
    ∃ (w : Nat) (left mid : FlatRawLeftBitState k) (tailIn tail : FlatRawTailBitState k)
      (m : Nat) (fan fanOut : FlatFanBitState k) (windowIn windowOut : FlatOperandBitState k)
      (issued : FlatLaterOperandIssue k j i),
      xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      flatRawLeftEnter hk s = some left ∧ left.bank=s.bank ∧
      execute flatRawLeftBitTick (xs.length+1) left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 2*(xs.length+2*ys.length+2)+1 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick (flatFanIngressBitBudget k w) ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick (3*w+5) windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput
        (flatLaterOperandRate j i) (List.replicate (toomPointWidth w k) false) [] (paddedWindow w xs)) ∧
      issued.board.layout=s.layout ∧ issued.board.stack=s.stack ∧ issued.board.depth=s.depth ∧
      issued.board.bank (s.layout (.inl 2))=s.bank (s.layout (.inl 2)) ∧
      WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],ys⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
        ⟨(xs.take w).reverse,xs.drop w⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],List.replicate w false⟩ ∧
      FlatFreshChildSignedReady issued xs (List.replicate w false) ∧
      (∀ t, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right t)))
        ⟨[],List.replicate (toomPointWidth w k) false⟩) ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
        (flatFreshChildFirstIssuedRef hk h marks xs (List.replicate w false) ext)
        [] ((xs.length+1)+(xs.length+2*ys.length+3)+flatFanIngressReferenceBudget k w+(2*w+4)+1) := by
  intro j i ext
  obtain ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,
    J,active,board,sample,layout,stack,depth,output,right,source,ruler,ready,zeros,_,reference⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h marks xs ys s I L Loan Right W S U
  exact ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,J,
    active,board,sample,layout,stack,depth,output,right,source,ruler,ready,zeros,reference⟩

/-- Original full left signed-input receipt, with unchanged conclusion. -/
theorem mountedToomFlatFreshChildPrepReady {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase = .issued false) (L : s.layout = h.layout)
    (Loan : h.bank.2 = toomRoleBlankLoans k) (Right : h.right = ⟨[],ys⟩)
    (W : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let ext : WordHead := ⟨[],List.replicate (xs.length+ys.length) false⟩
    ∃ (w : Nat) (left mid : FlatRawLeftBitState k) (tailIn tail : FlatRawTailBitState k)
      (m : Nat) (fan fanOut : FlatFanBitState k) (windowIn windowOut : FlatOperandBitState k)
      (issued : FlatLaterOperandIssue k j i),
      xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      flatRawLeftEnter hk s = some left ∧ left.bank=s.bank ∧
      execute flatRawLeftBitTick (xs.length+1) left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 2*(xs.length+2*ys.length+2)+1 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick (flatFanIngressBitBudget k w) ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick (3*w+5) windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput
        (flatLaterOperandRate j i) (List.replicate (toomPointWidth w k) false) [] (paddedWindow w xs)) ∧
      issued.board.layout=s.layout ∧ issued.board.stack=s.stack ∧ issued.board.depth=s.depth ∧
      issued.board.bank (s.layout (.inl 2))=s.bank (s.layout (.inl 2)) ∧
      WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],ys⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
        ⟨(xs.take w).reverse,xs.drop w⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],List.replicate w false⟩ ∧
      FlatFreshChildSignedReady issued xs (List.replicate w false) ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
        (flatFreshChildFirstIssuedRef hk h marks xs (List.replicate w false) ext)
        [] ((xs.length+1)+(xs.length+2*ys.length+3)+flatFanIngressReferenceBudget k w+(2*w+4)+1) := by
  intro j i ext
  obtain ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,
    J,active,board,sample,layout,stack,depth,output,right,source,ruler,ready,_,reference⟩ :=
    mountedToomFlatFreshChildPrepBothReady hk h marks xs ys s I L Loan Right W S U
  exact ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,J,
    active,board,sample,layout,stack,depth,output,right,source,ruler,ready,reference⟩

/-- Original published child-preparation API, with unchanged conclusion. -/
theorem mountedToomFlatFreshChildPrep {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase = .issued false) (L : s.layout = h.layout)
    (Loan : h.bank.2 = toomRoleBlankLoans k) (Right : h.right = ⟨[],ys⟩)
    (W : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let ext : WordHead := ⟨[],List.replicate (xs.length+ys.length) false⟩
    ∃ (w : Nat) (left mid : FlatRawLeftBitState k) (tailIn tail : FlatRawTailBitState k)
      (m : Nat) (fan fanOut : FlatFanBitState k) (windowIn windowOut : FlatOperandBitState k)
      (issued : FlatLaterOperandIssue k j i),
      xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      flatRawLeftEnter hk s = some left ∧ left.bank=s.bank ∧
      execute flatRawLeftBitTick (xs.length+1) left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 2*(xs.length+2*ys.length+2)+1 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick (flatFanIngressBitBudget k w) ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick (3*w+5) windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput
        (flatLaterOperandRate j i) (List.replicate (toomPointWidth w k) false) [] (paddedWindow w xs)) ∧
      issued.board.layout=s.layout ∧ issued.board.stack=s.stack ∧ issued.board.depth=s.depth ∧
      issued.board.bank (s.layout (.inl 2))=s.bank (s.layout (.inl 2)) ∧
      WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],ys⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
        ⟨(xs.take w).reverse,xs.drop w⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],List.replicate w false⟩ ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
        (flatFreshChildFirstIssuedRef hk h marks xs (List.replicate w false) ext)
        [] ((xs.length+1)+(xs.length+2*ys.length+3)+flatFanIngressReferenceBudget k w+(2*w+4)+1) := by
  intro j i ext
  obtain ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,
    J,active,board,sample,layout,stack,depth,output,right,source,ruler,_,reference⟩ :=
    mountedToomFlatFreshChildPrepReady hk h marks xs ys s I L Loan Right W S U
  exact ⟨w,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,issued,lo,hi,I,A,L,T,B,C,R,F,G,Z,V,W,K,J,
    active,board,sample,layout,stack,depth,output,right,source,ruler,reference⟩

end PrimeFieldTapeLedger.ReducedAddTape
