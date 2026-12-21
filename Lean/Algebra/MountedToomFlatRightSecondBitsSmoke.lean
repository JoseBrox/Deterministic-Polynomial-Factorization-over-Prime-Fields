import FactorizationAlgebra.MountedToomFlatRightSecondBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRightSecondFixture

private theorem hk : 0 < (2 : Nat) := by decide
private theorem hk₂ : 1 < (2 : Nat) := by decide
private def left0 : ToomRawTarget 2 := .left ⟨0,by decide⟩
private def parked : ToomGlobalRole 2 := toomRolePark 0
private def scratchPark : ToomGlobalRole 2 := toomRolePark 1
private def delayPark : ToomGlobalRole 2 := toomRolePark 2
private def layout : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    ((Equiv.swap (.inr (flatFanLoan left0)) parked).trans
      ((Equiv.swap (.inr (flatOperandScratchSlot 2)) scratchPark).trans
        (Equiv.swap (flatOperandDelayRole (Equiv.refl (ToomGlobalRole 2))) delayPark)))
private def older : ToomRoleStack 2 := [.data false]
private def marked : List Unit := [()]
private def chunk : List Bool := true::false::true::List.replicate 7 false
private def remaining : List Bool := true::List.replicate 8 false
private def xs : List Bool := chunk ++ remaining
private def ys : List Bool := true::(List.replicate 9 false ++ (false::true::List.replicate 7 false))
private def ruler : List Bool := List.replicate 10 false
private def extent : List Bool := List.replicate 38 false
private def hold : ToomCutoffHold Unit 2 :=
  ⟨((),toomRoleBlankLoans 2),⟨[],ys⟩,⟨[],[]⟩,layout,older⟩
private def fixed : ToomRawFixed Unit 2 :=
  ⟨(),fun _ => ⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,blankToomCallRails,[]⟩
private def bitsBank (j : ToomGlobalRole 2) := wordBitMount (flatCutoffWords hold ⟨[],xs⟩ j)
private def stack := continuationBitMount (toomContinuationCodec 2) older
private def depth := continuationBitMount toomDepthBitCodec marked
private def cutStart : FlatCutoffBitState 2 (toomRecursiveCutoff 2) := flatCutoffBitStart layout bitsBank stack depth

private def leftPrefix : Nat → ToomWidthState 2 → Bool
  | 0,_ => true
  | n+1,w => match w.phase with | .left _ => leftPrefix n (toomWidthTick w).1 | _ => false

private theorem leftPrefixAll (xs p : List Bool) (r : Fin 2) (y limb extent : WordHead) :
    leftPrefix (xs.length+1) ⟨.left r,⟨p,xs⟩,y,limb,extent⟩ = true := by
  induction xs generalizing p r limb extent with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    change leftPrefix (bs.length+1) (toomWidthTick
      (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 2)).1 = true
    by_cases C : r.val+1=2
    · let i : Fin 2 := ⟨0,hk⟩
      let l : WordHead := ⟨false::limb.past,limb.rest.tail⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 2) =
          (⟨.left i,⟨b::p,bs⟩,y,l,e⟩,[]) := by simp only [toomWidthTick,dite_eq_left C]; rfl
      rw [E]
      exact ih (b::p) i l e
    · let i : Fin 2 := ⟨r.val+1,by have := r.isLt; omega⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 2) =
          (⟨.left i,⟨b::p,bs⟩,y,limb,e⟩,[]) := by simp only [toomWidthTick,dite_eq_right C]; rfl
      rw [E]
      exact ih (b::p) i limb e

private theorem leftPrefixView (n : Nat) (s : FlatRawLeftBitState 2) (w : ToomWidthState 2)
    (V : FlatRawLeftBitView s w) (H : leftPrefix n w = true) :
    FlatRawLeftBitView (execute flatRawLeftBitTick n s).1 (execute toomWidthTick n w).1 := by
  induction n generalizing s w with
  | zero => exact V
  | succ n ih =>
    rcases w with ⟨ph,x,y,l,e⟩
    cases ph with
    | left r =>
      obtain ⟨u,F,W⟩ := flatRawLeftBitStep s r x y l e V
      have K : (flatRawLeftBitTick s).1 = u := by
        simpa only [execute.eq_2,execute.eq_1] using congrArg Prod.fst F
      simpa only [execute.eq_2,K] using ih u _ W H
    | right | back | ready => contradiction

private theorem sameTailHandoff {u : FlatRawLeftBitState 2} {t : FlatRawTailBitState 2}
    (H : flatRawTailEnter u = some t) : t.layout = u.layout ∧ t.bank = u.bank ∧ t.stack = u.stack ∧ t.depth = u.depth := by
  rcases u with ⟨p,a,b,z,d⟩
  cases p with
  | left _ => contradiction
  | right =>
    simp only [flatRawTailEnter,Option.some.injEq] at H
    subst t
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem mixedSnapshot (t : Bool → ContinuationBitTape) (tail : List Bool)
    (V : WordBitView t ⟨[],true::false::true::tail⟩) :
    (t false).current = true ∧ (t true).current = true ∧
    (t false).right.take 2 = [true,true] ∧ (t true).right.take 2 = [false,true] := by
  obtain ⟨u,U,_⟩ := V.right false
  obtain ⟨v,W,_⟩ := V.right true
  exact ⟨V.current false,V.current true,by rw [U]; rfl,by rw [W]; rfl⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 8192 in
/-- A nonidentity single bank crosses the first/second-limb boundary.
The old mixed scratch is physically cleared, the second window
consumes the nine remaining real cells and pads exactly one zero,
and the actual later site zero issues coefficient zero. Its same-bank
signed loop then returns all three points (5, 6, 7), including rate 2.
The actual last-left gate clears the same scratch, rewinds the raw
source, and selects the unchanged right source. Its real first right limb
then evaluates to 1 at all three points while retaining left points 5,6,7.
Its second padded window has value 2. The same three physical right
points advance to 1,3,5, then real cleanup restores the raw right word. -/
theorem sameBankRightReadyWidth19 :
    let j := flatSecondLimbIndex hk₂
    let i := flatOperandFirstPoint hk
    ∃ (c m : Nat) (cut : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left : FlatRawLeftBitState 2)
      (tail : FlatRawTailBitState 2) (fan fanOut : FlatFanBitState 2) (opIn opOut : FlatOperandBitState 2)
      (first firstDone : FlatFirstLimbBitState 2) (eraseStart clean : FlatLimbEraseBitState 2)
      (laterStart laterOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j i)
      (endBoard rightBoard rightWindow rightDone : FlatOperandBitState 2) (rightErase laterClean : FlatLimbEraseBitState 2)
      (laterWindow rightLaterOut : FlatOperandBitState 2) (lastErase lastClean : FlatLimbEraseBitState 2)
      (ready : FlatOperandBitState 2),
      execute (flatCutoffBitTick true) c cutStart = (cut,[]) ∧
      flatRawLeftEnter hk cut = some left ∧ left.bank = cut.bank ∧
      (∃ startTail, flatRawTailEnter (execute flatRawLeftBitTick 20 left).1 = some startTail ∧
        execute (flatRawTailBitTick true) m startTail = (tail,[])) ∧
      flatFanEnter tail = some fan ∧ fan.bank = tail.bank ∧
      execute flatFanIngressBitTick 418 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some opIn ∧ opIn.bank = fanOut.bank ∧
      execute flatOperandBitTick 35 opIn = (opOut,[]) ∧
      flatFirstLimbEnter opOut = some first ∧ first.bank = opOut.bank ∧
      ChargedSegment flatFirstLimbBitTick first firstDone [] 235 ∧
      flatLimbEraseEnter firstDone = some eraseStart ∧ eraseStart.bank = firstDone.bank ∧
      execute flatLimbEraseBitTick 34 eraseStart = (clean,[]) ∧
      WordBitView (clean.bank (flatOperandRole clean.layout 2)) ⟨[],[]⟩ ∧
      flatLimbWindowEnter clean = some laterStart ∧ laterStart.bank = clean.bank ∧
      execute flatOperandBitTick 35 laterStart = (laterOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,laterOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board = laterOut ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstLimbEraseEntry hk layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
        (flatSecondLimbSignedEntry hk₂ layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed) [] 48 ∧
      flatLaterOperandRate j i = 0 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j i)
        (true::false::true::List.replicate 15 false) [] (true::List.replicate 9 false)) ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0)) ⟨xs.reverse,[]⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],ruler⟩ ∧
      issued.board.layout = layout ∧ issued.board.stack = stack ∧ issued.board.depth = depth ∧
      issued.board.bank (layout (.inl 1)) = firstDone.bank (layout (.inl 1)) ∧
      ChargedSegment flatLaterSitesTick (⟨.pass i issued.phase,issued.board⟩ : FlatLaterSites 2 j)
        ⟨.site ⟨3,by decide⟩,endBoard⟩ [] 233 ∧
      ChargedSegment (toomFlatTick hk)
        (flatSecondLimbSignedEntry hk₂ layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPrefixSite 10 xs j ⟨3,by decide⟩ (flatSecondSitesPorts ruler xs))) [] 119 ∧
      flatLaterOperandRate j (⟨2,by decide⟩ : Fin (toomPointCount 2)) = 2 ∧
      WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left ⟨0,by decide⟩)))
        ⟨[],true::false::true::List.replicate 15 false⟩ ∧
      WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left ⟨1,by decide⟩)))
        ⟨[],false::true::true::List.replicate 15 false⟩ ∧
      WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left ⟨2,by decide⟩)))
        ⟨[],true::true::true::List.replicate 15 false⟩ ∧
      (endBoard.bank (flatFanRole endBoard.layout (.left ⟨2,by decide⟩)) false).current = true ∧
      (endBoard.bank (flatFanRole endBoard.layout (.left ⟨2,by decide⟩)) true).right.take 2 = [true,true] ∧
      WordBitView (endBoard.bank (flatOperandRole endBoard.layout 2)) ⟨[],true::List.replicate 9 false⟩ ∧
      endBoard.layout = issued.board.layout ∧ endBoard.stack = issued.board.stack ∧
      endBoard.depth = issued.board.depth ∧
      endBoard.bank (layout (.inl 0)) = issued.board.bank (layout (.inl 0)) ∧
      endBoard.bank (layout (.inl 1)) = issued.board.bank (layout (.inl 1)) ∧
      flatLeftExitEnter (⟨.site ⟨3,by decide⟩,endBoard⟩ : FlatLaterSites 2 j) =
        some ⟨.terminalSite,endBoard⟩ ∧
      ChargedSegment (flatLeftExitTick j) ⟨.terminalSite,endBoard⟩ ⟨.rightCopy,rightBoard⟩ [] 78 ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPrefixSite 10 xs j ⟨3,by decide⟩ (flatSecondSitesPorts ruler xs)))
        (flatRightCopyEntryRef hk layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩) [] 47 ∧
      rightBoard.layout = layout ∧ rightBoard.stack = endBoard.stack ∧ rightBoard.depth = endBoard.depth ∧
      rightBoard.bank (flatRightOperandRole layout 0) = endBoard.bank (flatRightOperandRole layout 0) ∧
      WordBitView (rightBoard.bank (flatOperandRole rightBoard.layout 0)) ⟨[],xs⟩ ∧
      WordBitView (rightBoard.bank (flatRightOperandRole rightBoard.layout 0)) ⟨[],ys⟩ ∧
      WordBitView (rightBoard.bank (flatRightOperandRole rightBoard.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (rightBoard.bank (flatRightOperandRole rightBoard.layout 2)) ⟨[],[]⟩ ∧
      WordBitView (rightBoard.bank (flatFanRole rightBoard.layout (.left ⟨2,by decide⟩)))
         ⟨[],true::true::true::List.replicate 15 false⟩ ∧
      (rightBoard.bank (flatRightOperandRole rightBoard.layout 0) false).current = true ∧
      (rightBoard.bank (flatRightOperandRole rightBoard.layout 2) false).current = false ∧
      flatRightFirstEnter ⟨.rightCopy,rightBoard⟩ = some {rightBoard with phase := .copy} ∧
      execute flatRightCopyTick 34 {rightBoard with phase := .copy} = (rightWindow,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by decide⟩,rightWindow⟩ : FlatLaterSites 2 ⟨0,hk⟩)
        ⟨.site ⟨3,by decide⟩,rightDone⟩ [] 234 ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site ⟨3,by decide⟩,rightDone⟩ : FlatLaterSites 2 ⟨0,hk⟩)) =
        (.eraseGather rightErase,[]) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightCopyEntryRef hk layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
        (flatRightFirstEraseRef hk layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ ruler ys) [] 144 ∧
      rightErase.layout = layout ∧ rightErase.stack = rightBoard.stack ∧ rightErase.depth = rightBoard.depth ∧
      (∀ i, rightErase.bank (flatFanRole rightErase.layout (.left i)) =
        rightBoard.bank (flatFanRole rightBoard.layout (.left i))) ∧
      (∀ i, WordBitView (rightErase.bank (flatFanRole rightErase.layout (.right i)))
        ⟨[],true::List.replicate 17 false⟩) ∧
      WordBitView (rightErase.bank (flatRightOperandRole rightErase.layout 0))
        ⟨(ys.take 10).reverse,ys.drop 10⟩ ∧
      WordBitView (rightErase.bank (flatRightOperandRole rightErase.layout 2))
        ⟨[],true::List.replicate 9 false⟩ ∧
      (rightErase.bank (flatRightOperandRole rightErase.layout 0) false).current = true ∧
      (rightErase.bank (flatRightOperandRole rightErase.layout 0) true).current = false ∧
      rightErase.phase = .gather ∧
      execute flatLimbEraseBitTick 34 rightErase = (laterClean,[]) ∧
      WordBitView (laterClean.bank (flatRightOperandRole laterClean.layout 2)) ⟨[],[]⟩ ∧
      execute flatRightCopyTick 35 ⟨.limb,laterClean.layout,laterClean.bank,laterClean.stack,laterClean.depth⟩ =
        (laterWindow,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by decide⟩,laterWindow⟩ : FlatLaterSites 2 j)
        ⟨.site ⟨3,by decide⟩,rightLaterOut⟩ [] 234 ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site ⟨3,by decide⟩,rightLaterOut⟩ : FlatLaterSites 2 j)) = (.eraseGather lastErase,[]) ∧
      execute flatLimbEraseBitTick 34 lastErase = (lastClean,[]) ∧
      execute (flatRightRestoreTick j) 41
        ⟨.limb,⟨rightLaterOut.phase,lastClean.layout,lastClean.bank,lastClean.stack,lastClean.depth⟩⟩ =
          (⟨.ready,ready⟩,[]) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightFirstEraseRef hk layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ ruler ys)
        (flatRightSecondReadyRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ ruler ys) [] 212 ∧
      flatLaterOperandRate j (⟨2,by decide⟩ : Fin (toomPointCount 2)) = 2 ∧
      WordBitView (rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 2)) ⟨[],false::true::List.replicate 8 false⟩ ∧
      ((rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 2) false).right)[8]? = some true ∧
      (rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 0) false).current = false ∧
      WordBitView (ready.bank (flatRightOperandRole ready.layout 0)) ⟨[],ys⟩ ∧
      WordBitView (ready.bank (flatRightOperandRole ready.layout 2)) ⟨[],[]⟩ ∧
      WordBitView (ready.bank (flatFanRole ready.layout (.right ⟨0,by decide⟩))) ⟨[],true::List.replicate 17 false⟩ ∧
      WordBitView (ready.bank (flatFanRole ready.layout (.right ⟨1,by decide⟩))) ⟨[],true::true::List.replicate 16 false⟩ ∧
      WordBitView (ready.bank (flatFanRole ready.layout (.right ⟨2,by decide⟩)))
        ⟨[],true::false::true::List.replicate 15 false⟩ ∧
      (∀ i, ready.bank (flatFanRole ready.layout (.left i)) = rightErase.bank (flatFanRole rightErase.layout (.left i))) ∧
      ready.layout = rightErase.layout ∧ ready.stack = rightErase.stack ∧ ready.depth = rightErase.depth := by
  intro j i
  have M (j : ToomGlobalRole 2) : WordBitView (bitsBank j) (flatCutoffWords hold ⟨[],xs⟩ j) :=
    wordBitMount_view _
  obtain ⟨_,c,cut,_,Cut,Flag,CutP,W,C,D⟩ :=
    mountedToomFlatCutoffBits hk hold marked xs bitsBank stack depth M
      (continuationBitMount_view _ _) (continuationBitMount_view _ _)
  have CutL : cut.layout = layout := CutP.layout
  have Flag' : cut.phase = .issued false := Flag
  obtain ⟨left,_,_,Left,_,LV,LL,LB,LC,LD⟩ :=
    flatRawLeftBitIngress hk hold marked ⟨[],xs⟩ cut Flag' CutL W C D
  let init := flatRawLeftInitialWord hk hold ⟨[],xs⟩
  let mid := (execute flatRawLeftBitTick 20 left).1
  have Lsafe : leftPrefix 20 init = true :=
    leftPrefixAll xs [] ⟨0,hk⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩
  have Lview : FlatRawLeftBitView mid (rawWidthRightCut 2 hk xs ys) :=
    leftPrefixView 20 left init LV Lsafe
  have Lpres := flatRawLeftBitPreserved left 20
  have KY : WordBitView (left.bank (flatRawWidthSelect left.layout 1)) ⟨[],ys⟩ := by
    rw [LB,LL]
    have R : flatCutoffWords hold ⟨[],xs⟩ (flatRawWidthSelect layout 1) = ⟨[],ys⟩ := rfl
    rw [← R]
    exact W _
  have Ktarget (t : ToomRawTarget 2) : WordBitView (left.bank (flatFanRole left.layout t)) ⟨[],[]⟩ := by
    rw [LB,LL]
    have R := flatFanInitialTargets_mounted hold ⟨[],xs⟩ t
    rw [← show flatFanInitialTargets hold t = (⟨[],[]⟩ : WordHead) from rfl,← R]
    exact W _
  have LM : mid.layout = left.layout := Lpres.layout
  have LS : mid.stack = left.stack := Lpres.stack
  have LD' : mid.depth = left.depth := Lpres.depth
  obtain ⟨w,_,Wlo,Whi,_,start,tail,m,TailEnter,_,_,Tail,TP,TPreserve,TWords,_,TC,TD⟩ :=
    mountedToomFlatRawTailBits hk left mid older marked (fun _ => ⟨[],[]⟩) fixed xs ys
      Lview Lpres KY (by rw [LS]; exact LC) (by rw [LD']; exact LD)
  have Wlo' : 19 ≤ 2*w := Wlo
  have Whi' : 2*w < 21 := Whi
  have W10 : w=10 := by omega
  subst w
  have keepTargets := flatFanTargetsRetained left mid start tail (fun _ => ⟨[],[]⟩)
    Lpres TailEnter TPreserve Ktarget
  let fan : FlatFanBitState 2 := ⟨.scan,tail.layout,tail.bank,tail.stack,tail.depth⟩
  have FanEnter : flatFanEnter tail = some fan := by simp only [flatFanEnter,TP,fan]
  have FanView : FlatFanBitView fan ⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩ :=
    ⟨rfl,TWords 2,keepTargets⟩
  have Tx : WordBitView (fan.bank (fan.layout (.inl 0))) ⟨[],xs⟩ := TWords 0
  have Ty : WordBitView (fan.bank (fan.layout (.inl 1))) ⟨[],ys⟩ := TWords 1
  have Te : WordBitView (fan.bank (flatRawExtentRole fan.layout)) ⟨[],extent⟩ := TWords 3
  obtain ⟨out,Fan,Ref,V,P,_,_⟩ := mountedToomFlatFanIngressBits hk fan older marked
    ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ fixed ruler FanView TC TD
  have TS : start.layout = mid.layout ∧ start.bank = mid.bank ∧ start.stack = mid.stack ∧ start.depth = mid.depth :=
    sameTailHandoff TailEnter
  have LL' : fan.layout = layout := TPreserve.layout.trans (TS.1.trans (LM.trans LL))
  have J (i : Fin 4) : flatOperandRole left.layout 2 ≠ flatRawWidthSelect left.layout i :=
    flatOperandScratchAwayWidth left.layout i
  have B0 : WordBitView (left.bank (flatOperandRole left.layout 2)) fixed.opScratch := by
    rw [LB,LL]
    have Q : flatCutoffWords hold ⟨[],xs⟩ (flatOperandRole layout 2) = fixed.opScratch := rfl
    rw [← Q]
    exact W _
  let rail := flatOperandRole left.layout 2
  have Bs : mid.bank rail = left.bank rail := Lpres.other rail (J 0) (J 2) (J 3)
  have Rt : start.layout = left.layout := TS.1.trans LM
  have Are : tail.layout = left.layout := TPreserve.layout.trans Rt
  have Bt : tail.bank rail = start.bank rail := TPreserve.other rail (fun i => by rw [Rt]; exact J i)
  have FanScratch : WordBitView (fan.bank (flatOperandRole fan.layout 2)) fixed.opScratch := by
    change WordBitView (tail.bank (flatOperandRole tail.layout 2)) fixed.opScratch
    rw [Are]
    change WordBitView (tail.bank rail) fixed.opScratch
    rw [Bt,TS.2.1,Bs]
    exact B0
  have FB : flatFanIngressBitBudget 2 ruler.length = 418 := by rfl
  rw [FB] at Fan
  have Scratch : WordBitView (out.bank (flatOperandRole out.layout 2)) fixed.opScratch := by
    rw [flatOperandScratchPreservedByFan P]
    exact FanScratch
  have Raw := (flatFanIngressRawViews P _ _ _ Tx Ty Te).1
  obtain ⟨opStart,opOut,Enter,Same,Op,OpRef,Site,Vout,PP,_,_⟩ :=
    mountedToomFlatOperandIngressBits hk ⟨.layer,out⟩ older marked xs ruler
      ⟨[],ys⟩ ⟨[],extent⟩ fixed rfl rfl V Raw Scratch
        (by rw [P.stack]; exact TC) (by rw [P.depth]; exact TD)
  have FOutL : out.layout = layout := P.layout.trans LL'
  have StartSame : opStart = ⟨.limb,out.layout,out.bank,out.stack,out.depth⟩ := by
    have H := Enter
    simp only [flatOperandEnter,Option.some.injEq] at H
    exact H.symm
  have O : opStart.layout = layout := (congrArg FlatOperandBitState.layout StartSame).trans FOutL
  have OutL : opOut.layout = layout := PP.layout.trans O
  have OutScratch : flatOperandRole opOut.layout 2 = scratchPark := by rw [OutL]; rfl
  have CS : left.stack = cut.stack := by
    have E := Left
    simp only [flatRawLeftEnter,Flag',Option.some.injEq] at E
    exact congrArg FlatRawLeftBitState.stack E.symm
  have CD : left.depth = cut.depth := by
    have E := Left
    simp only [flatRawLeftEnter,Flag',Option.some.injEq] at E
    exact congrArg FlatRawLeftBitState.depth E.symm
  have St : opOut.stack = stack := PP.stack.trans ((congrArg FlatOperandBitState.stack StartSame).trans
    (P.stack.trans (TPreserve.stack.trans (TS.2.2.1.trans (LS.trans (CS.trans CutP.stack))))))
  have De : opOut.depth = depth := PP.depth.trans ((congrArg FlatOperandBitState.depth StartSame).trans
    (P.depth.trans (TPreserve.depth.trans (TS.2.2.2.trans (LD'.trans (CD.trans CutP.depth))))))
  have RefClock : flatOperandIngressRefBudget ruler.length = 24 := by rfl
  have BitClock : flatOperandIngressBitBudget ruler.length = 35 := by rfl
  rw [RefClock,FOutL] at OpRef
  rw [BitClock] at Op
  have X' : WordBitView (opOut.bank (flatOperandRole opOut.layout 0)) ⟨chunk.reverse,remaining⟩ := Vout 0
  have Y' : WordBitView (opOut.bank (flatOperandRole opOut.layout 1)) ⟨[],ruler⟩ := Vout 1
  have S' : WordBitView (opOut.bank (flatOperandRole opOut.layout 2)) ⟨[],chunk⟩ := Vout 2
  have Right : opOut.bank (opOut.layout (.inl 1)) = out.bank (out.layout (.inl 1)) := by
    rw [OutL,FOutL,← Same]
    apply PP.other
    rw [O]
    intro i
    fin_cases i <;> decide
  have Point : opOut.bank (flatFanRole opOut.layout left0) = out.bank (flatFanRole out.layout left0) := by
    rw [OutL,FOutL,← Same]
    apply PP.other
    rw [O]
    intro i
    fin_cases i <;> decide
  let delayRail := flatOperandDelayRole left.layout
  have BDelay : WordBitView (left.bank delayRail) fixed.opDelay := by
    change WordBitView (left.bank (flatOperandDelayRole left.layout)) _
    rw [LB,LL]
    have Q : flatCutoffWords hold ⟨[],xs⟩ (flatOperandDelayRole layout) = fixed.opDelay := rfl
    rw [← Q]
    exact W _
  have K (i : Fin 4) : delayRail ≠ flatRawWidthSelect left.layout i :=
    flatOperandDelayAwayWidth left.layout i
  have Dm : mid.bank delayRail = left.bank delayRail := Lpres.other delayRail (K 0) (K 2) (K 3)
  have Dt : tail.bank delayRail = start.bank delayRail := TPreserve.other delayRail (fun i => by rw [Rt]; exact K i)
  have Dfan : WordBitView (fan.bank (flatOperandDelayRole fan.layout)) fixed.opDelay := by
    change WordBitView (tail.bank (flatOperandDelayRole tail.layout)) _
    rw [Are]
    change WordBitView (tail.bank delayRail) _
    rw [Dt,TS.2.1,Dm]
    exact BDelay
  have Dr : WordBitView (out.bank (flatOperandDelayRole out.layout)) fixed.opDelay := by
    rw [flatOperandDelayPreservedByFan P]
    exact Dfan
  have Dcopy : WordBitView (opOut.bank (flatOperandDelayRole opOut.layout)) fixed.opDelay := by
    have Q := PP.other (flatOperandDelayRole opStart.layout) (flatOperandDelayAwayWindow opStart.layout)
    rw [PP.layout,Q,Same,O,← FOutL]
    exact Dr
  have Acc (i : Fin (toomPointCount 2)) : WordBitView (opOut.bank (flatFanRole opOut.layout (.left i)))
      (⟨[],List.replicate (toomPointWidth ruler.length 2) false⟩ : WordHead) := by
    have Q := PP.other (flatFanRole opStart.layout (.left i)) (flatFirstLimbPointAwayWindow opStart.layout i)
    rw [PP.layout,Q,Same,O,← FOutL]
    have V' := V.targets (.left i)
    rw [(flatFanPreparedWidths ruler i).1] at V'
    exact V'
  obtain ⟨begin,final,EnterLoop,SameLoop,Loop,LoopRef,End,Points,Delay,Scratch,Keep,_,_⟩ :=
    mountedToomFlatFirstLimbBits hk opOut older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed
      Site rfl Acc Dcopy S' (by rw [St]; exact continuationBitMount_view _ _)
                            (by rw [De]; exact continuationBitMount_view _ _)
  have OL : begin.layout = opOut.layout ∧ begin.stack = opOut.stack ∧ begin.depth = opOut.depth := by
    have Q := EnterLoop
    simp only [flatFirstLimbEnter,Site,Option.some.injEq] at Q
    rw [← Q]
    exact ⟨rfl,rfl,rfl⟩
  have EndLayout : final.layout = layout := Keep.layout.trans (OL.1.trans OutL)
  have RA : flatFanRole final.layout left0 = parked := by rw [EndLayout]; rfl
  have RD : flatOperandDelayRole final.layout = delayPark := by rw [EndLayout]; rfl
  have RS : flatOperandRole final.layout 2 = scratchPark := by rw [EndLayout]; rfl
  have VA (i : Fin (toomPointCount 2)) : WordBitView (final.bank (flatFanRole final.layout (.left i)))
      ⟨[],true::false::true::List.replicate 15 false⟩ := Points i
  have Snap (i : Fin (toomPointCount 2)) :
      (final.bank (flatFanRole final.layout (.left i)) false).current = true ∧
      (final.bank (flatFanRole final.layout (.left i)) true).current = true ∧
      (final.bank (flatFanRole final.layout (.left i)) true).right.take 2 = [false,true] := by
    obtain ⟨a,b,_,c⟩ := mixedSnapshot _ _ (VA i)
    exact ⟨a,b,c⟩
  rw [RD] at Delay
  rw [RS] at Scratch
  have Raw (r : Fin 3) : final.bank (layout (.inl r)) = opOut.bank (layout (.inl r)) := by
    rw [← SameLoop]
    apply Keep.other
    · rw [OL.1,OutL]
      intro i Q
      have W := layout.injective Q
      change (Sum.inl r : ToomGlobalRole 2) = .inr (flatFanLoan (.left i)) at W
      cases W
    · rw [OL.1,OutL]
      intro Q
      have W := layout.injective Q
      cases W
    · rw [OL.1,OutL]
      intro Q
      have W := layout.injective Q
      cases W
  have PC : flatFirstLimbBitBudget 2 (toomPointWidth ruler.length 2) = 235 := rfl
  have RC : flatFirstLimbRefBudget 2 (toomPointWidth ruler.length 2) = 121 := rfl
  rw [PC] at Loop
  rw [RC,OutL] at LoopRef
  have InX : WordBitView (final.bank (flatOperandRole final.layout 0))
      (flatOperandPreparedWindow ruler xs).product := by
    rw [EndLayout]
    change WordBitView (final.bank (layout (.inl 0))) _
    rw [Raw 0,← OutL]
    exact X'
  have InY : WordBitView (final.bank (flatOperandRole final.layout 1)) ⟨[],ruler⟩ := by
    rw [EndLayout]
    have LB : begin.layout = layout := OL.1.trans OutL
    have Q : final.bank (flatOperandRole layout 1) = begin.bank (flatOperandRole layout 1) := by
      apply Keep.other
      · rw [LB]
        intro i E
        exact flatFirstLimbPointAwayWindow layout i 1 E.symm
      · rw [LB]
        exact Ne.symm (flatOperandDelayAwayWindow layout 1)
      · rw [LB]
        exact fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole layout).injective E)
    rw [Q,SameLoop,← OutL]
    exact Y'
  have InC : WordBitView (final.bank (flatOperandRole final.layout 2))
      (flatOperandPreparedWindow ruler xs).chunk := by rw [RS]; exact Scratch
  have InD : WordBitView (final.bank (flatOperandDelayRole final.layout)) ⟨[],[]⟩ := by
    rw [RD]; exact Delay
  obtain ⟨eraseStart,clean,laterStart,laterOut,issued,EI,EB,ET,Blank,
    WI,WB,WT,IT,Active,Board,RR,SV,WW,LA,ST,DE,K⟩ :=
    mountedToomFlatSecondLimbIssue hk₂ final older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed
      End InX InY InC InD Points
  have EraseClock : 3*ruler.length+4 = 34 := rfl
  have WindowClock : 3*ruler.length+5 = 35 := rfl
  have RefClock' : 4*ruler.length+8 = 48 := rfl
  rw [EraseClock] at ET
  rw [WindowClock] at WT
  rw [RefClock',EndLayout] at RR
  have VX : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0)) ⟨xs.reverse,[]⟩ := WW 0
  have VY : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],ruler⟩ := WW 1
  have RightStill : issued.board.bank (layout (.inl 1)) = final.bank (layout (.inl 1)) := by
    apply K
    rw [EndLayout]
    intro a
    fin_cases a <;> decide
  have InV := flatSecondPrefixIssueBoard hk₂ final laterOut issued xs ruler IT Active LA SV Points K
  have IP : issued.phase = .scan (fixedCarryZero (flatLaterOperandRate j i)) := SV.phase
  obtain ⟨endBoard,BS,RS',Q,F⟩ :=
    mountedToomFlatSecondLimbSites hk₂ issued older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed InV Active IP
  have BoundB : 4*toomPointWidth ruler.length 2+5+(toomPointCount 2-1)*(4*toomPointWidth ruler.length 2+6) = 233 := rfl
  have BoundR : 2*toomPointWidth ruler.length 2+3+(toomPointCount 2-1)*(2*toomPointWidth ruler.length 2+4) = 119 := rfl
  have L := LA.trans EndLayout
  rw [BoundB] at BS
  rw [BoundR,L] at RS'
  let i0 : Fin (toomPointCount 2) := ⟨0,by decide⟩
  have E0 : flatOperandPrefix ruler.length 2 xs 2 i0.val = 5 := by decide
  have V0 := Q.points i0
  have T0 : flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i0 =
      ⟨[],true::false::true::List.replicate 15 false⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i0.isLt,E0]
    rfl
  change WordBitView _ (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i0) at V0
  rw [T0] at V0
  have P0 : WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left i0)))
      ⟨[],true::false::true::List.replicate 15 false⟩ := V0
  let i1 : Fin (toomPointCount 2) := ⟨1,by decide⟩
  have E1 : flatOperandPrefix ruler.length 2 xs 2 i1.val = 6 := by decide
  have V1 := Q.points i1
  have T1 : flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i1 =
      ⟨[],false::true::true::List.replicate 15 false⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i1.isLt,E1]
    rfl
  change WordBitView _ (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i1) at V1
  rw [T1] at V1
  have P1 : WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left i1)))
      ⟨[],false::true::true::List.replicate 15 false⟩ := V1
  let i2 : Fin (toomPointCount 2) := ⟨2,by decide⟩
  have E2 : flatOperandPrefix ruler.length 2 xs 2 i2.val = 7 := by decide
  have V2 := Q.points i2
  have T2 : flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i2 =
      ⟨[],true::true::true::List.replicate 15 false⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i2.isLt,E2]
    rfl
  change WordBitView _ (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i2) at V2
  rw [T2] at V2
  have P2 : WordBitView (endBoard.bank (flatFanRole endBoard.layout (.left i2)))
      ⟨[],true::true::true::List.replicate 15 false⟩ := V2
  obtain ⟨digits,RightDigits,_⟩ := P2.right true
  have ExactDigits :
      (endBoard.bank (flatFanRole endBoard.layout (.left ⟨2,by decide⟩)) true).right.take 2 = [true,true] := by
    rw [RightDigits]
    rfl
  have RawKeep (r : Fin 3) : endBoard.bank (layout (.inl r)) = issued.board.bank (layout (.inl r)) := by
    apply F.other
    · rw [L]
      intro t E
      have W := layout.injective E
      cases W
    · rw [L]
      intro E
      have W := layout.injective E
      cases W
    · rw [L]
      intro E
      have W := layout.injective E
      cases W
  have LX : WordBitView (endBoard.bank (flatOperandRole endBoard.layout 0)) ⟨xs.reverse,[]⟩ := by
    rw [F.layout,L]
    change WordBitView (endBoard.bank (layout (.inl 0))) _
    rw [RawKeep 0]
    change WordBitView (issued.board.bank (flatOperandRole layout 0)) _
    rw [← L]
    exact VX
  have LY : WordBitView (endBoard.bank (flatOperandRole endBoard.layout 1)) ⟨[],ruler⟩ := by
    rw [F.layout]
    rw [F.other _ (fun t H => flatFirstLimbPointAwayWindow issued.board.layout t 1 H.symm)
      (Ne.symm (flatOperandDelayAwayWindow issued.board.layout 1))
      (fun H => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole issued.board.layout).injective H))]
    exact VY
  obtain ⟨rightBoard,E,B,R',K',XL,WR,NewBlank,DelayOut,All⟩ :=
    mountedToomFlatSecondLeftExit endBoard xs ruler older marked ⟨[],ys⟩ ⟨[],extent⟩ fixed
      (by decide) Q LX LY
  have BC : 3*ruler.length+2*xs.length+10=78 := rfl
  have RC : 2*ruler.length+xs.length+8=47 := rfl
  have EndL : endBoard.layout = layout := F.layout.trans L
  rw [BC] at B
  rw [RC,EndL] at R'
  have InRight : WordBitView (endBoard.bank (flatRightOperandRole endBoard.layout 0)) ⟨[],ys⟩ := by
    rw [EndL]
    change WordBitView (endBoard.bank (layout (.inl 1))) _
    rw [RawKeep 1,RightStill,Raw 1,← OutL,Right]
    exact (flatFanIngressRawViews P _ _ _ Tx Ty Te).2.1
  have OutRight := flatRightOperandIngressViews K' _ InRight
  have Still : rightBoard.bank (flatRightOperandRole layout 0) = endBoard.bank (flatRightOperandRole layout 0) := by
    apply K'.other <;> rw [EndL] <;> apply flatRightOperandSourceAway
  have LastPoint := All i2
  change WordBitView _ (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i2) at LastPoint
  rw [T2] at LastPoint
  have RL : rightBoard.layout = layout := K'.layout.trans EndL
  let qr := toomPointWidth ruler.length 2
  have RightZeros (i : Fin (toomPointCount 2)) :
      WordBitView (rightBoard.bank (flatFanRole rightBoard.layout (.right i))) ⟨[],List.replicate qr false⟩ := by
    let x := flatFanRole layout (.right i)
    have A (v : Fin 3) : x ≠ flatOperandRole layout v := flatRightPointAwayWindow layout i v
    have D : x ≠ flatOperandDelayRole layout := flatRightPointAwayDelay layout i
    have M (t : Fin (toomPointCount 2)) : x ≠ flatFanRole layout (.left t) :=
      Ne.symm (flatRightPointNeLeft layout t i)
    have U0 := V.targets (.right i)
    rw [(flatFanPreparedWidths ruler i).2.1,FOutL] at U0
    have U1 : opOut.bank x = out.bank x := by
      have N := PP.other x (fun v => by rw [O]; exact A v)
      exact N.trans (congrFun Same x)
    have U2 : final.bank x = opOut.bank x := by
      have BL : begin.layout = layout := OL.1.trans OutL
      exact (Keep.other x (by rw [BL]; exact M) (by rw [BL]; exact D) (by rw [BL]; exact A 2)).trans
        (congrFun SameLoop x)
    have U3 : issued.board.bank x = final.bank x :=
      K x (by rw [EndLayout]; exact A)
    have U4 : endBoard.bank x = issued.board.bank x :=
      F.other x (by rw [L]; exact M) (by rw [L]; exact D) (by rw [L]; exact A 2)
    have U5 : rightBoard.bank x = endBoard.bank x :=
      K'.other x (by rw [EndL]; exact A 0) (by rw [EndL]; exact A 2)
    rw [RL]
    change WordBitView (rightBoard.bank x) _
    rw [U5,U4,U3,U2,U1]
    exact U0
  let entry : FlatLeftExitBits 2 := ⟨.rightCopy,rightBoard⟩
  let RH := flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed
  have LZeros (i : Fin (toomPointCount 2)) :
      RH.rightZeros i = ⟨[],List.replicate qr false⟩ := (flatFanPreparedWidths ruler i).2.1
  obtain ⟨rightWindow,rightDone,rightErase,Cop,Sig,G,Run,EL,EStack,EDepth,_,
    ELeft,ERight,EWord,ERuler,ESample,EDelay,EG,Ent⟩ :=
    mountedToomFlatRightFirstBits hk entry rfl ruler ys older marked RH fixed.parking
      (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ rfl LZeros OutRight WR NewBlank DelayOut RightZeros
  have CR : 3*ruler.length+4=34 := rfl
  have SR : toomPointCount 2*(4*toomPointWidth ruler.length 2+6)=234 := rfl
  have RR' : 2*ruler.length+4+toomPointCount 2*(2*toomPointWidth ruler.length 2+4)=144 := rfl
  rw [CR] at Cop
  rw [SR] at Sig
  rw [RR',show entry.board.layout=layout from RL] at Run
  have Val : represented id (paddedWindow ruler.length ys) = 1 := by decide
  have VWord : canonicalBits (toomPointWidth ruler.length 2) 1 = true::List.replicate 17 false := rfl
  simp only [Val,VWord] at ERight
  have ERight' := ERight
  have ECanonical : ∀ i, WordBitView (rightErase.bank (flatFanRole rightErase.layout (.right i)))
      ⟨[],canonicalBits (toomPointWidth ruler.length 2) (represented id (paddedWindow ruler.length ys))⟩ := ERight'
  obtain ⟨laterClean,laterWindow,rightLaterOut,Clean2,_,Cleared,Win2,Sig2,Ref₂,K₂,Eval₂,X₂,Y₂,Z₂,_⟩ :=
    mountedToomFlatRightSecondSites rightErase EG ruler ys older marked RH fixed.parking
      (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ EWord ERuler ESample EDelay ECanonical
  obtain ⟨lastErase,lastClean,ready,G₂,LastErase,RW,Finish,K₃,FinalX,_,FinalS⟩ :=
    mountedToomFlatRightSecondFinish rightLaterOut ruler ys older marked RH fixed.parking
      (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ (by decide) X₂ Y₂ Z₂
  have LR : rightErase.layout = layout := EL.trans RL
  have LL₂ : rightLaterOut.layout = layout := K₂.layout.trans LR
  rw [LR] at Ref₂
  rw [LL₂] at Finish
  have RefClose : ChargedSegment (toomFlatTick hk)
      (flatRightFirstEraseRef hk layout older marked RH fixed.parking (flatLaterPointBank 10 2 xs 1 3)
        ⟨[],xs⟩ ruler ys)
      (flatRightSecondReadyRef layout older marked RH fixed.parking (flatLaterPointBank 10 2 xs 1 3)
        ⟨[],xs⟩ ruler ys) [] 212 := Ref₂.join Finish
  have PadView : WordBitView (rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 2))
      ⟨[],false::true::List.replicate 8 false⟩ := Z₂
  obtain ⟨padtail,PadTail,_⟩ := PadView.right false
  have Pad : ((rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 2) false).right)[8]? = some true := by
    rw [PadTail]
    rfl
  have SourceTail : WordBitView (rightLaterOut.bank (flatRightOperandRole rightLaterOut.layout 0)) ⟨ys.reverse,[]⟩ := X₂
  have RightFinalBank (i : Fin (toomPointCount 2)) :
      WordBitView (ready.bank (flatFanRole ready.layout (.right i))) (flatLaterPointBank 10 2 ys 1 3 i) := by
    have H0 : flatFanRole rightLaterOut.layout (.right i) ≠ flatRightOperandRole rightLaterOut.layout 0 := by
      intro A
      have T := rightLaterOut.layout.injective A
      cases T
    rw [K₃.layout,K₃.other _ H0 (flatRightPointAwayWindow rightLaterOut.layout i 2)]
    exact Eval₂ i
  have LeftFinalBank (i : Fin (toomPointCount 2)) :
      ready.bank (flatFanRole ready.layout (.left i)) = rightErase.bank (flatFanRole rightErase.layout (.left i)) := by
    obtain ⟨A,B,D⟩ := flatLeftBankAwayRight rightErase.layout i
    have C := (flatLeftBankAwayRight rightLaterOut.layout i).1
    rw [K₃.layout,K₃.other _ (C 0) (C 2),K₂.layout]
    exact K₂.other _ A B D
  let t0 : Fin (toomPointCount 2) := ⟨0,by decide⟩
  have FVal0 : flatOperandPrefix 10 2 ys 2 t0.val = 1 := by decide
  have Word0 : flatLaterPointBank 10 2 ys 1 3 t0 = ⟨[],true::List.replicate 17 false⟩ := by
    have H0 : t0.val<3 := t0.isLt
    unfold flatLaterPointBank
    rw [ite_eq_left H0]
    change (⟨[],canonicalBits (toomPointWidth 10 2) (flatOperandPrefix 10 2 ys 2 t0.val)⟩ : WordHead) =
      ⟨[],true::List.replicate 17 false⟩
    rw [FVal0]
    rfl
  have FWord0 := RightFinalBank t0
  rw [Word0] at FWord0
  let t1 : Fin (toomPointCount 2) := ⟨1,by decide⟩
  have FVal1 : flatOperandPrefix 10 2 ys 2 t1.val = 3 := by decide
  have Word1 : flatLaterPointBank 10 2 ys 1 3 t1 = ⟨[],true::true::List.replicate 16 false⟩ := by
    have H1 : t1.val<3 := t1.isLt
    unfold flatLaterPointBank
    rw [ite_eq_left H1]
    change (⟨[],canonicalBits (toomPointWidth 10 2) (flatOperandPrefix 10 2 ys 2 t1.val)⟩ : WordHead) =
      ⟨[],true::true::List.replicate 16 false⟩
    rw [FVal1]
    rfl
  have FWord1 := RightFinalBank t1
  rw [Word1] at FWord1
  let t2 : Fin (toomPointCount 2) := ⟨2,by decide⟩
  have FVal2 : flatOperandPrefix 10 2 ys 2 t2.val = 5 := by decide
  have Word2 : flatLaterPointBank 10 2 ys 1 3 t2 = ⟨[],true::false::true::List.replicate 15 false⟩ := by
    have H2 : t2.val<3 := t2.isLt
    unfold flatLaterPointBank
    rw [ite_eq_left H2]
    change (⟨[],canonicalBits (toomPointWidth 10 2) (flatOperandPrefix 10 2 ys 2 t2.val)⟩ : WordHead) =
      ⟨[],true::false::true::List.replicate 15 false⟩
    rw [FVal2]
    rfl
  have FWord2 := RightFinalBank t2
  rw [Word2] at FWord2
  exact ⟨c,m,cut,left,tail,fan,out,opStart,opOut,begin,final,eraseStart,clean,laterStart,laterOut,issued,endBoard,rightBoard,rightWindow,rightDone,rightErase,
    laterClean,laterWindow,rightLaterOut,lastErase,lastClean,ready,
    Cut,Left,LB,⟨start,TailEnter,Tail⟩,FanEnter,rfl,Fan,Enter,Same,Op,EnterLoop,SameLoop,Loop,
    EI,EB,ET,Blank,WI,WB,WT,IT,Active,Board,RR,rfl,SV,VX,VY,LA.trans EndLayout,
    ST.trans (Keep.stack.trans (OL.2.1.trans St)),DE.trans (Keep.depth.trans (OL.2.2.trans De)),RightStill,
    BS,RS',rfl,P0,P1,P2,P2.current false,ExactDigits,Q.sample,F.layout,F.stack,F.depth,RawKeep 0,RawKeep 1,
    E,B,R',K'.layout.trans EndL,K'.stack,K'.depth,Still,XL,OutRight,WR,NewBlank,LastPoint,
    OutRight.current false,NewBlank.current false,Ent,Cop,Sig,G,Run,EL.trans RL,EStack,EDepth,
    ELeft,ERight,EWord,ESample,EWord.current false,EWord.current true,EG,Clean2,Cleared,Win2,Sig2,
    G₂,LastErase,RW,RefClose,rfl,PadView,Pad,SourceTail.current false,FinalX,FinalS,FWord0,FWord1,FWord2,
    LeftFinalBank,K₃.layout.trans K₂.layout,K₃.stack.trans K₂.stack,K₃.depth.trans K₂.depth⟩

end ToomFlatRightSecondFixture
