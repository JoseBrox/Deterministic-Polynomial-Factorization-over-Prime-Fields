import FactorizationAlgebra.MountedToomFlatReadbackReturnBits
import FactorizationAlgebra.MountedToomFlatActiveNonleafPopBits
import FactorizationAlgebra.MountedToomFlatNonleafSuccessorBits
import FactorizationAlgebra.MountedToomFlatNonleafGrandchildrenBits
import FactorizationAlgebra.MountedToomFlatNonleafPrefixReturnBits
import FactorizationAlgebra.MountedToomFlatNonleafSibling18Bits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatChildPrepFixture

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

private def leftBank : ToomPoints 2 := flatLaterPointBank 10 2 xs 1 3
private def rightBank : ToomPoints 2 := flatLaterPointBank 10 2 ys 1 3
private def nodeRight : ToomRightHold Unit 2 :=
  let h := flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed
  ⟨h.workspace,⟨[],xs⟩,leftBank,h.products,h.finish⟩
private def nextBank (a : ToomRoleLayout 2) : ToomPhysicalPorts 2 :=
  flatFirstChildPhysical a nodeRight ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ rightBank fixed.parking

private def outsideOperands (x : ToomGlobalRole 2) : Prop :=
  (∀ i, x ≠ flatOperandRole layout i) ∧ (∀ i, x ≠ flatRightOperandRole layout i) ∧
  (∀ i, x ≠ flatFanRole layout (.left i)) ∧ (∀ i, x ≠ flatFanRole layout (.right i)) ∧
  x ≠ flatOperandDelayRole layout

private instance (x : ToomGlobalRole 2) : Decidable (outsideOperands x) := by
  unfold outsideOperands
  infer_instance

set_option maxHeartbeats 1800000 in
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
points advance to 1,3,5, then real cleanup restores the raw right word.
The first actual child receives old physical values 5 and 1 while
the original remaining words are saved to the real tagged frame.
On precisely that mounted child, true width/fan preparation and its
first operand copy run through the first charged signed issue. -/
theorem sameBankNestedPrepFrameReadyWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      FlatFreshChildPrepFrameAux issued.board h (()::marked) ruler ⟨[],List.replicate 36 false⟩ ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 := by
  intro i j₀ b h cx cy newRuler
  let j := flatSecondLimbIndex hk₂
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
  obtain ⟨rightWindow,rightDone,rightErase,Cop,Sig,G,Run,EL,EStack,EDepth,ELeftRaw,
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
  obtain ⟨laterClean,laterWindow,rightLaterOut,Clean2,_,Cleared,Win2,Sig2,Ref₂,K₂,Eval₂,X₂,Y₂,Z₂,D₂⟩ :=
    mountedToomFlatRightSecondSites rightErase EG ruler ys older marked RH fixed.parking
      (flatLaterPointBank 10 2 xs 1 3) ⟨[],xs⟩ EWord ERuler ESample EDelay ECanonical
  obtain ⟨lastErase,lastClean,ready,G₂,LastErase,RW,Finish,K₃,FinalX,FinalR,FinalS⟩ :=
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
  have ReadyL : ready.layout = layout := K₃.layout.trans LL₂
  have SavedSparse (x : ToomGlobalRole 2) (cond : outsideOperands x) : ready.bank x = out.bank x := by
    obtain ⟨AL,AR,PL,PR,DD⟩ := cond
    have Q1 : opOut.bank x = out.bank x :=
      (PP.other x (by rw [O]; exact AL)).trans (congrFun Same x)
    have Q2 : final.bank x = opOut.bank x := by
      have K0 : begin.layout = layout := OL.1.trans OutL
      exact (Keep.other x (by rw [K0]; exact PL) (by rw [K0]; exact DD) (by rw [K0]; exact AL 2)).trans
        (congrFun SameLoop x)
    have Q3 : issued.board.bank x = final.bank x := K x (by rw [EndLayout]; exact AL)
    have Q4 : endBoard.bank x = issued.board.bank x := F.other x (by rw [L]; exact PL)
      (by rw [L]; exact DD) (by rw [L]; exact AL 2)
    have Q5 : rightBoard.bank x = endBoard.bank x := K'.other x (by rw [EndL]; exact AL 0) (by rw [EndL]; exact AL 2)
    have Q6 : rightWindow.bank x = rightBoard.bank x := by
      have T := flatRightCopyPairPreserved ({rightBoard with phase := .copy}) 34 x (by
        change ∀ i, x ≠ flatRightOperandRole rightBoard.layout i
        rw [RL]; exact AR)
      rw [show execute flatRightCopyTick 34 {rightBoard with phase := .copy} = (rightWindow,[]) from Cop] at T
      exact T
    have RWL : rightWindow.layout = layout := by
      have H : ∀ n (s : FlatOperandBitState 2), (execute flatRightCopyTick n s).1.layout = s.layout := by
        intro n s
        induction n generalizing s with
        | zero => rfl
        | succ n ih => exact (ih (flatRightCopyTick s).1).trans rfl
      have T := H 34 {rightBoard with phase := .copy}
      rw [show execute flatRightCopyTick 34 {rightBoard with phase := .copy} = (rightWindow,[]) from Cop] at T
      exact T.trans RL
    have Q7 : rightDone.bank x = rightWindow.bank x := by
      obtain ⟨n,_,T⟩ := Sig
      have H := flatRightSitesPairPreserved (⟨.site ⟨0,by decide⟩,rightWindow⟩ : FlatLaterSites 2 ⟨0,hk⟩) n x
        (by change ∀ i, x ≠ flatFanRole rightWindow.layout (.right i); rw [RWL]; exact PR)
        (by change x ≠ flatOperandDelayRole rightWindow.layout; rw [RWL]; exact DD)
        (by change x ≠ flatRightOperandRole rightWindow.layout 2; rw [RWL]; exact AR 2)
      rw [T] at H
      exact H
    have Q8 : rightErase.bank x = rightDone.bank x := by
      have H := congrArg Prod.fst G
      change FlatRightFirstFence.eraseGather (j := (⟨0,hk⟩ : Fin 2))
        ⟨.gather,rightDone.layout,rightDone.bank,rightDone.stack,rightDone.depth⟩ = .eraseGather rightErase at H
      cases H
      rfl
    have Q9 : rightLaterOut.bank x = rightErase.bank x :=
      K₂.other x (by rw [LR]; exact AR) (by rw [LR]; exact PR) (by rw [LR]; exact DD)
    have Q10 : ready.bank x = rightLaterOut.bank x :=
      K₃.other x (by rw [LL₂]; exact AR 0) (by rw [LL₂]; exact AR 2)
    exact Q10.trans (Q9.trans (Q8.trans (Q7.trans (Q6.trans (Q5.trans (Q4.trans (Q3.trans (Q2.trans Q1))))))))
  have BlankBefore (x : ToomGlobalRole 2)
      (A : ∀ i, x ≠ flatRawWidthSelect layout i)
      (F : flatFanRoleDecode (layout.symm x) = none)
      (C : x ≠ flatOperandRole layout 1)
      (V0 : WordBitView (cut.bank x) ⟨[],[]⟩) : WordBitView (out.bank x) ⟨[],[]⟩ := by
    have E0 : left.layout=layout := LL
    have M1 : mid.bank x = left.bank x :=
      Lpres.other x (by rw [E0]; exact A 0) (by rw [E0]; exact A 2) (by rw [E0]; exact A 3)
    have E2 : start.layout=layout := Rt.trans E0
    have M2 : tail.bank x = start.bank x := TPreserve.other x (by rw [E2]; exact A)
    have M3 : out.bank x = fan.bank x := P.other x (by rw [LL']; exact C)
      (by rw [LL']; exact F)
    change WordBitView (out.bank x) _
    rw [M3,show fan.bank x = tail.bank x from rfl,M2,TS.2.1,M1,LB]
    exact V0
  have BlankAll (j : Fin (toomRoleLoanCount 2)) : WordBitView (cut.bank (layout (.inr j))) ⟨[],[]⟩ := by
    have H := W (layout (.inr j))
    simpa only [flatCutoffWords,routeToomPhysical,hold,Equiv.symm_apply_apply,Sum.elim_inr,toomRoleBlankLoans] using H
  have BL (j : Fin (toomRoleLoanCount 2)) (Q : outsideOperands (layout (.inr j)))
      (A : ∀ i, layout (.inr j) ≠ flatRawWidthSelect layout i)
      (F : flatFanRoleDecode (layout.symm (layout (.inr j))) = none) : WordBitView (ready.bank (ready.layout (.inr j))) ⟨[],[]⟩ := by
    rw [ReadyL,SavedSparse _ Q]
    exact BlankBefore _ A F (Q.1 1) (BlankAll j)
  have RV2 : WordBitView (ready.bank (ready.layout (.inl 2))) ⟨[],[]⟩ := by
    rw [ReadyL,SavedSparse _ (by decide)]
    apply BlankBefore _ (by decide) (by decide) (by decide)
    have H := W (layout (.inl 2))
    exact H
  have RV0 : WordBitView (ready.bank (ready.layout (.inl 0))) ⟨[],xs⟩ := by
    change WordBitView (ready.bank (flatOperandRole ready.layout 0)) _
    rw [K₃.layout,K₃.other _ (by rw [LL₂]; decide) (by rw [LL₂]; decide),K₂.layout]
    rw [K₂.other _ (by rw [LR]; decide) (by rw [LR]; decide) (by rw [LR]; decide),ELeftRaw]
    exact XL
  have RV1 : WordBitView (ready.bank (ready.layout (.inl 1))) ⟨[],ys⟩ := FinalX
  have Vleft (i : Fin (toomPointCount 2)) :
      WordBitView (ready.bank (flatFanRole ready.layout (.left i))) (leftBank i) := by
    rw [LeftFinalBank i,ELeft i]
    exact All i
  have Vright (i : Fin (toomPointCount 2)) :
      WordBitView (ready.bank (flatFanRole ready.layout (.right i))) (rightBank i) := RightFinalBank i
  have Vdelay : WordBitView (ready.bank (flatOperandDelayRole ready.layout)) ⟨[],[]⟩ := by
    rw [K₃.layout,K₃.other _ (by rw [LL₂]; decide) (by rw [LL₂]; decide)]
    exact D₂
  have Vfin (j : Fin (toomPointCount 2)) :
      WordBitView (ready.bank (flatFanRole ready.layout (.delay j)))
        ((flatFanPreparedState (k := 2) ruler).ports (.delay j)) := by
    have H := V.targets (.delay j)
    rw [FOutL] at H
    rw [ReadyL]
    have Q : outsideOperands (flatFanRole layout (.delay j)) := by fin_cases j <;> decide
    rw [SavedSparse _ Q]
    exact H
  have Vacc : WordBitView (ready.bank (flatFanRole ready.layout .accumulator))
      ((flatFanPreparedState (k := 2) ruler).ports .accumulator) := by
    have H := V.targets .accumulator
    rw [ReadyL,SavedSparse _ (by decide),← FOutL]
    exact H
  have Vextent : WordBitView (ready.bank (flatRawExtentRole ready.layout)) ⟨[],extent⟩ := by
    have H := (flatFanIngressRawViews P _ _ _ Tx Ty Te).2.2
    rw [ReadyL,SavedSparse _ (by decide),← FOutL]
    exact H
  have Whole (x : ToomGlobalRole 2) : WordBitView (ready.bank x) (nextBank ready.layout x) := by
    have E : x=ready.layout (ready.layout.symm x) := (ready.layout.apply_symm_apply x).symm
    rw [E]
    simp only [nextBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    cases j : ready.layout.symm x with
    | inl v =>
      fin_cases v <;> first | exact RV0 | exact RV1 | exact RV2
    | inr v =>
      fin_cases v
      · exact Vleft ⟨0,by decide⟩
      · exact Vleft ⟨1,by decide⟩
      · exact Vleft ⟨2,by decide⟩
      · exact Vright ⟨0,by decide⟩
      · exact Vright ⟨1,by decide⟩
      · exact Vright ⟨2,by decide⟩
      · exact BL ⟨6,by decide⟩ (by decide) (by decide) (by decide)
      · exact BL ⟨7,by decide⟩ (by decide) (by decide) (by decide)
      · exact BL ⟨8,by decide⟩ (by decide) (by decide) (by decide)
      · exact Vfin ⟨0,by decide⟩
      · exact Vfin ⟨1,by decide⟩
      · exact Vfin ⟨2,by decide⟩
      · exact FinalR
      · exact FinalS
      · exact Vdelay
      · exact Vacc
      · exact Vextent
      · exact BL ⟨17,by decide⟩ (by decide) (by decide) (by decide)
      · exact BL ⟨18,by decide⟩ (by decide) (by decide) (by decide)
      · exact BL ⟨19,by decide⟩ (by decide) (by decide) (by decide)
      · exact BL ⟨20,by decide⟩ (by decide) (by decide) (by decide)
  have Rewound (x : ToomGlobalRole 2) : (nextBank ready.layout x).past=[] := by
    have E : x=ready.layout (ready.layout.symm x) := (ready.layout.apply_symm_apply x).symm
    rw [E]
    simp only [nextBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    cases j : ready.layout.symm x with
    | inl v => fin_cases v <;> rfl
    | inr v => fin_cases v <;> rfl
  have RS : ready.stack = stack := K₃.stack.trans (K₂.stack.trans (EStack.trans
    (K'.stack.trans (F.stack.trans (ST.trans (Keep.stack.trans (OL.2.1.trans St)))))))
  have RU : ready.depth = depth := K₃.depth.trans (K₂.depth.trans (EDepth.trans
    (K'.depth.trans (F.depth.trans (DE.trans (Keep.depth.trans (OL.2.2.trans De)))))))
  obtain ⟨saved,childDepth,childTicks,child,_,Save,Saved,_,_,_,_,Cap,CRun,Phase,Views,ChildStack,More,Sel0,Sel1,
    ChildRight,ChildProduct,CRef⟩ := mountedToomFlatFirstChildBits hk ready older marked nodeRight fixed.parking
      ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ rightBank Whole (by rw [RS]; exact continuationBitMount_view _ _)
        (by rw [RU]; exact continuationBitMount_view _ _) Rewound
  have CLayout : child.layout = toomChildRoleLayout ready.layout i := by
    have H := (flatCutoffBitPreserved (T := toomRecursiveCutoff 2) true childTicks
      (flatCutoffBitStart (toomChildRoleLayout ready.layout i) saved.bank saved.stack childDepth)).layout
    rw [CRun] at H
    exact H
  have Lw : (nodeRight.leftOperands (flatOperandFirstPoint hk)).rest =
      true::false::true::List.replicate 15 false := congrArg WordHead.rest T0
  have Rw : rightBank i = ⟨[],true::List.replicate 17 false⟩ := Word0
  have X0 := Views (child.layout (.inl 0))
  have X1 := Views (child.layout (.inl 1))
  rw [CLayout] at X0 X1
  have X0' : WordBitView (child.bank (child.layout (.inl 0))) ⟨[],true::false::true::List.replicate 15 false⟩ := by
    rw [CLayout]
    have C := X0
    change WordBitView _ (flatCutoffWords (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ())
      ⟨[],(nodeRight.leftOperands (flatOperandFirstPoint hk)).rest⟩
      (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk) (.inl 0))) at C
    rw [flatFirstChildCutoffWord hk ready.layout (nextBank ready.layout) older (),ite_eq_left rfl,Lw] at C
    exact C
  have X1' : WordBitView (child.bank (child.layout (.inl 1))) ⟨[],true::List.replicate 17 false⟩ := by
    rw [CLayout]
    have C := X1
    change WordBitView _ (flatCutoffWords (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ())
      ⟨[],(nodeRight.leftOperands (flatOperandFirstPoint hk)).rest⟩
      (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk) (.inl 1))) at C
    rw [flatFirstChildCutoffWord hk ready.layout (nextBank ready.layout) older (),ite_eq_right (by decide : (1:Fin 3) ≠ 0)] at C
    have E := (flatFirstChildActualSelection hk ready.layout nodeRight ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ rightBank fixed.parking).2.2.2.1
    have E' : routeToomRaw (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk))
        (nextBank ready.layout) 1 = rightBank i := E
    rw [E',Rw] at C
    exact C
  have Bfalse : decide ((nodeRight.leftOperands (flatOperandFirstPoint hk)).rest.length ≤ toomRecursiveCutoff 2)=false := rfl
  change child.phase = .issued (decide ((nodeRight.leftOperands (flatOperandFirstPoint hk)).rest.length ≤ toomRecursiveCutoff 2)) at Phase
  rw [Bfalse] at Phase
  rw [Bfalse,Lw,ReadyL] at CRef
  rw [ReadyL] at Save CRun Sel0 Sel1
  have T : flatFirstChildFrameRefTicks hk layout (nextBank layout) = 569 := rfl
  have Charge := wordFrameBitReceipt_le (flatFirstChildFrameRefTicks hk layout (nextBank layout))
    (flatFirstChildFrame hk layout (nextBank layout) older)
  rw [T] at Charge
  have Phys : wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
      (flatFirstChildFrame hk layout (nextBank layout) older) + 7 + childTicks ≤ 1218 := by
    rw [T]
    have Q : childTicks ≤ 73 := Cap
    omega
  have Last0 : child.layout (.inl 0) = flatFanRole layout (.left i) := by rw [CLayout,ReadyL]; exact Sel0
  have Last1 : child.layout (.inl 1) = flatFanRole layout (.right i) := by rw [CLayout,ReadyL]; exact Sel1
  have ChildL : child.layout=b := CLayout.trans (by rw [ReadyL])
  have Fresh : h.bank.2 = toomRoleBlankLoans 2 := rfl
  have ChildR : h.right = ⟨[],cy⟩ := by
    have H : (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ()).right = rightBank i := ChildRight
    rw [ReadyL,Rw] at H
    exact H
  have ChildW (x : ToomGlobalRole 2) :
      WordBitView (child.bank x) (flatCutoffWords h ⟨[],cx⟩ x) := by
    have E := Views x
    change WordBitView (child.bank x) (flatCutoffWords
      (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ())
      ⟨[],(nodeRight.leftOperands (flatOperandFirstPoint hk)).rest⟩ x) at E
    rw [ReadyL,Lw] at E
    exact E
  have ChildS : ContinuationBitView (toomContinuationCodec 2) child.stack h.stack := by
    change ContinuationBitView (toomContinuationCodec 2) child.stack
      (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ()).stack at ChildStack
    rw [ReadyL] at ChildStack
    exact ChildStack
  obtain ⟨w,prepLeft,prepMid,prepTailIn,prepTail,n,prepFan,prepFanOut,prepWindowIn,prepWindowOut,prepIssue,
    Fit,Least,EnterPrep,SamePrep,LeftPrep,TailInPrep,TailSamePrep,TailCap,TailPrep,FanInPrep,FanSamePrep,FanPrep,
    WindowInPrep,WindowSamePrep,WindowPrep,IssuePrep,Act,DonePrep,ReadPrep,LayoutPrep,StackPrep,DepthPrep,
    OutPrep,RightPrep,SourcePrep,RulerPrep,SignedReady,RightZeros,Aux,RefPrep⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h (()::marked) cx cy child Phase ChildL Fresh ChildR ChildW ChildS More
  have W9 : w=9 := by
    change 18 ≤ 2*w at Fit
    change 2*w < 18+2 at Least
    omega
  subst w
  have RefBudget : (cx.length+1)+(cx.length+2*cy.length+3)+flatFanIngressReferenceBudget 2 9+(2*9+4)+1=422 := rfl
  rw [RefBudget] at RefPrep
  have FanBudget : flatFanIngressBitBudget 2 9 = 384 := rfl
  rw [FanBudget] at FanPrep
  have TailBudget : 2*(cx.length+2*cy.length+2)+1 = 113 := rfl
  rw [TailBudget] at TailCap
  have PL : prepIssue.board.layout=b := LayoutPrep.trans ChildL
  have RawOut : WordBitView (prepIssue.board.bank (b (.inl 2))) ⟨[],[]⟩ := by
    have X := ChildW (b (.inl 2))
    have Z : h.product=⟨[],[]⟩ := by
      have E : (flatFirstChildCutoffHold hk ready.layout (nextBank ready.layout) older ()).product = nodeRight.products i :=
        ChildProduct
      rw [ReadyL] at E
      exact E
    change WordBitView (child.bank (b (.inl 2)))
      (flatCutoffWords (flatFirstChildCutoffHold hk layout (nextBank layout) older ()) ⟨[],cx⟩ (b (.inl 2))) at X
    rw [flatFirstChildCutoffWord hk layout (nextBank layout) older (),ite_eq_right (by decide : (2:Fin 3) ≠ 0)] at X
    change WordBitView (child.bank (b (.inl 2))) h.product at X
    rw [Z] at X
    rw [ChildL] at OutPrep
    rw [OutPrep]
    exact X
  rw [ChildL] at OutPrep
  rw [PL] at RightPrep SourcePrep RulerPrep
  exact ⟨ready,saved,childDepth,childTicks,child,prepLeft,prepMid,prepTailIn,prepTail,n,prepFan,prepFanOut,
    prepWindowIn,prepWindowOut,prepIssue,Whole,Save,CRun,Phase,X0',X1',EnterPrep,SamePrep,LeftPrep,TailInPrep,
    TailSamePrep,TailCap,TailPrep,FanInPrep,FanSamePrep,FanPrep,WindowInPrep,WindowSamePrep,WindowPrep,IssuePrep,
    Act,DonePrep,rfl,ReadPrep,PL,StackPrep,DepthPrep,OutPrep,RawOut,RightPrep,SourcePrep,RulerPrep,SignedReady,RightZeros,Aux,by omega,RefPrep⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Original both-point authenticated fixture keeps its exact statement. -/
theorem sameBankNestedPrepBothReadyWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,Zeros,_,Cost,Ref⟩ := sameBankNestedPrepFrameReadyWidth19
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,Zeros,Cost,Ref⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Original prepared input fixture, with its exact previous statement. -/
theorem sameBankNestedPrepReadyWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,_,Cost,PrepRef⟩ := sameBankNestedPrepBothReadyWidth19
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,Cost,PrepRef⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- The original public kernel fixture has the same statement. -/
theorem sameBankNestedPrepWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    _,Cost,PrepRef⟩ := sameBankNestedPrepReadyWidth19
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Cost,PrepRef⟩


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Same saved parent and same real child; both child-left limbs land at its original right-copy entry. -/
theorem sameBankChildLeftBothWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (t : FlatFreshChildLeftTrace),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued t ∧
      flatFreshChildLeftPhysicalBudget 9 18=580 ∧ flatFreshChildLeftReferenceBudget 9 18=315 ∧
      t.rightCopy.layout=b ∧ t.rightCopy.stack=child.stack ∧ t.rightCopy.depth=child.depth ∧
      t.rightCopy.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (t.rightCopy.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      (∀ a, WordBitView (t.rightCopy.bank (flatFanRole b (.left a)))
        ⟨[],true::false::true::List.replicate 14 false⟩) := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Cost,PrepRef⟩ := sameBankNestedPrepBothReadyWidth19
  have Layout : issued.board.layout=h.layout := PL
  have X : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
      (flatOperandPreparedWindow ruler cx).product := by
    rw [PL]
    exact Source
  have Y : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],ruler⟩ := by
    rw [PL]
    exact Ruler
  obtain ⟨t,Receipt⟩ := mountedToomFlatFreshChildLeftBits h (()::marked) cx ruler
    ⟨[],List.replicate 36 false⟩ issued Ready Active Layout X Y (by decide)
  have FL : t.rightCopy.layout=b := Receipt.layout.trans PL
  have Keep (a : Fin 3) (A : a ≠ 0) : t.rightCopy.bank (b (.inl a))=issued.board.bank (b (.inl a)) := by
    apply Receipt.other
    · intro v
      rw [PL]
      intro E
      have K := b.injective E
      fin_cases v
      · exact A (Sum.inl.inj K)
      · cases K
      · cases K
    · intro v
      rw [PL]
      intro E
      have K := b.injective E
      cases K
    · rw [PL]
      intro E
      have K := b.injective E
      cases K
  have RightKept : WordBitView (t.rightCopy.bank (b (.inl 1))) ⟨[],cy⟩ := by
    rw [Keep 1 (by decide)]
    exact Right
  have Points (a : Fin (toomPointCount 2)) :
      WordBitView (t.rightCopy.bank (flatFanRole b (.left a)))
        ⟨[],true::false::true::List.replicate 14 false⟩ := by
    have H := Receipt.points a
    rw [FL] at H
    have Value : flatOperandPrefix ruler.length 2 cx 2 a.val = 5 := by fin_cases a <;> decide
    have E : flatLaterPointBank ruler.length 2 cx 1 (toomPointCount 2) a =
        ⟨[],true::false::true::List.replicate 14 false⟩ := by
      simp only [flatLaterPointBank,ite_eq_left a.isLt,Value]
      rfl
    rw [E] at H
    exact H
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Cost,PrepRef,Receipt,rfl,rfl,FL,Receipt.stack.trans PS,Receipt.depth.trans PD,
    (Keep 2 (by decide)).trans Output,RightKept,Points⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Original left endpoint fixture, with its exact previous statement. -/
theorem sameBankChildLeftWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (t : FlatFreshChildLeftTrace),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued t ∧
      flatFreshChildLeftPhysicalBudget 9 18=580 ∧ flatFreshChildLeftReferenceBudget 9 18=315 ∧
      t.rightCopy.layout=b ∧ t.rightCopy.stack=child.stack ∧ t.rightCopy.depth=child.depth ∧
      t.rightCopy.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (t.rightCopy.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      (∀ a, WordBitView (t.rightCopy.bank (flatFanRole b (.left a)))
        ⟨[],true::false::true::List.replicate 14 false⟩) := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,_,Cost,PrepRef,Receipt,PB,RB,FL,FS,FD,FO,FR,FP⟩ := sameBankChildLeftBothWidth19
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,Cost,PrepRef,Receipt,PB,RB,FL,FS,FD,FO,FR,FP⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Both real right windows run on the original child bank, reaching its own right-ready and no new dispatch. -/
theorem sameBankChildRightWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (t : FlatFreshChildLeftTrace) (u : FlatFreshChildRightTrace),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued t ∧
      flatFreshChildLeftPhysicalBudget 9 18=580 ∧ flatFreshChildLeftReferenceBudget 9 18=315 ∧
      t.rightCopy.layout=b ∧ t.rightCopy.stack=child.stack ∧ t.rightCopy.depth=child.depth ∧
      t.rightCopy.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (t.rightCopy.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      (∀ a, WordBitView (t.rightCopy.bank (flatFanRole b (.left a)))
        ⟨[],true::false::true::List.replicate 14 false⟩) ∧
      FlatFreshChildRightReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ t.rightCopy u ∧
      flatFreshChildRightPhysicalBudget 9 18=610 ∧ flatFreshChildRightReferenceBudget 9 18=335 ∧
      u.ready.layout=b ∧ u.ready.stack=child.stack ∧ u.ready.depth=child.depth ∧
      u.ready.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (u.firstErase.bank (flatRightOperandRole u.firstErase.layout 2))
        ⟨[],true::List.replicate 8 false⟩ ∧
      WordBitView (u.secondDone.bank (flatRightOperandRole u.secondDone.layout 2))
        ⟨[],List.replicate 9 false⟩ ∧
      (∀ a, WordBitView (u.ready.bank (flatFanRole b (.left a)))
        ⟨[],true::false::true::List.replicate 14 false⟩) ∧
      (∀ a, WordBitView (u.ready.bank (flatFanRole b (.right a)))
        ⟨[],true::List.replicate 16 false⟩) := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Cost,PrepRef,Receipt,PB,RB,FL,FS,FD,FO,FR,FP⟩ := sameBankChildLeftBothWidth19
  have Layout : issued.board.layout=h.layout := PL
  have Raw : WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],cy⟩ := by
    rw [PL]
    exact Right
  have RawRef : h.right=⟨[],cy⟩ := by
    have H := (flatFirstChildActualSelection hk layout nodeRight ⟨[],ys⟩ ⟨[],ToomFlatChildPrepFixture.ruler⟩
      ⟨[],[]⟩ ⟨[],[]⟩ rightBank fixed.parking).2.2.2.1
    change h.right=rightBank i at H
    have Value : flatOperandPrefix 10 2 ys 2 i.val = 1 := by decide
    have I : i.val < 3 := by decide
    rw [H]
    simp only [rightBank,flatLaterPointBank,ite_eq_left I]
    rw [Value]
    rfl
  obtain ⟨u,RR⟩ := mountedToomFlatFreshChildRightBits h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩
    issued t Receipt Layout RawRef Raw RightZeros (by decide)
  have UL : u.ready.layout=b := RR.layout.trans FL
  have UO : u.ready.bank (b (.inl 2))=t.rightCopy.bank (b (.inl 2)) := by
    apply RR.other
    · intro v
      rw [FL]
      intro E
      fin_cases v
      · have K := b.injective E
        exact (by decide : (2:Fin 3) ≠ 1) (Sum.inl.inj K)
      · have K := b.injective E
        cases K
      · have K := b.injective E
        cases K
    · intro v
      rw [FL]
      intro E
      have K := b.injective E
      cases K
    · rw [FL]
      intro E
      have K := b.injective E
      cases K
  have LPt (a : Fin (toomPointCount 2)) :
      WordBitView (u.ready.bank (flatFanRole b (.left a))) ⟨[],true::false::true::List.replicate 14 false⟩ := by
    have H := RR.leftPoints a
    rw [UL,FL] at H
    rw [H]
    exact FP a
  have RPt (a : Fin (toomPointCount 2)) :
      WordBitView (u.ready.bank (flatFanRole b (.right a))) ⟨[],true::List.replicate 16 false⟩ := by
    have H := RR.rightPoints a
    rw [UL] at H
    have Value : flatOperandPrefix ruler.length 2 cy 2 a.val = 1 := by fin_cases a <;> decide
    have E : flatLaterPointBank ruler.length 2 cy 1 (toomPointCount 2) a =
        ⟨[],true::List.replicate 16 false⟩ := by
      simp only [flatLaterPointBank,ite_eq_left a.isLt,Value]
      rfl
    rw [E] at H
    exact H
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,t,u,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Cost,PrepRef,Receipt,PB,RB,FL,FS,FD,FO,FR,FP,RR,rfl,rfl,UL,
    RR.stack.trans FS,RR.depth.trans FD,UO.trans FO,RR.firstSample,RR.secondSample,LPt,RPt⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Real contained base cutoff at width seventeen, with two successive archived parent frames. -/
theorem sameBankNestedBaseWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (lp : FlatFreshChildLeftTrace) (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      FlatFreshChildPrepFrameAux issued.board h (()::marked) ruler ⟨[],List.replicate 36 false⟩ ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued lp ∧
      FlatFreshChildRightReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ lp.rightCopy rp ∧
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ rp.ready t ∧
      rp.ready.layout=b ∧ t.out.layout=toomChildRoleLayout b i ∧
      flatFirstChildFrameRefTicks hk b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩)=537 ∧
      flatFreshChildNestedBasePhysicalBudget b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩) 17=1154 ∧
      t.cutoffTicks ≤ 73 ∧ t.out.phase = .issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],true::false::true::List.replicate 14 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],true::List.replicate 16 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      (∃ front, (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩).stack=front++older) ∧
      ContinuationBitView toomDepthBitCodec t.out.depth (()::()::marked) := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef⟩ := sameBankNestedPrepFrameReadyWidth19
  have Layout : issued.board.layout=h.layout := PL
  have Xu : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
      (flatOperandPreparedWindow ruler cx).product := by
    rw [PL]
    exact Source
  have Yu : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],ruler⟩ := by
    rw [PL]
    exact Ruler
  obtain ⟨lp,LR⟩ := mountedToomFlatFreshChildLeftBits h (()::marked) cx ruler
    ⟨[],List.replicate 36 false⟩ issued Ready Active Layout Xu Yu (by decide)
  have Raw : WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],cy⟩ := by
    rw [PL]
    exact Right
  have RawRef : h.right=⟨[],cy⟩ := by
    have H := (flatFirstChildActualSelection hk layout nodeRight ⟨[],ys⟩ ⟨[],ToomFlatChildPrepFixture.ruler⟩
      ⟨[],[]⟩ ⟨[],[]⟩ rightBank fixed.parking).2.2.2.1
    change h.right=rightBank i at H
    have Value : flatOperandPrefix 10 2 ys 2 i.val = 1 := by decide
    have I : i.val < 3 := by decide
    rw [H]
    simp only [rightBank,flatLaterPointBank,ite_eq_left I]
    rw [Value]
    rfl
  have Product : h.product=⟨[],[]⟩ := by
    have H := (flatFirstChildActualSelection hk layout nodeRight ⟨[],ys⟩ ⟨[],ToomFlatChildPrepFixture.ruler⟩
      ⟨[],[]⟩ ⟨[],[]⟩ rightBank fixed.parking).2.2.2.2
    exact H
  obtain ⟨rp,RR⟩ := mountedToomFlatFreshChildRightBits h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩
    issued lp LR Layout RawRef Raw RightZeros (by decide)
  obtain ⟨t,NR⟩ := mountedToomFlatNestedBaseBits h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩
    issued lp rp Aux LR RR Layout rfl (by rw [Product]) (by decide)
  have RL : rp.ready.layout=b := RR.layout.trans (LR.layout.trans PL)
  have NL : t.out.layout=toomChildRoleLayout b i := by rw [NR.layout,RL]; rfl
  have Stall : flatFirstChildFrameRefTicks hk b
      (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩)=537 := by decide
  have Cap : flatFreshChildNestedBasePhysicalBudget b
      (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩) 17=1154 := by
    unfold flatFreshChildNestedBasePhysicalBudget
    rw [Stall]
  obtain ⟨Lw,Rw,Pw⟩ := flatFreshChildNestedBasePorts NR
  have VX : flatOperandPrefix ruler.length 2 cx 2 i.val = 5 := by decide
  have VY : flatOperandPrefix ruler.length 2 cy 2 i.val = 1 := by decide
  have PtX : flatLaterPointBank ruler.length 2 cx 1 (toomPointCount 2) i =
      ⟨[],true::false::true::List.replicate 14 false⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i.isLt,VX]
    rfl
  have PtY : flatLaterPointBank ruler.length 2 cy 1 (toomPointCount 2) i =
      ⟨[],true::List.replicate 16 false⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i.isLt,VY]
    rfl
  change WordBitView _ (flatLaterPointBank ruler.length 2 cx 1 (toomPointCount 2) i) at Lw
  change WordBitView _ (flatLaterPointBank ruler.length 2 cy 1 (toomPointCount 2) i) at Rw
  rw [PtX] at Lw
  rw [PtY] at Rw
  have Old : ∃ front, (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩).stack=front++older := by
    have E := NR.older
    rw [RL] at E
    have H : h.stack=toomRoleImage layout i (nextBank layout) [] ++ older :=
      flatFreshChildNestedStackSuffix layout (nextBank layout) older
    rw [E,H,← List.append_assoc]
    exact ⟨_,rfl⟩
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,NR.cutoffCap,NR.base,Lw,Rw,Pw,Old,NR.depth⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Real contained base seed and one full signed row, with the original next-choose cursor. -/
theorem sameBankNestedBaseFirstRowWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (lp : FlatFreshChildLeftTrace) (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace)
      (row : FlatBaseFirstRowTrace),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      FlatFreshChildPrepFrameAux issued.board h (()::marked) ruler ⟨[],List.replicate 36 false⟩ ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued lp ∧
      FlatFreshChildRightReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ lp.rightCopy rp ∧
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ rp.ready t ∧
      rp.ready.layout=b ∧ t.out.layout=toomChildRoleLayout b i ∧
      flatFirstChildFrameRefTicks hk b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩)=537 ∧
      flatFreshChildNestedBasePhysicalBudget b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩) 17=1154 ∧
      t.cutoffTicks ≤ 73 ∧ t.out.phase = .issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],true::false::true::List.replicate 14 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],true::List.replicate 16 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      (∃ front, (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩).stack=front++older) ∧
      ContinuationBitView toomDepthBitCodec t.out.depth (()::()::marked) ∧
      FlatBaseFirstRowReceipt (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩)
        (()::()::marked) (true::false::true::List.replicate 14 false) (List.replicate 16 false) t.out row ∧
      flatBaseFirstRowPhysicalBudget 17 17=297 ∧ flatBaseFirstRowReferenceBudget 17 17=151 ∧
      WordBitView (flatBaseCell row.after 3) ⟨[],true::false::true::List.replicate 32 false⟩ ∧
      WordBitView (flatBaseCell row.after 1) ⟨[true],List.replicate 16 false⟩ ∧
      WordBitView (flatBaseCell row.after 5) ⟨[],[true]⟩ ∧
      WordBitView (flatBaseCell row.after 2) ⟨[],[]⟩ ∧
      row.after.stack=t.saved.stack ∧ row.after.depth=t.depth := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth⟩ :=
    sameBankNestedBaseWidth19
  let extent : WordHead := ⟨[],List.replicate 36 false⟩
  let hh := flatFreshChildNestedCutoff b h cx cy ruler extent
  let x := true::false::true::List.replicate 14 false
  let y := List.replicate 16 false
  have VX : flatOperandPrefix ruler.length 2 cx 2 i.val = 5 := by decide
  have VY : flatOperandPrefix ruler.length 2 cy 2 i.val = 1 := by decide
  have PtX : flatLaterPointBank ruler.length 2 cx 1 (toomPointCount 2) i = ⟨[],x⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i.isLt,VX]
    rfl
  have PtY : flatLaterPointBank ruler.length 2 cy 1 (toomPointCount 2) i = ⟨[],true::y⟩ := by
    simp only [flatLaterPointBank,ite_eq_left i.isLt,VY]
    rfl
  have W (j : ToomGlobalRole 2) : WordBitView (t.out.bank j) (flatCutoffWords hh ⟨[],x⟩ j) := by
    have H := NR.inputWords j
    rw [RL] at H
    change WordBitView _ (flatCutoffWords hh (flatLaterPointBank ruler.length 2 cx 1 (toomPointCount 2) i) j) at H
    rw [PtX] at H
    exact H
  have RightRef : hh.right=⟨[],true::y⟩ := by
    have H := NR.selectedRight
    rw [RL] at H
    change hh.right=flatLaterPointBank ruler.length 2 cy 1 (toomPointCount 2) i at H
    rw [PtY] at H
    exact H
  have OutRef : hh.product=⟨[],[]⟩ := by
    have H := NR.blankProduct
    rw [RL] at H
    exact H
  obtain ⟨row,Row⟩ := mountedToomFlatBaseFirstRowBits hh (()::()::marked) x y t.out
    Base NL W rfl RightRef OutRef
  have AV : WordBitView (flatBaseCell row.after 3) ⟨[],true::false::true::List.replicate 32 false⟩ := by
    have E := Row.accumulator
    have V : represented id x=5 := by decide
    rw [V] at E
    exact E
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,row,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth,Row,rfl,rfl,
    AV,Row.rightView,Row.delayView,Row.outputView,Row.keepStack.trans NR.sameStack,Row.keepDepth.trans NR.sameDepth⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- All sixteen actual occupied zeros run on the original role bank; the following blank starts copy. -/
theorem sameBankNestedBaseZeroRowsWidth19 :
    let i := flatOperandFirstPoint hk
    let j₀ : Fin 2 := ⟨0,hk⟩
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let ruler := List.replicate 9 false
    ∃ (ready : FlatOperandBitState 2)
      (saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2))
      (childDepth : Unit → ContinuationBitTape) (childTicks : Nat)
      (child : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left mid : FlatRawLeftBitState 2)
      (tailIn tail : FlatRawTailBitState 2) (m : Nat) (fan fanOut : FlatFanBitState 2)
      (windowIn windowOut : FlatOperandBitState 2) (issued : FlatLaterOperandIssue 2 j₀ i)
      (lp : FlatFreshChildLeftTrace) (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace)
      (row : FlatBaseFirstRowTrace) (out : FlatBaseBitBank),
      (∀ j, WordBitView (ready.bank j) (nextBank ready.layout j)) ∧
      execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
        (wordFrameBitReceipt (flatFirstChildFrameRefTicks hk layout (nextBank layout))
          (flatFirstChildFrame hk layout (nextBank layout) older))
        ⟨.main (flatFirstChildFrame hk layout (nextBank layout) older).phase,ready.bank,ready.stack⟩ = (saved,[]) ∧
      execute (flatCutoffBitTick true) childTicks (flatCutoffBitStart b saved.bank saved.stack childDepth) = (child,[]) ∧
      child.phase = .issued false ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],cx⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],cy⟩ ∧
      flatRawLeftEnter hk child = some left ∧ left.bank=child.bank ∧
      execute flatRawLeftBitTick 19 left = (mid,[]) ∧
      flatRawTailEnter mid = some tailIn ∧ tailIn.bank=mid.bank ∧
      m ≤ 113 ∧ execute (flatRawTailBitTick true) m tailIn = (tail,[]) ∧
      flatFanEnter tail = some fan ∧ fan.bank=tail.bank ∧
      execute flatFanIngressBitTick 384 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some windowIn ∧ windowIn.bank=fanOut.bank ∧
      execute flatOperandBitTick 32 windowIn = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board=windowOut ∧
      flatLaterOperandRate j₀ i=1 ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j₀ i)
        (List.replicate 17 false) [] (true::false::true::List.replicate 6 false)) ∧
      issued.board.layout=b ∧ issued.board.stack=child.stack ∧ issued.board.depth=child.depth ∧
      issued.board.bank (b (.inl 2))=child.bank (b (.inl 2)) ∧
      WordBitView (issued.board.bank (b (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (issued.board.bank (b (.inl 1))) ⟨[],cy⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 0)) ⟨(cx.take 9).reverse,cx.drop 9⟩ ∧
      WordBitView (issued.board.bank (flatOperandRole b 1)) ⟨[],ruler⟩ ∧
      FlatFreshChildSignedReady issued cx ruler ∧
      (∀ a, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right a)))
        ⟨[],List.replicate 17 false⟩) ∧
      FlatFreshChildPrepFrameAux issued.board h (()::marked) ruler ⟨[],List.replicate 36 false⟩ ∧
      19 + m + 384 + 32 + 1 ≤ 549 ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],cx⟩ false,()::marked⟩
        (flatFreshChildFirstIssuedRef hk h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩) [] 422 ∧
      FlatFreshChildLeftReceipt h (()::marked) cx ruler ⟨[],List.replicate 36 false⟩ issued lp ∧
      FlatFreshChildRightReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ lp.rightCopy rp ∧
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy ruler ⟨[],List.replicate 36 false⟩ rp.ready t ∧
      rp.ready.layout=b ∧ t.out.layout=toomChildRoleLayout b i ∧
      flatFirstChildFrameRefTicks hk b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩)=537 ∧
      flatFreshChildNestedBasePhysicalBudget b (flatFreshChildNestedBank b h cx cy ruler ⟨[],List.replicate 36 false⟩) 17=1154 ∧
      t.cutoffTicks ≤ 73 ∧ t.out.phase = .issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],true::false::true::List.replicate 14 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],true::List.replicate 16 false⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      (∃ front, (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩).stack=front++older) ∧
      ContinuationBitView toomDepthBitCodec t.out.depth (()::()::marked) ∧
      FlatBaseFirstRowReceipt (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩)
        (()::()::marked) (true::false::true::List.replicate 14 false) (List.replicate 16 false) t.out row ∧
      flatBaseFirstRowPhysicalBudget 17 17=297 ∧ flatBaseFirstRowReferenceBudget 17 17=151 ∧
      WordBitView (flatBaseCell row.after 3) ⟨[],true::false::true::List.replicate 32 false⟩ ∧
      WordBitView (flatBaseCell row.after 1) ⟨[true],List.replicate 16 false⟩ ∧
      WordBitView (flatBaseCell row.after 5) ⟨[],[true]⟩ ∧
      WordBitView (flatBaseCell row.after 2) ⟨[],[]⟩ ∧
      row.after.stack=t.saved.stack ∧ row.after.depth=t.depth ∧
      FlatBaseZeroRowsCopyReceipt (flatFreshChildNestedCutoff b h cx cy ruler ⟨[],List.replicate 36 false⟩)
        (()::()::marked) (true::false::true::List.replicate 14 false) 16 row.after out ∧
      flatBaseZeroRowsPhysicalBudget 17 16=2841 ∧ flatBaseZeroRowsReferenceBudget 17 16=1521 ∧
      WordBitView (flatBaseCell out 0) ⟨[],true::false::true::List.replicate 14 false⟩ ∧
      WordBitView (flatBaseCell out 1) ⟨List.replicate 16 false++[true],[]⟩ ∧
      WordBitView (flatBaseCell out 3) ⟨[],true::false::true::List.replicate 32 false⟩ ∧
      WordBitView (flatBaseCell out 4) ⟨[],List.replicate 34 true⟩ ∧
      WordBitView (flatBaseCell out 5) ⟨[],List.replicate 17 true⟩ ∧
      WordBitView (flatBaseCell out 2) ⟨[],[]⟩ ∧
      out.layout=t.out.layout ∧ out.stack=t.saved.stack ∧ out.depth=t.depth := by
  intro i j₀ b h cx cy ruler
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,row,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth,Row,B₁,R₁,
    AV,RY,DV,OV,RS,RD⟩ := sameBankNestedBaseFirstRowWidth19
  let extent : WordHead := ⟨[],List.replicate 36 false⟩
  let hh := flatFreshChildNestedCutoff b h cx cy ruler extent
  let x := true::false::true::List.replicate 14 false
  obtain ⟨out,Z⟩ := mountedToomFlatBaseZeroRowsCopy hh (()::()::marked) x 16 t.out row Row
  have AC : WordBitView (flatBaseCell out 3) ⟨[],true::false::true::List.replicate 32 false⟩ := by
    have H := Z.words.acc
    change WordBitView _ ⟨[],canonicalBits 35 (represented id x)⟩ at H
    have V : represented id x=5 := by decide
    rw [V] at H
    exact H
  exact ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,row,out,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth,Row,B₁,R₁,
    AV,RY,DV,OV,RS,RD,Z,rfl,rfl,Z.words.left,Z.words.right,AC,Z.words.ruler,Z.words.delay,Z.outputBlank,
    Z.keep.layout.trans Row.keepLayout,Z.keep.stack.trans RS,Z.keep.depth.trans RD⟩


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Actual selected nested operands 5 and 1 retain both archived frames.
The original blank physical product pair is written and rewound to 34
occupied digits representing 5. The program stops before the first erase. -/
theorem sameBankNestedBaseCopyWidth19 :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let hh := flatFreshChildNestedCutoff b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    ∃ (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace)
      (row : FlatBaseFirstRowTrace) (copy landed : FlatBaseBitBank),
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy rr extent rp.ready t ∧
      FlatBaseFirstRowReceipt hh (()::()::marked) x (List.replicate 16 false) t.out row ∧
      FlatBaseZeroRowsCopyReceipt hh (()::()::marked) x 16 row.after copy ∧
      FlatBaseCopyReceipt hh (()::()::marked) x 16 copy landed ∧
      execute flatBaseCopyBitTick 106 ⟨.copy,copy⟩=(⟨.wipe,landed⟩,[]) ∧
      flatBaseCopyPhysicalTicks 17 16=106 ∧ flatBaseCopyReferenceBudget 17 16=71 ∧
      WordBitView (copy.bank (copy.layout (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (landed.bank (landed.layout (.inl 2))) ⟨[],z⟩ ∧
      z.length=34 ∧ represented id z=5 ∧
      (flatBaseCell landed 2 false).right.take 2=[true,true] ∧
      (flatBaseCell landed 2 true).right.take 2=[false,true] ∧
      WordBitView (flatBaseCell landed 3) ⟨z.reverse,[false]⟩ ∧
      WordBitView (flatBaseCell landed 4) ⟨[],List.replicate 34 true⟩ ∧
      WordBitView (flatBaseCell landed 5) ⟨[],List.replicate 17 true⟩ ∧
      WordBitView (flatBaseCell landed 0) ⟨[],x⟩ ∧
      WordBitView (flatBaseCell landed 1) ⟨List.replicate 16 false++[true],[]⟩ ∧
      landed.layout=t.out.layout ∧ landed.stack=t.saved.stack ∧ landed.depth=t.depth ∧
      ContinuationBitView (toomContinuationCodec 2) landed.stack hh.stack ∧
      ContinuationBitView toomDepthBitCodec landed.depth (()::()::marked) := by
  intro i b h cx cy rr extent hh x z
  obtain ⟨ready,saved,d,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,row,copy,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth,Row,B₁,R₁,
    AV,RY,DV,OV,RS,RD,Z,B₂,R₂,XL,YL,AL,GL,DL,Blank,Layout,Stack,Dep⟩ := sameBankNestedBaseZeroRowsWidth19
  obtain ⟨o,W⟩ := mountedToomFlatBaseCopyWipe hh (()::()::marked) x 16 row.after copy Z
  have P : flatBaseCopyProduct x 16 = z := by decide
  have Out := W.product
  rw [P] at Out
  have Acc := W.accumulator
  rw [P] at Acc
  have M := mixedSnapshot _ _ Out
  have KeepStack : o.stack=t.saved.stack := W.keep.stack.trans Stack
  have KeepDepth : o.depth=t.depth := W.keep.depth.trans Dep
  have K := NR.stack
  dsimp only at K
  rw [RL] at K
  refine ⟨rp,t,row,copy,o,NR,Row,Z,W,W.physical,rfl,rfl,Blank,Out,rfl,by decide,
    M.2.2.1,M.2.2.2,Acc,W.ruler,W.delay,W.left,W.right,W.keep.layout.trans Layout,KeepStack,KeepDepth,?_,?_⟩
  · rw [KeepStack,← NR.sameStack]
    exact K
  · rw [KeepDepth,← NR.sameDepth]
    exact Depth


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
/-- Actual nested base exit on the width19→18→17 bank. Both frame
archives are still mounted, the product pair is unchanged, and the
original right operand and three work pairs are restored by real ticks. -/
theorem sameBankNestedBaseWipeWidth19 :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let hh := flatFreshChildNestedCutoff b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let y := true::List.replicate 16 false
    let z := true::false::true::List.replicate 31 false
    ∃ (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace)
      (row : FlatBaseFirstRowTrace) (copy landed : FlatBaseBitBank) (done : FlatBaseWipeSweep),
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy rr extent rp.ready t ∧
      FlatBaseFirstRowReceipt hh (()::()::marked) x (List.replicate 16 false) t.out row ∧
      FlatBaseZeroRowsCopyReceipt hh (()::()::marked) x 16 row.after copy ∧
      FlatBaseCopyReceipt hh (()::()::marked) x 16 copy landed ∧
      FlatBaseCompletedReceipt hh (()::()::marked) x 16 landed done ∧
      flatBaseWipeBudget 17 16=71 ∧
      flatBaseWipeSweepDone done=true ∧
      ChargedSegment flatBaseWipeBitTick (flatBaseWipeStart landed) ⟨.ready,done⟩ [] 71 ∧
      ChargedSegment (toomFlatTick hk) (flatBaseWipeReference hh (()::()::marked) x 16)
        (flatBaseReadyReference hh (()::()::marked) x 16) [] 71 ∧
      WordBitView (done.board.bank (done.board.layout (.inl 2))) ⟨[],z⟩ ∧
      flatBaseCell done.board 2=flatBaseCell landed 2 ∧ z.length=34 ∧ represented id z=5 ∧
      WordBitView (done.board.bank (done.board.layout (.inl 0))) ⟨[],x⟩ ∧
      WordBitView (done.board.bank (done.board.layout (.inl 1))) ⟨[],y⟩ ∧
      represented id y=1 ∧ (flatBaseCell done.board 1 false).current=true ∧
      WordBitView (flatBaseCell done.board 3) ⟨[],[]⟩ ∧
      WordBitView (flatBaseCell done.board 4) ⟨[],[]⟩ ∧
      WordBitView (flatBaseCell done.board 5) ⟨[],[]⟩ ∧
      done.board.layout=t.out.layout ∧ done.board.stack=t.saved.stack ∧ done.board.depth=t.depth ∧
      ContinuationBitView (toomContinuationCodec 2) done.board.stack hh.stack ∧
      ContinuationBitView toomDepthBitCodec done.board.depth (()::()::marked) := by
  intro i b h cx cy rr extent hh x y z
  obtain ⟨rp,t,row,copy,landed,NR,Row,Z,C,Ex,Cp,Cr,Blank,Product,Zlen,Zval,Occ,Data,Acc,Ruler,Delay,Left,Right,
    Layout,Stack,Dep,StackView,DepthView⟩ := sameBankNestedBaseCopyWidth19
  obtain ⟨done,W⟩ := mountedToomFlatBaseWipeExit hh (()::()::marked) x 16 copy landed C
  have P : flatBaseCopyProduct x 16=z := by decide
  have P₂ := W.product
  rw [P] at P₂
  have Y : WordBitView (flatBaseCell done.board 1) ⟨[],y⟩ := W.ports.right
  refine ⟨rp,t,row,copy,landed,done,NR,Row,Z,C,W,rfl,W.lanesReady,W.physical,W.reference,P₂,W.keep.cells 2 (Or.inr rfl),
    Zlen,Zval,W.left,Y,by decide,Y.current false,W.ports.acc,W.ports.ruler,W.ports.delay,
    W.keep.layout.trans Layout,W.keep.stack.trans Stack,W.keep.depth.trans Dep,?_,?_⟩
  · rw [W.keep.stack]
    exact StackView
  · rw [W.keep.depth]
    exact DepthView


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The selected width-17 result physically pops only its top frame,
restores the original width-18 parent and lands at sibling choice 1.
The older width-19 frame remains mounted. -/
theorem sameBankNestedBasePopWidth19 :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let hh := flatFreshChildNestedCutoff b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let y := true::List.replicate 16 false
    let z := true::false::true::List.replicate 31 false
    ∃ (rp : FlatFreshChildRightTrace) (t : FlatFreshChildNestedBaseTrace)
      (row : FlatBaseFirstRowTrace) (copy landed : FlatBaseBitBank) (done : FlatBaseWipeSweep)
      (d : Unit → ContinuationBitTape) (scanned : FlatBasePopFrame) (parent : FlatBaseBitBank),
      FlatFreshChildNestedBaseReceipt h (()::marked) cx cy rr extent rp.ready t ∧
      FlatBaseFirstRowReceipt hh (()::()::marked) x (List.replicate 16 false) t.out row ∧
      FlatBaseZeroRowsCopyReceipt hh (()::()::marked) x 16 row.after copy ∧
      FlatBaseCopyReceipt hh (()::()::marked) x 16 copy landed ∧
      FlatBaseCompletedReceipt hh (()::()::marked) x 16 landed done ∧
      FlatBasePopReceipt () (()::marked) b p h.stack x 16 done d scanned parent ∧
      flatBasePopFrameTicks b p=536 ∧ flatBasePopPhysicalBudget b p=1077 ∧
      flatBasePopReferenceBudget b p=540 ∧
      execute flatBaseResumeBitTick 2 (.readTag d scanned) =
        (.choose (nextStackSite i) parent,[]) ∧ (nextStackSite i).val=1 ∧
      parent.layout=b ∧
      WordBitView (parent.bank (b (toomRolePoint i 0))) ⟨[],x⟩ ∧
      WordBitView (parent.bank (b (toomRolePoint i 1))) ⟨[],y⟩ ∧
      WordBitView (parent.bank (b (toomRolePoint i 2))) ⟨[],z⟩ ∧
      parent.bank (b (toomRolePoint i 2))=done.board.bank (done.board.layout (.inl 2)) ∧
      z.length=34 ∧ represented id z=5 ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec parent.depth (()::marked) := by
  intro i b h cx cy rr extent p hh x y z
  obtain ⟨ready,saved,d₀,n,child,left,mid,tailIn,tail,m,fan,fanOut,winIn,winOut,issued,lp,rp,t,row,copy,
    Whole,Save,CRun,Phase,X0,X1,Enter,Same,LeftScan,TailIn,TailBank,TailCap,TailRun,FanIn,FanBank,FanRun,
    WindowIn,WindowBank,WindowRun,Issue,Active,Board,Rate,Sample,PL,PS,PD,Output,RawOut,Right,Source,Ruler,
    Ready,RightZeros,Aux,Cost,PrepRef,LR,RR,NR,RL,NL,Stall,Cap,Cut,Base,Lw,Rw,Pw,Old,Depth,Row,B₁,R₁,
    AV,RY,DV,OV,RS,RD,Z,B₂,R₂,XL,YL,AL,GL,DL,Blank,Layout,Stack,Dep⟩ := sameBankNestedBaseZeroRowsWidth19
  obtain ⟨landed,C⟩ := mountedToomFlatBaseCopyWipe hh (()::()::marked) x 16 row.after copy Z
  obtain ⟨done,W⟩ := mountedToomFlatBaseWipeExit hh (()::()::marked) x 16 copy landed C
  have Loan := flatBaseCompletedLoans hh (()::()::marked) x 16 t.out row copy landed done Row Z C W
    (flatBaseNestedInitialLoans h (()::marked) cx cy rr extent rp.ready t NR)
  have SL : done.board.layout=toomChildRoleLayout b i := W.keep.layout.trans (C.keep.layout.trans (Layout.trans NL))
  have DS : done.board.stack=t.out.stack := W.keep.stack.trans (C.keep.stack.trans (Stack.trans NR.sameStack.symm))
  have DD : done.board.depth=t.out.depth := W.keep.depth.trans (C.keep.depth.trans (Dep.trans NR.sameDepth.symm))
  have ST := NR.stack
  dsimp only at ST
  rw [RL] at ST
  have S : ContinuationBitView (toomContinuationCodec 2) done.board.stack hh.stack := by rw [DS]; exact ST
  have D : ContinuationBitView toomDepthBitCodec done.board.depth (()::()::marked) := by rw [DD]; exact Depth
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatBasePop () (()::marked) b p h.stack x 16 landed done W SL Loan S D
    (flatBaseNestedBankRewound b h cx cy rr extent rfl rfl)
  have T : flatBasePopFrameTicks b p=536 := by
    have H : flatBasePopFrameTicks b p+1=flatFirstChildFrameRefTicks hk b p := rfl
    rw [Stall] at H
    omega
  have Zval : flatBaseCopyProduct x 16=z := by decide
  refine ⟨rp,t,row,copy,landed,done,d,f,parent,NR,Row,Z,C,W,P,T,?_,?_,P.resume,rfl,P.layout,
    P.rawWords 0,P.rawWords 1,?_,P.rawSame 2,rfl,by decide,P.older,P.depth⟩
  · rw [flatBasePopPhysicalBudget,T]
  · rw [flatBasePopReferenceBudget,T]
  · have H := P.rawWords 2
    change WordBitView _ ⟨[],flatBaseCopyProduct x 16⟩ at H
    rw [Zval] at H
    exact H


private def fixtureIdentity : ToomRoleLayout 2 := Equiv.refl _

private theorem fixtureChildRelative (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) :
    toomChildRoleLayout a i = (toomChildRoleLayout fixtureIdentity i).trans a := by
  simp only [toomChildRoleLayout,compactToomRoleLayoutEq,fixtureIdentity,Equiv.trans_refl]

private theorem fixtureAfterPopNominal (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (xs : List Bool) (remaining : Nat) (r : ToomGlobalRole 2) :
    flatBaseAfterPopPorts a p xs remaining (a r) =
      flatBaseAfterPopPorts fixtureIdentity (fun j => p (a j)) xs remaining r := by
  let i := flatOperandFirstPoint (by decide : 0 < 2)
  change routeToomPhysical (toomChildRoleLayout a i) (flatBaseReturnedRaw xs remaining)
    (routeToomLoans (toomChildRoleLayout a i) p) (a r) =
    routeToomPhysical (toomChildRoleLayout fixtureIdentity i) (flatBaseReturnedRaw xs remaining)
      (routeToomLoans (toomChildRoleLayout fixtureIdentity i) (fun j => p (a j))) r
  rw [fixtureChildRelative a i]
  have Loan : routeToomLoans ((toomChildRoleLayout fixtureIdentity i).trans a) p =
      routeToomLoans (toomChildRoleLayout fixtureIdentity i) (fun j => p (a j)) := rfl
  simp only [routeToomPhysical,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Loan]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- Site one is selected by the real restored width-18 scheduler.
The width-17 inherited words are scanned, the physical site-zero
product is saved in its tagged frame and the older width-19 suffix
is still present. No site-one multiplication takes place. -/
theorem sameBankNestedSecondChildWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let hh := flatFreshChildNestedCutoff b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let y := true::List.replicate 16 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let bb := toomChildRoleLayout b j
    let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout b,j⟩
    ∃ (oldBase : FlatFreshChildNestedBaseTrace) (row : FlatBaseFirstRowTrace)
      (copy landed : FlatBaseBitBank) (done : FlatBaseWipeSweep)
      (d : Unit → ContinuationBitTape) (scanned : FlatBasePopFrame) (parent : FlatBaseBitBank)
      (t : FlatScheduledChildTrace) (above between : ToomRoleStack 2),
      FlatBaseFirstRowReceipt hh (()::()::marked) x (List.replicate 16 false) oldBase.out row ∧
      FlatBaseZeroRowsCopyReceipt hh (()::()::marked) x 16 row.after copy ∧
      FlatBaseCopyReceipt hh (()::()::marked) x 16 copy landed ∧
      FlatBaseCompletedReceipt hh (()::()::marked) x 16 landed done ∧
      FlatBasePopReceipt () (()::marked) b p h.stack x 16 done d scanned parent ∧
      FlatScheduledChildReceipt () (()::marked) b j q h.stack parent t ∧
      flatScheduledChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,b,parent.bank,parent.stack,parent.depth⟩) ∧
      flatScheduledChildChooseRef () (()::marked) b j q h.stack =
        flatBaseParentNextRef () (()::marked) b p h.stack x 16 ∧
      flatScheduledChildFrameTicks b j q=605 ∧ flatScheduledChildPhysicalBudget b j q=1288 ∧
      flatScheduledChildReferenceBudget b j q=647 ∧
      t.out.phase=.issued true ∧ t.out.layout=bb ∧
      WordBitView (t.out.bank (bb (.inl 0))) ⟨[],x⟩ ∧
      WordBitView (t.out.bank (bb (.inl 1))) ⟨[],y⟩ ∧
      WordBitView (t.out.bank (bb (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (parent.bank (b (toomRolePoint i 2))) ⟨[],z⟩ ∧ z.length=34 ∧ represented id z=5 ∧
      ContinuationBitView (toomContinuationCodec 2) t.out.stack
        (above++z.map WordFrameCell.data++(WordFrameCell.port::between++WordFrameCell.frame tag::h.stack)) ∧
      ContinuationBitView toomDepthBitCodec t.out.depth (()::()::marked) := by
  intro i j b h cx cy rr extent p hh x y z q bb tag
  obtain ⟨rp,oldBase,row,copy,landed,done,d,scanned,parent,NR,Row,Z,C,W,Pop,N,Cp,Cr,Resume,Site,B,XL,YL,OldProduct,
    OldSame,Len,Val,Outer,ParentDepth⟩ := sameBankNestedBasePopWidth19
  clear rp NR N Cp Cr Resume Site B XL YL OldSame Outer ParentDepth
  obtain ⟨t,T,Select,Ref⟩ := mountedToomFlatBaseNextSibling () (()::marked) b p h.stack x 16
    done d scanned parent Pop (flatBaseNestedBankRewound b h cx cy rr extent rfl rfl)
  obtain ⟨above,between,Archive⟩ := flatSiblingPriorProductArchived b p h.stack x 16
  have P₀ : flatBaseCopyProduct x 16=z := by decide
  rw [P₀] at Archive
  let pNom := flatFreshChildNestedBank fixtureIdentity h cx cy rr extent
  let qNom := flatBaseAfterPopPorts fixtureIdentity pNom x 16
  let bbNom := toomChildRoleLayout fixtureIdentity j
  have PN : (fun r => p (b r)) = pNom := by
    funext r
    simp only [p,pNom,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply,fixtureIdentity,
      Equiv.refl_symm,Equiv.refl_apply]
  have Q (r : ToomGlobalRole 2) : q (b r)=qNom r := by
    change flatBaseAfterPopPorts b p x 16 (b r)=flatBaseAfterPopPorts fixtureIdentity pNom x 16 r
    rw [fixtureAfterPopNominal,PN]
  have RL (rail : Fin 3) : routeToomRaw bb q rail = routeToomRaw bbNom qNom rail := by
    change q (toomChildRoleLayout b j (.inl rail))=qNom (bbNom (.inl rail))
    rw [fixtureChildRelative b j,Equiv.trans_apply,Q]
  have R0 : (routeToomRaw bbNom qNom 0).rest=x := by decide
  have W₀ : flatScheduledChildSource b j q=x := by
    change (routeToomRaw bb q 0).rest=x
    rw [RL 0]
    exact R0
  have WordsNominal : toomFrameBitWords bb q = toomFrameBitWords bbNom qNom := by
    funext k
    unfold toomFrameBitWords
    split
    · rename_i H
      change (q (toomChildRoleLayout b j (.inr ⟨k,H⟩))).rest=(qNom (bbNom (.inr ⟨k,H⟩))).rest
      rw [fixtureChildRelative b j,Equiv.trans_apply,Q]
    · rfl
  have FN : 2*wordFramePayload (toomFrameBitWords bbNom qNom) (toomRoleLoanCount 2)+
      3*toomRoleLoanCount 2+2=605 := by decide
  have F : flatScheduledChildFrameTicks b j q=605 := by
    change 2*wordFramePayload (toomFrameBitWords bb q) (toomRoleLoanCount 2)+3*toomRoleLoanCount 2+2=605
    rw [WordsNominal]
    exact FN
  have Y : routeToomRaw bb q 1=⟨[],y⟩ := by
    rw [RL 1]
    have A : (routeToomRaw bbNom qNom 1).past=[] := rfl
    have B : (routeToomRaw bbNom qNom 1).rest=y := by decide
    cases C : routeToomRaw bbNom qNom 1 with
    | mk wp wr =>
      rw [C] at A B
      change wp=[] at A
      change wr=y at B
      rw [A,B]
  have B₂ : routeToomRaw bb q 2=⟨[],[]⟩ := by
    rw [RL 2]
    rfl
  have V (rail : Fin 3) : WordBitView (t.out.bank (bb (.inl rail)))
      (if rail=0 then ⟨[],x⟩ else routeToomRaw bb q rail) := by
    have H := T.words (bb (.inl rail))
    change WordBitView _ (flatCutoffWords (flatScheduledChildHold () b j q h.stack)
      ⟨[],flatScheduledChildSource b j q⟩ (toomChildRoleLayout b j (.inl rail))) at H
    rw [W₀,flatScheduledChildRawWord () b j q h.stack x rail] at H
    exact H
  have Stack := T.stack
  rw [Archive] at Stack
  refine ⟨oldBase,row,copy,landed,done,d,scanned,parent,t,above,between,Row,Z,C,W,Pop,T,Select,Ref,F,?_,?_,?_,
    T.layout,?_,?_,?_,OldProduct,Len,Val,Stack,T.depthView⟩
  · rw [flatScheduledChildPhysicalBudget,F,W₀]
    rfl
  · rw [flatScheduledChildReferenceBudget,F,W₀]
    rfl
  · have H := T.cutoffPhase
    change t.out.phase=.issued (decide ((flatScheduledChildSource b j q).length ≤ toomRecursiveCutoff 2)) at H
    rw [W₀] at H
    exact H
  · exact V 0
  · have H := V 1
    rw [ite_eq_right (by decide : (1 : Fin 3)≠0),Y] at H
    exact H
  · have H := V 2
    rw [ite_eq_right (by decide : (2 : Fin 3)≠0),B₂] at H
    exact H


private theorem fixtureReplayedPortsRewound (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (x : List Bool) (remaining : Nat) (R : ∀ u, (p u).past=[]) :
    ∀ u, (flatBaseAfterPopPorts a p x remaining u).past=[] := by
  let b₀ := toomChildRoleLayout a (flatOperandFirstPoint (by decide : 0 < 2))
  intro u
  change (routeToomPhysical b₀ (flatBaseReturnedRaw x remaining) (routeToomLoans b₀ p) u).past=[]
  rw [routeToomPhysical]
  cases b₀.symm u with
  | inl v => fin_cases v <;> rfl
  | inr v => exact R (b₀ (.inr v))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- Site one multiplies its inherited 17-bit 5 and 1, restores the
saved site-zero product and returns to the width-18 site-2 choice.
The outer width-19 frame remains mounted. -/
theorem sameBankNestedSecondChildReturnWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout b,j⟩
    ∃ (before : FlatBaseBitBank) (child : FlatScheduledChildTrace) (t : FlatScheduledBaseTrace)
      (above between : ToomRoleStack 2),
      FlatScheduledChildReceipt () (()::marked) b j q h.stack before child ∧
      ContinuationBitView (toomContinuationCodec 2) child.out.stack
        (above++z.map WordFrameCell.data++(WordFrameCell.port::between++WordFrameCell.frame tag::h.stack)) ∧
      FlatScheduledBaseCycleReceipt () (()::marked) b j q h.stack x 16 child t ∧
      flatScheduledBasePopTicks b j q=604 ∧
      flatScheduledBaseCyclePhysicalBudget b j q 17 16=4528 ∧
      flatScheduledBaseCycleReferenceBudget b j q 17 16=2422 ∧
      execute flatBaseResumeBitTick 2 (.readTag t.depth t.scanner) =
        (.choose (nextStackSite j) t.parent,[]) ∧ (nextStackSite j).val=2 ∧
      t.parent.layout=b ∧
      WordBitView (t.parent.bank (b (toomRolePoint i 2))) ⟨[],z⟩ ∧
      WordBitView (t.parent.bank (b (toomRolePoint j 2))) ⟨[],z⟩ ∧
      t.parent.bank (b (toomRolePoint j 2))=t.done.board.bank (t.done.board.layout (.inl 2)) ∧
      z.length=34 ∧ represented id z=5 ∧
      ContinuationBitView (toomContinuationCodec 2) t.parent.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec t.parent.depth (()::marked) := by
  intro i j b h cx cy rr extent p x z q tag
  obtain ⟨oldBase,row,copy,landed,done,d,scanned,parent,child,above,between,
    AR,ZR,CR,WR,Pop,C,Select,Ref,FN,PF,FR,Base,Layout,XL,YL,PL,Old,Len,Val,Archive,D⟩ :=
    sameBankNestedSecondChildWidth19
  clear AR ZR CR WR Pop Select Ref PF FR Old D oldBase row copy landed done d scanned
  have OriginalPorts : ∀ u, (p u).past=[] := flatBaseNestedBankRewound b h cx cy rr extent rfl rfl
  have R : ∀ u, (q u).past=[] := fixtureReplayedPortsRewound b p x 16 OriginalPorts
  have Lay : child.out.layout=toomChildRoleLayout b j := Layout
  have X : WordBitView (child.out.bank (child.out.layout (.inl 0))) ⟨[],x⟩ :=
    (congrArg (fun k : ToomRoleLayout 2 => WordBitView (child.out.bank (k (.inl 0))) ⟨[],x⟩) Lay).mpr XL
  have Y : WordBitView (child.out.bank (child.out.layout (.inl 1))) ⟨[],flatBaseWipeRight 16⟩ :=
    (congrArg (fun k : ToomRoleLayout 2 => WordBitView (child.out.bank (k (.inl 1))) ⟨[],flatBaseWipeRight 16⟩) Lay).mpr YL
  have P : WordBitView (child.out.bank (child.out.layout (.inl 2))) ⟨[],[]⟩ :=
    (congrArg (fun k : ToomRoleLayout 2 => WordBitView (child.out.bank (k (.inl 2))) ⟨[],[]⟩) Lay).mpr PL
  obtain ⟨t,T⟩ := mountedToomFlatScheduledBaseCycle () (()::marked) b j q h.stack parent child C x 16 Base X Y P R
  have M : flatScheduledBasePopTicks b j q=604 := by
    have H : flatScheduledBasePopTicks b j q+1=flatScheduledChildFrameTicks b j q := rfl
    rw [FN] at H
    omega
  have No (rail : Fin 3) : b (toomRolePoint i 2) ≠ b (toomRolePoint j rail) := by
    intro E
    have H := congrArg Fin.val (Sum.inr.inj (b.injective E))
    change i.val+2*3=j.val+rail.val*3 at H
    have I : i.val=0 := rfl
    have J : j.val=1 := rfl
    omega
  have Product : flatBaseCopyProduct x 16=z := by decide
  have FirstProduct : q (b (toomRolePoint i 2))=⟨[],z⟩ := by
    have H := toomRoleReattached b p i (flatBaseReturnedRaw x 16) 2
    change q (b (toomRolePoint i 2))=⟨[],flatBaseCopyProduct x 16⟩ at H
    rw [Product] at H
    exact H
  have P₀ := flatScheduledBaseReturnInactive T.pop (b (toomRolePoint i 2)) No
  rw [FirstProduct] at P₀
  have P₁ := T.pop.rawWords 2
  change WordBitView _ ⟨[],flatBaseCopyProduct x 16⟩ at P₁
  rw [Product] at P₁
  refine ⟨parent,child,t,above,between,C,Archive,T,M,?_,?_,T.pop.resume,rfl,T.pop.layout,P₀,P₁,
    T.pop.rawSame 2,Len,Val,T.pop.older,T.pop.depth⟩
  · rw [flatScheduledBaseCyclePhysicalBudget,flatScheduledBasePopPhysicalBudget,M]
    rfl
  · rw [flatScheduledBaseCycleReferenceBudget,flatScheduledBasePopReferenceBudget,M]
    rfl


private def fixtureLastSite : Fin (toomPointCount 2) := ⟨2,by decide⟩
private def fixtureFinalRaw (rail : Fin 3) : WordHead :=
  match rail.val with
  | 0 => ⟨[],true::false::true::List.replicate 14 false⟩
  | 1 => ⟨[],true::List.replicate 16 false⟩
  | _ => ⟨[],[]⟩

private theorem fixtureHeadIdentity (a b : WordHead) (P : a.past=b.past) (R : a.rest=b.rest) : a=b := by
  cases a
  cases b
  cases P
  cases R
  rfl

private theorem fixtureSiteSeparate (a : ToomRoleLayout 2) (i j : Fin (toomPointCount 2))
    (N : i.val ≠ j.val) (r s : Fin 3) :
    a (toomRolePoint i r) ≠ a (toomRolePoint j s) := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val+r.val*3=j.val+s.val*3 at H
  have I : i.val < 3 := i.isLt
  have J : j.val < 3 := j.isLt
  omega

private theorem fixtureInterpolationSideSeparate (a : ToomRoleLayout 2)
    (j : Fin (toomPointCount 2)) (rail : Fin 3) (side : Fin (toomRoleLoanCount 2)) (H : 9 ≤ side.val) :
    a (.inr side) ≠ a (toomRolePoint j rail) := by
  intro E
  have K := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change side.val=j.val+rail.val*3 at K
  have J : j.val<3 := j.isLt
  have R := rail.isLt
  omega

private theorem fixtureLastNominalProducts (h : ToomCutoffHold Unit 2) (rail : Fin 3) :
    flatFreshChildNestedBank fixtureIdentity h
      (true::false::true::List.replicate 15 false) (true::List.replicate 17 false)
      (List.replicate 9 false) ⟨[],List.replicate 36 false⟩ (toomRolePoint fixtureLastSite rail)=
      fixtureFinalRaw rail := by
  fin_cases rail <;> apply fixtureHeadIdentity <;> rfl

private theorem fixtureScheduledRawPhysical {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (s : FlatBaseBitBank) (t : FlatScheduledChildTrace) (C : FlatScheduledChildReceipt bank marks a i p z s t)
    (rail : Fin 3) (L : flatScheduledChildSource a i p=(routeToomRaw (toomChildRoleLayout a i) p 0).rest)
    (R : (routeToomRaw (toomChildRoleLayout a i) p 0).past=[]) :
    WordBitView (t.out.bank (t.out.layout (.inl rail))) (routeToomRaw (toomChildRoleLayout a i) p rail) := by
  let b := toomChildRoleLayout a i
  rw [C.layout]
  have H := C.words (b (.inl rail))
  change WordBitView _ (flatCutoffWords (flatScheduledChildHold bank a i p z)
    ⟨[],flatScheduledChildSource a i p⟩ (toomChildRoleLayout a i (.inl rail))) at H
  rw [flatScheduledChildRawWord] at H
  by_cases K : rail=0
  · subst rail
    rw [ite_eq_left (rfl : (0 : Fin 3)=0)] at H
    have E : routeToomRaw (toomChildRoleLayout a i) p 0=⟨[],flatScheduledChildSource a i p⟩ :=
      fixtureHeadIdentity _ _ R L.symm
    rw [← E] at H
    exact H
  · rw [ite_eq_right K] at H
    exact H

private theorem fixtureMovedSignedSample {c : Int} (ac tail : List Bool)
    (s : SignedBitState c) (v : SignedContributionState c)
    (E : v=⟨.scan (fixedCarryZero c),⟨[],false::ac⟩,⟨[],[]⟩,⟨[],true::tail⟩⟩)
    (W : SignedBitView s (fixedContributionTick v).1) :
    WordBitView s.ports.sample ⟨[true],tail⟩ := by
  subst v
  exact W.sample

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The actual width-18 parent completes site two and leaves the
retained width-19 frame in place. Its original mounted interpolation
then physically reads the first bit of the saved site-zero product. -/
theorem sameBankNestedInterpolationFirstColumnWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (before : FlatScheduledChildTrace) (previous : FlatScheduledBaseTrace)
      (last : FlatScheduledChildTrace) (finished : FlatScheduledBaseTrace) (m : Nat) (o : FlatInterpolationFirstBits),
      FlatScheduledBaseCycleReceipt () (()::marked) b j q h.stack x 16 before previous ∧
      FlatScheduledChildReceipt () (()::marked) b k q₂ h.stack previous.parent last ∧
      FlatScheduledBaseCycleReceipt () (()::marked) b k q₂ h.stack x 16 last finished ∧
      flatScheduledChildChooseRef () (()::marked) b k q₂ h.stack =
        flatScheduledBaseNextRef () (()::marked) b j q h.stack x 16 ∧
      FlatInterpolationEntryReceipt () (()::marked) b q₃ h.stack finished.parent m o ∧
      flatScheduledBaseNextRef () (()::marked) b k q₂ h.stack x 16 =
        flatInterpolationTerminalRef () (()::marked) b q₃ h.stack ∧
      WordBitView (finished.parent.bank (b (toomRolePoint i 2))) ⟨[],z⟩ ∧
      WordBitView (o.board.bank (b (toomRolePoint j 2))) ⟨[],z⟩ ∧
      WordBitView (o.board.bank (b (toomRolePoint k 2))) ⟨[],z⟩ ∧
      WordBitView (flatInterpolationFirstRead o).ports.sample ⟨[true],z.tail⟩ ∧
      o.board.layout=b ∧
      ContinuationBitView (toomContinuationCodec 2) o.board.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec o.board.depth (()::marked) := by
  intro i j k b h cx cy rr extent p x z q q₂ q₃
  obtain ⟨origin,before,previous,above,between,S,Arc,T,PopN,PC,RC,Res,J,Layout,P₀,P₁,Same,Len,Val,Outer,Depth⟩ :=
    sameBankNestedSecondChildReturnWidth19
  clear S Arc PopN PC RC Res J Layout Same Len Val Outer Depth
  have R₀ : ∀ u, (p u).past=[] := flatBaseNestedBankRewound b h cx cy rr extent rfl rfl
  have R₁ : ∀ u, (q u).past=[] := fixtureReplayedPortsRewound b p x 16 R₀
  have R₂ : ∀ u, (q₂ u).past=[] := flatInterpolationReturnPortsRewound b j q x 16 R₁
  obtain ⟨last,C⟩ := mountedToomFlatScheduledChild () (()::marked) b k q₂ h.stack previous.parent
    T.pop.layout T.pop.restored T.pop.older T.pop.depth R₂
  let b₂ := toomChildRoleLayout b k
  let rwds := flatBaseReturnedRaw x 16
  have Raw (rail : Fin 3) : routeToomRaw b₂ q₂ rail=fixtureFinalRaw rail := by
    let u := b (toomRolePoint k rail)
    have N₁ := toomRoleInactiveUnchanged b j q rwds u (fixtureSiteSeparate b k j (by decide) rail)
    have N₀ := toomRoleInactiveUnchanged b i p rwds u (fixtureSiteSeparate b k i (by decide) rail)
    change q₂ u=q u at N₁
    change q u=p u at N₀
    rw [show routeToomRaw b₂ q₂ rail=q₂ u from routeToomActualSite b q₂ k rail,N₁,N₀]
    have Nom : p u=flatFreshChildNestedBank fixtureIdentity h cx cy rr extent (toomRolePoint k rail) := by
      simp only [p,u,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply,
        fixtureIdentity,Equiv.refl_symm,Equiv.refl_apply]
    rw [Nom]
    exact fixtureLastNominalProducts h rail
  have W₀ : flatScheduledChildSource b k q₂=x := congrArg WordHead.rest (Raw 0)
  have L : last.out.phase=.issued true := by
    have H := C.cutoffPhase
    change last.out.phase=.issued (decide ((flatScheduledChildSource b k q₂).length ≤ toomRecursiveCutoff 2)) at H
    rw [W₀] at H
    exact H
  have B (rail : Fin 3) : WordBitView (last.out.bank (last.out.layout (.inl rail))) (fixtureFinalRaw rail) := by
    have H := fixtureScheduledRawPhysical () (()::marked) b k q₂ h.stack previous.parent last C rail rfl
      (R₂ (b₂ (.inl 0)))
    rw [Raw rail] at H
    exact H
  obtain ⟨finished,F⟩ := mountedToomFlatScheduledBaseCycle () (()::marked) b k q₂ h.stack previous.parent
    last C x 16 L (B 0) (B 1) (B 2) R₂
  obtain ⟨m,o,I,Enter,Handoff,Older,DepthView⟩ := mountedToomFlatAfterLastChildInterpolation F.pop (by decide)
  have Product : flatBaseCopyProduct x 16=z := by decide
  have Word0 : q₃ (b (toomRolePoint i 2))=⟨[],z⟩ := by
    let u := b (toomRolePoint i 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b i k (by decide) 2)
    have B := toomRoleInactiveUnchanged b j q rwds u (fixtureSiteSeparate b i j (by decide) 2)
    have D := toomRoleReattached b p i rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=q u at B
    change q u=⟨[],flatBaseCopyProduct x 16⟩ at D
    exact A.trans (B.trans (D.trans (congrArg (WordHead.mk []) Product)))
  have P₀' : WordBitView (finished.parent.bank (b (toomRolePoint i 2))) ⟨[],z⟩ :=
    (congrArg (WordBitView (finished.parent.bank (b (toomRolePoint i 2)))) Word0).mp
      (F.pop.restored (b (toomRolePoint i 2)))
  have P₁' : WordBitView (finished.parent.bank (b (toomRolePoint j 2))) ⟨[],z⟩ := by
    let u := b (toomRolePoint j 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) 2)
    have D := toomRoleReattached b q j rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=⟨[],flatBaseCopyProduct x 16⟩ at D
    have H := F.pop.restored u
    change WordBitView (finished.parent.bank u) (q₃ u) at H
    rw [A,D,Product] at H
    exact H
  have P₂' : WordBitView (finished.parent.bank (b (toomRolePoint k 2))) ⟨[],z⟩ := by
    have H := F.pop.rawWords 2
    change WordBitView _ ⟨[],flatBaseCopyProduct x 16⟩ at H
    rw [Product] at H
    exact H
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  let aWidth := flatFanIngressAnchor 2 rr.length
  have RA : (flatInterpolationFirstRef b q₃).accumulator = ⟨[],false::List.replicate (aWidth-1) false⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).1
    change _ = q₃ (b (.inr ⟨15,by decide⟩)) at H
    rw [H,Side ⟨15,by decide⟩ (by decide)]
    change p (b (.inr ⟨15,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RD : (flatInterpolationFirstRef b q₃).delay=⟨[],[]⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.1
    change _ = q₃ (b (.inr ⟨9,by decide⟩)) at H
    rw [H,Side ⟨9,by decide⟩ (by decide)]
    change p (b (.inr ⟨9,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RS : (flatInterpolationFirstRef b q₃).sample=⟨[],z⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.2
    change _ = q₃ (b (toomRolePoint i 2)) at H
    exact H.trans Word0
  have Rf : flatInterpolationFirstRef b q₃ =
      ⟨.scan (fixedCarryZero flatInterpolationFirstWeight),
        ⟨[],false::List.replicate (aWidth-1) false⟩,⟨[],[]⟩,⟨[],z⟩⟩ := by
    cases C : flatInterpolationFirstRef b q₃ with
    | mk phase acc delay sample =>
      have P : phase=.scan (fixedCarryZero flatInterpolationFirstWeight) :=
        (congrArg SignedContributionState.phase C).symm
      rw [C] at RA RD RS
      change acc=_ at RA
      change delay=_ at RD
      change sample=_ at RS
      rw [P,RA,RD,RS]
  have March : WordBitView (flatInterpolationFirstRead o).ports.sample ⟨[true],z.tail⟩ :=
    fixtureMovedSignedSample (List.replicate (aWidth-1) false) z.tail
      (flatInterpolationFirstRead o) (flatInterpolationFirstRef b q₃) Rf I.firstView
  have KeepSample (v : Fin (toomPointCount 2)) (D : v.val ≠ 0) :
      o.board.bank (b (toomRolePoint v 2))=finished.parent.bank (b (toomRolePoint v 2)) := by
    apply I.keep.other
    · rw [F.pop.layout]
      exact fun E => fixtureInterpolationSideSeparate b v 2 ⟨15,by decide⟩ (by decide) E.symm
    · rw [F.pop.layout]
      exact fun E => fixtureInterpolationSideSeparate b v 2 ⟨9,by decide⟩ (by decide) E.symm
    · rw [F.pop.layout]
      exact fixtureSiteSeparate b v flatInterpolationFirstSite D 2 2
  refine ⟨before,previous,last,finished,m,o,T,C,F,rfl,I,Handoff,P₀',?_,?_,March,
    I.keep.layout.trans F.pop.layout,Older,DepthView⟩
  · rw [KeepSample j (by decide)]
    exact P₁'
  · rw [KeepSample k (by decide)]
    exact P₂'

private theorem fixtureTransportFirstPass {A : Type} (P : A → Prop) {x y : A}
    (E : x=y) (H : P y) : P x := E.symm ▸ H

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The prior authentic width19→18→17 trace finishes all three child
products and reaches the first actual interpolation column. On that
same board, consume the rest of the signed pass (weight 16, sample
5, no delay), recover the blank row-zero delay and all occupied sample
digits, and land on the original next choose (row 0, site 1). -/
theorem sameBankNestedInterpolationFirstPassWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (finished : FlatScheduledBaseTrace) (m : Nat) (o out : FlatInterpolationFirstBits) (res : List Bool),
      FlatInterpolationEntryReceipt () (()::marked) b q₃ h.stack finished.parent m o ∧
      ChargedSegment flatInterpolationFirstPassTick ⟨false,o⟩ ⟨true,out⟩ [] 243 ∧
      ChargedSegment (toomFlatTick hk)
        (flatInterpolationIssuedRef () (()::marked) b q₃ h.stack (fixedContributionTick (flatInterpolationFirstRef b q₃)).1)
        (flatInterpolationAfterFirstRef () (()::marked) b q₃ h.stack res) [] 122 ∧
      res.length=60 ∧ signedWordValue res=80 ∧
      SignedBitView (flatInterpolationFirstRead out) ⟨.ready,⟨[],res⟩,⟨[],[]⟩,⟨[],z⟩⟩ ∧
      out.board.bank (b (toomRolePoint j 2))=o.board.bank (b (toomRolePoint j 2)) ∧
      out.board.bank (b (toomRolePoint k 2))=o.board.bank (b (toomRolePoint k 2)) ∧
      WordBitView (out.board.bank (b (toomRolePoint j 2))) ⟨[],z⟩ ∧
      WordBitView (out.board.bank (b (toomRolePoint k 2))) ⟨[],z⟩ ∧
      out.board.layout=b ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.board.depth (()::marked) := by
  intro i j k b h cx cy rr extent p x z q q₂ q₃
  obtain ⟨before,previous,last,finished,m,o,T,C,F,J,I,H,P₀,P₁,P₂,Move,B,Older,Depth⟩ :=
    sameBankNestedInterpolationFirstColumnWidth19
  clear T C J H Move
  let rwds := flatBaseReturnedRaw x 16
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  let acc := List.replicate 60 false
  have RA : (flatInterpolationFirstRef b q₃).accumulator = ⟨[],acc⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).1
    change _ = q₃ (b (.inr ⟨15,by decide⟩)) at H
    rw [H,Side ⟨15,by decide⟩ (by decide)]
    change p (b (.inr ⟨15,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RD : (flatInterpolationFirstRef b q₃).delay=⟨[],[]⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.1
    change _ = q₃ (b (.inr ⟨9,by decide⟩)) at H
    rw [H,Side ⟨9,by decide⟩ (by decide)]
    change p (b (.inr ⟨9,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RS : (flatInterpolationFirstRef b q₃).sample=⟨[],z⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.2
    change _ = q₃ (b (toomRolePoint i 2)) at H
    have W := F.pop.restored (b (toomRolePoint i 2))
    change WordBitView (finished.parent.bank (b (toomRolePoint i 2))) (q₃ (b (toomRolePoint i 2))) at W
    exact H.trans (mountedWordBitViewUnique _ _ _ W P₀)
  have Rf : flatInterpolationFirstRef b q₃ = fixedContributionInput flatInterpolationFirstWeight acc [] z := by
    cases C : flatInterpolationFirstRef b q₃ with
    | mk phase a d y =>
      have P : phase=.scan (fixedCarryZero flatInterpolationFirstWeight) :=
        (congrArg SignedContributionState.phase C).symm
      rw [C] at RA RD RS
      change a=_ at RA
      change d=_ at RD
      change y=_ at RS
      rw [P,RA,RD,RS]
      rfl
  obtain ⟨out,res,T,R,L,E,V,K,_⟩ := mountedToomFlatFirstInterpolationPass I acc [] z Rf
    (by decide) (by decide) (by decide) (by decide)
  have E' : signedWordValue res=80 := E.trans (by decide)
  have KeepSample (v : Fin (toomPointCount 2)) (D : v.val ≠ 0) :
      out.board.bank (b (toomRolePoint v 2))=o.board.bank (b (toomRolePoint v 2)) := by
    apply K.other
    · rw [B]
      exact fun E => fixtureInterpolationSideSeparate b v 2 ⟨15,by decide⟩ (by decide) E.symm
    · rw [B]
      exact fun E => fixtureInterpolationSideSeparate b v 2 ⟨9,by decide⟩ (by decide) E.symm
    · rw [B]
      exact fixtureSiteSeparate b v flatInterpolationFirstSite D 2 2
  have K₁ := KeepSample j (by decide)
  have K₂ := KeepSample k (by decide)
  have Return₁ := fixtureTransportFirstPass (fun r => WordBitView r ⟨[],z⟩) K₁ P₁
  have Return₂ := fixtureTransportFirstPass (fun r => WordBitView r ⟨[],z⟩) K₂ P₂
  have WholeStack := fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack) K.stack Older
  have WholeDepth := fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked)) K.depth Depth
  exact ⟨finished,m,o,out,res,I,T,R,L,E',V,K₁,K₂,Return₁,Return₂,K.layout.trans B,WholeStack,WholeDepth⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The actual width19→18→17 board completes the entire zeroth row,
then consumes the original occupied row-one delay through an ordinary
negative stencil entry. The same indexed scheduler does both pieces. -/
theorem sameBankNestedInterpolationSweepWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (finished : FlatScheduledBaseTrace) (m : Nat) (o out : FlatInterpolationFirstBits)
      (res : List Bool) (row shifted : FlatBaseBitBank) (num afterShift : List Bool),
      FlatInterpolationEntryReceipt () (()::marked) b q₃ h.stack finished.parent m o ∧
      ChargedSegment flatInterpolationFirstPassTick ⟨false,o⟩ ⟨true,out⟩ [] 243 ∧
      ChargedSegment (toomFlatTick hk)
        (flatInterpolationIssuedRef () (()::marked) b q₃ h.stack (fixedContributionTick (flatInterpolationFirstRef b q₃)).1)
        (flatSweepChooseRef () (()::marked) b q₃ h.stack 1 res) [] 122 ∧
      ChargedSegment flatSweepTick (.choose 1 out.board) (.choose 3 row) [] 492 ∧
      ChargedSegment (toomFlatTick hk) (flatSweepChooseRef () (()::marked) b q₃ h.stack 1 res)
        (flatSweepChooseRef () (()::marked) b q₃ h.stack 3 num) [] 248 ∧
      num.length=60 ∧ signedWordValue num=80 ∧
      WordBitView (row.bank (flatSweepDelay b 1)) ⟨[],List.replicate 9 false⟩ ∧
      ChargedSegment flatSweepTick (.choose 3 row) (.choose 4 shifted) [] 246 ∧
      ChargedSegment (toomFlatTick hk) (flatSweepChooseRef () (()::marked) b q₃ h.stack 3 num)
        (flatSweepChooseRef () (()::marked) b q₃ h.stack 4 afterShift) [] 124 ∧
      afterShift.length=60 ∧ signedWordValue afterShift = -61360 ∧
      WordBitView (shifted.bank (flatSweepDelay b 1)) ⟨[],List.replicate 9 false⟩ ∧
      (∀ i, WordBitView (shifted.bank (flatSweepSample b i)) ⟨[],z⟩) ∧
      shifted.layout=b ∧ ContinuationBitView (toomContinuationCodec 2) shifted.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec shifted.depth (()::marked) := by
  intro i j k b h cx cy rr extent p x z q q₂ q₃
  obtain ⟨before,previous,last,finished,m,o,T,C,F,J,I,H,P₀,P₁,P₂,Move,B,Older,Depth⟩ :=
    sameBankNestedInterpolationFirstColumnWidth19
  clear T C J H Move
  let rwds := flatBaseReturnedRaw x 16
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  let acc := List.replicate 60 false
  have RA : (flatInterpolationFirstRef b q₃).accumulator = ⟨[],acc⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).1
    change _ = q₃ (b (.inr ⟨15,by decide⟩)) at H
    rw [H,Side ⟨15,by decide⟩ (by decide)]
    change p (b (.inr ⟨15,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RD : (flatInterpolationFirstRef b q₃).delay=⟨[],[]⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.1
    change _ = q₃ (b (.inr ⟨9,by decide⟩)) at H
    rw [H,Side ⟨9,by decide⟩ (by decide)]
    change p (b (.inr ⟨9,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RS : (flatInterpolationFirstRef b q₃).sample=⟨[],z⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.2
    change _ = q₃ (b (toomRolePoint i 2)) at H
    have W := F.pop.restored (b (toomRolePoint i 2))
    change WordBitView (finished.parent.bank (b (toomRolePoint i 2))) (q₃ (b (toomRolePoint i 2))) at W
    exact H.trans (mountedWordBitViewUnique _ _ _ W P₀)
  have Rf : flatInterpolationFirstRef b q₃ = fixedContributionInput flatInterpolationFirstWeight acc [] z := by
    cases C : flatInterpolationFirstRef b q₃ with
    | mk phase a d y =>
      have P : phase=.scan (fixedCarryZero flatInterpolationFirstWeight) :=
        (congrArg SignedContributionState.phase C).symm
      rw [C] at RA RD RS
      change a=_ at RA
      change d=_ at RD
      change y=_ at RS
      rw [P,RA,RD,RS]
      rfl
  obtain ⟨out,res,T,R,L,E,V,K,Whole⟩ := mountedToomFlatFirstInterpolationPass I acc [] z Rf
    (by decide) (by decide) (by decide) (by decide)
  have E' : signedWordValue res=80 := E.trans (by decide)
  have W₀ : q₃ (flatSweepSample b 0)=⟨[],z⟩ :=
    (show (flatInterpolationFirstRef b q₃).sample=q₃ (flatSweepSample b 0) from (flatInterpolationFirstRefWords b q₃).2.2).symm.trans RS
  have Product : flatBaseCopyProduct x 16=z := by decide
  have W₁ : q₃ (flatSweepSample b 1)=⟨[],z⟩ := by
    let u := b (toomRolePoint j 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) 2)
    have D := toomRoleReattached b q j rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=⟨[],flatBaseCopyProduct x 16⟩ at D
    exact A.trans (D.trans (congrArg (WordHead.mk []) Product))
  have W₂ : q₃ (flatSweepSample b 2)=⟨[],z⟩ := by
    have H := toomRoleReattached b q₂ k rwds 2
    change q₃ (flatSweepSample b 2)=⟨[],flatBaseCopyProduct x 16⟩ at H
    exact H.trans (congrArg (WordHead.mk []) Product)
  have Samples (v : Fin 3) : (flatSweepMantle b q₃).samples v=⟨[],z⟩ := by
    rw [(flatSweepMantleWords b q₃).1]
    fin_cases v
    · exact W₀
    · exact W₁
    · exact W₂
  have Delays (v : Fin 3) : (flatSweepMantle b q₃).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    rw [(flatSweepMantleWords b q₃).2]
    change q₃ (b (.inr ⟨9+v.val,_⟩)) = _
    rw [Side ⟨9+v.val,by change 9+v.val<21; have := v.isLt; omega⟩ (by change 9 ≤ 9+v.val; omega)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  have Fit : FlatSweepFit b q₃ 9 34 := by
    constructor
    · intro v; rw [Samples]
    · intro v; rw [Delays]
    · intro v; rw [Samples]; decide
    · intro v; rw [Delays]; exact List.length_replicate
  have D₀ : (flatSweepMantle b q₃).delays 0=⟨[],[]⟩ := Delays 0
  have View := flatSweepAfterFirstView res [] z F.pop.layout F.pop.restored Whole D₀ (Samples 0) V
  have Values : flatSweepValue b q₃=(fun v => if v<3 then 5 else 0) := by
    funext v
    by_cases C : v<3
    · rw [flatSweepValue,dite_eq_left C,ite_eq_left C,Samples]
      decide
    · rw [flatSweepValue,dite_eq_right C,ite_eq_right C]
  have Len0 : res.length=toomAccumulatorWidth 3 9 34 := L
  have StartValue : signedWordValue res=toomMaskedSum 3 9 (flatSweepValue b q₃) (toomPrefixMask 3 1) := by
    rw [Values]
    exact E'.trans (by decide)
  obtain ⟨row,num,B₁,R₁,M₁,K₁,L₁,V₁⟩ := mountedToomFlatInterpolationSweep () (()::marked) b q₃ h.stack
    9 34 1 2 (by decide) out.board res Fit View Len0 StartValue
  obtain ⟨shifted,afterShift,B₂,R₂,M₂,K₂,L₂,V₂⟩ := mountedToomFlatInterpolationSweep () (()::marked) b q₃ h.stack
    9 34 3 1 (by decide) row num Fit M₁ (L₁.trans Len0) V₁
  have Len : num.length=60 := L₁.trans L
  have ShiftLen : afterShift.length=60 := L₂.trans Len
  rw [Values] at V₁ V₂
  have RowNum : signedWordValue num=80 := V₁.trans (by decide)
  have ShiftNum : signedWordValue afterShift = -61360 := V₂.trans (by decide)
  have DBefore := fixtureTransportFirstPass (WordBitView (row.bank (flatSweepDelay b 1)))
    (Delays 1).symm (M₁.delay 1)
  have DAfter := fixtureTransportFirstPass (WordBitView (shifted.bank (flatSweepDelay b 1)))
    (Delays 1).symm (M₂.delay 1)
  have All : ∀ i, WordBitView (shifted.bank (flatSweepSample b i)) ⟨[],z⟩ := fun i =>
    fixtureTransportFirstPass (WordBitView (shifted.bank (flatSweepSample b i))) (Samples i).symm (M₂.sample i)
  have Tree := fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack)
    (K₂.stack.trans (K₁.stack.trans K.stack)) Older
  have Deep := fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked))
    (K₂.depth.trans (K₁.depth.trans K.depth)) Depth
  have Ref := fixtureTransportFirstPass (fun endRef => ChargedSegment (toomFlatTick hk)
    (flatInterpolationIssuedRef () (()::marked) b q₃ h.stack (fixedContributionTick (flatInterpolationFirstRef b q₃)).1)
    endRef [] 122) (flatSweepAfterFirstConnection () (()::marked) b q₃ h.stack res).symm R
  rw [L] at B₁ R₁
  rw [Len] at B₂ R₂
  exact ⟨finished,m,o,out,res,row,shifted,num,afterShift,I,T,Ref,B₁,R₁,Len,RowNum,DBefore,B₂,R₂,ShiftLen,ShiftNum,
    DAfter,All,M₂.layout,Tree,Deep⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The same authentic width19→18→17 board finishes its remaining
stencil from choose4, enters the actual divisor 16 and advances one
occupied numerator zero while writing one occupied scratch zero. -/
theorem sameBankNestedDividerAdmissionWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let z := true::false::true::List.replicate 31 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (firstBoard : FlatInterpolationFirstBits) (res : List Bool)
      (shifted ready : FlatBaseBitBank) (shiftedNum tail : List Bool),
      ChargedSegment flatSweepTick (.choose 1 firstBoard.board) (.choose 4 shifted) [] 738 ∧
      ChargedSegment (toomFlatTick hk) (flatSweepChooseRef () (()::marked) b q₃ h.stack 1 res)
        (flatSweepChooseRef () (()::marked) b q₃ h.stack 4 shiftedNum) [] 372 ∧
      FlatDividerAdmissionReceipt () (()::marked) b q₃ h.stack 4 5 (by decide) shifted shiftedNum ready false tail ∧
      shiftedNum.length=60 ∧ signedWordValue shiftedNum = -61360 ∧
      (false::tail).length=60 ∧ signedWordValue (false::tail)=80 ∧ represented id (false::tail)=80 ∧
      toomFixedDivisor 2=16 ∧
      WordBitView ((flatDividerFirstMove ready).bank (flatDividerRuler b)) ⟨[],List.replicate 36 false⟩ ∧
      (∀ j, WordBitView (ready.bank (flatSweepDelay b j)) ⟨[],List.replicate (9*j.val) false⟩) ∧
      (∀ i, WordBitView (ready.bank (flatSweepSample b i)) ⟨[],z⟩) ∧
      ready.layout=b ∧ ContinuationBitView (toomContinuationCodec 2) (flatDividerFirstMove ready).stack h.stack ∧
      ContinuationBitView toomDepthBitCodec (flatDividerFirstMove ready).depth (()::marked) := by
  intro i j k b h cx cy rr extent p x z q q₂ q₃
  obtain ⟨before,previous,last,finished,m,o,T,C,F,J,I,H,P₀,P₁,P₂,Move,B,Older,Depth⟩ :=
    sameBankNestedInterpolationFirstColumnWidth19
  clear T C J H Move
  let rwds := flatBaseReturnedRaw x 16
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  let acc := List.replicate 60 false
  have RA : (flatInterpolationFirstRef b q₃).accumulator = ⟨[],acc⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).1
    change _ = q₃ (b (.inr ⟨15,by decide⟩)) at H
    rw [H,Side ⟨15,by decide⟩ (by decide)]
    change p (b (.inr ⟨15,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RD : (flatInterpolationFirstRef b q₃).delay=⟨[],[]⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.1
    change _ = q₃ (b (.inr ⟨9,by decide⟩)) at H
    rw [H,Side ⟨9,by decide⟩ (by decide)]
    change p (b (.inr ⟨9,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RS : (flatInterpolationFirstRef b q₃).sample=⟨[],z⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.2
    change _ = q₃ (b (toomRolePoint i 2)) at H
    have W := F.pop.restored (b (toomRolePoint i 2))
    change WordBitView (finished.parent.bank (b (toomRolePoint i 2))) (q₃ (b (toomRolePoint i 2))) at W
    exact H.trans (mountedWordBitViewUnique _ _ _ W P₀)
  have Rf : flatInterpolationFirstRef b q₃ = fixedContributionInput flatInterpolationFirstWeight acc [] z := by
    cases C : flatInterpolationFirstRef b q₃ with
    | mk phase a d y =>
      have P : phase=.scan (fixedCarryZero flatInterpolationFirstWeight) :=
        (congrArg SignedContributionState.phase C).symm
      rw [C] at RA RD RS
      change a=_ at RA
      change d=_ at RD
      change y=_ at RS
      rw [P,RA,RD,RS]
      rfl
  obtain ⟨out,res,T,R,L,E,V,K,Whole⟩ := mountedToomFlatFirstInterpolationPass I acc [] z Rf
    (by decide) (by decide) (by decide) (by decide)
  have E' : signedWordValue res=80 := E.trans (by decide)
  have W₀ : q₃ (flatSweepSample b 0)=⟨[],z⟩ :=
    (show (flatInterpolationFirstRef b q₃).sample=q₃ (flatSweepSample b 0) from (flatInterpolationFirstRefWords b q₃).2.2).symm.trans RS
  have Product : flatBaseCopyProduct x 16=z := by decide
  have W₁ : q₃ (flatSweepSample b 1)=⟨[],z⟩ := by
    let u := b (toomRolePoint j 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) 2)
    have D := toomRoleReattached b q j rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=⟨[],flatBaseCopyProduct x 16⟩ at D
    exact A.trans (D.trans (congrArg (WordHead.mk []) Product))
  have W₂ : q₃ (flatSweepSample b 2)=⟨[],z⟩ := by
    have H := toomRoleReattached b q₂ k rwds 2
    change q₃ (flatSweepSample b 2)=⟨[],flatBaseCopyProduct x 16⟩ at H
    exact H.trans (congrArg (WordHead.mk []) Product)
  have Samples (v : Fin 3) : (flatSweepMantle b q₃).samples v=⟨[],z⟩ := by
    rw [(flatSweepMantleWords b q₃).1]
    fin_cases v
    · exact W₀
    · exact W₁
    · exact W₂
  have Delays (v : Fin 3) : (flatSweepMantle b q₃).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    rw [(flatSweepMantleWords b q₃).2]
    change q₃ (b (.inr ⟨9+v.val,_⟩)) = _
    rw [Side ⟨9+v.val,by change 9+v.val<21; have := v.isLt; omega⟩ (by change 9 ≤ 9+v.val; omega)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  have Fit : FlatSweepFit b q₃ 9 34 := by
    constructor
    · intro v; rw [Samples]
    · intro v; rw [Delays]
    · intro v; rw [Samples]; decide
    · intro v; rw [Delays]; exact List.length_replicate
  have D₀ : (flatSweepMantle b q₃).delays 0=⟨[],[]⟩ := Delays 0
  have View := flatSweepAfterFirstView res [] z F.pop.layout F.pop.restored Whole D₀ (Samples 0) V
  have Values : flatSweepValue b q₃=(fun v => if v<3 then 5 else 0) := by
    funext v
    by_cases C : v<3
    · rw [flatSweepValue,dite_eq_left C,ite_eq_left C,Samples]
      decide
    · rw [flatSweepValue,dite_eq_right C,ite_eq_right C]
  have Len0 : res.length=toomAccumulatorWidth 3 9 34 := L
  have StartValue : signedWordValue res=toomMaskedSum 3 9 (flatSweepValue b q₃) (toomPrefixMask 3 1) := by
    rw [Values]
    exact E'.trans (by decide)
  have Raw (r : Fin 3) : q₃ (b (.inl r))=p (b (.inl r)) := by
    let u := b (.inl r)
    have Disjoint (v : Fin (toomPointCount 2)) (rail : Fin 3) : u ≠ b (toomRolePoint v rail) := by
      intro E
      have H : (Sum.inl r : ToomGlobalRole 2)=toomRolePoint v rail := b.injective E
      cases H
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (Disjoint k)
    have B := toomRoleInactiveUnchanged b j q rwds u (Disjoint j)
    have D := toomRoleInactiveUnchanged b i p rwds u (Disjoint i)
    exact A.trans (B.trans D)
  have LX : q₃ (b (.inl 0))=⟨[],cx⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have LY : q₃ (b (.inl 1))=⟨[],cy⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ruler : q₃ (flatDividerRuler b)=⟨[],List.replicate 36 false⟩ := by
    change q₃ (b (.inr ⟨16,by decide⟩))=_
    rw [Side ⟨16,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Scratch : q₃ (flatDividerScratch b)=⟨[],[]⟩ := by
    change q₃ (b (.inr ⟨17,by decide⟩))=_
    rw [Side ⟨17,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Output : q₃ (flatDividerOutput b)=⟨[],[]⟩ := by
    change q₃ (b (.inl 2))=_
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ports : FlatDividerReferenceFit b q₃ := by
    refine ⟨congrArg WordHead.past LX,congrArg WordHead.past LY,congrArg WordHead.past Ruler,?_,Scratch,Output⟩
    rw [LX,LY,Ruler]
    rfl
  have Children : FlatDividerChildren b q₃ 9 := by
    intro v
    rw [Samples,LX,LY]
    fin_cases v <;> decide
  have RawValue : flatDividerOriginalValue b q₃=5 := by
    rw [flatDividerOriginalValue,LX,LY]
    decide
  have InitialAux : FlatDividerAuxView finished.parent b q₃ :=
    ⟨F.pop.restored _,fixtureTransportFirstPass (WordBitView (finished.parent.bank (flatDividerScratch b)))
      Scratch.symm (F.pop.restored _),fixtureTransportFirstPass (WordBitView (finished.parent.bank (flatDividerOutput b)))
      Output.symm (F.pop.restored _)⟩
  have KeepOrigin : FlatSweepKeep b finished.parent out.board := by
    refine ⟨Whole.layout,Whole.stack,Whole.depth,?_⟩
    have K := Whole.other
    change ∀ j, j≠flatSweepAccumulator finished.parent.layout → j≠flatSweepDelay finished.parent.layout 0 →
      j≠flatSweepSample finished.parent.layout 0 → out.board.bank j=finished.parent.bank j at K
    rw [F.pop.layout] at K
    exact fun j A D S => K j A (D 0) (S 0)
  have Aux1 := flatDividerAuxTransport KeepOrigin InitialAux
  obtain ⟨shifted,shiftedNum,BR,RR,SV,SK,SL,SM⟩ := mountedToomFlatInterpolationSweep () (()::marked) b q₃ h.stack
    9 34 1 3 (by decide) out.board res Fit View Len0 StartValue
  have Aux4 := flatDividerAuxTransport SK Aux1
  have XB : (q₃ (b (.inl 0))).rest.length≤2*9 := by rw [LX]; decide
  have YB : (q₃ (b (.inl 1))).rest.length≤2*9 := by rw [LY]; decide
  obtain ⟨ready,bit,tail,Rec⟩ := mountedToomFlatThroughDividerFirst () (()::marked) b q₃ h.stack
    9 34 4 5 (by decide) shifted shiftedNum Fit SV (SL.trans Len0) SM Aux4 Ports Children XB YB
  have N : represented id (bit::tail)=80 := by
    have V := Rec.unsigned
    rw [RawValue,show toomFixedDivisor 2=16 by decide] at V
    exact V
  have Sign : signedWordValue (bit::tail)=80 := by
    have V := Rec.signed
    rw [RawValue,show toomFixedDivisor 2=16 by decide] at V
    exact V
  have Low : bit=false := by
    cases bit with
    | false => rfl
    | true =>
      change 1+2*represented id tail=80 at N
      omega
  subst bit
  have Del (j : Fin 3) : WordBitView (ready.bank (flatSweepDelay b j)) ⟨[],List.replicate (9*j.val) false⟩ :=
    fixtureTransportFirstPass (WordBitView (ready.bank (flatSweepDelay b j))) (Delays j).symm (Rec.before.delay j)
  have Sam (i : Fin 3) : WordBitView (ready.bank (flatSweepSample b i)) ⟨[],z⟩ :=
    fixtureTransportFirstPass (WordBitView (ready.bank (flatSweepSample b i))) (Samples i).symm (Rec.before.sample i)
  have Rail := fixtureTransportFirstPass (WordBitView ((flatDividerFirstMove ready).bank (flatDividerRuler b)))
    Ruler.symm Rec.firstView.ruler
  have Frame := fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack)
    (Rec.keep.stack.trans (SK.stack.trans K.stack)) Older
  have Marks := fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked))
    (Rec.keep.depth.trans (SK.depth.trans K.depth)) Depth
  rw [Values] at SM
  have ShiftValue : signedWordValue shiftedNum = -61360 := SM.trans (by decide)
  rw [L] at BR RR
  exact ⟨out,res,shifted,ready,shiftedNum,tail,BR,RR,Rec,SL.trans L,ShiftValue,Rec.width.trans (SL.trans L),Sign,N,
    by decide,Rail,Del,Sam,Rec.before.layout,Frame,Marks⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The previously reached occupied divider on the same width-19
nested physical trace emits literal quotient 5 in its original raw
36-bit result, clears both working words and stops before reclamation. -/
theorem sameBankNestedDividerFinishWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (shifted ready : FlatBaseBitBank) (shiftedNum tail : List Bool) (out : FlatNormalizeState),
      FlatDividerAdmissionReceipt () (()::marked) b q₃ h.stack 4 5 (by decide) shifted shiftedNum ready false tail ∧
      ChargedSegment flatNormalizeTick ⟨.seek,flatDividerFirstMove ready⟩ out [] 640 ∧
      ChargedSegment (toomFlatTick hk) (flatDividerRef () (()::marked) b q₃ h.stack ⟨.seek,⟨[false],tail⟩,⟨[false],[]⟩⟩)
        (flatNormalizeRef () (()::marked) b q₃ h.stack
          (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],List.replicate 36 false⟩ ⟨[],true::false::true::List.replicate 33 false⟩)) [] 320 ∧
      out.phase=.ready ∧ FlatNormalizeKeep (flatDividerFirstMove ready) out.board ∧
      WordBitView (out.board.bank (flatSweepAccumulator b)) ⟨[],[]⟩ ∧
      WordBitView (out.board.bank (flatDividerScratch b)) ⟨[],[]⟩ ∧
      WordBitView (out.board.bank (flatDividerRuler b)) ⟨[],List.replicate 36 false⟩ ∧
      WordBitView (out.board.bank (flatDividerOutput b)) ⟨[],true::false::true::List.replicate 33 false⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.board.depth (()::marked) := by
  intro i j k b h cx cy rr extent p x q q₂ q₃
  obtain ⟨firstBoard,res,shifted,ready,shiftedNum,tail,BR,RR,D,SL,SV,NLen,Signed,Num,Div,Rail,Del,Sam,Layout,Frame,Depth⟩ :=
    sameBankNestedDividerAdmissionWidth19
  clear BR RR SL SV Signed Del Sam Layout
  let width := List.replicate 36 false
  let product := true::false::true::List.replicate 33 false
  have W : q₃ (flatDividerRuler b)=⟨[],width⟩ :=
    mountedWordBitViewUnique _ _ _ D.firstView.ruler Rail
  let rwds := flatBaseReturnedRaw x 16
  have Blank : q₃ (flatDividerOutput b)=⟨[],[]⟩ := by
    let u := b (.inl 2)
    have Disjoint (v : Fin (toomPointCount 2)) (rail : Fin 3) : u ≠ b (toomRolePoint v rail) := by
      intro E
      have H : (Sum.inl 2 : ToomGlobalRole 2)=toomRolePoint v rail := b.injective E
      cases H
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (Disjoint k)
    have B := toomRoleInactiveUnchanged b j q rwds u (Disjoint j)
    have C := toomRoleInactiveUnchanged b i p rwds u (Disjoint i)
    have E : p u=⟨[],[]⟩ := by
      simp only [p,u,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
      rfl
    exact A.trans (B.trans (C.trans E))
  have PVal : flatDividerOriginalValue b q₃=5 := by
    have V := D.unsigned
    rw [Num,Div] at V
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) V.symm
  have Fit : flatDividerOriginalValue b q₃<2^width.length := by
    rw [PVal]
    decide
  obtain ⟨out,Phys,Ref,V,K⟩ := mountedToomFlatFinishNormalization D width W Blank Fit
  have Digits : canonicalBits width.length (flatDividerOriginalValue b q₃)=product := by
    rw [PVal]
    decide
  have Out := fixtureTransportFirstPass (fun r => WordBitView (out.board.bank (flatDividerOutput b)) ⟨[],r⟩)
    Digits.symm V.output
  have Stack := fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack) K.stack Frame
  have Marks := fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked)) K.depth Depth
  change ChargedSegment (toomFlatTick hk) (flatDividerRef () (()::marked) b q₃ h.stack ⟨.seek,⟨[false],tail⟩,⟨[false],[]⟩⟩)
    (flatNormalizeRef () (()::marked) b q₃ h.stack
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],width⟩ ⟨[],canonicalBits width.length (flatDividerOriginalValue b q₃)⟩))
    [] (4*(false::tail).length+2*width.length+8) at Ref
  rw [NLen,Digits] at Ref
  rw [NLen] at Phys
  exact ⟨shifted,ready,shiftedNum,tail,out,D,Phys,Ref,V.ready,K,V.numerator,V.scratch,V.rulerView,Out,Stack,Marks⟩

private theorem fixtureReclaimNominalSideCap (h : ToomCutoffHold Unit 2)
    (v : Fin (toomRoleLoanCount 2)) (M : 9 ≤ v.val) (N : v.val ≠ 15) :
    let p := flatFreshChildNestedBank fixtureIdentity h (true::false::true::List.replicate 15 false)
      (true::List.replicate 17 false) (List.replicate 9 false) ⟨[],List.replicate 36 false⟩
    eraseCost (p (.inr v)).past (p (.inr v)).rest≤74 := by
  dsimp only
  simp only [flatFreshChildNestedBank,flatFirstChildPhysical,fixtureIdentity,Equiv.refl_symm,Equiv.refl_apply]
  fin_cases v
  · change 9 ≤ 0 at M
    omega
  · change 9 ≤ 1 at M
    omega
  · change 9 ≤ 2 at M
    omega
  · change 9 ≤ 3 at M
    omega
  · change 9 ≤ 4 at M
    omega
  · change 9 ≤ 5 at M
    omega
  · change 9 ≤ 6 at M
    omega
  · change 9 ≤ 7 at M
    omega
  · change 9 ≤ 8 at M
    omega
  · change (0+2*0+2 : Nat)≤74
    decide
  · change (0+2*9+2 : Nat)≤74
    decide
  · change (0+2*18+2 : Nat)≤74
    decide
  · change (0+2*9+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide
  · change 15 ≠ 15 at N
    exact (N rfl).elim
  · change (0+2*36+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide
  · change (0+2*0+2 : Nat)≤74
    decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The actual width19 nested child normalizes its original raw result,
erases all 21 live loans on the same board, and reaches the true parent
pop admission without moving either saved-frame carrier. -/
theorem sameBankNestedReclaimAdmissionWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (shifted ready : FlatBaseBitBank) (shiftedNum tail : List Bool)
      (norm : FlatNormalizeState) (done : FlatBaseBitBank),
      FlatDividerAdmissionReceipt () (()::marked) b q₃ h.stack 4 5 (by decide) shifted shiftedNum ready false tail ∧
      ChargedSegment flatNormalizeTick ⟨.seek,flatDividerFirstMove ready⟩ norm [] 640 ∧
      FlatNormalizeCompleted norm b (List.replicate 36 false) 5 ∧
      FlatReclaimReceipt () (()::marked) b q₃ h.stack (List.replicate 36 false)
        (true::false::true::List.replicate 33 false) 74 norm.board done ∧
      ContinuationBitView (toomContinuationCodec 2) done.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec done.depth (()::marked) := by
  intro i j k b h cx cy rr extent p x q q₂ q₃
  let z := true::false::true::List.replicate 31 false
  obtain ⟨before,previous,last,finished,m,o,T,C,F,J,I,H,P₀,P₁,P₂,Move,B,Older,Depth⟩ :=
    sameBankNestedInterpolationFirstColumnWidth19
  clear T C J H Move
  let rwds := flatBaseReturnedRaw x 16
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  let acc := List.replicate 60 false
  have RA : (flatInterpolationFirstRef b q₃).accumulator = ⟨[],acc⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).1
    change _ = q₃ (b (.inr ⟨15,by decide⟩)) at H
    rw [H,Side ⟨15,by decide⟩ (by decide)]
    change p (b (.inr ⟨15,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RD : (flatInterpolationFirstRef b q₃).delay=⟨[],[]⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.1
    change _ = q₃ (b (.inr ⟨9,by decide⟩)) at H
    rw [H,Side ⟨9,by decide⟩ (by decide)]
    change p (b (.inr ⟨9,by decide⟩)) = _
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have RS : (flatInterpolationFirstRef b q₃).sample=⟨[],z⟩ := by
    have H := (flatInterpolationFirstRefWords b q₃).2.2
    change _ = q₃ (b (toomRolePoint i 2)) at H
    have W := F.pop.restored (b (toomRolePoint i 2))
    change WordBitView (finished.parent.bank (b (toomRolePoint i 2))) (q₃ (b (toomRolePoint i 2))) at W
    exact H.trans (mountedWordBitViewUnique _ _ _ W P₀)
  have Rf : flatInterpolationFirstRef b q₃ = fixedContributionInput flatInterpolationFirstWeight acc [] z := by
    cases C : flatInterpolationFirstRef b q₃ with
    | mk phase a d y =>
      have P : phase=.scan (fixedCarryZero flatInterpolationFirstWeight) :=
        (congrArg SignedContributionState.phase C).symm
      rw [C] at RA RD RS
      change a=_ at RA
      change d=_ at RD
      change y=_ at RS
      rw [P,RA,RD,RS]
      rfl
  obtain ⟨out,res,T,R,L,E,V,K,Whole⟩ := mountedToomFlatFirstInterpolationPass I acc [] z Rf
    (by decide) (by decide) (by decide) (by decide)
  have E' : signedWordValue res=80 := E.trans (by decide)
  have W₀ : q₃ (flatSweepSample b 0)=⟨[],z⟩ :=
    (show (flatInterpolationFirstRef b q₃).sample=q₃ (flatSweepSample b 0) from (flatInterpolationFirstRefWords b q₃).2.2).symm.trans RS
  have Product : flatBaseCopyProduct x 16=z := by decide
  have W₁ : q₃ (flatSweepSample b 1)=⟨[],z⟩ := by
    let u := b (toomRolePoint j 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) 2)
    have D := toomRoleReattached b q j rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=⟨[],flatBaseCopyProduct x 16⟩ at D
    exact A.trans (D.trans (congrArg (WordHead.mk []) Product))
  have W₂ : q₃ (flatSweepSample b 2)=⟨[],z⟩ := by
    have H := toomRoleReattached b q₂ k rwds 2
    change q₃ (flatSweepSample b 2)=⟨[],flatBaseCopyProduct x 16⟩ at H
    exact H.trans (congrArg (WordHead.mk []) Product)
  have Samples (v : Fin 3) : (flatSweepMantle b q₃).samples v=⟨[],z⟩ := by
    rw [(flatSweepMantleWords b q₃).1]
    fin_cases v
    · exact W₀
    · exact W₁
    · exact W₂
  have Delays (v : Fin 3) : (flatSweepMantle b q₃).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    rw [(flatSweepMantleWords b q₃).2]
    change q₃ (b (.inr ⟨9+v.val,_⟩)) = _
    rw [Side ⟨9+v.val,by change 9+v.val<21; have := v.isLt; omega⟩ (by change 9 ≤ 9+v.val; omega)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  have Fit : FlatSweepFit b q₃ 9 34 := by
    constructor
    · intro v; rw [Samples]
    · intro v; rw [Delays]
    · intro v; rw [Samples]; decide
    · intro v; rw [Delays]; exact List.length_replicate
  have D₀ : (flatSweepMantle b q₃).delays 0=⟨[],[]⟩ := Delays 0
  have View := flatSweepAfterFirstView res [] z F.pop.layout F.pop.restored Whole D₀ (Samples 0) V
  have Values : flatSweepValue b q₃=(fun v => if v<3 then 5 else 0) := by
    funext v
    by_cases C : v<3
    · rw [flatSweepValue,dite_eq_left C,ite_eq_left C,Samples]
      decide
    · rw [flatSweepValue,dite_eq_right C,ite_eq_right C]
  have Len0 : res.length=toomAccumulatorWidth 3 9 34 := L
  have StartValue : signedWordValue res=toomMaskedSum 3 9 (flatSweepValue b q₃) (toomPrefixMask 3 1) := by
    rw [Values]
    exact E'.trans (by decide)
  have Raw (r : Fin 3) : q₃ (b (.inl r))=p (b (.inl r)) := by
    let u := b (.inl r)
    have Disjoint (v : Fin (toomPointCount 2)) (rail : Fin 3) : u ≠ b (toomRolePoint v rail) := by
      intro E
      have H : (Sum.inl r : ToomGlobalRole 2)=toomRolePoint v rail := b.injective E
      cases H
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (Disjoint k)
    have B := toomRoleInactiveUnchanged b j q rwds u (Disjoint j)
    have D := toomRoleInactiveUnchanged b i p rwds u (Disjoint i)
    exact A.trans (B.trans D)
  have LX : q₃ (b (.inl 0))=⟨[],cx⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have LY : q₃ (b (.inl 1))=⟨[],cy⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ruler : q₃ (flatDividerRuler b)=⟨[],List.replicate 36 false⟩ := by
    change q₃ (b (.inr ⟨16,by decide⟩))=_
    rw [Side ⟨16,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Scratch : q₃ (flatDividerScratch b)=⟨[],[]⟩ := by
    change q₃ (b (.inr ⟨17,by decide⟩))=_
    rw [Side ⟨17,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Output : q₃ (flatDividerOutput b)=⟨[],[]⟩ := by
    change q₃ (b (.inl 2))=_
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ports : FlatDividerReferenceFit b q₃ := by
    refine ⟨congrArg WordHead.past LX,congrArg WordHead.past LY,congrArg WordHead.past Ruler,?_,Scratch,Output⟩
    rw [LX,LY,Ruler]
    rfl
  have Children : FlatDividerChildren b q₃ 9 := by
    intro v
    rw [Samples,LX,LY]
    fin_cases v <;> decide
  have RawValue : flatDividerOriginalValue b q₃=5 := by
    rw [flatDividerOriginalValue,LX,LY]
    decide
  have InitialAux : FlatDividerAuxView finished.parent b q₃ :=
    ⟨F.pop.restored _,fixtureTransportFirstPass (WordBitView (finished.parent.bank (flatDividerScratch b)))
      Scratch.symm (F.pop.restored _),fixtureTransportFirstPass (WordBitView (finished.parent.bank (flatDividerOutput b)))
      Output.symm (F.pop.restored _)⟩
  have KeepOrigin : FlatSweepKeep b finished.parent out.board := by
    refine ⟨Whole.layout,Whole.stack,Whole.depth,?_⟩
    have K := Whole.other
    change ∀ j, j≠flatSweepAccumulator finished.parent.layout → j≠flatSweepDelay finished.parent.layout 0 →
      j≠flatSweepSample finished.parent.layout 0 → out.board.bank j=finished.parent.bank j at K
    rw [F.pop.layout] at K
    exact fun j A D S => K j A (D 0) (S 0)
  have Aux1 := flatDividerAuxTransport KeepOrigin InitialAux
  obtain ⟨shifted,shiftedNum,BR,RR,SV,SK,SL,SM⟩ := mountedToomFlatInterpolationSweep () (()::marked) b q₃ h.stack
    9 34 1 3 (by decide) out.board res Fit View Len0 StartValue
  have Aux4 := flatDividerAuxTransport SK Aux1
  have XB : (q₃ (b (.inl 0))).rest.length≤2*9 := by rw [LX]; decide
  have YB : (q₃ (b (.inl 1))).rest.length≤2*9 := by rw [LY]; decide
  obtain ⟨ready,bit,tail,Rec⟩ := mountedToomFlatThroughDividerFirst () (()::marked) b q₃ h.stack
    9 34 4 5 (by decide) shifted shiftedNum Fit SV (SL.trans Len0) SM Aux4 Ports Children XB YB
  have N : represented id (bit::tail)=80 := by
    have V := Rec.unsigned
    rw [RawValue,show toomFixedDivisor 2=16 by decide] at V
    exact V
  have Sign : signedWordValue (bit::tail)=80 := by
    have V := Rec.signed
    rw [RawValue,show toomFixedDivisor 2=16 by decide] at V
    exact V
  have Low : bit=false := by
    cases bit with
    | false => rfl
    | true =>
      change 1+2*represented id tail=80 at N
      omega
  subst bit
  let width := List.replicate 36 false
  let product := true::false::true::List.replicate 33 false
  have WFit : flatDividerOriginalValue b q₃<2^width.length := by
    rw [RawValue]
    decide
  obtain ⟨norm,NormBit,NormRef,NView,NKeep⟩ := mountedToomFlatFinishNormalization Rec width Ruler Output WFit
  have InputNormLen : (false::tail).length=60 := Rec.width.trans (SL.trans L)
  rw [InputNormLen] at NormBit
  rw [RawValue] at NView
  have KeepOrigin : FlatSweepKeep b finished.parent out.board := by
    refine ⟨Whole.layout,Whole.stack,Whole.depth,?_⟩
    have Q := Whole.other
    change ∀ j, j≠flatSweepAccumulator finished.parent.layout → j≠flatSweepDelay finished.parent.layout 0 →
      j≠flatSweepSample finished.parent.layout 0 → out.board.bank j=finished.parent.bank j at Q
    rw [F.pop.layout] at Q
    exact fun j A D S => Q j A (D 0) (S 0)
  have Origin (u : ToomGlobalRole 2) (AC : u≠flatSweepAccumulator b) (DE : ∀ r, u≠flatSweepDelay b r)
      (SA : ∀ i, u≠flatSweepSample b i) : WordBitView (shifted.bank u) (q₃ u) :=
    fixtureTransportFirstPass (fun r => WordBitView r (q₃ u))
      ((SK.other u AC DE SA).trans (KeepOrigin.other u AC DE SA)) (F.pop.restored u)
  have Start := flatReclaimViewFromNormalize Rec NView NKeep Origin
  have Digits : canonicalBits width.length 5=product := by decide
  rw [Digits] at Start
  have PointWord (v rail : Fin 3) : q₃ (b (toomRolePoint v rail))=rwds rail := by
    have H₀ (r : Fin 3) : q₃ (b (toomRolePoint i r))=rwds r := by
      let u := b (toomRolePoint i r)
      have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b i k (by decide) r)
      have B := toomRoleInactiveUnchanged b j q rwds u (fixtureSiteSeparate b i j (by decide) r)
      have C := toomRoleReattached b p i rwds r
      exact A.trans (B.trans C)
    have H₁ (r : Fin 3) : q₃ (b (toomRolePoint j r))=rwds r := by
      let u := b (toomRolePoint j r)
      have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) r)
      have C := toomRoleReattached b q j rwds r
      exact A.trans C
    have H₂ (r : Fin 3) : q₃ (b (toomRolePoint k r))=rwds r :=
      toomRoleReattached b q₂ k rwds r
    fin_cases v
    · exact H₀ rail
    · exact H₁ rail
    · exact H₂ rail
  have RawCap (r : Fin 3) : eraseCost (rwds r).past (rwds r).rest≤74 := by
    fin_cases r <;> decide
  have SideCap (v : Fin (toomRoleLoanCount 2)) (M : 9 ≤ v.val) (N : v.val ≠ 15) :
      eraseCost (p (b (.inr v))).past (p (b (.inr v))).rest≤74 := by
    have E : p (b (.inr v))=flatFreshChildNestedBank fixtureIdentity h cx cy rr extent (.inr v) := by
      simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply,
        fixtureIdentity,Equiv.refl_symm,Equiv.refl_apply]
    rw [E]
    exact fixtureReclaimNominalSideCap h v M N
  have Cap (v : Fin (toomRoleLoanCount 2)) :
      eraseCost (flatReclaimLoanWord b q₃ width v).past (flatReclaimLoanWord b q₃ width v).rest≤74 := by
    by_cases A : v.val=15 ∨ v.val=17
    · rw [flatReclaimLoanWord,ite_eq_left A]
      decide
    by_cases B : v.val=16
    · rw [flatReclaimLoanWord,ite_eq_right A,ite_eq_left B]
      decide
    rw [flatReclaimLoanWord,ite_eq_right A,ite_eq_right B]
    by_cases C : v.val<9
    · let point : Fin 3 := ⟨v.val%3,by omega⟩
      let rail : Fin 3 := ⟨v.val/3,by omega⟩
      have E : (Sum.inr v : ToomGlobalRole 2)=@toomRolePoint 2 point rail := by
        apply congrArg Sum.inr
        apply Fin.ext
        change v.val=v.val%3+v.val/3*3
        omega
      rw [E,PointWord point rail]
      exact RawCap rail
    · have C₁ := Side v (by omega)
      rw [C₁]
      exact SideCap v (by omega) (fun E => A (Or.inl E))
  obtain ⟨done,D⟩ := mountedToomFlatNonleafReclaim () (()::marked) b q₃ h.stack width product 74 norm.board Start Cap
  have OlderNorm := fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack)
    (NKeep.stack.trans (Rec.keep.stack.trans (SK.stack.trans K.stack))) Older
  have DepthNorm := fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked))
    (NKeep.depth.trans (Rec.keep.depth.trans (SK.depth.trans K.depth))) Depth
  exact ⟨shifted,ready,shiftedNum,tail,norm,done,Rec,NormBit,NView,D,
    fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r h.stack) D.stack OlderNorm,
    fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked)) D.depth DepthNorm⟩

private theorem fixtureOriginalParentRewound (a : ToomRoleLayout 2) (u : ToomGlobalRole 2) :
    (nextBank a u).past=[] := by
  have E : u=a (a.symm u) := (a.apply_symm_apply u).symm
  rw [E]
  simp only [nextBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
  cases a.symm u with
  | inl v => fin_cases v <;> rfl
  | inr v => fin_cases v <;> rfl

private theorem fixtureOuterRawUnaffected (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (raw : Fin 3 → WordHead) (r : Fin 3) :
    routeToomPhysical (toomChildRoleLayout a i) raw (routeToomLoans (toomChildRoleLayout a i) p) (a (.inl r)) = p (a (.inl r)) := by
  let b := toomChildRoleLayout a i
  have P (j : Fin 3) : b (.inl j)=a (toomRolePoint i j) := by simp [b,toomChildRoleLayout,toomRoleSelected]
  change routeToomPhysical b raw (routeToomLoans b p) (a (.inl r)) = _
  cases E : b.symm (a (.inl r)) with
  | inl j =>
    have Y := congrArg b E
    rw [b.apply_symm_apply,P j] at Y
    have X : (Sum.inl r : ToomGlobalRole 2)=toomRolePoint i j := a.injective Y
    cases X
  | inr j =>
    have Y := congrArg b E
    rw [b.apply_symm_apply] at Y
    rw [routeToomPhysical,E,Sum.elim_inr,routeToomLoans,← Y]

private theorem fixtureOuterRawLeft (a : ToomRoleLayout 2) : nextBank a (a (.inl 0))=⟨[],xs⟩ := by
  simp only [nextBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
  rfl

private theorem fixtureOuterRawRight (a : ToomRoleLayout 2) : nextBank a (a (.inl 1))=⟨[],ys⟩ := by
  simp only [nextBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
  rfl

private theorem fixtureOuterPopTransport (cp : ToomPhysicalPorts 2) (product : List Bool)
    (before done : FlatBaseBitBank)
    (C : FlatReclaimReceipt () (()::marked) (toomChildRoleLayout layout (flatOperandFirstPoint hk)) cp
      (toomRoleImage layout (flatOperandFirstPoint hk) (nextBank layout) older) (List.replicate 36 false) product 74 before done)
    (Frame : ContinuationBitView (toomContinuationCodec 2) done.stack (toomRoleImage layout (flatOperandFirstPoint hk) (nextBank layout) older))
    (Depth : ContinuationBitView toomDepthBitCodec done.depth (()::marked)) :
    ∃ (d : Unit → ContinuationBitTape) (scan : FlatBasePopFrame) (parent : FlatBaseBitBank),
      FlatNonleafPopReceipt () marked layout (flatOperandFirstPoint hk) (nextBank layout) older cp product done d scan parent ∧
      flatScheduledBasePopTicks layout (flatOperandFirstPoint hk) (nextBank layout)=568 ∧
      2+1+wordFrameBitReceipt (flatScheduledBasePopTicks layout (flatOperandFirstPoint hk) (nextBank layout))
        (flatScheduledBasePopInput layout (flatOperandFirstPoint hk) (nextBank layout) older)+2 ≤ 1141 ∧
      ChargedSegment (toomFlatTick hk) (flatReclaimReturnedRef () (()::marked) (toomChildRoleLayout layout (flatOperandFirstPoint hk)) cp (toomRoleImage layout (flatOperandFirstPoint hk) (nextBank layout) older) product)
        (flatMountedParentNextRef () marked layout (flatOperandFirstPoint hk) (nextBank layout) older (flatNonleafReturnedRaw (toomChildRoleLayout layout (flatOperandFirstPoint hk)) cp product)) [] 572 ∧
      execute flatBaseResumeBitTick 2 (.readTag d scan)=(.choose 1 parent,[]) ∧
      parent.layout=layout ∧
      parent.bank (layout (toomRolePoint (flatOperandFirstPoint hk) 2))=done.bank ((toomChildRoleLayout layout (flatOperandFirstPoint hk)) (.inl 2)) ∧
      WordBitView (parent.bank (layout (toomRolePoint (flatOperandFirstPoint hk) 2))) ⟨[],product⟩ ∧
      WordBitView (parent.bank (layout (.inl 0))) ⟨[],xs⟩ ∧
      WordBitView (parent.bank (layout (.inl 1))) ⟨[],ys⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked := by
  let i := flatOperandFirstPoint hk
  have OrigStack : ContinuationBitView (toomContinuationCodec 2) before.stack
      (toomRoleImage layout i (nextBank layout) older) :=
    fixtureTransportFirstPass (fun r => ContinuationBitView (toomContinuationCodec 2) r
      (toomRoleImage layout i (nextBank layout) older)) C.stack.symm Frame
  have OrigDepth : ContinuationBitView toomDepthBitCodec before.depth (()::marked) :=
    fixtureTransportFirstPass (fun r => ContinuationBitView toomDepthBitCodec r (()::marked)) C.depth.symm Depth
  obtain ⟨d,scan,parent,P⟩ := mountedToomFlatNonleafPop layout i (nextBank layout) older C OrigStack OrigDepth
    (fixtureOriginalParentRewound layout)
  have Tick : flatScheduledBasePopTicks layout i (nextBank layout)=568 := by
    have H : flatFirstChildFrameRefTicks hk layout (nextBank layout)=569 := rfl
    change flatScheduledBasePopTicks layout i (nextBank layout)+1=569 at H
    omega
  have Bound := P.physicalBound
  unfold flatScheduledBasePopPhysicalBudget at Bound
  rw [Tick] at Bound
  have Ref := P.reference
  unfold flatScheduledBasePopReferenceBudget at Ref
  rw [Tick] at Ref
  have RawLeft : WordBitView (parent.bank (layout (.inl 0))) ⟨[],xs⟩ := by
    have W := P.restored (layout (.inl 0))
    rw [fixtureOuterRawUnaffected] at W
    exact fixtureTransportFirstPass (WordBitView (parent.bank (layout (.inl 0))))
      (fixtureOuterRawLeft layout).symm W
  have RawRight : WordBitView (parent.bank (layout (.inl 1))) ⟨[],ys⟩ := by
    have W := P.restored (layout (.inl 1))
    rw [fixtureOuterRawUnaffected] at W
    exact fixtureTransportFirstPass (WordBitView (parent.bank (layout (.inl 1))))
      (fixtureOuterRawRight layout).symm W
  have HoldOut := P.rawSame 2
  rw [C.layout] at HoldOut
  refine ⟨d,scan,parent,P,Tick,Bound,Ref,P.resume,P.layout,HoldOut,?_,RawLeft,RawRight,P.older,P.depth⟩
  exact P.rawWords 2


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The reclaimed nonleaf really returns to its former width-19
caller on the same board. Exactly one marker is removed, the existing
parent tag is read, and the original literal product is now in the
parent's site-zero slot before the actual sibling-one choice. -/
theorem sameBankNestedNonleafPopWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    let product := true::false::true::List.replicate 33 false
    ∃ (norm : FlatNormalizeState) (done : FlatBaseBitBank) (d : Unit → ContinuationBitTape)
      (scan : FlatBasePopFrame) (parent : FlatBaseBitBank),
      FlatReclaimReceipt () (()::marked) b q₃ h.stack (List.replicate 36 false) product 74 norm.board done ∧
      FlatNonleafPopReceipt () marked layout i (nextBank layout) older q₃ product done d scan parent ∧
      flatScheduledBasePopTicks layout i (nextBank layout)=568 ∧
      2+1+wordFrameBitReceipt (flatScheduledBasePopTicks layout i (nextBank layout))
        (flatScheduledBasePopInput layout i (nextBank layout) older)+2 ≤ 1141 ∧
      ChargedSegment (toomFlatTick hk) (flatReclaimReturnedRef () (()::marked) b q₃ h.stack product)
        (flatMountedParentNextRef () marked layout i (nextBank layout) older (flatNonleafReturnedRaw b q₃ product)) [] 572 ∧
      execute flatBaseResumeBitTick 2 (.readTag d scan)=(.choose 1 parent,[]) ∧
      parent.layout=layout ∧
      parent.bank (layout (toomRolePoint i 2))=done.bank (b (.inl 2)) ∧
      WordBitView (parent.bank (layout (toomRolePoint i 2))) ⟨[],product⟩ ∧
      WordBitView (parent.bank (layout (.inl 0))) ⟨[],xs⟩ ∧
      WordBitView (parent.bank (layout (.inl 1))) ⟨[],ys⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked := by
  intro i j k b h cx cy rr extent p x q q₂ q₃ product
  obtain ⟨shifted,ready,shiftedNum,tail,norm,done,D,NormBit,NView,Reclaim,Frame,Depth⟩ :=
    sameBankNestedReclaimAdmissionWidth19
  obtain ⟨d,scan,parent,Check⟩ := fixtureOuterPopTransport q₃ product norm.board done Reclaim Frame Depth
  exact ⟨norm,done,d,scan,parent,Reclaim,Check⟩


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The actual final base child of the width-18 activation returns on
the width-19 fixture's original bank. The unified physical suffix
then interpolates the three occupied products, divides by 16, wipes
loans, pops the saved outer frame, and picks its true sibling one. -/
theorem sameBankNestedReadbackReturnWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let k := fixtureLastSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b k q₂ x 16
    ∃ (before : FlatScheduledChildTrace) (finished : FlatScheduledBaseTrace) (parent : FlatBaseBitBank),
      FlatScheduledBaseCycleReceipt () (()::marked) b k q₂ h.stack x 16 before finished ∧
      flatScheduledBaseNextRef () (()::marked) b k q₂ h.stack x 16 =
        flatInterpolationTerminalRef () (()::marked) b q₃ h.stack ∧
      FlatReadbackReturnReceipt () marked layout i (nextBank layout) older q₃ 9 34 74 finished.parent parent ∧
      ChargedSegment flatReadbackReturnTick (.terminal flatInterpolationEndCount finished.parent)
        (.resume (.choose 1 parent)) [] 4157 ∧
      ChargedSegment (toomFlatTick hk) (flatInterpolationTerminalRef () (()::marked) b q₃ h.stack)
        (flatMountedParentNextRef () marked layout i (nextBank layout) older
          (flatNonleafReturnedRaw b q₃ (true::false::true::List.replicate 33 false))) [] 2090 ∧
      WordBitView (parent.bank (layout (toomRolePoint i 2))) ⟨[],true::false::true::List.replicate 33 false⟩ ∧
      WordBitView (parent.bank (layout (.inl 0))) ⟨[],xs⟩ ∧
      WordBitView (parent.bank (layout (.inl 1))) ⟨[],ys⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked := by
  intro i j k b h cx cy rr extent p x q q₂ q₃
  let z := true::false::true::List.replicate 31 false
  obtain ⟨before,previous,last,finished,m,o,T,C,F,J,I,H,P₀,P₁,P₂,Move,B,Older,Depth⟩ :=
    sameBankNestedInterpolationFirstColumnWidth19
  clear T C J I Move B Older Depth
  let rwds := flatBaseReturnedRaw x 16
  have Side (v : Fin (toomRoleLoanCount 2)) (N : 9 ≤ v.val) : q₃ (b (.inr v))=p (b (.inr v)) := by
    let u := b (.inr v)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fun r => fixtureInterpolationSideSeparate b k r v N)
    have B := toomRoleInactiveUnchanged b j q rwds u (fun r => fixtureInterpolationSideSeparate b j r v N)
    have D := toomRoleInactiveUnchanged b i p rwds u (fun r => fixtureInterpolationSideSeparate b i r v N)
    exact A.trans (B.trans D)
  have W₀ : q₃ (flatSweepSample b 0)=⟨[],z⟩ :=
    mountedWordBitViewUnique _ _ _ (F.pop.restored _) P₀
  have Product : flatBaseCopyProduct x 16=z := by decide
  have W₁ : q₃ (flatSweepSample b 1)=⟨[],z⟩ := by
    let u := b (toomRolePoint j 2)
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) 2)
    have D := toomRoleReattached b q j rwds 2
    change q₃ u=q₂ u at A
    change q₂ u=⟨[],flatBaseCopyProduct x 16⟩ at D
    exact A.trans (D.trans (congrArg (WordHead.mk []) Product))
  have W₂ : q₃ (flatSweepSample b 2)=⟨[],z⟩ := by
    have H := toomRoleReattached b q₂ k rwds 2
    change q₃ (flatSweepSample b 2)=⟨[],flatBaseCopyProduct x 16⟩ at H
    exact H.trans (congrArg (WordHead.mk []) Product)
  have Samples (v : Fin 3) : (flatSweepMantle b q₃).samples v=⟨[],z⟩ := by
    rw [(flatSweepMantleWords b q₃).1]
    fin_cases v
    · exact W₀
    · exact W₁
    · exact W₂
  have Delays (v : Fin 3) : (flatSweepMantle b q₃).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    rw [(flatSweepMantleWords b q₃).2]
    change q₃ (b (.inr ⟨9+v.val,_⟩)) = _
    rw [Side ⟨9+v.val,by change 9+v.val<21; have := v.isLt; omega⟩ (by change 9 ≤ 9+v.val; omega)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  have Fit : FlatSweepFit b q₃ 9 34 := by
    constructor
    · intro v; rw [Samples]
    · intro v; rw [Delays]
    · intro v; rw [Samples]; decide
    · intro v; rw [Delays]; exact List.length_replicate
  have Raw (r : Fin 3) : q₃ (b (.inl r))=p (b (.inl r)) := by
    let u := b (.inl r)
    have Disjoint (v : Fin (toomPointCount 2)) (rail : Fin 3) : u ≠ b (toomRolePoint v rail) := by
      intro E
      have H : (Sum.inl r : ToomGlobalRole 2)=toomRolePoint v rail := b.injective E
      cases H
    have A := toomRoleInactiveUnchanged b k q₂ rwds u (Disjoint k)
    have B := toomRoleInactiveUnchanged b j q rwds u (Disjoint j)
    have D := toomRoleInactiveUnchanged b i p rwds u (Disjoint i)
    exact A.trans (B.trans D)
  have LX : q₃ (b (.inl 0))=⟨[],cx⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have LY : q₃ (b (.inl 1))=⟨[],cy⟩ := by
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ruler : q₃ (flatDividerRuler b)=⟨[],List.replicate 36 false⟩ := by
    change q₃ (b (.inr ⟨16,by decide⟩))=_
    rw [Side ⟨16,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Scratch : q₃ (flatDividerScratch b)=⟨[],[]⟩ := by
    change q₃ (b (.inr ⟨17,by decide⟩))=_
    rw [Side ⟨17,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Output : q₃ (flatDividerOutput b)=⟨[],[]⟩ := by
    change q₃ (b (.inl 2))=_
    rw [Raw]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have Ports : FlatDividerReferenceFit b q₃ := by
    refine ⟨congrArg WordHead.past LX,congrArg WordHead.past LY,congrArg WordHead.past Ruler,?_,Scratch,Output⟩
    rw [LX,LY,Ruler]
    rfl
  have Children : FlatDividerChildren b q₃ 9 := by
    intro v
    rw [Samples,LX,LY]
    fin_cases v <;> decide
  have RawValue : flatDividerOriginalValue b q₃=5 := by
    rw [flatDividerOriginalValue,LX,LY]
    decide
  let width := List.replicate 36 false
  have PointWord (v rail : Fin 3) : q₃ (b (toomRolePoint v rail))=rwds rail := by
    have H₀ (r : Fin 3) : q₃ (b (toomRolePoint i r))=rwds r := by
      let u := b (toomRolePoint i r)
      have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b i k (by decide) r)
      have B := toomRoleInactiveUnchanged b j q rwds u (fixtureSiteSeparate b i j (by decide) r)
      have C := toomRoleReattached b p i rwds r
      exact A.trans (B.trans C)
    have H₁ (r : Fin 3) : q₃ (b (toomRolePoint j r))=rwds r := by
      let u := b (toomRolePoint j r)
      have A := toomRoleInactiveUnchanged b k q₂ rwds u (fixtureSiteSeparate b j k (by decide) r)
      have C := toomRoleReattached b q j rwds r
      exact A.trans C
    have H₂ (r : Fin 3) : q₃ (b (toomRolePoint k r))=rwds r :=
      toomRoleReattached b q₂ k rwds r
    fin_cases v
    · exact H₀ rail
    · exact H₁ rail
    · exact H₂ rail
  have RawCap (r : Fin 3) : eraseCost (rwds r).past (rwds r).rest≤74 := by
    fin_cases r <;> decide
  have SideCap (v : Fin (toomRoleLoanCount 2)) (M : 9 ≤ v.val) (N : v.val ≠ 15) :
      eraseCost (p (b (.inr v))).past (p (b (.inr v))).rest≤74 := by
    have E : p (b (.inr v))=flatFreshChildNestedBank fixtureIdentity h cx cy rr extent (.inr v) := by
      simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply,
        fixtureIdentity,Equiv.refl_symm,Equiv.refl_apply]
    rw [E]
    exact fixtureReclaimNominalSideCap h v M N
  have Cap (v : Fin (toomRoleLoanCount 2)) :
      eraseCost (flatReclaimLoanWord b q₃ width v).past (flatReclaimLoanWord b q₃ width v).rest≤74 := by
    by_cases A : v.val=15 ∨ v.val=17
    · rw [flatReclaimLoanWord,ite_eq_left A]
      decide
    by_cases B : v.val=16
    · rw [flatReclaimLoanWord,ite_eq_right A,ite_eq_left B]
      decide
    rw [flatReclaimLoanWord,ite_eq_right A,ite_eq_right B]
    by_cases C : v.val<9
    · let point : Fin 3 := ⟨v.val%3,by omega⟩
      let rail : Fin 3 := ⟨v.val/3,by omega⟩
      have E : (Sum.inr v : ToomGlobalRole 2)=@toomRolePoint 2 point rail := by
        apply congrArg Sum.inr
        apply Fin.ext
        change v.val=v.val%3+v.val/3*3
        omega
      rw [E,PointWord point rail]
      exact RawCap rail
    · have C₁ := Side v (by omega)
      rw [C₁]
      exact SideCap v (by omega) (fun E => A (Or.inl E))
  have Zero : q₃ (flatSweepAccumulator b)=⟨[],List.replicate (toomAccumulatorWidth 3 9 34) false⟩ := by
    change q₃ (b (.inr ⟨15,by decide⟩))=_
    rw [Side ⟨15,by decide⟩ (by decide)]
    simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
    rfl
  have E : (q₃ (flatDividerRuler b)).rest=width := congrArg WordHead.rest Ruler
  have Auth : FlatReadbackReturnInput b q₃ 9 34 74 finished.parent := by
    refine ⟨F.pop.layout,F.pop.restored,Zero,Fit,Ports,Children,?_,?_,?_⟩
    · rw [LX]; decide
    · rw [LY]; decide
    · rw [E]; exact Cap
  obtain ⟨parent,Out⟩ := mountedToomFlatReadbackReturn () marked layout i (nextBank layout) older q₃
    9 34 74 finished.parent Auth F.pop.older F.pop.depth (fixtureOriginalParentRewound layout)
  have ProductBits : flatReadbackReturnProduct b q₃=true::false::true::List.replicate 33 false := by
    unfold flatReadbackReturnProduct
    rw [E,RawValue]
    decide
  have Tick : flatScheduledBasePopTicks layout i (nextBank layout)=568 := by
    have H : flatFirstChildFrameRefTicks hk layout (nextBank layout)=569 := rfl
    change flatScheduledBasePopTicks layout i (nextBank layout)+1=569 at H
    omega
  have BR := Out.bitRun
  have Ref := Out.reference
  change ChargedSegment flatReadbackReturnTick (.terminal flatInterpolationEndCount finished.parent)
      (.resume (.choose 1 parent)) [] (flatReadbackReturnPhysicalBudget layout i (nextBank layout)
        (toomAccumulatorWidth 3 9 34) (q₃ (flatDividerRuler b)).rest.length 74) at BR
  change ChargedSegment (toomFlatTick hk) (flatInterpolationTerminalRef () (()::marked) b q₃ h.stack)
    (flatMountedParentNextRef () marked layout i (nextBank layout) older
      (flatNonleafReturnedRaw b q₃ (flatReadbackReturnProduct b q₃))) []
    (flatReadbackReturnReferenceBudget layout i (nextBank layout) (toomAccumulatorWidth 3 9 34)
      (q₃ (flatDividerRuler b)).rest.length 74) at Ref
  unfold flatReadbackReturnPhysicalBudget flatScheduledBasePopPhysicalBudget at BR
  unfold flatReadbackReturnReferenceBudget flatScheduledBasePopReferenceBudget at Ref
  rw [E,Tick] at BR Ref
  rw [ProductBits] at Ref
  have RawLeft : WordBitView (parent.bank (layout (.inl 0))) ⟨[],xs⟩ := by
    have W := Out.restored (layout (.inl 0))
    rw [fixtureOuterRawUnaffected] at W
    exact fixtureTransportFirstPass (WordBitView (parent.bank (layout (.inl 0))))
      (fixtureOuterRawLeft layout).symm W
  have RawRight : WordBitView (parent.bank (layout (.inl 1))) ⟨[],ys⟩ := by
    have W := Out.restored (layout (.inl 1))
    rw [fixtureOuterRawUnaffected] at W
    exact fixtureTransportFirstPass (WordBitView (parent.bank (layout (.inl 1))))
      (fixtureOuterRawRight layout).symm W
  have Return := Out.rawWords 2
  change WordBitView (parent.bank (layout (toomRolePoint i 2))) ⟨[],flatReadbackReturnProduct b q₃⟩ at Return
  rw [ProductBits] at Return
  exact ⟨last,finished,parent,F,H,Out,BR,Ref,Return,RawLeft,RawRight,Out.older,Out.depth⟩

private def nestedProduct : List Bool := true::false::true::List.replicate 33 false
private def nestedRuler : List Bool := List.replicate 36 false

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The prior physically reached width-19 -> width-18 nested nonleaf
is run through the generic returned port. The pop issues from the
actual returned bank, restoring original loans and handing the same
product pair to the actual parent's site-zero result slot. -/
theorem sameBankRealNestedNonleafReattachWidth19 :
    ∃ (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p childPorts : ToomPhysicalPorts 2)
      (older : ToomRoleStack 2) (marks : List Unit) (before done : FlatBaseBitBank)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 2) (parent : ToomBaseSixParentBoard 2),
      FlatReclaimReceipt () (()::marks) (toomChildRoleLayout a i) childPorts (toomRoleImage a i p older)
        nestedRuler nestedProduct 74 before done ∧
      FlatActiveReclaimReceipt (by decide : 0<2) () (()::marks) (toomChildRoleLayout a i) childPorts
        (toomRoleImage a i p older) nestedRuler nestedProduct 74 (flatActiveLegacyBoard before) (flatActiveLegacyBoard done) ∧
      FlatActiveNonleafPopReceipt (by decide : 0<2) () marks a i p older childPorts nestedProduct
        (flatActiveLegacyBoard done) d scan parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d scan)=(.choose 1 parent,[]) ∧
      toomBaseSixPopFrameRefTicks a i p=568 ∧
      2+1+wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)+2≤1141 ∧
      ChargedSegment (toomFlatTick (by decide : 0<2))
        (flatActiveReclaimReturnedRef () (()::marks) (toomChildRoleLayout a i) childPorts
          (toomRoleImage a i p older) nestedProduct)
        (toomBaseSixParentNextRef () marks a i p older (flatActiveReturnedRaw (toomChildRoleLayout a i) childPorts nestedProduct))
        [] 572 ∧
      parent.bank (a (toomRolePoint i 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (parent.bank (a (toomRolePoint i 2))) ⟨[],nestedProduct⟩ ∧
      represented id nestedProduct=5 ∧
      (∀ j, (∀ r, j≠a (toomRolePoint i r)) → WordBitView (parent.bank j) (p j)) ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marks := by
  obtain ⟨_shifted,_ready,_shiftedNum,_tail,norm,done,_D,_Norm,_N,Old,Frame,Depth⟩ :=
    ToomFlatChildPrepFixture.sameBankNestedReclaimAdmissionWidth19
  let a := layout
  let i := flatOperandFirstPoint hk
  let p := nextBank layout
  let marks := marked
  let before := norm.board
  have R : ∀ j, (p j).past=[] := fixtureOriginalParentRewound layout
  have I : nextStackSite i=1 := rfl
  have F : toomBaseSixPopFrameRefTicks a i p=568 := by
    obtain ⟨_,_,_,_,_,_,_,clock,_⟩ := ToomFlatChildPrepFixture.sameBankNestedNonleafPopWidth19
    exact clock
  have Reclaim := flatActiveReclaimLegacyReceipt Old
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatActiveNonleafPop a i p older Reclaim Frame Depth R
  have Resume := P.resume
  rw [I] at Resume
  have Clock :
      2+1+wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)+2≤1141 :=
    P.physicalBound.trans (by rw [toomBaseSixParentPhysicalBudget,F])
  have Ref := P.reference
  rw [F] at Ref
  exact ⟨a,i,p,_,older,marks,before,done,d,f,parent,Old,Reclaim,P,Resume,F,Clock,Ref,
    P.rawSame 2,P.rawWords 2,by decide,fun j H => P.inactive j H,P.older,P.depth⟩

private def nextFixtureLeft : List Bool := canonicalBits 18 6
private def nextFixtureRight : List Bool := canonicalBits 18 3

private theorem nextFixtureDistinct (r s : Fin 3) :
    layout (toomRolePoint flatBaseNextSiblingSite r) ≠ layout (toomRolePoint (flatOperandFirstPoint hk) s) := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (layout.injective E))
  change 1+r.val*3=0+s.val*3 at H
  omega

private theorem nextFixtureOriginalPoint (r : Fin 2) :
    nextBank layout (layout (toomRolePoint flatBaseNextSiblingSite (Fin.castLE (by decide : 2≤3) r))) =
      ⟨[],if r=0 then nextFixtureLeft else nextFixtureRight⟩ := by
  fin_cases r <;> rfl

private theorem nextFixtureOriginalChildRaw (r : Fin 3) :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let b := toomChildRoleLayout layout i
    let h := flatFirstChildCutoffHold hk layout (nextBank layout) older ()
    let cx := true::false::true::List.replicate 15 false
    let cy := true::List.replicate 17 false
    let rr := List.replicate 9 false
    let extent : WordHead := ⟨[],List.replicate 36 false⟩
    let p := flatFreshChildNestedBank b h cx cy rr extent
    let x := true::false::true::List.replicate 14 false
    let q := flatBaseAfterPopPorts b p x 16
    let q₂ := flatInterpolationReturnPorts b j q x 16
    let q₃ := flatInterpolationReturnPorts b fixtureLastSite q₂ x 16
    (q₃ (b (.inl r))).past = [] := by
  intro i j b h cx cy rr extent p x q q₂ q₃
  let u := b (.inl r)
  have D (v : Fin (toomPointCount 2)) (rail : Fin 3) : u≠b (toomRolePoint v rail) :=
    fun E => by
      have H : (Sum.inl r : ToomGlobalRole 2)=toomRolePoint v rail := b.injective E
      cases H
  let rwds := flatBaseReturnedRaw x 16
  have A := toomRoleInactiveUnchanged b fixtureLastSite q₂ rwds u (D fixtureLastSite)
  have B := toomRoleInactiveUnchanged b j q rwds u (D j)
  have C := toomRoleInactiveUnchanged b i p rwds u (D i)
  change q₃ u=q₂ u at A
  change q₂ u=q u at B
  change q u=p u at C
  change (q₃ u).past=[]
  rw [A.trans (B.trans C)]
  change (p (b (.inl r))).past=[]
  simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.symm_apply_apply]
  fin_cases r <;> rfl

private theorem fixtureThirdRailApart (i : Fin (toomPointCount 2)) (I : i.val<2) (r s : Fin 3) :
    layout (toomRolePoint fixtureLastSite r) ≠ layout (toomRolePoint i s) := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (layout.injective E))
  change 2+r.val*3=i.val+s.val*3 at H
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The actual next sibling of the existing width-19 nested return now
performs its own paid nonleaf operand evaluation, not another pop. The
first product is a literal archived continuation word before and after
that evaluation. The new width-18 child has not yet issued a grandchild. -/
theorem sameBankRealNestedNonleafNextOperandsThirdFrameWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let p := nextBank layout
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    ∃ (child q : ToomPhysicalPorts 2) (done parent : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 2)
      (t : FlatRoutedChildTrace 2) (prep : FlatNonleafChildPrepTrace)
      (l : FlatFreshChildLeftTrace) (r : FlatFreshChildRightTrace),
      FlatActiveNonleafPopReceipt hk () marked layout i p older child nestedProduct done d scan parent ∧
      FlatRoutedChildReceipt hk () marked layout j q older parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      flatRoutedChildSource layout j q=x ∧ flatNonleafRightWord (toomChildRoleLayout layout j) q=y ∧
      t.out.phase=.issued false ∧ t.out.phase≠.issued true ∧
      FlatNonleafChildPrepReceipt t.out x y 9 prep ∧
      FlatFreshChildPrepFrameAux prep.issued.board (flatRoutedChildHold () layout j q older) (()::marked)
        ruler (flatNonleafChildExtent x y) ∧
      prep.issued.board.layout=toomChildRoleLayout layout j ∧
      (q (toomChildRoleLayout layout j (.inl 2))).past=[] ∧
      (∀ j, (q j).past=[]) ∧
      q (layout (toomRolePoint i 2))=⟨[],nestedProduct⟩ ∧
      q (toomChildRoleLayout layout j (.inl 2))=⟨[],[]⟩ ∧
      (∀ r : Fin 3, q (flatBasePrefixSlot layout fixtureLastSite r)=p (flatBasePrefixSlot layout fixtureLastSite r)) ∧
      (∃ pre between, toomRoleImage layout j q older =
        pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older)) ∧
      FlatFreshChildLeftReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x ruler (flatNonleafChildExtent x y) prep.issued l ∧
      FlatFreshChildRightReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x y ruler (flatNonleafChildExtent x y) l.rightCopy r ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.left v))) ⟨[],canonicalBits 17 6⟩) ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.right v))) ⟨[],canonicalBits 17 3⟩) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) r.ready.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec r.ready.depth (()::marked) ∧
      flatRoutedChildEnter (.choose ⟨toomPointCount 2,by decide⟩ parent)=none := by
  intro i j p x y ruler
  obtain ⟨_shifted,_ready,_nm,_tail,_norm,done,_D,_N,_Checked,Old,Stack,Depth⟩ :=
    sameBankNestedReclaimAdmissionWidth19
  let b := toomChildRoleLayout layout i
  let h₀ := flatFirstChildCutoffHold hk layout p older ()
  let cx := true::false::true::List.replicate 15 false
  let cy := true::List.replicate 17 false
  let rr := List.replicate 9 false
  let extent : WordHead := ⟨[],List.replicate 36 false⟩
  let p₀ := flatFreshChildNestedBank b h₀ cx cy rr extent
  let x₀ := true::false::true::List.replicate 14 false
  let q₀ := flatBaseAfterPopPorts b p₀ x₀ 16
  let q₁ := flatInterpolationReturnPorts b j q₀ x₀ 16
  let child := flatInterpolationReturnPorts b fixtureLastSite q₁ x₀ 16
  have ParentRewound := fixtureOriginalParentRewound layout
  have Reclaim := flatActiveReclaimLegacyReceipt Old
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatActiveNonleafPop layout i p older Reclaim Stack Depth ParentRewound
  let raw := flatActiveReturnedRaw b child nestedProduct
  have QR : ∀ r, (raw r).past=[] := by
    intro r
    fin_cases r
    · exact nextFixtureOriginalChildRaw 0
    · exact nextFixtureOriginalChildRaw 1
    · rfl
  have HR : (nextStackSite i).val < toomPointCount 2 := by decide
  obtain ⟨t,T,Enter,_Ref⟩ := mountedToomFlatNonleafSuccessor P ParentRewound QR HR
  let q := flatRoutedParentPorts layout i p raw
  change FlatRoutedChildReceipt hk () marked layout j q older parent t at T
  have Select (r : Fin 3) : toomChildRoleLayout layout j (.inl r)=layout (toomRolePoint j r) := by
    simp [toomChildRoleLayout,toomRoleSelected]
  have OldWord (a : Fin 3) : q (layout (toomRolePoint j a))=p (layout (toomRolePoint j a)) :=
    toomRoleInactiveUnchanged layout i p raw _ (nextFixtureDistinct a)
  have X : flatRoutedChildSource layout j q=x := by
    change (q (toomChildRoleLayout layout j (.inl 0))).rest=x
    rw [Select,OldWord]
    exact congrArg WordHead.rest (nextFixtureOriginalPoint 0)
  have Y : flatNonleafRightWord (toomChildRoleLayout layout j) q=y := by
    change (q (toomChildRoleLayout layout j (.inl 1))).rest=y
    rw [Select,OldWord]
    exact congrArg WordHead.rest (nextFixtureOriginalPoint 1)
  have IsNonleaf := T.cutoffPhase
  rw [X] at IsNonleaf
  have Nonleaf : t.out.phase=.issued false := IsNonleaf
  have Same : (flatRoutedChildSource layout j q).length=(flatNonleafRightWord (toomChildRoleLayout layout j) q).length := by
    rw [X,Y]
    rfl
  have Rewound := flatNonleafSuccessorPortsRewound layout i p raw ParentRewound QR
  obtain ⟨w,prep,l,r,Lo,Hi,Pp,Aux,L,R,Cs,Cd,_Branch⟩ :=
    mountedToomFlatRoutedNonleafOperandsFrame2 T Nonleaf Rewound Same
  rw [X] at Lo Hi Pp Aux L R
  rw [Y] at Pp Aux L R
  have Nx : x.length=18 := rfl
  have W : w=9 := by rw [Nx] at Lo Hi; omega
  subst w
  have LP (v : Fin (toomPointCount 2)) : WordBitView (r.ready.bank (flatFanRole r.ready.layout (.left v)))
      ⟨[],canonicalBits 17 6⟩ := by
    have H := L.points v
    rw [← R.leftPoints] at H
    fin_cases v <;> exact H
  have RP (v : Fin (toomPointCount 2)) : WordBitView (r.ready.bank (flatFanRole r.ready.layout (.right v)))
      ⟨[],canonicalBits 17 3⟩ := by
    have H := R.rightPoints v
    fin_cases v <;> exact H
  have A (v : Fin 3) : layout (toomRolePoint i 2)≠toomChildRoleLayout layout j (.inl v) := by
    rw [Select]
    exact (nextFixtureDistinct v 2).symm
  obtain ⟨pre,between,Image⟩ := flatRoutedChildArchivedWord layout j q older _ A
  have Stored : q (layout (toomRolePoint i 2))=⟨[],nestedProduct⟩ :=
    toomRoleReattached layout p i raw 2
  have Blank : q (toomChildRoleLayout layout j (.inl 2))=⟨[],[]⟩ := by
    rw [Select,OldWord]
    change nextBank layout (layout (toomRolePoint flatBaseNextSiblingSite 2))=⟨[],[]⟩
    rfl
  rw [Stored] at Image
  refine ⟨_,q,flatActiveLegacyBoard done,parent,d,f,t,prep,l,r,P,T,Enter,X,Y,Nonleaf,
    (fun yes => by cases Nonleaf.symm.trans yes),Pp,Aux,Pp.layout.trans T.layout,
    Rewound (toomChildRoleLayout layout j (.inl 2)),Rewound,Stored,Blank,
    (fun r => toomRoleInactiveUnchanged layout i p raw _ (fixtureThirdRailApart i (by decide) r)),
    ⟨pre,between,Image⟩,L,R,LP,RP,⟨pre,between,?_⟩,Cd,flatRoutedChildTerminal parent⟩
  rw [← Image]
  exact Cs

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The actual next sibling of the existing width-19 nested return now
performs its own paid nonleaf operand evaluation, not another pop. The
first product is a literal archived continuation word before and after
that evaluation. The new width-18 child has not yet issued a grandchild. -/
theorem sameBankRealNestedNonleafNextOperandsReturnFrameWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let p := nextBank layout
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    ∃ (child q : ToomPhysicalPorts 2) (done parent : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 2)
      (t : FlatRoutedChildTrace 2) (prep : FlatNonleafChildPrepTrace)
      (l : FlatFreshChildLeftTrace) (r : FlatFreshChildRightTrace),
      FlatActiveNonleafPopReceipt hk () marked layout i p older child nestedProduct done d scan parent ∧
      FlatRoutedChildReceipt hk () marked layout j q older parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      flatRoutedChildSource layout j q=x ∧ flatNonleafRightWord (toomChildRoleLayout layout j) q=y ∧
      t.out.phase=.issued false ∧ t.out.phase≠.issued true ∧
      FlatNonleafChildPrepReceipt t.out x y 9 prep ∧
      FlatFreshChildPrepFrameAux prep.issued.board (flatRoutedChildHold () layout j q older) (()::marked)
        ruler (flatNonleafChildExtent x y) ∧
      prep.issued.board.layout=toomChildRoleLayout layout j ∧
      (q (toomChildRoleLayout layout j (.inl 2))).past=[] ∧
      (∀ j, (q j).past=[]) ∧
      q (layout (toomRolePoint i 2))=⟨[],nestedProduct⟩ ∧
      q (toomChildRoleLayout layout j (.inl 2))=⟨[],[]⟩ ∧
      (∃ pre between, toomRoleImage layout j q older =
        pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older)) ∧
      FlatFreshChildLeftReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x ruler (flatNonleafChildExtent x y) prep.issued l ∧
      FlatFreshChildRightReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x y ruler (flatNonleafChildExtent x y) l.rightCopy r ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.left v))) ⟨[],canonicalBits 17 6⟩) ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.right v))) ⟨[],canonicalBits 17 3⟩) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) r.ready.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec r.ready.depth (()::marked) ∧
      flatRoutedChildEnter (.choose ⟨toomPointCount 2,by decide⟩ parent)=none := by
  intro i j p x y ruler
  obtain ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,A,Lay,NW,Rewound,Stored,Blank,_,Image,L,R,LP,RP,Stack,D,S⟩ :=
    sameBankRealNestedNonleafNextOperandsThirdFrameWidth19
  exact ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,A,Lay,NW,Rewound,Stored,Blank,Image,L,R,LP,RP,Stack,D,S⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The actual next sibling of the existing width-19 nested return now
performs its own paid nonleaf operand evaluation, not another pop. The
first product is a literal archived continuation word before and after
that evaluation. The new width-18 child has not yet issued a grandchild. -/
theorem sameBankRealNestedNonleafNextOperandsFrameWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let p := nextBank layout
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    ∃ (child q : ToomPhysicalPorts 2) (done parent : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 2)
      (t : FlatRoutedChildTrace 2) (prep : FlatNonleafChildPrepTrace)
      (l : FlatFreshChildLeftTrace) (r : FlatFreshChildRightTrace),
      FlatActiveNonleafPopReceipt hk () marked layout i p older child nestedProduct done d scan parent ∧
      FlatRoutedChildReceipt hk () marked layout j q older parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      flatRoutedChildSource layout j q=x ∧ flatNonleafRightWord (toomChildRoleLayout layout j) q=y ∧
      t.out.phase=.issued false ∧ t.out.phase≠.issued true ∧
      FlatNonleafChildPrepReceipt t.out x y 9 prep ∧
      FlatFreshChildPrepFrameAux prep.issued.board (flatRoutedChildHold () layout j q older) (()::marked)
        ruler (flatNonleafChildExtent x y) ∧
      prep.issued.board.layout=toomChildRoleLayout layout j ∧
      (q (toomChildRoleLayout layout j (.inl 2))).past=[] ∧
      (∃ pre between, toomRoleImage layout j q older =
        pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older)) ∧
      FlatFreshChildLeftReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x ruler (flatNonleafChildExtent x y) prep.issued l ∧
      FlatFreshChildRightReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x y ruler (flatNonleafChildExtent x y) l.rightCopy r ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.left v))) ⟨[],canonicalBits 17 6⟩) ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.right v))) ⟨[],canonicalBits 17 3⟩) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) r.ready.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec r.ready.depth (()::marked) ∧
      flatRoutedChildEnter (.choose ⟨toomPointCount 2,by decide⟩ parent)=none := by
  intro i j p x y ruler
  obtain ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,A,Lay,NW,_,_,_,Image,L,R,LP,RP,Stack,D,S⟩ :=
    sameBankRealNestedNonleafNextOperandsReturnFrameWidth19
  exact ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,A,Lay,NW,Image,L,R,LP,RP,Stack,D,S⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The actual next sibling of the existing width-19 nested return now
performs its own paid nonleaf operand evaluation, not another pop. The
first product is a literal archived continuation word before and after
that evaluation. The new width-18 child has not yet issued a grandchild. -/
theorem sameBankRealNestedNonleafNextOperandsWidth19 :
    let i := flatOperandFirstPoint hk
    let j := flatBaseNextSiblingSite
    let p := nextBank layout
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    ∃ (child q : ToomPhysicalPorts 2) (done parent : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 2)
      (t : FlatRoutedChildTrace 2) (prep : FlatNonleafChildPrepTrace)
      (l : FlatFreshChildLeftTrace) (r : FlatFreshChildRightTrace),
      FlatActiveNonleafPopReceipt hk () marked layout i p older child nestedProduct done d scan parent ∧
      FlatRoutedChildReceipt hk () marked layout j q older parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      flatRoutedChildSource layout j q=x ∧ flatNonleafRightWord (toomChildRoleLayout layout j) q=y ∧
      t.out.phase=.issued false ∧ t.out.phase≠.issued true ∧
      FlatNonleafChildPrepReceipt t.out x y 9 prep ∧
      FlatFreshChildLeftReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x ruler (flatNonleafChildExtent x y) prep.issued l ∧
      FlatFreshChildRightReceipt (flatRoutedChildHold () layout j q older) (()::marked)
        x y ruler (flatNonleafChildExtent x y) l.rightCopy r ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.left v))) ⟨[],canonicalBits 17 6⟩) ∧
      (∀ v, WordBitView (r.ready.bank (flatFanRole r.ready.layout (.right v))) ⟨[],canonicalBits 17 3⟩) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) r.ready.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec r.ready.depth (()::marked) ∧
      flatRoutedChildEnter (.choose ⟨toomPointCount 2,by decide⟩ parent)=none := by
  intro i j p x y ruler
  obtain ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,_,_,_,_,L,R,LP,RP,A,D,S⟩ :=
    sameBankRealNestedNonleafNextOperandsFrameWidth19
  exact ⟨child,q,done,parent,d,scan,t,prep,l,r,P,T,E,X,Y,N,NB,C,L,R,LP,RP,A,D,S⟩

private theorem fixtureGrandchildrenProduct :
    flatBaseMixedProduct (canonicalBits 17 6) (canonicalBits 17 3)=canonicalBits 34 18 := by decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The actual width-18 successor computes all three grandchildren as
mixed-digit products, physically restores this same nonleaf bank, and
reaches the completed site counter. The outer archived product 5 and
older literal suffix remain on precisely the prior tag carrier. -/
theorem sameBankRealNestedNonleafGrandchildrenThirdFrameWidth19 :
    let j := flatBaseNextSiblingSite
    let a := toomChildRoleLayout layout j
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    let ext := flatNonleafChildExtent x y
    ∃ (q₀ q : ToomPhysicalPorts 2) (right : FlatFreshChildRightTrace)
      (u : ToomBaseSixParentBoard 2) (P T : Nat),
      let h := flatRoutedChildHold () layout j q₀ older
      let p := flatFreshChildNestedBank a h x y ruler ext
      FlatBasePrefixResult hk () (()::marked) a h.stack 0 3 (by decide)
        p q (flatNestedPrefixBoard right.ready) u P T ∧
      ChargedSegment (toomFlatTick hk) (flatFreshChildRightReadyRef h (()::marked) x y ruler ext)
        (flatBasePrefixChooseRef () (()::marked) a q h.stack (flatBasePrefixCount 2 3 (by decide))) [] (2+T) ∧
      (∀ j, (q₀ j).past=[]) ∧
      q₀ (layout (toomRolePoint (flatOperandFirstPoint hk) 2))=⟨[],nestedProduct⟩ ∧
      q₀ (toomChildRoleLayout layout j (.inl 2))=⟨[],[]⟩ ∧
      (∀ r : Fin 3, q₀ (flatBasePrefixSlot layout fixtureLastSite r)=nextBank layout (flatBasePrefixSlot layout fixtureLastSite r)) ∧
      (∀ i, q (flatBasePrefixSlot a i 2)=⟨[],canonicalBits 34 18⟩) ∧
      (∀ i, WordBitView (u.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 34 18⟩) ∧
      (∀ i, ¬ flatBasePrefixReady a q i) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) u.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec u.depth (()::marked) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 2 3 (by decide)) u)=none := by
  intro j a x y ruler ext
  obtain ⟨_child,q₀,_done,_parent,_d,_scan,_t,prep,l,r,_P,_T,_E,_X,_Y,_N,_NB,_C,A,Lay,
    Rewound,ParentRewound,Stored,Blank,Third,Archive,L,R,LP,RP,_A,_D,_S⟩ := sameBankRealNestedNonleafNextOperandsThirdFrameWidth19
  let h := flatRoutedChildHold () layout j q₀ older
  let p := flatFreshChildNestedBank a h x y ruler ext
  obtain ⟨q,u,P,T,_PhysicalGate,_Enter,F,Charge,Stop⟩ :=
    mountedToomFlatNonleafGrandchildren2 h (()::marked) x y ruler ext prep.issued l r A L R Lay
      rfl Rewound (by decide)
  have Product (i : Fin (toomPointCount 2)) : q (flatBasePrefixSlot a i 2) = ⟨[],canonicalBits 34 18⟩ := by
    have H := F.products i (by omega) (by exact i.isLt)
    change q (flatBasePrefixSlot a i 2) = flatBasePrefixProduct a p i at H
    rw [H]
    obtain ⟨X,Y,_⟩ := flatFreshChildNestedSiteWords a h x y ruler ext i
    change p (flatBasePrefixSlot a i 0)=_ at X
    change p (flatBasePrefixSlot a i 1)=_ at Y
    unfold flatBasePrefixProduct
    rw [X,Y]
    have LW := L.points i
    rw [← R.leftPoints] at LW
    have EX := mountedWordBitViewUnique _ _ _ LW (LP i)
    have EY := mountedWordBitViewUnique _ _ _ (R.rightPoints i) (RP i)
    rw [EX,EY]
    exact congrArg (WordHead.mk []) fixtureGrandchildrenProduct
  have Viewed (i : Fin (toomPointCount 2)) :
      WordBitView (u.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 34 18⟩ := by
    rw [← Product i]
    exact F.board.words _
  have Reject (i : Fin (toomPointCount 2)) : ¬ flatBasePrefixReady a q i := by
    intro I
    have Z := I.2
    rw [Product i] at Z
    exact (by decide : canonicalBits 34 18 ≠ []) (congrArg WordHead.rest Z)
  obtain ⟨pre,between,Image⟩ := Archive
  have Stack := F.board.stack
  change ContinuationBitView (toomContinuationCodec 2) u.stack (toomRoleImage layout j q₀ older) at Stack
  rw [Image] at Stack
  exact ⟨q₀,q,r,u,P,T,F,Charge,ParentRewound,Stored,Blank,Third,Product,Viewed,Reject,⟨pre,between,Stack⟩,F.board.depth,Stop⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The actual width-18 successor computes all three grandchildren as
mixed-digit products, physically restores this same nonleaf bank, and
reaches the completed site counter. The outer archived product 5 and
older literal suffix remain on precisely the prior tag carrier. -/
theorem sameBankRealNestedNonleafGrandchildrenReturnFrameWidth19 :
    let j := flatBaseNextSiblingSite
    let a := toomChildRoleLayout layout j
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    let ext := flatNonleafChildExtent x y
    ∃ (q₀ q : ToomPhysicalPorts 2) (right : FlatFreshChildRightTrace)
      (u : ToomBaseSixParentBoard 2) (P T : Nat),
      let h := flatRoutedChildHold () layout j q₀ older
      let p := flatFreshChildNestedBank a h x y ruler ext
      FlatBasePrefixResult hk () (()::marked) a h.stack 0 3 (by decide)
        p q (flatNestedPrefixBoard right.ready) u P T ∧
      ChargedSegment (toomFlatTick hk) (flatFreshChildRightReadyRef h (()::marked) x y ruler ext)
        (flatBasePrefixChooseRef () (()::marked) a q h.stack (flatBasePrefixCount 2 3 (by decide))) [] (2+T) ∧
      (∀ j, (q₀ j).past=[]) ∧
      q₀ (layout (toomRolePoint (flatOperandFirstPoint hk) 2))=⟨[],nestedProduct⟩ ∧
      q₀ (toomChildRoleLayout layout j (.inl 2))=⟨[],[]⟩ ∧
      (∀ i, q (flatBasePrefixSlot a i 2)=⟨[],canonicalBits 34 18⟩) ∧
      (∀ i, WordBitView (u.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 34 18⟩) ∧
      (∀ i, ¬ flatBasePrefixReady a q i) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) u.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec u.depth (()::marked) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 2 3 (by decide)) u)=none := by
  intro j a x y ruler ext
  obtain ⟨q₀,q,right,u,P,T,F,Charge,Rewound,Stored,Blank,_,Product,V,N,S,D,Stop⟩ :=
    sameBankRealNestedNonleafGrandchildrenThirdFrameWidth19
  exact ⟨q₀,q,right,u,P,T,F,Charge,Rewound,Stored,Blank,Product,V,N,S,D,Stop⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The actual width-18 successor computes all three grandchildren as
mixed-digit products, physically restores this same nonleaf bank, and
reaches the completed site counter. The outer archived product 5 and
older literal suffix remain on precisely the prior tag carrier. -/
theorem sameBankRealNestedNonleafGrandchildrenWidth19 :
    let j := flatBaseNextSiblingSite
    let a := toomChildRoleLayout layout j
    let x := nextFixtureLeft
    let y := nextFixtureRight
    let ruler := List.replicate 9 false
    let ext := flatNonleafChildExtent x y
    ∃ (q₀ q : ToomPhysicalPorts 2) (right : FlatFreshChildRightTrace)
      (u : ToomBaseSixParentBoard 2) (P T : Nat),
      let h := flatRoutedChildHold () layout j q₀ older
      let p := flatFreshChildNestedBank a h x y ruler ext
      FlatBasePrefixResult hk () (()::marked) a h.stack 0 3 (by decide)
        p q (flatNestedPrefixBoard right.ready) u P T ∧
      ChargedSegment (toomFlatTick hk) (flatFreshChildRightReadyRef h (()::marked) x y ruler ext)
        (flatBasePrefixChooseRef () (()::marked) a q h.stack (flatBasePrefixCount 2 3 (by decide))) [] (2+T) ∧
      (∀ i, WordBitView (u.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 34 18⟩) ∧
      (∀ i, ¬ flatBasePrefixReady a q i) ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 2) u.stack
        (pre++nestedProduct.map WordFrameCell.data++
          (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout layout,j⟩::older))) ∧
      ContinuationBitView toomDepthBitCodec u.depth (()::marked) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 2 3 (by decide)) u)=none := by
  intro j a x y ruler ext
  obtain ⟨q₀,q,right,u,P,T,F,Charge,_,_,_,_,V,N,S,D,Stop⟩ :=
    sameBankRealNestedNonleafGrandchildrenReturnFrameWidth19
  exact ⟨q₀,q,right,u,P,T,F,Charge,V,N,S,D,Stop⟩

private theorem fixtureSecondNonleafEvaluation (i : Fin (toomPointCount 2)) :
    represented id (canonicalBits 34 18)=
      represented id (toomNodeWord 9 2 i.val nextFixtureLeft)*
        represented id (toomNodeWord 9 2 i.val nextFixtureRight) := by
  fin_cases i <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The second actual width-18 nonleaf returns its normalized 36-bit
product 18 to site one of the original width-19 caller. The earlier
site's literal 5 remains in its original physical pair, and the same
older continuation and depth are restored before site two. -/
theorem sameBankRealNestedSecondNonleafThirdFrameWidth19 :
    let j := flatBaseNextSiblingSite
    let a := toomChildRoleLayout layout j
    let ruler := List.replicate 36 false
    let product := canonicalBits 36 18
    ∃ (q₀ q : ToomPhysicalPorts 2) (u seek first : ToomBaseSixParentBoard 2) (bit : Bool) (tail : List Bool)
      (out : FlatMountedNormalizeState 2) (done : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 2) (parent : ToomBaseSixParentBoard 2),
      FlatNonleafPrefixNormalizeReceipt hk () (()::marked) a q (toomRoleImage layout j q₀ older)
        9 34 ruler u seek first bit tail out ∧
      (∀ i, (flatBaseReadbackBank a q).samples i=⟨[],canonicalBits 34 18⟩) ∧
      signedWordValue (bit::tail)=288 ∧
      (∀ x, (q₀ x).past=[]) ∧
      q₀ (layout (toomRolePoint (flatOperandFirstPoint hk) 2))=⟨[],nestedProduct⟩ ∧
      (∀ r : Fin 3, q₀ (flatBasePrefixSlot layout fixtureLastSite r)=nextBank layout (flatBasePrefixSlot layout fixtureLastSite r)) ∧
      FlatActiveReclaimReceipt hk () (()::marked) a q (toomRoleImage layout j q₀ older) ruler product
        (flatActiveReclaimCap a q ruler) out.board done ∧
      FlatActiveNonleafPopReceipt hk () marked layout j q₀ older q product done d f parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose 2 parent,[]) ∧
      parent.bank (layout (toomRolePoint j 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (parent.bank (layout (toomRolePoint j 2))) ⟨[],product⟩ ∧
      WordBitView (parent.bank (layout (toomRolePoint (flatOperandFirstPoint hk) 2))) ⟨[],nestedProduct⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked ∧
      flatBaseReadbackEnter (.choose (nextStackSite j) parent)=none := by
  intro j a ruler product
  obtain ⟨q₀,q,r,u,P,T,F,_Ref,Rewound,Stored,Blank,Third,Products,_View,_Reject,_Stack,_D,_Stop⟩ :=
    sameBankRealNestedNonleafGrandchildrenThirdFrameWidth19
  let h := flatRoutedChildHold () layout j q₀ older
  let r₀ := List.replicate 9 false
  let ext := flatNonleafChildExtent nextFixtureLeft nextFixtureRight
  let p := flatFreshChildNestedBank a h nextFixtureLeft nextFixtureRight r₀ ext
  obtain ⟨Raw,Common⟩ := flatNestedPrefixReadbackStable2 F
  obtain ⟨XL,YL,OL,SL,RL,ZL,DL⟩ := flatNestedReadbackInitialWords2 a h nextFixtureLeft nextFixtureRight r₀ ext
  have B : h.product=⟨[],[]⟩ := Blank
  have X : q (a (.inl 0))=⟨[],nextFixtureLeft⟩ := (Raw 0).trans XL
  have Y : q (a (.inl 1))=⟨[],nextFixtureRight⟩ := (Raw 1).trans YL
  have Clean : FlatFullReadbackClean a q :=
    ⟨(Common ⟨17,by decide⟩ (by decide)).trans SL,(Raw 2).trans (OL.trans B)⟩
  have Ru : q (flatFullReadbackRuler a)=⟨[],ruler⟩ := (Common ⟨16,by decide⟩ (by decide)).trans RL
  have Zero : q (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount 2) 9 34) false⟩ :=
    (Common ⟨15,by decide⟩ (by decide)).trans ZL
  have Delay (v : Fin (toomPointCount 2)) :
      (flatBaseReadbackBank a q).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    have H := Common ⟨9+v.val,by have I : v.val<3 := v.isLt; change 9+v.val<21; omega⟩ (by change 9≤9+v.val; omega)
    change q (flatSignedSweepDelay a v)=p (flatSignedSweepDelay a v) at H
    exact H.trans (DL v)
  have Samples (v : Fin (toomPointCount 2)) :
      (flatBaseReadbackBank a q).samples v=⟨[],canonicalBits 34 18⟩ := by
    rw [flatBaseReadbackOrdered]
    exact Products v
  have Fit : FlatSignedSweepFit a q 9 34 := by
    constructor
    · intro v
      change ((flatBaseReadbackBank a q).samples v).past=[]
      rw [Samples]
    · intro v
      change ((flatBaseReadbackBank a q).delays v).past=[]
      rw [Delay]
    · intro v
      change ((flatBaseReadbackBank a q).samples v).rest.length≤34
      rw [Samples]
      exact (canonicalBits_length _ _).le
    · intro v
      change ((flatBaseReadbackBank a q).delays v).rest.length=9*v.val
      rw [Delay]
      exact List.length_replicate
  have C : FlatFullReadbackChildren a q 9 := by
    intro v
    change represented id ((flatBaseReadbackBank a q).samples v).rest=_
    rw [Samples,X,Y]
    exact fixtureSecondNonleafEvaluation v
  have XLen : (q (a (.inl 0))).rest.length≤2*9 := by rw [X]; decide
  have YLen : (q (a (.inl 1))).rest.length≤2*9 := by rw [Y]; decide
  have Width : ruler.length=(q (a (.inl 0))).rest.length+(q (a (.inl 1))).rest.length := by rw [X,Y]; rfl
  obtain ⟨seek,first,bit,tail,out,N⟩ :=
    mountedToomFlatNonleafPrefixNormalize (m:=2) F (by decide) 9 34 ruler Fit C Clean Zero XLen YLen Ru Width
  obtain ⟨done,d,f,parent,E,V⟩ := mountedToomFlatNonleafPrefixReattach N Rewound
  have Num := (flatFullReadbackNumeratorValue hk a q 9 (bit::tail) C XLen YLen N.sweep.full).1
  rw [X,Y] at Num
  have NumExact : signedWordValue (bit::tail)=288 := Num.trans (by decide)
  have Eval : flatMountedNormalizeProduct a q=18 := by rw [flatMountedNormalizeProduct,X,Y]; decide
  change FlatActiveReclaimReceipt hk () (()::marked) a q (toomRoleImage layout j q₀ older)
    ruler (canonicalBits ruler.length (flatMountedNormalizeProduct a q)) (flatActiveReclaimCap a q ruler) out.board done at E
  change FlatActiveNonleafPopReceipt hk () marked layout j q₀ older q
    (canonicalBits ruler.length (flatMountedNormalizeProduct a q)) done d f parent at V
  rw [Eval] at E V
  have Resume := V.resume
  have Next : nextStackSite j=2 := rfl
  rw [Next] at Resume
  have Archive := V.inactive (layout (toomRolePoint (flatOperandFirstPoint hk) 2))
    (fun s => (nextFixtureDistinct s 2).symm)
  rw [Stored] at Archive
  have NotYet := flatBaseReadbackNonterminal (nextStackSite j) parent (by decide)
  exact ⟨q₀,q,u,seek,first,bit,tail,out,done,d,f,parent,N,Samples,NumExact,Rewound,Stored,Third,E,V,Resume,V.rawSame 2,V.rawWords 2,
    Archive,V.older,V.depth,NotYet⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The second actual width-18 nonleaf returns its normalized 36-bit
product 18 to site one of the original width-19 caller. The earlier
site's literal 5 remains in its original physical pair, and the same
older continuation and depth are restored before site two. -/
theorem sameBankRealNestedSecondNonleafReturnWidth19 :
    let j := flatBaseNextSiblingSite
    let a := toomChildRoleLayout layout j
    let ruler := List.replicate 36 false
    let product := canonicalBits 36 18
    ∃ (q₀ q : ToomPhysicalPorts 2) (u seek first : ToomBaseSixParentBoard 2) (bit : Bool) (tail : List Bool)
      (out : FlatMountedNormalizeState 2) (done : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 2) (parent : ToomBaseSixParentBoard 2),
      FlatNonleafPrefixNormalizeReceipt hk () (()::marked) a q (toomRoleImage layout j q₀ older)
        9 34 ruler u seek first bit tail out ∧
      (∀ i, (flatBaseReadbackBank a q).samples i=⟨[],canonicalBits 34 18⟩) ∧
      signedWordValue (bit::tail)=288 ∧
      FlatActiveReclaimReceipt hk () (()::marked) a q (toomRoleImage layout j q₀ older) ruler product
        (flatActiveReclaimCap a q ruler) out.board done ∧
      FlatActiveNonleafPopReceipt hk () marked layout j q₀ older q product done d f parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose 2 parent,[]) ∧
      parent.bank (layout (toomRolePoint j 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (parent.bank (layout (toomRolePoint j 2))) ⟨[],product⟩ ∧
      WordBitView (parent.bank (layout (toomRolePoint (flatOperandFirstPoint hk) 2))) ⟨[],nestedProduct⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked ∧
      flatBaseReadbackEnter (.choose (nextStackSite j) parent)=none := by
  intro j a ruler product
  obtain ⟨q₀,q,u,seek,first,bit,tail,out,done,d,f,parent,N,Samples,Num,_,_,_,E,V,Resume,Same,Word,Archive,S,D,Stop⟩ :=
    sameBankRealNestedSecondNonleafThirdFrameWidth19
  exact ⟨q₀,q,u,seek,first,bit,tail,out,done,d,f,parent,N,Samples,Num,E,V,Resume,Same,Word,Archive,S,D,Stop⟩

private def fixtureThirdLeft : List Bool := canonicalBits 18 7
private def fixtureThirdRight : List Bool := canonicalBits 18 5

private theorem fixtureThirdInitial (r : Fin 3) :
    nextBank layout (flatBasePrefixSlot layout fixtureLastSite r)=
      (match r.val with | 0 => ⟨[],fixtureThirdLeft⟩ | 1 => ⟨[],fixtureThirdRight⟩ | _ => ⟨[],[]⟩) := by
  fin_cases r <;> rfl

private def fixtureOuterSample (i : Fin (toomPointCount 2)) : Nat :=
  match i.val with | 0 => 5 | 1 => 18 | _ => 35

private theorem fixtureOuterOrdered (p : ToomPhysicalPorts 2)
    (X : p (flatBasePrefixSlot layout (flatOperandFirstPoint hk) 2)=⟨[],canonicalBits 36 5⟩)
    (Y : p (flatBasePrefixSlot layout flatBaseNextSiblingSite 2)=⟨[],canonicalBits 36 18⟩)
    (Z : p (flatBasePrefixSlot layout fixtureLastSite 2)=⟨[],canonicalBits 36 35⟩) :
    ∀ i, (flatBaseReadbackBank layout p).samples i=⟨[],canonicalBits 36 (fixtureOuterSample i)⟩ := by
  intro i
  rw [flatBaseReadbackOrdered]
  fin_cases i <;> first | exact X | exact Y | exact Z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- Site two actually executes the same nonleaf route for 7 and 5,
returning 35 without changing the prior 5 and 18 physical result lanes.
The ordered outer board reaches its true terminal chooser with the
original older frame and unary depth. No outer interpolation runs. -/
theorem sameBankRealNestedThirdNonleafTerminalWidth19 :
    let i := fixtureLastSite
    let j := flatBaseNextSiblingSite
    let three := flatBaseReadbackEnd 2
    ∃ (p q : ToomPhysicalPorts 2) (before done parent : ToomBaseSixParentBoard 2)
      (d₀ : Unit → ContinuationBitTape) (f₀ : ToomBaseSixPopFrame 2)
      (t : FlatRoutedChildTrace 2) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 2),
      execute toomBaseSixResumeTick 2 (.readTag d₀ f₀)=(.choose (flatRoutedChildCount i) before,[]) ∧
      FlatRoutedChildReceipt hk () marked layout i p older before t ∧
      p (flatBasePrefixSlot layout i 0)=⟨[],fixtureThirdLeft⟩ ∧
      p (flatBasePrefixSlot layout i 1)=⟨[],fixtureThirdRight⟩ ∧
      t.out.phase=.issued false ∧
      FlatActiveNonleafPopReceipt hk () marked layout i p older q (canonicalBits 36 35) done d f parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose three parent,[]) ∧
      parent.bank (layout (toomRolePoint i 2))=done.bank (done.layout (.inl 2)) ∧
      (∀ i, WordBitView (parent.bank (layout (toomRolePoint i 2))) ⟨[],canonicalBits 36 (fixtureOuterSample i)⟩) ∧
      WordBitView (before.bank (layout (toomRolePoint (flatOperandFirstPoint hk) 2))) ⟨[],canonicalBits 36 5⟩ ∧
      WordBitView (before.bank (layout (toomRolePoint j 2))) ⟨[],canonicalBits 36 18⟩ ∧
      FlatBasePrefixOwned layout (flatBasePrefixUpdate layout p i) older marked parent ∧
      ContinuationBitView (toomContinuationCodec 2) parent.stack older ∧
      ContinuationBitView toomDepthBitCodec parent.depth marked ∧
      flatBaseReadbackEnter (.choose three parent)=some ⟨.terminal,parent⟩ ∧
      flatRoutedChildEnter (.choose three parent)=none := by
  intro i j three
  obtain ⟨q₀,q,_u,_seek,_first,_bit,_tail,_out,_done,d₀,f₀,before,N,_Samples,_Num,Rewound,Stored,Third,_E,V,Resume,
    _Same,_Word,_Archive,_S,_D,_Stop⟩ := sameBankRealNestedSecondNonleafThirdFrameWidth19
  let raw := flatActiveReturnedRaw (toomChildRoleLayout layout j) q (canonicalBits 36 18)
  let p := flatRoutedParentPorts layout j q₀ raw
  have RawPast (r : Fin 3) : (raw r).past=[] := by
    fin_cases r
    · exact N.readback.owned.rewound _
    · exact N.readback.owned.rewound _
    · rfl
  have Owned : FlatBasePrefixOwned layout p older marked before :=
    ⟨V.layout,V.restored,flatBasePrefixReattachedRewound layout j q₀ raw Rewound RawPast,V.older,V.depth⟩
  have ThirdNow (r : Fin 3) : p (flatBasePrefixSlot layout i r)=nextBank layout (flatBasePrefixSlot layout i r) :=
    (toomRoleInactiveUnchanged layout j q₀ raw _ (fixtureThirdRailApart j (by decide) r)).trans (Third r)
  have X : p (flatBasePrefixSlot layout i 0)=⟨[],fixtureThirdLeft⟩ := (ThirdNow 0).trans (fixtureThirdInitial 0)
  have Y : p (flatBasePrefixSlot layout i 1)=⟨[],fixtureThirdRight⟩ := (ThirdNow 1).trans (fixtureThirdInitial 1)
  have Z : p (flatBasePrefixSlot layout i 2)=⟨[],[]⟩ := (ThirdNow 2).trans (fixtureThirdInitial 2)
  obtain ⟨t,_prep,_l,_r,child,_s,_seek',_first',_P,_T,_bit',_tail',_norm,done,d,f,parent,
    Routed,Issued,_Prep,_L,_R,_OperandRef,_Gate,_Prefix,_PrefixRef,_Norm,_Reclaim,Pop,Returned⟩ :=
    mountedToomFlatNonleafSibling18 () marked layout i p older before Owned (by rw [X]; rfl) (by rw [Y]; rfl) Z
  have Product : flatBaseMixedProduct (p (flatBasePrefixSlot layout i 0)).rest (p (flatBasePrefixSlot layout i 1)).rest =
      canonicalBits 36 35 := by rw [X,Y]; decide
  rw [Product] at Pop
  let p' := flatBasePrefixUpdate layout p i
  have FirstProduct : p (flatBasePrefixSlot layout (flatOperandFirstPoint hk) 2)=⟨[],canonicalBits 36 5⟩ :=
    (toomRoleInactiveUnchanged layout j q₀ raw _ (fun r => (nextFixtureDistinct r 2).symm)).trans Stored
  have SecondProduct : p (flatBasePrefixSlot layout j 2)=⟨[],canonicalBits 36 18⟩ :=
    toomRoleReattached layout q₀ j raw 2
  have FirstNow : p' (flatBasePrefixSlot layout (flatOperandFirstPoint hk) 2)=⟨[],canonicalBits 36 5⟩ := by
    unfold p' flatBasePrefixUpdate
    have Apart : flatBasePrefixSlot layout (flatOperandFirstPoint hk) 2≠flatBasePrefixSlot layout i 2 :=
      (fixtureThirdRailApart (flatOperandFirstPoint hk) (by decide) 2 2).symm
    rw [ite_eq_right Apart]
    exact FirstProduct
  have SecondNow : p' (flatBasePrefixSlot layout j 2)=⟨[],canonicalBits 36 18⟩ := by
    unfold p' flatBasePrefixUpdate
    have Apart : flatBasePrefixSlot layout j 2≠flatBasePrefixSlot layout i 2 :=
      (fixtureThirdRailApart j (by decide) 2 2).symm
    rw [ite_eq_right Apart]
    exact SecondProduct
  have ThirdProduct : p' (flatBasePrefixSlot layout i 2)=⟨[],canonicalBits 36 35⟩ := by
    unfold p' flatBasePrefixUpdate flatBasePrefixProduct
    rw [ite_eq_left rfl,Product]
  have Slots := fixtureOuterOrdered p' FirstNow SecondNow ThirdProduct
  have Words (v : Fin (toomPointCount 2)) :
      WordBitView (parent.bank (layout (toomRolePoint v 2))) ⟨[],canonicalBits 36 (fixtureOuterSample v)⟩ := by
    rw [← Slots v,flatBaseReadbackOrdered]
    exact Returned.words _
  have Done := Pop.resume
  have Tag : nextStackSite i=three := rfl
  rw [Tag] at Done
  have R := mountedToomFlatBaseReadback hk () marked layout p' older parent Returned
  have Prior0 := Owned.words (flatBasePrefixSlot layout (flatOperandFirstPoint hk) 2)
  have Prior1 := Owned.words (flatBasePrefixSlot layout j 2)
  rw [FirstProduct] at Prior0
  rw [SecondProduct] at Prior1
  exact ⟨p,child,before,done,parent,d₀,f₀,t,d,f,Resume,Routed,X,Y,Issued,Pop,Done,Pop.rawSame 2,Words,
    Prior0,Prior1,Returned,Pop.older,Pop.depth,R.enter,flatRoutedChildTerminal parent⟩

end ToomFlatChildPrepFixture
