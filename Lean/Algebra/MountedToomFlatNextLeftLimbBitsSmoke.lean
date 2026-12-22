import FactorizationAlgebra.MountedToomFlatNextLeftLimbBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNextLeftLimbFixture

private theorem hk : 0 < (3 : Nat) := by decide
private theorem hk₂ : 1 < (3 : Nat) := by decide
private def left0 : ToomRawTarget 3 := .left ⟨0,by decide⟩
private def parked : ToomGlobalRole 3 := toomRolePark 0
private def scratchPark : ToomGlobalRole 3 := toomRolePark 1
private def delayPark : ToomGlobalRole 3 := toomRolePark 2
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    ((Equiv.swap (.inr (flatFanLoan left0)) parked).trans
      ((Equiv.swap (.inr (flatOperandScratchSlot 3)) scratchPark).trans
        (Equiv.swap (flatOperandDelayRole (Equiv.refl (ToomGlobalRole 3))) delayPark)))
private def older : ToomRoleStack 3 := [.data false]
private def marked : List Unit := [()]
private def chunk : List Bool := true::List.replicate 12 false
private def middle : List Bool := false::true::List.replicate 11 false
private def top : List Bool := true::true::List.replicate 10 false
private def remaining : List Bool := middle++top
private def xs : List Bool := chunk++remaining
private def ys : List Bool := true::List.replicate 37 false
private def ruler : List Bool := List.replicate 13 false
private def extent : List Bool := List.replicate 76 false
private def hold : ToomCutoffHold Unit 3 :=
  ⟨((),toomRoleBlankLoans 3),⟨[],ys⟩,⟨[],[]⟩,layout,older⟩
private def fixed : ToomRawFixed Unit 3 :=
  ⟨(),fun _ => ⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,blankToomCallRails,[]⟩
private def bitsBank (j : ToomGlobalRole 3) := wordBitMount (flatCutoffWords hold ⟨[],xs⟩ j)
private def stack := continuationBitMount (toomContinuationCodec 3) older
private def depth := continuationBitMount toomDepthBitCodec marked
private def cutStart : FlatCutoffBitState 3 (toomRecursiveCutoff 3) := flatCutoffBitStart layout bitsBank stack depth

private def leftPrefix : Nat → ToomWidthState 3 → Bool
  | 0,_ => true
  | n+1,w => match w.phase with | .left _ => leftPrefix n (toomWidthTick w).1 | _ => false

private theorem leftPrefixAll (xs p : List Bool) (r : Fin 3) (y limb extent : WordHead) :
    leftPrefix (xs.length+1) ⟨.left r,⟨p,xs⟩,y,limb,extent⟩ = true := by
  induction xs generalizing p r limb extent with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    change leftPrefix (bs.length+1) (toomWidthTick
      (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 3)).1 = true
    by_cases C : r.val+1=3
    · let i : Fin 3 := ⟨0,hk⟩
      let l : WordHead := ⟨false::limb.past,limb.rest.tail⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 3) =
          (⟨.left i,⟨b::p,bs⟩,y,l,e⟩,[]) := by simp only [toomWidthTick,dite_eq_left C]; rfl
      rw [E]
      exact ih (b::p) i l e
    · let i : Fin 3 := ⟨r.val+1,by have := r.isLt; omega⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState 3) =
          (⟨.left i,⟨b::p,bs⟩,y,limb,e⟩,[]) := by simp only [toomWidthTick,dite_eq_right C]; rfl
      rw [E]
      exact ih (b::p) i limb e

private theorem leftPrefixView (n : Nat) (s : FlatRawLeftBitState 3) (w : ToomWidthState 3)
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

private theorem sameTailHandoff {u : FlatRawLeftBitState 3} {t : FlatRawTailBitState 3}
    (H : flatRawTailEnter u = some t) : t.layout = u.layout ∧ t.bank = u.bank ∧ t.stack = u.stack ∧ t.depth = u.depth := by
  rcases u with ⟨p,a,b,z,d⟩
  cases p with
  | left _ => contradiction
  | right =>
    simp only [flatRawTailEnter,Option.some.injEq] at H
    subst t
    exact ⟨rfl,rfl,rfl,rfl⟩


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- Physically reachable prefix of the width-38 case. The one mounted
raw input actually selects nonleaf at cutoff 37, creates a width-13
ruler, and computes the first two left limbs without a remount. -/
theorem sameBankArity3SecondLimb38 :
    let j := flatSecondLimbIndex hk₂
    let i := flatOperandFirstPoint hk
    ∃ (c m : Nat) (cut : FlatCutoffBitState 3 (toomRecursiveCutoff 3)) (left : FlatRawLeftBitState 3)
      (tail : FlatRawTailBitState 3) (fan fanOut : FlatFanBitState 3)
      (opStart opOut : FlatOperandBitState 3) (begin final : FlatFirstLimbBitState 3)
      (eraseStart clean : FlatLimbEraseBitState 3) (laterStart laterOut : FlatOperandBitState 3)
      (issued : FlatLaterOperandIssue 3 j i) (endBoard : FlatOperandBitState 3),
      execute (flatCutoffBitTick true) c cutStart=(cut,[]) ∧
      cut.phase=.issued false ∧ flatRawLeftEnter hk cut=some left ∧ left.bank=cut.bank ∧
      (∃ start, flatRawTailEnter (execute flatRawLeftBitTick 39 left).1=some start ∧
        execute (flatRawTailBitTick true) m start=(tail,[])) ∧
      flatFanEnter tail=some fan ∧
      execute flatFanIngressBitTick (flatFanIngressBitBudget 3 ruler.length) ⟨.run,fan⟩=(⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩=some opStart ∧ opStart.bank=fanOut.bank ∧
      execute flatOperandBitTick (flatOperandIngressBitBudget ruler.length) opStart=(opOut,[]) ∧
      flatFirstLimbEnter opOut=some begin ∧ begin.bank=opOut.bank ∧
      ChargedSegment flatFirstLimbBitTick begin final [] (flatFirstLimbBitBudget 3 (toomPointWidth ruler.length 3)) ∧
      flatLimbEraseEnter final=some eraseStart ∧ eraseStart.bank=final.bank ∧
      execute flatLimbEraseBitTick (3*ruler.length+4) eraseStart=(clean,[]) ∧
      flatLimbWindowEnter clean=some laterStart ∧ laterStart.bank=clean.bank ∧
      execute flatOperandBitTick (3*ruler.length+5) laterStart=(laterOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,laterOut⟩=(issued,[]) ∧
      issued.active=true ∧ issued.board=laterOut ∧
      ChargedSegment flatLaterSitesTick (⟨.pass i issued.phase,issued.board⟩ : FlatLaterSites 3 j)
        ⟨.site (flatNextLeftEnd 3),endBoard⟩ [] 649 ∧
      ChargedSegment (toomFlatTick hk)
        (flatSecondLimbSignedEntry hk₂ layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPrefixSite ruler.length xs j (flatNextLeftEnd 3)
            (flatNextLeftPorts ruler xs 2))) [] 329 ∧
      FlatNextLeftLimbView endBoard ruler xs j ∧
      endBoard.layout=layout ∧ endBoard.stack=stack ∧ endBoard.depth=depth ∧
      WordBitView (endBoard.bank (layout (.inl 1))) ⟨[],ys⟩ := by
  intro j i
  have M (j : ToomGlobalRole 3) : WordBitView (bitsBank j) (flatCutoffWords hold ⟨[],xs⟩ j) :=
    wordBitMount_view _
  obtain ⟨_,c,cut,_,Cut,Flag,CutP,W,C,D⟩ :=
    mountedToomFlatCutoffBits hk hold marked xs bitsBank stack depth M
      (continuationBitMount_view _ _) (continuationBitMount_view _ _)
  have CutL : cut.layout = layout := CutP.layout
  have Flag' : cut.phase = .issued false := Flag
  obtain ⟨left,_,_,Left,_,LV,LL,LB,LC,LD⟩ :=
    flatRawLeftBitIngress hk hold marked ⟨[],xs⟩ cut Flag' CutL W C D
  let init := flatRawLeftInitialWord hk hold ⟨[],xs⟩
  let mid := (execute flatRawLeftBitTick 39 left).1
  have Lsafe : leftPrefix 39 init = true :=
    leftPrefixAll xs [] ⟨0,hk⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩
  have Lview : FlatRawLeftBitView mid (rawWidthRightCut 3 hk xs ys) :=
    leftPrefixView 39 left init LV Lsafe
  have Lpres := flatRawLeftBitPreserved left 39
  have KY : WordBitView (left.bank (flatRawWidthSelect left.layout 1)) ⟨[],ys⟩ := by
    rw [LB,LL]
    have R : flatCutoffWords hold ⟨[],xs⟩ (flatRawWidthSelect layout 1) = ⟨[],ys⟩ := rfl
    rw [← R]
    exact W _
  have Ktarget (t : ToomRawTarget 3) : WordBitView (left.bank (flatFanRole left.layout t)) ⟨[],[]⟩ := by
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
  have Wlo' : 38 ≤ 3*w := Wlo
  have Whi' : 3*w < 41 := Whi
  have W13 : w=13 := by omega
  subst w
  have keepTargets := flatFanTargetsRetained left mid start tail (fun _ => ⟨[],[]⟩)
    Lpres TailEnter TPreserve Ktarget
  let fan : FlatFanBitState 3 := ⟨.scan,tail.layout,tail.bank,tail.stack,tail.depth⟩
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
  have Acc (i : Fin (toomPointCount 3)) : WordBitView (opOut.bank (flatFanRole opOut.layout (.left i)))
      (⟨[],List.replicate (toomPointWidth ruler.length 3) false⟩ : WordHead) := by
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
  have Raw (r : Fin 3) : final.bank (layout (.inl r)) = opOut.bank (layout (.inl r)) := by
    rw [← SameLoop]
    apply Keep.other
    · rw [OL.1,OutL]
      intro i Q
      have W := layout.injective Q
      change (Sum.inl r : ToomGlobalRole 3) = .inr (flatFanLoan (.left i)) at W
      cases W
    · rw [OL.1,OutL]
      intro Q
      have W := layout.injective Q
      cases W
    · rw [OL.1,OutL]
      intro Q
      have W := layout.injective Q
      cases W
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
      (flatOperandPreparedWindow ruler xs).chunk := Scratch
  have InD : WordBitView (final.bank (flatOperandDelayRole final.layout)) ⟨[],[]⟩ := by
    exact Delay
  obtain ⟨eraseStart,clean,laterStart,laterOut,issued,EI,EB,ET,Blank,
    WI,WB,WT,IT,Active,Board,RR,SV,WW,LA,ST,DE,K⟩ :=
    mountedToomFlatSecondLimbIssue hk₂ final older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed
      End InX InY InC InD Points

  have InV := flatSecondPrefixIssueBoard hk₂ final laterOut issued xs ruler IT Active LA SV Points K
  have IP : issued.phase = .scan (fixedCarryZero (flatLaterOperandRate j i)) := SV.phase
  obtain ⟨endBoard,BS,RS',Q,F⟩ :=
    mountedToomFlatSecondLimbSites hk₂ issued older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed InV Active IP
  have L := LA.trans EndLayout
  have PL : endBoard.layout=layout := F.layout.trans L
  have RateFrame := F.stack.trans (ST.trans (Keep.stack.trans (OL.2.1.trans St)))
  have DepthFrame := F.depth.trans (DE.trans (Keep.depth.trans (OL.2.2.trans De)))
  have NO (r : Fin 3) (N : r≠2) :
      endBoard.bank (flatOperandRole endBoard.layout r)=issued.board.bank (flatOperandRole issued.board.layout r) := by
    rw [F.layout]
    apply F.other
    · intro t E
      exact flatFirstLimbPointAwayWindow issued.board.layout t r E.symm
    · exact (flatOperandDelayAwayWindow issued.board.layout r).symm
    · exact fun E => N ((flatOperandRole issued.board.layout).injective E)
  have PP₂ : FlatNextLeftLimbView endBoard ruler xs j := by
    refine ⟨Q,?_,?_⟩
    · rw [NO 0 (by decide)]
      exact WW 0
    · rw [NO 1 (by decide)]
      exact WW 1
  have Ref' : ChargedSegment (toomFlatTick hk)
        (flatSecondLimbSignedEntry hk₂ layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
          fixed.parking (flatLaterPrefixSite ruler.length xs j (flatNextLeftEnd 3) (flatNextLeftPorts ruler xs 2))) [] 329 := by
    rw [L] at RS'
    exact RS'
  have RightEnd : WordBitView (endBoard.bank (layout (.inl 1))) ⟨[],ys⟩ := by
    have Distinct (v : Fin 3) : layout (.inl 1)≠flatOperandRole layout v := by
      fin_cases v <;> decide
    have R₀ : endBoard.bank (layout (.inl 1))=issued.board.bank (layout (.inl 1)) := by
      apply F.other
      · rw [L]; intro t E; have H := layout.injective E; cases H
      · rw [L]; intro E; have H := layout.injective E; cases H
      · rw [L]; exact Distinct 2
    have R₁ : issued.board.bank (layout (.inl 1))=final.bank (layout (.inl 1)) := by
      apply K; rw [EndLayout]; exact Distinct
    have R₂ : final.bank (layout (.inl 1))=opOut.bank (layout (.inl 1)) := Raw 1
    have R₃ : opOut.bank (layout (.inl 1))=out.bank (layout (.inl 1)) := by
      simpa only [OutL,FOutL] using Right
    have T : WordBitView (out.bank (layout (.inl 1))) ⟨[],ys⟩ := by
      rw [← FOutL]
      exact (flatFanIngressRawViews P _ _ _ Tx Ty Te).2.1
    rw [R₀,R₁,R₂,R₃]
    exact T
  exact ⟨c,m,cut,left,tail,fan,out,opStart,opOut,begin,final,eraseStart,clean,laterStart,laterOut,issued,endBoard,
    Cut,Flag',Left,LB,⟨start,TailEnter,Tail⟩,FanEnter,Fan,Enter,Same,Op,EnterLoop,SameLoop,Loop,
    EI,EB,ET,WI,WB,WT,IT,Active,Board,BS,Ref',PP₂,PL,RateFrame,DepthFrame,RightEnd⟩

private def answer (i : Fin 5) : Nat := (![1,6,17,34,57] : Fin 5 → Nat) i

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- Arity three on the actual width-38 bank, after its first two
physically computed left limbs. The last window reads only the twelve
remaining original cells and writes one real occupied padding zero.
All five original finite sites run with exponent two, combining both
lower nonzero limbs with the last one on the same point banks. -/
theorem sameBankArity3ThirdLimb38 :
    let j := flatSecondLimbIndex hk₂
    let J : j.val+1<3 := by decide
    let next := flatNextLeftIndex j J
    ∃ (issued : FlatLaterOperandIssue 3 j (flatOperandFirstPoint hk)) (before out : FlatOperandBitState 3),
      xs.length=38 ∧ ruler.length=13 ∧ toomRecursiveCutoff 3=37 ∧
      ChargedSegment flatLaterSitesTick (⟨.pass (flatOperandFirstPoint hk) issued.phase,issued.board⟩ : FlatLaterSites 3 j)
        ⟨.site (flatNextLeftEnd 3),before⟩ [] 649 ∧
      FlatNextLeftLimbReceipt hk (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed) fixed.parking
        older marked ruler xs j J before out ∧
      ChargedSegment flatNextLeftLimbTick (.terminal j ⟨.site (flatNextLeftEnd 3),before⟩)
        (.sites next ⟨.site (flatNextLeftEnd 3),out⟩) [] 740 ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed) fixed.parking
          (flatLaterPrefixSite 13 xs j (flatNextLeftEnd 3) (flatNextLeftPorts ruler xs 2)))
        (flatFirstOperandRef layout older marked (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed) fixed.parking
          (flatLaterPrefixSite 13 xs next (flatNextLeftEnd 3) (flatNextLeftPorts ruler xs 3))) [] 390 ∧
      WordBitView (before.bank (flatOperandRole before.layout 0)) ⟨(chunk++middle).reverse,top⟩ ∧
      WordBitView (out.bank (flatOperandRole out.layout 0)) ⟨xs.reverse,[]⟩ ∧
      WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],top++[false]⟩ ∧
      (∀ i : Fin (toomPointCount 3), flatLaterOperandRate next i=(i.val^2 : Nat)) ∧
      (∀ i : Fin (toomPointCount 3), WordBitView (out.bank (flatFanRole out.layout (.left i)))
        ⟨[],canonicalBits 31 (answer i)⟩) ∧
      WordBitView (out.bank (layout (.inl 1))) ⟨[],ys⟩ ∧ out.layout=layout ∧ out.stack=stack ∧ out.depth=depth := by
  intro j J next
  obtain ⟨c,m,cut,left,tail,fan,fanOut,opStart,opOut,begin,fin,ers,clr,laterStart,laterOut,issued,b,
    Cut,Flag,L,LB,Tail,Fan,FanRun,Op,OpBank,OpRun,Start,StartBank,StartRun,Er,ErBank,ErRun,Win,WinBank,WinRun,
    Issue,Active,Board,Middle,MiddleRef,V,Layout,Stack,Depth,Right⟩ := sameBankArity3SecondLimb38
  have K : j=(flatSecondLimbIndex hk₂) := rfl
  change FlatNextLeftLimbView b ruler xs j at V
  obtain ⟨out,Q⟩ := mountedToomFlatNextLeftLimb hk (flatSecondSitesHold ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed)
    fixed.parking older marked ruler xs j J b V
  have T := Q.refRun
  rw [Layout] at T
  have N : out.layout=layout := Q.keep.layout.trans Layout
  have Other : out.bank (layout (.inl 1))=b.bank (layout (.inl 1)) := by
    refine Q.keep.other _ ?_ ?_ ?_
    · rw [Layout]; intro v; fin_cases v <;> decide
    · rw [Layout]; intro E; have B := layout.injective E; cases B
    · rw [Layout]; intro i E; have B := layout.injective E; cases B
  have Values (i : Fin (toomPointCount 3)) :
      WordBitView (out.bank (flatFanRole out.layout (.left i))) ⟨[],canonicalBits 31 (answer i)⟩ := by
    have H := Q.view.points.points i
    have E : flatLaterPointBank ruler.length 3 xs next.val (toomPointCount 3) i =
        ⟨[],canonicalBits 31 (answer i)⟩ := by
      have A : flatOperandPrefix ruler.length 3 xs 3 i.val=answer i := by
        fin_cases i <;> decide
      simp only [flatLaterPointBank,ite_eq_left i.isLt]
      change (⟨[],canonicalBits 31 (flatOperandPrefix ruler.length 3 xs 3 i.val)⟩ : WordHead)=_
      rw [A]
    rw [E] at H
    exact H
  exact ⟨issued,b,out,rfl,rfl,rfl,Middle,Q,Q.bitRun,T,V.source,Q.view.source,Q.view.points.sample,
    (fun _ => rfl),Values,by rwa [Other],N,Q.keep.stack.trans Stack,Q.keep.depth.trans Depth⟩

end ToomFlatNextLeftLimbFixture
