import FactorizationAlgebra.MountedToomFlatOperandIngressBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatOperandIngressFixture

private theorem hk : 0 < (2 : Nat) := by decide
private def left0 : ToomRawTarget 2 := .left ⟨0,by decide⟩
private def parked : ToomGlobalRole 2 := toomRolePark 0
private def scratchPark : ToomGlobalRole 2 := toomRolePark 1
private def layout : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    ((Equiv.swap (.inr (flatFanLoan left0)) parked).trans
      (Equiv.swap (.inr (flatOperandScratchSlot 2)) scratchPark))
private def older : ToomRoleStack 2 := [.data false]
private def marked : List Unit := [()]
private def chunk : List Bool := true::false::true::List.replicate 7 false
private def remaining : List Bool := true::List.replicate 8 false
private def xs : List Bool := chunk ++ remaining
private def ys : List Bool := true::List.replicate 18 false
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

private theorem scratchSnapshot (t : Bool → ContinuationBitTape)
    (V : WordBitView t ⟨[],chunk⟩) :
    (t false).current = true ∧ (t true).current = true ∧
    (t false).right.take 2 = [true,true] ∧ (t true).right.take 2 = [false,true] := by
  obtain ⟨u,U,_⟩ := V.right false
  obtain ⟨v,W,_⟩ := V.right true
  exact ⟨V.current false,V.current true,by rw [U]; rfl,by rw [W]; rfl⟩

set_option maxHeartbeats 450000 in
set_option maxRecDepth 8192 in
/-- The nonidentity original raw and scratch roles are mounted once.
The checked width/fan receipts feed the actual first full window; the
restored scratch contains the mixed digits of the true first limb. -/
theorem sameBankFirstOperandWidth19 :
    ∃ (c m : Nat) (cut : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left : FlatRawLeftBitState 2)
      (tail : FlatRawTailBitState 2) (fan fanOut : FlatFanBitState 2) (start out : FlatOperandBitState 2),
      execute (flatCutoffBitTick true) c cutStart = (cut,[]) ∧
      flatRawLeftEnter hk cut = some left ∧ left.bank = cut.bank ∧
      (∃ startTail, flatRawTailEnter (execute flatRawLeftBitTick 20 left).1 = some startTail ∧
        execute (flatRawTailBitTick true) m startTail = (tail,[])) ∧
      flatFanEnter tail = some fan ∧ fan.bank = tail.bank ∧
      execute flatFanIngressBitTick 418 ⟨.run,fan⟩ = (⟨.layer,fanOut⟩,[]) ∧
      flatOperandEnter ⟨.layer,fanOut⟩ = some start ∧ start.bank = fanOut.bank ∧
      execute flatOperandBitTick 35 start = (out,[]) ∧
      execute (toomFlatTick hk) 24
        (flatFanGlobalEntry layout older marked ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ fixed
          (flatFanPreparedState ruler)) =
        (flatOperandFirstSiteRef hk layout older marked xs ruler ⟨[],ys⟩ ⟨[],extent⟩ fixed,[]) ∧
      out.phase = .site ∧ out.layout = layout ∧ out.stack = stack ∧ out.depth = depth ∧
      flatOperandRole out.layout 2 = scratchPark ∧
      WordBitView (out.bank (flatOperandRole out.layout 0)) ⟨chunk.reverse,remaining⟩ ∧
      WordBitView (out.bank (flatOperandRole out.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],chunk⟩ ∧
      (out.bank (flatOperandRole out.layout 2) false).current = true ∧
      (out.bank (flatOperandRole out.layout 2) true).current = true ∧
      (out.bank (flatOperandRole out.layout 2) false).right.take 2 = [true,true] ∧
      (out.bank (flatOperandRole out.layout 2) true).right.take 2 = [false,true] ∧
      out.bank (out.layout (.inl 1)) = fanOut.bank (fanOut.layout (.inl 1)) ∧
      out.bank (flatFanRole out.layout left0) = fanOut.bank (flatFanRole fanOut.layout left0) := by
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
  obtain ⟨b0,b1,b2,b3⟩ := scratchSnapshot _ S'
  exact ⟨c,m,cut,left,tail,fan,out,opStart,opOut,Cut,Left,LB,⟨start,TailEnter,Tail⟩,
    FanEnter,rfl,Fan,Enter,Same,Op,OpRef,Site,OutL,St,De,OutScratch,X',Y',S',b0,b1,b2,b3,Right,Point⟩

end ToomFlatOperandIngressFixture
