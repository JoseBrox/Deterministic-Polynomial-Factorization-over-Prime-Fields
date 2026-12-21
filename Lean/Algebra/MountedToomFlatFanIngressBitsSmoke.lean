import FactorizationAlgebra.MountedToomFlatFanIngressBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatFanIngressFixture

private theorem hk : 0 < (2 : Nat) := by decide
private def left0 : ToomRawTarget 2 := .left ⟨0,by decide⟩
private def right2 : ToomRawTarget 2 := .right ⟨2,by decide⟩
private def delay0 : ToomRawTarget 2 := .delay ⟨0,by decide⟩
private def delay2 : ToomRawTarget 2 := .delay ⟨2,by decide⟩
private def parked : ToomGlobalRole 2 := toomRolePark 0
private def layout : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (.inr (flatFanLoan left0)) parked)
private def older : ToomRoleStack 2 := [.data false]
private def marked : List Unit := [()]
private def xs : List Bool := List.replicate 19 false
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

private def fanRefStart (a : ToomRoleLayout 2) : ToomFlatState Unit 2 :=
  flatFanRef a older marked ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ fixed
    ⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩

private def layerRef (a : ToomRoleLayout 2) : ToomFlatState Unit 2 :=
  flatFanGlobalEntry a older marked ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ fixed
    (flatFanPreparedState ruler)

private def zeroSeen (n : Nat) (t : Bool → ContinuationBitTape) : Prop :=
  (t false).current = true ∧ (t true).current = false ∧
  (t false).right.take n = List.replicate n true ∧ (t true).right.take n = List.replicate n false

private theorem zeroSnapshot (n : Nat) (t : Bool → ContinuationBitTape)
    (W : WordBitView t ⟨[],List.replicate (n+1) false⟩) : zeroSeen n t := by
  have K : ∀ lane, (t lane).right.take n = List.replicate n (wordBitCode false lane) := by
    intro lane
    obtain ⟨p,E,_⟩ := W.right lane
    rw [E]
    simp only [List.replicate_succ,List.tail_cons,List.map_replicate]
    have H := List.take_append_length (l₁ := List.replicate n (wordBitCode false lane)) (l₂ := p)
    simpa only [List.length_replicate] using H
  exact ⟨W.current false,W.current true,K false,K true⟩

private theorem sameTailHandoff {u : FlatRawLeftBitState 2} {t : FlatRawTailBitState 2}
    (H : flatRawTailEnter u = some t) : t.layout = u.layout ∧ t.stack = u.stack ∧ t.depth = u.depth := by
  rcases u with ⟨p,a,b,z,d⟩
  cases p with
  | left _ => contradiction
  | right =>
    simp only [flatRawTailEnter,Option.some.injEq] at H
    subst t
    exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 350000 in
set_option maxRecDepth 8192 in
/-- The physical case mounts once before cutoff. All stages pass the
same surviving bank/cursors, and the final widths are checked from
the actual output bit tracks via the exact prefix receipts. -/
theorem sameBankGlobalWidth19 :
    ∃ (c m : Nat) (cut : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (left : FlatRawLeftBitState 2)
      (tail : FlatRawTailBitState 2) (fan out : FlatFanBitState 2),
      execute (flatCutoffBitTick true) c cutStart = (cut,[]) ∧
      flatRawLeftEnter hk cut = some left ∧ left.bank = cut.bank ∧
      (∃ start, flatRawTailEnter (execute flatRawLeftBitTick 20 left).1 = some start ∧
        execute (flatRawTailBitTick true) m start = (tail,[])) ∧
      flatFanEnter tail = some fan ∧ fan.bank = tail.bank ∧
      execute flatFanIngressBitTick 418 ⟨.run,fan⟩ = (⟨.layer,out⟩,[]) ∧
      execute (toomFlatTick hk) 353 (fanRefStart layout) = (layerRef layout,[]) ∧
      out.layout = layout ∧ flatFanRole out.layout left0 = parked ∧
      out.stack = stack ∧ out.depth = depth ∧
      zeroSeen 9 (out.bank (flatRawLimbRole out.layout)) ∧
      zeroSeen 37 (out.bank (flatRawExtentRole out.layout)) ∧
      zeroSeen 17 (out.bank (flatFanRole out.layout left0)) ∧
      zeroSeen 17 (out.bank (flatFanRole out.layout right2)) ∧
      (out.bank (flatFanRole out.layout delay0) false).current = false ∧
      zeroSeen 19 (out.bank (flatFanRole out.layout delay2)) ∧
      zeroSeen 63 (out.bank (flatFanRole out.layout .accumulator)) ∧
      (out.bank (out.layout (.inl 0)) false).current = true ∧
      (out.bank (out.layout (.inl 0)) true).current = false ∧
      (out.bank (out.layout (.inl 1)) false).current = true ∧
      (out.bank (out.layout (.inl 1)) true).current = true := by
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
  have TS : start.layout = mid.layout ∧ start.stack = mid.stack ∧ start.depth = mid.depth :=
    sameTailHandoff TailEnter
  have LL' : fan.layout = layout := TPreserve.layout.trans (TS.1.trans (LM.trans LL))
  have BR : flatFanIngressReferenceBudget 2 ruler.length = 353 := by rfl
  have BB : flatFanIngressBitBudget 2 ruler.length = 418 := by rfl
  rw [BR] at Ref
  rw [BB] at Fan
  have Ref' : execute (toomFlatTick hk) 353 (fanRefStart layout) = (layerRef layout,[]) := by
    change execute (toomFlatTick hk) 353 (fanRefStart fan.layout) = (layerRef fan.layout,[]) at Ref
    rw [LL'] at Ref
    exact Ref
  have LeftSame : left = ⟨.left ⟨0,hk⟩,cut.layout,cut.bank,cut.stack,cut.depth⟩ := by
    simp only [flatRawLeftEnter,Flag',Option.some.injEq] at Left
    exact Left.symm
  have CTS : left.stack = cut.stack := congrArg FlatRawLeftBitState.stack LeftSame
  have CDT : left.depth = cut.depth := congrArg FlatRawLeftBitState.depth LeftSame
  obtain ⟨X,Y,E⟩ := flatFanIngressRawViews P _ _ _ Tx Ty Te
  have O := P.layout.trans LL'
  have O' : flatFanRole out.layout left0 = parked := by rw [O]; rfl
  refine ⟨c,m,cut,left,tail,fan,out,Cut,Left,LB,⟨start,TailEnter,Tail⟩,FanEnter,rfl,Fan,Ref',O,O',
    P.stack.trans (TPreserve.stack.trans (TS.2.1.trans (LS.trans (CTS.trans CutP.stack)))),
    P.depth.trans (TPreserve.depth.trans (TS.2.2.trans (LD'.trans (CDT.trans CutP.depth)))),
    zeroSnapshot _ _ V.master,zeroSnapshot _ _ E,zeroSnapshot _ _ (V.targets left0),
    zeroSnapshot _ _ (V.targets right2),(V.targets delay0).current false,
    zeroSnapshot _ _ (V.targets delay2),zeroSnapshot _ _ (V.targets .accumulator),
    X.current false,X.current true,Y.current false,Y.current true⟩

end ToomFlatFanIngressFixture
