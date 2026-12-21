import FactorizationAlgebra.MountedToomFlatLaterSignedBits

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive FlatLeftExitPhase where
  | terminalSite
  | erase (p : FlatLimbErasePhase)
  | nextCopy
  | restore
  | probe
  | leftReady
  | rightLimb
  | rightCopy

structure FlatLeftExitBits (k : Nat) where
  phase : FlatLeftExitPhase
  board : FlatOperandBitState k

/-- This selects the other original raw source on right ingress, not a
copy of it. Ruler and scratch retain the exact old coordinates. -/
def flatRightOperandRole {k : Nat} (a : ToomRoleLayout k) (i : Fin 3) : ToomGlobalRole k :=
  if i=0 then a (.inl 1) else flatOperandRole a i

def flatLeftExitEnter {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : Option (FlatLeftExitBits k) :=
  match s.phase with
  | .site m => if m.val=toomPointCount k then some ⟨.terminalSite,s.board⟩ else none
  | .pass _ _ => none

private def leftEraseEmbed {k : Nat} (stage : FlatOperandBitPhase) (s : FlatLimbEraseBitState k) :
    FlatLeftExitBits k := ⟨.erase s.phase,⟨stage,s.layout,s.bank,s.stack,s.depth⟩⟩

private def leftEraseView {k : Nat} (p : FlatLimbErasePhase) (s : FlatOperandBitState k) :
    FlatLimbEraseBitState k := ⟨p,s.layout,s.bank,s.stack,s.depth⟩

private def leftRestoreWrite {k : Nat} (p : FlatLeftExitPhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) : FlatLeftExitBits k :=
  ⟨p,{s with bank := fun x => if x=flatOperandRole s.layout 0 then t else s.bank x}⟩

/-- Every inter-stage instruction is charged. During the left rewind,
the only head physically moved is the original left source pair. The
blank sentinel is probed and backed out of; a physical zero is not blank. -/
def flatLeftExitTick {k : Nat} (j : Fin k) (s : FlatLeftExitBits k) : FlatLeftExitBits k × List Bool :=
  let b := s.board
  let t := b.bank (flatOperandRole b.layout 0)
  match s.phase with
  | .terminalSite => (⟨.erase .gather,b⟩,[])
  | .erase .limb => if j.val+1<k then (⟨.nextCopy,b⟩,[]) else (⟨.restore,b⟩,[])
  | .erase p =>
    let u := flatLimbEraseBitTick (leftEraseView p b)
    (leftEraseEmbed b.phase u.1,u.2)
  | .restore => (leftRestoreWrite .probe b (wordBitKeep t .left),[])
  | .probe =>
    if (t false).current then (⟨.restore,b⟩,[])
    else (leftRestoreWrite .leftReady b (wordBitKeep t .right),[])
  | .leftReady => (⟨.rightLimb,b⟩,[])
  | .rightLimb => (⟨.rightCopy,b⟩,[])
  | .rightCopy | .nextCopy => (s,[])

private def leftEraseEnded {k : Nat} (s : FlatLimbEraseBitState k) : Bool :=
  match s.phase with | .limb => true | _ => false

private theorem leftEraseIdle {k : Nat} (s : FlatLimbEraseBitState k) (H : leftEraseEnded s = true) :
    flatLimbEraseBitTick s = (s,[]) := by
  cases s with | mk p _ _ _ _ => cases p <;> first | rfl | contradiction

theorem flatLeftExitEraseRun {k : Nat} (j : Fin k) (J : j.val+1=k)
    (s : FlatOperandBitState k) (sample : List Bool)
    (V : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨[],sample⟩) :
    ∃ (out : FlatOperandBitState k),
      ChargedSegment (flatLeftExitTick j) ⟨.terminalSite,s⟩ ⟨.restore,out⟩ [] (3*sample.length+6) ∧
      WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],[]⟩ ∧
      FlatLimbErasePreserved (leftEraseView .gather s) (leftEraseView .limb out) := by
  let initial := leftEraseView .gather s
  obtain ⟨e,Run,U,B,K⟩ := flatLimbEraseBits initial sample rfl V
  let out : FlatOperandBitState k := ⟨s.phase,e.layout,e.bank,e.stack,e.depth⟩
  let exit := fun (e : FlatLimbEraseBitState k) =>
    (⟨.restore,⟨s.phase,e.layout,e.bank,e.stack,e.depth⟩⟩ : FlatLeftExitBits k)
  have E : ChargedSegment (flatLeftExitTick j) (leftEraseEmbed s.phase initial)
      (exit e) [] (3*sample.length+4+1) := by
    apply toomChargedRoute flatLimbEraseBitTick (flatLeftExitTick j) leftEraseEnded
      (leftEraseEmbed s.phase) exit leftEraseIdle _ _ Run
      (by simp only [leftEraseEnded,U])
    · intro a H
      rcases a with ⟨p,b,x,z,d⟩
      cases p <;> first | rfl | contradiction
    · intro a H
      rcases a with ⟨p,b,x,z,d⟩
      cases p <;> try contradiction
      simp only [leftEraseEmbed,exit,flatLeftExitTick,J,Nat.lt_irrefl,ite_false]
  have F : ChargedSegment (flatLeftExitTick j) ⟨.terminalSite,s⟩ (leftEraseEmbed s.phase initial) [] 1 :=
    ⟨1,by omega,rfl⟩
  obtain ⟨n,C,R⟩ := F.join E
  have K' : leftEraseView .limb out = e := by cases e; cases U; rfl
  exact ⟨out,⟨n,by omega,R⟩,B,by rw [K']; exact K⟩

structure FlatLeftRewindPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, x ≠ flatOperandRole s.layout 0 → t.bank x = s.bank x

private theorem leftRewindTrans {k : Nat} {s t u : FlatOperandBitState k}
    (H : FlatLeftRewindPreserved s t) (I : FlatLeftRewindPreserved t u) : FlatLeftRewindPreserved s u :=
  ⟨I.layout.trans H.layout,I.stack.trans H.stack,I.depth.trans H.depth,fun x N =>
    (I.other x (by rw [H.layout]; exact N)).trans (H.other x N)⟩

private theorem leftRewindWrite {k : Nat} (p : FlatLeftExitPhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) : FlatLeftRewindPreserved s (leftRestoreWrite p s t).board :=
  ⟨rfl,rfl,rfl,fun x N => by simp only [leftRestoreWrite,ite_eq_right N]⟩

private theorem leftWriteRead {k : Nat} (p : FlatLeftExitPhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) :
    (leftRestoreWrite p s t).board.bank (flatOperandRole (leftRestoreWrite p s t).board.layout 0) = t := by
  simp only [leftRestoreWrite,ite_true]

/-- Every real occupied cell, including digit zero, costs a left probe
and a commit. At the left boundary a probe on blank is reversed. -/
theorem flatLeftExitRewindRun {k : Nat} (j : Fin k) (s : FlatOperandBitState k)
    (past rest : List Bool) (V : WordBitView (s.bank (flatOperandRole s.layout 0)) ⟨past,rest⟩) :
    ∃ (out : FlatOperandBitState k),
      execute (flatLeftExitTick j) (2*(past.length+1)) ⟨.restore,s⟩ = (⟨.leftReady,out⟩,[]) ∧
      WordBitView (out.bank (flatOperandRole out.layout 0)) ⟨[],past.reverse++rest⟩ ∧
      FlatLeftRewindPreserved s out := by
  induction past generalizing s rest with
  | nil =>
    let t := s.bank (flatOperandRole s.layout 0)
    let u := leftRestoreWrite .probe s (wordBitKeep t .left)
    let v := leftRestoreWrite .leftReady u.board (wordBitKeep (wordBitKeep t .left) .right)
    have E : flatLeftExitTick j ⟨.restore,s⟩ = (u,[]) := rfl
    have R : u.board.bank (flatOperandRole u.board.layout 0) = wordBitKeep t .left := leftWriteRead _ _ _
    have Blank : (wordBitKeep t .left false).current = false :=
      congrFun (wordBitView_probeEmpty t rest V) false
    have F : flatLeftExitTick j u = (v,[]) := by
      have P : u.phase = .probe := rfl
      simp only [flatLeftExitTick,P,R,Blank,Bool.false_eq_true,ite_false,v]
    refine ⟨v.board,?_,?_,leftRewindTrans (leftRewindWrite _ _ _) (leftRewindWrite _ _ _)⟩
    · simp only [List.length_nil,execute.eq_2,execute.eq_1,E,F,List.nil_append]
      rfl
    · rw [show v.board.bank (flatOperandRole v.board.layout 0) = wordBitKeep (wordBitKeep t .left) .right
        from leftWriteRead _ _ _]
      exact wordBitView_restoreEmpty _ _ V
  | cons b tail ih =>
    let t := s.bank (flatOperandRole s.layout 0)
    let u := leftRestoreWrite .probe s (wordBitKeep t .left)
    have E : flatLeftExitTick j ⟨.restore,s⟩ = (u,[]) := rfl
    have R : u.board.bank (flatOperandRole u.board.layout 0) = wordBitKeep t .left := leftWriteRead _ _ _
    have W : WordBitView (u.board.bank (flatOperandRole u.board.layout 0)) ⟨tail,b::rest⟩ := by
      rw [R]; exact wordBitView_moveLeft _ _ _ _ V
    have Occ : (u.board.bank (flatOperandRole u.board.layout 0) false).current = true := W.current false
    have F : flatLeftExitTick j u = (⟨.restore,u.board⟩,[]) := by
      have P : u.phase = .probe := rfl
      simp only [flatLeftExitTick,P,Occ,ite_true]
    obtain ⟨out,A,Q,K⟩ := ih u.board (b::rest) W
    refine ⟨out,?_,?_,leftRewindTrans (leftRewindWrite _ _ _) K⟩
    · rw [show 2*((b::tail).length+1)=2*(tail.length+1)+2 by simp only [List.length_cons]; omega]
      rw [Nat.add_comm _ 2,execute_add]
      simp only [execute.eq_2,execute.eq_1,E,F,A,List.nil_append]
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Q


private def leftRestoreRef {k : Nat} (p : ToomPoints k) (source ruler scratch delay : WordHead) :
    ToomOperandState k := .restore p ⟨source,ruler⟩ scratch delay

private def leftReadyRef {k : Nat} (p : ToomPoints k) (source ruler scratch delay : WordHead) :
    ToomOperandState k := .ready p ⟨source,ruler⟩ scratch delay

/-- This is the original global right-side frame, before reading its
first raw bit. The restored left source becomes the held source; the
same left evaluations become the held operand words. -/
def flatRightCopyEntryRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (left ruler scratch delay : WordHead) : ToomFlatState B k :=
  ⟨.toom (.layer (.live (.right (.copy ⟨0,hk⟩ ⟨.copy,hold.rightSource,ruler,scratch⟩ hold.rightZeros delay)
    ⟨hold.workspace,left,p,hold.products,hold.finish⟩) park a z)),marks⟩

private theorem leftRefRewind {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (past rest : List Bool) (ruler scratch delay : WordHead) :
    execute (toomFlatTick hk) (past.length+1)
      (flatFirstOperandRef a z marks hold park (leftRestoreRef p ⟨past,rest⟩ ruler scratch delay)) =
      (flatFirstOperandRef a z marks hold park (leftReadyRef p ⟨[],past.reverse++rest⟩ ruler scratch delay),[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons h t ih =>
    have E : toomFlatTick hk
        (flatFirstOperandRef a z marks hold park (leftRestoreRef p ⟨h::t,rest⟩ ruler scratch delay)) =
        (flatFirstOperandRef a z marks hold park (leftRestoreRef p ⟨t,h::rest⟩ ruler scratch delay),[]) := rfl
    rw [List.length_cons,show t.length+1+1=1+(t.length+1) by omega,execute_add]
    have F : execute (toomFlatTick hk) 1
        (flatFirstOperandRef a z marks hold park (leftRestoreRef p ⟨h::t,rest⟩ ruler scratch delay)) =
        (flatFirstOperandRef a z marks hold park (leftRestoreRef p ⟨t,h::rest⟩ ruler scratch delay),[]) :=
      by simp only [execute.eq_2,execute.eq_1,E,List.nil_append]
    simp only [F,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem leftRefRightEntry {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (left ruler scratch delay : WordHead) :
    execute (toomFlatTick hk) 2
      (flatFirstOperandRef a z marks hold park (leftReadyRef p left ruler scratch delay)) =
      (flatRightCopyEntryRef hk a z marks hold park p left ruler scratch delay,[]) := by
  let mid : ToomFlatState B k :=
    ⟨.toom (.layer (.live (.right (.limb ⟨0,by omega⟩ hold.rightZeros
      ⟨hold.rightSource,ruler⟩ scratch delay) ⟨hold.workspace,left,p,hold.products,hold.finish⟩)
        park a z)),marks⟩
  have E : toomFlatTick hk mid = (flatRightCopyEntryRef hk a z marks hold park p left ruler scratch delay,[]) := by
    change (let t := toomOperandTick (.limb ⟨0,by omega⟩ hold.rightZeros
      ⟨hold.rightSource,ruler⟩ scratch delay); ((⟨.toom (.layer (.live (.right t.1
        ⟨hold.workspace,left,p,hold.products,hold.finish⟩) park a z)),marks⟩ : ToomFlatState B k),t.2)) = _
    simp only [toomOperandTick,dite_eq_left hk,flatRightCopyEntryRef]
  have F : execute (toomFlatTick hk) 1
      (flatFirstOperandRef a z marks hold park (leftReadyRef p left ruler scratch delay)) = (mid,[]) := rfl
  rw [show (2 : Nat)=1+1 by rfl,execute_add]
  simp only [F,execute.eq_2,execute.eq_1,E,List.nil_append]

theorem flatLeftFinalExitRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (j : Fin k) (J : j.val+1=k) (p : ToomPoints k) (ports : ToomOperandPorts) (sample : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef a z marks hold park
        (.site j ⟨toomPointCount k,by omega⟩ p ports ⟨[],sample⟩ ⟨[],[]⟩))
      (flatRightCopyEntryRef hk a z marks hold park p
        ⟨[],ports.source.past.reverse++ports.source.rest⟩ ports.ruler ⟨[],[]⟩ ⟨[],[]⟩)
      [] (2*sample.length+ports.source.past.length+8) := by
  let view := flatFirstOperandRef a z marks hold park
  let start := view (.site j ⟨toomPointCount k,by omega⟩ p ports ⟨[],sample⟩ ⟨[],[]⟩)
  let erase := view (.erase j ⟨.gather,[],sample⟩ p ports ⟨[],[]⟩)
  let limb := view (.limb ⟨j.val+1,by omega⟩ p ports ⟨[],[]⟩ ⟨[],[]⟩)
  let restore := view (leftRestoreRef p ports.source ports.ruler ⟨[],[]⟩ ⟨[],[]⟩)
  let leftReady := view (leftReadyRef p ⟨[],ports.source.past.reverse++ports.source.rest⟩ ports.ruler ⟨[],[]⟩ ⟨[],[]⟩)
  have Gate : toomFlatTick hk start = (erase,[]) := by
    change (let t := toomOperandTick (.site j ⟨toomPointCount k,by omega⟩ p ports ⟨[],sample⟩ ⟨[],[]⟩);
      (view t.1,t.2)) = _
    simp only [toomOperandTick,Nat.lt_irrefl,dite_false,erase]
  have A : ChargedSegment (toomFlatTick hk) start erase [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  have B : ChargedSegment (toomFlatTick hk) erase limb [] (2*sample.length+3) :=
    flatNextLimbEraseRef hk a z marks hold park j p ports ⟨[],[]⟩ sample
  have K : toomFlatTick hk limb = (restore,[]) := by
    change (let t := toomOperandTick (.limb ⟨j.val+1,by omega⟩ p ports ⟨[],[]⟩ ⟨[],[]⟩);
      (view t.1,t.2)) = _
    simp only [toomOperandTick,J,Nat.lt_irrefl,dite_false,restore,leftRestoreRef]
  have C : ChargedSegment (toomFlatTick hk) limb restore [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,K,List.nil_append]⟩
  have D : ChargedSegment (toomFlatTick hk) restore leftReady [] (ports.source.past.length+1) :=
    ⟨_,Nat.le_refl _,leftRefRewind hk a z marks hold park p ports.source.past ports.source.rest ports.ruler ⟨[],[]⟩ ⟨[],[]⟩⟩
  have E : ChargedSegment (toomFlatTick hk) leftReady
      (flatRightCopyEntryRef hk a z marks hold park p
        ⟨[],ports.source.past.reverse++ports.source.rest⟩ ports.ruler ⟨[],[]⟩ ⟨[],[]⟩) [] 2 :=
    ⟨2,Nat.le_refl _,leftRefRightEntry hk a z marks hold park p _ _ _ _⟩
  obtain ⟨n,L,R⟩ := (((A.join B).join C).join D).join E
  exact ⟨n,by omega,R⟩

structure FlatLeftExitPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, x ≠ flatOperandRole s.layout 0 → x ≠ flatOperandRole s.layout 2 → t.bank x = s.bank x

theorem flatRightOperandSourceAway {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    flatRightOperandRole a 0 ≠ flatOperandRole a v := by
  intro E
  fin_cases v <;> (have H := a.injective E; cases H)

theorem flatRightOperandIngressViews {k : Nat} {s t : FlatOperandBitState k}
    (K : FlatLeftExitPreserved s t) (word : WordHead)
    (V : WordBitView (s.bank (flatRightOperandRole s.layout 0)) word) :
    WordBitView (t.bank (flatRightOperandRole t.layout 0)) word := by
  rw [K.layout,K.other _ (flatRightOperandSourceAway s.layout 0) (flatRightOperandSourceAway s.layout 2)]
  exact V

/-- Continuous same-bank run from the final left site to the original
right radix-copy entrance. Only old scratch and original left source
can change physically; no cursor is remounted. The right phase switch
and first right .limb gate are paid, but the right bit scan is not run. -/
theorem mountedToomFlatLastLeftExit {B : Type} {k : Nat} (hk : 0 < k) (j : Fin k) (J : j.val+1=k)
    (s : FlatOperandBitState k) (w : Nat) (src : List Bool)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (ports : ToomOperandPorts)
    (W : FlatLaterPointView s w src j.val (toomPointCount k))
    (X : WordBitView (s.bank (flatOperandRole s.layout 0)) ports.source)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 1)) ports.ruler) :
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    let restored : WordHead := ⟨[],ports.source.past.reverse++ports.source.rest⟩
    ∃ (out : FlatOperandBitState k),
      flatLeftExitEnter (⟨.site n,s⟩ : FlatLaterSites k j) = some ⟨.terminalSite,s⟩ ∧
      ChargedSegment (flatLeftExitTick j) ⟨.terminalSite,s⟩ ⟨.rightCopy,out⟩
        [] (3*w+2*ports.source.past.length+10) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.layout z marks hold park (flatLaterPrefixSite w src j n ports))
        (flatRightCopyEntryRef hk s.layout z marks hold park (flatLaterPointBank w k src j.val n.val)
          restored ports.ruler ⟨[],[]⟩ ⟨[],[]⟩) [] (2*w+ports.source.past.length+8) ∧
      FlatLeftExitPreserved s out ∧
      WordBitView (out.bank (flatOperandRole out.layout 0)) restored ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 1)) ports.ruler ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],[]⟩ ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.left i))) (flatLaterPointBank w k src j.val n.val i)) := by
  intro n restored
  let sample := toomLimbWord w src j.val
  have L : sample.length = w := paddedWindowLength _ _
  obtain ⟨clean,A,Blank,F⟩ := flatLeftExitEraseRun j J s sample W.sample
  rw [L] at A
  have X' : WordBitView (clean.bank (flatOperandRole clean.layout 0)) ports.source := by
    have H : clean.bank (flatOperandRole s.layout 0) = s.bank (flatOperandRole s.layout 0) :=
      F.other _ (fun E => (by decide : (0 : Fin 3) ≠ 2) ((flatOperandRole s.layout).injective E))
    rw [show clean.layout=s.layout from F.layout,H]
    exact X
  obtain ⟨out,B,Rest,K⟩ := flatLeftExitRewindRun j clean ports.source.past ports.source.rest X'
  have C : ChargedSegment (flatLeftExitTick j) ⟨.leftReady,out⟩ ⟨.rightCopy,out⟩ [] 2 :=
    ⟨2,Nat.le_refl _,rfl⟩
  obtain ⟨t,Cap,T⟩ := (A.join ⟨_,Nat.le_refl _,B⟩).join C
  have FL : clean.layout = s.layout := F.layout
  have P : FlatLeftExitPreserved s out := ⟨K.layout.trans FL,K.stack.trans F.stack,K.depth.trans F.depth,
    fun x P S => (K.other x (by rw [FL]; exact P)).trans (F.other x S)⟩
  have Ref := flatLeftFinalExitRef hk s.layout z marks hold park j J (flatLaterPointBank w k src j.val n.val) ports sample
  rw [L] at Ref
  refine ⟨out,by simp only [flatLeftExitEnter,n,ite_true],⟨t,by omega,T⟩,Ref,P,Rest,?_,?_,?_,?_⟩
  · have H (v : Fin 3) (N : (1 : Fin 3) ≠ v) : flatOperandRole s.layout 1 ≠ flatOperandRole s.layout v :=
      fun E => N ((flatOperandRole s.layout).injective E)
    change WordBitView (out.bank (flatOperandRole out.layout 1)) ports.ruler
    rw [P.layout,P.other _ (H 0 (by decide)) (H 2 (by decide))]
    exact Y
  · change WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],[]⟩
    rw [K.layout,K.other _ (fun E => (by decide : (2 : Fin 3) ≠ 0) ((flatOperandRole clean.layout).injective E))]
    exact Blank
  · rw [P.layout,P.other _ (flatOperandDelayAwayWindow s.layout 0) (flatOperandDelayAwayWindow s.layout 2)]
    exact W.delay
  · intro i
    rw [P.layout,P.other _ (flatFirstLimbPointAwayWindow s.layout i 0) (flatFirstLimbPointAwayWindow s.layout i 2)]
    exact W.points i

theorem flatSecondLeftSourceFull (src ruler : List Bool) (Fits : src.length ≤ 2*ruler.length) :
    (flatSecondSitesPorts ruler src).source = ⟨src.reverse,[]⟩ := by
  let w := ruler.length
  change (⟨((src.drop w).take w).reverse ++ (src.take w).reverse,(src.drop w).drop w⟩ : WordHead) = _
  rw [← List.reverse_append,← List.take_add,List.drop_drop,← two_mul,
    List.take_of_length_le Fits,List.drop_eq_nil_of_le Fits]

/-- At arity two the real second limb is terminal. Fit under the
physical two-window ruler makes the restored left word literally the
whole raw source and bounds the scan by its measured raw width. -/
theorem mountedToomFlatSecondLeftExit {B : Type}
    (s : FlatOperandBitState 2) (src ruler : List Bool) (z : ToomRoleStack 2) (marks : List Unit)
    (right extent : WordHead) (fixed : ToomRawFixed B 2) (Fits : src.length ≤ 2*ruler.length)
    (W : FlatLaterPointView s ruler.length src 1 (toomPointCount 2))
    (X : WordBitView (s.bank (flatOperandRole s.layout 0)) ⟨src.reverse,[]⟩)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨[],ruler⟩) :
    let hk : 0 < (2 : Nat) := by decide
    let j := flatSecondLimbIndex (by decide : 1 < (2 : Nat))
    let n : Fin (toomPointCount 2+1) := ⟨toomPointCount 2,by decide⟩
    let hold := flatSecondSitesHold ruler right extent fixed
    ∃ (out : FlatOperandBitState 2),
      flatLeftExitEnter (⟨.site n,s⟩ : FlatLaterSites 2 j) = some ⟨.terminalSite,s⟩ ∧
      ChargedSegment (flatLeftExitTick j) ⟨.terminalSite,s⟩ ⟨.rightCopy,out⟩
        [] (3*ruler.length+2*src.length+10) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.layout z marks hold fixed.parking
          (flatLaterPrefixSite ruler.length src j n (flatSecondSitesPorts ruler src)))
        (flatRightCopyEntryRef hk s.layout z marks hold fixed.parking
          (flatLaterPointBank ruler.length 2 src j.val n.val) ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
        [] (2*ruler.length+src.length+8) ∧
      FlatLeftExitPreserved s out ∧
      WordBitView (out.bank (flatOperandRole out.layout 0)) ⟨[],src⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],[]⟩ ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.left i)))
        (flatLaterPointBank ruler.length 2 src j.val n.val i)) := by
  intro hk j n hold
  let ports := flatSecondSitesPorts ruler src
  have E : ports.source = ⟨src.reverse,[]⟩ := flatSecondLeftSourceFull src ruler Fits
  have X' : WordBitView (s.bank (flatOperandRole s.layout 0)) ports.source := by rw [E]; exact X
  obtain ⟨out,I,B,R,K,Z,H,S,D,P⟩ := mountedToomFlatLastLeftExit hk j rfl s ruler.length src z marks hold
    fixed.parking ports W X' Y
  have L : ports.source.past.length = src.length := by rw [E,List.length_reverse]
  have Done : (⟨[],ports.source.past.reverse++ports.source.rest⟩ : WordHead) = ⟨[],src⟩ := by
    rw [E]
    simp only [List.reverse_reverse,List.append_nil]
  rw [L] at B R
  rw [Done] at R Z
  exact ⟨out,I,B,R,K,Z,H,S,D,P⟩

end PrimeFieldTapeLedger.ReducedAddTape
