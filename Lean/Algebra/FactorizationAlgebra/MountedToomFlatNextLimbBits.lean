import FactorizationAlgebra.MountedToomFlatFirstLimbBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the old operand scratch is active in this cleanup stage. Its
occupied track detects a physical zero just like any other digit. -/
inductive FlatLimbErasePhase where
  | gather | eraseLeft | probe | cleared | limb

structure FlatLimbEraseBitState (k : Nat) where
  phase : FlatLimbErasePhase
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def eraseScratchRole {k : Nat} (s : FlatLimbEraseBitState k) := flatOperandRole s.layout 2
private def eraseScratch {k : Nat} (s : FlatLimbEraseBitState k) := s.bank (eraseScratchRole s)

private def eraseUpdate {k : Nat} (s : FlatLimbEraseBitState k) (p : FlatLimbErasePhase)
    (t : Bool → ContinuationBitTape) : FlatLimbEraseBitState k :=
  {s with phase := p, bank := fun j => if j = eraseScratchRole s then t else s.bank j}

private theorem eraseScratch_update {k : Nat} (s : FlatLimbEraseBitState k) (p : FlatLimbErasePhase)
    (t : Bool → ContinuationBitTape) : eraseScratch (eraseUpdate s p t) = t := by
  simp [eraseScratch,eraseUpdate,eraseScratchRole]

/-- Gather preserves the scanned digit. A left probe backs out of a
blank, or erases both tracks at the probed occupied cell. After an
erase the current cell is blank at the new right edge. -/
def flatLimbEraseBitTick {k : Nat} (s : FlatLimbEraseBitState k) : FlatLimbEraseBitState k × List Bool :=
  let t := eraseScratch s
  (match s.phase with
   | .gather =>
     if (t false).current then eraseUpdate s .gather (wordBitKeep t .right)
     else {s with phase := .eraseLeft}
   | .eraseLeft => eraseUpdate s .probe (wordBitKeep t .left)
   | .probe =>
     if (t false).current then eraseUpdate s .eraseLeft (wordBitMove t (fun _ => false) .stay)
     else eraseUpdate s .cleared (wordBitKeep t .right)
   | .cleared => {s with phase := .limb}
   | .limb => s,[])

def flatLimbEraseEnter {k : Nat} (s : FlatFirstLimbBitState k) : Option (FlatLimbEraseBitState k) :=
  match s.phase with
  | .eraseGather => some ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

def flatLimbWindowEnter {k : Nat} (s : FlatLimbEraseBitState k) : Option (FlatOperandBitState k) :=
  match s.phase with
  | .limb => some ⟨.limb,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

structure FlatLimbErasePreserved {k : Nat} (s out : FlatLimbEraseBitState k) : Prop where
  layout : out.layout = s.layout
  stack : out.stack = s.stack
  depth : out.depth = s.depth
  other : ∀ j, j ≠ flatOperandRole s.layout 2 → out.bank j = s.bank j

private theorem erasePreservedOne {k : Nat} (s : FlatLimbEraseBitState k) :
    FlatLimbErasePreserved s (flatLimbEraseBitTick s).1 := by
  have K (ph t) : FlatLimbErasePreserved s (eraseUpdate s ph t) :=
    ⟨rfl,rfl,rfl,fun i E => by
      change (if i=flatOperandRole s.layout 2 then t else s.bank i) = _
      rw [ite_eq_right E]⟩
  have S (ph : FlatLimbErasePhase) : FlatLimbErasePreserved s {s with phase := ph} :=
    ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  cases E : s.phase <;> simp only [flatLimbEraseBitTick,E]
  · split
    · exact K _ _
    · exact S _
  · exact K _ _
  · split <;> exact K _ _
  · exact S _
  · exact S _

theorem flatLimbErasePreserved {k : Nat} (s : FlatLimbEraseBitState k) (n : Nat) :
    FlatLimbErasePreserved s (execute flatLimbEraseBitTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let u := (flatLimbEraseBitTick s).1
    have H := erasePreservedOne s
    have J := ih u
    exact ⟨J.layout.trans H.layout,J.stack.trans H.stack,J.depth.trans H.depth,fun i E =>
      (J.other i (by rw [H.layout]; exact E)).trans (H.other i E)⟩

private theorem eraseGatherRun {k : Nat} (s : FlatLimbEraseBitState k) (rest past : List Bool)
    (P : s.phase = .gather) (V : WordBitView (eraseScratch s) ⟨past,rest⟩) :
    ∃ out, execute flatLimbEraseBitTick (rest.length+1) s = (out,[]) ∧
      out.phase = .eraseLeft ∧ WordBitView (eraseScratch out) ⟨rest.reverse++past,[]⟩ := by
  induction rest generalizing s past with
  | nil =>
    have F : (eraseScratch s false).current = false := V.current false
    exact ⟨{s with phase := .eraseLeft},by simp [execute,flatLimbEraseBitTick,P,F],rfl,V⟩
  | cons b bs ih =>
    let u := eraseUpdate s .gather (wordBitKeep (eraseScratch s) .right)
    have E : (eraseScratch s false).current = true := V.current false
    have A : flatLimbEraseBitTick s = (u,[]) := by simp [flatLimbEraseBitTick,P,E,u]
    have W : WordBitView (eraseScratch u) ⟨b::past,bs⟩ := by
      rw [eraseScratch_update]
      exact wordBitView_gather _ _ _ _ V
    obtain ⟨out,Q,H,S⟩ := ih u (b::past) rfl W
    exact ⟨out,by
      rw [show (b::bs).length+1 = (bs.length+1)+1 by simp only [List.length_cons],
        execute.eq_2,A]
      simp only [Q,List.nil_append],H,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using S⟩

private theorem eraseBackRun {k : Nat} (s : FlatLimbEraseBitState k) (past : List Bool)
    (P : s.phase = .eraseLeft) (V : WordBitView (eraseScratch s) ⟨past,[]⟩) :
    ∃ out, execute flatLimbEraseBitTick (2*(past.length+1)) s = (out,[]) ∧
      out.phase = .cleared ∧ WordBitView (eraseScratch out) ⟨[],[]⟩ := by
  induction past generalizing s with
  | nil =>
    let t := wordBitKeep (eraseScratch s) .left
    let probed := eraseUpdate s .probe t
    have A : flatLimbEraseBitTick s = (probed,[]) := by simp [flatLimbEraseBitTick,P,probed,t]
    have B : eraseScratch probed = t := eraseScratch_update _ _ _
    have Q : (t false).current = false := congrFun (wordBitView_probeEmpty _ _ V) false
    let out := eraseUpdate probed .cleared (wordBitKeep t .right)
    have E : flatLimbEraseBitTick probed = (out,[]) := by
      have F : probed.phase = .probe := rfl
      simp only [flatLimbEraseBitTick,F,B,Q,Bool.false_eq_true,ite_false,out]
    refine ⟨out,by simp [execute,A,E],rfl,?_⟩
    rw [eraseScratch_update]
    exact wordBitView_restoreEmpty _ _ V
  | cons b bs ih =>
    let t := wordBitKeep (eraseScratch s) .left
    let probed := eraseUpdate s .probe t
    have A : flatLimbEraseBitTick s = (probed,[]) := by simp [flatLimbEraseBitTick,P,probed,t]
    have B : eraseScratch probed = t := eraseScratch_update _ _ _
    have W : WordBitView t ⟨bs,[b]⟩ := wordBitView_moveLeft _ _ _ _ V
    have Q : (t false).current = true := W.current false
    let u := eraseUpdate probed .eraseLeft (wordBitMove t (fun _ => false) .stay)
    have E : flatLimbEraseBitTick probed = (u,[]) := by
      have F : probed.phase = .probe := rfl
      simp only [flatLimbEraseBitTick,F,B,Q,ite_true,u]
    have V' : WordBitView (eraseScratch u) ⟨bs,[]⟩ := by
      rw [eraseScratch_update]
      exact wordBitView_eraseEnd _ _ _ W
    obtain ⟨out,K,H,T⟩ := ih u rfl V'
    refine ⟨out,?_,H,T⟩
    rw [show 2*((b::bs).length+1) = (2*(bs.length+1)+1)+1 by simp only [List.length_cons]; omega]
    simp only [execute.eq_2,A,E,K,List.nil_append]

/-- Exact charged gather, left probe/erase, final blank backout and
one real operand-limb relabel. No cell on any other pair is written. -/
theorem flatLimbEraseBits {k : Nat} (s : FlatLimbEraseBitState k) (sample : List Bool)
    (P : s.phase = .gather) (V : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨[],sample⟩) :
    ∃ out, execute flatLimbEraseBitTick (3*sample.length+4) s = (out,[]) ∧
      out.phase = .limb ∧ WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],[]⟩ ∧
      FlatLimbErasePreserved s out := by
  obtain ⟨mid,A,H,W⟩ := eraseGatherRun s sample [] P V
  simp only [List.append_nil] at W
  obtain ⟨last,B,J,T⟩ := eraseBackRun mid sample.reverse H W
  rw [List.length_reverse] at B
  let out : FlatLimbEraseBitState k := {last with phase := .limb}
  have Fence : execute flatLimbEraseBitTick 1 last = (out,[]) := by
    simp [execute,flatLimbEraseBitTick,J,out]
  have F : execute flatLimbEraseBitTick (3*sample.length+4) s = (out,[]) := by
    rw [show 3*sample.length+4 = ((sample.length+1)+2*(sample.length+1))+1 by omega,
      execute_add,execute_add,A]
    simp only [B,Fence,List.nil_append]
  have Q := flatLimbErasePreserved s (3*sample.length+4)
  rw [F] at Q
  exact ⟨out,F,rfl,T,Q⟩


private def nextEraseDone (s : EraseHead Bool) : Bool :=
  match s.phase with | .ready => true | _ => false

private def nextLimbState {k : Nat} (j : Fin k) (p : ToomPoints k)
    (ports : ToomOperandPorts) (scratch delay : WordHead) : ToomOperandState k :=
  .limb ⟨j.val+1,by have := j.isLt; omega⟩ p ports scratch delay

private theorem nextEraseIdle (s : EraseHead Bool) (H : nextEraseDone s = true) :
    eraseHeadTick s = (s,[]) := by
  rcases s with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem nextEraseRefStep {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (ports : ToomOperandPorts) (delay : WordHead) (s : EraseHead Bool)
    (H : nextEraseDone s = false) :
    toomFlatTick hk (flatFirstOperandRef a stack marks hold parking (.erase j s p ports delay)) =
      (flatFirstOperandRef a stack marks hold parking (.erase j (eraseHeadTick s).1 p ports delay),
        (eraseHeadTick s).2) := by
  rcases s with ⟨ph,l,r⟩
  cases ph <;> first | rfl | contradiction

private theorem nextEraseRefGate {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (ports : ToomOperandPorts) (delay : WordHead) (s : EraseHead Bool)
    (H : nextEraseDone s = true) :
    toomFlatTick hk (flatFirstOperandRef a stack marks hold parking (.erase j s p ports delay)) =
      (flatFirstOperandRef a stack marks hold parking (nextLimbState j p ports ⟨s.past,s.rest⟩ delay),[]) := by
  rcases s with ⟨ph,l,r⟩
  cases ph <;> first | rfl | contradiction

/-- All actual erase-head ticks and the real operand-next gate on the
original flat controller; the cleaned scratch is the original slot. -/
theorem flatNextLimbEraseRef {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (ports : ToomOperandPorts) (delay : WordHead) (sample : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef a stack marks hold parking (.erase j ⟨.gather,[],sample⟩ p ports delay))
      (flatFirstOperandRef a stack marks hold parking (nextLimbState j p ports ⟨[],[]⟩ delay))
      [] (2*sample.length+3) := by
  let stay := fun s => flatFirstOperandRef a stack marks hold parking (.erase j s p ports delay)
  let exit := fun (s : EraseHead Bool) => flatFirstOperandRef a stack marks hold parking
    (nextLimbState j p ports ⟨s.past,s.rest⟩ delay)
  have R := toomChargedRoute eraseHeadTick (toomFlatTick hk) nextEraseDone stay exit
    nextEraseIdle (nextEraseRefStep hk a stack marks hold parking j p ports delay)
    (nextEraseRefGate hk a stack marks hold parking j p ports delay)
    (eraseHeadRun [] sample) rfl
  simpa only [eraseCost,List.length_nil,Nat.zero_add,show 2*sample.length+2+1 = 2*sample.length+3 by omega,
    stay,exit] using R

/-- Later windows begin with an already advanced source. This helper
spells the exact returned source, restored ruler and copied scratch. -/
def flatNextOperandWindow (ruler pre src : List Bool) : RadixWindow :=
  ⟨.ready,⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩,
    ⟨[],ruler⟩,⟨[],paddedWindow ruler.length src⟩⟩

private def nextWindowSafe : Nat → RadixWindow → Prop
  | 0,_ => True
  | n+1,w => ((w.phase = .copy ∧ w.chunk.rest = []) ∨ w.phase = .back) ∧
    nextWindowSafe n (radixWindowTick w).1

private def nextWindowTariff : RadixWindowPhase → Nat
  | .back => 2
  | _ => 1

private def nextWindowCost : Nat → RadixWindow → Nat
  | 0,_ => 0
  | n+1,w => nextWindowTariff w.phase+nextWindowCost n (radixWindowTick w).1

private theorem nextWindowAppend (m n : Nat) (w : RadixWindow)
    (A : nextWindowSafe m w) (B : nextWindowSafe n (execute radixWindowTick m w).1) :
    nextWindowSafe (m+n) w ∧ nextWindowCost (m+n) w =
      nextWindowCost m w+nextWindowCost n (execute radixWindowTick m w).1 := by
  induction m generalizing w with
  | zero => simpa only [Nat.zero_add,nextWindowCost,execute.eq_1] using And.intro B (rfl :
      nextWindowCost n (execute radixWindowTick 0 w).1 = nextWindowCost n (execute radixWindowTick 0 w).1)
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    have K := ih (radixWindowTick w).1 A.2 B
    refine ⟨⟨A.1,K.1⟩,?_⟩
    simp only [nextWindowCost,execute.eq_2,K.2,Nat.add_assoc]

private theorem nextWindowCopyClock (ruler src ps pr pb : List Bool) :
    let w : RadixWindow := ⟨.copy,⟨ps,src⟩,⟨pr,ruler⟩,⟨pb,[]⟩⟩
    let n := ruler.length+1
    let out := (execute radixWindowTick n w).1
    nextWindowSafe n w ∧ nextWindowCost n w = n ∧ out.phase = .back ∧
      out.width.past.length = ruler.length+pr.length ∧ out.chunk.past.length = ruler.length+pb.length := by
  induction ruler generalizing src ps pr pb with
  | nil =>
    refine ⟨⟨Or.inl ⟨rfl,rfl⟩,trivial⟩,rfl,rfl,?_,?_⟩
    · change pr.length = 0+pr.length; omega
    · change pb.length = 0+pb.length; omega
  | cons a as ih =>
    cases src with
    | nil =>
      let v : RadixWindow := ⟨.copy,⟨ps,[]⟩,⟨a::pr,as⟩,⟨false::pb,[]⟩⟩
      have F := ih [] ps (a::pr) (false::pb)
      refine ⟨⟨Or.inl ⟨rfl,rfl⟩,F.1⟩,?_,F.2.2.1,?_,?_⟩
      · change 1 + nextWindowCost (as.length+1) v = _
        rw [show nextWindowCost (as.length+1) v = as.length+1 from F.2.1,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) v).1.width.past.length = _
        rw [show (execute radixWindowTick (as.length+1) v).1.width.past.length = as.length+(a::pr).length
          from F.2.2.2.1,List.length_cons,List.length_cons]; omega
      · change (execute radixWindowTick (as.length+1) v).1.chunk.past.length = _
        rw [show (execute radixWindowTick (as.length+1) v).1.chunk.past.length = as.length+(false::pb).length
          from F.2.2.2.2,List.length_cons,List.length_cons]; omega
    | cons b bs =>
      let v : RadixWindow := ⟨.copy,⟨b::ps,bs⟩,⟨a::pr,as⟩,⟨b::pb,[]⟩⟩
      have F := ih bs (b::ps) (a::pr) (b::pb)
      refine ⟨⟨Or.inl ⟨rfl,rfl⟩,F.1⟩,?_,F.2.2.1,?_,?_⟩
      · change 1 + nextWindowCost (as.length+1) v = _
        rw [show nextWindowCost (as.length+1) v = as.length+1 from F.2.1,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) v).1.width.past.length = _
        rw [show (execute radixWindowTick (as.length+1) v).1.width.past.length = as.length+(a::pr).length
          from F.2.2.2.1,List.length_cons,List.length_cons]; omega
      · change (execute radixWindowTick (as.length+1) v).1.chunk.past.length = _
        rw [show (execute radixWindowTick (as.length+1) v).1.chunk.past.length = as.length+(b::pb).length
          from F.2.2.2.2,List.length_cons,List.length_cons]; omega

private theorem nextWindowBackClock (r c : List Bool) (x : WordHead) (xr xc : List Bool)
    (H : r.length = c.length) :
    let w : RadixWindow := ⟨.back,x,⟨r,xr⟩,⟨c,xc⟩⟩
    nextWindowSafe (r.length+1) w ∧ nextWindowCost (r.length+1) w = 2*(r.length+1) := by
  induction r generalizing c xr xc with
  | nil => exact ⟨⟨Or.inr rfl,trivial⟩,rfl⟩
  | cons a as ih =>
    cases c with
    | nil => simp at H
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at H
      have F := ih bs (a::xr) (b::xc) H
      refine ⟨⟨Or.inr rfl,F.1⟩,?_⟩
      change 2 + nextWindowCost (as.length+1) ⟨.back,x,⟨as,a::xr⟩,⟨bs,b::xc⟩⟩ = _
      rw [F.2,List.length_cons]; omega

private theorem nextWindowClock (ruler src pre : List Bool) :
    let w : RadixWindow := ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
    nextWindowSafe (2*ruler.length+2) w ∧ nextWindowCost (2*ruler.length+2) w = 3*ruler.length+3 := by
  intro w
  let n := ruler.length+1
  let v := (execute radixWindowTick n w).1
  have C := nextWindowCopyClock ruler src pre [] []
  have A : nextWindowSafe n w := C.1
  have Cost : nextWindowCost n w = n := C.2.1
  have Phase : v.phase = .back := C.2.2.1
  have W : v.width.past.length = ruler.length := by simpa only [v,w,n,List.length_nil,Nat.add_zero] using C.2.2.2.1
  have Z : v.chunk.past.length = ruler.length := by simpa only [v,w,n,List.length_nil,Nat.add_zero] using C.2.2.2.2
  have F (q : RadixWindow) (E : q.phase = .back) : q = ⟨.back,q.product,q.width,q.chunk⟩ := by
    rcases q with ⟨ph,x,y,c⟩
    change ph = .back at E
    subst ph
    rfl
  have S := F v Phase
  have Q : nextWindowSafe n v ∧ nextWindowCost n v = 2*n := by
    have T := nextWindowBackClock v.width.past v.chunk.past v.product v.width.rest v.chunk.rest (W.trans Z.symm)
    rw [W] at T
    exact (by
      change nextWindowSafe n ⟨.back,v.product,v.width,v.chunk⟩ ∧
        nextWindowCost n ⟨.back,v.product,v.width,v.chunk⟩ = 2*n at T
      rw [← S] at T
      exact T)
  rw [show 2*ruler.length+2 = n+n by dsimp [n]; omega]
  obtain ⟨H,E⟩ := nextWindowAppend n n w A Q.1
  exact ⟨H,by rw [E,Cost,Q.2]; dsimp [n]; omega⟩


private def nextOperandCopy {k : Nat} (j : Fin k) (w : RadixWindow) (p : ToomPoints k)
    (delay : WordHead) : ToomOperandState k := .copy j w p delay

private def nextOperandSite {k : Nat} (j : Fin k) (w : RadixWindow) (p : ToomPoints k)
    (delay : WordHead) : ToomOperandState k :=
  .site j ⟨0,by omega⟩ p ⟨w.product,w.width⟩ w.chunk delay

private theorem nextOperandRefStep {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (delay : WordHead) (w : RadixWindow) (H : w.phase ≠ .ready) :
    toomFlatTick hk (flatFirstOperandRef a z marks hold parking (nextOperandCopy j w p delay)) =
      (flatFirstOperandRef a z marks hold parking (nextOperandCopy j (radixWindowTick w).1 p delay),
        (radixWindowTick w).2) := by
  rcases w with ⟨q,m,r,c⟩
  cases q with
  | copy | back => rfl
  | ready => exact False.elim (H rfl)

private theorem nextOperandRefStart {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (ports : ToomOperandPorts) (scratch delay : WordHead) :
    toomFlatTick hk (flatFirstOperandRef a z marks hold parking
      (.limb ⟨j.val,by have := j.isLt; omega⟩ p ports scratch delay)) =
      (flatFirstOperandRef a z marks hold parking
        (nextOperandCopy j ⟨.copy,ports.source,ports.ruler,scratch⟩ p delay),[]) := by
  let view := flatFirstOperandRef a z marks hold parking
  change (let t := toomOperandTick (.limb ⟨j.val,by have := j.isLt; omega⟩ p ports scratch delay);
    (view t.1,t.2)) = _
  simp only [toomOperandTick,dite_eq_left j.isLt,nextOperandCopy,view]

private theorem nextOperandRefFence {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (p : ToomPoints k)
    (delay : WordHead) (w : RadixWindow) (H : w.phase = .ready) :
    toomFlatTick hk (flatFirstOperandRef a z marks hold parking (nextOperandCopy j w p delay)) =
      (flatFirstOperandRef a z marks hold parking (nextOperandSite j w p delay),[]) := by
  rcases w with ⟨ph,x,y,c⟩
  change ph = .ready at H
  subst ph
  rfl

private theorem nextWindowSilent (w : RadixWindow) : (radixWindowTick w).2 = [] := by
  rcases w with ⟨q,⟨ps,xs⟩,⟨pr,rs⟩,⟨pc,cs⟩⟩
  cases q with
  | copy => cases rs <;> cases xs <;> rfl
  | back => cases pr <;> cases pc <;> rfl
  | ready => rfl

private theorem nextWindowExec {B : Type} {k : Nat} (hk : 0 < k) (n : Nat)
    (s : FlatOperandBitState k) (w : RadixWindow) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (stack : ToomRoleStack k) (marks : List Unit) (j : Fin k) (p : ToomPoints k) (delay : WordHead)
    (V : FlatOperandBitView s w) (H : nextWindowSafe n w) :
    ∃ r, execute flatOperandBitTick (nextWindowCost n w) s = (r,[]) ∧
      execute (toomFlatTick hk) n (flatFirstOperandRef s.layout stack marks hold parking
        (nextOperandCopy j w p delay)) =
        (flatFirstOperandRef s.layout stack marks hold parking
          (nextOperandCopy j (execute radixWindowTick n w).1 p delay),[]) ∧
      FlatOperandBitView r (execute radixWindowTick n w).1 := by
  induction n generalizing s w with
  | zero => exact ⟨s,rfl,rfl,V⟩
  | succ n ih =>
    have D : w.phase ≠ .ready := by
      rcases H.1 with h|h
      · intro E; rw [h.1] at E; cases E
      · intro E; rw [h] at E; cases E
    have One : ∃ t, execute flatOperandBitTick (nextWindowTariff w.phase) s = (t,[]) ∧
        FlatOperandBitView t (radixWindowTick w).1 := by
      rcases H.1 with h|h
      · rw [h.1]; exact flatOperandCopyStep s w V h.1 h.2
      · rw [h]; exact flatOperandBackStep s w V h
    obtain ⟨t,A,W⟩ := One
    have R : t.layout = s.layout := by
      have J := flatOperandPreserved s (nextWindowTariff w.phase)
      rw [A] at J
      exact J.layout
    obtain ⟨u,F,G,U⟩ := ih t (radixWindowTick w).1 W H.2
    rw [R] at G
    refine ⟨u,?_,?_,U⟩
    · rw [nextWindowCost,execute_add,A]
      simp only [F,List.nil_append]
    · simp only [execute.eq_2,nextOperandRefStep hk s.layout stack marks hold parking j p delay w D,
        nextWindowSilent,G,List.nil_append]

private theorem nextWindowBitBegin {k : Nat} (s : FlatOperandBitState k) (H : s.phase = .limb) :
    execute flatOperandBitTick 1 s = ({s with phase := .copy},[]) := by
  rcases s with ⟨ph,a,b,z,d⟩
  change ph = .limb at H
  subst ph
  let bank := fun i => if i=flatOperandRole a 0 then b i else if i=flatOperandRole a 1
    then b i else if i=flatOperandRole a 2 then b i else b i
  have E : bank = b := by funext i; simp [bank]
  change ((⟨.copy,a,bank,z,d⟩ : FlatOperandBitState k),([] : List Bool)) =
    (⟨.copy,a,b,z,d⟩,[])
  rw [E]

private theorem nextWindowBitEnd {k : Nat} (s : FlatOperandBitState k) (H : s.phase = .windowReady) :
    execute flatOperandBitTick 1 s = ({s with phase := .site},[]) := by
  rcases s with ⟨ph,a,b,z,d⟩
  change ph = .windowReady at H
  subst ph
  let bank := fun i => if i=flatOperandRole a 0 then b i else if i=flatOperandRole a 1
    then b i else if i=flatOperandRole a 2 then b i else b i
  have E : bank = b := by funext i; simp [bank]
  change ((⟨.site,a,bank,z,d⟩ : FlatOperandBitState k),([] : List Bool)) =
    (⟨.site,a,b,z,d⟩,[])
  rw [E]

/-- A paid later left-window run on the original raw-source cursor.
The already consumed prefix is retained rather than remounted at zero. -/
theorem mountedToomFlatLaterOperandWindow {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k)
    (p : ToomPoints k) (delay : WordHead) (ruler pre src : List Bool)
    (P : s.phase = .limb)
    (X : WordBitView (s.bank (flatOperandRole s.layout 0)) ⟨pre,src⟩)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨[],ruler⟩)
    (Z : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨[],[]⟩) :
    let w := flatNextOperandWindow ruler pre src
    ∃ out, execute flatOperandBitTick (3*ruler.length+5) s = (out,[]) ∧
      execute (toomFlatTick hk) (2*ruler.length+4)
        (flatFirstOperandRef s.layout stack marks hold parking
          (.limb ⟨j.val,by have := j.isLt; omega⟩ p ⟨⟨pre,src⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ delay)) =
        (flatFirstOperandRef s.layout stack marks hold parking (nextOperandSite j w p delay),[]) ∧
      out.phase = .site ∧ (∀ i, WordBitView (out.bank (flatOperandRole out.layout i))
        (flatOperandWord w i)) ∧ FlatOperandPreserved s out := by
  intro w
  let copy := {s with phase := .copy}
  let buf : RadixWindow := ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  let n := 2*ruler.length+2
  let m := 3*ruler.length+3
  have Gate : execute flatOperandBitTick 1 s = (copy,[]) := nextWindowBitBegin s P
  have C : FlatOperandBitView copy buf := by
    refine ⟨rfl,?_⟩
    intro i
    fin_cases i
    · exact X
    · exact Y
    · exact Z
  obtain ⟨Safe,Cost⟩ := nextWindowClock ruler src pre
  obtain ⟨last,A,B,V⟩ := nextWindowExec hk n copy buf hold parking stack marks j p delay C Safe
  have R : execute radixWindowTick n buf = (w,[]) := radixWindowRun ruler src pre
  change nextWindowCost n buf = m at Cost
  rw [Cost] at A
  rw [R] at B V
  have LC : copy.layout = s.layout := rfl
  rw [LC] at B
  let out := {last with phase := .site}
  have Fence : execute flatOperandBitTick 1 last = (out,[]) := nextWindowBitEnd last V.phase
  have StartRef := nextOperandRefStart hk s.layout stack marks hold parking j p
    ⟨⟨pre,src⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ delay
  have FenceRef := nextOperandRefFence hk s.layout stack marks hold parking j p delay w rfl
  have Exec : execute flatOperandBitTick (3*ruler.length+5) s = (out,[]) := by
    rw [show 3*ruler.length+5 = (1+m)+1 by unfold m; omega,execute_add,execute_add,Gate]
    simp only [A,Fence,List.nil_append]
  have Pres := flatOperandPreserved s (3*ruler.length+5)
  rw [Exec] at Pres
  refine ⟨out,Exec,?_,rfl,V.words,Pres⟩
  rw [show 2*ruler.length+4 = (1+n)+1 by unfold n; omega,execute_add,execute_add]
  have RStart : execute (toomFlatTick hk) 1
      (flatFirstOperandRef s.layout stack marks hold parking
        (.limb ⟨j.val,by have := j.isLt; omega⟩ p ⟨⟨pre,src⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ delay)) =
      (flatFirstOperandRef s.layout stack marks hold parking (nextOperandCopy j buf p delay),[]) := by
    simp only [execute.eq_2,execute.eq_1,StartRef,List.nil_append]; rfl
  have REnd : execute (toomFlatTick hk) 1 (flatFirstOperandRef s.layout stack marks hold parking
      (nextOperandCopy j w p delay)) =
      (flatFirstOperandRef s.layout stack marks hold parking (nextOperandSite j w p delay),[]) := by
    simp only [execute.eq_2,execute.eq_1,FenceRef,List.nil_append]
  simp only [RStart,B,REnd,List.nil_append]


/-- The actual operand coefficient, not the first-limb constant one.
For fixed arity both coordinates and the carry type are finite. -/
def flatLaterOperandRate {k : Nat} (j : Fin k) (i : Fin (toomPointCount k)) : Int :=
  (i.val^j.val : Nat)

structure FlatLaterOperandIssue (k : Nat) (j : Fin k) (i : Fin (toomPointCount k)) where
  active : Bool
  phase : SignedBitPhase (flatLaterOperandRate j i)
  board : FlatOperandBitState k

def flatLaterOperandIssueTick {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) : FlatLaterOperandIssue k j i × List Bool :=
  if s.active then (s,[])
  else match s.board.phase with
    | .site => ({s with active := true, phase := .scan (fixedCarryZero (flatLaterOperandRate j i))},[])
    | _ => (s,[])

/-- Cursors are the existing original physical left point, operand
delay and currently mounted scratch. No additional pair is allocated. -/
def flatLaterOperandRead {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) : SignedBitState (flatLaterOperandRate j i) :=
  let r := flatOperandSignedRoles s.board.layout i
  ⟨s.phase,⟨s.board.bank r.accumulator,s.board.bank r.delay,s.board.bank r.sample⟩⟩

private def flatLaterOperandAddState {k : Nat} (j : Fin k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts)
    (q : SignedContributionState (flatLaterOperandRate j i)) : ToomOperandState k :=
  .add j i (fun t => p t.val) ports q

/-- The actual original site instruction enters the signed primitive
with rate i^j and exactly the selected mounted operands. It costs one
phase-only tick; it does not execute the later signed scan or assume
an overflow/cost theorem for that scan. -/
theorem mountedToomFlatLaterOperandIssue {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (acc delay sample : List Bool)
    (H : s.phase = .site) (P : p i = ⟨[],acc⟩)
    (X : WordBitView (s.bank (flatOperandSignedRoles s.layout i).accumulator) ⟨[],acc⟩)
    (D : WordBitView (s.bank (flatOperandSignedRoles s.layout i).delay) ⟨[],delay⟩)
    (Y : WordBitView (s.bank (flatOperandSignedRoles s.layout i).sample) ⟨[],sample⟩) :
    let c := flatLaterOperandRate j i
    let start : FlatLaterOperandIssue k j i := ⟨false,.ready,s⟩
    let out : FlatLaterOperandIssue k j i := ⟨true,.scan (fixedCarryZero c),s⟩
    execute flatLaterOperandIssueTick 1 start = (out,[]) ∧
      SignedBitView (flatLaterOperandRead out) (fixedContributionInput c acc delay sample) ∧
      toomFlatTick hk (flatFirstOperandRef s.layout stack marks hold parking
        (.site j ⟨i.val,by have := i.isLt; omega⟩ p ports ⟨[],sample⟩ ⟨[],delay⟩)) =
        (flatFirstOperandRef s.layout stack marks hold parking
          (flatLaterOperandAddState j i p ports (fixedContributionInput c acc delay sample)),[]) := by
  intro c start out
  refine ⟨by simp [execute,flatLaterOperandIssueTick,H,start,out,c],⟨rfl,X,D,Y⟩,?_⟩
  let view := flatFirstOperandRef s.layout stack marks hold parking
  change (let t := toomOperandTick (.site j ⟨i.val,by have := i.isLt; omega⟩ p ports
    ⟨[],sample⟩ ⟨[],delay⟩); (view t.1,t.2)) = _
  simp only [toomOperandTick,dite_eq_left i.isLt,flatLaterOperandAddState,fixedContributionInput,P,view]
  rfl


private def nextLimbHold {B : Type} {k : Nat} (right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomLeftHold B k :=
  ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
    ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩

def flatSecondLimbIndex {k : Nat} (hk : 1 < k) : Fin k := ⟨1,hk⟩

def flatSecondLimbSignedEntry {B : Type} {k : Nat} (hk : 1 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k) : ToomFlatState B k :=
  let w := flatFanPreparedState (k := k) ruler
  let c := flatOperandPreparedWindow ruler src
  let q := toomPointWidth ruler.length k
  let value := canonicalBits q (represented id c.chunk.rest)
  let p := flatFirstLimbPointWord (toomPointCount k) q value
  let j := flatSecondLimbIndex hk
  let i := flatOperandFirstPoint (by omega : 0 < k)
  let next := flatNextOperandWindow ruler c.product.past c.product.rest
  flatFirstOperandRef a stack marks (nextLimbHold right extent fixed w) fixed.parking
    (flatLaterOperandAddState j i p ⟨next.product,next.width⟩
      (fixedContributionInput (flatLaterOperandRate j i) value [] next.chunk.rest))

/-- The actual first-to-second-left-limb boundary: erase the mounted
first scratch, copy the second window at the inherited source cursor,
and issue its original site zero with rate 0^1, not 0^0. The carried
point values, operand delay and both continuation carriers persist.
The second signed pass itself is deliberately not run. -/
theorem mountedToomFlatSecondLimbIssue {B : Type} {k : Nat} (hk : 1 < k)
    (s : FlatFirstLimbBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k)
    (H : s.phase = .eraseGather)
    (X : WordBitView (s.bank (flatOperandRole s.layout 0)) (flatOperandPreparedWindow ruler src).product)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨[],ruler⟩)
    (C : WordBitView (s.bank (flatOperandRole s.layout 2)) (flatOperandPreparedWindow ruler src).chunk)
    (D : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩)
    (A : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.left i)))
      ⟨[],canonicalBits (toomPointWidth ruler.length k)
        (represented id (flatOperandPreparedWindow ruler src).chunk.rest)⟩) :
    let j := flatSecondLimbIndex hk
    let i := flatOperandFirstPoint (by omega : 0 < k)
    let w := flatOperandPreparedWindow ruler src
    let next := flatNextOperandWindow ruler w.product.past w.product.rest
    let value := canonicalBits (toomPointWidth ruler.length k) (represented id w.chunk.rest)
    ∃ (eraseStart clean : FlatLimbEraseBitState k) (windowStart windowOut : FlatOperandBitState k)
      (issued : FlatLaterOperandIssue k j i),
      flatLimbEraseEnter s = some eraseStart ∧ eraseStart.bank = s.bank ∧
      execute flatLimbEraseBitTick (3*ruler.length+4) eraseStart = (clean,[]) ∧
      WordBitView (clean.bank (flatOperandRole clean.layout 2)) ⟨[],[]⟩ ∧
      flatLimbWindowEnter clean = some windowStart ∧ windowStart.bank = clean.bank ∧
      execute flatOperandBitTick (3*ruler.length+5) windowStart = (windowOut,[]) ∧
      execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩ = (issued,[]) ∧
      issued.active = true ∧ issued.board = windowOut ∧
      ChargedSegment (toomFlatTick (by omega : 0 < k))
        (flatFirstLimbEraseEntry (by omega : 0 < k) s.layout stack marks src ruler right extent fixed)
        (flatSecondLimbSignedEntry hk s.layout stack marks src ruler right extent fixed)
        [] (4*ruler.length+8) ∧
      SignedBitView (flatLaterOperandRead issued) (fixedContributionInput (flatLaterOperandRate j i)
        value [] next.chunk.rest) ∧
      (∀ r, WordBitView (issued.board.bank (flatOperandRole issued.board.layout r)) (flatOperandWord next r)) ∧
      issued.board.layout = s.layout ∧ issued.board.stack = s.stack ∧ issued.board.depth = s.depth ∧
      (∀ r, (∀ a, r ≠ flatOperandRole s.layout a) → issued.board.bank r = s.bank r) := by
  intro j i w next value
  let hp : 0 < k := by omega
  let q := toomPointWidth ruler.length k
  let p := flatFirstLimbPointWord (k := k) (toomPointCount k) q value
  let hold := nextLimbHold right extent fixed (flatFanPreparedState (k := k) ruler)
  let eraseStart : FlatLimbEraseBitState k := ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  let sample := w.chunk.rest
  have SL : sample.length = ruler.length := paddedWindowLength _ _
  obtain ⟨clean,ER,EP,Empty,Keep⟩ := flatLimbEraseBits eraseStart sample rfl C
  rw [SL] at ER
  let windowStart : FlatOperandBitState k := ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have CleanL : clean.layout = s.layout := Keep.layout
  have NoScratch (i : Fin 3) (N : i ≠ 2) :
      clean.bank (flatOperandRole clean.layout i) = s.bank (flatOperandRole s.layout i) := by
    rw [CleanL]
    exact Keep.other _ (fun h => N ((flatOperandRole s.layout).injective h))
  have InputX : WordBitView (windowStart.bank (flatOperandRole windowStart.layout 0))
      ⟨w.product.past,w.product.rest⟩ := by
    change WordBitView (clean.bank (flatOperandRole clean.layout 0)) _
    rw [NoScratch 0 (by decide)]
    exact X
  have InputY : WordBitView (windowStart.bank (flatOperandRole windowStart.layout 1)) ⟨[],ruler⟩ := by
    change WordBitView (clean.bank (flatOperandRole clean.layout 1)) _
    rw [NoScratch 1 (by decide)]
    exact Y
  obtain ⟨windowOut,WR,RF,Stage,Words,Frame⟩ :=
    mountedToomFlatLaterOperandWindow hp windowStart stack marks hold fixed.parking j p ⟨[],[]⟩
      ruler w.product.past w.product.rest rfl InputX InputY Empty
  have WL : windowOut.layout = s.layout := Frame.layout.trans CleanL
  have Unchanged (r : ToomGlobalRole k) (N : ∀ a, r ≠ flatOperandRole s.layout a) :
      windowOut.bank r = s.bank r :=
    (Frame.other r (fun a => by rw [show windowStart.layout=s.layout from CleanL]; exact N a)).trans
      (Keep.other r (N 2))
  have A0 : WordBitView (windowOut.bank (flatOperandSignedRoles windowOut.layout i).accumulator) ⟨[],value⟩ := by
    rw [WL]
    change WordBitView (windowOut.bank (flatFanRole s.layout (.left i))) ⟨[],value⟩
    rw [Unchanged _ (flatFirstLimbPointAwayWindow s.layout i)]
    exact A i
  have Delay : WordBitView (windowOut.bank (flatOperandSignedRoles windowOut.layout i).delay) ⟨[],[]⟩ := by
    rw [WL]
    change WordBitView (windowOut.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩
    rw [Unchanged _ (flatOperandDelayAwayWindow s.layout)]
    exact D
  have P0 : p i = ⟨[],value⟩ := by
    have I := i.isLt
    simp only [p,flatFirstLimbPointWord,ite_eq_left I]
  obtain ⟨Gate,View,RefIssue⟩ := mountedToomFlatLaterOperandIssue hp windowOut stack marks hold fixed.parking
    j i p ⟨next.product,next.width⟩ value [] next.chunk.rest Stage P0 A0 Delay (Words 2)
  rw [WL] at RefIssue
  have EraseRef := flatNextLimbEraseRef hp s.layout stack marks hold fixed.parking
    (⟨0,hp⟩ : Fin k) p ⟨w.product,w.width⟩ ⟨[],[]⟩ sample
  rw [SL] at EraseRef
  have WindowFrame : windowStart.layout = s.layout := CleanL
  rw [WindowFrame] at RF
  have WindowRef : ChargedSegment (toomFlatTick hp)
      (flatFirstOperandRef s.layout stack marks hold fixed.parking
        (.limb ⟨j.val,by have := j.isLt; omega⟩ p ⟨⟨w.product.past,w.product.rest⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩))
      (flatFirstOperandRef s.layout stack marks hold fixed.parking (nextOperandSite j next p ⟨[],[]⟩))
      [] (2*ruler.length+4) := ⟨_,Nat.le_refl _,RF⟩
  have IssueRef : ChargedSegment (toomFlatTick hp)
      (flatFirstOperandRef s.layout stack marks hold fixed.parking (nextOperandSite j next p ⟨[],[]⟩))
      (flatSecondLimbSignedEntry hk s.layout stack marks src ruler right extent fixed) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have E : toomFlatTick hp (flatFirstOperandRef s.layout stack marks hold fixed.parking
      (nextOperandSite j next p ⟨[],[]⟩)) =
      (flatSecondLimbSignedEntry hk s.layout stack marks src ruler right extent fixed,[]) := RefIssue
    simp only [execute.eq_2,execute.eq_1,E,List.nil_append]
  have Whole : ChargedSegment (toomFlatTick hp)
      (flatFirstLimbEraseEntry hp s.layout stack marks src ruler right extent fixed)
      (flatSecondLimbSignedEntry hk s.layout stack marks src ruler right extent fixed) [] (4*ruler.length+8) := by
    have Q := EraseRef.join WindowRef
    obtain ⟨t,L,R⟩ := Q.join IssueRef
    exact ⟨t,by omega,R⟩
  exact ⟨eraseStart,clean,windowStart,windowOut,⟨true,.scan (fixedCarryZero (flatLaterOperandRate j i)),windowOut⟩,
    by simp only [flatLimbEraseEnter,H,eraseStart],rfl,ER,Empty,by simp only [flatLimbWindowEnter,EP,windowStart],rfl,
    WR,Gate,rfl,rfl,Whole,View,Words,WL,Frame.stack.trans Keep.stack,Frame.depth.trans Keep.depth,Unchanged⟩

end PrimeFieldTapeLedger.ReducedAddTape
