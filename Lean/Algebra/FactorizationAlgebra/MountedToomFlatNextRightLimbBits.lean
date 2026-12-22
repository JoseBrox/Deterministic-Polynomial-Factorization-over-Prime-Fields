import FactorizationAlgebra.MountedToomFlatNextLeftLimbBits
import FactorizationAlgebra.MountedToomFlatRightSecondBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def nextRightBlank : WordHead := ⟨[],[]⟩

private def rsEraseDone (s : EraseHead Bool) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rsEraseIdle (s : EraseHead Bool) (H : rsEraseDone s = true) :
    eraseHeadTick s = (s,[]) := by
  rcases s with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private def rsAfterLimb {k : Nat} (j : Fin k) : Fin (k+1) := ⟨j.val+1,by omega⟩

private theorem rsEraseRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (j : Fin k) (p : ToomPoints k) (ports : ToomOperandPorts) (sample : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (.erase j ⟨.gather,[],sample⟩ p ports nextRightBlank))
      (flatRightOperandRef a z marks hold park (.limb (rsAfterLimb j) p ports nextRightBlank nextRightBlank))
      [] (2*sample.length+3) := by
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun s => ref (.erase j s p ports nextRightBlank)
  let exit := fun (s : EraseHead Bool) => ref (.limb (rsAfterLimb j) p ports ⟨s.past,s.rest⟩ nextRightBlank)
  have R := toomChargedRoute eraseHeadTick (toomFlatTick hk) rsEraseDone stay exit rsEraseIdle
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (eraseHeadRun [] sample) rfl
  simpa only [eraseCost,List.length_nil,Nat.zero_add,show 2*sample.length+2+1=2*sample.length+3 by omega,
    stay,exit,nextRightBlank] using R

private def rsWindowReady (w : RadixWindow) : Bool :=
  match w.phase with | .ready => true | _ => false

private theorem rsWindowIdle (w : RadixWindow) (H : rsWindowReady w = true) :
    radixWindowTick w = (w,[]) := by
  rcases w with ⟨p,_,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem rsCopyRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails) (j : Fin k)
    (p : ToomPoints k) (ruler pre rem : List Bool) :
    let w := flatNextOperandWindow ruler pre rem
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park
        (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ nextRightBlank nextRightBlank))
      (flatRightOperandRef a z marks hold park
        (.site j ⟨0,by omega⟩ p ⟨w.product,w.width⟩ w.chunk nextRightBlank)) [] (2*ruler.length+4) := by
  intro w
  let buf : RadixWindow := ⟨.copy,⟨pre,rem⟩,⟨[],ruler⟩,nextRightBlank⟩
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun t => ref (.copy j t p nextRightBlank)
  let exit := fun t : RadixWindow => ref (.site j ⟨0,by omega⟩ p ⟨t.product,t.width⟩ t.chunk nextRightBlank)
  have Win : execute radixWindowTick (2*ruler.length+2) buf = (w,[]) := radixWindowRun ruler rem pre
  have Run : ChargedSegment (toomFlatTick hk) (stay buf) (exit w) [] (2*ruler.length+2+1) :=
    toomChargedRoute radixWindowTick (toomFlatTick hk) rsWindowReady stay exit rsWindowIdle
      (by intro t H; rcases t with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction)
      (by intro t H; rcases t with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction) Win rfl
  let start := ref (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ nextRightBlank nextRightBlank)
  have G : toomFlatTick hk start = (stay buf,[]) := by
    change (let t := toomOperandTick (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ nextRightBlank nextRightBlank);
      (ref t.1,t.2)) = _
    simp only [toomOperandTick,dite_eq_left j.isLt,buf,stay]
  have Gate : ChargedSegment (toomFlatTick hk) start (stay buf) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,G,List.nil_append]⟩
  obtain ⟨n,C,E⟩ := Gate.join Run
  exact ⟨n,by omega,E⟩

private theorem rsSitesRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (w : Nat) (src : List Bool) (j : Fin k) (ports : ToomOperandPorts)
    (m : Nat) (M : m ≤ toomPointCount k) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨0,by omega⟩ ports))
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨m,by omega⟩ ports))
      [] (m*(2*toomPointWidth w k+4)) := by
  induction m with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ m ih =>
    let i : Fin (toomPointCount k) := ⟨m,by omega⟩
    have B := flatRightAdvancedSiteRef hk a z marks hold park w src j i ports
    simpa only [Nat.succ_mul,i,List.nil_append] using (ih (by omega)).join B


inductive FlatNextRightLimbBits (k : Nat) where
  | terminal (j : Fin k) (s : FlatLaterSites k j)
  | erase (j : Fin k) (s : FlatLimbEraseBitState k)
  | window (j : Fin k) (s : FlatOperandBitState k)
  | sites (j : Fin k) (s : FlatLaterSites k j)

/-- Actual fixed-role right sequel. The eraser selects the one common
scratch; copy and signed execution select the existing right source
and points on the same board. The two typed retags cost real ticks. -/
def flatNextRightLimbTick {k : Nat} (s : FlatNextRightLimbBits k) : FlatNextRightLimbBits k × List Bool :=
  match s with
  | .terminal j t => match t.phase with
    | .site m =>
      if m.val=toomPointCount k then
        if H : j.val+1<k then
          let b := t.board
          (.erase (flatNextLeftIndex j H) ⟨.gather,b.layout,b.bank,b.stack,b.depth⟩,[])
        else (s,[])
      else (s,[])
    | _ => (s,[])
  | .erase j t => match t.phase with
    | .limb => (.window j ⟨.limb,t.layout,t.bank,t.stack,t.depth⟩,[])
    | _ => let q := flatLimbEraseBitTick t; (.erase j q.1,q.2)
  | .window j t => match t.phase with
    | .site => (.sites j ⟨.site 0,t⟩,[])
    | _ => let q := flatRightCopyTick t; (.window j q.1,q.2)
  | .sites j t => let q := flatRightSitesTick t; (.sites j q.1,q.2)

private def rightEraseDone {k : Nat} (s : FlatLimbEraseBitState k) : Bool :=
  match s.phase with | .limb => true | _ => false

private def rightEraseExit {k : Nat} (j : Fin k) (s : FlatLimbEraseBitState k) : FlatNextRightLimbBits k :=
  .window j ⟨.limb,s.layout,s.bank,s.stack,s.depth⟩

private theorem rightEraseRoute {k : Nat} (j : Fin k) (s t : FlatLimbEraseBitState k) (n : Nat)
    (E : execute flatLimbEraseBitTick n s=(t,[])) (D : t.phase=.limb) :
    ChargedSegment flatNextRightLimbTick (.erase j s) (rightEraseExit j t) [] (n+1) :=
  toomChargedRoute flatLimbEraseBitTick flatNextRightLimbTick rightEraseDone (.erase j) (rightEraseExit j)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction) E
    (by simp only [rightEraseDone,D])

private def rightWindowDone {k : Nat} (s : FlatOperandBitState k) : Bool :=
  match s.phase with | .site => true | _ => false

private theorem rightWindowIdle {k : Nat} (s : FlatOperandBitState k) (H : rightWindowDone s=true) :
    flatRightCopyTick s=(s,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  let v := flatRightViewLayout a
  let bank (x : ToomGlobalRole k) : Bool → ContinuationBitTape :=
    if x=flatOperandRole v 0 then b x else if x=flatOperandRole v 1 then b x
    else if x=flatOperandRole v 2 then b x else b x
  change ((⟨.site,a,bank,z,d⟩ : FlatOperandBitState k),[]) = _
  have E : bank=b := funext (fun x => by simp [bank])
  rw [E]

private theorem rightWindowRoute {k : Nat} (j : Fin k) (s t : FlatOperandBitState k) (n : Nat)
    (E : execute flatRightCopyTick n s=(t,[])) (D : t.phase=.site) :
    ChargedSegment flatNextRightLimbTick (.window j s) (.sites j ⟨.site 0,t⟩) [] (n+1) :=
  toomChargedRoute flatRightCopyTick flatNextRightLimbTick rightWindowDone (.window j)
    (fun q => .sites j ⟨.site 0,q⟩) rightWindowIdle
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction) E
    (by simp only [rightWindowDone,D])

private theorem rightSitesLift {k : Nat} (j : Fin k) (n : Nat) (s : FlatLaterSites k j) :
    execute flatNextRightLimbTick n (.sites j s) =
      (.sites j (execute flatRightSitesTick n s).1,(execute flatRightSitesTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatNextRightLimbTick n (.sites j (flatRightSitesTick s).1)).1,
      (flatRightSitesTick s).2++(execute flatNextRightLimbTick n (.sites j (flatRightSitesTick s).1)).2)=_
    rw [ih]

def flatNextRightFromErasePhysicalBudget (k w : Nat) : Nat :=
  6*w+11+toomPointCount k*(4*toomPointWidth w k+6)

def flatNextRightFromEraseReferenceBudget (k w : Nat) : Nat :=
  4*w+7+toomPointCount k*(2*toomPointWidth w k+4)

def flatNextRightEraseBoard {k : Nat} (s : FlatLimbEraseBitState k) : FlatOperandBitState k :=
  ⟨.site,s.layout,s.bank,s.stack,s.depth⟩

theorem flatNextRightPointApart {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (r : Fin 3) :
    flatFanRole a (.right i) ≠ flatRightOperandRole a r := by
  rw [← flatRightViewPoint,← flatRightViewSource]
  exact flatFirstLimbPointAwayWindow _ _ _

structure FlatNextRightLimbView {k : Nat} (s : FlatOperandBitState k) (ruler src : List Bool) (j : Fin k) : Prop where
  points : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.right i)))
    (flatLaterPointBank ruler.length k src j.val (toomPointCount k) i)
  delay : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩
  sample : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],toomLimbWord ruler.length src j.val⟩
  source : WordBitView (s.bank (flatRightOperandRole s.layout 0)) (flatNextLeftPorts ruler src (j.val+1)).source
  rulerView : WordBitView (s.bank (flatRightOperandRole s.layout 1)) ⟨[],ruler⟩

structure FlatNextRightLimbKeep {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ x, (∀ a, x≠flatRightOperandRole s.layout a) → x≠flatOperandDelayRole s.layout →
    (∀ i, x≠flatFanRole s.layout (.right i)) → t.bank x=s.bank x

def flatNextRightEraseRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (ruler src : List Bool) (j : Fin k) : ToomFlatState B k :=
  let w := ruler.length
  flatRightOperandRef a stack marks hold park
    (.erase j ⟨.gather,[],toomLimbWord w src j.val⟩ (flatLaterPointBank w k src j.val (toomPointCount k))
      (flatNextLeftPorts ruler src (j.val+1)) ⟨[],[]⟩)

structure FlatNextRightFromEraseReceipt {B : Type} {k : Nat} (hk : 0 < k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (H : j.val+1<k) (s : FlatLimbEraseBitState k) (t : FlatOperandBitState k) : Prop where
  bitRun : ChargedSegment flatNextRightLimbTick
    (.erase (flatNextLeftIndex j H) s)
    (.sites (flatNextLeftIndex j H) ⟨.site (flatNextLeftEnd k),t⟩) []
    (flatNextRightFromErasePhysicalBudget k ruler.length)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatNextRightEraseRef s.layout stack marks hold park ruler src j)
    (flatRightOperandRef s.layout stack marks hold park
      (flatLaterPrefixSite ruler.length src (flatNextLeftIndex j H) (flatNextLeftEnd k)
        (flatNextLeftPorts ruler src (j.val+2)))) []
    (flatNextRightFromEraseReferenceBudget k ruler.length)
  view : FlatNextRightLimbView t ruler src (flatNextLeftIndex j H)
  keep : FlatNextRightLimbKeep (flatNextRightEraseBoard s) t

/-- Mutable scratch and original right heads only. The first-right
entry already paid its terminal gate, so this core starts at the
actual erase state and does not spend that original tick again. -/
theorem mountedToomFlatNextRightFromErase {B : Type} {k : Nat} (hk : 0 < k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (H : j.val+1<k) (s : FlatLimbEraseBitState k)
    (At : s.phase=.gather) (V : FlatNextRightLimbView (flatNextRightEraseBoard s) ruler src j) :
    ∃ out, FlatNextRightFromEraseReceipt hk hold park stack marks ruler src j H s out := by
  let w := ruler.length
  let n := flatNextLeftEnd k
  let next := flatNextLeftIndex j H
  let p := flatLaterPointBank w k src j.val n.val
  let before := flatNextLeftPorts ruler src (j.val+1)
  let after := flatNextLeftPorts ruler src (j.val+2)
  let sample := toomLimbWord w src j.val
  let ref := flatRightOperandRef s.layout stack marks hold park
  have SL : sample.length=w := paddedWindowLength _ _
  obtain ⟨clean,ER,EP,Empty,EK⟩ := flatLimbEraseBits s sample At V.sample
  rw [SL] at ER
  let window : FlatOperandBitState k := ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have EraseRun := rightEraseRoute next s clean _ ER EP
  have RefErase := rsEraseRef hk s.layout stack marks hold park j p before sample
  rw [SL] at RefErase
  have WL : window.layout=s.layout := EK.layout
  have EraseKeep (x : ToomGlobalRole k) (N : x≠flatRightOperandRole s.layout 2) :
      window.bank x=s.bank x := EK.other x N
  have X : WordBitView (window.bank (flatRightOperandRole window.layout 0)) ⟨before.source.past,before.source.rest⟩ := by
    rw [WL,EraseKeep _ (flatRightOperandSourceAway s.layout 2)]
    exact V.source
  have Y : WordBitView (window.bank (flatRightOperandRole window.layout 1)) ⟨[],ruler⟩ := by
    change WordBitView (window.bank (flatOperandRole window.layout 1)) _
    rw [WL,EraseKeep _ (fun E => (by decide : (1:Fin 3)≠2) ((flatOperandRole s.layout).injective E))]
    exact V.rulerView
  obtain ⟨copied,C,CP,CK,CW⟩ := mountedToomFlatRightAdvancedWindow hk window next
    ruler before.source.past before.source.rest rfl X Y Empty
  have WindowRun := rightWindowRoute next window copied _ C CP
  have WindowEq : flatNextOperandWindow ruler before.source.past before.source.rest =
      ⟨.ready,after.source,after.ruler,⟨[],toomLimbWord w src next.val⟩⟩ :=
    flatNextLeftWindowExact ruler src (j.val+1)
  rw [WindowEq] at CW
  have CL : copied.layout=s.layout := CK.layout.trans WL
  have PointEq : p=flatLaterPointBank w k src next.val 0 := flatNextLeftPointPrefix w k src j.val
  have RefWindow : ChargedSegment (toomFlatTick hk)
      (ref (.limb ⟨next.val,by have := next.isLt; omega⟩ p before ⟨[],[]⟩ ⟨[],[]⟩))
      (ref (flatLaterPrefixSite w src next 0 after)) [] (2*w+4) := by
    have CR := rsCopyRef hk s.layout stack marks hold park next p ruler before.source.past before.source.rest
    dsimp only at CR
    rw [WindowEq,PointEq] at CR
    rw [PointEq]
    exact CR
  have New (x : ToomGlobalRole k) (N : ∀ r, x≠flatRightOperandRole s.layout r) : copied.bank x=s.bank x :=
    (CK.other x (by rw [WL]; exact N)).trans (EraseKeep x (N 2))
  have NP (i : Fin (toomPointCount k)) : WordBitView (copied.bank (flatFanRole copied.layout (.right i)))
      (flatLaterPointBank w k src next.val 0 i) := by
    rw [CL,New _ (flatNextRightPointApart s.layout i),← PointEq]
    exact V.points i
  have DP (v : Fin 3) : flatOperandDelayRole s.layout≠flatRightOperandRole s.layout v := by
    fin_cases v
    · intro E
      have K := s.layout.injective E
      cases K
    · exact flatOperandDelayAwayWindow s.layout 1
    · exact flatOperandDelayAwayWindow s.layout 2
  have D : WordBitView (copied.bank (flatOperandDelayRole copied.layout)) ⟨[],[]⟩ := by
    rw [CL,New _ DP]
    exact V.delay
  obtain ⟨out,S,OV,OD,OS,OK⟩ := mountedToomFlatRightAdvancedSites hk copied w src next CP NP D (CW 2)
  have Sites : ChargedSegment flatNextRightLimbTick (.sites next ⟨.site 0,copied⟩)
      (.sites next ⟨.site n,out⟩) [] (n.val*(4*toomPointWidth w k+6)) := by
    obtain ⟨m,M,E⟩ := S
    change execute flatRightSitesTick m (⟨.site 0,copied⟩ : FlatLaterSites k next)=(⟨.site n,out⟩,[]) at E
    exact ⟨m,M,by rw [rightSitesLift,E]⟩
  have RefSites := rsSitesRef hk s.layout stack marks hold park w src next after (toomPointCount k) (Nat.le_refl _)
  have FK : out.layout=s.layout := OK.layout.trans CL
  have Sat (r : Fin 3) (N : r≠2) :
      out.bank (flatRightOperandRole out.layout r)=copied.bank (flatRightOperandRole copied.layout r) := by
    rw [OK.layout]
    apply OK.other
    · intro i E
      exact flatNextRightPointApart copied.layout i r E.symm
    · rw [CL]
      exact (DP r).symm
    · exact fun E => N (by
        have L := (flatOperandRole (flatRightViewLayout copied.layout)).injective
          (by simpa only [flatRightViewSource] using E)
        exact L)
  have Final : FlatNextRightLimbView out ruler src next := by
    refine ⟨OV,OD,OS,?_,?_⟩
    · rw [Sat 0 (by decide)]; exact CW 0
    · rw [Sat 1 (by decide)]; exact CW 1
  have Keep : FlatNextRightLimbKeep (flatNextRightEraseBoard s) out := by
    refine ⟨FK,OK.stack.trans (CK.stack.trans EK.stack),OK.depth.trans (CK.depth.trans EK.depth),?_⟩
    intro x A D P
    exact (OK.other x (by rw [CL]; exact P) (by rw [CL]; exact D) (by rw [CL]; exact A 2)).trans (New x A)
  obtain ⟨m,M,Bits⟩ := (EraseRun.join WindowRun).join Sites
  obtain ⟨r,R,Ref⟩ := (RefErase.join RefWindow).join RefSites
  refine ⟨out,⟨⟨m,?_,Bits⟩,⟨r,?_,Ref⟩,Final,Keep⟩⟩
  · have E : (3*w+4+1)+(3*w+5+1)=6*w+11 := by omega
    change _ ≤ flatNextRightFromErasePhysicalBudget k w
    unfold flatNextRightFromErasePhysicalBudget
    exact M.trans (by rw [← E]; rfl)
  · have E : (2*w+3)+(2*w+4)=4*w+7 := by omega
    change _ ≤ flatNextRightFromEraseReferenceBudget k w
    unfold flatNextRightFromEraseReferenceBudget
    simpa only [← E] using R

/-- For a later right limb which has reached its terminal site, the
real original terminal tick (plus its physical counterpart) enters
the same charged core. The last-limb restore is not yet executed. -/
theorem mountedToomFlatNextRightLimb {B : Type} {k : Nat} (hk : 0 < k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (H : j.val+1<k) (s : FlatOperandBitState k)
    (V : FlatNextRightLimbView s ruler src j) :
    ∃ out,
      ChargedSegment flatNextRightLimbTick (.terminal j ⟨.site (flatNextLeftEnd k),s⟩)
        (.sites (flatNextLeftIndex j H) ⟨.site (flatNextLeftEnd k),out⟩) []
        (1+flatNextRightFromErasePhysicalBudget k ruler.length) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightOperandRef s.layout stack marks hold park
          (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
        (flatRightOperandRef s.layout stack marks hold park
          (flatLaterPrefixSite ruler.length src (flatNextLeftIndex j H) (flatNextLeftEnd k)
            (flatNextLeftPorts ruler src (j.val+2)))) []
        (1+flatNextRightFromEraseReferenceBudget k ruler.length) ∧
      FlatNextRightLimbView out ruler src (flatNextLeftIndex j H) ∧ FlatNextRightLimbKeep s out := by
  let e : FlatLimbEraseBitState k := ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  have W : FlatNextRightLimbView (flatNextRightEraseBoard e) ruler src j :=
    ⟨V.points,V.delay,V.sample,V.source,V.rulerView⟩
  obtain ⟨t,P⟩ := mountedToomFlatNextRightFromErase hk hold park stack marks ruler src j H e rfl W
  have A : ChargedSegment flatNextRightLimbTick (.terminal j ⟨.site (flatNextLeftEnd k),s⟩)
      (.erase (flatNextLeftIndex j H) e) [] 1 := by
    refine ⟨1,by omega,?_⟩
    simp only [execute.eq_2,execute.eq_1,List.nil_append,flatNextRightLimbTick,flatNextLeftEnd,ite_true,dite_eq_left H,e]
  let ref := flatRightOperandRef s.layout stack marks hold park
  have G : toomFlatTick hk (ref (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k)
      (flatNextLeftPorts ruler src (j.val+1)))) =
      (flatNextRightEraseRef e.layout stack marks hold park ruler src j,[]) := by
    change (let t := toomOperandTick (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k)
      (flatNextLeftPorts ruler src (j.val+1))); (ref t.1,t.2)) = _
    rw [flatLaterPrefixSite,toomOperandTick,dite_eq_right
      (show ¬(flatNextLeftEnd k).val<toomPointCount k from Nat.lt_irrefl _)]
    rfl
  have B : ChargedSegment (toomFlatTick hk) (ref (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k)
      (flatNextLeftPorts ruler src (j.val+1)))) (flatNextRightEraseRef e.layout stack marks hold park ruler src j)
      [] 1 := ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,G,List.nil_append]⟩
  have Keep : FlatNextRightLimbKeep s t := ⟨P.keep.layout,P.keep.stack,P.keep.depth,P.keep.other⟩
  exact ⟨t,A.join P.bitRun,B.join P.refRun,P.view,Keep⟩

end PrimeFieldTapeLedger.ReducedAddTape
