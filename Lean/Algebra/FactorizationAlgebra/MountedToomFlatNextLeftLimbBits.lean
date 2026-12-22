import FactorizationAlgebra.MountedToomFlatLaterSignedBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the next unread fixed limb, not the terminal branch which
restores the original source and crosses to the right operand. -/
def flatNextLeftIndex {k : Nat} (j : Fin k) (H : j.val+1<k) : Fin k := ⟨j.val+1,H⟩

def flatNextLeftEnd (k : Nat) : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩

/-- The actual source delimiter after successive windows. Source blanks
pad only the shared scratch, not this source cursor. -/
def flatNextLeftPorts (ruler src : List Bool) (count : Nat) : ToomOperandPorts :=
  ⟨⟨(src.take (ruler.length*count)).reverse,src.drop (ruler.length*count)⟩,⟨[],ruler⟩⟩

theorem flatNextLeftWindowExact (ruler src : List Bool) (m : Nat) :
    let before := flatNextLeftPorts ruler src m
    let after := flatNextLeftPorts ruler src (m+1)
    flatNextOperandWindow ruler before.source.past before.source.rest =
      ⟨.ready,after.source,after.ruler,⟨[],toomLimbWord ruler.length src m⟩⟩ := by
  dsimp only [flatNextLeftPorts,flatNextOperandWindow,toomLimbWord]
  rw [Nat.mul_succ,List.take_add,List.reverse_append,List.drop_drop]

/-- At the final site of one limb, every old point is authenticated as
the prefix needed at the first site of the next. No point is reset. -/
theorem flatNextLeftPointPrefix (w k : Nat) (src : List Bool) (j : Nat) :
    flatLaterPointBank w k src j (toomPointCount k) = flatLaterPointBank w k src (j+1) 0 := by
  funext i
  simp only [flatLaterPointBank,ite_eq_left i.isLt,Nat.not_lt_zero,ite_false]

inductive FlatNextLeftLimbBits (k : Nat) where
  | terminal (j : Fin k) (s : FlatLaterSites k j)
  | erase (j : Fin k) (s : FlatLimbEraseBitState k)
  | window (j : Fin k) (s : FlatOperandBitState k)
  | sites (j : Fin k) (s : FlatLaterSites k j)

/-- One finite staged next-limb controller over the same bank.
Check the actual terminal site counter and increment the actual
bounded limb counter. A final limb is not routed back to copy.
The two retagging transitions after erase/copy are explicitly paid. -/
def flatNextLeftLimbTick {k : Nat} (s : FlatNextLeftLimbBits k) : FlatNextLeftLimbBits k × List Bool :=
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
    | _ => let q := flatOperandBitTick t; (.window j q.1,q.2)
  | .sites j t => let q := flatLaterSitesTick t; (.sites j q.1,q.2)

private def nextEraseDone {k : Nat} (s : FlatLimbEraseBitState k) : Bool :=
  match s.phase with | .limb => true | _ => false

private def nextEraseExit {k : Nat} (j : Fin k) (s : FlatLimbEraseBitState k) : FlatNextLeftLimbBits k :=
  .window j ⟨.limb,s.layout,s.bank,s.stack,s.depth⟩

private theorem nextEraseRoute {k : Nat} (j : Fin k) (s t : FlatLimbEraseBitState k) (n : Nat)
    (E : execute flatLimbEraseBitTick n s=(t,[])) (D : t.phase=.limb) :
    ChargedSegment flatNextLeftLimbTick (.erase j s) (nextEraseExit j t) [] (n+1) :=
  toomChargedRoute flatLimbEraseBitTick flatNextLeftLimbTick nextEraseDone (.erase j) (nextEraseExit j)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction) E
    (by simp only [nextEraseDone,D])

private def nextWindowDone {k : Nat} (s : FlatOperandBitState k) : Bool :=
  match s.phase with | .site => true | _ => false

private theorem nextWindowIdle {k : Nat} (s : FlatOperandBitState k) (H : nextWindowDone s=true) :
    flatOperandBitTick s=(s,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  let bank (x : ToomGlobalRole k) : Bool → ContinuationBitTape :=
    if x=flatOperandRole a 0 then b x else if x=flatOperandRole a 1 then b x
    else if x=flatOperandRole a 2 then b x else b x
  change ((⟨.site,a,bank,z,d⟩ : FlatOperandBitState k),[]) = _
  have E : bank=b := funext (fun x => by simp [bank])
  rw [E]

private theorem nextWindowRoute {k : Nat} (j : Fin k) (s t : FlatOperandBitState k) (n : Nat)
    (E : execute flatOperandBitTick n s=(t,[])) (D : t.phase=.site) :
    ChargedSegment flatNextLeftLimbTick (.window j s) (.sites j ⟨.site 0,t⟩) [] (n+1) :=
  toomChargedRoute flatOperandBitTick flatNextLeftLimbTick nextWindowDone (.window j)
    (fun q => .sites j ⟨.site 0,q⟩)
    nextWindowIdle
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction) E
    (by simp only [nextWindowDone,D])

private theorem nextSitesLift {k : Nat} (j : Fin k) (n : Nat) (s : FlatLaterSites k j) :
    execute flatNextLeftLimbTick n (.sites j s) =
      (.sites j (execute flatLaterSitesTick n s).1,(execute flatLaterSitesTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatNextLeftLimbTick n (.sites j (flatLaterSitesTick s).1)).1,
      (flatLaterSitesTick s).2++(execute flatNextLeftLimbTick n (.sites j (flatLaterSitesTick s).1)).2)=_
    rw [ih]

def flatNextLeftLimbPhysicalBudget (k w : Nat) : Nat :=
  6*w+12+toomPointCount k*(4*toomPointWidth w k+6)

def flatNextLeftLimbReferenceBudget (k w : Nat) : Nat :=
  4*w+8+toomPointCount k*(2*toomPointWidth w k+4)

structure FlatNextLeftLimbView {k : Nat} (s : FlatOperandBitState k) (ruler src : List Bool) (j : Fin k) : Prop where
  points : FlatLaterPointView s ruler.length src j.val (toomPointCount k)
  source : WordBitView (s.bank (flatOperandRole s.layout 0)) (flatNextLeftPorts ruler src (j.val+1)).source
  rulerView : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨[],ruler⟩

structure FlatNextLeftLimbKeep {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ x, (∀ a, x≠flatOperandRole s.layout a) → x≠flatOperandDelayRole s.layout →
    (∀ i, x≠flatFanRole s.layout (.left i)) → t.bank x=s.bank x

structure FlatNextLeftLimbReceipt {B : Type} {k : Nat} (hk : 0 < k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (H : j.val+1<k) (s t : FlatOperandBitState k) : Prop where
  bitRun : ChargedSegment flatNextLeftLimbTick
    (.terminal j ⟨.site (flatNextLeftEnd k),s⟩)
    (.sites (flatNextLeftIndex j H) ⟨.site (flatNextLeftEnd k),t⟩) []
    (flatNextLeftLimbPhysicalBudget k ruler.length)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatFirstOperandRef s.layout stack marks hold park
      (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
    (flatFirstOperandRef s.layout stack marks hold park
      (flatLaterPrefixSite ruler.length src (flatNextLeftIndex j H) (flatNextLeftEnd k)
        (flatNextLeftPorts ruler src (j.val+2)))) []
    (flatNextLeftLimbReferenceBudget k ruler.length)
  view : FlatNextLeftLimbView t ruler src (flatNextLeftIndex j H)
  keep : FlatNextLeftLimbKeep s t

/-- At a real terminal site of a non-final left limb, clear that very
scratch, copy the next digits from the advanced literal source, and
process every next-limb site on the original per-site banks. Both
the ruler limit and the source blank are real tape state. -/
theorem mountedToomFlatNextLeftLimb {B : Type} {k : Nat} (hk : 0 < k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (H : j.val+1<k) (s : FlatOperandBitState k)
    (V : FlatNextLeftLimbView s ruler src j) :
    ∃ out, FlatNextLeftLimbReceipt hk hold park stack marks ruler src j H s out := by
  let w := ruler.length
  let n := flatNextLeftEnd k
  let next := flatNextLeftIndex j H
  let p := flatLaterPointBank w k src j.val n.val
  let before := flatNextLeftPorts ruler src (j.val+1)
  let after := flatNextLeftPorts ruler src (j.val+2)
  let sample := toomLimbWord w src j.val
  let erase : FlatLimbEraseBitState k := ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  let ref := flatFirstOperandRef s.layout stack marks hold park
  have Gate : flatNextLeftLimbTick (.terminal j ⟨.site n,s⟩)=(.erase next erase,[]) := by
    simp only [flatNextLeftLimbTick,n,flatNextLeftEnd,ite_true,dite_eq_left H,next,erase]
  have GateRun : ChargedSegment flatNextLeftLimbTick (.terminal j ⟨.site n,s⟩) (.erase next erase) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  have RG : toomFlatTick hk (ref (flatLaterPrefixSite w src j n before)) =
      (ref (.erase j ⟨.gather,[],sample⟩ p before ⟨[],[]⟩),[]) := by
    change (let t := toomOperandTick (flatLaterPrefixSite w src j n before); (ref t.1,t.2)) = _
    rw [flatLaterPrefixSite,toomOperandTick,dite_eq_right (show ¬n.val<toomPointCount k from Nat.lt_irrefl _)]
  have RefGate : ChargedSegment (toomFlatTick hk) (ref (flatLaterPrefixSite w src j n before))
      (ref (.erase j ⟨.gather,[],sample⟩ p before ⟨[],[]⟩)) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,RG,List.nil_append]⟩
  have SL : sample.length=w := paddedWindowLength _ _
  obtain ⟨clean,ER,EP,Empty,EK⟩ := flatLimbEraseBits erase sample rfl V.points.sample
  rw [SL] at ER
  let window : FlatOperandBitState k := ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have EraseRun := nextEraseRoute next erase clean _ ER EP
  have RefErase := flatNextLimbEraseRef hk s.layout stack marks hold park j p before ⟨[],[]⟩ sample
  rw [SL] at RefErase
  have WKeep (i : Fin 3) (N : i≠2) :
      window.bank (flatOperandRole window.layout i)=s.bank (flatOperandRole s.layout i) := by
    change clean.bank (flatOperandRole clean.layout i)=s.bank (flatOperandRole s.layout i)
    rw [show clean.layout=s.layout from EK.layout]
    exact EK.other _ (fun E => N ((flatOperandRole s.layout).injective E))
  have X : WordBitView (window.bank (flatOperandRole window.layout 0)) ⟨before.source.past,before.source.rest⟩ := by
    rw [WKeep 0 (by decide)]
    exact V.source
  have Y : WordBitView (window.bank (flatOperandRole window.layout 1)) ⟨[],ruler⟩ := by
    rw [WKeep 1 (by decide)]
    exact V.rulerView
  obtain ⟨copied,C,CR,CP,CW,CK⟩ := mountedToomFlatLaterOperandWindow hk window stack marks hold park next p
    ⟨[],[]⟩ ruler before.source.past before.source.rest rfl X Y Empty
  have WindowRun := nextWindowRoute next window copied _ C CP
  have WindowEq : flatNextOperandWindow ruler before.source.past before.source.rest =
      ⟨.ready,after.source,after.ruler,⟨[],toomLimbWord w src next.val⟩⟩ :=
    flatNextLeftWindowExact ruler src (j.val+1)
  rw [WindowEq] at CW
  have CL : copied.layout=s.layout := CK.layout.trans EK.layout
  have WL : window.layout=s.layout := EK.layout
  rw [WL,WindowEq] at CR
  have PointEq : p=flatLaterPointBank w k src next.val 0 := flatNextLeftPointPrefix w k src j.val
  have RefWindow : ChargedSegment (toomFlatTick hk)
      (ref (.limb ⟨next.val,by have := next.isLt; omega⟩ p before ⟨[],[]⟩ ⟨[],[]⟩))
      (ref (flatLaterPrefixSite w src next 0 after)) [] (2*w+4) := by
    refine ⟨2*w+4,by omega,?_⟩
    change _ = (ref (.site next 0 (flatLaterPointBank w k src next.val 0) after
      ⟨[],toomLimbWord w src next.val⟩ ⟨[],[]⟩),[])
    rw [← PointEq]
    exact CR
  have New (x : ToomGlobalRole k) (N : ∀ r, x≠flatOperandRole s.layout r) : copied.bank x=s.bank x :=
    (CK.other x (by rw [WL]; exact N)).trans (EK.other x (N 2))
  have Points : FlatLaterPointView copied w src next.val 0 := by
    refine ⟨CP,?_,?_,CW 2⟩
    · intro i
      rw [CL,New _ (flatFirstLimbPointAwayWindow s.layout i),← PointEq]
      exact V.points.points i
    · rw [CL,New _ (flatOperandDelayAwayWindow s.layout)]
      exact V.points.delay
  obtain ⟨out,S,SR,OV,OK⟩ := mountedToomFlatLaterSitesSuffix hk w src next copied stack marks
    hold park after 0 Points
  have Sites : ChargedSegment flatNextLeftLimbTick (.sites next ⟨.site 0,copied⟩)
      (.sites next ⟨.site n,out⟩) [] (n.val*(4*toomPointWidth w k+6)) := by
    obtain ⟨m,M,E⟩ := S
    change m≤n.val*(4*toomPointWidth w k+6) at M
    exact ⟨m,M,by rw [nextSitesLift,E]; rfl⟩
  have FK : out.layout=s.layout := OK.layout.trans CL
  have Sat (r : Fin 3) (N : r≠2) : out.bank (flatOperandRole out.layout r)=copied.bank (flatOperandRole copied.layout r) := by
    rw [OK.layout]
    exact OK.other _ (fun i E => flatFirstLimbPointAwayWindow copied.layout i r E.symm)
      (fun E => flatOperandDelayAwayWindow copied.layout r E.symm)
      (fun E => N ((flatOperandRole copied.layout).injective E))
  have Final : FlatNextLeftLimbView out ruler src next := by
    refine ⟨OV,?_,?_⟩
    · rw [Sat 0 (by decide)]
      exact CW 0
    · rw [Sat 1 (by decide)]
      exact CW 1
  have Keep : FlatNextLeftLimbKeep s out := by
    refine ⟨FK,OK.stack.trans (CK.stack.trans EK.stack),OK.depth.trans (CK.depth.trans EK.depth),?_⟩
    intro x A D P
    exact (OK.other x (by rw [CL]; exact P) (by rw [CL]; exact D) (by rw [CL]; exact A 2)).trans (New x A)
  obtain ⟨m,M,Bits⟩ := ((GateRun.join EraseRun).join WindowRun).join Sites
  rw [CL] at SR
  obtain ⟨r,R,Ref⟩ := ((RefGate.join RefErase).join RefWindow).join SR
  refine ⟨out,⟨⟨m,?_,Bits⟩,⟨r,?_,Ref⟩,Final,Keep⟩⟩
  · have E : 1+(3*w+4+1)+(3*w+5+1)=6*w+12 := by omega
    change _ ≤ flatNextLeftLimbPhysicalBudget k w
    unfold flatNextLeftLimbPhysicalBudget
    exact M.trans (by rw [← E]; rfl)
  · have E : 1+(2*w+3)+(2*w+4)=4*w+8 := by omega
    change _ ≤ flatNextLeftLimbReferenceBudget k w
    unfold flatNextLeftLimbReferenceBudget
    change r≤1+(2*w+3)+(2*w+4)+toomPointCount k*(2*toomPointWidth w k+4) at R
    simpa only [← E] using R

end PrimeFieldTapeLedger.ReducedAddTape
