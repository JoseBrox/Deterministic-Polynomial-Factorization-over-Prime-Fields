import FactorizationAlgebra.MountedToomFlatBaseSixPopBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All active scheduler sites use the same return gate. The finite
counter already in the controller selects the site, not a supplied
request or a second choice. At the sentinel no child is issued. -/
def flatRoutedChildEnter {k : Nat} (s : ToomBaseSixResume k) :
    Option (Fin (toomPointCount k) × FlatFirstChildGateBits k) :=
  match s with
  | .choose count b => if H : count.val < toomPointCount k then
      some (⟨count.val,H⟩,⟨.roleChoose,b.layout,b.bank,b.stack,b.depth⟩)
    else none
  | _ => none

def flatRoutedChildCount {k : Nat} (i : Fin (toomPointCount k)) : ToomStackTag k :=
  ⟨i.val,by have := i.isLt; omega⟩

def flatRoutedChildFrame {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) : ToomRoleFrame k :=
  let b := toomChildRoleLayout a i
  wordFramePushInput ⟨compactToomRoleLayout a,i⟩ (routeToomLoans b p) older

def flatRoutedChildFrameTicks {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) : Nat :=
  let b := toomChildRoleLayout a i
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount k)+3*toomRoleLoanCount k+2

def flatRoutedChildHold {B : Type} {k : Nat} (bank : B) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) : ToomCutoffHold B k :=
  let b := toomChildRoleLayout a i
  let r := routeToomRaw b p
  ⟨(bank,toomRoleBlankLoans k),r 1,r 2,b,toomRoleImage a i p z⟩

def flatRoutedChildSource {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) : List Bool :=
  (routeToomRaw (toomChildRoleLayout a i) p 0).rest

def flatRoutedChildPhysicalBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) : Nat :=
  2*flatRoutedChildFrameTicks a i p+5+
    (4*min (flatRoutedChildSource a i p).length (toomRecursiveCutoff k)+5)

def flatRoutedChildReferenceBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) : Nat :=
  flatRoutedChildFrameTicks a i p+5+
    (2*min (flatRoutedChildSource a i p).length (toomRecursiveCutoff k)+3)

private def scheduledRoleRef {B : Type} {k : Nat} (marks : List Unit)
    (s : ToomRoleArithmeticState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k) : ToomFlatState B k :=
  ⟨.toom (.layer (.sites s)),marks⟩

def flatRoutedChildChooseRef {B : Type} {k : Nat} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) : ToomFlatState B k :=
  scheduledRoleRef marks ((.choose (flatRoutedChildCount i) bank a p z) : ToomRoleArithmeticState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k)

private def scheduledPushed {k : Nat} (s : ToomRoleFrame k) : Bool :=
  match s.phase with | .pushed => true | _ => false

private theorem scheduledWordPorts {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount k) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

theorem flatRoutedChildFrameRef {B : Type} {k : Nat} (hk : 0 < k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (R : ∀ j, (p j).past=[]) :
    ChargedSegment (toomFlatTick hk) (flatRoutedChildChooseRef bank marks a i p z)
      (flatCutoffRef (flatRoutedChildHold bank a i p z) (()::marks) (flatCutoffStart (flatRoutedChildSource a i p)))
      [] (flatRoutedChildFrameTicks a i p+5) := by
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let f := flatRoutedChildFrame a i p z
  let stop : ToomRoleFrame k := ⟨.pushed,toomRoleBlankLoans k,toomRoleImage a i p z⟩
  let save := fun s => scheduledRoleRef marks (.saving bank (.push b raw s []))
  let arrive := fun s : ToomRoleFrame k => scheduledRoleRef (B := B) marks
    (.saving bank (toomGlobalRoleTick (.push b raw s [])).1)
  have E : execute wordFrameTick (flatRoutedChildFrameTicks a i p) f=(stop,[]) := by
    have H := mountedWordFramePush (toomRoleLoanCount k) (toomFrameBitWords b p)
      (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag k) z
    rw [scheduledWordPorts b p R] at H
    exact H
  let directive := scheduledRoleRef (B := B) marks (.saving bank (.ready a p z none [.call i]))
  have Gate : toomFlatTick hk (flatRoutedChildChooseRef bank marks a i p z) = (directive,[]) := by
    let child : ToomGlobalChild B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k :=
      ⟨fun p a z => .inl (p,a,z),fun c => (c,[]),fun | .inl _ => none | .inr c => some c⟩
    change Prod.map (scheduledRoleRef marks) id (toomRoleArithmeticTick child
      ((.choose (flatRoutedChildCount i) bank a p z) :
        ToomRoleArithmeticState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k)) = _
    rw [toomRoleArithmeticTick]
    rw [dite_eq_left (show (flatRoutedChildCount i).val<toomPointCount k from i.isLt)]
    rfl
  have Gate₂ : toomFlatTick hk directive=(save f,[]) := rfl
  have I : ChargedSegment (toomFlatTick hk) (flatRoutedChildChooseRef bank marks a i p z)
      (save f) [] 2 := ⟨2,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,Gate₂,List.nil_append]⟩
  have Push : ChargedSegment (toomFlatTick hk) (save f) (arrive stop)
      [] (flatRoutedChildFrameTicks a i p+1) :=
    toomChargedRoute wordFrameTick _ scheduledPushed save arrive
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      E rfl
  have Source : raw 0 = ⟨[],flatRoutedChildSource a i p⟩ := by
    have H : (raw 0).past=[] := R (b (.inl 0))
    change raw 0=⟨[],(raw 0).rest⟩
    cases t : raw 0
    rw [t] at H
    cases H
    rfl
  have Leave : execute (toomFlatTick hk) 2 (arrive stop) =
      (flatCutoffRef (flatRoutedChildHold bank a i p z) (()::marks) (flatCutoffStart (flatRoutedChildSource a i p)),[]) := by
    have Ready : (toomGlobalRoleTick (.push b raw stop [])).1 =
        .ready b (routeToomPhysical b raw (toomRoleBlankLoans k)) stop.stack none [] := by
      simp only [toomGlobalRoleTick]
      split
      · change ToomRoleMachine.ready b _ stop.stack none [] = _
        simp [stop]
      · rename_i h; exact False.elim (h rfl)
    unfold arrive
    rw [Ready]
    have C : toomFlatTick hk
        (scheduledRoleRef marks (.saving bank (.ready b
          (routeToomPhysical b raw (toomRoleBlankLoans k)) stop.stack none []))) =
        (scheduledRoleRef marks (.active (.inl (⟨(bank,routeToomLoans b (routeToomPhysical b raw (toomRoleBlankLoans k))),
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 0,
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 1,
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 2⟩,b,stop.stack))),[]) := rfl
    rw [routeToomRawPhysical,routeToomLoansPhysical] at C
    simp only [execute.eq_2,execute.eq_1,C,List.nil_append]
    change (flatCutoffRef (flatRoutedChildHold bank a i p z) (()::marks)
      ⟨.probe ⟨0,by omega⟩,raw 0⟩,[]) = _
    rw [Source]
    rfl
  have Last : ChargedSegment (toomFlatTick hk) (arrive stop)
      (flatCutoffRef (flatRoutedChildHold bank a i p z) (()::marks) (flatCutoffStart (flatRoutedChildSource a i p)))
      [] 2 := ⟨2,by omega,Leave⟩
  obtain ⟨n,N,H⟩ := ((I.join Push).join Last)
  exact ⟨n,by omega,H⟩

private theorem scheduledCutoffWords {B : Type} {k : Nat} (bank : B) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (data : ToomGlobalRole k → BaseBitPair)
    (L : ∀ j, WordBitView (data (toomChildRoleLayout a i (.inr j))) ⟨[],[]⟩)
    (W : ∀ j : Fin 3, WordBitView (data (toomChildRoleLayout a i (.inl j))) (routeToomRaw (toomChildRoleLayout a i) p j)) :
    ∀ x, WordBitView (data x)
      (flatCutoffWords (flatRoutedChildHold bank a i p z) (routeToomRaw (toomChildRoleLayout a i) p 0) x) := by
  let b := toomChildRoleLayout a i
  intro x
  have E : x=b (b.symm x) := (b.apply_symm_apply x).symm
  rw [E]
  cases h : b.symm x with
  | inl j =>
    simp only [flatCutoffWords,flatRoutedChildHold,routeToomPhysical,b,Equiv.symm_apply_apply,Sum.elim_inl]
    fin_cases j <;> first | exact W 0 | exact W 1 | exact W 2
  | inr j =>
    simpa only [flatCutoffWords,flatRoutedChildHold,routeToomPhysical,b,Equiv.symm_apply_apply,
      Sum.elim_inr,toomRoleBlankLoans] using L j

structure FlatRoutedChildTrace (k : Nat) where
  saved : ToomBaseSixPopFrame k
  depth : Unit → ContinuationBitTape
  cutoffTicks : Nat
  out : FlatCutoffBitState k (toomRecursiveCutoff k)

structure FlatRoutedChildReceipt {B : Type} {k : Nat} (hk : 0 < k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (s : ToomBaseSixParentBoard k) (t : FlatRoutedChildTrace k) : Prop where
  enter : flatRoutedChildEnter (.choose (flatRoutedChildCount i) s) =
    some (i,⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩)
  gates : execute (flatFirstChildGateTick i) 2 ⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩ =
    (⟨.frame,toomChildRoleLayout a i,s.bank,s.stack,s.depth⟩,[])
  frame : let f := flatRoutedChildFrame a i p z
    execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect (toomChildRoleLayout a i)))
      (wordFrameBitReceipt (flatRoutedChildFrameTicks a i p) f) ⟨.main f.phase,s.bank,s.stack⟩=(t.saved,[])
  framed : t.saved.phase=.main .pushed
  issue : let b := toomChildRoleLayout a i
    execute (flatFirstChildGateTick i) 2 ⟨.saved,b,t.saved.bank,t.saved.stack,s.depth⟩ =
      (⟨.request,b,t.saved.bank,t.saved.stack,s.depth⟩,[])
  depth : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 1 ⟨.write (),s.depth⟩ =
    (⟨.written,t.depth⟩,[])
  raw : ∀ j : Fin 3,
    t.saved.bank (toomChildRoleLayout a i (.inl j))=s.bank (toomChildRoleLayout a i (.inl j))
  cutoffRun : let b := toomChildRoleLayout a i
    execute (flatCutoffBitTick true) t.cutoffTicks (flatCutoffBitStart b t.saved.bank t.saved.stack t.depth)=(t.out,[])
  cutoffPhase : t.out.phase=.issued (decide ((flatRoutedChildSource a i p).length ≤ toomRecursiveCutoff k))
  layout : t.out.layout=toomChildRoleLayout a i
  words : ∀ j, WordBitView (t.out.bank j)
    (flatCutoffWords (flatRoutedChildHold bank a i p z) ⟨[],flatRoutedChildSource a i p⟩ j)
  savedStack : ContinuationBitView (toomContinuationCodec k) t.saved.stack (toomRoleImage a i p z)
  stack : ContinuationBitView (toomContinuationCodec k) t.out.stack (toomRoleImage a i p z)
  depthView : ContinuationBitView toomDepthBitCodec t.out.depth (()::marks)
  physicalBound : 2+wordFrameBitReceipt (flatRoutedChildFrameTicks a i p) (flatRoutedChildFrame a i p z)+2+1+t.cutoffTicks ≤
    flatRoutedChildPhysicalBudget a i p
  reference : ChargedSegment (toomFlatTick hk) (flatRoutedChildChooseRef bank marks a i p z)
    ⟨flatCutoffHeir hk (flatRoutedChildHold bank a i p z) ⟨[],flatRoutedChildSource a i p⟩
      (decide ((flatRoutedChildSource a i p).length ≤ toomRecursiveCutoff k)),()::marks⟩
    [] (flatRoutedChildReferenceBudget a i p)

/-- A genuine scheduled child call from an owned physical bank.
It preserves the parent as one archived frame and stops at the actual
child cutoff gate, before any child arithmetic. -/
theorem mountedToomFlatRoutedChild {B : Type} {k : Nat} (hk : 0 < k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ToomBaseSixParentBoard k)
    (L : s.layout=a) (W : ∀ x, WordBitView (s.bank x) (p x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack z)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) (R : ∀ j, (p j).past=[]) :
    ∃ t, FlatRoutedChildReceipt hk bank marks a i p z s t := by
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let xs := flatRoutedChildSource a i p
  let h := flatRoutedChildHold bank a i p z
  have Source : raw 0 = ⟨[],xs⟩ := by
    have H : (raw 0).past=[] := R (b (.inl 0))
    change raw 0=⟨[],(raw 0).rest⟩
    cases t : raw 0
    rw [t] at H
    cases H
    rfl
  obtain ⟨f,F,Fp,Clear,Stack,Raw⟩ := mountedToomFrameBitsPush a i p z s.bank s.stack W S R
  obtain ⟨d,X,DV⟩ := continuationBit_push toomDepthBitCodec (fun _ => true) s.depth marks () D
  have Words := scheduledCutoffWords bank a i p z f.bank Clear (fun j => by
    rw [Raw j]
    exact W (b (.inl j)))
  change (∀ j, WordBitView (f.bank j) (flatCutoffWords h (raw 0) j)) at Words
  rw [Source] at Words
  obtain ⟨Cut,m,o,MC,Run,CP,Keep,Views,OS,OD⟩ :=
    mountedToomFlatCutoffBits hk h (()::marks) xs f.bank f.stack d Words Stack DV
  have Ref := flatRoutedChildFrameRef hk bank marks a i p z R
  refine ⟨⟨f,d,m,o⟩,⟨?_,?_,F,Fp,rfl,X,Raw,Run,CP,Keep.layout,Views,Stack,OS,OD,?_,Ref.join Cut⟩⟩
  · have H : (flatRoutedChildCount i).val<toomPointCount k := i.isLt
    change (if h : (flatRoutedChildCount i).val<toomPointCount k then
      some ((⟨(flatRoutedChildCount i).val,h⟩ : Fin (toomPointCount k)),
        (⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩ : FlatFirstChildGateBits k)) else none) = _
    rw [dite_eq_left H]
    rfl
  · rw [L]
    rfl
  · have H := wordFrameBitReceipt_le (flatRoutedChildFrameTicks a i p) (flatRoutedChildFrame a i p z)
    change 2+wordFrameBitReceipt (flatRoutedChildFrameTicks a i p) (flatRoutedChildFrame a i p z)+2+1+m ≤
      2*flatRoutedChildFrameTicks a i p+5+(4*min xs.length (toomRecursiveCutoff k)+5)
    omega

private theorem scheduledPrefixAppend {A : Type} (w : Nat → List Bool) (n : Nat)
    (p q : List (WordFrameCell A)) :
    wordFramePrefix w n (p++q)=wordFramePrefix w n p++q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordFramePrefix,ih,List.append_assoc,List.cons_append]

private theorem scheduledFrameSplit {A : Type} (w : Nat → List Bool) (i n : Nat)
    (tag : A) (z : List (WordFrameCell A)) (H : i<n) :
    ∃ before between, wordFrameImage w n tag z =
      before++(w i).map WordFrameCell.data++(WordFrameCell.port::between++WordFrameCell.frame tag::z) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases J : i=n
    · subst i
      refine ⟨[],wordFramePrefix w n [],?_⟩
      simp only [wordFrameImage,wordFramePrefix,List.nil_append]
      simp only [List.cons_append]
      rw [← scheduledPrefixAppend w n [] (WordFrameCell.frame tag::z)]
      rfl
    · obtain ⟨pre,mid,E⟩ := ih (by omega)
      refine ⟨(w n).map WordFrameCell.data++WordFrameCell.port::pre,mid,?_⟩
      have O : wordFrameImage w (n+1) tag z =
          (w n).map WordFrameCell.data++WordFrameCell.port::wordFrameImage w n tag z := rfl
      rw [O,E]
      simp only [List.append_assoc,List.cons_append]

theorem flatRoutedChildRawWord {B : Type} {k : Nat} (bank : B) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (xs : List Bool) (rail : Fin 3) :
    let b := toomChildRoleLayout a i
    flatCutoffWords (flatRoutedChildHold bank a i p z) ⟨[],xs⟩ (b (.inl rail)) =
      if rail=0 then ⟨[],xs⟩ else routeToomRaw b p rail := by
  intro b
  simp only [flatCutoffWords,flatRoutedChildHold,b,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
  fin_cases rail <;> rfl

/-- Original parent's ports after the real return. This is a word
view of the bank; it is not used to mount or reroute any pair. -/
def flatRoutedParentPorts {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (raw : Fin 3 → WordHead) : ToomPhysicalPorts k :=
  let b := toomChildRoleLayout a i
  routeToomPhysical b raw (routeToomLoans b p)

private theorem flatRoutedParentPortsRewound {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (raw : Fin 3 → WordHead)
    (R : ∀ x, (p x).past=[]) (W : ∀ j, (raw j).past=[]) :
    ∀ x, (flatRoutedParentPorts a i p raw x).past=[] := by
  let b := toomChildRoleLayout a i
  intro x
  change (routeToomPhysical b raw (routeToomLoans b p) x).past=[]
  rw [routeToomPhysical]
  cases b.symm x with
  | inl j => exact W j
  | inr j => exact R (b (.inr j))

/-- The actual next sibling uses the precise returned physical bank.
Its reference starts at the same state certified by the pop.
The bounded live counter, not a separately supplied request, selects
the sibling. Reaching the final sentinel is excluded explicitly. -/
theorem mountedToomFlatRoutedNextSibling {B : Type} {k : Nat} (hk : 0<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (raw : Fin 3 → WordHead)
    (done : ToomBaseSixState k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (parent : ToomBaseSixParentBoard k) (P : ToomBaseSixSavedParentReceipt a i p z marks done raw d f parent)
    (R : ∀ x, (p x).past=[]) (Q : ∀ j, (raw j).past=[])
    (H : (nextStackSite i).val<toomPointCount k) :
    let q := flatRoutedParentPorts a i p raw
    let j : Fin (toomPointCount k) := ⟨(nextStackSite i).val,H⟩
    ∃ t, FlatRoutedChildReceipt hk bank marks a j q z parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,a,parent.bank,parent.stack,parent.depth⟩) ∧
      flatRoutedChildChooseRef bank marks a j q z =
        toomBaseSixParentNextRef bank marks a i p z raw := by
  intro q j
  obtain ⟨t,T⟩ := mountedToomFlatRoutedChild hk bank marks a j q z parent
    P.layout P.restored P.older P.depth (flatRoutedParentPortsRewound a i p raw R Q)
  have J : flatRoutedChildCount j = nextStackSite i := Fin.ext rfl
  refine ⟨t,T,?_,?_⟩
  · rw [← J,T.enter,P.layout]
  · unfold flatRoutedChildChooseRef toomBaseSixParentNextRef
    rw [J]
    rfl

/-- At the site sentinel there is no executable sibling entry. -/
theorem flatRoutedChildTerminal {k : Nat} (b : ToomBaseSixParentBoard k) :
    flatRoutedChildEnter (.choose ⟨toomPointCount k,by omega⟩ b)=none := by
  simp only [flatRoutedChildEnter,Nat.lt_irrefl,dite_false]

/-- If a physical parent word is not one of the selected new child's
three raw rails, its occupied data occur as a single true loan
record of the actual saved frame, above the older continuation. -/
theorem flatRoutedChildArchivedWord {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (x : ToomGlobalRole k) (H : ∀ j : Fin 3, x≠toomChildRoleLayout a i (.inl j)) :
    ∃ pre between, toomRoleImage a i p z =
      pre++(p x).rest.map WordFrameCell.data++
        (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout a,i⟩::z) := by
  let b := toomChildRoleLayout a i
  cases E : b.symm x with
  | inl u =>
    exact False.elim (H u ((congrArg b E).symm.trans (b.apply_symm_apply x) |>.symm))
  | inr u =>
    have X : b (.inr u)=x := (congrArg b E).symm.trans (b.apply_symm_apply x)
    have W : toomFrameBitWords b p u.val=(p x).rest := by
      rw [toomFrameBitWords,dite_eq_left u.isLt]
      change (p (b (.inr u))).rest=_
      rw [X]
    obtain ⟨pre,between,O⟩ := scheduledFrameSplit (toomFrameBitWords b p) u.val (toomRoleLoanCount k)
      ⟨compactToomRoleLayout a,i⟩ z u.isLt
    rw [W] at O
    exact ⟨pre,between,O⟩

end PrimeFieldTapeLedger.ReducedAddTape
