import FactorizationAlgebra.MountedToomFlatBasePopBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All active scheduler sites use the same return gate. The finite
counter already in the controller selects the site, not a supplied
request or a second choice. At the sentinel no child is issued. -/
def flatScheduledChildEnter (s : FlatBaseResumeBits) :
    Option (Fin (toomPointCount 2) × FlatFirstChildGateBits 2) :=
  match s with
  | .choose count b => if H : count.val < toomPointCount 2 then
      some (⟨count.val,H⟩,⟨.roleChoose,b.layout,b.bank,b.stack,b.depth⟩)
    else none
  | _ => none

def flatScheduledChildCount (i : Fin (toomPointCount 2)) : ToomStackTag 2 :=
  ⟨i.val,by have := i.isLt; omega⟩

def flatScheduledChildFrame (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) : ToomRoleFrame 2 :=
  let b := toomChildRoleLayout a i
  wordFramePushInput ⟨compactToomRoleLayout a,i⟩ (routeToomLoans b p) older

def flatScheduledChildFrameTicks (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat :=
  let b := toomChildRoleLayout a i
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount 2)+3*toomRoleLoanCount 2+2

def flatScheduledChildHold {B : Type} (bank : B) (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) : ToomCutoffHold B 2 :=
  let b := toomChildRoleLayout a i
  let r := routeToomRaw b p
  ⟨(bank,toomRoleBlankLoans 2),r 1,r 2,b,toomRoleImage a i p z⟩

def flatScheduledChildSource (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : List Bool :=
  (routeToomRaw (toomChildRoleLayout a i) p 0).rest

def flatScheduledChildPhysicalBudget (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat :=
  2*flatScheduledChildFrameTicks a i p+5+
    (4*min (flatScheduledChildSource a i p).length (toomRecursiveCutoff 2)+5)

def flatScheduledChildReferenceBudget (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat :=
  flatScheduledChildFrameTicks a i p+5+
    (2*min (flatScheduledChildSource a i p).length (toomRecursiveCutoff 2)+3)

private def scheduledRoleRef {B : Type} (marks : List Unit)
    (s : ToomRoleArithmeticState B (Sum (ToomFlatPacket B 2) (ToomFlatPacket B 2)) 2) : ToomFlatState B 2 :=
  ⟨.toom (.layer (.sites s)),marks⟩

def flatScheduledChildChooseRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) : ToomFlatState B 2 :=
  scheduledRoleRef marks (.choose (flatScheduledChildCount i) bank a p z)

private def scheduledPushed (s : ToomRoleFrame 2) : Bool :=
  match s.phase with | .pushed => true | _ => false

private theorem scheduledWordPorts (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount 2) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

theorem flatScheduledChildFrameRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (R : ∀ j, (p j).past=[]) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatScheduledChildChooseRef bank marks a i p z)
      (flatCutoffRef (flatScheduledChildHold bank a i p z) (()::marks) (flatCutoffStart (flatScheduledChildSource a i p)))
      [] (flatScheduledChildFrameTicks a i p+5) := by
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let f := flatScheduledChildFrame a i p z
  let stop : ToomRoleFrame 2 := ⟨.pushed,toomRoleBlankLoans 2,toomRoleImage a i p z⟩
  let save := fun s => scheduledRoleRef marks (.saving bank (.push b raw s []))
  let arrive := fun s : ToomRoleFrame 2 => scheduledRoleRef (B := B) marks
    (.saving bank (toomGlobalRoleTick (.push b raw s [])).1)
  have E : execute wordFrameTick (flatScheduledChildFrameTicks a i p) f=(stop,[]) := by
    have H := mountedWordFramePush (toomRoleLoanCount 2) (toomFrameBitWords b p)
      (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag 2) z
    rw [scheduledWordPorts b p R] at H
    exact H
  let directive := scheduledRoleRef (B := B) marks (.saving bank (.ready a p z none [.call i]))
  have Gate : toomFlatTick (by decide : 0 < 2) (flatScheduledChildChooseRef bank marks a i p z) = (directive,[]) := by
    fin_cases i <;> rfl
  have Gate₂ : toomFlatTick (by decide : 0 < 2) directive=(save f,[]) := rfl
  have I : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatScheduledChildChooseRef bank marks a i p z)
      (save f) [] 2 := ⟨2,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,Gate₂,List.nil_append]⟩
  have Push : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (save f) (arrive stop)
      [] (flatScheduledChildFrameTicks a i p+1) :=
    toomChargedRoute wordFrameTick _ scheduledPushed save arrive
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      E rfl
  have Source : raw 0 = ⟨[],flatScheduledChildSource a i p⟩ := by
    have H : (raw 0).past=[] := R (b (.inl 0))
    change raw 0=⟨[],(raw 0).rest⟩
    cases t : raw 0
    rw [t] at H
    cases H
    rfl
  have Leave : execute (toomFlatTick (by decide : 0 < 2)) 2 (arrive stop) =
      (flatCutoffRef (flatScheduledChildHold bank a i p z) (()::marks) (flatCutoffStart (flatScheduledChildSource a i p)),[]) := by
    have Ready : (toomGlobalRoleTick (.push b raw stop [])).1 =
        .ready b (routeToomPhysical b raw (toomRoleBlankLoans 2)) stop.stack none [] := by
      simp only [toomGlobalRoleTick]
      split
      · change ToomRoleMachine.ready b _ stop.stack none [] = _
        simp [stop]
      · rename_i h; exact False.elim (h rfl)
    unfold arrive
    rw [Ready]
    have C : toomFlatTick (by decide : 0 < 2)
        (scheduledRoleRef marks (.saving bank (.ready b
          (routeToomPhysical b raw (toomRoleBlankLoans 2)) stop.stack none []))) =
        (scheduledRoleRef marks (.active (.inl (⟨(bank,routeToomLoans b (routeToomPhysical b raw (toomRoleBlankLoans 2))),
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans 2))) 0,
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans 2))) 1,
          (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans 2))) 2⟩,b,stop.stack))),[]) := rfl
    rw [routeToomRawPhysical,routeToomLoansPhysical] at C
    simp only [execute.eq_2,execute.eq_1,C,List.nil_append]
    change (flatCutoffRef (flatScheduledChildHold bank a i p z) (()::marks)
      ⟨.probe ⟨0,by decide⟩,raw 0⟩,[]) = _
    rw [Source]
    rfl
  have Last : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (arrive stop)
      (flatCutoffRef (flatScheduledChildHold bank a i p z) (()::marks) (flatCutoffStart (flatScheduledChildSource a i p)))
      [] 2 := ⟨2,by omega,Leave⟩
  obtain ⟨n,N,H⟩ := ((I.join Push).join Last)
  exact ⟨n,by omega,H⟩

private theorem scheduledCutoffWords {B : Type} (bank : B) (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (data : ToomGlobalRole 2 → BaseBitPair)
    (L : ∀ j, WordBitView (data (toomChildRoleLayout a i (.inr j))) ⟨[],[]⟩)
    (W : ∀ j : Fin 3, WordBitView (data (toomChildRoleLayout a i (.inl j))) (routeToomRaw (toomChildRoleLayout a i) p j)) :
    ∀ x, WordBitView (data x)
      (flatCutoffWords (flatScheduledChildHold bank a i p z) (routeToomRaw (toomChildRoleLayout a i) p 0) x) := by
  let b := toomChildRoleLayout a i
  intro x
  have E : x=b (b.symm x) := (b.apply_symm_apply x).symm
  rw [E]
  cases h : b.symm x with
  | inl j =>
    simp only [flatCutoffWords,flatScheduledChildHold,routeToomPhysical,b,Equiv.symm_apply_apply,Sum.elim_inl]
    fin_cases j <;> first | exact W 0 | exact W 1 | exact W 2
  | inr j =>
    simpa only [flatCutoffWords,flatScheduledChildHold,routeToomPhysical,b,Equiv.symm_apply_apply,
      Sum.elim_inr,toomRoleBlankLoans] using L j

structure FlatScheduledChildTrace where
  saved : FlatBasePopFrame
  depth : Unit → ContinuationBitTape
  cutoffTicks : Nat
  out : FlatCutoffBitState 2 (toomRecursiveCutoff 2)

structure FlatScheduledChildReceipt {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (s : FlatBaseBitBank) (t : FlatScheduledChildTrace) : Prop where
  enter : flatScheduledChildEnter (.choose (flatScheduledChildCount i) s) =
    some (i,⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩)
  gates : execute (flatFirstChildGateTick i) 2 ⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩ =
    (⟨.frame,toomChildRoleLayout a i,s.bank,s.stack,s.depth⟩,[])
  frame : let f := flatScheduledChildFrame a i p z
    execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect (toomChildRoleLayout a i)))
      (wordFrameBitReceipt (flatScheduledChildFrameTicks a i p) f) ⟨.main f.phase,s.bank,s.stack⟩=(t.saved,[])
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
  cutoffPhase : t.out.phase=.issued (decide ((flatScheduledChildSource a i p).length ≤ toomRecursiveCutoff 2))
  layout : t.out.layout=toomChildRoleLayout a i
  words : ∀ j, WordBitView (t.out.bank j)
    (flatCutoffWords (flatScheduledChildHold bank a i p z) ⟨[],flatScheduledChildSource a i p⟩ j)
  stack : ContinuationBitView (toomContinuationCodec 2) t.out.stack (toomRoleImage a i p z)
  depthView : ContinuationBitView toomDepthBitCodec t.out.depth (()::marks)
  physicalBound : 2+wordFrameBitReceipt (flatScheduledChildFrameTicks a i p) (flatScheduledChildFrame a i p z)+2+1+t.cutoffTicks ≤
    flatScheduledChildPhysicalBudget a i p
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatScheduledChildChooseRef bank marks a i p z)
    ⟨flatCutoffHeir (by decide : 0 < 2) (flatScheduledChildHold bank a i p z) ⟨[],flatScheduledChildSource a i p⟩
      (decide ((flatScheduledChildSource a i p).length ≤ toomRecursiveCutoff 2)),()::marks⟩
    [] (flatScheduledChildReferenceBudget a i p)

/-- A genuine scheduled child call from an owned physical bank.
It preserves the parent as one archived frame and stops at the actual
child cutoff gate, before any child arithmetic. -/
theorem mountedToomFlatScheduledChild {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : FlatBaseBitBank)
    (L : s.layout=a) (W : ∀ x, WordBitView (s.bank x) (p x))
    (S : ContinuationBitView (toomContinuationCodec 2) s.stack z)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) (R : ∀ j, (p j).past=[]) :
    ∃ t, FlatScheduledChildReceipt bank marks a i p z s t := by
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let xs := flatScheduledChildSource a i p
  let h := flatScheduledChildHold bank a i p z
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
    mountedToomFlatCutoffBits (by decide : 0 < 2) h (()::marks) xs f.bank f.stack d Words Stack DV
  have Ref := flatScheduledChildFrameRef bank marks a i p z R
  refine ⟨⟨f,d,m,o⟩,⟨?_,?_,F,Fp,rfl,X,Raw,Run,CP,Keep.layout,Views,OS,OD,?_,Ref.join Cut⟩⟩
  · fin_cases i <;> rfl
  · rw [L]
    rfl
  · have H := wordFrameBitReceipt_le (flatScheduledChildFrameTicks a i p) (flatScheduledChildFrame a i p z)
    change 2+wordFrameBitReceipt (flatScheduledChildFrameTicks a i p) (flatScheduledChildFrame a i p z)+2+1+m ≤
      2*flatScheduledChildFrameTicks a i p+5+(4*min xs.length (toomRecursiveCutoff 2)+5)
    omega

private def scheduleFirstSite : Fin (toomPointCount 2) := flatOperandFirstPoint (by decide)

def flatBaseNextSiblingSite : Fin (toomPointCount 2) := ⟨1,by decide⟩

def flatBaseAfterPopPorts (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (xs : List Bool) (remaining : Nat) : ToomPhysicalPorts 2 :=
  let b := toomChildRoleLayout a scheduleFirstSite
  routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p)

private theorem flatBaseAfterPopRewound (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (xs : List Bool) (remaining : Nat) (R : ∀ x, (p x).past=[]) :
    ∀ x, (flatBaseAfterPopPorts a p xs remaining x).past=[] := by
  let b := toomChildRoleLayout a scheduleFirstSite
  intro x
  change (routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p) x).past=[]
  rw [routeToomPhysical]
  cases b.symm x with
  | inl j => fin_cases j <;> rfl
  | inr j => exact R (b (.inr j))

/-- The actual next sibling uses the precise returned physical bank.
Its reference starts at the same state certified by the pop. -/
theorem mountedToomFlatBaseNextSibling {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (done : FlatBaseWipeSweep) (d : Unit → ContinuationBitTape) (f : FlatBasePopFrame)
    (parent : FlatBaseBitBank) (P : FlatBasePopReceipt bank marks a p z xs remaining done d f parent)
    (R : ∀ x, (p x).past=[]) :
    let q := flatBaseAfterPopPorts a p xs remaining
    ∃ t, FlatScheduledChildReceipt bank marks a flatBaseNextSiblingSite q z parent t ∧
      flatScheduledChildEnter (.choose (nextStackSite scheduleFirstSite) parent) =
        some (flatBaseNextSiblingSite,⟨.roleChoose,a,parent.bank,parent.stack,parent.depth⟩) ∧
      flatScheduledChildChooseRef bank marks a flatBaseNextSiblingSite q z =
        flatBaseParentNextRef bank marks a p z xs remaining := by
  intro q
  obtain ⟨t,T⟩ := mountedToomFlatScheduledChild bank marks a flatBaseNextSiblingSite q z parent
    P.layout P.restored P.older P.depth (flatBaseAfterPopRewound a p xs remaining R)
  refine ⟨t,T,?_,rfl⟩
  change flatScheduledChildEnter (.choose (flatScheduledChildCount flatBaseNextSiblingSite) parent) = _
  rw [T.enter,P.layout]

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

/-- Site zero's real product is a selected loan of site one, not a
permanently live tape. Its occupied digits are the exact archived
port payload, above the older still-mounted continuation. -/
theorem flatSiblingPriorProductArchived (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (z : ToomRoleStack 2) (xs : List Bool) (remaining : Nat) :
    let q := flatBaseAfterPopPorts a p xs remaining
    let j := flatBaseNextSiblingSite
    let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout a,j⟩
    ∃ pre between, toomRoleImage a j q z =
      pre++(flatBaseCopyProduct xs remaining).map WordFrameCell.data++
        (WordFrameCell.port::between++WordFrameCell.frame tag::z) := by
  intro q j tag
  let b := toomChildRoleLayout a j
  have Role : b (.inr ⟨6,by decide⟩) = a (toomRolePoint scheduleFirstSite 2) := by
    rw [show b=toomChildRoleLayout a j from rfl,toomChildRoleLayout,compactToomRoleLayoutEq,Equiv.trans_apply]
    have H : toomCallRolePermutation flatBaseNextSiblingSite (.inr ⟨6,by decide⟩) =
        toomRolePoint scheduleFirstSite 2 := by decide
    exact congrArg a H
  have W : toomFrameBitWords b q 6=flatBaseCopyProduct xs remaining := by
    rw [toomFrameBitWords,dite_eq_left (by decide : 6 < toomRoleLoanCount 2)]
    change (q (b (.inr ⟨6,by decide⟩))).rest=_
    rw [Role]
    exact congrArg WordHead.rest (toomRoleReattached a p scheduleFirstSite (flatBaseReturnedRaw xs remaining) 2)
  obtain ⟨pre,between,E⟩ := scheduledFrameSplit (toomFrameBitWords b q) 6
    (toomRoleLoanCount 2) tag z (by decide)
  rw [W] at E
  exact ⟨pre,between,E⟩

theorem flatScheduledChildRawWord {B : Type} (bank : B) (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (xs : List Bool) (rail : Fin 3) :
    let b := toomChildRoleLayout a i
    flatCutoffWords (flatScheduledChildHold bank a i p z) ⟨[],xs⟩ (b (.inl rail)) =
      if rail=0 then ⟨[],xs⟩ else routeToomRaw b p rail := by
  intro b
  simp only [flatCutoffWords,flatScheduledChildHold,b,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
  fin_cases rail <;> rfl

end PrimeFieldTapeLedger.ReducedAddTape
