import FactorizationAlgebra.MountedToomFlatRootDecodeBits
import FactorizationAlgebra.MountedToomFlatBaseSixBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Nine independent parked reducer word pairs: reciprocal, divisor,
shift width, output width, temporary product, quotient, accumulator,
schoolbook ruler and delay. The original decoder/root pair names are
a disjoint summand and are never renamed. -/
abbrev FlatRootReciprocalLane (k : Nat) := FlatRootRadixLane k ⊕ Fin 9

private def reciprocalFirstWire {k : Nat} (i : Fin 6) : FlatRootReciprocalLane k :=
  match i.val with
  | 0 => .inl (.inr 1)
  | 1 => .inr 0
  | 2 => .inr 4
  | 3 => .inr 6
  | 4 => .inr 7
  | _ => .inr 8

/-- The left input is the actual decoder scratch. It cannot alias the
reducer temporary product or the original root raw result. -/
def flatRootReciprocalWire (k : Nat) : Fin 6 ↪ FlatRootReciprocalLane k :=
  ⟨reciprocalFirstWire,by intro i j H; fin_cases i <;> fin_cases j <;> simp_all [reciprocalFirstWire]⟩

inductive FlatReciprocalFirstPhase where
  | first | shiftSkip

structure FlatReciprocalFirstState (k : Nat) where
  phase : FlatReciprocalFirstPhase
  schoolbook : WiredSchoolbookState k (FlatRootReciprocalLane k)
  count : BaseBitPair
  output : BaseBitPair

/-- Pure wire attachment, only after the actual decoder's admission.
The first reciprocal product starts at the concrete schoolbook seed
phase; the returned block on the original scratch pair is the input. -/
def flatRootReciprocalFirstEnter {k : Nat} (s : FlatDecodeAdmissionState k (FlatRootRadixLane k))
    (parked : Fin 9 → BaseBitPair) : Option (FlatReciprocalFirstState k) :=
  match s.mode,s.scan.phase with
  | .window,.site => some ⟨.first,⟨.seed .left,Sum.elim s.scan.bank parked,s.scan.stack,s.scan.depth⟩,s.count,s.output⟩
  | _,_ => none

private def firstProductDone : ToomBaseSixPhase → Bool
  | .wipe .ready _ => true
  | _ => false

/-- Run actual schoolbook transitions; after clean-ready, one charged
stationary gate exposes the actual result pair to the shift controller.
The shift controller is not run here. -/
def flatRootReciprocalFirstTick {k : Nat} (s : FlatReciprocalFirstState k) :
    FlatReciprocalFirstState k × List Bool :=
  match s.phase with
  | .first =>
    if firstProductDone s.schoolbook.phase then ({s with phase := .shiftSkip},[])
    else let t := wiredSchoolbookTick (flatRootReciprocalWire k) s.schoolbook
         ({s with schoolbook := t.1},t.2)
  | .shiftSkip => (s,[])

private def schoolbookReferenceDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private def firstProductStay (hw : ReciprocalHardware SchoolbookWork) (output : WordHead)
    (s : SchoolbookProductState) : MountedReciprocalState SchoolbookWork SchoolbookProductState :=
  mountedReciprocalFirstFrame hw s output

private def firstProductExit (hw : ReciprocalHardware SchoolbookWork) (output : WordHead) :
    SchoolbookProductState → MountedReciprocalState SchoolbookWork SchoolbookProductState
  | .ready p => mountedReciprocalShiftFrame {hw with multiplier := p.bank,seed := p.right} p.left p.product output
  | _ => .bad

/-- The exact original reciprocal reducer reaches shift-skip using the
implemented reference schoolbook worker, on these exact operands. -/
theorem mountedReciprocalSchoolbookFirstReference (block seed divisor width outWidth : List Bool) (output : WordHead) :
    let hw := mountedReciprocalHardware blankSchoolbookWork seed divisor width outWidth
    ChargedSegment (mountedReciprocalTick schoolbookMountedProduct)
      (mountedReciprocalEnter schoolbookMountedProduct hw ⟨[],block⟩ output)
      (mountedReciprocalShiftFrame hw ⟨[],block⟩ ⟨[],flatBaseMixedProduct block seed⟩ output) []
      (schoolbookBaseBudget block.length seed.length+1) := by
  intro hw
  obtain ⟨n,N,Run⟩ := mountedSchoolbookBase block seed
  have E := toomChargedRoute schoolbookProductTick (mountedReciprocalTick schoolbookMountedProduct)
    schoolbookReferenceDone (firstProductStay hw output) (firstProductExit hw output)
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction) Run rfl
  obtain ⟨m,M,F⟩ := E
  exact ⟨m,by omega,F⟩

/-- Setup for this local transaction is explicitly already parked.
The certificate is for the literal seed/divisor read by this reducer,
not a replacement for producing the first product. -/
structure FlatReciprocalFirstParked (h : Fin 9 → BaseBitPair)
    (p : Nat) (seed divisor width outWidth : List Bool) : Prop where
  seedView : WordBitView (h 0) ⟨[],seed⟩
  divisorView : WordBitView (h 1) ⟨[],divisor⟩
  widthView : WordBitView (h 2) ⟨[],width⟩
  outWidthView : WordBitView (h 3) ⟨[],outWidth⟩
  product : WordBitView (h 4) ⟨[],[]⟩
  quotient : WordBitView (h 5) ⟨[],[]⟩
  accumulator : WordBitView (h 6) ⟨[],[]⟩
  ruler : WordBitView (h 7) ⟨[],[]⟩
  delay : WordBitView (h 8) ⟨[],[]⟩
  seedWidth : seed.length=width.length
  divisorWidth : divisor.length=outWidth.length+1
  enoughWidth : outWidth.length+1≤width.length
  positive : 0<p
  fit : p≤2^outWidth.length
  modulus : represented id divisor=p
  reciprocal : ReciprocalCertificate p width.length (represented id seed)

structure FlatReciprocalFirstReceipt {k : Nat} (s t : FlatReciprocalFirstState k) (block seed : List Bool) : Prop where
  steps : ChargedSegment flatRootReciprocalFirstTick s t [] (flatBaseMixedPhysicalBudget block.length seed.length+1)
  phase : t.phase=.shiftSkip
  schoolbook : WiredSchoolbookReceipt (flatRootReciprocalWire k) s.schoolbook t.schoolbook block seed
  count : t.count=s.count
  output : t.output=s.output

/-- Enter from the actual admitted decoder board. Finish a complete
first multiplication on the exact injected occupied/data tracks plus
one original success gate, with no reset or product synthesis. -/
theorem mountedToomFlatReciprocalFirstBlock {k : Nat}
    (out : FlatDecodeAdmissionState k (FlatRootRadixLane k)) (block : List Bool)
    (Mode : out.mode=.window) (Phase : out.scan.phase=.site)
    (Block : WordBitView (out.scan.bank (.inr 1)) ⟨[],block⟩)
    (parked : Fin 9 → BaseBitPair) (p : Nat) (seed divisor width outWidth : List Bool)
    (H : FlatReciprocalFirstParked parked p seed divisor width outWidth)
    (Width : block.length=width.length) (output : WordHead) (O : WordBitView out.output output) :
    let hw := mountedReciprocalHardware blankSchoolbookWork seed divisor width outWidth
    ∃ begin finish, flatRootReciprocalFirstEnter out parked=some begin ∧
      FlatReciprocalFirstReceipt begin finish block seed ∧
      ChargedSegment (mountedReciprocalTick schoolbookMountedProduct)
        (mountedReciprocalEnter schoolbookMountedProduct hw ⟨[],block⟩ output)
        (mountedReciprocalShiftFrame hw ⟨[],block⟩ ⟨[],flatBaseMixedProduct block seed⟩ output) []
        (schoolbookBaseBudget block.length seed.length+1) ∧
      WordBitView finish.output output ∧
      WordBitView (finish.schoolbook.bank (.inr 1)) ⟨[],divisor⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 2)) ⟨[],width⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 3)) ⟨[],outWidth⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 5)) ⟨[],[]⟩ ∧
      block.length=width.length ∧
      ∀ j : ToomGlobalRole k, finish.schoolbook.bank (.inl (.inl j))=out.scan.bank (.inl j) := by
  intro hw
  let begin : FlatReciprocalFirstState k :=
    ⟨.first,⟨.seed .left,Sum.elim out.scan.bank parked,out.scan.stack,out.scan.depth⟩,out.count,out.output⟩
  have Enter : flatRootReciprocalFirstEnter out parked=some begin := by
    simp only [flatRootReciprocalFirstEnter,Mode,Phase,begin]
  have X : WordBitView (begin.schoolbook.bank (flatRootReciprocalWire k 0)) ⟨[],block⟩ := Block
  have Blank (i : Fin 4) : WordBitView (begin.schoolbook.bank (flatRootReciprocalWire k (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i
    · exact H.product
    · exact H.accumulator
    · exact H.ruler
    · exact H.delay
  obtain ⟨t,P⟩ := mountedWiredSchoolbookProduct (flatRootReciprocalWire k) begin.schoolbook block seed rfl X H.seedView Blank
  obtain ⟨lanes,Phase⟩ := P.phase
  obtain ⟨n,N,Run⟩ := P.steps
  let stay (u : WiredSchoolbookState k (FlatRootReciprocalLane k)) : FlatReciprocalFirstState k :=
    ⟨.first,u,out.count,out.output⟩
  let exit (u : WiredSchoolbookState k (FlatRootReciprocalLane k)) : FlatReciprocalFirstState k :=
    ⟨.shiftSkip,u,out.count,out.output⟩
  have Route := toomChargedRoute (wiredSchoolbookTick (flatRootReciprocalWire k)) flatRootReciprocalFirstTick
    (fun u => firstProductDone u.phase) stay exit
    (fun u G => by
      cases Q : u.phase
      case wipe q qs =>
        cases q
        case ready => exact wiredSchoolbookReadyIdle _ u qs Q
        case wipe => rw [Q] at G; contradiction
      all_goals rw [Q] at G; contradiction)
    (fun u G => by simp [stay,flatRootReciprocalFirstTick,G])
    (fun u G => by simp [stay,exit,flatRootReciprocalFirstTick,G])
    Run (by rw [Phase]; rfl)
  obtain ⟨m,M,End⟩ := Route
  have Keep (i : Fin 9) (J : ∀ q, (.inr i : FlatRootReciprocalLane k) ≠ flatRootReciprocalWire k q) :
      t.bank (.inr i)=parked i := P.other _ J
  refine ⟨begin,exit t,Enter,⟨⟨m,by omega,End⟩,rfl,P,rfl,rfl⟩,
    mountedReciprocalSchoolbookFirstReference block seed divisor width outWidth output,O,
    ?_,?_,?_,?_,Width,?_⟩
  · rw [show (exit t).schoolbook.bank (.inr 1)=parked 1 from Keep 1 (by intro q; change (.inr 1 : FlatRootReciprocalLane k) ≠ reciprocalFirstWire q; fin_cases q <;> simp [reciprocalFirstWire])]
    exact H.divisorView
  · rw [show (exit t).schoolbook.bank (.inr 2)=parked 2 from Keep 2 (by intro q; change (.inr 2 : FlatRootReciprocalLane k) ≠ reciprocalFirstWire q; fin_cases q <;> simp [reciprocalFirstWire])]
    exact H.widthView
  · rw [show (exit t).schoolbook.bank (.inr 3)=parked 3 from Keep 3 (by intro q; change (.inr 3 : FlatRootReciprocalLane k) ≠ reciprocalFirstWire q; fin_cases q <;> simp [reciprocalFirstWire])]
    exact H.outWidthView
  · rw [show (exit t).schoolbook.bank (.inr 5)=parked 5 from Keep 5 (by intro q; change (.inr 5 : FlatRootReciprocalLane k) ≠ reciprocalFirstWire q; fin_cases q <;> simp [reciprocalFirstWire])]
    exact H.quotient
  · intro j
    apply P.other
    intro q Eq
    fin_cases q <;> cases Eq

/-- Enter from the actual admitted decoder board. Finish a complete
first multiplication on the exact injected occupied/data tracks plus
one original success gate, with no reset or product synthesis. -/
theorem mountedToomFlatReciprocalFirst {k : Nat} {a : ToomRoleLayout k}
    {start out : FlatDecodeAdmissionState k (FlatRootRadixLane k)}
    {ruler src seen marks : List Bool}
    (A : FlatDecodeAdmitted (flatRootRadixRole a) ruler src seen marks start out)
    (parked : Fin 9 → BaseBitPair) (p : Nat) (seed divisor width outWidth : List Bool)
    (H : FlatReciprocalFirstParked parked p seed divisor width outWidth)
    (Width : width.length=ruler.length) (output : WordHead) (O : WordBitView out.output output) :
    let block := paddedWindow ruler.length src
    let hw := mountedReciprocalHardware blankSchoolbookWork seed divisor width outWidth
    ∃ begin finish, flatRootReciprocalFirstEnter out parked=some begin ∧
      FlatReciprocalFirstReceipt begin finish block seed ∧
      ChargedSegment (mountedReciprocalTick schoolbookMountedProduct)
        (mountedReciprocalEnter schoolbookMountedProduct hw ⟨[],block⟩ output)
        (mountedReciprocalShiftFrame hw ⟨[],block⟩ ⟨[],flatBaseMixedProduct block seed⟩ output) []
        (schoolbookBaseBudget block.length seed.length+1) ∧
      WordBitView finish.output output ∧
      WordBitView (finish.schoolbook.bank (.inr 1)) ⟨[],divisor⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 2)) ⟨[],width⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 3)) ⟨[],outWidth⟩ ∧
      WordBitView (finish.schoolbook.bank (.inr 5)) ⟨[],[]⟩ ∧
      block.length=width.length ∧
      ∀ j : ToomGlobalRole k, finish.schoolbook.bank (.inl (.inl j))=out.scan.bank (.inl j) := by
  intro block hw
  obtain ⟨w,W,E⟩ := A.window
  have B : WordBitView (out.scan.bank (.inr 1)) ⟨[],block⟩ := by rw [E]; exact W.window
  exact mountedToomFlatReciprocalFirstBlock out block A.mode A.phase B parked p seed divisor width outWidth H
    ((paddedWindowLength _ _).trans Width.symm) output O

end PrimeFieldTapeLedger.ReducedAddTape
