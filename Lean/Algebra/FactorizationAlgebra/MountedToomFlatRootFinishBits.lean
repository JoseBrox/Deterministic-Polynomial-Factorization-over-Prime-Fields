import FactorizationAlgebra.MountedToomFlatRootCorrectionBits

namespace PrimeFieldTapeLedger.ReducedAddTape

structure FlatResidueWipeBoard (k : Nat) where
  trialPhase : FlatBaseWipeLanePhase
  quotientPhase : FlatBaseWipeLanePhase
  carrier : FlatReciprocalCorrectionBoard k

private def residueWipeLane {k : Nat} (s : FlatResidueWipeBoard k) (quotient : Bool) : FlatBaseWipeLane :=
  if quotient then ⟨s.quotientPhase,s.carrier.board.bank (.inr 5)⟩
  else ⟨s.trialPhase,s.carrier.board.bank (.inr 4)⟩

private def residueWipeReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

private def residueWipeDone {k : Nat} (s : FlatResidueWipeBoard k) : Bool :=
  residueWipeReady s.trialPhase && residueWipeReady s.quotientPhase

private def residueWipeInstall {k : Nat} (s : FlatResidueWipeBoard k) (p q : FlatBaseWipeLane) :
    FlatResidueWipeBoard k :=
  let bank (j : FlatRootReciprocalLane k) :=
    if j=Sum.inr 4 then p.pair else if j=Sum.inr 5 then q.pair else s.carrier.board.bank j
  ⟨p.phase,q.phase,{s.carrier with board := {s.carrier.board with bank := bank}}⟩

/-- Two original waste lanes are erased in parallel. No other physical
pair or continuation carrier is selected. -/
def flatResidueWipeTick {k : Nat} (s : FlatResidueWipeBoard k) : FlatResidueWipeBoard k × List Bool :=
  let p := (flatBaseWipeLaneTick (residueWipeLane s false)).1
  let q := (flatBaseWipeLaneTick (residueWipeLane s true)).1
  (residueWipeInstall s p q,[])

private theorem flatResidueWipeLaneTick {k : Nat} (s : FlatResidueWipeBoard k) (q : Bool) :
    residueWipeLane (flatResidueWipeTick s).1 q=(flatBaseWipeLaneTick (residueWipeLane s q)).1 := by
  cases q <;> rfl

private theorem flatResidueWipeProjection {k : Nat} (s : FlatResidueWipeBoard k) (n : Nat) (q : Bool) :
    residueWipeLane (execute flatResidueWipeTick n s).1 q=
      (execute flatBaseWipeLaneTick n (residueWipeLane s q)).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,ih,flatResidueWipeLaneTick]

private theorem flatResidueWipeSilent {k : Nat} (s : FlatResidueWipeBoard k) (n : Nat) :
    (execute flatResidueWipeTick n s).2=[] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,ih,flatResidueWipeTick,List.nil_append]

private theorem flatResidueWipeIdle {k : Nat} (s : FlatResidueWipeBoard k) (H : residueWipeDone s=true) :
    flatResidueWipeTick s=(s,[]) := by
  rcases s with ⟨p,q,c⟩
  cases p <;> cases q <;> try contradiction
  have E : (fun j => if j=(Sum.inr 4 : FlatRootReciprocalLane k) then c.board.bank (.inr 4)
      else if j=Sum.inr 5 then c.board.bank (.inr 5) else c.board.bank j)=c.board.bank := by
    funext j
    split
    · rename_i h; rw [h]
    · split
      · rename_i h; rw [h]
      · rfl
  simp [flatResidueWipeTick,residueWipeLane,residueWipeInstall,flatBaseWipeLaneTick,E]

structure FlatResidueWasteKeep {k : Nat} (s t : FlatReciprocalCorrectionBoard k) : Prop where
  output : t.output=s.output
  count : t.count=s.count
  stack : t.board.stack=s.board.stack
  depth : t.board.depth=s.board.depth
  other : ∀ j, j≠.inr 4 → j≠.inr 5 → t.board.bank j=s.board.bank j

private theorem flatResidueWipeKeep {k : Nat} (s : FlatResidueWipeBoard k) (n : Nat) :
    FlatResidueWasteKeep s.carrier (execute flatResidueWipeTick n s).1.carrier := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    have A : FlatResidueWasteKeep s.carrier (flatResidueWipeTick s).1.carrier := by
      refine ⟨rfl,rfl,rfl,rfl,fun j N M => ?_⟩
      simp only [flatResidueWipeTick,residueWipeInstall,N,M,ite_false]
    have B := ih (flatResidueWipeTick s).1
    exact ⟨B.output.trans A.output,B.count.trans A.count,B.stack.trans A.stack,B.depth.trans A.depth,
      fun j N M => (B.other j N M).trans (A.other j N M)⟩

private theorem flatResidueWipeLaneAtCap (t : BaseBitPair) (xs : List Bool) (n : Nat) (N : 2*xs.length+2≤n)
    (X : WordBitView t ⟨[],xs⟩) :
    ∃ u, execute flatBaseWipeLaneTick n ⟨.gather,t⟩=(⟨.ready,u⟩,[]) ∧ WordBitView u ⟨[],[]⟩ := by
  obtain ⟨u,E,U⟩ := flatBaseWipeEraseRun t [] xs X
  simp only [eraseCost,List.length_nil,Nat.zero_add] at E
  have I (m : Nat) : execute flatBaseWipeLaneTick m ⟨.ready,u⟩=(⟨.ready,u⟩,[]) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [execute.eq_2,flatBaseWipeLaneTick,ih,List.nil_append]
  refine ⟨u,?_,U⟩
  rw [show n=2*xs.length+2+(n-(2*xs.length+2)) by omega,execute_add,E]
  simp only [I,List.nil_append]

/-- Paid genuine trial/quotient cleanup on the original two rails. -/
theorem flatResidueWipeExecute {k : Nat} (s : FlatReciprocalCorrectionBoard k) (trial quotient : List Bool)
    (T : WordBitView (s.board.bank (.inr 4)) ⟨[],trial⟩)
    (Q : WordBitView (s.board.bank (.inr 5)) ⟨[],quotient⟩) :
    let n := max (2*trial.length+2) (2*quotient.length+2)
    ∃ u, execute flatResidueWipeTick n ⟨.gather,.gather,s⟩=(u,[]) ∧
      u.trialPhase=.ready ∧ u.quotientPhase=.ready ∧
      WordBitView (u.carrier.board.bank (.inr 4)) ⟨[],[]⟩ ∧
      WordBitView (u.carrier.board.bank (.inr 5)) ⟨[],[]⟩ ∧ FlatResidueWasteKeep s u.carrier := by
  intro n
  let start : FlatResidueWipeBoard k := ⟨.gather,.gather,s⟩
  let u := (execute flatResidueWipeTick n start).1
  obtain ⟨t,A,AT⟩ := flatResidueWipeLaneAtCap _ trial n (Nat.le_max_left _ _) T
  obtain ⟨q,B,BQ⟩ := flatResidueWipeLaneAtCap _ quotient n (Nat.le_max_right _ _) Q
  have E := flatResidueWipeProjection start n false
  have F := flatResidueWipeProjection start n true
  change residueWipeLane u false=(execute flatBaseWipeLaneTick n ⟨.gather,s.board.bank (.inr 4)⟩).1 at E
  change residueWipeLane u true=(execute flatBaseWipeLaneTick n ⟨.gather,s.board.bank (.inr 5)⟩).1 at F
  rw [A] at E
  rw [B] at F
  exact ⟨u,Prod.ext rfl (flatResidueWipeSilent _ _),congrArg FlatBaseWipeLane.phase E,
    congrArg FlatBaseWipeLane.phase F,by rw [show u.carrier.board.bank (.inr 4)=t from congrArg FlatBaseWipeLane.pair E]; exact AT,
    by rw [show u.carrier.board.bank (.inr 5)=q from congrArg FlatBaseWipeLane.pair F]; exact BQ,flatResidueWipeKeep start n⟩

inductive FlatResidueFinishState (k : Nat) where
  | correctionReady (s : FlatReciprocalCorrectionBoard k)
  | wipe (s : FlatResidueWipeBoard k)
  | returned (s : FlatReciprocalCorrectionBoard k)
  | choose (s : FlatReciprocalCorrectionBoard k)
  | rewind (s : FlatReciprocalCorrectionBoard k)
  | probe (s : FlatReciprocalCorrectionBoard k)
  | ready (s : FlatReciprocalCorrectionBoard k)
  | bad (s : FlatReciprocalCorrectionBoard k)
  | nextWindow (s : FlatReciprocalCorrectionBoard k)

def flatResidueFinishEnter {k : Nat} (s : FlatReciprocalCorrectionBoard k) : Option (FlatResidueFinishState k) :=
  match s.phase with | .main .ready => some (.correctionReady s) | _ => none

/-- Real terminal reciprocal/decoder handoff. A blank is not an
occupied zero. Only the genuine blank count opens the output rewind.
A true mark is consumed into the next-window gate, not implemented here. -/
def flatResidueFinishTick {k : Nat} : FlatResidueFinishState k → FlatResidueFinishState k × List Bool
  | .correctionReady s => (.wipe ⟨.gather,.gather,s⟩,[])
  | .wipe s =>
    if residueWipeDone s then (.returned s.carrier,[])
    else let t := flatResidueWipeTick s; (.wipe t.1,t.2)
  | .returned s => (.choose s,[])
  | .choose s =>
    if (s.count false).current then
      if (s.count true).current then (.nextWindow {s with count := wordBitKeep s.count .right},[])
      else (.bad s,[])
    else (.rewind s,[])
  | .rewind s => (.probe {s with output := wordBitKeep s.output .left},[])
  | .probe s =>
    if (s.output false).current then (.rewind s,[])
    else (.ready {s with output := wordBitKeep s.output .right},[])
  | s => (s,[])

/-- The physical count aperture is exactly the original decoder
choice. A false mark neither consumes a cell nor opens the result. -/
theorem flatResidueFinishChoose {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (past rest : List Bool) (C : WordBitView s.count ⟨past,rest⟩) :
    match rest with
    | [] => flatResidueFinishTick (.choose s)=(.rewind s,[])
    | false::_ => flatResidueFinishTick (.choose s)=(.bad s,[])
    | true::rs => flatResidueFinishTick (.choose s)=(.nextWindow {s with count := wordBitKeep s.count .right},[]) ∧
        WordBitView (wordBitKeep s.count .right) ⟨true::past,rs⟩ := by
  have O := C.current false
  have B := C.current true
  cases rest with
  | nil => simp [flatResidueFinishTick,O,wordBitRead]
  | cons h rs =>
    cases h
    · simp [flatResidueFinishTick,O,B,wordBitRead,wordBitCode]
    · exact ⟨by simp [flatResidueFinishTick,O,B,wordBitRead,wordBitCode],wordBitView_gather _ _ _ _ C⟩

private theorem flatResidueOutputRewind {k : Nat} (s : FlatReciprocalCorrectionBoard k) (past rest : List Bool)
    (V : WordBitView s.output ⟨past,rest⟩) :
    ∃ t, execute flatResidueFinishTick (2*(past.length+1)) (.rewind s)=(.ready t,[]) ∧
      t={s with output := t.output} ∧ WordBitView t.output ⟨[],past.reverse++rest⟩ := by
  induction past generalizing s rest with
  | nil =>
    have O : (wordBitKeep s.output .left false).current=false := congrFun (wordBitView_probeEmpty _ _ V) false
    refine ⟨{s with output := wordBitKeep (wordBitKeep s.output .left) .right},?_,rfl,wordBitView_restoreEmpty _ _ V⟩
    simp [execute,flatResidueFinishTick,O]
  | cons b past ih =>
    let u : FlatReciprocalCorrectionBoard k := {s with output := wordBitKeep s.output .left}
    have G := wordBitView_moveLeft s.output past rest b V
    have B : (wordBitKeep s.output .left false).current=true := G.current false
    have E : execute flatResidueFinishTick 2 (.rewind s)=(.rewind u,[]) := by simp [execute,flatResidueFinishTick,B,u]
    obtain ⟨t,T,Same,W⟩ := ih u (b::rest) G
    refine ⟨t,?_,Same,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W⟩
    rw [show 2*((b::past).length+1)=2+2*(past.length+1) by simp; omega,execute_add,E]
    simp only [T,List.nil_append]

structure FlatResidueFinished {k : Nat} (s out : FlatReciprocalCorrectionBoard k)
    (trial quotient accumulated : List Bool) : Prop where
  admission : flatResidueFinishEnter s=some (.correctionReady s)
  steps : ChargedSegment flatResidueFinishTick (.correctionReady s) (.ready out) []
    (max (2*trial.length+2) (2*quotient.length+2)+4+2*(accumulated.length+1))
  trialBlank : WordBitView (out.board.bank (.inr 4)) ⟨[],[]⟩
  quotientBlank : WordBitView (out.board.bank (.inr 5)) ⟨[],[]⟩
  output : WordBitView out.output ⟨[],accumulated.reverse⟩
  count : out.count=s.count
  stack : out.board.stack=s.board.stack
  depth : out.board.depth=s.board.depth
  other : ∀ j, j≠.inr 4 → j≠.inr 5 → out.board.bank j=s.board.bank j

/-- The actual reducer returns to the original decoder choose state
with both temporary pairs erased and all parked inputs unchanged. -/
theorem mountedToomFlatResidueReturnToChoose {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (trial quotient : List Bool) (Ready : s.phase=.main .ready)
    (T : WordBitView (s.board.bank (.inr 4)) ⟨[],trial⟩)
    (Q : WordBitView (s.board.bank (.inr 5)) ⟨[],quotient⟩) :
    ∃ out, flatResidueFinishEnter s=some (.correctionReady s) ∧
      ChargedSegment flatResidueFinishTick (.correctionReady s) (.choose out) []
        (max (2*trial.length+2) (2*quotient.length+2)+3) ∧
      WordBitView (out.board.bank (.inr 4)) ⟨[],[]⟩ ∧
      WordBitView (out.board.bank (.inr 5)) ⟨[],[]⟩ ∧ FlatResidueWasteKeep s out := by
  let n := max (2*trial.length+2) (2*quotient.length+2)
  obtain ⟨u,W,P,R,TC,QC,K⟩ := flatResidueWipeExecute s trial quotient T Q
  have A : ChargedSegment flatResidueFinishTick (.correctionReady s) (.wipe ⟨.gather,.gather,s⟩) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have B := toomChargedRoute flatResidueWipeTick flatResidueFinishTick residueWipeDone
    FlatResidueFinishState.wipe (fun s => .returned s.carrier)
    flatResidueWipeIdle (fun s H => by simp [flatResidueFinishTick,H]) (fun s H => by simp [flatResidueFinishTick,H])
    W (by rw [residueWipeDone,P,R]; rfl)
  have D : ChargedSegment flatResidueFinishTick (.returned u.carrier) (.choose u.carrier) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨m,M,Run⟩ := (A.join B).join D
  exact ⟨u.carrier,by simp [flatResidueFinishEnter,Ready],⟨m,by omega,Run⟩,TC,QC,K⟩

theorem mountedToomFlatResidueFinish {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (trial quotient accumulated countPast : List Bool)
    (Ready : s.phase=.main .ready)
    (T : WordBitView (s.board.bank (.inr 4)) ⟨[],trial⟩)
    (Q : WordBitView (s.board.bank (.inr 5)) ⟨[],quotient⟩)
    (O : WordBitView s.output ⟨accumulated,[]⟩)
    (C : WordBitView s.count ⟨countPast,[]⟩) :
    ∃ out, FlatResidueFinished s out trial quotient accumulated := by
  obtain ⟨u,Enter,A,TC,QC,K⟩ := mountedToomFlatResidueReturnToChoose s trial quotient Ready T Q
  have C' : WordBitView u.count ⟨countPast,[]⟩ := by rw [K.count]; exact C
  have E : ChargedSegment flatResidueFinishTick (.choose u) (.rewind u) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    have F := flatResidueFinishChoose u countPast [] C'
    change flatResidueFinishTick (.choose u)=(.rewind u,[]) at F
    simp only [execute.eq_2,execute.eq_1,F,List.nil_append]
  have O' : WordBitView u.output ⟨accumulated,[]⟩ := by rw [K.output]; exact O
  obtain ⟨out,L,Same,Readback⟩ := flatResidueOutputRewind u accumulated [] O'
  have F : ChargedSegment flatResidueFinishTick (.rewind u) (.ready out) [] (2*(accumulated.length+1)) :=
    ⟨_,Nat.le_refl _,L⟩
  obtain ⟨m,M,Run⟩ := ((A.join E).join F)
  refine ⟨out,⟨Enter,⟨m,by omega,Run⟩,
    ?_,?_,by simpa only [List.append_nil] using Readback,?_,?_,?_,?_⟩⟩
  · rw [Same]; exact TC
  · rw [Same]; exact QC
  · rw [Same]; exact K.count
  · rw [Same]; exact K.stack
  · rw [Same]; exact K.depth
  · intro j N V
    rw [Same]
    exact K.other j N V



private theorem referenceOutputRewind {S : Type} (R : MountedResidueKernel S) (p : DecodePorts)
    (buffer : WordHead) (past rest : List Bool) :
    execute (radixDecodeTick R) (past.length+1) (.rewind p buffer ⟨past,rest⟩) =
      (.ready p buffer ⟨[],past.reverse++rest⟩,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons a past ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixDecodeTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- At the original reference level, execute the actual reducer
return, the blank count branch and the complete readback. The original
decoder input ports are preserved, and no next reduction starts. -/
theorem mountedReciprocalOneWindowReturnReference {B S : Type} (P : ReusableMountedProduct B S) (bank : B)
    (seed divisor width outWidth trial quotient past bits : List Bool) (ports : DecodePorts)
    (C : ports.count.rest=[]) :
    let hw := mountedReciprocalHardware bank seed divisor width outWidth
    let R := mountedReciprocalKernel P hw
    let cap := max (2*trial.length+2) (2*quotient.length+2)
    ChargedSegment (radixDecodeTick R)
      (.reduce (.correction (reciprocalCorrectionOutput trial divisor width outWidth past bits) bank ⟨[],seed⟩ ⟨[],quotient⟩) ports)
      (.ready ports ⟨[],[]⟩ ⟨[],(bits.reverse++past).reverse⟩) []
      (cap+5+(bits.reverse++past).length) := by
  intro hw R cap
  let done (s : MountedReciprocalState B S) := (R.leave s).isSome
  let exit (s : MountedReciprocalState B S) : RadixDecodeState (MountedReciprocalState B S) :=
    match R.leave s with
    | some (buffer,out) => RadixDecodeState.choose ports buffer out
    | none => .bad
  obtain ⟨n,N,A⟩ := mountedReciprocalCorrectionReadyReturn P bank seed divisor width outWidth trial quotient past bits
  have B := toomChargedRoute (mountedReciprocalTick P) (radixDecodeTick R) done
    (fun s => .reduce s ports) exit (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction) A rfl
  let acc := bits.reverse++past
  have Gate : ChargedSegment (radixDecodeTick R) (.choose ports ⟨[],[]⟩ ⟨acc,[]⟩)
      (.rewind ports ⟨[],[]⟩ ⟨acc,[]⟩) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp [execute,radixDecodeTick,C]
  have F : ChargedSegment (radixDecodeTick R) (.rewind ports ⟨[],[]⟩ ⟨acc,[]⟩)
      (.ready ports ⟨[],[]⟩ ⟨[],acc.reverse⟩) [] (acc.length+1) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    simpa only [List.append_nil] using referenceOutputRewind R ports ⟨[],[]⟩ acc []
  obtain ⟨j,J,E⟩ := (B.join Gate).join F
  dsimp only [acc] at J
  exact ⟨j,by omega,E⟩

/-- After a completed resident return, genuine decoder exhaustion
alone opens output rewind. No cleanup is performed a second time. -/
theorem mountedToomFlatResidueBlankReadback {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (countPast accumulated : List Bool) (C : WordBitView s.count ⟨countPast,[]⟩)
    (O : WordBitView s.output ⟨accumulated,[]⟩) :
    ∃ out, ChargedSegment flatResidueFinishTick (.choose s) (.ready out) [] (1+2*(accumulated.length+1)) ∧
      WordBitView out.output ⟨[],accumulated.reverse⟩ ∧ out={s with output := out.output} := by
  obtain ⟨out,E,K,V⟩ := flatResidueOutputRewind s accumulated [] O
  have A : ChargedSegment flatResidueFinishTick (.choose s) (.rewind s) [] 1 := by
    have H := flatResidueFinishChoose s countPast [] C
    change flatResidueFinishTick (.choose s)=(.rewind s,[]) at H
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,H,List.nil_append]⟩
  have B : ChargedSegment flatResidueFinishTick (.rewind s) (.ready out) [] (2*(accumulated.length+1)) :=
    ⟨_,Nat.le_refl _,E⟩
  exact ⟨out,A.join B,by simpa only [List.append_nil] using V,K⟩


end PrimeFieldTapeLedger.ReducedAddTape
