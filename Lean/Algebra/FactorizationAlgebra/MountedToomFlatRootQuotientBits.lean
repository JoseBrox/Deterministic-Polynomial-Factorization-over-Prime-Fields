import FactorizationAlgebra.MountedToomFlatRootReciprocalBits

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive FlatReciprocalShiftBitPhase where
  | skip | back | probe | ready

structure FlatReciprocalShiftPair where
  phase : FlatReciprocalShiftBitPhase
  product : BaseBitPair
  ruler : BaseBitPair

/-- Only the width's occupied bit is interpreted as a ruler mark.
A blank product is not advanced or filled. The rewind never moves
the product head, so the discarded low cells stay where they were. -/
def flatReciprocalShiftPairTick (s : FlatReciprocalShiftPair) : FlatReciprocalShiftPair × List Bool :=
  match s.phase with
  | .skip =>
    if (s.ruler false).current then
      (⟨.skip,if (s.product false).current then wordBitKeep s.product .right else s.product,
        wordBitKeep s.ruler .right⟩,[])
    else ({s with phase := .back},[])
  | .back => ({s with phase := .probe,ruler := wordBitKeep s.ruler .left},[])
  | .probe =>
    if (s.ruler false).current then ({s with phase := .back},[])
    else ({s with phase := .ready,ruler := wordBitKeep s.ruler .right},[])
  | .ready => (s,[])

private theorem flatShiftSkipClock (p r : BaseBitPair) (z w zp wp : List Bool)
    (X : WordBitView p ⟨zp,z⟩) (W : WordBitView r ⟨wp,w⟩) :
    ∃ t, execute flatReciprocalShiftPairTick (w.length+1) ⟨.skip,p,r⟩=(t,[]) ∧
      t.phase=.back ∧ WordBitView t.product ⟨(z.take w.length).reverse++zp,z.drop w.length⟩ ∧
      WordBitView t.ruler ⟨w.reverse++wp,[]⟩ := by
  induction w generalizing p r z zp wp with
  | nil =>
    have O : (r false).current=false := W.current false
    exact ⟨⟨.back,p,r⟩,by simp [execute,flatReciprocalShiftPairTick,O],rfl,X,W⟩
  | cons a w ih =>
    have O : (r false).current=true := W.current false
    have R := wordBitView_gather r wp w a W
    cases z with
    | nil =>
      have B : (p false).current=false := X.current false
      obtain ⟨t,E,Q,V,T⟩ := ih p (wordBitKeep r .right) [] zp (a::wp) X R
      have F : flatReciprocalShiftPairTick ⟨.skip,p,r⟩=(⟨.skip,p,wordBitKeep r .right⟩,[]) := by
        simp [flatReciprocalShiftPairTick,O,B]
      refine ⟨t,by rw [List.length_cons,execute.eq_2,F]; simp only [E,List.nil_append],Q,?_,?_⟩
      · simpa only [List.take_nil,List.drop_nil,List.reverse_nil,List.nil_append] using V
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using T
    | cons b z =>
      have B : (p false).current=true := X.current false
      have P := wordBitView_gather p zp z b X
      obtain ⟨t,E,Q,V,T⟩ := ih (wordBitKeep p .right) (wordBitKeep r .right) z (b::zp) (a::wp) P R
      have F : flatReciprocalShiftPairTick ⟨.skip,p,r⟩=(⟨.skip,wordBitKeep p .right,wordBitKeep r .right⟩,[]) := by
        simp [flatReciprocalShiftPairTick,O,B]
      refine ⟨t,by rw [List.length_cons,execute.eq_2,F]; simp only [E,List.nil_append],Q,?_,?_⟩
      · simpa only [List.length_cons,List.take_succ_cons,List.drop_succ_cons,
          List.reverse_cons,List.append_assoc,List.singleton_append] using V
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using T

private theorem flatShiftBackClock (p r : BaseBitPair) (past rest : List Bool)
    (R : WordBitView r ⟨past,rest⟩) :
    ∃ u, execute flatReciprocalShiftPairTick (2*(past.length+1)) ⟨.back,p,r⟩=(u,[]) ∧
      u.phase=.ready ∧ u.product=p ∧ WordBitView u.ruler ⟨[],past.reverse++rest⟩ := by
  induction past generalizing r rest with
  | nil =>
    have Z := wordBitView_probeEmpty r rest R
    have O : (wordBitKeep r .left false).current=false := congrFun Z false
    exact ⟨⟨.ready,p,wordBitKeep (wordBitKeep r .left) .right⟩,
      by simp [execute,flatReciprocalShiftPairTick,O],rfl,rfl,wordBitView_restoreEmpty r rest R⟩
  | cons a past ih =>
    have C := wordBitView_moveLeft r past rest a R
    have O : (wordBitKeep r .left false).current=true := C.current false
    obtain ⟨u,E,Q,K,W⟩ := ih (wordBitKeep r .left) (a::rest) C
    have T : execute flatReciprocalShiftPairTick 2 ⟨.back,p,r⟩=(⟨.back,p,wordBitKeep r .left⟩,[]) := by
      simp [execute,flatReciprocalShiftPairTick,O]
    refine ⟨u,?_,Q,K,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W⟩
    rw [show 2*((a::past).length+1)=2+2*(past.length+1) by simp; omega,execute_add,T]
    simp only [E,List.nil_append]

/-- The measured skip keeps all previously passed source cells, even
when the current window runs into the physical blank frontier. -/
theorem flatReciprocalShiftPairRunFromCursor (p r : BaseBitPair) (z w pre : List Bool)
    (X : WordBitView p ⟨pre,z⟩) (W : WordBitView r ⟨[],w⟩) :
    ∃ t, execute flatReciprocalShiftPairTick (3*w.length+3) ⟨.skip,p,r⟩=(t,[]) ∧
      t.phase=.ready ∧ WordBitView t.product ⟨(z.take w.length).reverse++pre,z.drop w.length⟩ ∧
      WordBitView t.ruler ⟨[],w⟩ := by
  obtain ⟨b,E,Q,P,R⟩ := flatShiftSkipClock p r z w pre [] X W
  simp only [List.append_nil] at R
  obtain ⟨t,F,H,K,J⟩ := flatShiftBackClock b.product b.ruler w.reverse [] R
  simp only [List.length_reverse] at F
  have B : b=⟨.back,b.product,b.ruler⟩ := by rcases b with ⟨ph,x,y⟩; cases Q; rfl
  rw [← B] at F
  refine ⟨t,?_,H,by rw [K]; exact P,by simpa only [List.reverse_reverse,List.append_nil] using J⟩
  rw [show 3*w.length+3=(w.length+1)+2*(w.length+1) by omega,execute_add,E]
  simp only [F,List.nil_append]

theorem flatReciprocalShiftPairRun (p r : BaseBitPair) (z w : List Bool)
    (X : WordBitView p ⟨[],z⟩) (W : WordBitView r ⟨[],w⟩) :
    ∃ t, execute flatReciprocalShiftPairTick (3*w.length+3) ⟨.skip,p,r⟩=(t,[]) ∧
      t.phase=.ready ∧ WordBitView t.product ⟨(z.take w.length).reverse,z.drop w.length⟩ ∧
      WordBitView t.ruler ⟨[],w⟩ := by
  simpa only [List.append_nil] using flatReciprocalShiftPairRunFromCursor p r z w [] X W

structure FlatReciprocalShiftBoard (k : Nat) where
  phase : FlatReciprocalShiftBitPhase
  carrier : FlatReciprocalFirstState k

def flatReciprocalShiftRead {k : Nat} (s : FlatReciprocalShiftBoard k) : FlatReciprocalShiftPair :=
  ⟨s.phase,s.carrier.schoolbook.bank (.inr 4),s.carrier.schoolbook.bank (.inr 2)⟩

private def reciprocalShiftInstall {k : Nat} (s : FlatReciprocalShiftBoard k)
    (t : FlatReciprocalShiftPair) : FlatReciprocalShiftBoard k :=
  let bank (j : FlatRootReciprocalLane k) :=
    if j = Sum.inr 4 then t.product else if j = Sum.inr 2 then t.ruler else s.carrier.schoolbook.bank j
  ⟨t.phase,{s.carrier with schoolbook := {s.carrier.schoolbook with bank := bank}}⟩

def flatReciprocalShiftBoardTick {k : Nat} (s : FlatReciprocalShiftBoard k) : FlatReciprocalShiftBoard k × List Bool :=
  match s.phase with
  | .ready => (s,[])
  | _ => let t := flatReciprocalShiftPairTick (flatReciprocalShiftRead s)
         (reciprocalShiftInstall s t.1,t.2)

private theorem reciprocalShiftBoardProjection {k : Nat} (s : FlatReciprocalShiftBoard k) :
    let t := flatReciprocalShiftBoardTick s
    (flatReciprocalShiftRead t.1,t.2)=flatReciprocalShiftPairTick (flatReciprocalShiftRead s) := by
  rcases s with ⟨p,c⟩
  cases p <;> rfl

private theorem reciprocalShiftBoardSimulation {k : Nat} (n : Nat) (s : FlatReciprocalShiftBoard k) :
    let t := execute flatReciprocalShiftBoardTick n s
    (flatReciprocalShiftRead t.1,t.2)=execute flatReciprocalShiftPairTick n (flatReciprocalShiftRead s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have M := reciprocalShiftBoardProjection s
    have E := ih (flatReciprocalShiftBoardTick s).1
    rw [execute.eq_2,execute.eq_2]
    have X := congrArg Prod.fst M
    have Y := congrArg Prod.snd M
    dsimp only at E ⊢
    rw [Y,← X]
    have U := congrArg Prod.fst E
    have V := congrArg Prod.snd E
    exact Prod.ext U (congrArg (List.append (flatReciprocalShiftPairTick (flatReciprocalShiftRead s)).2) V)

structure FlatReciprocalShiftKeep {k : Nat} (s t : FlatReciprocalShiftBoard k) : Prop where
  count : t.carrier.count=s.carrier.count
  output : t.carrier.output=s.carrier.output
  stack : t.carrier.schoolbook.stack=s.carrier.schoolbook.stack
  depth : t.carrier.schoolbook.depth=s.carrier.schoolbook.depth
  other : ∀ j, j≠.inr 4 → j≠.inr 2 → t.carrier.schoolbook.bank j=s.carrier.schoolbook.bank j

private theorem flatReciprocalShiftKeepRun {k : Nat} (n : Nat) (s : FlatReciprocalShiftBoard k) :
    FlatReciprocalShiftKeep s (execute flatReciprocalShiftBoardTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    have A : FlatReciprocalShiftKeep s (flatReciprocalShiftBoardTick s).1 := by
      rcases s with ⟨p,c⟩
      cases p <;> refine ⟨rfl,rfl,rfl,rfl,fun j N M => ?_⟩ <;>
        first | rfl | simp [flatReciprocalShiftBoardTick,reciprocalShiftInstall,N,M]
    have B := ih (flatReciprocalShiftBoardTick s).1
    exact ⟨B.count.trans A.count,B.output.trans A.output,B.stack.trans A.stack,B.depth.trans A.depth,
      fun j N M => (B.other j N M).trans (A.other j N M)⟩



private def reciprocalQuotientWire {k : Nat} (i : Fin 3) : FlatRootReciprocalLane k :=
  match i.val with | 0 => .inr 4 | 1 => .inr 2 | _ => .inr 5

/-- Only the original temporary product, width and blank quotient pairs
are selected by the offset copy. -/
def flatReciprocalQuotientWire (k : Nat) : Fin 3 ↪ FlatRootReciprocalLane k :=
  ⟨reciprocalQuotientWire,by intro i j H; fin_cases i <;> fin_cases j <;> simp_all [reciprocalQuotientWire]⟩

private def reciprocalShiftDone : FlatReciprocalShiftBitPhase → Bool
  | .ready => true
  | _ => false

private def reciprocalQuotientCopy {k : Nat} (s : FlatReciprocalShiftBoard k) :
    FlatAttachedRadixState k (FlatRootReciprocalLane k) :=
  ⟨.copy,s.carrier.schoolbook.bank,s.carrier.schoolbook.stack,s.carrier.schoolbook.depth⟩

inductive FlatReciprocalQuotientState (k : Nat) where
  | shift (s : FlatReciprocalShiftBoard k)
  | copy (s : FlatAttachedRadixState k (FlatRootReciprocalLane k)) (count output : BaseBitPair)

def flatReciprocalQuotientEnter {k : Nat} (s : FlatReciprocalFirstState k) :
    Option (FlatReciprocalQuotientState k) :=
  match s.phase with
  | .shiftSkip => some (.shift ⟨.skip,s⟩)
  | .first => none

/-- The real original shift-success gate changes only control and uses
the already-offset product head. The copy stage stops before wipe. -/
def flatReciprocalQuotientTick {k : Nat} :
    FlatReciprocalQuotientState k → FlatReciprocalQuotientState k × List Bool
  | .shift s =>
    if reciprocalShiftDone s.phase then (.copy (reciprocalQuotientCopy s) s.carrier.count s.carrier.output,[])
    else let t := flatReciprocalShiftBoardTick s; (.shift t.1,t.2)
  | .copy s count output =>
    let t := flatAttachedRadixTick (flatReciprocalQuotientWire k) s
    (.copy t.1 count output,t.2)

private theorem flatReciprocalQuotientCopyRun {k : Nat} (n : Nat)
    (s : FlatAttachedRadixState k (FlatRootReciprocalLane k)) (count output : BaseBitPair) :
    execute flatReciprocalQuotientTick n (.copy s count output) =
      let t := execute (flatAttachedRadixTick (flatReciprocalQuotientWire k)) n s
      (.copy t.1 count output,t.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,flatReciprocalQuotientTick,ih]

private theorem reciprocalCopyReferenceLift {B S : Type} (P : ReusableMountedProduct B S)
    (hw : ReciprocalHardware B) (block output : WordHead) (n : Nat) (w : RadixWindow)
    (H : ∀ i<n, (execute radixWindowTick i w).1.phase≠.ready) :
    execute (mountedReciprocalTick P) n (mountedReciprocalCopyFrame hw block output w) =
      (mountedReciprocalCopyFrame hw block output (execute radixWindowTick n w).1,(execute radixWindowTick n w).2) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have N : w.phase≠.ready := H 0 (Nat.zero_lt_succ n)
    have E : mountedReciprocalTick P (mountedReciprocalCopyFrame hw block output w) =
        (mountedReciprocalCopyFrame hw block output (radixWindowTick w).1,(radixWindowTick w).2) := by
      rcases w with ⟨p,x,r,c⟩
      cases p <;> first | rfl | contradiction
    rw [execute.eq_2,E,execute.eq_2]
    dsimp only
    rw [ih]
    intro i I
    have A := H (i+1) (by omega)
    rw [execute.eq_2] at A
    exact A

theorem mountedReciprocalQuotientReference {B S : Type} (P : ReusableMountedProduct B S)
    (hw : ReciprocalHardware B) (block output : WordHead) (z width : List Bool)
    (W : hw.width=⟨[],width⟩) (Q : hw.quotient=⟨[],[]⟩) :
    ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalShiftFrame hw block ⟨[],z⟩ output)
      (mountedReciprocalCopyFrame hw block output
        (flatOperandPreparedWindowAt width (z.drop width.length) (z.take width.length).reverse)) []
      (4*width.length+5) := by
  let src := z.drop width.length
  let pre := (z.take width.length).reverse
  let w : RadixWindow := ⟨.copy,⟨pre,src⟩,⟨[],width⟩,⟨[],[]⟩⟩
  have A := mountedReciprocalShiftToCopy P hw block output z width W
  rw [W,Q] at A
  have E := reciprocalCopyReferenceLift P hw block output (2*width.length+2) w
    (fun i I => flatOperandWindowEarlyAt width src pre i I)
  have F : execute radixWindowTick (2*width.length+2) w=(flatOperandPreparedWindowAt width src pre,[]) :=
    radixWindowRun width src pre
  rw [F] at E
  obtain ⟨n,N,Run⟩ := A.join (show ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalCopyFrame hw block output w)
      (mountedReciprocalCopyFrame hw block output (flatOperandPreparedWindowAt width src pre)) []
      (2*width.length+2) from ⟨_,Nat.le_refl _,E⟩)
  exact ⟨n,by omega,Run⟩

structure FlatReciprocalQuotientReceipt {k : Nat} (s : FlatReciprocalFirstState k)
    (done : FlatAttachedRadixState k (FlatRootReciprocalLane k)) (z w : List Bool) : Prop where
  admission : flatReciprocalQuotientEnter s=some (.shift ⟨.skip,s⟩)
  steps : ChargedSegment flatReciprocalQuotientTick (.shift ⟨.skip,s⟩) (.copy done s.count s.output) [] (6*w.length+7)
  phase : done.phase=.windowReady
  product : WordBitView (done.bank (.inr 4)) ⟨z.reverse,[]⟩
  ruler : WordBitView (done.bank (.inr 2)) ⟨[],w⟩
  quotient : WordBitView (done.bank (.inr 5)) ⟨[],paddedWindow w.length (z.drop w.length)⟩
  quotientValue : represented id (paddedWindow w.length (z.drop w.length))=represented id z/2^w.length
  quotientWidth : (paddedWindow w.length (z.drop w.length)).length=w.length
  stack : done.stack=s.schoolbook.stack
  depth : done.depth=s.schoolbook.depth
  other : ∀ j, (∀ i, j≠flatReciprocalQuotientWire k i) → done.bank j=s.schoolbook.bank j

/-- The actual first product stays on the same pair throughout its
shift and offset copy. The full consumed prefix, including all low
bits, is still present when the distinct quotient pair is ready. -/
theorem mountedToomFlatReciprocalQuotient {k : Nat} {s : FlatReciprocalFirstState k} (z w : List Bool)
    (At : s.phase=.shiftSkip)
    (X : WordBitView (s.schoolbook.bank (.inr 4)) ⟨[],z⟩)
    (W : WordBitView (s.schoolbook.bank (.inr 2)) ⟨[],w⟩)
    (Q : WordBitView (s.schoolbook.bank (.inr 5)) ⟨[],[]⟩)
    (Len : z.length≤2*w.length) :
    ∃ out, FlatReciprocalQuotientReceipt s out z w := by
  let start : FlatReciprocalShiftBoard k := ⟨.skip,s⟩
  let n := 3*w.length+3
  let shift := (execute flatReciprocalShiftBoardTick n start).1
  obtain ⟨t,E,H,P,R⟩ := flatReciprocalShiftPairRun _ _ z w X W
  have F := reciprocalShiftBoardSimulation n start
  change (flatReciprocalShiftRead shift,(execute flatReciprocalShiftBoardTick n start).2)=
    execute flatReciprocalShiftPairTick n ⟨.skip,s.schoolbook.bank (.inr 4),s.schoolbook.bank (.inr 2)⟩ at F
  rw [E] at F
  have A : flatReciprocalShiftRead shift=t := congrArg Prod.fst F
  have Phase : shift.phase=.ready := (congrArg FlatReciprocalShiftPair.phase A).trans H
  have Snd : (execute flatReciprocalShiftBoardTick n start).2=[] := congrArg Prod.snd F
  have S : execute flatReciprocalShiftBoardTick n start=(shift,[]) := Prod.ext rfl Snd
  have K : FlatReciprocalShiftKeep start shift := flatReciprocalShiftKeepRun n start
  let c := reciprocalQuotientCopy shift
  have C : WordBitView (c.bank (.inr 5)) ⟨[],[]⟩ := by
    change WordBitView (shift.carrier.schoolbook.bank (.inr 5)) _
    rw [K.other _ (fun h => (by decide : (5 : Fin 9)≠4) (Sum.inr.inj h))
      (fun h => (by decide : (5 : Fin 9)≠2) (Sum.inr.inj h))]
    exact Q
  obtain ⟨out,L⟩ := flatAttachedRadixExecuteAt (flatReciprocalQuotientWire k) c w (z.drop w.length)
    (z.take w.length).reverse rfl
    (by change WordBitView (flatReciprocalShiftRead shift).product _; rw [A]; exact P)
    (by change WordBitView (flatReciprocalShiftRead shift).ruler _; rw [A]; exact R) C
  have Lift := toomChargedRoute flatReciprocalShiftBoardTick flatReciprocalQuotientTick
    (fun u => reciprocalShiftDone u.phase) FlatReciprocalQuotientState.shift
    (fun u => .copy (reciprocalQuotientCopy u) u.carrier.count u.carrier.output)
    (fun u D => by cases H : u.phase <;> simp [H,reciprocalShiftDone,flatReciprocalShiftBoardTick] at D ⊢)
    (fun u D => by simp [flatReciprocalQuotientTick,D])
    (fun u D => by simp [flatReciprocalQuotientTick,D])
    S (by rw [Phase]; rfl)
  have Loop := flatReciprocalQuotientCopyRun n c shift.carrier.count shift.carrier.output
  rw [L.physical] at Loop
  have Bound : ChargedSegment flatReciprocalQuotientTick (.shift start) (.copy out s.count s.output) [] (6*w.length+7) := by
    obtain ⟨m,M,Run⟩ := Lift.join (show ChargedSegment flatReciprocalQuotientTick
        (.copy c shift.carrier.count shift.carrier.output) (.copy out shift.carrier.count shift.carrier.output) [] n
        from ⟨n,Nat.le_refl _,Loop⟩)
    rw [K.count,K.output] at Run
    exact ⟨m,by dsimp [n] at M; omega,Run⟩
  have High : (z.drop w.length).length≤w.length := by simp only [List.length_drop]; omega
  have Prefix : (z.drop w.length).reverse++(z.take w.length).reverse=z.reverse := by
    rw [← List.reverse_append,List.take_append_drop]
  have ProdView := L.product
  rw [List.take_of_length_le High,List.drop_eq_nil_of_le High,Prefix] at ProdView
  have Value : represented id (paddedWindow w.length (z.drop w.length))=represented id z/2^w.length := by
    rw [paddedWindowValue,List.take_of_length_le High,reciprocalShiftValue]
  refine ⟨out,⟨by simp [flatReciprocalQuotientEnter,At],Bound,L.phase,ProdView,L.rulerRestored,L.window,Value,L.width,
    L.stack.trans K.stack,L.depth.trans K.depth,fun j N => ?_⟩⟩
  exact (L.other j N).trans (K.other j (N 0) (N 1))

end PrimeFieldTapeLedger.ReducedAddTape
