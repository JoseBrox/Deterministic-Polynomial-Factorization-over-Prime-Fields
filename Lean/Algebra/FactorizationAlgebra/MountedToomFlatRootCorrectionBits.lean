import FactorizationAlgebra.MountedToomFlatRootTrialBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Two probe states pay for testing the previous occupied cell.
The main states agree with the original correction control. -/
inductive FlatCorrectionBitPhase where
  | main (phase : ReciprocalCorrectionPhase)
  | checkBack (borrow : Bool)
  | checkErase

structure FlatCorrectionLocal where
  phase : FlatCorrectionBitPhase
  block : BaseBitPair
  trial : BaseBitPair
  divisor : BaseBitPair
  width : BaseBitPair
  outWidth : BaseBitPair
  diff0 : BaseBitPair
  diff1 : BaseBitPair
  output : BaseBitPair

private def cOcc (p : BaseBitPair) := (p false).current
private def cBit (p : BaseBitPair) := cOcc p && (p true).current
private def cRight (p : BaseBitPair) := wordBitKeep p .right
private def cLeft (p : BaseBitPair) := wordBitKeep p .left
private def cAdvance (p : BaseBitPair) := if cOcc p then cRight p else p
private def cTakeLeft (p : BaseBitPair) := if cOcc p then p else cRight p
private def cBlank (p : BaseBitPair) := wordBitMove p (fun _ => false) .stay
private def cEraseLeft (p : BaseBitPair) := if cOcc p then cBlank p else cRight p
private def cWrite (p : BaseBitPair) (b : Bool) := wordBitMove p (wordBitCode b) .right

/-- Fused two-borrow physical correction. Both difference strips are
written and moved in sync; all reads use current occupied/data bits.
Actual output emission is the same selected bit written to the
original append head, never a proof-derived list. -/
def flatCorrectionLocalTick (s : FlatCorrectionLocal) : FlatCorrectionLocal × List Bool :=
  match s.phase with
  | .main (.scan a b) =>
    if cOcc s.width then
      let c := reciprocalColumn (cBit s.block) (cBit s.trial) (cBit s.divisor) a b
      ({s with phase := .main (.scan c.2.1 c.2.2), block := cAdvance s.block, trial := cAdvance s.trial, divisor := cAdvance s.divisor, width := cRight s.width, diff0 := cWrite s.diff0 c.1.1, diff1 := cWrite s.diff1 c.1.2},[])
    else ({s with phase := .main (if a then .bad else .back b)},[])
  | .main (.back b) =>
    ({s with phase := .checkBack b, block := cLeft s.block, trial := cLeft s.trial, divisor := cLeft s.divisor, width := cLeft s.width, diff0 := cLeft s.diff0, diff1 := cLeft s.diff1},[])
  | .checkBack b =>
    if cOcc s.diff0 then
      ({s with phase := .main (.back b), block := cEraseLeft s.block, trial := cTakeLeft s.trial, divisor := cTakeLeft s.divisor, width := cTakeLeft s.width},[])
    else
      ({s with phase := .main (.emit b), block := cRight s.block, trial := cRight s.trial, divisor := cRight s.divisor, width := cRight s.width, diff0 := cRight s.diff0, diff1 := cRight s.diff1},[])
  | .main (.emit b) =>
    if cOcc s.outWidth then
      if cOcc s.diff0 then
        let v := selectReciprocalColumn b (cBit s.diff0,cBit s.diff1)
        ({s with outWidth := cRight s.outWidth, diff0 := cRight s.diff0, diff1 := cRight s.diff1, output := cWrite s.output v},[v])
      else ({s with phase := .main .bad},[])
    else ({s with phase := .main .skip},[])
  | .main .skip =>
    if cOcc s.diff0 then ({s with diff0 := cRight s.diff0, diff1 := cRight s.diff1},[])
    else ({s with phase := .main .erase},[])
  | .main .erase =>
    ({s with phase := .checkErase, outWidth := cLeft s.outWidth, diff0 := cLeft s.diff0, diff1 := cLeft s.diff1},[])
  | .checkErase =>
    if cOcc s.diff0 then
      ({s with phase := .main .erase, outWidth := cTakeLeft s.outWidth, diff0 := cBlank s.diff0, diff1 := cBlank s.diff1},[])
    else
      ({s with phase := .main .ready, outWidth := cRight s.outWidth, diff0 := cRight s.diff0, diff1 := cRight s.diff1},[])
  | .main .ready | .main .bad => (s,[])

structure FlatCorrectionView (s : FlatCorrectionLocal) (r : ReciprocalCorrectionState) : Prop where
  phase : s.phase=.main r.phase
  block : WordBitView s.block r.block
  trial : WordBitView s.trial r.trial
  divisor : WordBitView s.divisor r.divisor
  width : WordBitView s.width r.width
  outWidth : WordBitView s.outWidth r.outputWidth
  diff0 : WordBitView s.diff0 ⟨r.past.map Prod.fst,r.rest.map Prod.fst⟩
  diff1 : WordBitView s.diff1 ⟨r.past.map Prod.snd,r.rest.map Prod.snd⟩
  output : WordBitView s.output r.out

private def corrSafe (r : ReciprocalCorrectionState) : Prop :=
  r.out.rest=[] ∧ match r.phase with
  | .scan .. => r.rest=[] ∧ r.block.rest.length=r.width.rest.length
  | .back _ => r.block.rest=[]
  | .erase => r.rest=[]
  | _ => True

private def cR (w : WordHead) : WordHead :=
  match w.rest with | [] => w | b::bs => ⟨b::w.past,bs⟩
private def cL (w : WordHead) : WordHead :=
  match w.past with | [] => w | b::bs => ⟨bs,b::w.rest⟩
private def cE (w : WordHead) : WordHead :=
  match w.past with | [] => w | _::bs => ⟨bs,w.rest⟩

private theorem cOcc_nil {p : BaseBitPair} {l : List Bool} (V : WordBitView p ⟨l,[]⟩) :
    cOcc p=false := V.current false
private theorem cOcc_cons {p : BaseBitPair} {l r : List Bool} {b : Bool} (V : WordBitView p ⟨l,b::r⟩) :
    cOcc p=true := V.current false

private theorem cBit_view {p : BaseBitPair} {w : WordHead} (V : WordBitView p w) : cBit p=w.rest.headD false := by
  rcases w with ⟨l,r⟩
  cases r
  · have H := cOcc_nil V
    simp [cBit,H]
  · have H := cOcc_cons V
    have B := V.current true
    simp [cBit,H,B,wordBitRead,wordBitCode]

private theorem cAdvance_view {p : BaseBitPair} {w : WordHead} (V : WordBitView p w) :
    WordBitView (cAdvance p) (cR w) := by
  rcases w with ⟨l,r⟩
  cases r
  · simpa only [cAdvance,cOcc_nil V,Bool.false_eq_true,ite_false,cR] using V
  · simpa only [cAdvance,cOcc_cons V,ite_true,cR,cRight] using wordBitView_gather _ _ _ _ V

private theorem cRestore_view {p : BaseBitPair} {w : WordHead} (V : WordBitView p w) :
    WordBitView (cRight (cLeft p)) w := by
  rcases w with ⟨l,r⟩
  cases l
  · exact wordBitView_restoreEmpty _ _ V
  · exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ V)

private theorem cTakeLeft_view {p : BaseBitPair} {w : WordHead} (V : WordBitView p w) :
    WordBitView (cTakeLeft (cLeft p)) (cL w) := by
  rcases w with ⟨l,r⟩
  cases l
  · have Z : cOcc (cLeft p)=false := congrFun (wordBitView_probeEmpty _ _ V) false
    simpa only [cTakeLeft,Z,Bool.false_eq_true,ite_false,cL] using cRestore_view V
  · have L := wordBitView_moveLeft _ _ _ _ V
    have Z := cOcc_cons L
    simpa only [cTakeLeft,Z,ite_true,cL,cLeft] using L

private theorem cEraseLeft_view {p : BaseBitPair} {w : WordHead} (V : WordBitView p w) (R : w.rest=[]) :
    WordBitView (cEraseLeft (cLeft p)) (cE w) := by
  rcases w with ⟨l,r⟩
  change r=[] at R
  subst r
  cases l
  · have Z : cOcc (cLeft p)=false := congrFun (wordBitView_probeEmpty _ _ V) false
    simpa only [cEraseLeft,Z,Bool.false_eq_true,ite_false,cE] using cRestore_view V
  · have L := wordBitView_moveLeft _ _ _ _ V
    have Z : cOcc (cLeft p)=true := cOcc_cons L
    rw [cEraseLeft,Z,ite_eq_left rfl]
    exact wordBitView_eraseEnd _ _ _ L



private theorem corrSafeTick (r : ReciprocalCorrectionState) (H : corrSafe r) :
    corrSafe (reciprocalCorrectionTick r).1 := by
  rcases r with ⟨q,⟨xp,xr⟩,v,p,⟨wp,wr⟩,⟨mp,mr⟩,ps,rs,⟨op,orr⟩⟩
  cases q with
  | scan a b =>
    cases wr <;> cases xr <;> cases a <;> simp_all [corrSafe,reciprocalCorrectionTick]
    all_goals exact H.2.2
  | back b =>
    cases ps <;> cases xp <;> simp_all [corrSafe,reciprocalCorrectionTick]
    all_goals rfl
  | emit b => cases mr <;> cases rs <;> simp_all [corrSafe,reciprocalCorrectionTick]
  | skip => cases rs <;> simp_all [corrSafe,reciprocalCorrectionTick]
  | erase => cases ps <;> simp_all [corrSafe,reciprocalCorrectionTick]
  | ready => exact H
  | bad => exact H

private theorem corrOne (r : ReciprocalCorrectionState) (s t : FlatCorrectionLocal)
    (E : flatCorrectionLocalTick s=(t,(reciprocalCorrectionTick r).2))
    (V : FlatCorrectionView t (reciprocalCorrectionTick r).1) :
    ∃ n≤2, ∃ t, execute flatCorrectionLocalTick n s=(t,(reciprocalCorrectionTick r).2) ∧
      FlatCorrectionView t (reciprocalCorrectionTick r).1 := by
  refine ⟨1,by omega,t,?_,V⟩
  simp only [execute.eq_2,execute.eq_1,E,List.append_nil]

private theorem corrTwo (r : ReciprocalCorrectionState) (s mid t : FlatCorrectionLocal)
    (E : flatCorrectionLocalTick s=(mid,[]))
    (F : flatCorrectionLocalTick mid=(t,(reciprocalCorrectionTick r).2))
    (V : FlatCorrectionView t (reciprocalCorrectionTick r).1) :
    ∃ n≤2, ∃ t, execute flatCorrectionLocalTick n s=(t,(reciprocalCorrectionTick r).2) ∧
      FlatCorrectionView t (reciprocalCorrectionTick r).1 := by
  refine ⟨2,Nat.le_refl _,t,?_,V⟩
  simp only [show (2:Nat)=1+1 from rfl,execute.eq_2,execute.eq_1,E,F,List.nil_append,List.append_nil]

/-- Every original phase transition is realized by one or two actual
bit ticks and emits exactly the same event. The guarded rewind and
erase branch pay for the real leftward probe. -/
theorem flatCorrectionStep (r : ReciprocalCorrectionState) (s : FlatCorrectionLocal)
    (V : FlatCorrectionView s r) (H : corrSafe r) :
    ∃ n≤2, ∃ t, execute flatCorrectionLocalTick n s=(t,(reciprocalCorrectionTick r).2) ∧
      FlatCorrectionView t (reciprocalCorrectionTick r).1 := by
  rcases r with ⟨q,x,v,p,⟨wp,wr⟩,⟨mp,mr⟩,ps,rs,⟨op,orr⟩⟩
  cases q with
  | scan a b =>
    have Z := H.2.1
    change rs=[] at Z
    subst rs
    cases wr with
    | nil =>
      apply corrOne _ s {s with phase := .main (if a then .bad else .back b)}
      · simp [flatCorrectionLocalTick,V.phase,cOcc_nil V.width,reciprocalCorrectionTick]
        cases a <;> rfl
      · cases a <;> exact ⟨rfl,V.block,V.trial,V.divisor,V.width,V.outWidth,V.diff0,V.diff1,V.output⟩
    | cons h wr =>
      let c := reciprocalColumn (x.rest.headD false) (v.rest.headD false) (p.rest.headD false) a b
      let t := {s with phase := .main (.scan c.2.1 c.2.2), block := cAdvance s.block, trial := cAdvance s.trial, divisor := cAdvance s.divisor, width := cRight s.width, diff0 := cWrite s.diff0 c.1.1, diff1 := cWrite s.diff1 c.1.2}
      apply corrOne _ s t
      · simp only [flatCorrectionLocalTick,V.phase,cOcc_cons V.width,ite_true,cBit_view V.block,cBit_view V.trial,cBit_view V.divisor]
        rfl
      · exact ⟨rfl,cAdvance_view V.block,cAdvance_view V.trial,cAdvance_view V.divisor,
          wordBitView_gather _ _ _ _ V.width,V.outWidth,wordBitView_writeRight _ _ _ V.diff0,
          wordBitView_writeRight _ _ _ V.diff1,V.output⟩
  | back b =>
    let mid : FlatCorrectionLocal := {s with phase := .checkBack b, block := cLeft s.block, trial := cLeft s.trial, divisor := cLeft s.divisor, width := cLeft s.width, diff0 := cLeft s.diff0, diff1 := cLeft s.diff1}
    have E : flatCorrectionLocalTick s=(mid,[]) := by simp only [flatCorrectionLocalTick,V.phase,mid]
    cases ps with
    | nil =>
      have Z : cOcc (cLeft s.diff0)=false := congrFun (wordBitView_probeEmpty _ _ V.diff0) false
      let t : FlatCorrectionLocal := {s with phase := .main (.emit b), block := cRight (cLeft s.block), trial := cRight (cLeft s.trial), divisor := cRight (cLeft s.divisor), width := cRight (cLeft s.width), diff0 := cRight (cLeft s.diff0), diff1 := cRight (cLeft s.diff1)}
      apply corrTwo _ s mid t E
      · simp [flatCorrectionLocalTick,mid,t,Z,reciprocalCorrectionTick]
      · exact ⟨rfl,cRestore_view V.block,cRestore_view V.trial,cRestore_view V.divisor,cRestore_view V.width,
          V.outWidth,cRestore_view V.diff0,cRestore_view V.diff1,V.output⟩
    | cons c ps =>
      have U := wordBitView_moveLeft s.diff0 (ps.map Prod.fst) (rs.map Prod.fst) c.1 V.diff0
      have W := wordBitView_moveLeft s.diff1 (ps.map Prod.snd) (rs.map Prod.snd) c.2 V.diff1
      have O : cOcc (cLeft s.diff0)=true := cOcc_cons U
      let t : FlatCorrectionLocal := {mid with phase := .main (.back b), block := cEraseLeft mid.block, trial := cTakeLeft mid.trial, divisor := cTakeLeft mid.divisor, width := cTakeLeft mid.width}
      apply corrTwo _ s mid t E
      · simp [flatCorrectionLocalTick,mid,t,O,reciprocalCorrectionTick]
      · exact ⟨rfl,cEraseLeft_view V.block H.2,cTakeLeft_view V.trial,cTakeLeft_view V.divisor,cTakeLeft_view V.width,
          V.outWidth,U,W,V.output⟩
  | emit b =>
    have Z := H.1
    change orr=[] at Z
    subst orr
    cases mr with
    | nil =>
      apply corrOne _ s {s with phase := .main .skip}
      · simp [flatCorrectionLocalTick,V.phase,cOcc_nil V.outWidth,reciprocalCorrectionTick]
      · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,V.outWidth,V.diff0,V.diff1,V.output⟩
    | cons m mr =>
      cases rs with
      | nil =>
        apply corrOne _ s {s with phase := .main .bad}
        · simp [flatCorrectionLocalTick,V.phase,cOcc_cons V.outWidth,cOcc_nil V.diff0,reciprocalCorrectionTick]
        · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,V.outWidth,V.diff0,V.diff1,V.output⟩
      | cons c rs =>
        let y := selectReciprocalColumn b c
        let t := {s with phase := .main (.emit b), outWidth := cRight s.outWidth, diff0 := cRight s.diff0, diff1 := cRight s.diff1,output := cWrite s.output y}
        have B : cBit s.diff0=c.1 := cBit_view V.diff0
        have C : cBit s.diff1=c.2 := cBit_view V.diff1
        apply corrOne _ s t
        · rw [flatCorrectionLocalTick,V.phase]
          simp only [cOcc_cons V.outWidth,cOcc_cons V.diff0,ite_true,B,C,reciprocalCorrectionTick]
          cases c
          rfl
        · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,wordBitView_gather _ _ _ _ V.outWidth,
            wordBitView_gather _ _ _ _ V.diff0,wordBitView_gather _ _ _ _ V.diff1,
            wordBitView_writeRight _ _ _ V.output⟩
  | skip =>
    cases rs with
    | nil =>
      apply corrOne _ s {s with phase := .main .erase}
      · simp [flatCorrectionLocalTick,V.phase,cOcc_nil V.diff0,reciprocalCorrectionTick]
      · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,V.outWidth,V.diff0,V.diff1,V.output⟩
    | cons c rs =>
      apply corrOne _ s {s with diff0 := cRight s.diff0,diff1 := cRight s.diff1}
      · simp [flatCorrectionLocalTick,V.phase,cOcc_cons V.diff0,reciprocalCorrectionTick]
      · exact ⟨V.phase,V.block,V.trial,V.divisor,V.width,V.outWidth,wordBitView_gather _ _ _ _ V.diff0,
          wordBitView_gather _ _ _ _ V.diff1,V.output⟩
  | erase =>
    have Z := H.2
    change rs=[] at Z
    subst rs
    let mid : FlatCorrectionLocal := {s with phase := .checkErase,outWidth := cLeft s.outWidth, diff0 := cLeft s.diff0,diff1 := cLeft s.diff1}
    have E : flatCorrectionLocalTick s=(mid,[]) := by simp only [flatCorrectionLocalTick,V.phase,mid]
    cases ps with
    | nil =>
      have O : cOcc (cLeft s.diff0)=false := congrFun (wordBitView_probeEmpty _ _ V.diff0) false
      let t : FlatCorrectionLocal := {s with phase := .main .ready,outWidth := cRight (cLeft s.outWidth), diff0 := cRight (cLeft s.diff0),diff1 := cRight (cLeft s.diff1)}
      apply corrTwo _ s mid t E
      · simp [flatCorrectionLocalTick,mid,t,O,reciprocalCorrectionTick]
      · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,cRestore_view V.outWidth,cRestore_view V.diff0,
          cRestore_view V.diff1,V.output⟩
    | cons c ps =>
      have L := wordBitView_moveLeft s.diff0 (ps.map Prod.fst) [] c.1 V.diff0
      have R := wordBitView_moveLeft s.diff1 (ps.map Prod.snd) [] c.2 V.diff1
      have O : cOcc (cLeft s.diff0)=true := cOcc_cons L
      let t : FlatCorrectionLocal := {s with phase := .main .erase,outWidth := cTakeLeft (cLeft s.outWidth), diff0 := cBlank (cLeft s.diff0),diff1 := cBlank (cLeft s.diff1)}
      apply corrTwo _ s mid t E
      · simp [flatCorrectionLocalTick,mid,t,O,reciprocalCorrectionTick]
      · exact ⟨rfl,V.block,V.trial,V.divisor,V.width,cTakeLeft_view V.outWidth,
          wordBitView_eraseEnd _ _ _ L,wordBitView_eraseEnd _ _ _ R,V.output⟩
  | ready =>
    exact corrOne _ s s (by simp [flatCorrectionLocalTick,V.phase,reciprocalCorrectionTick]) V
  | bad =>
    exact corrOne _ s s (by simp [flatCorrectionLocalTick,V.phase,reciprocalCorrectionTick]) V


theorem flatCorrectionLocalRun (n : Nat) (r : ReciprocalCorrectionState) (s : FlatCorrectionLocal)
    (V : FlatCorrectionView s r) (H : corrSafe r) :
    ∃ t, ChargedSegment flatCorrectionLocalTick s t (execute reciprocalCorrectionTick n r).2 (2*n) ∧
      FlatCorrectionView t (execute reciprocalCorrectionTick n r).1 := by
  induction n generalizing r s with
  | zero => exact ⟨s,⟨0,by omega,rfl⟩,V⟩
  | succ n ih =>
    obtain ⟨m,M,u,E,U⟩ := flatCorrectionStep r s V H
    obtain ⟨t,⟨j,J,F⟩,T⟩ := ih (reciprocalCorrectionTick r).1 u U (corrSafeTick r H)
    refine ⟨t,⟨m+j,by omega,?_⟩,T⟩
    rw [execute_add,E]
    dsimp only
    rw [F]
    rfl

structure FlatReciprocalCorrectionBoard (k : Nat) where
  phase : FlatCorrectionBitPhase
  board : WiredSchoolbookState k (FlatRootReciprocalLane k)
  count : BaseBitPair
  output : BaseBitPair

def flatReciprocalCorrectionRead {k : Nat} (s : FlatReciprocalCorrectionBoard k) : FlatCorrectionLocal :=
  ⟨s.phase,s.board.bank (.inl (.inr 1)),s.board.bank (.inr 4),s.board.bank (.inr 1),
    s.board.bank (.inr 2),s.board.bank (.inr 3),s.board.bank (.inr 6),s.board.bank (.inr 7),s.output⟩

private def correctionInstall {k : Nat} (s : FlatReciprocalCorrectionBoard k) (t : FlatCorrectionLocal) :
    FlatReciprocalCorrectionBoard k :=
  let bank (j : FlatRootReciprocalLane k) :=
    if j=Sum.inl (.inr 1) then t.block else if j=Sum.inr 4 then t.trial
    else if j=Sum.inr 1 then t.divisor else if j=Sum.inr 2 then t.width else if j=Sum.inr 3 then t.outWidth
    else if j=Sum.inr 6 then t.diff0 else if j=Sum.inr 7 then t.diff1 else s.board.bank j
  ⟨t.phase,{s.board with bank := bank},s.count,t.output⟩

/-- The selected strip pairs are existing cleared schoolbook lanes
6 and 7. The caller output remains its original physical pair. -/
def flatReciprocalCorrectionTick {k : Nat} (s : FlatReciprocalCorrectionBoard k) :
    FlatReciprocalCorrectionBoard k × List Bool :=
  let t := flatCorrectionLocalTick (flatReciprocalCorrectionRead s)
  (correctionInstall s t.1,t.2)

private theorem flatReciprocalCorrectionProjection {k : Nat} (s : FlatReciprocalCorrectionBoard k) :
    let t := flatReciprocalCorrectionTick s
    (flatReciprocalCorrectionRead t.1,t.2)=flatCorrectionLocalTick (flatReciprocalCorrectionRead s) := by
  rfl

private theorem flatReciprocalCorrectionSim {k : Nat} (n : Nat) (s : FlatReciprocalCorrectionBoard k) :
    let t := execute flatReciprocalCorrectionTick n s
    (flatReciprocalCorrectionRead t.1,t.2)=execute flatCorrectionLocalTick n (flatReciprocalCorrectionRead s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have M := flatReciprocalCorrectionProjection s
    have E := ih (flatReciprocalCorrectionTick s).1
    rw [execute.eq_2,execute.eq_2]
    have X := congrArg Prod.fst M
    have Y := congrArg Prod.snd M
    dsimp only at E ⊢
    rw [Y,← X]
    have U := congrArg Prod.fst E
    have V := congrArg Prod.snd E
    exact Prod.ext U (congrArg (List.append (flatCorrectionLocalTick (flatReciprocalCorrectionRead s)).2) V)

structure FlatReciprocalCorrectionKeep {k : Nat} (s t : FlatReciprocalCorrectionBoard k) : Prop where
  count : t.count=s.count
  stack : t.board.stack=s.board.stack
  depth : t.board.depth=s.board.depth
  other : ∀ j, j≠.inl (.inr 1) → j≠.inr 4 → j≠.inr 1 → j≠.inr 2 → j≠.inr 3 → j≠.inr 6 → j≠.inr 7 →
    t.board.bank j=s.board.bank j

private theorem flatReciprocalCorrectionKeepRun {k : Nat} (n : Nat) (s : FlatReciprocalCorrectionBoard k) :
    FlatReciprocalCorrectionKeep s (execute flatReciprocalCorrectionTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have A : FlatReciprocalCorrectionKeep s (flatReciprocalCorrectionTick s).1 := by
      refine ⟨rfl,rfl,rfl,fun j N₀ N₁ N₂ N₃ N₄ N₅ N₆ => ?_⟩
      simp only [flatReciprocalCorrectionTick,correctionInstall,N₀,N₁,N₂,N₃,N₄,N₅,N₆,ite_false]
    have B := ih (flatReciprocalCorrectionTick s).1
    exact ⟨B.count.trans A.count,B.stack.trans A.stack,B.depth.trans A.depth,
      fun j n₀ n₁ n₂ n₃ n₄ n₅ n₆ => (B.other j n₀ n₁ n₂ n₃ n₄ n₅ n₆).trans (A.other j n₀ n₁ n₂ n₃ n₄ n₅ n₆)⟩

/-- Physical linkage for every prefix, not merely a separate computed
residue. The observed outputs are exactly those emitted by the original
program at the corresponding reference prefix. -/
theorem flatReciprocalCorrectionBoardRun {k : Nat} (n : Nat) (s : FlatReciprocalCorrectionBoard k)
    (r : ReciprocalCorrectionState) (V : FlatCorrectionView (flatReciprocalCorrectionRead s) r) (H : corrSafe r) :
    ∃ t, ChargedSegment flatReciprocalCorrectionTick s t (execute reciprocalCorrectionTick n r).2 (2*n) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead t) (execute reciprocalCorrectionTick n r).1 ∧
      FlatReciprocalCorrectionKeep s t := by
  obtain ⟨u,⟨j,J,U⟩,Q⟩ := flatCorrectionLocalRun n r (flatReciprocalCorrectionRead s) V H
  let t := (execute flatReciprocalCorrectionTick j s).1
  have E := flatReciprocalCorrectionSim j s
  rw [U] at E
  have P : flatReciprocalCorrectionRead t=u := congrArg Prod.fst E
  have O : (execute flatReciprocalCorrectionTick j s).2=(execute reciprocalCorrectionTick n r).2 :=
    congrArg Prod.snd E
  exact ⟨t,⟨j,J,Prod.ext rfl O⟩,by rw [P]; exact Q,flatReciprocalCorrectionKeepRun _ _⟩

def flatReciprocalCorrectionEnter {k : Nat} :
    FlatReciprocalTrialState k → Option (FlatReciprocalCorrectionBoard k)
  | .correction b count output => some ⟨.main (.scan false false),b,count,output⟩
  | _ => none

structure FlatReciprocalCorrectionInput {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (block trial divisor width outWidth past : List Bool) : Prop where
  phase : s.phase=.main (.scan false false)
  block : WordBitView (s.board.bank (.inl (.inr 1))) ⟨[],block⟩
  trial : WordBitView (s.board.bank (.inr 4)) ⟨[],trial⟩
  divisor : WordBitView (s.board.bank (.inr 1)) ⟨[],divisor⟩
  width : WordBitView (s.board.bank (.inr 2)) ⟨[],width⟩
  outWidth : WordBitView (s.board.bank (.inr 3)) ⟨[],outWidth⟩
  clear0 : WordBitView (s.board.bank (.inr 6)) ⟨[],[]⟩
  clear1 : WordBitView (s.board.bank (.inr 7)) ⟨[],[]⟩
  output : WordBitView s.output ⟨past,[]⟩

theorem flatReciprocalCorrectionPrefix {k : Nat} {s : FlatReciprocalCorrectionBoard k}
    {block trial divisor width outWidth past : List Bool}
    (I : FlatReciprocalCorrectionInput s block trial divisor width outWidth past)
    (Len : block.length=width.length) (n : Nat) :
    let r := reciprocalCorrectionInput block trial divisor width outWidth past
    ∃ t, ChargedSegment flatReciprocalCorrectionTick s t (execute reciprocalCorrectionTick n r).2 (2*n) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead t) (execute reciprocalCorrectionTick n r).1 ∧
      FlatReciprocalCorrectionKeep s t :=
  flatReciprocalCorrectionBoardRun n s _
    ⟨I.phase,I.block,I.trial,I.divisor,I.width,I.outWidth,I.clear0,I.clear1,I.output⟩ ⟨rfl,rfl,Len⟩

theorem mountedToomFlatReciprocalCorrection {k : Nat} {p mu : Nat} {s : FlatReciprocalCorrectionBoard k}
    {block trial divisor width outWidth past : List Bool}
    (I : FlatReciprocalCorrectionInput s block trial divisor width outWidth past)
    (Len : block.length=width.length) (Small : outWidth.length+1≤width.length) (P : 0<p)
    (O : p≤2^outWidth.length) (D : represented id divisor=p)
    (Cert : ReciprocalCertificate p width.length mu)
    (Trial : represented id trial=(represented id block*mu/2^width.length)*p) :
    let bits := canonicalBits outWidth.length (represented id block%p)
    ∃ t, ChargedSegment flatReciprocalCorrectionTick s t bits (2*(4*width.length+5)) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead t) (reciprocalCorrectionOutput trial divisor width outWidth past bits) ∧
      FlatReciprocalCorrectionKeep s t := by
  intro bits
  have A := flatReciprocalCorrectionPrefix I Len (4*width.length+5)
  have Ref := mountedReciprocalCorrectionFromValue block trial divisor width outWidth past Len Small P O D Cert Trial
  dsimp only at A Ref
  rw [Ref] at A
  exact A

private theorem corrSafeExecute (r : ReciprocalCorrectionState) (n : Nat) (H : corrSafe r) :
    corrSafe (execute reciprocalCorrectionTick n r).1 := by
  induction n generalizing r with
  | zero => exact H
  | succ n ih => exact ih _ (corrSafeTick r H)

/-- Inspect an actual intermediate bit board and continue executing
that very board, with no reset between the two receipts. -/
theorem flatReciprocalCorrectionSplitAt {k : Nat} {s : FlatReciprocalCorrectionBoard k}
    {block trial divisor width outWidth past : List Bool}
    (I : FlatReciprocalCorrectionInput s block trial divisor width outWidth past)
    (Len : block.length=width.length) (n m : Nat) :
    let r := reciprocalCorrectionInput block trial divisor width outWidth past
    let x := execute reciprocalCorrectionTick n r
    let y := execute reciprocalCorrectionTick m x.1
    ∃ middle out, ChargedSegment flatReciprocalCorrectionTick s middle x.2 (2*n) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead middle) x.1 ∧
      ChargedSegment flatReciprocalCorrectionTick middle out y.2 (2*m) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead out) y.1 ∧
      FlatReciprocalCorrectionKeep middle out ∧ FlatReciprocalCorrectionKeep s middle := by
  intro r x y
  obtain ⟨mid,A,V,K⟩ := flatReciprocalCorrectionPrefix I Len n
  have H : corrSafe x.1 := corrSafeExecute r n ⟨rfl,rfl,Len⟩
  obtain ⟨out,B,W,L⟩ := flatReciprocalCorrectionBoardRun m mid x.1 V H
  exact ⟨mid,out,A,V,B,W,L,K⟩


theorem flatReciprocalCorrectionContinue {k : Nat} {s middle : FlatReciprocalCorrectionBoard k}
    {block trial divisor width outWidth past : List Bool}
    (I : FlatReciprocalCorrectionInput s block trial divisor width outWidth past)
    (Len : block.length=width.length) (n m : Nat)
    (V : FlatCorrectionView (flatReciprocalCorrectionRead middle)
      (execute reciprocalCorrectionTick n (reciprocalCorrectionInput block trial divisor width outWidth past)).1) :
    let x := execute reciprocalCorrectionTick n (reciprocalCorrectionInput block trial divisor width outWidth past)
    let y := execute reciprocalCorrectionTick m x.1
    ∃ t, ChargedSegment flatReciprocalCorrectionTick middle t y.2 (2*m) ∧
      FlatCorrectionView (flatReciprocalCorrectionRead t) y.1 ∧ FlatReciprocalCorrectionKeep middle t := by
  intro x y
  have E : corrSafe (reciprocalCorrectionInput block trial divisor width outWidth past) := ⟨rfl,rfl,Len⟩
  have _ := I.phase
  exact flatReciprocalCorrectionBoardRun m middle x.1 V (corrSafeExecute _ _ E)

theorem flatReciprocalCorrectionKeepTrans {k : Nat} {s t u : FlatReciprocalCorrectionBoard k}
    (A : FlatReciprocalCorrectionKeep s t) (B : FlatReciprocalCorrectionKeep t u) :
    FlatReciprocalCorrectionKeep s u :=
  ⟨B.count.trans A.count,B.stack.trans A.stack,B.depth.trans A.depth,
    fun j n₀ n₁ n₂ n₃ n₄ n₅ n₆ => (B.other j n₀ n₁ n₂ n₃ n₄ n₅ n₆).trans (A.other j n₀ n₁ n₂ n₃ n₄ n₅ n₆)⟩


theorem flatReciprocalCorrectionReadyIdle {k : Nat} (s : FlatReciprocalCorrectionBoard k)
    (Q : s.phase=.main .ready) : flatReciprocalCorrectionTick s=(s,[]) := by
  have E : flatCorrectionLocalTick (flatReciprocalCorrectionRead s)=(flatReciprocalCorrectionRead s,[]) := by
    have H : (flatReciprocalCorrectionRead s).phase=.main .ready := Q
    simp only [flatCorrectionLocalTick,H]
  unfold flatReciprocalCorrectionTick
  rw [E]
  have F : (correctionInstall s (flatReciprocalCorrectionRead s)).board.bank=s.board.bank := by
    funext j
    unfold correctionInstall
    dsimp only [flatReciprocalCorrectionRead]
    repeat' first | (split; next h => rw [h]) | rfl
  change ({s with board := {s.board with bank := (correctionInstall s (flatReciprocalCorrectionRead s)).board.bank}},[]) = _
  rw [F]

end PrimeFieldTapeLedger.ReducedAddTape
