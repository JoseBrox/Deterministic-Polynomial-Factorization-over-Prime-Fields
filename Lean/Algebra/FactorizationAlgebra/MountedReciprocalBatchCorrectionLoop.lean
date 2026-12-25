import FactorizationAlgebra.MountedReciprocalBatchCorrection

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Proof-only view of the ordered residue word. Runtime count and
boundaries come from the physical readers, not these lists. -/
def batchCorrectionResidueBits (p w ow : Nat) : Nat → List Bool → List Bool
  | 0,_ => []
  | m+1,x =>
    canonicalBits ow (represented id (paddedWindow w x)%p)++
      batchCorrectionResidueBits p w ow m (x.drop w)

def batchCorrectionTrials (p mu w m : Nat) (x v : List Bool) : Prop :=
  ∀ i<m, represented id (paddedWindow w (v.drop (i*w)))=
    (represented id (paddedWindow w (x.drop (i*w)))*mu/2^w)*p

private theorem batchCorrectionTrialsTail {p mu w m : Nat} {x v : List Bool}
    (H : batchCorrectionTrials p mu w (m+1) x v) :
    batchCorrectionTrials p mu w m (x.drop w) (v.drop w) := by
  intro i C
  have E := H (i+1) (by omega)
  simpa only [List.drop_drop,Nat.succ_mul,Nat.add_comm] using E

inductive BatchCorrectionLoopState (k : Nat) (Lane : Type) where
  | rewindCount (phase : FlatBaseWipeLanePhase) (s : FlatAttachedRadixState k Lane)
  | choose (s : FlatAttachedRadixState k Lane)
  | slot (s : BatchCorrectionSlotState k Lane)
  | clear (s : BatchCorrectionClearState k Lane)
  | done (s : FlatAttachedRadixState k Lane)
  | bad (s : FlatAttachedRadixState k Lane)

private def batchLoopUpdate {k : Nat} {Lane : Type} [DecidableEq Lane]
    (j : Lane) (s : FlatAttachedRadixState k Lane) (v : BaseBitPair) :
    FlatAttachedRadixState k Lane :=
  {s with bank:=fun i => if i=j then v else s.bank i}

private def batchLoopAdvance {k : Nat} {Lane : Type} [DecidableEq Lane]
    (count : Lane) (s : FlatAttachedRadixState k Lane) : FlatAttachedRadixState k Lane :=
  batchLoopUpdate count s (wordBitKeep (s.bank count) .right)

private def batchLoopSlotDone {k : Nat} {Lane : Type} : BatchCorrectionSlotState k Lane → Bool
  | .work s => match s.phase with | .main .ready => true | _ => false
  | _ => false

private def batchLoopClearStart {k : Nat} {Lane : Type} :
    BatchCorrectionSlotState k Lane → BatchCorrectionLoopState k Lane
  | .work s => .clear (.start s)
  | s => .slot s

private def batchLoopClearDone {k : Nat} {Lane : Type} : BatchCorrectionClearState k Lane → Bool
  | .erase .ready _ => true
  | _ => false

def batchCorrectionLoopAgain {k : Nat} {Lane : Type}
    (s : BatchCorrectionBoard k Lane) : FlatAttachedRadixState k Lane :=
  ⟨.copy,s.bank,s.stack,s.depth⟩

private def batchLoopClearExit {k : Nat} {Lane : Type} :
    BatchCorrectionClearState k Lane → BatchCorrectionLoopState k Lane
  | .erase _ s => .choose (batchCorrectionLoopAgain s)
  | s => .clear s

/-- The sole logical iteration counter is an occupied bit pair.
True advances it by one. Blank ends without touching the bank.
An occupied false is malformed, not an exhausted count. -/
def batchCorrectionLoopTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) :
    BatchCorrectionLoopState k Lane → BatchCorrectionLoopState k Lane × List Bool
  | .rewindCount .ready s => (.choose s,[])
  | .rewindCount p s =>
    let t := flatBaseWipeLaneTick ⟨p,s.bank count⟩
    (.rewindCount t.1.phase (batchLoopUpdate count s t.1.pair),t.2)
  | .choose s =>
    if (s.bank count false).current then
      if (s.bank count true).current then (.slot (.copy false (batchLoopAdvance count s)),[])
      else (.bad s,[])
    else (.done s,[])
  | .slot s =>
    if batchLoopSlotDone s then (batchLoopClearStart s,[])
    else let v := batchCorrectionSlotTick b s; (.slot v.1,v.2)
  | .clear s =>
    if batchLoopClearDone s then (batchLoopClearExit s,[])
    else let v := batchCorrectionClearTick (b 6) s; (.clear v.1,v.2)
  | s => (s,[])

theorem batchCorrectionLoopBlank {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : FlatAttachedRadixState k Lane)
    (H : (s.bank count false).current=false) :
    batchCorrectionLoopTick b count (.choose s)=(.done s,[]) := by
  simp only [batchCorrectionLoopTick,H,Bool.false_eq_true,ite_false]

theorem batchCorrectionLoopBad {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : FlatAttachedRadixState k Lane)
    (Occ : (s.bank count false).current=true) (Bit : (s.bank count true).current=false) :
    batchCorrectionLoopTick b count (.choose s)=(.bad s,[]) := by
  simp only [batchCorrectionLoopTick,Occ,Bit,Bool.false_eq_true,ite_true,ite_false]

private theorem batchLoopSlotIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionSlotState k Lane) (H : batchLoopSlotDone s=true) :
    batchCorrectionSlotTick b s=(s,[]) := by
  cases s with
  | copy => contradiction
  | work s =>
    rcases s with ⟨ph,bank,stack,depth⟩
    have Phase : ph=.main .ready := by
      cases ph with
      | main ph => cases ph <;> first | contradiction | rfl
      | checkBack => contradiction
      | checkErase => contradiction
    cases Phase
    have B : (fun j => if j=b 5 then bank (b 5) else if j=b 6 then bank (b 6) else
        if j=b 4 then bank (b 4) else if j=b 2 then bank (b 2) else if j=b 3 then bank (b 3) else
        if j=b 7 then bank (b 7) else if j=b 8 then bank (b 8) else if j=b 9 then bank (b 9) else bank j)=bank := by
      funext j
      repeat' first | (split; next h => rw [h]) | rfl
    change ((BatchCorrectionSlotState.work ⟨.main .ready,(fun j =>
      if j=b 5 then bank (b 5) else if j=b 6 then bank (b 6) else if j=b 4 then bank (b 4) else
      if j=b 2 then bank (b 2) else if j=b 3 then bank (b 3) else if j=b 7 then bank (b 7) else
      if j=b 8 then bank (b 8) else if j=b 9 then bank (b 9) else bank j),stack,depth⟩),[]) =
      (.work ⟨.main .ready,bank,stack,depth⟩,[])
    rw [B]

private theorem batchLoopClearIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : BatchCorrectionClearState k Lane) (H : batchLoopClearDone s=true) :
    batchCorrectionClearTick q s=(s,[]) := by
  cases s with
  | start => contradiction
  | erase p s =>
    cases p <;> try contradiction
    rcases s with ⟨p,bank,stack,depth⟩
    have B : (fun j => if j=q then bank q else bank j)=bank := by
      funext j
      split <;> rename_i E
      · rw [E]
      · rfl
    change ((BatchCorrectionClearState.erase .ready ⟨p,(fun j => if j=q then bank q else bank j),stack,depth⟩),[]) =
      (.erase .ready ⟨p,bank,stack,depth⟩,[])
    rw [B]

private theorem batchLoopIdleRun {A : Type} (f : A → A × List Bool) (a : A) (H : f a=(a,[])) (n : Nat) :
    execute f n a=(a,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

/-- Route an emitting segment up to its first idle endpoint. The
purely stationary handoff charges one tick without losing output. -/
private theorem batchLoopRoute {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (done : A → Bool) (stay exit : A → B)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (advance : ∀ a, done a=false → g (stay a)=(stay (f a).1,(f a).2))
    (switch : ∀ a, done a=true → g (stay a)=(exit a,[]))
    {start stop : A} {n : Nat} {bits : List Bool} (Run : execute f n start=(stop,bits)) (Done : done stop=true) :
    ChargedSegment g (stay start) (exit stop) bits (n+1) := by
  induction n generalizing start bits with
  | zero =>
    cases Run
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,switch _ Done,List.nil_append]⟩
  | succ n ih =>
    cases D : done start with
    | true =>
      rw [batchLoopIdleRun _ _ (idle _ D)] at Run
      cases Run
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,switch _ D,List.nil_append]⟩
    | false =>
      let out := (execute f n (f start).1).2
      have RHead : (execute f n (f start).1).1=stop := congrArg Prod.fst Run
      obtain ⟨m,M,F⟩ := ih (Prod.ext RHead (rfl : (execute f n (f start).1).2=out))
      have Trace : (f start).2++out=bits := congrArg Prod.snd Run
      refine ⟨m+1,by omega,?_⟩
      simp only [execute.eq_2,advance _ D,F]
      exact congrArg (Prod.mk (exit stop)) Trace

private theorem batchLoopSlotRoute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane)
    {s : FlatAttachedRadixState k Lane} {t : BatchCorrectionBoard k Lane}
    {bits : List Bool} {n : Nat}
    (Run : ChargedSegment (batchCorrectionSlotTick b) (.copy false s) (.work t) bits n)
    (Ready : t.phase=.main .ready) :
    ChargedSegment (batchCorrectionLoopTick b count) (.slot (.copy false s)) (.clear (.start t)) bits (n+1) := by
  obtain ⟨j,J,R⟩ := Run
  have D : batchLoopSlotDone (.work t)=true := by simp only [batchLoopSlotDone,Ready]
  obtain ⟨u,U,E⟩ := batchLoopRoute (batchCorrectionSlotTick b) (batchCorrectionLoopTick b count)
    batchLoopSlotDone .slot batchLoopClearStart (batchLoopSlotIdle b)
    (fun p H => by simp only [batchCorrectionLoopTick,H,Bool.false_eq_true,ite_false])
    (fun p H => by simp only [batchCorrectionLoopTick,H,ite_true]) R D
  exact ⟨u,by omega,E⟩

private theorem batchLoopClearRoute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) {s t : BatchCorrectionBoard k Lane} {n : Nat}
    (Run : ChargedSegment (batchCorrectionClearTick (b 6)) (.start s) (.erase .ready t) [] n) :
    ChargedSegment (batchCorrectionLoopTick b count) (.clear (.start s)) (.choose (batchCorrectionLoopAgain t)) [] (n+1) := by
  obtain ⟨j,J,R⟩ := Run
  obtain ⟨u,U,E⟩ := toomChargedRoute (batchCorrectionClearTick (b 6)) (batchCorrectionLoopTick b count)
    batchLoopClearDone .clear batchLoopClearExit (batchLoopClearIdle (b 6))
    (fun p H => by simp only [batchCorrectionLoopTick,H,Bool.false_eq_true,ite_false])
    (fun p H => by simp only [batchCorrectionLoopTick,H,ite_true]) R rfl
  exact ⟨u,by omega,E⟩

structure BatchCorrectionLoopReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (m : Nat) (s t : FlatAttachedRadixState k Lane)
    (x v pre preV div w ow past countPre bits : List Bool) : Prop where
  physical : ChargedSegment (batchCorrectionLoopTick b count) (.choose s) (.done t) bits (m*(16*w.length+26)+1)
  working : BatchCorrectionSlotInput b t (x.drop (m*w.length)) (v.drop (m*w.length))
    ((x.take (m*w.length)).reverse++pre) ((v.take (m*w.length)).reverse++preV) div w ow (bits.reverse++past)
  countDone : WordBitView (t.bank count) ⟨List.replicate m true++countPre,[]⟩
  append : ∀ j, (t.bank (b 9) j).left=bits.reverse.map (fun x => wordBitCode x j)++(s.bank (b 9) j).left
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠count → (∀ i, j≠b i) → t.bank j=s.bank j

set_option maxHeartbeats 2500000 in
/-- Each real mark pays for one original two-copy correction with
scratch clearing. Neither original stream nor the accumulated output
rewinds during the loop. The arithmetic premise is only the exact
per-slot relation of the two received product streams. -/
theorem mountedReciprocalBatchCorrectionLoop {k : Nat} {Lane : Type} [DecidableEq Lane]
    {p mu : Nat} (b : BatchCorrectionWires Lane) (count : Lane) (N : ∀ i, b i≠count)
    (m : Nat) (s : FlatAttachedRadixState k Lane) (x v pre preV div w ow past countPre : List Bool)
    (I : BatchCorrectionSlotInput b s x v pre preV div w ow past)
    (Marks : WordBitView (s.bank count) ⟨countPre,List.replicate m true⟩)
    (Small : ow.length+1≤w.length) (P : 0<p) (O : p≤2^ow.length)
    (D : represented id div=p) (Cert : ReciprocalCertificate p w.length mu)
    (Valid : batchCorrectionTrials p mu w.length m x v) :
    let bits := batchCorrectionResidueBits p w.length ow.length m x
    ∃ t, BatchCorrectionLoopReceipt b count m s t x v pre preV div w ow past countPre bits := by
  induction m generalizing s x v pre preV past countPre with
  | zero =>
    intro bits
    change ∃ t, BatchCorrectionLoopReceipt b count 0 s t x v pre preV div w ow past countPre []
    have E := batchCorrectionLoopBlank b count s (Marks.current false)
    refine ⟨s,⟨⟨1,by omega,by simp only [execute.eq_2,E,execute.eq_1,List.nil_append]⟩,?_,Marks,
      fun _ => rfl,rfl,rfl,fun _ _ _ => rfl⟩⟩
    simpa only [Nat.zero_mul,List.drop_zero,List.take_zero,List.reverse_nil,List.nil_append] using I
  | succ m ih =>
    intro bits
    let a := batchLoopAdvance count s
    have C₀ : (s.bank count false).current=true := Marks.current false
    have C₁ : (s.bank count true).current=true := Marks.current true
    have Go : ChargedSegment (batchCorrectionLoopTick b count) (.choose s) (.slot (.copy false a)) [] 1 :=
      ⟨1,Nat.le_refl _,by simp only [execute.eq_2,batchCorrectionLoopTick,C₀,C₁,ite_true,a,execute.eq_1,List.nil_append]⟩
    have Ak (j : Lane) (K : j≠count) : a.bank j=s.bank j := by simp only [a,batchLoopAdvance,batchLoopUpdate,ite_eq_right K]
    have IM : WordBitView (a.bank count) ⟨true::countPre,List.replicate m true⟩ := by
      simpa only [a,batchLoopAdvance,batchLoopUpdate,ite_true] using
        wordBitView_gather (s.bank count) countPre (List.replicate m true) true Marks
    have A : BatchCorrectionSlotInput b a x v pre preV div w ow past :=
      ⟨I.phase,(Ak _ (N 0)).symm ▸ I.raw,(Ak _ (N 1)).symm ▸ I.trial,(Ak _ (N 2)).symm ▸ I.width,
        (Ak _ (N 3)).symm ▸ I.outWidth,(Ak _ (N 4)).symm ▸ I.divisor,(Ak _ (N 5)).symm ▸ I.blankX,
        (Ak _ (N 6)).symm ▸ I.blankV,(Ak _ (N 7)).symm ▸ I.diff0,(Ak _ (N 8)).symm ▸ I.diff1,
        (Ak _ (N 9)).symm ▸ I.output⟩
    have V : represented id (paddedWindow w.length v)=
        (represented id (paddedWindow w.length x)*mu/2^w.length)*p := by
      simpa only [Nat.zero_mul,List.drop_zero] using Valid 0 (Nat.zero_lt_succ m)
    obtain ⟨t,R⟩ := mountedReciprocalBatchCorrectionSlot A Small P O D Cert V
    have S := batchLoopSlotRoute b count R.physical R.returned.phase
    let y := paddedWindow w.length v
    have L : y.length=w.length := paddedWindowLength _ _
    have TV : WordBitView (t.bank (b 6)) ⟨[],y⟩ := R.returned.trial
    obtain ⟨clean,K,Blank,Stack,Depth,Keep⟩ := mountedReciprocalBatchCorrectionClear (b 6) t y R.returned.phase TV
    rw [L] at K
    have Clear := batchLoopClearRoute b count K
    let next := batchCorrectionLoopAgain clean
    have Kp (j : Fin 10) (J : j≠6) : next.bank (b j)=t.bank (b j) := Keep _ (fun E => J (b.injective E))
    let digit := canonicalBits ow.length (represented id (paddedWindow w.length x)%p)
    have Next : BatchCorrectionSlotInput b next (x.drop w.length) (v.drop w.length)
        ((x.take w.length).reverse++pre) ((v.take w.length).reverse++preV) div w ow (digit.reverse++past) :=
      ⟨rfl,(Kp 0 (by decide)).symm ▸ R.raw,(Kp 1 (by decide)).symm ▸ R.trial,
        (Kp 2 (by decide)).symm ▸ R.returned.width,(Kp 3 (by decide)).symm ▸ R.returned.outWidth,
        (Kp 4 (by decide)).symm ▸ R.returned.divisor,(Kp 5 (by decide)).symm ▸ R.returned.block,Blank,
        (Kp 7 (by decide)).symm ▸ R.returned.diff0,(Kp 8 (by decide)).symm ▸ R.returned.diff1,
        (Kp 9 (by decide)).symm ▸ R.returned.output⟩
    have NM : WordBitView (next.bank count) ⟨true::countPre,List.replicate m true⟩ := by
      change WordBitView (clean.bank count) _
      rw [Keep _ (N 6).symm,R.other _ (fun i => (N i).symm)]
      exact IM
    obtain ⟨out,F⟩ := ih next _ _ _ _ _ _ Next NM (batchCorrectionTrialsTail Valid)
    obtain ⟨ticks,Bnd,E⟩ := (((Go.join S).join Clear).join F.physical)
    refine ⟨out,⟨⟨ticks,?_,?_⟩,?_,?_,?_,F.stack.trans (Stack.trans R.stack),
      F.depth.trans (Depth.trans R.depth),?_⟩⟩
    · rw [Nat.succ_mul]
      omega
    · simpa only [bits,batchCorrectionResidueBits,digit,List.nil_append,List.append_nil] using E
    · have R' := F.working
      rw [List.drop_drop,List.drop_drop] at R'
      dsimp only [bits]
      rw [Nat.succ_mul,Nat.add_comm (m*w.length),List.take_add,List.take_add,
        List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc,batchCorrectionResidueBits,
        List.reverse_append,List.append_assoc]
      exact R'
    · simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using F.countDone
    · intro j
      dsimp only [bits]
      rw [batchCorrectionResidueBits,List.reverse_append,List.map_append,List.append_assoc,F.append,
        Kp 9 (by decide),R.append,Ak _ (N 9)]
    · intro j J Oth
      exact (F.other j J Oth).trans ((Keep j (Oth 6)).trans ((R.other j Oth).trans (Ak j J)))


private def batchCountReady (p : FlatBaseWipeLanePhase) : Bool :=
  match p with | .ready => true | _ => false

private def batchCountRewindTick {k : Nat} {Lane : Type} [DecidableEq Lane] (count : Lane)
    (s : FlatBaseWipeLanePhase × FlatAttachedRadixState k Lane) :
    (FlatBaseWipeLanePhase × FlatAttachedRadixState k Lane) × List Bool :=
  let v := flatBaseWipeLaneTick ⟨s.1,s.2.bank count⟩
  ((v.1.phase,batchLoopUpdate count s.2 v.1.pair),v.2)

private theorem batchCountRewindIdle {k : Nat} {Lane : Type} [DecidableEq Lane] (count : Lane)
    (s : FlatBaseWipeLanePhase × FlatAttachedRadixState k Lane) (H : batchCountReady s.1=true) :
    batchCountRewindTick count s=(s,[]) := by
  rcases s with ⟨p,s⟩
  cases p <;> try contradiction
  have B : (fun j => if j=count then s.bank count else s.bank j)=s.bank := by
    funext j
    split <;> rename_i E
    · rw [E]
    · rfl
  rcases s with ⟨p,bank,stack,depth⟩
  change ((FlatBaseWipeLanePhase.ready,(⟨p,(fun j => if j=count then bank count else bank j),stack,depth⟩ :
    FlatAttachedRadixState k Lane)),[]) = ((.ready,⟨p,bank,stack,depth⟩),[])
  rw [B]

private theorem batchCountRewindLift {k : Nat} {Lane : Type} [DecidableEq Lane] (count : Lane)
    (n : Nat) (p : FlatBaseWipeLanePhase) (s : FlatAttachedRadixState k Lane) :
    let t := execute flatBaseWipeLaneTick n ⟨p,s.bank count⟩
    ∃ out, execute (batchCountRewindTick count) n (p,s)=((t.1.phase,out),t.2) ∧
      out.bank count=t.1.pair ∧ out.phase=s.phase ∧ out.stack=s.stack ∧ out.depth=s.depth ∧
      ∀ j, j≠count → out.bank j=s.bank j := by
  induction n generalizing p s with
  | zero => exact ⟨s,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let t := flatBaseWipeLaneTick ⟨p,s.bank count⟩
    let s' := batchLoopUpdate count s t.1.pair
    have H : s'.bank count=t.1.pair := by simp only [s',batchLoopUpdate,ite_true]
    obtain ⟨r,R,V,Ph,S,D,K⟩ := ih t.1.phase s'
    rw [H] at R V
    have E : (⟨t.1.phase,t.1.pair⟩ : FlatBaseWipeLane)=t.1 := by cases t.1; rfl
    rw [E] at R V
    refine ⟨r,?_,V,Ph,S,D,fun j N => (K j N).trans ?_⟩
    · simp only [execute.eq_2,batchCountRewindTick]
      change (_,t.2++(execute (batchCountRewindTick count) n (t.1.phase,s')).2)=_
      rw [R]
    · simp only [s',batchLoopUpdate,ite_eq_right N]

structure BatchCorrectionCountRewind {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (m : Nat) (s ready : FlatAttachedRadixState k Lane) : Prop where
  physical : ChargedSegment (batchCorrectionLoopTick b count) (.rewindCount .rewindStart s) (.choose ready) [] (m+3)
  countReady : WordBitView (ready.bank count) ⟨[],List.replicate m true⟩
  phase : ready.phase=s.phase
  stack : ready.stack=s.stack
  depth : ready.depth=s.depth
  other : ∀ j, j≠count → ready.bank j=s.bank j

set_option maxHeartbeats 1300000 in
/-- Reuse the exact spent high-pass count once. This is measured
movement of that count pair only, not a fresh mounted marker word. -/
theorem mountedReciprocalBatchCorrectionCountRewind {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (m : Nat) (s : FlatAttachedRadixState k Lane)
    (M : WordBitView (s.bank count) ⟨List.replicate m true,[]⟩) :
    ∃ ready, BatchCorrectionCountRewind b count m s ready := by
  obtain ⟨moved,E,V⟩ := flatBaseWipeRewindRun _ _ M
  rw [List.length_replicate] at E
  have E' := batchCountRewindLift count (m+2) .rewindStart s
  rw [E] at E'
  obtain ⟨ready,R,Q,Ph,S,D,K⟩ := E'
  have A := toomChargedRoute (batchCountRewindTick count) (batchCorrectionLoopTick b count)
    (fun p => batchCountReady p.1) (fun p => .rewindCount p.1 p.2) (fun p => .choose p.2)
    (batchCountRewindIdle count)
    (by rintro ⟨p,t⟩ H; cases p <;> first | contradiction | rfl)
    (by rintro ⟨p,t⟩ H; cases p <;> first | contradiction | rfl) R rfl
  exact ⟨ready,⟨A,by rw [Q]; simpa only [List.reverse_replicate] using V,Ph,S,D,K⟩⟩


inductive BatchCorrectionEgressState (k : Nat) (Lane : Type) where
  | loop (s : BatchCorrectionLoopState k Lane)
  | rewind (phase : FlatBaseWipeLanePhase) (s : FlatAttachedRadixState k Lane)
  | ready (s : FlatAttachedRadixState k Lane)

private def batchEgressLoopDone {k : Nat} {Lane : Type} : BatchCorrectionLoopState k Lane → Bool
  | .done _ => true
  | _ => false

private def batchEgressLoopExit {k : Nat} {Lane : Type} :
    BatchCorrectionLoopState k Lane → BatchCorrectionEgressState k Lane
  | .done s => .rewind .rewindStart s
  | s => .loop s

/-- Only the resident output pair rewinds. Its earlier parked
prefix stays part of that same word, before the appended residues. -/
def batchCorrectionEgressTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) :
    BatchCorrectionEgressState k Lane → BatchCorrectionEgressState k Lane × List Bool
  | .loop s =>
    if batchEgressLoopDone s then (batchEgressLoopExit s,[])
    else let v := batchCorrectionLoopTick b count s; (.loop v.1,v.2)
  | .rewind .ready s => (.ready s,[])
  | .rewind p s =>
    let v := batchCountRewindTick (b 9) (p,s)
    (.rewind v.1.1 v.1.2,v.2)
  | s@(.ready _) => (s,[])

private theorem batchEgressLoopIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : BatchCorrectionLoopState k Lane)
    (H : batchEgressLoopDone s=true) : batchCorrectionLoopTick b count s=(s,[]) := by
  cases s <;> first | contradiction | rfl

structure BatchCorrectionOutputRewind {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s out : FlatAttachedRadixState k Lane)
    (past bits : List Bool) : Prop where
  physical : ChargedSegment (batchCorrectionEgressTick b count) (.rewind .rewindStart s) (.ready out) []
    (past.length+bits.length+3)
  output : WordBitView (out.bank (b 9)) ⟨[],past.reverse++bits⟩
  phase : out.phase=s.phase
  stack : out.stack=s.stack
  depth : out.depth=s.depth
  other : ∀ j, j≠b 9 → out.bank j=s.bank j

private theorem batchCorrectionEgressWipe {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : FlatAttachedRadixState k Lane)
    (p : FlatBaseWipeLanePhase) (n : Nat) (moved : BaseBitPair)
    (E : execute flatBaseWipeLaneTick n ⟨p,s.bank (b 9)⟩=(⟨.ready,moved⟩,[])) :
    ∃ out, ChargedSegment (batchCorrectionEgressTick b count) (.rewind p s) (.ready out) [] (n+1) ∧
      out.bank (b 9)=moved ∧ out.phase=s.phase ∧ out.stack=s.stack ∧ out.depth=s.depth ∧
      ∀ j, j≠b 9 → out.bank j=s.bank j := by
  have E' := batchCountRewindLift (b 9) n p s
  rw [E] at E'
  obtain ⟨out,R,Q,Ph,S,D,K⟩ := E'
  have A := toomChargedRoute (batchCountRewindTick (b 9)) (batchCorrectionEgressTick b count)
    (fun p => batchCountReady p.1) (fun p => .rewind p.1 p.2) (fun p => .ready p.2)
    (batchCountRewindIdle (b 9))
    (by rintro ⟨p,t⟩ H; cases p <;> first | contradiction | rfl)
    (by rintro ⟨p,t⟩ H; cases p <;> first | contradiction | rfl) R rfl
  exact ⟨out,A,Q,Ph,S,D,K⟩

/-- After a caller has selected a lane to reclaim, replay the same
egress wipe rows, this time in erase mode. All off-lane pairs and
continuation carriers stay literally unchanged. -/
theorem mountedReciprocalBatchCorrectionErase {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : FlatAttachedRadixState k Lane)
    (past rest : List Bool) (V : WordBitView (s.bank (b 9)) ⟨past,rest⟩) :
    ∃ out, ChargedSegment (batchCorrectionEgressTick b count) (.rewind .gather s) (.ready out) []
      (past.length+2*rest.length+3) ∧ WordBitView (out.bank (b 9)) ⟨[],[]⟩ ∧
      out.phase=s.phase ∧ out.stack=s.stack ∧ out.depth=s.depth ∧
      ∀ j, j≠b 9 → out.bank j=s.bank j := by
  obtain ⟨moved,E,Blank⟩ := flatBaseWipeEraseRun _ _ _ V
  obtain ⟨out,A,Q,Ph,S,D,K⟩ := batchCorrectionEgressWipe b count s _ _ _ E
  refine ⟨out,?_,Q.symm ▸ Blank,Ph,S,D,K⟩
  simpa only [eraseCost,Nat.add_assoc] using A

inductive BatchTwoRailResetState (k : Nat) (Lane : Type) where
  | original (s : BatchCorrectionEgressState k Lane)
  | raw (s : BatchCorrectionEgressState k Lane)
  | count (s : FlatBaseWipeLanePhase × FlatAttachedRadixState k Lane)
  | rearmed (s : FlatAttachedRadixState k Lane)

private def batchResetRawDone {k : Nat} {Lane : Type} : BatchCorrectionEgressState k Lane → Bool
  | .ready _ => true
  | _ => false

private def batchResetRawExit {k : Nat} {Lane : Type} :
    BatchCorrectionEgressState k Lane → BatchTwoRailResetState k Lane
  | .ready s => .count (.rewindStart,s)
  | s => .raw s

/-- After erasing the consumed lane, rewind the original count. Its
ready gate returns to the caller, not to the mark-consuming chooser. -/
def batchTwoRailResetTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b reclaim : BatchCorrectionWires Lane) (ctr : Lane) :
    BatchTwoRailResetState k Lane → BatchTwoRailResetState k Lane × List Bool
  | .original (.ready s) => (.raw (.rewind .gather s),[])
  | .original s => let t := batchCorrectionEgressTick b ctr s; (.original t.1,t.2)
  | .raw s =>
    if batchResetRawDone s then (batchResetRawExit s,[])
    else let t := batchCorrectionEgressTick reclaim ctr s; (.raw t.1,t.2)
  | .count s =>
    if batchCountReady s.1 then (.rearmed s.2,[])
    else let t := batchCountRewindTick ctr s; (.count t.1,t.2)
  | .rearmed s => (.rearmed s,[])

/-- Rewind count on the actual board returned by the authenticated
raw erase. No arithmetic or residue consumer runs in this interval. -/
theorem mountedReciprocalBatchTwoRailReset {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b reclaim : BatchCorrectionWires Lane) (ctr : Lane)
    (out clean : FlatAttachedRadixState k Lane) (C m : Nat)
    (Raw : ChargedSegment (batchCorrectionEgressTick reclaim ctr)
      (.rewind .gather out) (.ready clean) [] C)
    (Spent : WordBitView (clean.bank ctr) ⟨List.replicate m true,[]⟩) :
    ∃ warm, ChargedSegment (batchTwoRailResetTick b reclaim ctr)
        (.original (.ready out)) (.rearmed warm) [] (C+m+5) ∧
      WordBitView (warm.bank ctr) ⟨[],List.replicate m true⟩ ∧
      warm.phase=clean.phase ∧ warm.stack=clean.stack ∧ warm.depth=clean.depth ∧
      ∀ j, j≠ctr → warm.bank j=clean.bank j := by
  let g := batchTwoRailResetTick (k := k) b reclaim ctr
  have Begin : ChargedSegment g (.original (.ready out)) (.raw (.rewind .gather out)) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,N,Run⟩ := Raw
  have RR := batchLoopRoute (batchCorrectionEgressTick reclaim ctr) g
    batchResetRawDone BatchTwoRailResetState.raw batchResetRawExit
    (fun s D => by cases s <;> first | rfl | contradiction)
    (fun s D => by simp only [g,batchTwoRailResetTick,D,Bool.false_eq_true,ite_false])
    (fun s D => by simp only [g,batchTwoRailResetTick,D,ite_true]) Run rfl
  have R : ChargedSegment g (.raw (.rewind .gather out))
      (.count (.rewindStart,clean)) [] (C+1) := by
    obtain ⟨q,Q,E⟩ := RR
    exact ⟨q,by omega,E⟩
  obtain ⟨moved,E,V⟩ := flatBaseWipeRewindRun _ _ Spent
  rw [List.length_replicate] at E
  have L := batchCountRewindLift ctr (m+2) .rewindStart clean
  rw [E] at L
  obtain ⟨warm,F,At,Ph,St,Dep,Keep⟩ := L
  have K : ChargedSegment g (.count (.rewindStart,clean)) (.rearmed warm) [] (m+2+1) :=
    batchLoopRoute (batchCountRewindTick ctr) g (fun s => batchCountReady s.1)
      BatchTwoRailResetState.count (fun s => .rearmed s.2) (batchCountRewindIdle ctr)
      (fun s D => by simp only [g,batchTwoRailResetTick,D,Bool.false_eq_true,ite_false])
      (fun s D => by simp only [g,batchTwoRailResetTick,D,ite_true]) F rfl
  obtain ⟨q,Q,T⟩ := (Begin.join R).join K
  refine ⟨warm,⟨q,by omega,?_⟩,?_,Ph,St,Dep,Keep⟩
  · simpa only [List.nil_append] using T
  · rw [At]
    simpa only [List.reverse_replicate] using V

set_option maxHeartbeats 1300000 in
/-- One measured rewind of the actual output, preserving every
other resident cursor. On an empty word the old blank probe and
return still pay their constant charge. A nonempty prior prefix,
even at zero new slots, is deliberately exposed at its origin. -/
theorem mountedReciprocalBatchCorrectionOutputRewind {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : FlatAttachedRadixState k Lane) (past bits : List Bool)
    (View : WordBitView (s.bank (b 9)) ⟨bits.reverse++past,[]⟩) :
    ∃ out, BatchCorrectionOutputRewind b count s out past bits := by
  let n := past.length+bits.length+2
  obtain ⟨moved,E,V⟩ := flatBaseWipeRewindRun _ _ View
  rw [List.length_append,List.length_reverse,Nat.add_comm bits.length past.length] at E
  obtain ⟨out,A,Q,Ph,S,D,K⟩ := batchCorrectionEgressWipe b count s .rewindStart n moved E
  exact ⟨out,⟨A,by rw [Q]; simpa only [List.reverse_append,List.reverse_reverse] using V,Ph,S,D,K⟩⟩

/-- Append the egress to a genuinely executed original loop trace,
including a possible earlier paid count rewind. No stage is replayed.
A parked prefix is retained rather than dropped or mounted anew. -/
theorem mountedReciprocalBatchCorrectionEgress {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (start : BatchCorrectionLoopState k Lane)
    (stop : FlatAttachedRadixState k Lane) (past bits : List Bool) (C : Nat)
    (Run : ChargedSegment (batchCorrectionLoopTick b count) start (.done stop) bits C)
    (View : WordBitView (stop.bank (b 9)) ⟨bits.reverse++past,[]⟩) :
    ∃ out, ChargedSegment (batchCorrectionEgressTick b count) (.loop start) (.ready out) bits
      (C+past.length+bits.length+4) ∧ BatchCorrectionOutputRewind b count stop out past bits := by
  obtain ⟨out,R⟩ := mountedReciprocalBatchCorrectionOutputRewind b count stop past bits View
  obtain ⟨n,Cn,E⟩ := Run
  have A := batchLoopRoute (batchCorrectionLoopTick b count) (batchCorrectionEgressTick b count)
    batchEgressLoopDone .loop batchEgressLoopExit (batchEgressLoopIdle b count)
    (fun s H => by simp only [batchCorrectionEgressTick,H,Bool.false_eq_true,ite_false])
    (fun s H => by simp only [batchCorrectionEgressTick,H,ite_true]) E rfl
  obtain ⟨m,Cm,F⟩ := A.join R.physical
  exact ⟨out,⟨m,by omega,by simpa only [List.append_nil] using F⟩,R⟩

theorem batchCorrectionResidueBits_length (p w ow m : Nat) (raw : List Bool) :
    (batchCorrectionResidueBits p w ow m raw).length=m*ow := by
  induction m generalizing raw with
  | zero => simp only [batchCorrectionResidueBits,List.length_nil,Nat.zero_mul]
  | succ m ih => rw [batchCorrectionResidueBits,List.length_append,canonicalBits_length,ih,Nat.succ_mul,Nat.add_comm]

/-- Supply the loop's exact local trial relations from the existing
batched slot theorem, using only the actual numeric product returns.
A short output word or an occupied zero tail gives the same slots. -/
theorem batchCorrectionTrials_ofProduct {p w mu : Nat} (P : 1<p) (Cert : ReciprocalCertificate p w mu)
    (xs : List Nat) (raw first trial : List Bool) (Fit : ∀ n ∈ xs, n<2^w)
    (Raw : represented id raw=represented id (packFixedBlocks w xs))
    (First : represented id first=represented id (packFixedBlocks (2*w) xs)*mu)
    (Second : represented id trial=represented id (packFixedBlocks w (reciprocalBatchQuotients w xs.length first))*p) :
    batchCorrectionTrials p mu w xs.length raw trial := by
  intro i Hi
  have E := reciprocalBatchSlots P Cert xs first trial Fit First Second ⟨i,Hi⟩
  have X := reciprocalBatchScalarSlot w 1 xs raw Fit (by simpa only [Nat.one_mul] using Fit)
    (by simpa only [Nat.mul_one] using Raw) i
  rw [List.getElem?_eq_getElem Hi,Option.getD_some,Nat.one_mul] at X
  rw [Nat.mul_comm i w]
  change represented id (reciprocalBatchWindow w trial i)=
    (represented id (reciprocalBatchWindow w raw i)*mu/2^w)*p
  rw [X]
  exact E.trialValue

/-- The actual second multiply's value is exactly the existing
batched trial certificate. This adapter does not invoke a multiplier. -/
theorem batchCorrectionTrials_ofMountedProduct {k : Nat} {Lane : Type} [DecidableEq Lane]
    {p w mu : Nat} {wire : Fin 6 ↪ Lane} {s : ReciprocalHighSlotBoard k Lane}
    {inlet out : WiredSchoolbookState k Lane} {div : List Bool}
    (P : 1<p) (Cert : ReciprocalCertificate p w mu) (xs : List Nat) (raw first : List Bool)
    (Fit : ∀ n ∈ xs, n<2^w)
    (Raw : represented id raw=represented id (packFixedBlocks w xs))
    (First : represented id first=represented id (packFixedBlocks (2*w) xs)*mu)
    (D : represented id div=p)
    (Trial : ReciprocalBatchTrialReceipt wire s inlet out (reciprocalHighBlocks w xs.length first) div) :
    batchCorrectionTrials p mu w xs.length raw (flatBaseMixedProduct (reciprocalHighBlocks w xs.length first) div) := by
  apply batchCorrectionTrials_ofProduct P Cert xs raw first _ Fit Raw First
  rw [← reciprocalHighBlocks_eqPack,← D]
  exact Trial.product.value

private theorem batchCorrectionResidueBits_eq_ofFn (p w ow m : Nat) (raw : List Bool) :
    batchCorrectionResidueBits p w ow m raw =
      packFixedBlocks ow (List.ofFn fun i : Fin m => represented id (reciprocalBatchWindow w raw i.val)%p) := by
  induction m generalizing raw with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ]
    have H : (List.ofFn fun i : Fin m => represented id (reciprocalBatchWindow w raw i.succ.val)%p) =
        List.ofFn fun i : Fin m => represented id (reciprocalBatchWindow w (raw.drop w) i.val)%p := by
      apply congrArg List.ofFn
      funext i
      simp only [reciprocalBatchWindow,Fin.val_succ,List.drop_drop,Nat.mul_succ,Nat.add_comm]
    rw [H]
    change canonicalBits ow (represented id (paddedWindow w raw)%p)++
        batchCorrectionResidueBits p w ow m (raw.drop w) =
        canonicalBits ow (represented id (reciprocalBatchWindow w raw 0)%p)++
          packFixedBlocks ow (List.ofFn fun i : Fin m => represented id (reciprocalBatchWindow w (raw.drop w) i.val)%p)
    rw [ih]
    simp only [reciprocalBatchWindow,Nat.mul_zero,List.drop_zero]

/-- The actual ordered emission is the prescribed compact residue
packet. This is a specification identity, not a second runtime encoder. -/
theorem batchCorrectionResidueBits_ofProduct {p w ow : Nat}
    (xs : List Nat) (raw : List Bool) (Fit : ∀ n ∈ xs, n<2^w)
    (Raw : represented id raw=represented id (packFixedBlocks w xs)) :
    batchCorrectionResidueBits p w ow xs.length raw=packFixedBlocks ow (xs.map (·%p)) := by
  rw [batchCorrectionResidueBits_eq_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j Hj Hj'
    rw [List.getElem_ofFn,List.getElem_map]
    have J : j<xs.length := by simpa only [List.length_map] using Hj'
    have V := reciprocalBatchScalarSlot w 1 xs raw Fit (by simpa only [Nat.one_mul] using Fit)
      (by simpa only [Nat.mul_one] using Raw) j
    rw [List.getElem?_eq_getElem J,Option.getD_some,Nat.one_mul] at V
    rw [V]

end PrimeFieldTapeLedger.ReducedAddTape
