import FactorizationAlgebra.MountedReciprocalBatchTrial
import FactorizationAlgebra.MountedToomFlatRootCorrectionBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- 0/1 resident raw/trial, 2/3 reusable width and output rulers, 4
divisor, 5/6 disposable windows, 7/8 correction strips, 9 output.
All are actual disjoint positions in the same ambient bank. -/
abbrev BatchCorrectionWires (Lane : Type) := Fin 10 ↪ Lane

private def batchCorrectionRawRole (i : Fin 3) : Fin 10 := (![0,2,5] : Fin 3 → Fin 10) i
private def batchCorrectionTrialRole (i : Fin 3) : Fin 10 := (![1,2,6] : Fin 3 → Fin 10) i

def batchCorrectionRawWire {Lane : Type} (b : BatchCorrectionWires Lane) : Fin 3 ↪ Lane :=
  ⟨fun i => b (batchCorrectionRawRole i),by
    intro i j I
    have H := b.injective I
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

def batchCorrectionTrialWire {Lane : Type} (b : BatchCorrectionWires Lane) : Fin 3 ↪ Lane :=
  ⟨fun i => b (batchCorrectionTrialRole i),by
    intro i j I
    have H := b.injective I
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

structure BatchCorrectionBoard (k : Nat) (Lane : Type) where
  phase : FlatCorrectionBitPhase
  bank : Lane → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

def batchCorrectionRead {k : Nat} {Lane : Type} (b : BatchCorrectionWires Lane)
    (s : BatchCorrectionBoard k Lane) : FlatCorrectionLocal :=
  ⟨s.phase,s.bank (b 5),s.bank (b 6),s.bank (b 4),s.bank (b 2),s.bank (b 3),
    s.bank (b 7),s.bank (b 8),s.bank (b 9)⟩

private def batchCorrectionWrite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) (t : FlatCorrectionLocal) :
    BatchCorrectionBoard k Lane :=
  {s with phase:=t.phase,bank:=fun j =>
    if j=b 5 then t.block else if j=b 6 then t.trial else if j=b 4 then t.divisor else
    if j=b 2 then t.width else if j=b 3 then t.outWidth else if j=b 7 then t.diff0 else
    if j=b 8 then t.diff1 else if j=b 9 then t.output else s.bank j}

private theorem batchCorrectionReadWrite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) (t : FlatCorrectionLocal) :
    batchCorrectionRead b (batchCorrectionWrite b s t)=t := by
  cases t
  simp [batchCorrectionRead,batchCorrectionWrite,b.injective.eq_iff]

def batchCorrectionTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) : BatchCorrectionBoard k Lane × List Bool :=
  let v := flatCorrectionLocalTick (batchCorrectionRead b s)
  (batchCorrectionWrite b s v.1,v.2)

private theorem batchCorrectionTrace {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (n : Nat) (s : BatchCorrectionBoard k Lane) :
    let t := execute (batchCorrectionTick b) n s
    (batchCorrectionRead b t.1,t.2)=execute flatCorrectionLocalTick n (batchCorrectionRead b s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have E := ih (batchCorrectionTick b s).1
    dsimp only at E
    change (batchCorrectionRead b (execute (batchCorrectionTick b) n (batchCorrectionTick b s).1).1,
      (execute (batchCorrectionTick b) n (batchCorrectionTick b s).1).2) =
      execute flatCorrectionLocalTick n (batchCorrectionRead b
        (batchCorrectionWrite b s (flatCorrectionLocalTick (batchCorrectionRead b s)).1)) at E
    rw [batchCorrectionReadWrite] at E
    rw [execute.eq_2,execute.eq_2]
    have X := congrArg Prod.fst E
    exact Prod.ext X
      (congrArg (List.append (batchCorrectionTick b s).2) (congrArg Prod.snd E))

private def batchCorrectionOutside {Lane : Type} (b : BatchCorrectionWires Lane) (j : Lane) : Prop :=
  j≠b 5 ∧ j≠b 6 ∧ j≠b 4 ∧ j≠b 2 ∧ j≠b 3 ∧ j≠b 7 ∧ j≠b 8 ∧ j≠b 9

private theorem batchCorrectionKeep {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (n : Nat) (s : BatchCorrectionBoard k Lane) :
    let t := (execute (batchCorrectionTick b) n s).1
    t.stack=s.stack ∧ t.depth=s.depth ∧ ∀ j, batchCorrectionOutside b j → t.bank j=s.bank j := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have K := ih (batchCorrectionTick b s).1
    exact ⟨K.1,K.2.1,fun j N => (K.2.2 j N).trans (by
      rcases N with ⟨N₅,N₆,N₄,N₂,N₃,N₇,N₈,N₉⟩
      simp only [batchCorrectionTick,batchCorrectionWrite,N₅,N₆,N₄,N₂,N₃,N₇,N₈,N₉,ite_false])⟩

private theorem batchCorrectionAppendLocal (s : FlatCorrectionLocal) (j : Bool) :
    ((flatCorrectionLocalTick s).1.output j).left =
      (flatCorrectionLocalTick s).2.reverse.map (fun x => wordBitCode x j)++(s.output j).left := by
  rcases s with ⟨p,x,y,d,w,o,a,b,q⟩
  cases p with
  | main p =>
    cases p <;> simp only [flatCorrectionLocalTick] <;> try rfl
    all_goals split <;> first | rfl | (split <;> rfl)
  | checkBack p => simp only [flatCorrectionLocalTick]; split <;> rfl
  | checkErase => simp only [flatCorrectionLocalTick]; split <;> rfl

private theorem batchCorrectionAppendTrace (n : Nat) (s : FlatCorrectionLocal) (j : Bool) :
    let v := execute flatCorrectionLocalTick n s
    (v.1.output j).left=v.2.reverse.map (fun x => wordBitCode x j)++(s.output j).left := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2]
    dsimp only
    rw [List.reverse_append,List.map_append,List.append_assoc,← batchCorrectionAppendLocal]
    exact ih _

structure BatchCorrectionWorkReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s t : BatchCorrectionBoard k Lane)
    (x v p w ow past bits : List Bool) : Prop where
  physical : ChargedSegment (batchCorrectionTick b) s t bits (2*(4*w.length+5))
  reference : execute reciprocalCorrectionTick (4*w.length+5) (reciprocalCorrectionInput x v p w ow past)=
    (reciprocalCorrectionOutput v p w ow past bits,bits)
  returned : FlatCorrectionView (batchCorrectionRead b t) (reciprocalCorrectionOutput v p w ow past bits)
  append : ∀ j, (t.bank (b 9) j).left=bits.reverse.map (fun x => wordBitCode x j)++(s.bank (b 9) j).left
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, batchCorrectionOutside b j → t.bank j=s.bank j

set_option maxHeartbeats 1300000 in
/-- The arithmetic and emitted bits are those of the original
two-borrow correction. The local comparison reads the actual
mounted scratches and never constructs a second runtime bank. -/
theorem mountedReciprocalBatchCorrectionWork {k : Nat} {Lane : Type} [DecidableEq Lane]
    {p mu : Nat} (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane)
    (x v div w ow past : List Bool)
    (V : FlatCorrectionView (batchCorrectionRead b s) (reciprocalCorrectionInput x v div w ow past))
    (Len : x.length=w.length) (Small : ow.length+1≤w.length) (P : 0<p) (O : p≤2^ow.length)
    (D : represented id div=p) (Cert : ReciprocalCertificate p w.length mu)
    (Trial : represented id v=(represented id x*mu/2^w.length)*p) :
    let bits := canonicalBits ow.length (represented id x%p)
    ∃ t, BatchCorrectionWorkReceipt b s t x v div w ow past bits := by
  intro bits
  have E := mountedReciprocalCorrectionFromValue x v div w ow past Len Small P O D Cert Trial
  obtain ⟨u,⟨n,C,R⟩,View⟩ := flatCorrectionLocalRun (4*w.length+5) _ _ V ⟨rfl,rfl,Len⟩
  dsimp only at E
  rw [E] at R View
  let run := execute (batchCorrectionTick b) n s
  have Sim := batchCorrectionTrace b n s
  change (batchCorrectionRead b run.1,run.2)=execute flatCorrectionLocalTick n (batchCorrectionRead b s) at Sim
  rw [R] at Sim
  have S : batchCorrectionRead b run.1=u := congrArg Prod.fst Sim
  have T : run.2=bits := congrArg Prod.snd Sim
  have K := batchCorrectionKeep b n s
  refine ⟨run.1,⟨⟨n,C,Prod.ext rfl T⟩,E,S.symm ▸ View,?_,K.1,K.2.1,K.2.2⟩⟩
  intro j
  have A := batchCorrectionAppendTrace n (batchCorrectionRead b s) j
  dsimp only at A
  rw [R,← S] at A
  exact A


inductive BatchCorrectionSlotState (k : Nat) (Lane : Type) where
  | copy (trial : Bool) (board : FlatAttachedRadixState k Lane)
  | work (board : BatchCorrectionBoard k Lane)

def batchCorrectionAdmit {k : Nat} {Lane : Type} (s : FlatAttachedRadixState k Lane) :
    BatchCorrectionBoard k Lane :=
  ⟨.main (.scan false false),s.bank,s.stack,s.depth⟩

private def batchCopyWire {Lane : Type} (b : BatchCorrectionWires Lane) (trial : Bool) :=
  if trial then batchCorrectionTrialWire b else batchCorrectionRawWire b

private def batchCopySite {k : Nat} {Lane : Type} (s : FlatAttachedRadixState k Lane) : Bool :=
  match s.phase with | .site => true | _ => false

private def batchCopyExit {k : Nat} {Lane : Type} (trial : Bool) (s : FlatAttachedRadixState k Lane) :
    BatchCorrectionSlotState k Lane :=
  if trial then .work (batchCorrectionAdmit s) else .copy true {s with phase:=.copy}

/-- Two actual offset copies, with paid ready/adopt switches, then
the original signed-borrow correction on those exact scratches. -/
def batchCorrectionSlotTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) : BatchCorrectionSlotState k Lane → BatchCorrectionSlotState k Lane × List Bool
  | .copy trial s =>
    if batchCopySite s then (batchCopyExit trial s,[])
    else let v := flatAttachedRadixTick (batchCopyWire b trial) s; (.copy trial v.1,v.2)
  | .work s =>
    let v := batchCorrectionTick b s
    (.work v.1,v.2)

private theorem batchWindowSite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) (Q : s.phase=.windowReady) :
    flatAttachedRadixTick b s=({s with phase:=.site},[]) := by
  rcases s with ⟨ph,bank,stack,depth⟩
  cases Q
  have B : (fun j => if j=b 0 then bank (b 0) else
      if j=b 1 then bank (b 1) else if j=b 2 then bank (b 2) else bank j)=bank := by
    funext j
    split <;> rename_i A
    · rw [A]
    · split <;> rename_i C
      · rw [C]
      · split <;> rename_i D
        · rw [D]
        · rfl
  change ((⟨.site,(fun j => if j=b 0 then bank (b 0) else
    if j=b 1 then bank (b 1) else if j=b 2 then bank (b 2) else bank j),stack,depth⟩ :
    FlatAttachedRadixState k Lane),[])=(⟨.site,bank,stack,depth⟩,[])
  rw [B]

private theorem batchSlotCopyRoute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (trial : Bool)
    {s t : FlatAttachedRadixState k Lane} {w src pre : List Bool}
    (R : FlatAttachedRadixReceiptAt (batchCopyWire b trial) w src pre s t) :
    ChargedSegment (batchCorrectionSlotTick b) (.copy trial s)
      (batchCopyExit trial {t with phase:=.site}) [] (3*w.length+5) := by
  have F : execute (flatAttachedRadixTick (batchCopyWire b trial)) (3*w.length+3+1) s=
      ({t with phase:=.site},[]) := by
    rw [execute_add,R.physical]
    simp only [execute.eq_2,batchWindowSite _ _ R.phase,execute.eq_1,List.nil_append]
  obtain ⟨n,C,E⟩ := toomChargedRoute (flatAttachedRadixTick (batchCopyWire b trial))
    (batchCorrectionSlotTick b) batchCopySite (.copy trial) (batchCopyExit trial)
    (fun p H => flatAttachedRadixSiteIdle _ p (by cases V : p.phase <;> simp_all [batchCopySite]))
    (fun p H => by simp only [batchCorrectionSlotTick,H,Bool.false_eq_true,ite_false])
    (fun p H => by simp only [batchCorrectionSlotTick,H,ite_true]) F rfl
  exact ⟨n,by omega,E⟩

private theorem batchCorrectionSlotWorkLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (n : Nat) (s : BatchCorrectionBoard k Lane) :
    execute (batchCorrectionSlotTick b) n (.work s)=
      let v := execute (batchCorrectionTick b) n s
      (.work v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,batchCorrectionSlotTick,ih]

private theorem batchCorrectionRawOutside {Lane : Type} (b : BatchCorrectionWires Lane) (j : Fin 10)
    (N₀ : j≠0) (N₂ : j≠2) (N₅ : j≠5) :
    ∀ i, b j≠batchCorrectionRawWire b i := by
  intro i E
  have F := b.injective E
  fin_cases i <;> first | exact N₀ F | exact N₂ F | exact N₅ F

private theorem batchCorrectionTrialOutside {Lane : Type} (b : BatchCorrectionWires Lane) (j : Fin 10)
    (N₁ : j≠1) (N₂ : j≠2) (N₆ : j≠6) :
    ∀ i, b j≠batchCorrectionTrialWire b i := by
  intro i E
  have F := b.injective E
  fin_cases i <;> first | exact N₁ F | exact N₂ F | exact N₆ F

structure BatchCorrectionSlotInput {k : Nat} {Lane : Type}
    (b : BatchCorrectionWires Lane) (s : FlatAttachedRadixState k Lane)
    (x v pre preV div w ow past : List Bool) : Prop where
  phase : s.phase=.copy
  raw : WordBitView (s.bank (b 0)) ⟨pre,x⟩
  trial : WordBitView (s.bank (b 1)) ⟨preV,v⟩
  width : WordBitView (s.bank (b 2)) ⟨[],w⟩
  outWidth : WordBitView (s.bank (b 3)) ⟨[],ow⟩
  divisor : WordBitView (s.bank (b 4)) ⟨[],div⟩
  blankX : WordBitView (s.bank (b 5)) ⟨[],[]⟩
  blankV : WordBitView (s.bank (b 6)) ⟨[],[]⟩
  diff0 : WordBitView (s.bank (b 7)) ⟨[],[]⟩
  diff1 : WordBitView (s.bank (b 8)) ⟨[],[]⟩
  output : WordBitView (s.bank (b 9)) ⟨past,[]⟩

structure BatchCorrectionSlotReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : FlatAttachedRadixState k Lane) (t : BatchCorrectionBoard k Lane)
    (x v pre preV div w ow past bits : List Bool) : Prop where
  physical : ChargedSegment (batchCorrectionSlotTick b) (.copy false s) (.work t) bits (14*w.length+20)
  raw : WordBitView (t.bank (b 0)) ⟨(x.take w.length).reverse++pre,x.drop w.length⟩
  trial : WordBitView (t.bank (b 1)) ⟨(v.take w.length).reverse++preV,v.drop w.length⟩
  returned : FlatCorrectionView (batchCorrectionRead b t)
    (reciprocalCorrectionOutput (paddedWindow w.length v) div w ow past bits)
  append : ∀ j, (t.bank (b 9) j).left=bits.reverse.map (fun x => wordBitCode x j)++(s.bank (b 9) j).left
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, (∀ i, j≠b i) → t.bank j=s.bank j

set_option maxHeartbeats 1500000 in
/-- Actual resident raw/trial cursors each advance through the real
occupied portion of one slot. Padding is written only on the two
disposable windows. No retained raw/trial cell is erased. -/
theorem mountedReciprocalBatchCorrectionSlot {k : Nat} {Lane : Type} [DecidableEq Lane]
    {p mu : Nat} {b : BatchCorrectionWires Lane} {s : FlatAttachedRadixState k Lane}
    {x v pre preV div w ow past : List Bool}
    (I : BatchCorrectionSlotInput b s x v pre preV div w ow past)
    (Small : ow.length+1≤w.length) (P : 0<p) (O : p≤2^ow.length)
    (D : represented id div=p) (Cert : ReciprocalCertificate p w.length mu)
    (Trial : represented id (paddedWindow w.length v)=
      (represented id (paddedWindow w.length x)*mu/2^w.length)*p) :
    let bits := canonicalBits ow.length (represented id (paddedWindow w.length x)%p)
    ∃ t, BatchCorrectionSlotReceipt b s t x v pre preV div w ow past bits := by
  intro bits
  obtain ⟨a,A⟩ := flatAttachedRadixExecuteAt (batchCorrectionRawWire b) s w x pre I.phase I.raw I.width I.blankX
  let a' : FlatAttachedRadixState k Lane := {a with phase:=.copy}
  have Ka (j : Fin 10) (N₀ : j≠0) (N₂ : j≠2) (N₅ : j≠5) : a.bank (b j)=s.bank (b j) :=
    A.other _ (batchCorrectionRawOutside b j N₀ N₂ N₅)
  have V₀ : WordBitView (a'.bank (b 1)) ⟨preV,v⟩ := (Ka 1 (by decide) (by decide) (by decide)).symm ▸ I.trial
  have V₁ : WordBitView (a'.bank (b 6)) ⟨[],[]⟩ := (Ka 6 (by decide) (by decide) (by decide)).symm ▸ I.blankV
  obtain ⟨d,B⟩ := flatAttachedRadixExecuteAt (batchCorrectionTrialWire b) a' w v preV rfl V₀ A.rulerRestored V₁
  have Kd (j : Fin 10) (N₁ : j≠1) (N₂ : j≠2) (N₆ : j≠6) : d.bank (b j)=a.bank (b j) :=
    B.other _ (batchCorrectionTrialOutside b j N₁ N₂ N₆)
  have K (j : Fin 10) (N₀ : j≠0) (N₁ : j≠1) (N₂ : j≠2) (N₅ : j≠5) (N₆ : j≠6) :
      d.bank (b j)=s.bank (b j) := (Kd j N₁ N₂ N₆).trans (Ka j N₀ N₂ N₅)
  let c := batchCorrectionAdmit d
  have Y : WordBitView (c.bank (b 5)) ⟨[],paddedWindow w.length x⟩ := by
    change WordBitView (d.bank (b 5)) _
    rw [Kd 5 (by decide) (by decide) (by decide)]
    exact A.window
  have Auth (j : Fin 10) :
      j=3 ∨ j=4 ∨ j=7 ∨ j=8 ∨ j=9 → c.bank (b j)=s.bank (b j) := by
    intro N
    rcases N with h|h|h|h|h <;> subst j <;> exact K _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have VD : WordBitView (c.bank (b 4)) ⟨[],div⟩ := (Auth 4 (by decide)).symm ▸ I.divisor
  have VO : WordBitView (c.bank (b 3)) ⟨[],ow⟩ := (Auth 3 (by decide)).symm ▸ I.outWidth
  have D₀ : WordBitView (c.bank (b 7)) ⟨[],[]⟩ := (Auth 7 (by decide)).symm ▸ I.diff0
  have D₁ : WordBitView (c.bank (b 8)) ⟨[],[]⟩ := (Auth 8 (by decide)).symm ▸ I.diff1
  have Out : WordBitView (c.bank (b 9)) ⟨past,[]⟩ := (Auth 9 (by decide)).symm ▸ I.output
  obtain ⟨t,C⟩ := mountedReciprocalBatchCorrectionWork b c _ _ div w ow past
    ⟨rfl,Y,B.window,VD,B.rulerRestored,VO,D₀,D₁,Out⟩ A.width Small P O D Cert Trial
  have GA : ChargedSegment (batchCorrectionSlotTick b) (.copy false s) (.copy true a') [] (3*w.length+5) :=
    batchSlotCopyRoute b false A
  have GB : ChargedSegment (batchCorrectionSlotTick b) (.copy true a') (.work c) [] (3*w.length+5) :=
    batchSlotCopyRoute b true B
  have GC : ChargedSegment (batchCorrectionSlotTick b) (.work c) (.work t) bits (2*(4*w.length+5)) := by
    obtain ⟨n,Bound,E⟩ := C.physical
    exact ⟨n,Bound,by rw [batchCorrectionSlotWorkLift,E]⟩
  obtain ⟨n,Bound,Run⟩ := (GA.join GB).join GC
  have Hold (j : Fin 2) : t.bank (b (Fin.castAdd 8 j))=c.bank (b (Fin.castAdd 8 j)) := by
    apply C.other
    fin_cases j <;> simp [batchCorrectionOutside,b.injective.eq_iff]
  have Raw : WordBitView (c.bank (b 0)) ⟨(x.take w.length).reverse++pre,x.drop w.length⟩ :=
    by
      change WordBitView (d.bank (b 0)) _
      rw [Kd 0 (by decide) (by decide) (by decide)]
      exact A.product
  refine ⟨t,⟨⟨n,by omega,by simpa only [List.nil_append] using Run⟩,
    (Hold 0).symm ▸ Raw,(Hold 1).symm ▸ B.product,C.returned,?_,C.stack.trans (B.stack.trans A.stack),
    C.depth.trans (B.depth.trans A.depth),?_⟩⟩
  · intro j
    rw [C.append,Auth 9 (by decide)]
  · intro j N
    exact (C.other j ⟨N 5,N 6,N 4,N 2,N 3,N 7,N 8,N 9⟩).trans
      ((B.other j (fun i => N (batchCorrectionTrialRole i))).trans
        (A.other j (fun i => N (batchCorrectionRawRole i))))


inductive BatchCorrectionClearState (k : Nat) (Lane : Type) where
  | start (s : BatchCorrectionBoard k Lane)
  | erase (phase : FlatBaseWipeLanePhase) (s : BatchCorrectionBoard k Lane)

private def batchCorrectionClearUpdate {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : BatchCorrectionBoard k Lane) (v : BaseBitPair) : BatchCorrectionBoard k Lane :=
  {s with bank:=fun j => if j=q then v else s.bank j}

def batchCorrectionClearTick {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane) :
    BatchCorrectionClearState k Lane → BatchCorrectionClearState k Lane × List Bool
  | .start s =>
    match s.phase with
    | .main .ready => (.erase .gather s,[])
    | _ => (.start s,[])
  | .erase p s =>
    let t := flatBaseWipeLaneTick ⟨p,s.bank q⟩
    (.erase t.1.phase (batchCorrectionClearUpdate q s t.1.pair),t.2)

private theorem batchCorrectionEraseLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (n : Nat) (p : FlatBaseWipeLanePhase) (s : BatchCorrectionBoard k Lane) :
    let t := execute flatBaseWipeLaneTick n ⟨p,s.bank q⟩
    ∃ out, execute (batchCorrectionClearTick q) n (.erase p s)=(.erase t.1.phase out,t.2) ∧
      out.bank q=t.1.pair ∧ out.stack=s.stack ∧ out.depth=s.depth ∧ ∀ j, j≠q → out.bank j=s.bank j := by
  induction n generalizing p s with
  | zero => exact ⟨s,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let t := flatBaseWipeLaneTick ⟨p,s.bank q⟩
    let s' := batchCorrectionClearUpdate q s t.1.pair
    have H : s'.bank q=t.1.pair := by simp only [s',batchCorrectionClearUpdate,ite_true]
    obtain ⟨r,R,V,S,D,K⟩ := ih t.1.phase s'
    rw [H] at R V
    have E : (⟨t.1.phase,t.1.pair⟩ : FlatBaseWipeLane)=t.1 := by cases t.1; rfl
    rw [E] at R V
    refine ⟨r,?_,V,S,D,fun j N => (K j N).trans ?_⟩
    · simp only [execute.eq_2,batchCorrectionClearTick]
      change (_,t.2++(execute (batchCorrectionClearTick q) n (.erase t.1.phase s')).2)=_
      rw [R]
    · simp only [s',batchCorrectionClearUpdate,ite_eq_right N]

/-- Park the only remaining occupied scratch again. The old original
and second-product streams, output history and both carriers stay put. -/
theorem mountedReciprocalBatchCorrectionClear {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : BatchCorrectionBoard k Lane) (v : List Bool)
    (Ready : s.phase=.main .ready) (V : WordBitView (s.bank q) ⟨[],v⟩) :
    ∃ out, ChargedSegment (batchCorrectionClearTick q) (.start s) (.erase .ready out) [] (2*v.length+3) ∧
      WordBitView (out.bank q) ⟨[],[]⟩ ∧ out.stack=s.stack ∧ out.depth=s.depth ∧
      (∀ j, j≠q → out.bank j=s.bank j) := by
  obtain ⟨pair,E,Blank⟩ := flatBaseWipeEraseRun (s.bank q) [] v V
  have K := batchCorrectionEraseLift q (eraseCost ([] : List Bool) v) .gather s
  rw [E] at K
  obtain ⟨out,Run,S,A,B,C⟩ := K
  refine ⟨out,⟨eraseCost ([] : List Bool) v+1,by simp [eraseCost],?_⟩,S.symm ▸ Blank,A,B,C⟩
  have G : batchCorrectionClearTick q (.start s)=(.erase .gather s,[]) := by simp only [batchCorrectionClearTick,Ready]
  rw [execute.eq_2,G]
  simp only [Run,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
