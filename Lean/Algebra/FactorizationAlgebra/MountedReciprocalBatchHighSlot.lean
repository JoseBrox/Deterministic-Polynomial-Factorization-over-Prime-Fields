import FactorizationAlgebra.MountedToomFlatRootQuotientBits
import FactorizationAlgebra.ReciprocalBatchSlots

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The append side effect of the existing occupied-bit scan. The
source is never filled when short, but each clocked output column is
an occupied cell, including a zero read at the blank frontier. -/
private def highSlotAppend (s : FlatReciprocalShiftPair) (q : BaseBitPair) : BaseBitPair :=
  match s.phase with
  | .skip =>
    if (s.ruler false).current then
      wordBitMove q (wordBitCode ((s.product false).current && (s.product true).current)) .right
    else q
  | _ => q

private def highSlotUpperTick (s : FlatReciprocalShiftPair × BaseBitPair) :
    (FlatReciprocalShiftPair × BaseBitPair) × List Bool :=
  let t := flatReciprocalShiftPairTick s.1
  ((t.1,highSlotAppend s.1 s.2),t.2)

private theorem highSlotUpperProjection (n : Nat) (s : FlatReciprocalShiftPair) (q : BaseBitPair) :
    let t := execute highSlotUpperTick n (s,q)
    (t.1.1,t.2)=execute flatReciprocalShiftPairTick n s := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,highSlotUpperTick]
    have E := ih (flatReciprocalShiftPairTick s).1 (highSlotAppend s q)
    dsimp only at E
    have EF := congrArg Prod.fst E
    have ES := congrArg Prod.snd E
    exact Prod.ext EF (congrArg (List.append (flatReciprocalShiftPairTick s).2) ES)

private theorem highSlotUpperCopy (p r q : BaseBitPair) (src ruler pre outPre rPre : List Bool)
    (P : WordBitView p ⟨pre,src⟩) (R : WordBitView r ⟨rPre,ruler⟩)
    (Q : WordBitView q ⟨outPre,[]⟩) :
    ∃ t q', execute highSlotUpperTick (ruler.length+1) (⟨.skip,p,r⟩,q)=((t,q'),[]) ∧
      t.phase=.back ∧ WordBitView q' ⟨(paddedWindow ruler.length src).reverse++outPre,[]⟩ ∧
      (∀ j, (q' j).left=(paddedWindow ruler.length src).reverse.map (fun b => wordBitCode b j)++(q j).left) := by
  induction ruler generalizing p r q src pre outPre rPre with
  | nil =>
    have O : (r false).current=false := R.current false
    exact ⟨⟨.back,p,r⟩,q,by simp [execute,highSlotUpperTick,flatReciprocalShiftPairTick,highSlotAppend,O],
      rfl,Q,fun _ => rfl⟩
  | cons a ruler ih =>
    have O : (r false).current=true := R.current false
    have RR := wordBitView_gather r rPre ruler a R
    cases src with
    | nil =>
      have B : (p false).current=false := P.current false
      let q₁ := wordBitMove q (wordBitCode false) .right
      have QQ : WordBitView q₁ ⟨false::outPre,[]⟩ := wordBitView_writeRight q ⟨outPre,[]⟩ false Q
      obtain ⟨t,q₂,E,F,V,L⟩ := ih p (wordBitKeep r .right) q₁ [] pre (false::outPre) (a::rPre) P RR QQ
      have One : highSlotUpperTick (⟨.skip,p,r⟩,q)=((⟨.skip,p,wordBitKeep r .right⟩,q₁),[]) := by
        simp [highSlotUpperTick,flatReciprocalShiftPairTick,highSlotAppend,O,B,q₁]
      refine ⟨t,q₂,?_,F,?_,?_⟩
      · rw [List.length_cons,execute.eq_2,One]
        simp only [E,List.nil_append]
      · simpa only [List.length_cons,paddedWindow,List.reverse_cons,List.append_assoc,List.singleton_append] using V
      · intro j
        simpa only [List.length_cons,paddedWindow,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
          List.append_assoc,List.singleton_append,q₁,wordBitMove,continuationBitStep] using L j
    | cons b src =>
      have B : (p false).current=true := P.current false
      have D : (p true).current=b := P.current true
      let q₁ := wordBitMove q (wordBitCode b) .right
      have QQ : WordBitView q₁ ⟨b::outPre,[]⟩ := wordBitView_writeRight q ⟨outPre,[]⟩ b Q
      have PP := wordBitView_gather p pre src b P
      obtain ⟨t,q₂,E,F,V,L⟩ := ih (wordBitKeep p .right) (wordBitKeep r .right) q₁ src (b::pre)
        (b::outPre) (a::rPre) PP RR QQ
      have One : highSlotUpperTick (⟨.skip,p,r⟩,q)=((⟨.skip,wordBitKeep p .right,wordBitKeep r .right⟩,q₁),[]) := by
        simp [highSlotUpperTick,flatReciprocalShiftPairTick,highSlotAppend,O,B,D,q₁]
      refine ⟨t,q₂,?_,F,?_,?_⟩
      · rw [List.length_cons,execute.eq_2,One]
        simp only [E,List.nil_append]
      · simpa only [List.length_cons,paddedWindow,List.reverse_cons,List.append_assoc,List.singleton_append] using V
      · intro j
        simpa only [List.length_cons,paddedWindow,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
          List.append_assoc,List.singleton_append,q₁,wordBitMove,continuationBitStep] using L j

private theorem highSlotNoNewSkip (s : FlatReciprocalShiftPair) (H : s.phase≠.skip) :
    (flatReciprocalShiftPairTick s).1.phase≠.skip := by
  rcases s with ⟨p,x,r⟩
  cases p with
  | skip => contradiction
  | back => intro E;cases E
  | probe =>
    simp only [flatReciprocalShiftPairTick]
    split <;> (intro E;cases E)
  | ready => intro E;cases E

private theorem highSlotNoRewind (n : Nat) (s : FlatReciprocalShiftPair) (q : BaseBitPair)
    (H : s.phase≠.skip) : (execute highSlotUpperTick n (s,q)).1.2=q := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    have E : highSlotAppend s q=q := by
      rcases s with ⟨p,_,_⟩
      cases p <;> first | contradiction | rfl
    simp only [execute.eq_2,highSlotUpperTick,E]
    exact ih _ _ (highSlotNoNewSkip s H)

private theorem highSlotUpperRun (p r q : BaseBitPair) (src ruler pre outPre : List Bool)
    (P : WordBitView p ⟨pre,src⟩) (R : WordBitView r ⟨[],ruler⟩) (Q : WordBitView q ⟨outPre,[]⟩) :
    ∃ t q', execute highSlotUpperTick (3*ruler.length+3) (⟨.skip,p,r⟩,q)=((t,q'),[]) ∧
      t.phase=.ready ∧ WordBitView t.product ⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩ ∧
      WordBitView t.ruler ⟨[],ruler⟩ ∧
      WordBitView q' ⟨(paddedWindow ruler.length src).reverse++outPre,[]⟩ ∧
      (∀ j, (q' j).left=(paddedWindow ruler.length src).reverse.map (fun b => wordBitCode b j)++(q j).left) := by
  obtain ⟨t,E,F,V,W⟩ := flatReciprocalShiftPairRunFromCursor p r src ruler pre P R
  obtain ⟨c,q₁,Copy,Cp,Bits,H⟩ := highSlotUpperCopy p r q src ruler pre outPre [] P R Q
  let n := 3*ruler.length+3
  let run := execute highSlotUpperTick n (⟨.skip,p,r⟩,q)
  have T := highSlotUpperProjection n ⟨.skip,p,r⟩ q
  change (run.1.1,run.2)=execute flatReciprocalShiftPairTick n ⟨.skip,p,r⟩ at T
  rw [E] at T
  have K : run.1.2=q₁ := by
    change (execute highSlotUpperTick n (⟨.skip,p,r⟩,q)).1.2=q₁
    rw [show n=(ruler.length+1)+2*(ruler.length+1) by dsimp only [n];omega,execute_add,Copy]
    exact highSlotNoRewind _ c q₁ (by rw [Cp];intro E;cases E)
  have T₁ : run.1.1=t := congrArg Prod.fst T
  have T₂ : run.2=[] := congrArg Prod.snd T
  refine ⟨t,q₁,?_,F,V,W,Bits,H⟩
  change run=((t,q₁),[])
  exact Prod.ext (Prod.ext T₁ K) T₂

private theorem paddedWindowDrop (n m : Nat) (src : List Bool) :
    (paddedWindow (n+m) src).drop n=paddedWindow m (src.drop n) := by
  induction n generalizing src with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add]
    cases src with
    | nil => simpa only [paddedWindow,List.drop_succ_cons,List.drop_nil] using ih []
    | cons b src => simpa only [paddedWindow,List.drop_succ_cons] using ih src

/-- A typed projection of the two local phases. Both phases reuse
the same physical source and ruler; the low half leaves output alone. -/
inductive ReciprocalHighSlotLocal where
  | low (s : FlatReciprocalShiftPair) (q : BaseBitPair)
  | high (s : FlatReciprocalShiftPair) (q : BaseBitPair)

def reciprocalHighSlotLocalTick : ReciprocalHighSlotLocal → ReciprocalHighSlotLocal × List Bool
  | .low s q =>
    match s.phase with
    | .ready => (.high {s with phase:=.skip} q,[])
    | _ =>
      let t := flatReciprocalShiftPairTick s
      (.low t.1 q,t.2)
  | .high s q =>
    let t := highSlotUpperTick (s,q)
    (.high t.1.1 t.1.2,t.2)

private def highSlotLowDone (s : FlatReciprocalShiftPair) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem highSlotLowRoute (q : BaseBitPair) {s t : FlatReciprocalShiftPair} {n : Nat}
    (Run : execute flatReciprocalShiftPairTick n s=(t,[])) (H : t.phase=.ready) :
    ChargedSegment reciprocalHighSlotLocalTick (.low s q) (.high {t with phase:=.skip} q) [] (n+1) := by
  refine toomChargedRoute flatReciprocalShiftPairTick reciprocalHighSlotLocalTick highSlotLowDone
    (fun p => .low p q) (fun p => .high {p with phase:=.skip} q) ?_ ?_ ?_ Run ?_
  · intro s H
    rcases s with ⟨ph,_,_⟩
    cases ph <;> first | contradiction | rfl
  · intro s H
    rcases s with ⟨ph,_,_⟩
    cases ph <;> first | contradiction | rfl
  · intro s H
    rcases s with ⟨ph,_,_⟩
    cases ph <;> first | contradiction | rfl
  · simp only [highSlotLowDone,H]

private theorem highSlotHighRoute (n : Nat) (s : FlatReciprocalShiftPair) (q : BaseBitPair) :
    let t := execute highSlotUpperTick n (s,q)
    execute reciprocalHighSlotLocalTick n (.high s q)=(.high t.1.1 t.1.2,t.2) := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalHighSlotLocalTick,ih]

theorem reciprocalHighSlotLocalRun (p r q : BaseBitPair) (src ruler pre outPre : List Bool)
    (P : WordBitView p ⟨pre,src⟩) (R : WordBitView r ⟨[],ruler⟩) (Q : WordBitView q ⟨outPre,[]⟩) :
    let w := ruler.length
    let bits := (reciprocalBatchWindow (2*w) src 0).drop w
    ∃ t q', ChargedSegment reciprocalHighSlotLocalTick (.low ⟨.skip,p,r⟩ q) (.high t q') [] (6*w+7) ∧
      t.phase=.ready ∧ WordBitView t.product ⟨(src.take (2*w)).reverse++pre,src.drop (2*w)⟩ ∧
      WordBitView t.ruler ⟨[],ruler⟩ ∧ WordBitView q' ⟨bits.reverse++outPre,[]⟩ ∧
      (∀ j, (q' j).left=bits.reverse.map (fun b => wordBitCode b j)++(q j).left) := by
  intro w bits
  obtain ⟨mid,L,Lp,Ls,Lr⟩ := flatReciprocalShiftPairRunFromCursor p r src ruler pre P R
  let now : FlatReciprocalShiftPair := {mid with phase:=.skip}
  have A := highSlotLowRoute q L Lp
  obtain ⟨t,q',E,T,S,V,O,C⟩ :=
    highSlotUpperRun mid.product mid.ruler q (src.drop w) ruler ((src.take w).reverse++pre) outPre Ls Lr Q
  have B : ChargedSegment reciprocalHighSlotLocalTick (.high now q) (.high t q') [] (3*w+3) := by
    refine ⟨3*w+3,Nat.le_refl _,?_⟩
    rw [highSlotHighRoute]
    change execute highSlotUpperTick (3*w+3) (⟨.skip,mid.product,mid.ruler⟩,q)=((t,q'),[]) at E
    rw [show now=⟨.skip,mid.product,mid.ruler⟩ from rfl,E]
  have Cb : paddedWindow w (src.drop w)=bits := by
    dsimp only [bits,reciprocalBatchWindow]
    rw [Nat.mul_zero,List.drop_zero,two_mul,paddedWindowDrop]
  refine ⟨t,q',?_,T,?_,V,Cb ▸ O,Cb ▸ C⟩
  · obtain ⟨n,M,D⟩ := A.join B
    exact ⟨n,by omega,D⟩
  · rw [List.drop_drop] at S
    rwa [two_mul,List.take_add,List.reverse_append,List.append_assoc]

/-- Three injected pairs on an existing board. The outer carrier and
every nonselected physical pair are passed through verbatim. -/
structure ReciprocalHighSlotBoard (k : Nat) (Lane : Type) where
  high : Bool
  phase : FlatReciprocalShiftBitPhase
  bank : Lane → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def highSlotParts : ReciprocalHighSlotLocal → Bool × FlatReciprocalShiftPair × BaseBitPair
  | .low p q => (false,p,q)
  | .high p q => (true,p,q)

def reciprocalHighSlotRead {k : Nat} {Lane : Type} (b : Fin 3 ↪ Lane)
    (s : ReciprocalHighSlotBoard k Lane) : ReciprocalHighSlotLocal :=
  let scan : FlatReciprocalShiftPair := ⟨s.phase,s.bank (b 0),s.bank (b 1)⟩
  if s.high then .high scan (s.bank (b 2)) else .low scan (s.bank (b 2))

private def highSlotWireWrite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (v : ReciprocalHighSlotLocal) :
    ReciprocalHighSlotBoard k Lane :=
  let t := highSlotParts v
  {s with high := t.1,phase := t.2.1.phase,bank := fun j =>
    if j=b 0 then t.2.1.product else if j=b 1 then t.2.1.ruler else if j=b 2 then t.2.2 else s.bank j}

private theorem highSlotReadWrite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (v : ReciprocalHighSlotLocal) :
    reciprocalHighSlotRead b (highSlotWireWrite b s v)=v := by
  have K (x y : Fin 3) (N : x≠y) : b x≠b y := fun E => N (b.injective E)
  cases v with
  | low p q =>
    simp only [reciprocalHighSlotRead,highSlotWireWrite,highSlotParts,ite_eq_right (by decide : ¬ false=true),
      ite_true,ite_eq_right (K 1 0 (by decide)),ite_eq_right (K 2 0 (by decide)),ite_eq_right (K 2 1 (by decide))]
  | high p q =>
    simp only [reciprocalHighSlotRead,highSlotWireWrite,highSlotParts,ite_true,
      ite_eq_right (K 1 0 (by decide)),ite_eq_right (K 2 0 (by decide)),ite_eq_right (K 2 1 (by decide))]

def reciprocalHighSlotTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) : ReciprocalHighSlotBoard k Lane × List Bool :=
  let r := reciprocalHighSlotLocalTick (reciprocalHighSlotRead b s)
  (highSlotWireWrite b s r.1,r.2)

private theorem highSlotWireTrace {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (n : Nat) (s : ReciprocalHighSlotBoard k Lane) :
    let t := execute (reciprocalHighSlotTick b) n s
    (reciprocalHighSlotRead b t.1,t.2)=execute reciprocalHighSlotLocalTick n (reciprocalHighSlotRead b s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let s' := (reciprocalHighSlotTick b s).1
    have R : reciprocalHighSlotRead b s' = (reciprocalHighSlotLocalTick (reciprocalHighSlotRead b s)).1 :=
      highSlotReadWrite b s _
    have E := ih s'
    dsimp only at E
    rw [R] at E
    rw [execute.eq_2,execute.eq_2]
    have X := congrArg Prod.fst E
    have Y := congrArg Prod.snd E
    exact Prod.ext X (congrArg (List.append (reciprocalHighSlotTick b s).2) Y)

private theorem highSlotWireKeep {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (n : Nat) (s : ReciprocalHighSlotBoard k Lane) :
    let t := (execute (reciprocalHighSlotTick b) n s).1
    t.stack=s.stack ∧ t.depth=s.depth ∧ ∀ j, (∀ i, j≠b i) → t.bank j=s.bank j := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let s' := (reciprocalHighSlotTick b s).1
    have K := ih s'
    exact ⟨K.1,K.2.1,fun j N => (K.2.2 j N).trans (by
      change (highSlotWireWrite b s _).bank j=s.bank j
      simp only [highSlotWireWrite,ite_eq_right (N 0),ite_eq_right (N 1),ite_eq_right (N 2)])⟩

private theorem highSlotReadParts {k : Nat} {Lane : Type} (b : Fin 3 ↪ Lane)
    (s : ReciprocalHighSlotBoard k Lane) :
    highSlotParts (reciprocalHighSlotRead b s)=
      (s.high,⟨s.phase,s.bank (b 0),s.bank (b 1)⟩,s.bank (b 2)) := by
  cases E : s.high <;> simp only [reciprocalHighSlotRead,E,Bool.false_eq_true,ite_false,ite_true,highSlotParts]

structure ReciprocalHighSlotReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (src ruler pre outPre : List Bool) (start stop : ReciprocalHighSlotBoard k Lane) : Prop where
  physical : ChargedSegment (reciprocalHighSlotTick b) start stop [] (6*ruler.length+7)
  phase : stop.high=true ∧ stop.phase=.ready
  source : WordBitView (stop.bank (b 0))
    ⟨(src.take (2*ruler.length)).reverse++pre,src.drop (2*ruler.length)⟩
  rulerRestored : WordBitView (stop.bank (b 1)) ⟨[],ruler⟩
  compact : WordBitView (stop.bank (b 2)) ⟨((reciprocalBatchWindow (2*ruler.length) src 0).drop ruler.length).reverse++outPre,[]⟩
  compactHistory : ∀ lane, (stop.bank (b 2) lane).left =
    ((reciprocalBatchWindow (2*ruler.length) src 0).drop ruler.length).reverse.map (fun x => wordBitCode x lane)++
      (start.bank (b 2) lane).left
  stack : stop.stack=start.stack
  depth : stop.depth=start.depth
  other : ∀ j, (∀ i, j≠b i) → stop.bank j=start.bank j

set_option maxHeartbeats 650000 in
/-- Finish one resident wide slot, moving the genuine source by the
occupied part of 2w and the original compact output by exactly w.
Only the ruler rewinds. Neither source nor compact output is remounted. -/
theorem mountedReciprocalHighSlot {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (src ruler pre outPre : List Bool)
    (Start : s.high=false) (At : s.phase=.skip)
    (P : WordBitView (s.bank (b 0)) ⟨pre,src⟩)
    (R : WordBitView (s.bank (b 1)) ⟨[],ruler⟩)
    (Q : WordBitView (s.bank (b 2)) ⟨outPre,[]⟩) :
    ∃ t, ReciprocalHighSlotReceipt b src ruler pre outPre s t := by
  obtain ⟨t,q,⟨n,C,E⟩,Ready,X,Y,O,H⟩ := reciprocalHighSlotLocalRun _ _ _ src ruler pre outPre P R Q
  let run := execute (reciprocalHighSlotTick b) n s
  have T := highSlotWireTrace b n s
  change (reciprocalHighSlotRead b run.1,run.2)=execute reciprocalHighSlotLocalTick n (reciprocalHighSlotRead b s) at T
  have S : reciprocalHighSlotRead b s=.low ⟨.skip,s.bank (b 0),s.bank (b 1)⟩ (s.bank (b 2)) := by
    simp only [reciprocalHighSlotRead,Start,At,Bool.false_eq_true,ite_false]
  rw [S,E] at T
  have End : reciprocalHighSlotRead b run.1=.high t q := congrArg Prod.fst T
  have Words := congrArg highSlotParts End
  rw [highSlotReadParts] at Words
  have Rp : run.1.phase=t.phase := congrArg (fun p => p.2.1.phase) Words
  have Sp : run.1.bank (b 0)=t.product := congrArg (fun p => p.2.1.product) Words
  have Rr : run.1.bank (b 1)=t.ruler := congrArg (fun p => p.2.1.ruler) Words
  have Cq : run.1.bank (b 2)=q := congrArg (fun p => p.2.2) Words
  have K := highSlotWireKeep b n s
  have Quiet : run.2=[] := congrArg Prod.snd T
  exact ⟨run.1,⟨⟨n,C,Prod.ext rfl Quiet⟩,⟨congrArg Prod.fst Words,Rp.trans Ready⟩,
    Sp.symm ▸ X,Rr.symm ▸ Y,Cq.symm ▸ O,Cq.symm ▸ H,K.1,K.2.1,K.2.2⟩⟩

/-- One paid control gate for a later caller-selected slot. It does
not move a head or infer that another logical slot exists. -/
def reciprocalHighSlotAgainTick {k : Nat} {Lane : Type} (s : ReciprocalHighSlotBoard k Lane) :
    ReciprocalHighSlotBoard k Lane × List Bool :=
  match s.high,s.phase with
  | true,.ready => ({s with high:=false,phase:=.skip},[])
  | _,_ => (s,[])

theorem reciprocalHighSlotAgain {k : Nat} {Lane : Type} (s : ReciprocalHighSlotBoard k Lane)
    (H : s.high=true) (P : s.phase=.ready) :
    execute reciprocalHighSlotAgainTick 1 s=({s with high:=false,phase:=.skip},[]) := by
  simp only [execute.eq_2,reciprocalHighSlotAgainTick,H,P,execute.eq_1,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
