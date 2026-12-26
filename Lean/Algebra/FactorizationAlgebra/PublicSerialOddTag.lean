import FactorizationAlgebra.PublicSerialResidualContinue

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization.PublicFactorOutputCodec (natFrame width readCanonicalBits)
open PublicSerialResidualContinue.PackedRecordRelay (TagMode TagReply TagTick)

set_option autoImplicit false

/-- The selected physical pairs are the local tag, persistent modulus,
product, and the three already retired work pairs, in that order. -/
def wire : Fin 6 ↪ Fin 6 := ⟨![4,2,3,1,0,5],by decide⟩

abbrev Board (k : ℕ) := WiredSchoolbookState k (Fin 6)

/-- An actual initial/returned worksheet for one tag. The persistent
right operand stays on physical pair two between records. -/
structure Ready {k : ℕ} (b : Board k) (pword : List Bool) : Prop where
  modulus : WordBitView (b.bank (wire 1)) ⟨[],pword⟩
  tag : WordBitView (b.bank (wire 0)) ⟨[],[]⟩
  product : WordBitView (b.bank (wire 2)) ⟨[],[]⟩
  scratch : ∀ i : Fin 3, WordBitView (b.bank (wire (Fin.natAdd 3 i))) ⟨[],[]⟩

inductive Job where | backTag | backProduct | clearProduct | clearTag

def Job.wire : Job → Fin 6
  | .backTag | .clearTag => PublicSerialOddTag.wire 0
  | .backProduct | .clearProduct => PublicSerialOddTag.wire 2

inductive Phase where
  | load (last : Option Bool)
  | wipe (job : Job) (phase : FlatBaseWipeLanePhase)
  | multiply
  | trimGather
  | trimHigh
  | emit
  | bad

structure Context (k : ℕ) where
  phase : Phase
  board : Board k

private def put {k : ℕ} (b : Board k) (i : Fin 6) (a : BaseBitPair) : Board k :=
  {b with bank := Function.update b.bank i a}

@[simp] private theorem put_at {k : ℕ} (b : Board k) (i : Fin 6) (a : BaseBitPair) :
    (put b i a).bank i=a := by simp [put]

@[simp] private theorem put_other {k : ℕ} (b : Board k) (i j : Fin 6) (a : BaseBitPair)
    (ne : j≠i) : (put b i a).bank j=b.bank j := by simp [put,Function.update_of_ne ne]

@[simp] private theorem put_self {k : ℕ} (b : Board k) (i : Fin 6) :
    put b i (b.bank i)=b := by simp [put]

@[simp] private theorem put_put {k : ℕ} (b : Board k) (i : Fin 6) (a d : BaseBitPair) :
    put (put b i a) i d=put b i d := by simp [put,Function.update_idem]

private def mulReady {k : ℕ} (b : Board k) : Bool :=
  match b.phase with | .wipe .ready _ => true | _ => false

/-- A single tag transaction. The common relay owns the two packed
heads. They are handed back at the original count and the new right
fence; the temporary tag and product pairs are physically cleared. -/
def tagTick {k : ℕ} : TagTick (Context k) := fun c src out =>
  let b := c.board
  let fail : TagReply (Context k) := ⟨.bad,⟨.bad,b⟩,src,out⟩
  let more (ph : Phase) (z : Board k) : TagReply (Context k) := ⟨.more,⟨ph,z⟩,src,out⟩
  match c.phase with
  | .load last =>
    match src.rest with
    | .data x::xs =>
      if (b.bank (wire 0) false).current then fail
      else
        let z := put b (wire 0) (wordBitMove (b.bank (wire 0)) (wordBitCode x) .right)
        ⟨.more,⟨.load (some x),z⟩,⟨.data x::src.past,xs⟩,out⟩
    | .sep::xs =>
      if last == some true then
        ⟨.more,⟨.wipe .backTag .rewindStart,b⟩,⟨.sep::src.past,xs⟩,out⟩
      else fail
    | [] => fail
  | .wipe job .ready =>
    match job with
    | .backTag => more .multiply {b with phase := .seed .left}
    | .backProduct => more .emit b
    | .clearProduct => more (.wipe .clearTag .gather) b
    | .clearTag => ⟨.done,⟨.load none,b⟩,src,out⟩
  | .wipe job ph =>
    let q := (flatBaseWipeLaneTick ⟨ph,b.bank job.wire⟩).1
    more (.wipe job q.phase) (put b job.wire q.pair)
  | .multiply =>
    if mulReady b then more .trimGather b else more .multiply (wiredSchoolbookTick wire b).1
  | .trimGather =>
    let a := b.bank (wire 2)
    if (a false).current then more .trimGather (put b (wire 2) (wordBitKeep a .right))
    else more .trimHigh (put b (wire 2) (wordBitKeep a .left))
  | .trimHigh =>
    let a := b.bank (wire 2)
    if !(a false).current then fail
    else if (a true).current then more (.wipe .backProduct .rewind) b
    else more .trimGather (put b (wire 2) (wordBitMove a (fun _ => false) .stay))
  | .emit =>
    let q := (PublicSquarefreeMultiplicity.copyTick ⟨.issue,b.bank (wire 2),out⟩).1
    let z := put b (wire 2) q.word
    match q.phase with
    | .issue => ⟨.more,⟨.emit,z⟩,src,q.dest⟩
    | .backSource .rewindStart => ⟨.more,⟨.wipe .clearProduct .gather,z⟩,src,q.dest⟩
    | _ => fail
  | .bad => fail

private abbrev S (k : ℕ) := PublicSerialResidualContinue.PackedRecordRelay.State (Context k)

private abbrev tick {k : ℕ} : S k → S k × List Bool :=
  PublicSerialResidualContinue.PackedRecordRelay.tick tagTick

private def pending {k : ℕ} (ph : Phase) (b : Board k) (src out : PackedHead) (count : WordHead) : S k :=
  ⟨.tag,⟨ph,b⟩,src,out,count⟩

private def widthReady {k : ℕ} (b : Board k) (src out : PackedHead) (count : WordHead) : S k :=
  ⟨.width false,⟨.load none,b⟩,src,out,count⟩

private theorem next {k : ℕ} {a b : S k} (H : tick a=(b,[])) (n : ℕ) :
    execute tick (n+1) a=execute tick n b := by simp only [execute.eq_2,H,List.nil_append]

private theorem step {k : ℕ} {a b : S k} (H : tick a=(b,[])) :
    ChargedSegment tick a b [] 1 := ⟨1,by decide,by rw [next H]; rfl⟩

private theorem frames_load {k : ℕ} (b : Board k) (bs ps : List Bool) (last : Option Bool)
    (past tail : List PackedCell) (out : PackedHead) (count : WordHead)
    (W : WordBitView (b.bank (wire 0)) ⟨ps,[]⟩) :
    ∃ z, WordBitView (z.bank (wire 0)) ⟨bs.reverse++ps,[]⟩ ∧
      (∀ j, j≠wire 0 → z.bank j=b.bank j) ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      execute tick bs.length (pending (.load last) b ⟨past,bs.map PackedCell.data++tail⟩ out count) =
        (pending (.load (bs.getLast?.or last)) z ⟨bs.reverse.map PackedCell.data++past,tail⟩ out count,[]) := by
  induction bs generalizing b ps last past with
  | nil => exact ⟨b,W,fun _ _ => rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    let a := wordBitMove (b.bank (wire 0)) (wordBitCode x) .right
    let z := put b (wire 0) a
    have H : tick (pending (.load last) b ⟨past,(x::xs).map PackedCell.data++tail⟩ out count) =
        (pending (.load (some x)) z ⟨.data x::past,xs.map PackedCell.data++tail⟩ out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,W.current false,
        wordBitRead,z,a]
    have V : WordBitView (z.bank (wire 0)) ⟨x::ps,[]⟩ := by
      simpa only [z,put_at,a,List.tail_nil] using wordBitView_writeRight _ _ x W
    obtain ⟨q,Q,keep,S,D,J⟩ := ih z (x::ps) (some x) (.data x::past) V
    refine ⟨q,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Q,
      fun j ne => (keep j ne).trans (put_other _ _ _ _ ne),S,D,?_⟩
    rw [List.length_cons,next H]
    have lastEq : (x::xs).getLast?.or last=xs.getLast?.or (some x) := by
      cases xs with
      | nil => rfl
      | cons a t =>
        have N : a::t≠[] := by simp
        have E := List.getLast?_eq_some_getLast N
        change ((a::t).getLast?).or last=((a::t).getLast?).or (some x)
        rw [E]
        rfl
    simpa [lastEq,List.reverse_cons,List.map_append,List.append_assoc] using J

private theorem canonical_last {m : ℕ} (pos : 0<m) :
    (canonicalBits (width m) m).getLast?=some true := by
  let bs := canonicalBits (width m) m
  have E : bs.length=width m := canonicalBits_length _ _
  have N : bs≠[] := by
    intro K
    rw [K,List.length_nil] at E
    exact Nat.succ_ne_zero _ E.symm
  have P := List.dropLast_append_getLast N
  have L : bs.dropLast.length=Nat.log 2 m := by
    have H := congrArg List.length P
    simp only [List.length_append,List.length_cons,List.length_nil,E,width] at H
    omega
  have lower := Nat.pow_log_le_self 2 pos.ne'
  have V : represented id bs=m := readCanonicalBits _ _ (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  have tailZero (v : List Bool) : represented id (v++[false])=represented id v := by
    induction v with
    | nil => rfl
    | cons h t ih => simp only [List.cons_append,represented,ih]
  have T : bs.getLast N=true := by
    cases C : bs.getLast N with
    | true => rfl
    | false =>
      rw [C] at P
      have B := represented_lt id bs.dropLast
      rw [L,← tailZero, P,V] at B
      omega
  rw [List.getLast?_eq_some_getLast N,T]

private theorem frames_enter {k : ℕ} (b : Board k) (m : ℕ) (pos : 0<m)
    (past tail : List PackedCell) (out : PackedHead) (count : WordHead)
    (W : WordBitView (b.bank (wire 0)) ⟨[],[]⟩) :
    let bs := canonicalBits (width m) m
    ∃ z, WordBitView (z.bank (wire 0)) ⟨bs.reverse,[]⟩ ∧
      (∀ j, j≠wire 0 → z.bank j=b.bank j) ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment tick (pending (.load none) b ⟨past,natFrame m++tail⟩ out count)
        (pending (.wipe .backTag .rewindStart) z ⟨(natFrame m).reverse++past,tail⟩ out count)
        [] (width m+1) := by
  intro bs
  obtain ⟨z,V,keep,S,D,J⟩ := frames_load b bs [] none past (.sep::tail) out count W
  have H : bs.getLast?=some true := canonical_last pos
  simp only [H,Option.or,List.append_nil] at V J
  have E : bs.length=width m := canonicalBits_length _ _
  rw [E] at J
  have F : tick (pending (.load (some true)) z ⟨bs.reverse.map PackedCell.data++past,.sep::tail⟩ out count)=
      (pending (.wipe .backTag .rewindStart) z ⟨(natFrame m).reverse++past,tail⟩ out count,[]) := by
    simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,
      natFrame,packet,bs,List.reverse_append,List.map_reverse]
  refine ⟨z,V,keep,S,D,⟨_,Nat.le_refl _,?_⟩⟩
  rw [execute_add]
  have K : bs.map PackedCell.data++(.sep::tail)=natFrame m++tail := by
    simp [natFrame,packet,bs,List.append_assoc]
  rw [K] at J
  simp only [J,F,execute.eq_2,execute.eq_1,List.nil_append]

/-- Lift the known exact physical wipe/rewind to its ripe internal
stop. The following paid phase switch is not absorbed by this proof. -/
private theorem lift_wipe {k : ℕ} (j : Job) (b : Board k) (ph : FlatBaseWipeLanePhase)
    (src out : PackedHead) (count : WordHead) (n : ℕ) (a : BaseBitPair)
    (run : execute flatBaseWipeLaneTick n ⟨ph,b.bank j.wire⟩=(⟨.ready,a⟩,[])) :
    ChargedSegment tick (pending (.wipe j ph) b src out count)
      (pending (.wipe j .ready) (put b j.wire a) src out count) [] n := by
  let side (s : FlatBaseWipeLane) : Bool := match s.phase with | .ready => true | _ => false
  let wrap (s : FlatBaseWipeLane) : S k := pending (.wipe j s.phase) (put b j.wire s.pair) src out count
  have idle (s : FlatBaseWipeLane) (H : side s=true) : flatBaseWipeLaneTick s=(s,[]) := by
    rcases s with ⟨ph,_⟩
    cases ph <;> first | rfl | cases H
  have go (s : FlatBaseWipeLane) (H : side s=false) :
      tick (wrap s)=(wrap (flatBaseWipeLaneTick s).1,(flatBaseWipeLaneTick s).2) := by
    rcases s with ⟨ph,_⟩
    cases ph <;> simp [side] at H <;>
      simp [wrap,tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,flatBaseWipeLaneTick]
  obtain ⟨u,hu,U⟩ := PublicHigherCutoffFourth.before_switch side flatBaseWipeLaneTick tick wrap idle go
    n _ _ [] run
  exact ⟨u,hu,by simpa only [wrap,put_self] using U⟩


private structure Stable {k : ℕ} (i : Fin 6) (b z : Board k) : Prop where
  other : ∀ j, j≠i → z.bank j=b.bank j
  stack : z.stack=b.stack
  depth : z.depth=b.depth

private theorem Stable.refl {k : ℕ} (i : Fin 6) (b : Board k) : Stable i b b :=
  ⟨fun _ _ => rfl,rfl,rfl⟩

private theorem Stable.put {k : ℕ} (i : Fin 6) (b : Board k) (p : BaseBitPair) :
    Stable i b (put b i p) := ⟨fun _ h => put_other _ _ _ _ h,rfl,rfl⟩

private theorem Stable.trans {k : ℕ} {i : Fin 6} {b z u : Board k}
    (H : Stable i b z) (J : Stable i z u) : Stable i b u :=
  ⟨fun a ne => (J.other a ne).trans (H.other a ne),J.stack.trans H.stack,J.depth.trans H.depth⟩

private theorem gather_product {k : ℕ} (b : Board k) (past rs : List Bool) (src out : PackedHead)
    (count : WordHead) (W : WordBitView (b.bank (wire 2)) ⟨past,rs⟩) :
    ∃ z, Stable (wire 2) b z ∧ WordBitView (z.bank (wire 2)) ⟨rs.reverse++past,[]⟩ ∧
      execute tick rs.length (pending .trimGather b src out count)=
        (pending .trimGather z src out count,[]) := by
  induction rs generalizing b past with
  | nil => exact ⟨b,Stable.refl _ _,W,rfl⟩
  | cons x xs ih =>
    let z := put b (wire 2) (wordBitKeep (b.bank (wire 2)) .right)
    have H : tick (pending .trimGather b src out count)=(pending .trimGather z src out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,W.current false,
        wordBitRead,wordBitCode,z]
    have V : WordBitView (z.bank (wire 2)) ⟨x::past,xs⟩ := by
      simpa only [z,put_at] using wordBitView_gather _ _ _ _ W
    obtain ⟨u,F,U,E⟩ := ih z (x::past) V
    refine ⟨u,(Stable.put _ _ _).trans F,?_,?_⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using U
    · rw [List.length_cons,next H,E]

private theorem trim_zeros {k : ℕ} (b : Board k) (high : ℕ) (lo : List Bool) (src out : PackedHead)
    (count : WordHead)
    (W : WordBitView (b.bank (wire 2)) ⟨List.replicate high false++true::lo,[]⟩) :
    ∃ z, Stable (wire 2) b z ∧ WordBitView (z.bank (wire 2)) ⟨lo,[true]⟩ ∧
      execute tick (2*high+2) (pending .trimGather b src out count)=
        (pending (.wipe .backProduct .rewind) z src out count,[]) := by
  induction high generalizing b with
  | zero =>
    let z := put b (wire 2) (wordBitKeep (b.bank (wire 2)) .left)
    have H : tick (pending .trimGather b src out count)=(pending .trimHigh z src out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,W.current false,
        wordBitRead,z]
    have V : WordBitView (z.bank (wire 2)) ⟨lo,[true]⟩ := by
      simpa only [z,put_at] using wordBitView_moveLeft (b.bank (wire 2)) lo [] true W
    have T : tick (pending .trimHigh z src out count)=(pending (.wipe .backProduct .rewind) z src out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,V.current false,
        V.current true,wordBitRead,wordBitCode]
    exact ⟨z,Stable.put _ _ _,V,by rw [next H,next T]; rfl⟩
  | succ h ih =>
    let z := put b (wire 2) (wordBitKeep (b.bank (wire 2)) .left)
    let u := put z (wire 2) (wordBitMove (z.bank (wire 2)) (fun _ => false) .stay)
    have H : tick (pending .trimGather b src out count)=(pending .trimHigh z src out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,W.current false,
        wordBitRead,z]
    have V : WordBitView (z.bank (wire 2)) ⟨List.replicate h false++true::lo,[false]⟩ := by
      have W' : WordBitView (b.bank (wire 2)) ⟨false::(List.replicate h false++true::lo),[]⟩ := by
        simpa only [List.replicate_succ,List.cons_append] using W
      simpa only [z,put_at] using wordBitView_moveLeft _ _ [] false W'
    have T : tick (pending .trimHigh z src out count)=(pending .trimGather u src out count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,V.current false,
        V.current true,wordBitRead,wordBitCode,u]
    have U : WordBitView (u.bank (wire 2)) ⟨List.replicate h false++true::lo,[]⟩ := by
      simpa only [u,put_at] using wordBitView_eraseEnd _ _ _ V
    obtain ⟨q,K,Q,E⟩ := ih u U
    refine ⟨q,((Stable.put _ _ _).trans (Stable.put _ _ _)).trans K,Q,?_⟩
    rw [show 2*(h+1)+2=(2*h+2+1)+1 by omega,next H,next T,E]

/-- Erase exactly the real high zero suffix, stop at its occupied
high one, and rewind the trimmed product. No width is used by the
controller; the width split is only its charge and result certificate. -/
private theorem trim_exact {k : ℕ} (b : Board k) (low : List Bool) (high : ℕ)
    (src out : PackedHead) (count : WordHead)
    (W : WordBitView (b.bank (wire 2)) ⟨[],(low++[true])++List.replicate high false⟩) :
    ∃ z, Stable (wire 2) b z ∧ WordBitView (z.bank (wire 2)) ⟨[],low++[true]⟩ ∧
      ChargedSegment tick (pending .trimGather b src out count) (pending .emit z src out count)
        [] (((low++[true])++List.replicate high false).length+(2*high+2)+(low.length+2)+1) := by
  let bits := (low++[true])++List.replicate high false
  obtain ⟨a,A,V,E⟩ := gather_product b [] bits src out count W
  have P : WordBitView (a.bank (wire 2)) ⟨List.replicate high false++true::low.reverse,[]⟩ := by
    simpa [bits,List.reverse_append,List.reverse_replicate,List.append_assoc] using V
  obtain ⟨z,Z,Q,J⟩ := trim_zeros a high low.reverse src out count P
  obtain ⟨u,R,U⟩ := wipeRewindScan _ _ [] true Q
  simp only [List.length_reverse,List.reverse_reverse] at R U
  have V1 : ChargedSegment tick (pending .trimGather b src out count)
      (pending .trimGather a src out count) [] bits.length := ⟨_,Nat.le_refl _,E⟩
  have V2 : ChargedSegment tick (pending .trimGather a src out count)
      (pending (.wipe .backProduct .rewind) z src out count) [] (2*high+2) := ⟨_,Nat.le_refl _,J⟩
  have V3 := lift_wipe .backProduct z .rewind src out count _ _ R
  let q := put z (wire 2) u
  have V4 : ChargedSegment tick (pending (.wipe .backProduct .ready) q src out count)
      (pending .emit q src out count) [] 1 := step rfl
  exact ⟨q,(A.trans Z).trans (Stable.put _ _ _),by simpa only [q,put_at] using U,
    by simpa only [bits,List.nil_append] using (((V1.join V2).join V3).join V4)⟩


private def mulBoard {k : ℕ} (b : Board k) : Board k × List Bool :=
  ((wiredSchoolbookTick wire b).1,[])

private theorem mul_board_state {k : ℕ} (n : ℕ) (b : Board k) :
    execute mulBoard n b=((execute (wiredSchoolbookTick wire) n b).1,[]) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,mulBoard,ih,List.nil_append]

private theorem mul_idle {k : ℕ} (b : Board k) (H : mulReady b=true) :
    mulBoard b=(b,[]) := by
  rcases b with ⟨ph,bank,st,de⟩
  cases ph <;> simp [mulReady] at H
  rename_i a lanes
  cases a <;> simp at H
  let s : Board k := ⟨.wipe .ready lanes,bank,st,de⟩
  have E : (wiredSchoolbookTick wire s).1.bank=bank := by
    funext j
    fin_cases j <;> rfl
  change ((wiredSchoolbookTick wire s).1,[])=(s,[])
  have K : (wiredSchoolbookTick wire s).1=s := by
    change (⟨.wipe .ready lanes,(wiredSchoolbookTick wire s).1.bank,st,de⟩ : Board k)=s
    rw [E]
  rw [K]

private theorem lift_mul {k : ℕ} (b z : Board k) (src out : PackedHead) (count : WordHead)
    (cost : ℕ) (ready : ∃ lanes, z.phase=.wipe .ready lanes)
    (H : ChargedSegment (wiredSchoolbookTick wire) b z [] cost) :
    ChargedSegment tick (pending .multiply b src out count) (pending .trimGather z src out count)
      [] (cost+1) := by
  obtain ⟨n,hn,N⟩ := H
  have E : execute mulBoard n b=(z,[]) := by rw [mul_board_state,N]
  let wrap (q : Board k) := pending .multiply q src out count
  have go (q : Board k) (h : mulReady q=false) :
      tick (wrap q)=(wrap (mulBoard q).1,(mulBoard q).2) := by
    simp [wrap,tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,h,mulBoard]
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch mulReady mulBoard
    tick wrap mul_idle go n b z [] E
  have V : ChargedSegment tick (wrap b) (wrap z) [] cost := ⟨j,hj.trans hn,J⟩
  have E' : mulReady z=true := by obtain ⟨q,Q⟩ := ready; simp [mulReady,Q]
  have F : ChargedSegment tick (wrap z) (pending .trimGather z src out count) [] 1 :=
    step (by simp [wrap,tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,E'])
  simpa only [List.nil_append] using V.join F

private theorem emit_walk {k : ℕ} (b : Board k) (bits past : List Bool) (out : List PackedCell)
    (src : PackedHead) (count : WordHead) (W : WordBitView (b.bank (wire 2)) ⟨past,bits⟩) :
    ∃ z, Stable (wire 2) b z ∧ WordBitView (z.bank (wire 2)) ⟨bits.reverse++past,[]⟩ ∧
      execute tick bits.length (pending .emit b src ⟨out,[]⟩ count)=
        (pending .emit z src ⟨bits.reverse.map PackedCell.data++out,[]⟩ count,[]) := by
  induction bits generalizing b past out with
  | nil => exact ⟨b,Stable.refl _ _,W,rfl⟩
  | cons x xs ih =>
    let z := put b (wire 2) (wordBitKeep (b.bank (wire 2)) .right)
    have H : tick (pending .emit b src ⟨out,[]⟩ count)=
        (pending .emit z src ⟨.data x::out,[]⟩ count,[]) := by
      simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,
        PublicSquarefreeMultiplicity.copyTick,W.current false,W.current true,wordBitRead,wordBitCode,z]
    have V : WordBitView (z.bank (wire 2)) ⟨x::past,xs⟩ := by
      simpa only [z,put_at] using wordBitView_gather _ _ _ _ W
    obtain ⟨u,F,U,E⟩ := ih z (x::past) (.data x::out) V
    refine ⟨u,(Stable.put _ _ _).trans F,?_,?_⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using U
    · rw [List.length_cons,next H]
      simpa [List.reverse_cons,List.map_append,List.append_assoc] using E

private theorem emit_fence {k : ℕ} (b : Board k) (bits : List Bool) (nonempty : bits≠[])
    (src : PackedHead) (out : List PackedCell) (count : WordHead)
    (W : WordBitView (b.bank (wire 2)) ⟨[],bits⟩) :
    ∃ z, Stable (wire 2) b z ∧ WordBitView (z.bank (wire 2)) ⟨bits.reverse,[]⟩ ∧
      ChargedSegment tick (pending .emit b src ⟨out,[]⟩ count)
        (pending (.wipe .clearProduct .gather) z src ⟨(packet bits).reverse++out,[]⟩ count)
        [] (bits.length+1) := by
  obtain ⟨z,K,V,E⟩ := emit_walk b bits [] out src count W
  simp only [List.append_nil] at V
  have J : tick (pending .emit z src ⟨bits.reverse.map PackedCell.data++out,[]⟩ count)=
      (pending (.wipe .clearProduct .gather) z src ⟨(packet bits).reverse++out,[]⟩ count,[]) := by
    simp [tick,pending,PublicSerialResidualContinue.PackedRecordRelay.tick,tagTick,
      PublicSquarefreeMultiplicity.copyTick,V.current false,wordBitRead,nonempty,packet,List.reverse_append,
      List.map_reverse]
  refine ⟨z,K,V,⟨_,Nat.le_refl _,?_⟩⟩
  rw [execute_add,E]
  simp only [execute.eq_2,execute.eq_1,J,List.nil_append]


private theorem padValue (bs : List Bool) (n : ℕ) :
    represented id (bs++List.replicate n false)=represented id bs := by
  induction bs with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      have H : represented id (List.replicate n false)=0 := by simpa [represented] using ih
      simp [List.replicate_succ,represented,bitN,H]
  | cons a as ih => simp only [List.cons_append,represented,ih]

private theorem canonical_trim (bits : List Bool) {q : ℕ} (pos : 0<q) (V : represented id bits=q) :
    let cs := canonicalBits (width q) q
    (∃ pre, cs=pre++[true]) ∧ bits=cs++List.replicate (bits.length-width q) false := by
  intro cs
  have B : q<2^bits.length := V ▸ represented_lt id bits
  have U : width q≤bits.length := Nat.log_lt_of_lt_pow pos.ne' B
  have H := canonical_last pos
  have N : cs≠[] := by
    intro E
    have I : cs.getLast?=some true := H
    rw [E] at I
    cases I
  have T : cs.getLast N=true := by
    have I : cs.getLast?=some true := H
    rw [List.getLast?_eq_some_getLast N] at I
    exact Option.some.inj I
  refine ⟨⟨cs.dropLast,by rw [← T,List.dropLast_append_getLast]⟩,?_⟩
  apply sameBits
  · have L : cs.length=width q := canonicalBits_length _ _
    simp only [List.length_append,L,List.length_replicate]
    omega
  · rw [V,padValue]
    exact (readCanonicalBits (width q) q (Nat.lt_pow_succ_log_self (by decide : 1<2) _)).symm

/-- Per-record charge, after the common relay has entered its tag
phase. The two cleanup sweeps are on arithmetic pairs, not packed
head rewinds. -/
def tagCost (p m modulusWidth : ℕ) : ℕ :=
  let v := width m
  let d := v+modulusWidth
  let u := width (p*m)
  let h := d-u
  (v+1)+(v+2)+1+(flatBaseMixedPhysicalBudget v modulusWidth+1)+
    (d+(2*h+2)+(u+1)+1)+(u+1)+(u+2)+1+(2*v+2)+1

/-- Run one positive canonical tag on the selected already boarded
physical workspace. It consumes exactly the old tag, appends the
new canonical tag to the same output fence, and restores the
between-record workspace. No header count or coefficient is read. -/
theorem tag_exact {k : ℕ} (b : Board k) (p m : ℕ) (pword : List Bool)
    (P : 0<p) (Mpos : 0<m) (pValue : represented id pword=p) (R : Ready b pword)
    (past tail out : List PackedCell) (count : WordHead) :
    ∃ z, Ready z pword ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (PublicSerialResidualContinue.PackedRecordRelay.tick tagTick)
        ⟨.tag,⟨.load none,b⟩,⟨past,natFrame m++tail⟩,⟨out,[]⟩,count⟩
        ⟨.width false,⟨.load none,z⟩,⟨(natFrame m).reverse++past,tail⟩,
          ⟨(natFrame (p*m)).reverse++out,[]⟩,count⟩
        [] (tagCost p m pword.length) := by
  let bits := canonicalBits (width m) m
  let src : PackedHead := ⟨(natFrame m).reverse++past,tail⟩
  let dst : PackedHead := ⟨out,[]⟩
  have L : bits.length=width m := canonicalBits_length _ _
  obtain ⟨a,A,off,AS,AD,Load⟩ := frames_enter b m Mpos past tail dst count R.tag
  obtain ⟨w,W,V⟩ := flatBaseWipeRewindRun _ bits.reverse A
  simp only [List.length_reverse,List.reverse_reverse,L] at W V
  have Back := lift_wipe .backTag a .rewindStart src dst count _ _ W
  let t := put a (wire 0) w
  let seed : Board k := {t with phase := .seed .left}
  have Start : ChargedSegment tick (pending (.wipe .backTag .ready) t src dst count)
      (pending .multiply seed src dst count) [] 1 := step rfl
  have left : WordBitView (seed.bank (wire 0)) ⟨[],bits⟩ := by simpa only [seed,t,put_at] using V
  have keepSeed (i : Fin 6) (ne : i≠wire 0) : seed.bank i=b.bank i :=
    (put_other _ _ _ _ ne).trans (off i ne)
  have right : WordBitView (seed.bank (wire 1)) ⟨[],pword⟩ := by
    rw [keepSeed _ (by decide)]
    exact R.modulus
  have blank (j : Fin 4) : WordBitView (seed.bank (wire (Fin.natAdd 2 j))) ⟨[],[]⟩ := by
    fin_cases j
    · change WordBitView (seed.bank (wire 2)) _
      rw [keepSeed _ (by decide)]
      exact R.product
    · change WordBitView (seed.bank (wire (Fin.natAdd 3 (0 : Fin 3)))) _
      rw [keepSeed _ (by decide)]
      exact R.scratch 0
    · change WordBitView (seed.bank (wire (Fin.natAdd 3 (1 : Fin 3)))) _
      rw [keepSeed _ (by decide)]
      exact R.scratch 1
    · change WordBitView (seed.bank (wire (Fin.natAdd 3 (2 : Fin 3)))) _
      rw [keepSeed _ (by decide)]
      exact R.scratch 2
  obtain ⟨prod,U⟩ := mountedWiredSchoolbookProduct wire seed bits pword rfl left right blank
  have Mul := lift_mul seed prod src dst count _ U.phase U.steps
  rw [L] at Mul
  let q := p*m
  let product := flatBaseMixedProduct bits pword
  let canon := canonicalBits (width q) q
  let trailing := product.length-width q
  have qpos : 0<q := Nat.mul_pos P Mpos
  have qValue : represented id product=q := by
    have B : represented id bits=m := readCanonicalBits _ _ (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
    simpa only [product,q,pValue,B,Nat.mul_comm] using U.value
  obtain ⟨⟨pre,preEq⟩,prodEq⟩ := canonical_trim product qpos qValue
  change canon=pre++[true] at preEq
  change product=canon++List.replicate trailing false at prodEq
  have T : WordBitView (prod.bank (wire 2)) ⟨[],(pre++[true])++List.replicate trailing false⟩ := by
    have H : WordBitView (prod.bank (wire 2)) ⟨[],product⟩ := U.product
    rwa [prodEq,preEq] at H
  obtain ⟨trimmed,J,trimV,Trim⟩ := trim_exact prod pre trailing src dst count T
  have trimV' : WordBitView (trimmed.bank (wire 2)) ⟨[],canon⟩ := by rwa [preEq]
  have C : canon≠[] := by rw [preEq]; simp
  obtain ⟨emitted,E,EV,Emit⟩ := emit_fence trimmed canon C src out count trimV'
  have Q : Stable (wire 2) prod emitted := J.trans E
  obtain ⟨clearProduct,clearProductRun,clearProductV⟩ :=
    flatBaseWipeEraseRun _ _ _ EV
  have ClearProduct := lift_wipe .clearProduct emitted .gather src ⟨(packet canon).reverse++out,[]⟩
    count _ _ clearProductRun
  let u := put emitted (wire 2) clearProduct
  have ClearSwitch : ChargedSegment tick
      (pending (.wipe .clearProduct .ready) u src ⟨(packet canon).reverse++out,[]⟩ count)
      (pending (.wipe .clearTag .gather) u src ⟨(packet canon).reverse++out,[]⟩ count) [] 1 := step rfl
  have updated : Stable (wire 2) prod u := Q.trans (Stable.put _ _ _)
  have tag : WordBitView (u.bank (wire 0)) ⟨[],bits⟩ := by
    rw [updated.other _ (by decide)]
    exact U.left
  obtain ⟨clearTag,clearTagRun,clearTagV⟩ := flatBaseWipeEraseRun _ _ _ tag
  have ClearTag := lift_wipe .clearTag u .gather src ⟨(packet canon).reverse++out,[]⟩ count _ _ clearTagRun
  let z := put u (wire 0) clearTag
  have Finish : ChargedSegment tick
      (pending (.wipe .clearTag .ready) z src ⟨(packet canon).reverse++out,[]⟩ count)
      (widthReady z src ⟨(packet canon).reverse++out,[]⟩ count) [] 1 := step rfl
  have keepEnd (i : Fin 6) (n0 : i≠wire 0) (n2 : i≠wire 2) : z.bank i=prod.bank i :=
    (put_other _ _ _ _ n0).trans (updated.other _ n2)
  have ready : Ready z pword := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [keepEnd _ (by decide) (by decide)]
      exact U.right
    · simpa only [z,put_at] using clearTagV
    · rw [show z.bank (wire 2)=u.bank (wire 2) from put_other _ _ _ _ (by decide)]
      simpa only [u,put_at] using clearProductV
    · intro i
      have n0 : wire (Fin.natAdd 3 i)≠wire 0 := by fin_cases i <;> decide
      have n2 : wire (Fin.natAdd 3 i)≠wire 2 := by fin_cases i <;> decide
      rw [keepEnd _ n0 n2]
      exact U.clean i
  have stack : z.stack=b.stack :=
    updated.stack.trans (U.stack.trans AS)
  have depth : z.depth=b.depth :=
    updated.depth.trans (U.depth.trans AD)
  have trimLen : ((pre++[true])++List.replicate trailing false).length=width m+pword.length := by
    rw [← preEq,← prodEq]
    simp [product,flatBaseMixedProduct,canonicalBits_length,L]
  have canonLen : canon.length=width q := canonicalBits_length _ _
  have lowLen : pre.length+2=width q+1 := by
    rw [preEq,List.length_append,List.length_cons,List.length_nil] at canonLen
    omega
  have Trail : trailing=width m+pword.length-width q := by
    simp [trailing,product,flatBaseMixedProduct,canonicalBits_length,L]
  have Cpa : eraseCost canon.reverse ([] : List Bool)=width q+2 := by
    simp [eraseCost,canonLen]
  have Cta : eraseCost ([] : List Bool) bits=2*width m+2 := by simp [eraseCost,L]
  rw [trimLen,lowLen,Trail] at Trim
  rw [canonLen] at Emit
  rw [Cpa] at ClearProduct
  rw [Cta] at ClearTag
  have run := ((((((((Load.join Back).join Start).join Mul).join Trim).join Emit).join
    ClearProduct).join ClearSwitch).join ClearTag).join Finish
  exact ⟨z,ready,stack,depth,run⟩


/-- The common relay's entry tick is included. Only the exact same
returned count boundary and reusable board are offered to its body. -/
theorem append_tag {k : ℕ} (b : Board k) (p m : ℕ) (pword : List Bool)
    (P : 0<p) (Mpos : 0<m) (pValue : represented id pword=p) (R : Ready b pword)
    (past tail out : List PackedCell) (count : WordHead) :
    ∃ z, Ready z pword ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (PublicSerialResidualContinue.PackedRecordRelay.tick tagTick)
        ⟨.between,⟨.load none,b⟩,⟨past,natFrame m++tail⟩,⟨out,[]⟩,count⟩
        ⟨.width false,⟨.load none,z⟩,⟨(natFrame m).reverse++past,tail⟩,
          ⟨(natFrame (p*m)).reverse++out,[]⟩,count⟩
        [] (1+tagCost p m pword.length) := by
  let bits := canonicalBits (width m) m
  have E : bits.length=width m := canonicalBits_length _ _
  have N : bits≠[] := by
    intro W
    rw [W,List.length_nil] at E
    exact Nat.succ_ne_zero _ E.symm
  have H : tick ⟨.between,⟨.load none,b⟩,⟨past,natFrame m++tail⟩,⟨out,[]⟩,count⟩ =
      (pending (.load none) b ⟨past,natFrame m++tail⟩ ⟨out,[]⟩ count,[]) := by
    have B : natFrame m=packet bits := rfl
    rw [B]
    cases W : bits with
    | nil => exact (N W).elim
    | cons x xs => rfl
  obtain ⟨z,Z,U,V,T⟩ := tag_exact b p m pword P Mpos pValue R past tail out count
  exact ⟨z,Z,U,V,by simpa only [List.nil_append] using (step H).join T⟩

namespace Prep

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffScale

inductive Scrap where | accumulator | product

def Scrap.port : Scrap → Fin 6
  | .accumulator => wire 3
  | .product => wire 2

inductive State (k : ℕ) where
  | copy (s : ModulusCopy.Mounted k)
  | erase (j : Scrap) (r : Row) (b : Board k) (p : FlatBaseWipeLanePhase)
  | ready (r : Row) (b : Board k)

private def afterErase {k : ℕ} (j : Scrap) (r : Row) (b : Board k) : State k :=
  match j with
  | .accumulator => .erase .product r b .gather
  | .product => .ready r b

/-- Borrow the real modulus into its persistent operand pair, then
clear the two retired occupied lanes of this same board. -/
def tick {k : ℕ} : State k → State k × List Bool
  | .copy (.copying r b (.back .ready)) => (.erase .accumulator r b .gather,[])
  | .copy s =>
    let q := ModulusCopy.mountedTick s
    (.copy q.1,q.2)
  | .erase j r b .ready => (afterErase j r b,[])
  | .erase j r b p =>
    let q := flatBaseWipeLaneTick ⟨p,b.bank j.port⟩
    (.erase j r (put b j.port q.1.pair) q.1.phase,q.2)
  | s@(.ready _ _) => (s,[])

def start {k : ℕ} (r : Row) (b : Board k) : State k := .copy (.wiping r b .gather)

def stop {k : ℕ} (r : Row) (b : Board k) : State k := .ready r b

/-- Times the three original erases, one forward/rewind copy, the
copy's internal gate and each successive preparation handoff. -/
def cost (C : ℕ) (pword fourthWord : List Bool) : ℕ :=
  (eraseCost [] (constantWord C)+1+(2*pword.length+3))+1+
    (eraseCost [] fourthWord+1)+(eraseCost [] (flatBaseMixedProduct fourthWord (constantWord C))+1)

private def copyReady {k : ℕ} : ModulusCopy.Mounted k → Bool
  | .copying _ _ (.back .ready) => true
  | _ => false

private theorem liftModulus {k : ℕ} (r : Row) (b z : Board k) (cap : ℕ)
    (H : ChargedSegment ModulusCopy.mountedTick (.wiping r b .gather) (.copying r z (.back .ready)) [] cap) :
    ChargedSegment tick (start r b) (.erase .accumulator r z .gather) [] (cap+1) := by
  have I (s : ModulusCopy.Mounted k) (h : copyReady s=true) :
      ModulusCopy.mountedTick s=(s,[]) := by
    cases s with
    | wiping r b q => cases h
    | copying r b p =>
      cases p with
      | forward => cases h
      | back q =>
        cases q with
        | ready =>
          cases r
          simp [ModulusCopy.mountedTick,ModulusCopy.tick,flatBaseWipeLaneTick,ModulusCopy.putPair]
          rfl
        | _ => cases h
  have G (s : ModulusCopy.Mounted k) (h : copyReady s=false) :
      tick (.copy s)=(.copy (ModulusCopy.mountedTick s).1,(ModulusCopy.mountedTick s).2) := by
    cases s with
    | wiping r b q => rfl
    | copying r b p => cases p with
      | forward => rfl
      | back q => cases q <;> first | rfl | cases h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨t,ht,T⟩ := PublicHigherCutoffFourth.before_switch copyReady ModulusCopy.mountedTick
    tick State.copy I G n _ _ [] N
  have P : ChargedSegment tick (start r b) (.copy (.copying r z (.back .ready))) [] cap :=
    ⟨t,ht.trans hn,T⟩
  have E : ChargedSegment tick (.copy (.copying r z (.back .ready)))
      (.erase .accumulator r z .gather) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.nil_append] using P.join E

private theorem eraseExact {k : ℕ} (j : Scrap) (r : Row) (b : Board k) (old : List Bool)
    (V : WordBitView (b.bank j.port) ⟨[],old⟩) :
    ∃ a, WordBitView a ⟨[],[]⟩ ∧ ChargedSegment tick (.erase j r b .gather)
      (afterErase j r (put b j.port a)) [] (eraseCost [] old+1) := by
  obtain ⟨a,E,A⟩ := flatBaseWipeEraseRun (b.bank j.port) [] old V
  let ready (x : FlatBaseWipeLane) : Bool := match x.phase with | .ready => true | _ => false
  let wrap (x : FlatBaseWipeLane) : State k := .erase j r (put b j.port x.pair) x.phase
  have I (x : FlatBaseWipeLane) (h : ready x=true) : flatBaseWipeLaneTick x=(x,[]) := by
    rcases x with ⟨q,a'⟩
    cases q <;> first | rfl | cases h
  have G (x : FlatBaseWipeLane) (h : ready x=false) :
      tick (wrap x)=(wrap (flatBaseWipeLaneTick x).1,(flatBaseWipeLaneTick x).2) := by
    rcases x with ⟨q,a'⟩
    cases q with
    | ready => cases h
    | _ => simp only [wrap,tick,put_at,put_put]
  obtain ⟨t,ht,T⟩ := PublicHigherCutoffFourth.before_switch ready flatBaseWipeLaneTick tick wrap I G _ _ _ [] E
  have L : ChargedSegment tick (.erase j r b .gather) (.erase j r (put b j.port a) .ready)
      [] (eraseCost [] old) := ⟨t,ht,by simpa only [wrap,put_self] using T⟩
  have R : ChargedSegment tick (.erase j r (put b j.port a) .ready)
      (afterErase j r (put b j.port a)) [] 1 := ⟨1,by decide,rfl⟩
  exact ⟨a,A,by simpa only [List.nil_append] using L.join R⟩

/-- An authenticated original cutoff bank becomes ready for the
first odd-tag record. The original row is literally the same at the
endpoint, and only the three advertised physical pairs have changed. -/
theorem mounted_exact {C k : ℕ} (r : Row) (b : Board k) (pword : List Bool)
    (source : r.frame.modulus=⟨[],pword⟩) (retained : RetainedScale C b)
    (tag : TagPairBlank b) :
    ∃ fourthWord : List Bool, ∃ z : Board k,
      WordBitView (b.bank (wire 3)) ⟨[],fourthWord⟩ ∧ Ready z pword ∧
      (∀ j, j≠wire 1 → j≠wire 3 → j≠wire 2 → z.bank j=b.bank j) ∧
      z.phase=b.phase ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment tick (start r b) (stop r z) [] (cost C pword fourthWord) := by
  obtain ⟨bits,owned⟩ := retained
  let product := flatBaseMixedProduct bits (constantWord C)
  have oldMod : WordBitView (b.bank ModulusCopy.wire) ⟨[],constantWord C⟩ := owned 2 (by decide)
  have oldAcc : WordBitView (b.bank (wire 3)) ⟨[],bits⟩ := owned 1 (by decide)
  have oldProd : WordBitView (b.bank (wire 2)) ⟨[],product⟩ := owned 3 (by decide)
  obtain ⟨p,P,M,other,phase,stack,depth⟩ := ModulusCopy.mounted_exact r b pword (constantWord C) source oldMod
  let b₀ := ModulusCopy.putPair b p
  have acc : WordBitView (b₀.bank (wire 3)) ⟨[],bits⟩ := by
    rw [other _ (by decide : wire 3≠ModulusCopy.wire)]
    exact oldAcc
  obtain ⟨a,A,U⟩ := eraseExact .accumulator r b₀ bits acc
  let b₁ := put b₀ (wire 3) a
  have prod : WordBitView (b₁.bank (wire 2)) ⟨[],product⟩ := by
    rw [show b₁.bank (wire 2)=b₀.bank (wire 2) from put_other _ _ _ _ (by decide),
      other _ (by decide : wire 2≠ModulusCopy.wire)]
    exact oldProd
  obtain ⟨v,V,W⟩ := eraseExact .product r b₁ product prod
  let z := put b₁ (wire 2) v
  have keep (j : Fin 6) (h₁ : j≠wire 1) (h₂ : j≠wire 3) (h₃ : j≠wire 2) :
      z.bank j=b.bank j :=
    (put_other _ _ _ _ h₃).trans ((put_other _ _ _ _ h₂).trans (other _ h₁))
  have mod : WordBitView (z.bank (wire 1)) ⟨[],pword⟩ := by
    rw [show z.bank (wire 1)=b₁.bank (wire 1) from put_other _ _ _ _ (by decide),
      show b₁.bank (wire 1)=b₀.bank (wire 1) from put_other _ _ _ _ (by decide)]
    simpa only [b₀,show wire 1=ModulusCopy.wire by decide,ModulusCopy.readPair] using P
  have Tg : WordBitView (z.bank (wire 0)) ⟨[],[]⟩ := by
    rw [keep _ (by decide) (by decide) (by decide)]
    exact tag
  have Pr : WordBitView (z.bank (wire 2)) ⟨[],[]⟩ := by simpa only [z,put_at] using V
  have work (j : Fin 3) : WordBitView (z.bank (wire (Fin.natAdd 3 j))) ⟨[],[]⟩ := by
    fin_cases j
    · change WordBitView (z.bank (wire 3)) ⟨[],[]⟩
      rw [show z.bank (wire 3)=b₁.bank (wire 3) from put_other _ _ _ _ (by decide)]
      simpa only [b₁,put_at] using A
    · change WordBitView (z.bank (wire 4)) ⟨[],[]⟩
      rw [keep _ (by decide) (by decide) (by decide)]
      exact owned 0 (by decide)
    · change WordBitView (z.bank (wire 5)) ⟨[],[]⟩
      rw [keep _ (by decide) (by decide) (by decide)]
      exact owned 5 (by decide)
  have D₀ := liftModulus r b b₀ _ M
  have D₁ : ChargedSegment tick (.erase .accumulator r b₀ .gather)
      (.erase .product r b₁ .gather) [] (eraseCost [] bits+1) := U
  have D₂ : ChargedSegment tick (.erase .product r b₁ .gather)
      (stop r z) [] (eraseCost [] product+1) := W
  exact ⟨bits,z,oldAcc,⟨mod,Tg,Pr,work⟩,keep,phase,stack,depth,
    by simpa only [cost,product,List.nil_append] using (D₀.join D₁).join D₂⟩

end Prep

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialResidualContinue

/-- Multiply each positive tag by the same positive resident integer. The coefficient
packets over `ZMod p` and the shared body relay are unchanged. -/
theorem append_scaled_list {k p : ℕ} [Fact p.Prime] (b : Board k) (s : ℕ) (sword : List Bool)
    (spos : 0 < s) (value : represented id sword=s) (R : Ready b sword)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (before : List PackedCell) :
    let source := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    ∃ z, Ready z sword ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (PackedRecordRelay.tick tagTick)
        ⟨.between,⟨.load none,b⟩,⟨[],source⟩,⟨before,[]⟩,⟨[],[]⟩⟩
        ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩
        [] (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs) := by
  let ok (c : Context k) : Prop :=
    c.phase=.load none ∧ Ready c.board sword ∧ c.board.stack=b.stack ∧ c.board.depth=b.depth
  have H := PackedRecordRelay.append_records tagTick ok (fun m => s*m)
    (fun m => 1+tagCost s m sword.length) ?_ rs tags ⟨.load none,b⟩
    ⟨rfl,R,rfl,rfl⟩ [] before
  · intro source scaled
    obtain ⟨⟨ph,z⟩,⟨phase,hz,stack,depth⟩,E⟩ := H
    cases phase
    exact ⟨z,hz,stack,depth,by simpa only [List.append_nil,source,scaled] using E⟩
  · rintro ⟨ph,c⟩ ⟨phase,hc,stack,depth⟩ m positive past tail out
    cases phase
    obtain ⟨z,hz,zstack,zdepth,E⟩ := append_tag c s m sword spos
      positive value hc past tail out ⟨[],[]⟩
    exact ⟨⟨.load none,z⟩,⟨rfl,hz,zstack.trans stack,zdepth.trans depth⟩,E⟩

/-- Specialize the resident scale to the coefficient characteristic. -/
theorem append_list {k p : ℕ} [Fact p.Prime] (b : Board k) (pword : List Bool)
    (value : represented id pword=p) (R : Ready b pword)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (before : List PackedCell) :
    let source := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,p*x.2))).flatMap factorFrame
    ∃ z, Ready z pword ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (PackedRecordRelay.tick tagTick)
        ⟨.between,⟨.load none,b⟩,⟨[],source⟩,⟨before,[]⟩,⟨[],[]⟩⟩
        ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩
        [] (PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs) :=
  append_scaled_list b p pword (Fact.out : Nat.Prime p).pos value R rs tags before

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bankRow)
open PublicSerialResidual (residualKeep)
open PublicSerialResidualContinue
open PublicHigherCutoffScale (RetainedScale TagPairBlank)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The borrowed row, board and three active cursors are not parked here. -/
structure OddPark where
  pad : Bool
  wire : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  oldPad : Bool
  extra : PackedHead
  y : PackedHead
  b : WordHead
  nextC : PackedHead
  spare : PackedHead
  factor : PackedHead
  staleTag : PackedHead
  exit : PublicSerialThirdContinue.WriteExit

private def parkOdd (pad : Bool) (c : PublicSerialThirdContinue.Carry k) : OddPark :=
  ⟨pad,c.m.wire,c.m.flag,c.m.d,c.m.w,c.m.pad,c.extra,c.v.keep.y,c.v.keep.b,c.v.keep.nextC,
    c.v.keep.spare,c.v.z,c.v.tags,c.exit⟩

inductive ContractedOdd (C k : ℕ) (live : Lanes) where
  | prior (s : ContractedOrdinary C k live)
  | prepare (park : OddPark) (src out : PackedHead) (count : WordHead) (s : Prep.State k)
  | seek (park : OddPark) (r : Row) (b : Board k) (src out : PackedHead) (count : WordHead)
  | relay (park : OddPark) (r : Row) (s : PackedRecordRelay.State (Context k))

private def oddInlet {live : Lanes} :
    ContractedOrdinary C k live → Option (ContractedOdd C k live)
  | .ordinary pad earlier (.innerComplete c) =>
    if PublicSerialIngress.squarefreeKeepPad c.v.keep.row then none else
      some (.prepare (parkOdd pad c) c.v.block earlier c.v.count (Prep.start c.v.keep.row c.m.z))
  | _ => none

/-- Only odd completed branches borrow the cutoff board. The returned
row is parked once preparation has restored its actual modulus. -/
def contractedOddTick (live : Lanes) : ContractedOdd C k live → ContractedOdd C k live × List Bool
  | .prior s =>
    match oddInlet s with
    | some q => (q,[])
    | none => let q := contractedOrdinaryTick live s; (.prior q.1,q.2)
  | .prepare park src out count (.ready r b) => (.seek park r b src out count,[])
  | .prepare park src out count s =>
    let q := Prep.tick s
    (.prepare park src out count q.1,q.2)
  | .seek park r b src out count =>
    match out.rest with
    | a::as => (.seek park r b src ⟨a::out.past,as⟩ count,[])
    | [] => (.relay park r ⟨.between,⟨.load none,b⟩,src,out,count⟩,[])
  | .relay park r s =>
    let q := PackedRecordRelay.tick tagTick s
    (.relay park r q.1,q.2)

private theorem before_odd (live : Lanes) {s z : ContractedOrdinary C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (contractedOrdinaryTick live) s z events t) :
    ChargedSegment (contractedOddTick live) (.prior s) (.prior z) events t := by
  let test (x : ContractedOrdinary C k live) := (oddInlet x).isSome
  have idle (x : ContractedOrdinary C k live) (h : test x=true) :
      contractedOrdinaryTick live x=(x,[]) := by
    cases x with
    | ordinary _ _ s => cases s <;> first | rfl | simp [test,oddInlet] at h
    | front _ _ | prepare _ _ | reset _ _ => simp [test,oddInlet] at h
  have go (x : ContractedOrdinary C k live) (h : test x=false) :
      contractedOddTick live (.prior x)=
        (.prior (contractedOrdinaryTick live x).1,(contractedOrdinaryTick live x).2) := by
    cases J : oddInlet x with
    | none => simp [contractedOddTick,J]
    | some _ => simp [test,J] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (contractedOrdinaryTick live) (contractedOddTick live) ContractedOdd.prior idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem prepare_odd (live : Lanes) (park : OddPark) (src out : PackedHead) (count : WordHead)
    {s z : Prep.State k} {t : ℕ}
    (H : ChargedSegment Prep.tick s z [] t) :
    ChargedSegment (contractedOddTick (C := C) live)
      (.prepare park src out count s) (.prepare park src out count z) [] t := by
  let test : Prep.State k → Bool := fun x => match x with | .ready _ _ => true | _ => false
  let wrap := ContractedOdd.prepare (C := C) (k := k) (live := live) park src out count
  have idle (x : Prep.State k) (h : test x=true) : Prep.tick x=(x,[]) := by
    cases x <;> first | rfl | simp [test] at h
  have go (x : Prep.State k) (h : test x=false) :
      contractedOddTick live (wrap x)=(wrap (Prep.tick x).1,(Prep.tick x).2) := by
    cases x <;> first | rfl | simp [test] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test Prep.tick
    (contractedOddTick live) wrap idle go n s z [] N
  exact ⟨j,hj.trans hn,J⟩

private theorem seek_odd (live : Lanes) (park : OddPark) (r : Row) (b : Board k)
    (src : PackedHead) (count : WordHead) (before past : List PackedCell) :
    execute (contractedOddTick (C := C) live) (before.length+1) (.seek park r b src ⟨past,before⟩ count) =
      (.relay park r ⟨.between,⟨.load none,b⟩,src,⟨before.reverse++past,[]⟩,count⟩,[]) := by
  induction before generalizing past with
  | nil => rfl
  | cons a as ih =>
    have H : contractedOddTick (C := C) live (.seek park r b src ⟨past,a::as⟩ count)=
        (.seek park r b src ⟨a::past,as⟩ count,[]) := rfl
    rw [List.length_cons,execute.eq_2]
    simp only [H,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem on_odd_relay (live : Lanes) (park : OddPark) (r : Row)
    (s : PackedRecordRelay.State (Context k)) (n : ℕ) :
    execute (contractedOddTick (C := C) live) n (.relay park r s) =
      let q := execute (PackedRecordRelay.tick tagTick) n s
      (.relay park r q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,contractedOddTick,ih]

/-- Consume the actual completed local branch, while moving its single
board and restored row through preparation into the common relay. -/
theorem contracted_complete_odd {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (live : Lanes)
    {start : ContractedOrdinary C k live} (pad : Bool) (earlier : PackedHead)
    (c : PublicSerialThirdContinue.Carry k)
    (O : Ports) (l : Layout) (i : ℕ) (before : List PackedCell)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (.ordinary pad earlier (.innerComplete c)) events t)
    (row : c.v.keep.row=bankRow (p := p) O l i)
    (prev : earlier=⟨[],before⟩) (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩)
    (count : c.v.count=⟨[],[]⟩) (retained : RetainedScale C c.m.z) (blank : TagPairBlank c.m.z) :
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    let scaled := (rs.map (fun x => (x.1,p*x.2))).flatMap factorFrame
    ∃ b bits, WordBitView (c.m.z.bank (wire 3)) ⟨[],bits⟩ ∧ Ready b pword ∧ b.stack=c.m.z.stack ∧ b.depth=c.m.z.depth ∧
      ChargedSegment (contractedOddTick live) (.prior start)
        (.relay (parkOdd pad c) c.v.keep.row
          ⟨.done,⟨.load none,b⟩,⟨(rs.flatMap factorFrame).reverse,[]⟩,
            ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) events
        (((t+1)+Prep.cost C pword bits+1)+(before.length+1)+
          PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs) := by
  intro pword scaled
  let park := parkOdd pad c
  let r := c.v.keep.row
  have source : r.frame.modulus=⟨[],pword⟩ := by
    rw [show r=bankRow (p := p) O l i from row]
    exact PublicNonmonicNormalizedLower.liveModulus l (PublicNonmonicPowerIngress.mountedWidth p) p i []
  have value : represented id pword=p :=
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)
  have parity : PublicSerialIngress.squarefreeKeepPad r=false := by
    rw [show r=bankRow (p := p) O l i from row,PublicSerialIngress.squarefreeKeepPad_bankRow]
    simp [odd]
  obtain ⟨bits,b,actual,R,_,_,stack,depth,P⟩ := Prep.mounted_exact r c.m.z pword source retained blank
  have A := before_odd live run
  have B : ChargedSegment (contractedOddTick (C := C) live)
      (.prior (.ordinary pad earlier (.innerComplete c)))
      (.prepare park c.v.block earlier c.v.count (Prep.start r c.m.z)) [] 1 :=
    ⟨1,by decide,by simp [execute,contractedOddTick,oddInlet,parity,park,r]⟩
  have D := prepare_odd (C := C) live park c.v.block earlier c.v.count P
  have E : ChargedSegment (contractedOddTick (C := C) live)
      (.prepare park c.v.block earlier c.v.count (Prep.stop r b))
      (.seek park r b c.v.block earlier c.v.count) [] 1 := ⟨1,by decide,rfl⟩
  have F : ChargedSegment (contractedOddTick (C := C) live)
      (.seek park r b c.v.block earlier c.v.count)
      (.relay park r ⟨.between,⟨.load none,b⟩,c.v.block,⟨before.reverse,[]⟩,c.v.count⟩)
      [] (before.length+1) := ⟨_,Nat.le_refl _,by
    simpa only [prev,List.append_nil] using seek_odd (C := C) live park r b c.v.block c.v.count before []⟩
  obtain ⟨z,R',zstack,zdepth,n,hn,N⟩ := append_list b pword value R rs tags before.reverse
  have G : ChargedSegment (contractedOddTick (C := C) live)
      (.relay park r ⟨.between,⟨.load none,b⟩,c.v.block,⟨before.reverse,[]⟩,c.v.count⟩)
      (.relay park r ⟨.done,⟨.load none,z⟩,⟨(rs.flatMap factorFrame).reverse,[]⟩,
        ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩)
      [] (PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs) := by
    exact ⟨n,hn,by rw [on_odd_relay (C := C),localWord,count,N]⟩
  exact ⟨z,bits,actual,R',zstack.trans stack,zdepth.trans depth,
    by simpa only [List.append_nil,park,r] using (((((A.join B).join D).join E).join F).join G)⟩


namespace PostMergeBudget

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialResidualContinue
open PackedRecordRelay
open PublicHigherCutoffScale (constantWord)

variable {p : ℕ} [Fact p.Prime]

/-- Weighted degree of the actual local records before outer tag scaling. -/
def mass (rs : List ((ZMod p)[X] × ℕ)) : ℕ :=
  (rs.map fun x => x.2 * x.1.natDegree).sum

private theorem width_pos (m : ℕ) : 0 < width m := Nat.succ_pos _
private theorem width_le {m : ℕ} (hm : 0 < m) : width m ≤ m :=
  Nat.succ_le_of_lt (Nat.log_lt_self 2 hm.ne')
private theorem width_mono {m n : ℕ} (h : m ≤ n) : width m ≤ width n :=
  Nat.succ_le_succ (Nat.log_mono_right h)

private theorem monic_degree_pos {f : (ZMod p)[X]} (hf : f.Monic) (ne : f ≠ 1) :
    0 < f.natDegree := by
  by_contra! h
  exact ne (Polynomial.eq_one_of_monic_natDegree_zero hf (Nat.eq_zero_of_le_zero h))

private theorem product_mass (rs : List ((ZMod p)[X] × ℕ))
    (monic : ∀ a ∈ rs, a.1.Monic) :
    ((rs.map fun a : (ZMod p)[X] × ℕ => a.1^a.2).prod).Monic ∧
      ((rs.map fun a : (ZMod p)[X] × ℕ => a.1^a.2).prod).natDegree = mass rs := by
  induction rs with
  | nil => simp [mass]
  | cons a rs ih =>
    have A := (monic a List.mem_cons_self).pow a.2
    have B := ih (fun b hb => monic b (List.mem_cons_of_mem _ hb))
    refine ⟨A.mul B.1, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [Polynomial.natDegree_mul A.ne_zero B.1.ne_zero,Polynomial.natDegree_pow,B.2]
    rfl

private theorem body_eq (w : ℕ) (cs : List (ZMod p)) :
    bodyCost w cs = cs.length * (width p+1+2*(w+1)) := by
  induction cs with
  | nil => simp [bodyCost]
  | cons a cs ih =>
    simp only [bodyCost,List.length_cons,ih]
    ring

private theorem frame_len (a : (ZMod p)[X] × ℕ) :
    (factorFrame a).length =
      (width a.2+1)+(width (dense a.1).length+1)+(dense a.1).length*(width p+1) := by
  have P (b : List Bool) : (packet b).length=b.length+1 := by
    simp [packet]
  unfold factorFrame
  rw [List.length_append,List.length_append,List.length_flatMap]
  simp only [natFrame,scalarFrame,P,canonicalBits_length]
  have F (xs : List (ZMod p)) : (xs.map fun _ => width p+1).sum=xs.length*(width p+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
      ring
  exact congrArg (fun z => (width a.2+1)+(width (dense a.1).length+1)+z) (F (dense a.1))

private theorem tag_cap (a m P : ℕ) (pa : 0<a) (pm : 0<m) (fit : a<2^P) :
    1+tagCost a m P ≤ (4*P+17)*width m+(7*P^2+33*P+37) := by
  let v := width m
  let d := v+P
  let u := width (a*m)
  have vf : m<2^v := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have g : a*m < 2^d := calc
    a*m < 2^P*m := Nat.mul_lt_mul_of_pos_right fit pm
    _ ≤ 2^P*2^v := Nat.mul_le_mul_left _ vf.le
    _ = 2^d := by simp [d,pow_add,Nat.mul_comm]
  have U : u ≤ d := Nat.succ_le_of_lt
    ((Nat.log_lt_iff_lt_pow (by decide : 1<2) (Nat.mul_ne_zero pa.ne' pm.ne')).mpr g)
  have W : flatBaseMixedWipeCap d ≤ 2*d+4 := max_le (by omega) (by omega)
  have M : flatBaseMixedPhysicalBudget v P ≤ P*(4*v+7*P+16)+9*d+20 := by
    unfold flatBaseMixedPhysicalBudget flatBaseMixedSeedBudget flatBaseMixedRowBudget
    change 2*(2*d+4)+1+P*(1+(2*(2*(d+1)+2)+1)+(3*P+5+1))+1+
      (3*d+4+1)+(flatBaseMixedWipeCap d+1) ≤ _
    rw [show 1+(2*(2*(d+1)+2)+1)+(3*P+5+1) = 4*v+7*P+16 by dsimp [d]; omega]
    omega
  have Q : 1+tagCost a m P ≤ flatBaseMixedPhysicalBudget v P+8*d+17 := by
    unfold tagCost
    change 1 + ((v+1)+(v+2)+1+(flatBaseMixedPhysicalBudget v P+1)+
      (d+(2*(d-u)+2)+(u+1)+1)+(u+1)+(u+2)+1+(2*v+2)+1) ≤ _
    have vd : v ≤ d := Nat.le_add_right v P
    omega
  exact Q.trans (calc
    flatBaseMixedPhysicalBudget v P+8*d+17 ≤ (P*(4*v+7*P+16)+9*d+20)+8*d+17 :=
      Nat.add_le_add_right (Nat.add_le_add_right M _) _
    _ = _ := by dsimp [d,v]; ring)

private theorem record_cap (Q S a g : ℕ) (hQ : width p+1=Q) (positive : 0<a)
    (fit : a<2^S) (f : (ZMod p)[X]) (m : ℕ)
    (hd : 0<f.natDegree) (hm : 0<m) (hg : m*f.natDegree≤g) :
    (1+tagCost a m S)+recordBodyCost (dense f) ≤
      (m*f.natDegree)*(7*S^2+37*S+54+2*Q+6*(width (g+1)+1)) := by
  let b := m*f.natDegree
  let s := (dense f).length
  let w := width s
  let W := width (g+1)
  have sl : s=f.natDegree+1 := by simp [s,dense]
  have db : f.natDegree≤b := by simpa [b] using Nat.mul_le_mul_right f.natDegree (show 1≤m by omega)
  have mb : m≤b := by simpa [b] using Nat.mul_le_mul_left m (show 1≤f.natDegree by omega)
  have bp : 0<b := Nat.mul_pos hm hd
  have sb : s≤2*b := by omega
  have sw : w≤W := width_mono (by omega)
  have tv : width m≤b := (width_le hm).trans mb
  have A := (tag_cap a m S positive hm fit).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ tv)
      (by simpa using Nat.mul_le_mul_right (7*S^2+33*S+37) (show 1≤b by omega)))
  have B : recordBodyCost (dense f) ≤ b*(2*Q+6*(W+1)) := by
    change (w+1)+(w+1)+bodyCost w (dense f) ≤ _
    rw [body_eq,hQ]
    change (w+1)+(w+1)+s*(Q+2*(w+1)) ≤ _
    have h₁ : (w+1)+(w+1) ≤ b*(2*(W+1)) := calc
      _ ≤ (W+1)+(W+1) := by omega
      _ = 1*(2*(W+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h₂ : s*(Q+2*(w+1)) ≤ (2*b)*(Q+2*(W+1)) :=
      Nat.mul_le_mul sb (by omega)
    have E := Nat.add_le_add h₁ h₂
    exact E.trans_eq (by ring)
  exact (Nat.add_le_add A B).trans_eq (by ring)

private theorem append_cap (Q S scale g : ℕ) (hQ : width p+1=Q) (positive : 0<scale)
    (fit : scale<2^S)
    (rs : List ((ZMod p)[X] × ℕ)) (R : ∀ a ∈ rs, 0<a.1.natDegree ∧ 0<a.2)
    (hg : mass rs ≤ g) :
    appendCost (fun m => 1+tagCost scale m S) rs ≤
      1+mass rs*(7*S^2+37*S+54+2*Q+6*(width (g+1)+1)) := by
  induction rs with
  | nil => simp [appendCost,mass]
  | cons a rs ih =>
    obtain ⟨f,m⟩ := a
    have HM : mass ((f,m)::rs)=m*f.natDegree+mass rs := rfl
    have H := R (f,m) List.mem_cons_self
    have A := record_cap Q S scale g hQ positive fit f m H.1 H.2 (by omega)
    have B := ih (fun a ha => R a (List.mem_cons_of_mem _ ha)) (by omega)
    simp only [appendCost,HM]
    exact (Nat.add_le_add A B).trans_eq (by ring)

private theorem old_length (P : ℕ) (hP : width p+1=P)
    (rs : List ((ZMod p)[X] × ℕ)) (R : ∀ a ∈ rs, 0<a.1.natDegree ∧ 0<a.2) :
    (rs.flatMap factorFrame).length ≤ 2*mass rs*P+5*mass rs := by
  induction rs with
  | nil => simp [mass]
  | cons a rs ih =>
    obtain ⟨f,m⟩ := a
    have HM : mass ((f,m)::rs)=m*f.natDegree+mass rs := rfl
    obtain ⟨hd,hm⟩ := R (f,m) List.mem_cons_self
    change 0<f.natDegree at hd
    change 0<m at hm
    let s := (dense f).length
    let b := m*f.natDegree
    have sl : s=f.natDegree+1 := by simp [s,dense]
    have db : f.natDegree≤b := by simpa [b] using Nat.mul_le_mul_right f.natDegree (show 1≤m by omega)
    have mb : m≤b := by simpa [b] using Nat.mul_le_mul_left m (show 1≤f.natDegree by omega)
    have bp : 0<b := Nat.mul_pos hm hd
    have sb : s≤2*b := by omega
    have tm := width_le hm
    have ts := width_le (show 0<s by omega)
    have one : (factorFrame (f,m)).length ≤ 2*b*P+5*b := by
      have F := frame_len (p := p) (f,m)
      change (factorFrame (f,m)).length = (width m+1)+(width s+1)+s*(width p+1) at F
      rw [F,hP]
      have BC := Nat.mul_le_mul_right P sb
      omega
    have rest := ih (fun a ha => R a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons,List.length_append,HM]
    exact (Nat.add_le_add one rest).trans_eq (by dsimp [b]; ring)

private theorem prep_cost_eq (C : ℕ) (ps bs : List Bool) :
    Prep.cost C ps bs = 4*width C+2*ps.length+4*bs.length+13 := by
  simp [Prep.cost, eraseCost, constantWord,flatBaseMixedProduct,canonicalBits_length]
  omega

/-- Only the measured odd-tag append after the already proved ordinary pass. -/
private theorem merge_after_cap (C n g : ℕ) (odd : p ≠ 2) (ps bs : List Bool)
    (psEq : ps=canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
    (before rs : List ((ZMod p)[X] × ℕ))
    (B : ∀ a ∈ before, 0<a.1.natDegree ∧ 0<a.2)
    (R : ∀ a ∈ rs, 0<a.1.natDegree ∧ 0<a.2)
    (H₀ : mass before+p*g=n) (H₁ : mass rs=g) :
    let P := PublicNonmonicPowerIngress.mountedWidth p
    1+Prep.cost C ps bs+1+((before.flatMap factorFrame).length+1)+
        appendCost (fun m => 1+tagCost p m ps.length) rs ≤
      4*width C+2*P+4*bs.length+17+2*n*P+5*n+
        g*(7*P^2+39*P+54+6*(width (g+1)+1)) := by
  let P := PublicNonmonicPowerIngress.mountedWidth p
  have len : ps.length=P := psEq ▸ canonicalBits_length _ _
  have hp : 2<p := by have H := (Fact.out : p.Prime).two_le; omega
  have wid : width p+1=P := by
    rw [PublicNonmonicLinearOutput.nonmonic_width hp]; rfl
  have A := (old_length P wid before B).trans
    (Nat.add_le_add (Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 (show mass before ≤ n by omega)))
      (Nat.mul_le_mul_left 5 (show mass before ≤ n by omega)))
  have E := append_cap P P p g wid (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) rs R H₁.le
  rw [H₁,show 7*P^2+37*P+54+2*P+6*(width (g+1)+1) =
    7*P^2+39*P+54+6*(width (g+1)+1) by ring] at E
  change _ ≤ 4*width C+2*P+4*bs.length+17+2*n*P+5*n+
      g*(7*P^2+39*P+54+6*(width (g+1)+1))
  rw [prep_cost_eq,len]
  omega


private theorem odd_mountedWidth_le (odd : p ≠ 2) :
    PublicNonmonicPowerIngress.mountedWidth p ≤ p := by
  have p3 : 3≤p := by have H := (Fact.out : p.Prime).two_le; omega
  have fast : ∀ a : ℕ, 2≤a → a+1<2^a := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
      intro h
      by_cases ha : 2≤a
      · have I := ih ha
        rw [pow_succ]
        omega
      · have ea : a=1 := by omega
        subst a
        decide
  have F : p<2^(p-1) := by
    have H := fast (p-1) (by omega)
    have G : p-1+1=p := by omega
    rwa [G] at H
  have l := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (Fact.out : p.Prime).ne_zero).mpr F
  unfold PublicNonmonicPowerIngress.mountedWidth
  rw [← PublicNonmonicLinearOutput.nonmonic_width (by omega : 2<p)]
  unfold width
  omega

/-- The measured merge suffix at the actual completed single-contraction branch.
The one observed retired word is still parametric until its extent is carried. -/
theorem completed_append_overhead_bounded (C : ℕ) (odd : p ≠ 2)
    (pre fs : List (ZMod p)) (positive : 0<pre.length) (bits : List Bool) :
    let f := ofDense (pre++[1])
    let init := squarefreeInitialize p f (PublicSquarefreeDivision.monic_dense pre)
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let F := ofDense (fs++[1])
    let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
    F = Polynomial.contract p sem.residual → inner.residual=1 →
    let P := PublicNonmonicPowerIngress.mountedWidth p
    let ps := canonicalBits P p
    let n := pre.length
    let g := fs.length
    1+Prep.cost C ps bits+1+((sem.emitted.flatMap factorFrame).length+1)+
      appendCost (fun m => 1+tagCost p m ps.length) inner.emitted ≤
        4*width C+2*P+4*bits.length+17+9*n*P+98*n+6*g*(width (g+1)+1) := by
  intro f init sem F next inner root complete P ps n g
  have hfn : f.natDegree=n := by
    change (ofDense (pre++[1])).natDegree=pre.length
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept pre 1 one_ne_zero)]
    simp
  have hfg : F.natDegree=g := by
    change (ofDense (fs++[1])).natDegree=fs.length
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs 1 one_ne_zero)]
    simp
  obtain ⟨_,hpow,_,_⟩ := squarefreeResidual_contract p (PublicSquarefreeDivision.monic_dense pre)
    (hfn.symm ▸ positive) init sem
  have psem := product_mass sem.emitted (fun a ha => (sem.emitted_monic a ha).1)
  have pinner := product_mass inner.emitted (fun a ha => (inner.emitted_monic a ha).1)
  have T := congrArg Polynomial.natDegree sem.reconstruct
  rw [pow_one,init.reconstruct, Polynomial.natDegree_mul psem.1.ne_zero sem.residual_monic.ne_zero,
    psem.2,hpow,← root, Polynomial.natDegree_pow,hfg,hfn] at T
  have U := congrArg Polynomial.natDegree inner.reconstruct
  rw [complete,mul_one,pow_one,next.reconstruct,pinner.2,hfg] at U
  have B : ∀ a ∈ sem.emitted, 0<a.1.natDegree ∧ 0<a.2 := by
    intro a ha
    obtain ⟨monic,ne⟩ := sem.emitted_monic a ha
    exact ⟨monic_degree_pos monic ne, initialOrdinaryTagsPositive pre a ha⟩
  have R : ∀ a ∈ inner.emitted, 0<a.1.natDegree ∧ 0<a.2 := by
    intro a ha
    obtain ⟨monic,ne⟩ := inner.emitted_monic a ha
    exact ⟨monic_degree_pos monic ne, initialOrdinaryTagsPositive fs a ha⟩
  have H := merge_after_cap C n g odd ps bits rfl sem.emitted inner.emitted B R T U
  have gp : g*P≤n := (Nat.mul_le_mul_left g (odd_mountedWidth_le odd)).trans
    (by rw [Nat.mul_comm]; omega)
  have gn : g≤n := by
    have PN : 1≤P := Nat.succ_pos _
    exact (by simpa using Nat.mul_le_mul_left g PN : g≤g*P).trans gp
  have Q : g*P^2≤n*P := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right P gp
  change _ ≤ 4*width C+2*P+4*bits.length+17+2*n*P+5*n+
    g*(7*P^2+39*P+54+6*(width (g+1)+1)) at H
  have M : g*(7*P^2+39*P+54+6*(width (g+1)+1)) ≤
      7*(n*P)+93*n+6*g*(width (g+1)+1) := calc
    _ = 7*(g*P^2)+39*(g*P)+54*g+6*g*(width (g+1)+1) := by ring
    _ ≤ 7*(n*P)+39*n+54*n+6*g*(width (g+1)+1) :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 Q)
          (Nat.mul_le_mul_left 39 gp)) (Nat.mul_le_mul_left 54 gn)) _
    _ = _ := by ring
  change _ ≤ 4*width C+2*P+4*bits.length+17+9*n*P+98*n+6*g*(width (g+1)+1)
  have EL : 2*n*P=2*(n*P) := by ring
  have ER : 9*n*P=9*(n*P) := by ring
  rw [EL] at H
  rw [ER]
  omega

end PostMergeBudget

/-- Only an actual completed nonunit contraction feeds the odd merge.
All earlier frames and the original coefficient row remain the same. -/
theorem serial_raw_contracted_complete_odd {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let n := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner n.w n.c 1 n.w_monic n.c_monic
      let before := sem.emitted.flatMap factorFrame
      let P := PublicNonmonicPowerIngress.mountedWidth p
      let pword := canonicalBits P p
      let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start
        (.ordinary old.m.pad (residualKeep old.v).block last) events cap ∧
      (last=.innerComplete carry → inner.residual=1 ∧ ∃ z, Ready z pword ∧
        z.stack=carry.m.z.stack ∧ z.depth=carry.m.z.depth ∧
        ChargedSegment (contractedOddTick live) (.prior start)
          (.relay (parkOdd old.m.pad carry) carry.v.keep.row
            ⟨.done,⟨.load none,z⟩,⟨(inner.emitted.flatMap factorFrame).reverse,[]⟩,
              ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) events
          (cap+(4*width C+18*P+113+9*pre.length*P+114*pre.length+
            6*fs.length*(width (fs.length+1)+1)))) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,carry,l,i,events,cap,origin,earlier,root,_,run,row,blocks,retained,shape⟩ :=
    serial_raw_contracted_ordinary live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let n := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner n.w n.c 1 n.w_monic n.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  refine ⟨e,r₀,old,fs,last,carry,events,cap,origin,root,run,?_⟩
  intro complete
  rcases shape with ⟨_,residual,_,count,blank⟩ | ⟨cs,done,_,_,_⟩
  · rw [complete] at run
    obtain ⟨z,bits,actual,ready,stack,depth,time,leTime,trace⟩ :=
      contracted_complete_odd odd live old.m.pad (residualKeep old.v).block carry kept l i
        (sem.emitted.flatMap factorFrame) inner.emitted (initialOrdinaryTagsPositive fs) events cap
        run row earlier blocks count retained.forget blank
    let P := PublicNonmonicPowerIngress.mountedWidth p
    have extent : bits.length ≤ 4*(pre.length+P+6) := by
      obtain ⟨word,bound,views⟩ := retained
      have same : bits=word := congrArg WordHead.rest
        (mountedWordBitViewUnique _ _ _ actual (views 1 (by decide)))
      exact same.symm ▸ bound
    have nlen : pre'.length=pre.length := by simp [pre',PublicQuotientRaw.normPrefix]
    have hpre : 0<pre'.length := by rw [nlen]; omega
    let ps := canonicalBits P p
    have cost := PostMergeBudget.completed_append_overhead_bounded C odd pre' fs hpre bits root residual
    change 1+Prep.cost C ps bits+1+((sem.emitted.flatMap factorFrame).length+1)+
      PackedRecordRelay.appendCost (fun m => 1+tagCost p m ps.length) inner.emitted ≤
        4*width C+2*P+4*bits.length+17+9*pre'.length*P+98*pre'.length+
          6*fs.length*(width (fs.length+1)+1) at cost
    rw [nlen] at cost
    refine ⟨residual,z,ready,stack,depth,time,?_,trace⟩
    apply leTime.trans
    change (((cap+1)+Prep.cost C ps bits+1)+((sem.emitted.flatMap factorFrame).length+1)+
      PackedRecordRelay.appendCost (fun m => 1+tagCost p m ps.length) inner.emitted)
        ≤ cap+(4*width C+18*P+113+9*pre.length*P+114*pre.length+
          6*fs.length*(width (fs.length+1)+1))
    have L : 4*bits.length≤16*(pre.length+P+6) := by omega
    omega
  · rw [complete] at done
    cases done

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (Ports bankRow)
open PublicSerialResidualContinue
open PublicHigherCutoffScale (RetainedScale TagPairBlank)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

inductive ContractedScale (C k : ℕ) (live : Lanes) where
  | prior (s : ContractedOrdinary C k live)
  | binary (s : ContractedDouble C k live)
  | odd (s : ContractedOdd C k live)

private def scaleOddStart {live : Lanes} (pad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) : ContractedOdd C k live :=
  .prepare (parkOdd pad c) c.v.block out c.v.count (Prep.start c.v.keep.row c.m.z)

/-- The receiver inspects just the current low bit of the retained prime row,
at the completed branch. The selected continuation owns the same heads. -/
def contractedScaleTick (live : Lanes) : ContractedScale C k live → ContractedScale C k live × List Bool
  | .prior (.ordinary pad out (.innerComplete c)) =>
    if PublicSerialIngress.squarefreeKeepPad c.v.keep.row
    then (.binary (.seek pad c out),[])
    else (.odd (scaleOddStart pad out c),[])
  | .prior s =>
    let q := contractedOrdinaryTick live s
    (.prior q.1,q.2)
  | .binary s =>
    let q := contractedDoubleTick live s
    (.binary q.1,q.2)
  | .odd s =>
    let q := contractedOddTick live s
    (.odd q.1,q.2)

private def scaleStop {live : Lanes} : ContractedOrdinary C k live → Bool
  | .ordinary _ _ (.innerComplete _) => true
  | _ => false

private theorem scale_before (live : Lanes) {s z : ContractedOrdinary C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (contractedOrdinaryTick live) s z events t) :
    ChargedSegment (contractedScaleTick live) (.prior s) (.prior z) events t := by
  have idle (x : ContractedOrdinary C k live) (h : scaleStop x=true) :
      contractedOrdinaryTick live x=(x,[]) := by
    cases x with
    | ordinary _ _ s => cases s <;> first | rfl | simp [scaleStop] at h
    | front _ _ | prepare _ _ | reset _ _ => simp [scaleStop] at h
  have go (x : ContractedOrdinary C k live) (h : scaleStop x=false) :
      contractedScaleTick live (.prior x)=
        (.prior (contractedOrdinaryTick live x).1,(contractedOrdinaryTick live x).2) := by
    cases x with
    | ordinary _ _ s => cases s <;> first | rfl | simp [scaleStop] at h
    | front _ _ | prepare _ _ | reset _ _ => rfl
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch scaleStop
    (contractedOrdinaryTick live) (contractedScaleTick live) ContractedScale.prior idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

/-- Replace the first switch of a completed legacy receipt, then lift its
suffix tick-for-tick. No second switch or replay is charged or executed. -/
private theorem replaceGate {S T : Type}
    {old : S → S × List Bool} {new : T → T × List Bool} (lift : S → T)
    (next : ∀ s, new (lift s)=let q := old s; (lift q.1,q.2))
    {s after z : S} {start : T} {cap : ℕ}
    (first : old s=(after,[])) (gate : new start=(lift after,[])) (different : s≠z)
    (run : ChargedSegment old s z [] cap) :
    ChargedSegment new start (lift z) [] cap := by
  have later (n : ℕ) (a : S) :
      execute new n (lift a)=let q := execute old n a; (lift q.1,q.2) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [execute.eq_2,next,ih]
  obtain ⟨n,hn,N⟩ := run
  cases n with
  | zero => exact (different (Prod.mk.inj N).1).elim
  | succ n =>
    rw [execute.eq_2,first] at N
    simp only [List.nil_append] at N
    have E : execute old n after=(z,[]) := N
    exact ⟨n+1,hn,by rw [execute.eq_2,gate]; simp only [later,E,List.nil_append]⟩

private theorem double_gate (live : Lanes) (pad : Bool) (earlier : PackedHead)
    (c : PublicSerialThirdContinue.Carry k)
    (H : PublicSerialIngress.squarefreeKeepPad c.v.keep.row=true) :
    contractedDoubleTick (C := C) live (.prior (.ordinary pad earlier (.innerComplete c))) =
      (.seek pad c earlier,[]) := by
  let s : ContractedOrdinary C k live := .ordinary pad earlier (.innerComplete c)
  change (match (if PublicSerialIngress.squarefreeKeepPad c.v.keep.row
      then some (ContractedDouble.seek pad c earlier) else none) with
    | some q => (q,[])
    | none => let q := contractedOrdinaryTick live s; (.prior q.1,q.2)) = _
  rw [H]
  rfl

/-- The selected tail has exactly its former charge. Both branches share
one ordinary prefix and write their former result on the original output. -/
theorem contracted_complete_scale {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ContractedOrdinary C k live} (pad : Bool) (earlier : PackedHead)
    (c : PublicSerialThirdContinue.Carry k)
    (O : Ports) (l : Layout) (i : ℕ) (before : List PackedCell)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (.ordinary pad earlier (.innerComplete c)) events t)
    (row : c.v.keep.row=bankRow (p := p) O l i)
    (prev : earlier=⟨[],before⟩) (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩)
    (count : c.v.count=⟨[],[]⟩)
    (oddBoard : p≠2 → RetainedScale C c.m.z ∧ TagPairBlank c.m.z) :
    let full := (rs.flatMap factorFrame).reverse
    let out := ((rs.map (fun x => (x.1,p*x.2))).flatMap factorFrame).reverse++before.reverse
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    if p=2 then
      ChargedSegment (contractedScaleTick live) (.prior start)
        (.binary (.relay ⟨pad,c.m,c.extra,c.v.keep,c.v.z,c.v.tags,c.exit⟩
          ⟨.done,false,⟨full,[]⟩,⟨out,[]⟩,⟨[],[]⟩⟩)) events
        (t+1+(before.length+1)+PackedRecordRelay.doubleCost rs)
    else
      ∃ z bits, Ready z pword ∧ z.stack=c.m.z.stack ∧ z.depth=c.m.z.depth ∧
        ChargedSegment (contractedScaleTick live) (.prior start)
          (.odd (.relay (parkOdd pad c) c.v.keep.row
            ⟨.done,⟨.load none,z⟩,⟨full,[]⟩,⟨out,[]⟩,⟨[],[]⟩⟩)) events
          (((t+1)+Prep.cost C pword bits+1)+(before.length+1)+
            PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs) := by
  intro full out pword
  let stop : ContractedOrdinary C k live := .ordinary pad earlier (.innerComplete c)
  have idle : ChargedSegment (contractedOrdinaryTick live) stop stop [] 0 :=
    ⟨0,Nat.le_refl _,rfl⟩
  have front := scale_before live run
  have HP := PublicSerialIngress.squarefreeKeepPad_bankRow (p := p) O l i
  rw [← row] at HP
  by_cases P : p=2
  · rw [ite_eq_left P]
    subst p
    have low : PublicSerialIngress.squarefreeKeepPad c.v.keep.row=true := HP
    have old := contracted_complete_double live pad earlier c O l i before rs tags [] 0
      idle row prev localWord count
    have H := replaceGate (ContractedScale.binary (C := C) (k := k) (live := live))
      (new := contractedScaleTick live) (fun _ => rfl) (double_gate live pad earlier c low)
      (start := ContractedScale.prior stop)
      (by simp [contractedScaleTick,stop,low]) (by intro h; cases h) old
    simpa only [List.append_nil,Nat.add_assoc,Nat.zero_add] using! front.join H
  · rw [ite_eq_right P]
    have low : PublicSerialIngress.squarefreeKeepPad c.v.keep.row=false := by simpa [P] using HP
    obtain ⟨retained,blank⟩ := oddBoard P
    obtain ⟨z,bits,_,R,S,D,old⟩ := contracted_complete_odd P live pad earlier c O l i before rs
      tags [] 0 idle row prev localWord count retained blank
    have first : contractedOddTick live (.prior stop)=(scaleOddStart pad earlier c,[]) := by
      simp [contractedOddTick,oddInlet,scaleOddStart,stop,low]
    have H := replaceGate (ContractedScale.odd (C := C) (k := k) (live := live))
      (new := contractedScaleTick live) (fun _ => rfl) first (start := ContractedScale.prior stop)
      (by simp [contractedScaleTick,stop,low]) (by intro h; cases h) old
    exact ⟨z,bits,R,S,D,by
      simpa only [List.append_nil,Nat.add_assoc,Nat.zero_add] using front.join H⟩

namespace ScaleUpdate

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffScale
open PublicHigherCutoffSquarePrep (Copy)

inductive Scrap where | oldScale | primeWord | product

def Scrap.port : Scrap → Fin 6
  | .oldScale => wire 1
  | .primeWord => wire 0
  | .product => wire 2

/-- Only during the scale update, read the resident scale on the left
and the modulus copy on the shorter, scanned right port. -/
def wires : Fin 6 ↪ Fin 6 := ⟨![2,4,3,1,0,5],by decide⟩

private def putWord (r : Row) (w : WordHead) : Row :=
  {r with frame := {r.frame with modulus := w}}

@[simp] private theorem readWord (r : Row) (w : WordHead) : (putWord r w).frame.modulus=w := rfl
@[simp] private theorem putWord_self (r : Row) : putWord r r.frame.modulus=r := rfl
@[simp] private theorem putWord_twice (r : Row) (v w : WordHead) : putWord (putWord r v) w=putWord r w := rfl

private def putBack {k : ℕ} (b : Board k) (p s : BaseBitPair) : Board k :=
  put (put b (wire 2) p) (wire 1) s

@[simp] private theorem readBackLeft {k : ℕ} (b : Board k) (p s : BaseBitPair) :
    (putBack b p s).bank (wire 2)=p := by
  simp [putBack,show wire 2≠wire 1 by decide]

@[simp] private theorem readBackRight {k : ℕ} (b : Board k) (p s : BaseBitPair) :
    (putBack b p s).bank (wire 1)=s := by simp [putBack]

@[simp] private theorem putBack_self {k : ℕ} (b : Board k) :
    putBack b (b.bank (wire 2)) (b.bank (wire 1))=b := by simp [putBack]

@[simp] private theorem putBack_twice {k : ℕ} (b : Board k) (p s q t : BaseBitPair) :
    putBack (putBack b p s) q t=putBack b q t := by
  cases b
  simp only [putBack,put,WiredSchoolbookState.mk.injEq,true_and,and_true]
  funext j
  by_cases H : j=wire 1
  · subst j
    simp
  by_cases J : j=wire 2
  · subst j
    simp [H]
  · simp [Function.update_of_ne H,Function.update_of_ne J]

inductive State (k : ℕ) where
  | loading (r : Row) (b : Board k) (phase : ModulusCopy.Phase)
  | multiply (r : Row) (b : Board k)
  | erase (j : Scrap) (r : Row) (b : Board k) (phase : FlatBaseWipeLanePhase)
  | copyBack (r : Row) (b : Board k) (phase : PublicHigherCutoffSquarePrep.CopyPhase)
  | ready (r : Row) (b : Board k)

private def afterErase {k : ℕ} (j : Scrap) (r : Row) (b : Board k) : State k :=
  match j with
  | .oldScale => .erase .primeWord r b .gather
  | .primeWord => .copyBack r b .forward
  | .product => .ready r b

/-- The row's modulus is moved only while it is the real source.
The old scale is physically cleared before the new scale is copied
back into its original address. -/
def tick {k : ℕ} : State k → State k × List Bool
  | .loading r b (.back .ready) => (.multiply r {b with phase := .seed .left},[])
  | .loading r b phase =>
    let q := ModulusCopy.tick ⟨phase,r.frame.modulus,b.bank (wire 0)⟩
    (.loading (putWord r q.1.source) (put b (wire 0) q.1.pair) q.1.phase,q.2)
  | .multiply r b =>
    if mulReady b then (.erase .oldScale r b .gather,[])
    else let q := wiredSchoolbookTick wires b; (.multiply r q.1,q.2)
  | .erase j r b .ready => (afterErase j r b,[])
  | .erase j r b phase =>
    let q := flatBaseWipeLaneTick ⟨phase,b.bank j.port⟩
    (.erase j r (put b j.port q.1.pair) q.1.phase,q.2)
  | .copyBack r b (.back .ready .ready) => (.erase .product r b .gather,[])
  | .copyBack r b phase =>
    let q := PublicHigherCutoffSquarePrep.copyTick ⟨phase,b.bank (wire 2),b.bank (wire 1)⟩
    (.copyBack r (putBack b q.1.left q.1.right) q.1.phase,q.2)
  | z@(.ready _ _) => (z,[])

def start {k : ℕ} (r : Row) (b : Board k) : State k := .loading r b .forward
def stop {k : ℕ} (r : Row) (b : Board k) : State k := .ready r b

private def loadReady (s : ModulusCopy.State) : Bool :=
  match s.phase with | .back .ready => true | _ => false

private theorem loadExact {k : ℕ} (r : Row) (b : Board k) (pword : List Bool)
    (source : r.frame.modulus=⟨[],pword⟩) (blank : WordBitView (b.bank (wire 0)) ⟨[],[]⟩) :
    ∃ p, WordBitView p ⟨[],pword⟩ ∧ ChargedSegment tick (start r b)
      (.multiply r {put b (wire 0) p with phase := .seed .left}) [] (2*pword.length+3+1) := by
  obtain ⟨p,E,V⟩ := ModulusCopy.copy_exact (b.bank (wire 0)) pword blank
  let wrap (s : ModulusCopy.State) : State k :=
    .loading (putWord r s.source) (put b (wire 0) s.pair) s.phase
  let next (s : ModulusCopy.State) : State k :=
    .multiply (putWord r s.source) {put b (wire 0) s.pair with phase := .seed .left}
  have G (s : ModulusCopy.State) (H : loadReady s=false) :
      tick (wrap s)=(wrap (ModulusCopy.tick s).1,(ModulusCopy.tick s).2) := by
    rcases s with ⟨q,w,a⟩
    cases q with
    | forward => simp only [wrap,tick,readWord,put_at,putWord_twice,put_put]
    | back q =>
      cases q with
      | ready => cases H
      | _ => simp only [wrap,tick,readWord,put_at,putWord_twice,put_put]
  have F (s : ModulusCopy.State) (H : loadReady s=true) : tick (wrap s)=(next s,[]) := by
    rcases s with ⟨q,w,a⟩
    cases q with
    | forward => cases H
    | back q => cases q <;> first | rfl | cases H
  have I (s : ModulusCopy.State) (H : loadReady s=true) : ModulusCopy.tick s=(s,[]) := by
    rcases s with ⟨q,w,a⟩
    cases q with
    | forward => cases H
    | back q => cases q <;> first | rfl | cases H
  have K := PublicSquarefreeLayerFrame.relayCharged (step := @tick k) ModulusCopy.tick loadReady
    wrap next G F I _ _ _ [] E rfl
  have A : putWord r ⟨[],pword⟩=r := by rw [← source,putWord_self]
  exact ⟨p,V,by simpa only [wrap,next,A,put_self,start] using K⟩

private theorem liftMultiply {k : ℕ} (r : Row) (a b : Board k) (cap : ℕ)
    (H : ChargedSegment (wiredSchoolbookTick wires) a b [] cap)
    (Q : ∃ lanes, b.phase=.wipe .ready lanes) :
    ChargedSegment tick (.multiply r a) (.erase .oldScale r b .gather) [] (cap+1) := by
  let wrap (c : Board k) : State k := .multiply r c
  let next (c : Board k) : State k := .erase .oldScale r c .gather
  have G (c : Board k) (h : mulReady c=false) :
      tick (wrap c)=(wrap (wiredSchoolbookTick wires c).1,(wiredSchoolbookTick wires c).2) := by
    simp [wrap,tick,h]
  have F (c : Board k) (h : mulReady c=true) : tick (wrap c)=(next c,[]) := by
    simp [wrap,next,tick,h]
  have I (c : Board k) (h : mulReady c=true) : wiredSchoolbookTick wires c=(c,[]) := by
    cases P : c.phase with
    | wipe q lanes =>
      cases q with
      | ready => exact wiredSchoolbookReadyIdle wires c lanes P
      | _ => simp [mulReady,P] at h
    | _ => simp [mulReady,P] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨lanes,L⟩ := Q
  have T : mulReady b=true := by simp [mulReady,L]
  obtain ⟨j,hj,J⟩ := PublicSquarefreeLayerFrame.relayCharged (step := @tick k) (wiredSchoolbookTick wires)
    mulReady wrap next G F I n a b [] N T
  exact ⟨j,by omega,J⟩

private theorem eraseExact {k : ℕ} (j : Scrap) (r : Row) (b : Board k) (old : List Bool)
    (V : WordBitView (b.bank j.port) ⟨[],old⟩) :
    ∃ a, WordBitView a ⟨[],[]⟩ ∧ ChargedSegment tick (.erase j r b .gather)
      (afterErase j r (put b j.port a)) [] (eraseCost [] old+1) := by
  obtain ⟨a,E,A⟩ := flatBaseWipeEraseRun (b.bank j.port) [] old V
  let done (s : FlatBaseWipeLane) : Bool := match s.phase with | .ready => true | _ => false
  let wrap (s : FlatBaseWipeLane) : State k := .erase j r (put b j.port s.pair) s.phase
  let next (s : FlatBaseWipeLane) : State k := afterErase j r (put b j.port s.pair)
  have G (s : FlatBaseWipeLane) (H : done s=false) :
      tick (wrap s)=(wrap (flatBaseWipeLaneTick s).1,(flatBaseWipeLaneTick s).2) := by
    rcases s with ⟨q,d⟩
    cases q with
    | ready => cases H
    | _ => simp only [wrap,tick,put_at,put_put]
  have F (s : FlatBaseWipeLane) (H : done s=true) : tick (wrap s)=(next s,[]) := by
    rcases s with ⟨q,d⟩
    cases q <;> first | rfl | cases H
  have I (s : FlatBaseWipeLane) (H : done s=true) : flatBaseWipeLaneTick s=(s,[]) := by
    rcases s with ⟨q,d⟩
    cases q <;> first | rfl | cases H
  have K := PublicSquarefreeLayerFrame.relayCharged (step := @tick k) flatBaseWipeLaneTick done
    wrap next G F I _ _ _ [] E rfl
  exact ⟨a,A,by simpa only [wrap,next,put_self] using K⟩

private def backReady (s : Copy) : Bool :=
  match s.phase with | .back .ready .ready => true | _ => false

private theorem copyBackExact {k : ℕ} (r : Row) (b : Board k) (w : List Bool)
    (left : WordBitView (b.bank (wire 2)) ⟨[],w⟩) (right : WordBitView (b.bank (wire 1)) ⟨[],[]⟩) :
    ∃ p s, WordBitView p ⟨[],w⟩ ∧ WordBitView s ⟨[],w⟩ ∧ ChargedSegment tick
      (.copyBack r b .forward) (.erase .product r (putBack b p s) .gather) [] (2*w.length+3+1) := by
  obtain ⟨p,s,E,H,K⟩ := PublicHigherCutoffSquarePrep.copy_ordinary_exact _ _ w left right
  let wrap (a : Copy) : State k := .copyBack r (putBack b a.left a.right) a.phase
  let next (a : Copy) : State k := .erase .product r (putBack b a.left a.right) .gather
  have G (a : Copy) (Q : backReady a=false) :
      tick (wrap a)=(wrap (PublicHigherCutoffSquarePrep.copyTick a).1,
        (PublicHigherCutoffSquarePrep.copyTick a).2) := by
    rcases a with ⟨ph,l,t⟩
    cases ph with
    | forward => simp only [wrap,tick,readBackLeft,readBackRight,putBack_twice]
    | back p q =>
      cases p <;> cases q <;> first
      | contradiction
      | simp only [wrap,tick,readBackLeft,readBackRight,putBack_twice]
  have F (a : Copy) (Q : backReady a=true) : tick (wrap a)=(next a,[]) := by
    rcases a with ⟨ph,l,t⟩
    cases ph with
    | forward => cases Q
    | back p q => cases p <;> cases q <;> first | rfl | cases Q
  have I (a : Copy) (Q : backReady a=true) : PublicHigherCutoffSquarePrep.copyTick a=(a,[]) := by
    rcases a with ⟨ph,l,t⟩
    cases ph with
    | forward => cases Q
    | back p q => cases p <;> cases q <;> first | rfl | cases Q
  have R := PublicSquarefreeLayerFrame.relayCharged (step := @tick k) PublicHigherCutoffSquarePrep.copyTick
    backReady wrap next G F I _ _ _ [] E rfl
  exact ⟨p,s,H,K,by simpa only [wrap,next,putBack_self] using R⟩

/-- All six local phases, including every paid handoff. The padding
of the product is kept as occupied data on the resident scale. -/
def cost (sword pword : List Bool) : ℕ :=
  (2*pword.length+3+1)+(flatBaseMixedPhysicalBudget sword.length pword.length+1)+
    (eraseCost [] sword+1)+(eraseCost [] pword+1)+
    (2*(flatBaseMixedProduct sword pword).length+3+1)+
    (eraseCost [] (flatBaseMixedProduct sword pword)+1)

theorem mounted_exact {k : ℕ} (r : Row) (b : Board k) (sword pword : List Bool) (s p : ℕ)
    (source : r.frame.modulus=⟨[],pword⟩) (S : Ready b sword)
    (sValue : represented id sword=s) (pValue : represented id pword=p) :
    let word := flatBaseMixedProduct sword pword
    ∃ z, Ready z word ∧ represented id word=s*p ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment tick (start r b) (stop r z) [] (cost sword pword) := by
  intro word
  obtain ⟨prime,V,P⟩ := loadExact r b pword source S.tag
  let a := {put b (wire 0) prime with phase := .seed .left}
  have left : WordBitView (a.bank (wires 0)) ⟨[],sword⟩ := by
    change WordBitView ((put b (wire 0) prime).bank (wire 1)) _
    rw [put_other _ _ _ _ (by decide : wire 1≠wire 0)]
    exact S.modulus
  have right : WordBitView (a.bank (wires 1)) ⟨[],pword⟩ := by
    change WordBitView ((put b (wire 0) prime).bank (wire 0)) _
    simpa only [put_at] using V
  have blanks (i : Fin 4) : WordBitView (a.bank (wires (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    have ne : wires (Fin.natAdd 2 i)≠wire 0 := by fin_cases i <;> decide
    change WordBitView ((put b (wire 0) prime).bank (wires (Fin.natAdd 2 i))) _
    rw [put_other _ _ _ _ ne]
    fin_cases i
    · exact S.product
    · exact S.scratch 0
    · exact S.scratch 1
    · exact S.scratch 2
  obtain ⟨m,M⟩ := mountedWiredSchoolbookProduct wires a sword pword rfl left right blanks
  have Q := liftMultiply r a m _ M.steps M.phase
  obtain ⟨s0,S0,U⟩ := eraseExact .oldScale r m sword M.left
  let m₀ := put m (wire 1) s0
  have primeLive : WordBitView (m₀.bank (wire 0)) ⟨[],pword⟩ := by
    rw [show m₀.bank (wire 0)=m.bank (wire 0) from put_other _ _ _ _ (by decide)]
    exact M.right
  obtain ⟨p0,P0,W⟩ := eraseExact .primeWord r m₀ pword primeLive
  let m₁ := put m₀ (wire 0) p0
  have prodLive : WordBitView (m₁.bank (wire 2)) ⟨[],word⟩ := by
    rw [show m₁.bank (wire 2)=m₀.bank (wire 2) from put_other _ _ _ _ (by decide),
      show m₀.bank (wire 2)=m.bank (wire 2) from put_other _ _ _ _ (by decide)]
    exact M.product
  have scaleBlank : WordBitView (m₁.bank (wire 1)) ⟨[],[]⟩ := by
    rw [show m₁.bank (wire 1)=m₀.bank (wire 1) from put_other _ _ _ _ (by decide)]
    simpa only [m₀,put_at] using S0
  obtain ⟨p1,s1,P1,S1,X⟩ := copyBackExact r m₁ word prodLive scaleBlank
  let m₂ := putBack m₁ p1 s1
  have copiedProd : WordBitView (m₂.bank (wire 2)) ⟨[],word⟩ := by
    simpa only [m₂,readBackLeft] using P1
  obtain ⟨p2,P2,Y⟩ := eraseExact .product r m₂ word copiedProd
  let z := put m₂ (wire 2) p2
  have scale : WordBitView (z.bank (wire 1)) ⟨[],word⟩ := by
    rw [show z.bank (wire 1)=m₂.bank (wire 1) from put_other _ _ _ _ (by decide)]
    simpa only [m₂,readBackRight] using S1
  have hold (i : Fin 6) (h0 : i≠wire 0) (h1 : i≠wire 1) (h2 : i≠wire 2) :
      z.bank i=m.bank i := by
    simp [z,m₂,m₁,m₀,putBack,put,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]
  have tag : WordBitView (z.bank (wire 0)) ⟨[],[]⟩ := by
    rw [show z.bank (wire 0)=m₂.bank (wire 0) from put_other _ _ _ _ (by decide)]
    change WordBitView ((put (put m₁ (wire 2) p1) (wire 1) s1).bank (wire 0)) _
    rw [put_other _ _ _ _ (by decide : wire 0≠wire 1),put_other _ _ _ _ (by decide : wire 0≠wire 2)]
    simpa only [m₁,put_at] using P0
  have product : WordBitView (z.bank (wire 2)) ⟨[],[]⟩ := by simpa only [z,put_at] using P2
  have scratch (i : Fin 3) : WordBitView (z.bank (wire (Fin.natAdd 3 i))) ⟨[],[]⟩ := by
    have h0 : wire (Fin.natAdd 3 i)≠wire 0 := by fin_cases i <;> decide
    have h1 : wire (Fin.natAdd 3 i)≠wire 1 := by fin_cases i <;> decide
    have h2 : wire (Fin.natAdd 3 i)≠wire 2 := by fin_cases i <;> decide
    rw [hold _ h0 h1 h2]
    fin_cases i <;> first | exact M.clean 0 | exact M.clean 1 | exact M.clean 2
  have value : represented id word=s*p := by simpa only [word,sValue,pValue] using M.value
  have H := ((((P.join Q).join U).join W).join X).join Y
  exact ⟨z,⟨scale,tag,product,scratch⟩,value,M.stack,M.depth,
    by simpa only [cost,word,List.nil_append,stop,afterErase,Scrap.port,z] using H⟩

end ScaleUpdate

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialResidualContinue
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicSerialResidual (ResidualKeep residualKeep residualSource)
open PublicRemainderSettle (Wipe)
set_option autoImplicit false
variable {C k : ℕ}

/-- Only the heads not loaned to the tag/body relay. In particular neither
board, local output, output destination, nor count is in this park. -/
structure RepeatPark where
  pad : Bool
  extra : PackedHead
  serial : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  original : PackedHead
  cap : WordHead
  spare : PackedHead
  oldFactor : PackedHead
  staleTag : PackedHead
  root : PackedHead

def RepeatPark.reenter {live : Lanes} (park : RepeatPark) (row : Row) (board : Board k)
    (out : PackedHead) (count : WordHead) (reserve : PackedHead) :
    ContractedOrdinary C k live :=
  let h : ResidualKeep := ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,out,count⟩
  let st : PublicSerialThirdContinue.State C k := .stride park.pad park.extra
    (.stride park.serial park.flag park.d park.w board h (.done row park.root))
  .front reserve (.prior (.inl (.inl st)))

/-- The arithmetic board before retiring the ordinary multiplicity pair. -/
structure ReadyOutsideTag (board : Board k) (sword : List Bool) : Prop where
  scale : WordBitView (board.bank (wire 1)) ⟨[],sword⟩
  product : WordBitView (board.bank (wire 2)) ⟨[],[]⟩
  scratch : ∀ i : Fin 3, WordBitView (board.bank (wire (Fin.natAdd 3 i))) ⟨[],[]⟩

theorem Ready.outsideTag {a b : Board k} {sword : List Bool}
    (R : Ready a sword) (h : PublicSerialThirdContinue.OffTagBank a b) :
    ReadyOutsideTag b sword := by
  refine ⟨?_,?_,?_⟩
  · rw [h _ (by decide : wire 1≠PublicHigherCutoffScale.thresholdWire 3)]
    exact R.modulus
  · rw [h _ (by decide : wire 2≠PublicHigherCutoffScale.thresholdWire 3)]
    exact R.product
  · intro j
    have ne : wire (Fin.natAdd 3 j) ≠ PublicHigherCutoffScale.thresholdWire 3 := by
      fin_cases j <;> decide
    rw [h _ ne]
    exact R.scratch j

private def setRepeatTag (board : Board k) (pair : BaseBitPair) : Board k :=
  {board with bank := Function.update board.bank (wire 0) pair}

@[simp] private theorem repeatTag_at (board : Board k) (q : BaseBitPair) :
    (setRepeatTag board q).bank (wire 0)=q := by simp [setRepeatTag]

@[simp] private theorem repeatTag_same (board : Board k) :
    setRepeatTag board (board.bank (wire 0))=board := by simp [setRepeatTag]

@[simp] private theorem repeatTag_twice (board : Board k) (q r : BaseBitPair) :
    setRepeatTag (setRepeatTag board q) r=setRepeatTag board r := by
  simp [setRepeatTag,Function.update_idem]

/-- The nonloaned fields of a later true guard. The row, its retired
previous packet and the arithmetic board are held separately. -/
structure PureRepeatHold where
  pad : Bool
  extra : PackedHead
  serial : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  keep : ResidualKeep
  reserve : PackedHead

def PureRepeatHold.repark (h : PureRepeatHold) (next : PackedHead) : RepeatPark :=
  ⟨h.pad,h.extra,h.serial,h.flag,h.d,h.w,h.keep.original,h.keep.b,
    h.keep.spare,h.keep.w,h.keep.tags,next⟩

/-- Literal stationary front reached by the original later guard. -/
def PureRepeatHold.fence {live : Lanes} (h : PureRepeatHold) (r : Row)
    (b : Board k) (previous : PackedHead) : ContractedOrdinary C k live :=
  let g : PublicSerialResidual.RestartState C k :=
    .guard h.serial h.flag h.d h.w b h.keep previous (.ready true r)
  let c : PublicSerialResidualCross.State C k := .prior (.prior (.prior g))
  .front h.reserve (.prior (.inl (.inr ((h.pad,h.extra),c))))

inductive RepeatRelease (C k : ℕ) (live : Lanes) where
  | prior (first : Bool) (s : ContractedOrdinary C k live)
  | clearTag (first : Bool) (park : RepeatPark) (row : Row) (board : Board k)
      (src out : PackedHead) (count : WordHead) (phase : FlatBaseWipeLanePhase)
  | prepare (park : RepeatPark) (src out : PackedHead) (count : WordHead) (s : Prep.State k)
  | seek (park : RepeatPark) (row : Row) (board : Board k) (src out : PackedHead) (count : WordHead)
  | relay (park : RepeatPark) (row : Row) (s : PackedRecordRelay.State (Context k))
  | release (park : RepeatPark) (row : Row) (board : Board k) (out : PackedHead) (count : WordHead)
      (src : Wipe PackedCell)
  | pureWipe (hold : PureRepeatHold) (row : Row) (board : Board k) (previous : Wipe PackedCell)
  | pureStride (hold : PureRepeatHold) (board : Board k) (s : PublicHigherStride.State)
  | released (park : RepeatPark) (row : Row) (board : Board k) (out : PackedHead)
      (count : WordHead) (reserve : PackedHead)

def RepeatRelease.afterTag {live : Lanes} (first : Bool) (park : RepeatPark) (row : Row)
    (board : Board k) (src out : PackedHead) (count : WordHead) : RepeatRelease C k live :=
  if first then .prepare park src out count (Prep.start row board)
  else .seek park row board src out count

private def ordinaryReleaseInlet {live : Lanes} (first : Bool) :
    ContractedOrdinary C k live → Option (RepeatRelease C k live)
  | .ordinary _ out (.stride pad extra (.stride serial flag d w board h (.done r root))) =>
    some (.clearTag first ⟨pad,extra,serial,flag,d,w,h.original,h.b,h.spare,h.w,h.tags,root⟩
      r board h.block out h.count .gather)
  | _ => none

private def pureReleaseInlet {live : Lanes} :
    ContractedOrdinary C k live → Option (RepeatRelease C k live)
  | .front reserve (.prior (.inl (.inr ((pad,extra),
      .prior (.prior (.prior (.guard serial flag d w b h previous (.ready true r)))))))) =>
    let q := PublicRemainderSettle.wipeTick ⟨.begin,previous.past,previous.rest⟩
    some (.pureWipe ⟨pad,extra,serial,flag,d,w,h,reserve⟩ r b q.1)
  | _ => none

private def releaseInlet {live : Lanes} (first : Bool) (s : ContractedOrdinary C k live) :
    Option (RepeatRelease C k live) :=
  match ordinaryReleaseInlet first s with
  | some a => some a
  | none => if first then none else pureReleaseInlet s

/-- Intercept the absorbed ordinary stride, or the real later true
guard. The latter has no local block to merge or tag pair to retire. -/
def repeatReleaseTick (live : Lanes) : RepeatRelease C k live → RepeatRelease C k live × List Bool
  | .prior first s =>
    match releaseInlet first s with
    | some a => (a,[])
    | none => let q := contractedOrdinaryTick live s; (.prior first q.1,q.2)
  | .clearTag first park row board src out count .ready =>
    (RepeatRelease.afterTag first park row board src out count,[])
  | .clearTag first park row board src out count phase =>
    let q := flatBaseWipeLaneTick ⟨phase,board.bank (wire 0)⟩
    (.clearTag first park row (setRepeatTag board q.1.pair) src out count q.1.phase,q.2)
  | .prepare park src out count (.ready row board) => (.seek park row board src out count,[])
  | .prepare park src out count s => let q := Prep.tick s; (.prepare park src out count q.1,q.2)
  | .seek park row board src out count =>
    match out.rest with
    | a::as => (.seek park row board src ⟨a::out.past,as⟩ count,[])
    | [] => (.relay park row ⟨.between,⟨.load none,board⟩,src,out,count⟩,[])
  | .relay park row s =>
    match s.mode with
    | .done => (.release park row s.held.board s.out s.count ⟨.seek,s.source.past,s.source.rest⟩,[])
    | _ => let q := PackedRecordRelay.tick tagTick s; (.relay park row q.1,q.2)
  | .release park row board out count s =>
    match s.mode with
    | .done => (.released park row board out count ⟨s.past,s.rest⟩,[])
    | _ => let q := PublicRemainderSettle.wipeTick s; (.release park row board out count q.1,q.2)
  | .pureWipe hold row board ⟨.done,[],[]⟩ =>
    (.pureStride hold board (PublicHigherStride.leaveGuard (true,row) ⟨[],[]⟩),[])
  | .pureWipe hold row board previous =>
    let q := PublicRemainderSettle.wipeTick previous
    (.pureWipe hold row board q.1,q.2)
  | .pureStride hold board (.done r next) =>
    (.released (hold.repark next) r board hold.keep.block hold.keep.count hold.reserve,[])
  | .pureStride hold board s =>
    let q := PublicHigherStride.tick s
    (.pureStride hold board q.1,q.2)
  | s@(.released ..) => (s,[])

private theorem pureReleaseIdle (live : Lanes) (s : ContractedOrdinary C k live)
    (H : (pureReleaseInlet s).isSome=true) : contractedOrdinaryTick live s=(s,[]) := by
  unfold pureReleaseInlet at H
  split at H
  · rfl
  · cases H

private theorem before_repeat_release (live : Lanes) (first : Bool)
    {s z : ContractedOrdinary C k live} {ev : List Bool} {t : ℕ}
    (H : ChargedSegment (contractedOrdinaryTick live) s z ev t) :
    ChargedSegment (repeatReleaseTick live) (.prior first s) (.prior first z) ev t := by
  let test (a : ContractedOrdinary C k live) := (releaseInlet first a).isSome
  have ordinaryIdle (a : ContractedOrdinary C k live) (h : (ordinaryReleaseInlet first a).isSome=true) :
      contractedOrdinaryTick live a=(a,[]) := by
    cases a with
    | ordinary _ _ s =>
      cases s with
      | stride _ _ s =>
        cases s with
        | stride _ _ _ _ _ _ s => cases s <;> first | rfl | cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  have idle (a : ContractedOrdinary C k live) (h : test a=true) :
      contractedOrdinaryTick live a=(a,[]) := by
    cases E : ordinaryReleaseInlet first a with
    | some q => exact ordinaryIdle a (by simp [E])
    | none =>
      cases first with
      | false => exact pureReleaseIdle live a (by simpa only [test,releaseInlet,E,ite_false,Bool.false_eq_true] using h)
      | true => simp [test,releaseInlet,E] at h
  have go (a : ContractedOrdinary C k live) (h : test a=false) :
      repeatReleaseTick live (.prior first a)=
        (.prior first (contractedOrdinaryTick live a).1,(contractedOrdinaryTick live a).2) := by
    cases E : releaseInlet first a with
    | none => simp only [repeatReleaseTick,E]
    | some a' => simp [test,E] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test (contractedOrdinaryTick live)
    (repeatReleaseTick live) (RepeatRelease.prior first) idle go n s z ev N
  exact ⟨j,hj.trans hn,J⟩


/-- Clear exactly the actual retired ordinary pair; the sole row has not
yet been loaned to initial preparation. -/
theorem clear_repeat_tag (live : Lanes) (first : Bool) (park : RepeatPark) (row : Row)
    (board : Board k) (src out : PackedHead) (count : WordHead) (bits : List Bool)
    (old : WordBitView (board.bank (wire 0)) ⟨[],bits⟩) :
    ∃ b, PublicHigherCutoffScale.TagPairBlank b ∧ PublicSerialThirdContinue.OffTagBank board b ∧
      b.phase=board.phase ∧ b.stack=board.stack ∧ b.depth=board.depth ∧
      ChargedSegment (repeatReleaseTick (C := C) live)
        (.clearTag first park row board src out count .gather)
        (RepeatRelease.afterTag first park row b src out count)
        [] (eraseCost ([] : List Bool) bits+1) := by
  obtain ⟨q,E,V⟩ := flatBaseWipeEraseRun (board.bank (wire 0)) [] bits old
  let z := setRepeatTag board q
  have other : PublicSerialThirdContinue.OffTagBank board z := by
    intro i ne
    exact Function.update_of_ne ne q board.bank
  have blank : PublicHigherCutoffScale.TagPairBlank z := by
    change WordBitView (z.bank (wire 0)) ⟨[],[]⟩
    simpa only [z,repeatTag_at] using V
  let wrap (a : FlatBaseWipeLane) : RepeatRelease C k live :=
    .clearTag first park row (setRepeatTag board a.pair) src out count a.phase
  let done (a : FlatBaseWipeLane) : Bool := match a.phase with | .ready => true | _ => false
  have S : ChargedSegment (repeatReleaseTick (C := C) live) (wrap ⟨.gather,board.bank (wire 0)⟩)
      (RepeatRelease.afterTag first park row z src out count) [] (eraseCost ([] : List Bool) bits+1) := by
    refine PublicSquarefreeLayerFrame.relayCharged flatBaseWipeLaneTick done wrap
      (fun a => RepeatRelease.afterTag first park row (setRepeatTag board a.pair) src out count)
      ?_ ?_ ?_ _ ⟨.gather,board.bank (wire 0)⟩ ⟨.ready,q⟩ [] E rfl
    · rintro ⟨m,a⟩ H
      cases m with
      | ready => cases H
      | _ => simp only [wrap,repeatReleaseTick,repeatTag_at,repeatTag_twice]
    · rintro ⟨m,a⟩ H
      cases m <;> first | rfl | cases H
    · rintro ⟨m,a⟩ H
      cases m <;> first | rfl | cases H
  exact ⟨z,blank,other,rfl,rfl,rfl,by simpa only [wrap,repeatTag_same] using S⟩

private def repeatPrepDone (s : Prep.State k) : Bool :=
  match s with | .ready .. => true | _ => false

/-- Prep owns the row and board during the exact physical copy and clears. -/
theorem repeat_prepare_exact (live : Lanes) (park : RepeatPark) (src out : PackedHead)
    (count : WordHead) (row : Row) (b z : Board k) (cap : ℕ)
    (H : ChargedSegment Prep.tick (Prep.start row b) (Prep.stop row z) [] cap) :
    ChargedSegment (repeatReleaseTick (C := C) live)
      (.prepare park src out count (Prep.start row b)) (.seek park row z src out count) [] (cap+1) := by
  let wrap := RepeatRelease.prepare (C := C) (k := k) (live := live) park src out count
  have idle (a : Prep.State k) (D : repeatPrepDone a=true) : Prep.tick a=(a,[]) := by
    cases a <;> first | rfl | cases D
  have go (a : Prep.State k) (D : repeatPrepDone a=false) :
      repeatReleaseTick live (wrap a)=(wrap (Prep.tick a).1,(Prep.tick a).2) := by
    cases a <;> first | rfl | cases D
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch repeatPrepDone Prep.tick
    (repeatReleaseTick live) wrap idle go n _ _ [] N
  have P : ChargedSegment (repeatReleaseTick (C := C) live)
      (wrap (Prep.start row b)) (wrap (Prep.stop row z)) [] cap := ⟨j,hj.trans hn,J⟩
  have Q : ChargedSegment (repeatReleaseTick (C := C) live)
      (wrap (Prep.stop row z)) (.seek park row z src out count) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.nil_append,wrap] using P.join Q

private theorem seek_repeat_release (live : Lanes) (park : RepeatPark) (row : Row) (board : Board k)
    (src : PackedHead) (count : WordHead) (past rest : List PackedCell) :
    execute (repeatReleaseTick (C := C) live) (rest.length+1) (.seek park row board src ⟨past,rest⟩ count) =
      (.relay park row ⟨.between,⟨.load none,board⟩,src,⟨rest.reverse++past,[]⟩,count⟩,[]) := by
  induction rest generalizing past with
  | nil => rfl
  | cons a as ih =>
    have H : repeatReleaseTick (C := C) live (.seek park row board src ⟨past,a::as⟩ count)=
        (.seek park row board src ⟨a::past,as⟩ count,[]) := rfl
    rw [List.length_cons,execute.eq_2]
    simp only [H,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

private def relayDone (s : PackedRecordRelay.State (Context k)) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem finish_repeat_release (live : Lanes) (park : RepeatPark) (row : Row)
    {s : PackedRecordRelay.State (Context k)}
    (z : Board k) (src out : List PackedCell) (cap : ℕ)
    (H : ChargedSegment (PackedRecordRelay.tick tagTick) s
      ⟨.done,⟨.load none,z⟩,⟨src,[]⟩,⟨out,[]⟩,⟨[],[]⟩⟩ [] cap) :
    ChargedSegment (repeatReleaseTick (C := C) live) (.relay park row s)
      (.released park row z ⟨out,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      [] (cap+1+(reclaimClock src [])) := by
  let e : PackedRecordRelay.State (Context k) := ⟨.done,⟨.load none,z⟩,⟨src,[]⟩,⟨out,[]⟩,⟨[],[]⟩⟩
  have idle (q : PackedRecordRelay.State (Context k)) (h : relayDone q=true) :
      PackedRecordRelay.tick tagTick q=(q,[]) := by
    rcases q with ⟨m,_,_,_,_⟩
    cases m <;> first | rfl | cases h
  have go (q : PackedRecordRelay.State (Context k)) (h : relayDone q=false) :
      repeatReleaseTick (C := C) live (.relay park row q)=
        (.relay park row (PackedRecordRelay.tick tagTick q).1,(PackedRecordRelay.tick tagTick q).2) := by
    rcases q with ⟨m,_,_,_,_⟩
    cases m <;> first | rfl | cases h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch relayDone (PackedRecordRelay.tick tagTick)
    (repeatReleaseTick live) (RepeatRelease.relay park row) idle go n s e [] N
  have body : ChargedSegment (repeatReleaseTick (C := C) live) (.relay park row s) (.relay park row e) [] cap :=
    ⟨j,hj.trans hn,J⟩
  let wrap (q : Wipe PackedCell) : RepeatRelease C k live := .release park row z ⟨out,[]⟩ ⟨[],[]⟩ q
  let done (q : Wipe PackedCell) : Bool := match q.mode with | .done => true | _ => false
  let stop := RepeatRelease.released (C := C) (live := live) park row z ⟨out,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩
  have wipe : ChargedSegment (repeatReleaseTick (C := C) live)
      (wrap ⟨.seek,src,[]⟩) stop [] (reclaimClock src []) := by
    refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick done wrap
      (fun q => .released park row z ⟨out,[]⟩ ⟨[],[]⟩ ⟨q.past,q.rest⟩)
      ?_ ?_ ?_ _ ⟨.seek,src,[]⟩ ⟨.done,[],[]⟩ []
      (PublicRemainderSettle.wipe_from_split src []) rfl
    all_goals
      rintro ⟨m,ps,rs⟩ E
      cases m <;> first | rfl | cases E
  have gate : ChargedSegment (repeatReleaseTick (C := C) live)
      (.relay park row e) (wrap ⟨.seek,src,[]⟩) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.nil_append,stop] using (body.join gate).join wipe


/-- The shared physical merge owns both cursors. A right-fenced global
prefix has empty rest and therefore pays only the seek-to-relay gate. -/
theorem ready_repeat_seek_release (live : Lanes) (park : RepeatPark) (row : Row)
    (board : Board k) (out : PackedHead) {p : ℕ} [Fact p.Prime]
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready board sword) (rs : List ((ZMod p)[X] × ℕ)) (tags : ∀ a∈rs,0<a.2) :
    let before := out.rest.reverse++out.past
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun a => (a.1,s*a.2))).flatMap factorFrame
    ∃ b, Ready b sword ∧ b.stack=board.stack ∧ b.depth=board.depth ∧
      ChargedSegment (repeatReleaseTick (C := C) live)
        (.seek park row board ⟨[],localCells⟩ out ⟨[],[]⟩)
        (.released park row b ⟨scaled.reverse++before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩) []
        ((out.rest.length+1)+
          (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs+1+
            reclaimClock localCells.reverse [])) := by
  intro before localCells scaled
  have S : ChargedSegment (repeatReleaseTick (C := C) live)
      (.seek park row board ⟨[],localCells⟩ out ⟨[],[]⟩)
      (.relay park row ⟨.between,⟨.load none,board⟩,⟨[],localCells⟩,⟨before,[]⟩,⟨[],[]⟩⟩)
      [] (out.rest.length+1) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    obtain ⟨past,rest⟩ := out
    exact seek_repeat_release (C := C) live park row board ⟨[],localCells⟩ ⟨[],[]⟩ past rest
  obtain ⟨b,hb,hs,hd,R⟩ := append_scaled_list board s sword spos value ready rs tags before
  have U := finish_repeat_release (C := C) live park row b localCells.reverse (scaled.reverse++before) _ R
  exact ⟨b,hb,hs,hd,by simpa only [List.nil_append] using S.join U⟩

def RepeatPark.ofCarry (c : PublicSerialThirdContinue.Carry k) (root : PackedHead) : RepeatPark :=
  ⟨c.m.pad,c.extra,c.m.wire,c.m.flag,c.m.d,c.m.w,c.v.keep.row.output,c.v.keep.b,
    c.v.keep.spare,c.v.z,c.v.tags,root⟩

/-- Literal fence of the old controller after the charged residual copy. -/
def RepeatPark.nestedStride {live : Lanes} (outerPad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (root : PackedHead) : ContractedOrdinary C k live :=
  .ordinary outerPad out (.stride c.m.pad c.extra (.stride c.m.wire c.m.flag c.m.d c.m.w
    c.m.z (residualKeep c.v) (.done (residualSource c.v) root)))

/-- The exact old segment, followed by its one live stride-to-clear switch. -/
theorem repeat_from_stride (live : Lanes) (first outerPad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (root : PackedHead)
    {start : ContractedOrdinary C k live} {events : List Bool} {t : ℕ}
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (RepeatPark.nestedStride outerPad out c root) events t) :
    ChargedSegment (repeatReleaseTick live) (.prior first start)
      (.clearTag first (RepeatPark.ofCarry c root) (residualSource c.v) c.m.z
        c.v.block out c.v.count .gather) events (t+1) := by
  have A := before_repeat_release live first run
  have B : ChargedSegment (repeatReleaseTick (C := C) live)
      (.prior first (RepeatPark.nestedStride outerPad out c root))
      (.clearTag first (RepeatPark.ofCarry c root) (residualSource c.v) c.m.z
        c.v.block out c.v.count .gather) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using A.join B

private def pureWiped : Wipe PackedCell → Bool
  | ⟨.done,[],[]⟩ => true
  | _ => false

private theorem pureWipeExact (live : Lanes) (hold : PureRepeatHold) (r : Row)
    (b : Board k) (cells : List PackedCell) :
    ChargedSegment (repeatReleaseTick (C := C) live)
      (.pureWipe hold r b ⟨.seek,[],cells⟩)
      (.pureStride hold b (PublicHigherStride.leaveGuard (true,r) ⟨[],[]⟩)) []
      ((cells.length+1)+(cells.length+1)+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick pureWiped
    (RepeatRelease.pureWipe (C := C) (live := live) hold r b)
    (fun w => .pureStride hold b (PublicHigherStride.leaveGuard (true,r) ⟨w.past,w.rest⟩))
    ?_ ?_ ?_ _ ⟨.seek,[],cells⟩ ⟨.done,[],[]⟩ []
    (PublicRemainderSettle.wipe_from_split [] cells) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ E
    cases m <;> cases ps <;> cases rs <;> first | rfl | cases E

private def pureStrideDone : PublicHigherStride.State → Bool
  | .done .. => true
  | _ => false

private theorem liftPureStride (live : Lanes) (hold : PureRepeatHold) (b : Board k)
    (r : Row) (next : PackedHead) {s : PublicHigherStride.State} {cap : ℕ}
    (H : ChargedSegment PublicHigherStride.tick s (.done r next) [] cap) :
    ChargedSegment (repeatReleaseTick (C := C) live) (.pureStride hold b s)
      (.released (hold.repark next) r b hold.keep.block hold.keep.count hold.reserve) []
      (cap+1) := by
  let wrap := RepeatRelease.pureStride (C := C) (live := live) hold b
  let done (x : PublicHigherStride.State) : RepeatRelease C k live :=
    match x with
    | .done r' next' => .released (hold.repark next') r' b hold.keep.block hold.keep.count hold.reserve
    | _ => wrap x
  have G (x : PublicHigherStride.State) (E : pureStrideDone x=false) :
      repeatReleaseTick live (wrap x)=(wrap (PublicHigherStride.tick x).1,(PublicHigherStride.tick x).2) := by
    cases x <;> first | rfl | cases E
  have F (x : PublicHigherStride.State) (E : pureStrideDone x=true) :
      repeatReleaseTick live (wrap x)=(done x,[]) := by
    cases x <;> first | rfl | cases E
  have I (x : PublicHigherStride.State) (E : pureStrideDone x=true) :
      PublicHigherStride.tick x=(x,[]) := by
    cases x <;> first | rfl | cases E
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicSquarefreeLayerFrame.relayCharged (step := repeatReleaseTick live)
    PublicHigherStride.tick pureStrideDone wrap done G F I n s (.done r next) [] N rfl
  exact ⟨j,by omega,J⟩

open PublicQuotientComplete (bank) in
/-- At the actual later true derivative guard, retire its old packed
row and compute the selected root on that returned blank lane. The
global output and the original local reserve are not loaned. -/
theorem release_pure_from_guard {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ContractedOrdinary C k live} (hold : PureRepeatHold) (r : Row) (b : Board k)
    (previous : PackedHead) (cs : List (ZMod p)) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start (hold.fence r b previous) events t)
    (quiet : previous.past=[]) (coeff : r.output=bank cs)
    (modulus : r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[])
    (positive : 1<cs.length) (monic : cs[cs.length-1]?.getD 0=1)
    (pure : (ofDense cs).derivative=0) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let ys := denseCoefficientStride p cs
    let next := bank ys
    ChargedSegment (repeatReleaseTick live) (.prior false start)
      (.released (hold.repark next) r b hold.keep.block hold.keep.count hold.reserve) events
      (t+(PublicRemainderSettle.wipeCost previous.rest.length+1)+
        (PublicHigherDerivativeGuard.guardCost n r.output.rest.length cs.length+1+(next.rest.length+1))+1) ∧
    readPadded next.rest=some (ys.length-1,ofDense ys) ∧
      (ofDense cs=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense cs).natDegree) := by
  intro n ys next
  obtain ⟨word,read,raised,smaller⟩ := PublicHigherStride.selected_packet_semantics cs positive monic pure
  have front := before_repeat_release live false run
  have gate : ChargedSegment (repeatReleaseTick (C := C) live)
      (.prior false (hold.fence r b previous))
      (.pureWipe hold r b ⟨.seek,[],previous.rest⟩) [] 1 := by
    cases previous with
    | mk past rest =>
      have E : past=[] := quiet
      subst past
      cases hold
      exact ⟨1,by decide,rfl⟩
  have wipe := pureWipeExact (C := C) live hold r b previous.rest
  let vals := cs.map ZMod.val
  have fit : ∀ a ∈ vals, a<p := by
    intro a H
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp H
    exact ZMod.val_lt c
  have input : r.output=⟨[],PublicHigherNormalizeRows.packets n vals⟩ := by
    change r.output=⟨[],PublicHigherNormalizeRows.packets (PublicNonmonicPowerIngress.mountedWidth p)
      (cs.map ZMod.val)⟩
    simpa only [PublicHigherStride.mountedPackets,bank] using coeff
  have S := PublicHigherStride.copy_from_loan r n p vals (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) fit input modulus blank
  change PublicHigherNormalizeRows.packets n (PublicHigherStride.chosen p 0 vals)=paddedCoefficients ys at word
  rw [word] at S
  have Q : ChargedSegment PublicHigherStride.tick (PublicHigherStride.leaveGuard (true,r) ⟨[],[]⟩)
      (.done r next) [] (PublicHigherDerivativeGuard.guardCost n r.output.rest.length cs.length+1+
        (next.rest.length+1)) := by
    change ChargedSegment PublicHigherStride.tick
      (.copying ⟨(PublicHigherDerivativeGuard.loan r).1,true,[]⟩ (PublicHigherDerivativeGuard.loan r).2)
      _ [] _
    simpa only [vals,bank,next,List.length_map] using S
  have tail := liftPureStride (C := C) live hold b r next Q
  refine ⟨?_,read,raised,smaller⟩
  simpa only [PublicRemainderSettle.wipeCost,Nat.add_assoc,List.nil_append,List.append_nil] using
    (((front.join gate).join wipe).join tail)

/-- Subsequent rounds keep the literal resident scale and clear the only
pair lent to the ordinary writer on the way to this stride. -/
theorem merge_release_at_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ContractedOrdinary C k live} (outerPad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (root : PackedHead)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (RepeatPark.nestedStride outerPad out c root) events t)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (resident : ReadyOutsideTag c.m.z sword)
    (rs : List ((ZMod p)[X] × ℕ)) (tags : ∀ a∈rs,0<a.2)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩) (count : c.v.count=⟨[],[]⟩)
    (retired : PublicSerialThirdContinue.RetiredPairMeasured c) :
    let park := RepeatPark.ofCarry c root
    let before := out.rest.reverse++out.past
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun a => (a.1,s*a.2))).flatMap factorFrame
    ∃ b bits, WordBitView (c.m.z.bank (wire 0)) ⟨[],bits⟩ ∧
      bits.length ≤ localCells.length ∧ Ready b sword ∧ b.stack=c.m.z.stack ∧ b.depth=c.m.z.depth ∧
      ChargedSegment (repeatReleaseTick live) (.prior false start)
        (.released park (residualSource c.v) b ⟨scaled.reverse++before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩) events
        ((t+1+(eraseCost ([] : List Bool) bits+1))+
          ((out.rest.length+1)+
            (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs+1+
              reclaimClock localCells.reverse []))) := by
  intro park before localCells scaled
  have A := repeat_from_stride live false outerPad out c root run
  obtain ⟨bits,V,L⟩ := retired
  have extent : bits.length ≤ localCells.length := by simpa only [localWord] using L
  have old : WordBitView (c.m.z.bank (wire 0)) ⟨[],bits⟩ := V
  obtain ⟨z,blank,off,_,zs,zd,T⟩ := clear_repeat_tag (C := C) live false park (residualSource c.v)
    c.m.z c.v.block out c.v.count bits old
  have ready : Ready z sword := by
    refine ⟨?_,blank,?_,?_⟩
    · rw [off _ (by decide : wire 1≠PublicHigherCutoffScale.thresholdWire 3)]
      exact resident.scale
    · rw [off _ (by decide : wire 2≠PublicHigherCutoffScale.thresholdWire 3)]
      exact resident.product
    · intro j
      have ne : wire (Fin.natAdd 3 j) ≠ PublicHigherCutoffScale.thresholdWire 3 := by
        fin_cases j <;> decide
      rw [off _ ne]
      exact resident.scratch j
  obtain ⟨b,hb,hs,hd,U⟩ := ready_repeat_seek_release (C := C) live park (residualSource c.v)
    z out s sword spos value ready rs tags
  rw [← localWord] at U
  have T' : ChargedSegment (repeatReleaseTick (C := C) live)
      (.clearTag false park (residualSource c.v) c.m.z c.v.block out c.v.count .gather)
      (.seek park (residualSource c.v) z c.v.block out ⟨[],[]⟩)
      [] (eraseCost ([] : List Bool) bits+1) := by
    simpa only [RepeatRelease.afterTag,Bool.false_eq_true,ite_false,count] using T
  exact ⟨b,bits,old,extent,hb,hs.trans zs,hd.trans zd,by simpa only [List.append_nil] using (A.join T').join U⟩

/-- First raw contraction: retire the actual occupied pair, then run the
checked initial preparation on the same row. Its resident word is the
original characteristic, never assumed to exist on the cutoff board. -/
theorem merge_release_from_cutoff {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ContractedOrdinary C k live} (outerPad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (root : PackedHead) {fits : List Bool → Prop}
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (RepeatPark.nestedStride outerPad out c root) events t)
    (retained : PublicHigherCutoffScale.RetainedScaleWithin C c.m.z fits)
    (modulus : (residualSource c.v).frame.modulus=
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (rs : List ((ZMod p)[X] × ℕ)) (tags : ∀ a∈rs,0<a.2)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩) (count : c.v.count=⟨[],[]⟩)
    (retired : PublicSerialThirdContinue.RetiredPair c.m) :
    let park := RepeatPark.ofCarry c root
    let before := out.rest.reverse++out.past
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun a => (a.1,p*a.2))).flatMap factorFrame
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    ∃ b bits fourth, WordBitView (c.m.z.bank (wire 0)) ⟨[],bits⟩ ∧
      WordBitView (c.m.z.bank (wire 3)) ⟨[],fourth⟩ ∧
      Ready b pword ∧ b.stack=c.m.z.stack ∧ b.depth=c.m.z.depth ∧
      ChargedSegment (repeatReleaseTick live) (.prior true start)
        (.released park (residualSource c.v) b ⟨scaled.reverse++before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩) events
        (((t+1+(eraseCost ([] : List Bool) bits+1))+(Prep.cost C pword fourth+1))+
          ((out.rest.length+1)+
            (PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs+1+
              reclaimClock localCells.reverse []))) := by
  intro park before localCells scaled pword
  have A := repeat_from_stride live true outerPad out c root run
  obtain ⟨bits,V⟩ := retired
  have old : WordBitView (c.m.z.bank (wire 0)) ⟨[],bits⟩ := V
  obtain ⟨z,blank,off,_,zs,zd,T⟩ := clear_repeat_tag (C := C) live true park (residualSource c.v)
    c.m.z c.v.block out c.v.count bits old
  have keep := off.retainedScale retained.forget
  obtain ⟨fourth,b,W,R,_,_,bs,bd,P⟩ := Prep.mounted_exact (residualSource c.v) z pword modulus keep blank
  have W' : WordBitView (c.m.z.bank (wire 3)) ⟨[],fourth⟩ := by
    rw [off _ (by decide : wire 3≠PublicHigherCutoffScale.thresholdWire 3)] at W
    exact W
  have Q := repeat_prepare_exact (C := C) live park c.v.block out c.v.count (residualSource c.v) z b _ P
  have value : represented id pword=p :=
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)
  obtain ⟨b',hb,hs,hd,U⟩ := ready_repeat_seek_release (C := C) live park (residualSource c.v)
    b out p pword (Fact.out : Nat.Prime p).pos value R rs tags
  rw [← localWord] at U
  have T' : ChargedSegment (repeatReleaseTick (C := C) live)
      (.clearTag true park (residualSource c.v) c.m.z c.v.block out c.v.count .gather)
      (.prepare park c.v.block out c.v.count (Prep.start (residualSource c.v) z))
      [] (eraseCost ([] : List Bool) bits+1) := T
  have WQ : ChargedSegment (repeatReleaseTick live) (.prior true start)
      (.seek park (residualSource c.v) b c.v.block out ⟨[],[]⟩) events
      (t+1+(eraseCost ([] : List Bool) bits+1)+(Prep.cost C pword fourth+1)) := by
    have M := (A.join T').join Q
    rw [count] at M
    simpa only [List.append_nil] using M
  have End := WQ.join U
  rw [List.append_nil] at End
  exact ⟨b',bits,fourth,old,W',hb,(hs.trans bs).trans zs,(hd.trans bd).trans zd,End⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag


namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (residualKeep)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

private theorem liftOrdinaryStride (live : Lanes) (pad : Bool) (out : PackedHead)
    (s : PublicSerialThirdContinue.State C k) (t : ℕ) :
    execute (contractedOrdinaryTick live) t (.ordinary pad out s) =
      let q := execute (PublicSerialThirdContinue.tick live) t s
      (.ordinary pad out q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,contractedOrdinaryTick,ih]

/-- At the actual unfinished positive branch, the old controller takes
one charged stride. Both output heads and their original count receipt
are retained at the idle nested fence. -/
theorem serial_raw_contracted_next_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (l : Layout) (i : ℕ) (events : List Bool) (cap : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let kept := rootPorts O (residualKeep old.v).original
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let earlier := (residualKeep old.v).block
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      earlier=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad earlier last) events cap ∧
      carry.v.keep.row=bankRow (p := p) kept l i ∧
      carry.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ ∧
      PublicHigherCutoffScale.RetainedScaleWithin C carry.m.z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      (inner.residual≠1 → ∃ cs : List (ZMod p), cs≠[] ∧
        let ys := denseCoefficientStride p (cs++[1])
        carry.v.keep.nextC=bank (cs++[1]) ∧
        PublicSerialThirdContinue.RetirementWords carry.v ∧
        PublicSerialThirdContinue.RetiredPairMeasured carry ∧
        PublicEuclidChain.UnitRetiredFits p pre.length carry.v.keep.spare carry.v.keep.b ∧
        (ofDense ys).natDegree≤pre.length ∧ cs.length≤pre.length ∧
        ChargedSegment (contractedOrdinaryTick live) start
          (.ordinary old.m.pad earlier (.stride carry.m.pad carry.extra
            (.stride carry.m.wire carry.m.flag carry.m.d carry.m.w carry.m.z
              (residualKeep carry.v) (.done (PublicSerialResidual.residualSource carry.v) (bank ys)))))
          events (cap+(1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
            PublicSerialResidual.retiredStrideBudget p cs.length carry.v.keep.nextC (bank ys))) ∧
        readPadded (bank ys).rest=some (ys.length-1,ofDense ys) ∧
        inner.residual=ofDense ys^p ∧ ((ofDense ys).natDegree < inner.residual.natDegree)) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,root,small,run,row,block,retained,shape⟩ :=
    serial_raw_contracted_ordinary live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  refine ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,root,run,row,block,retained,?_⟩
  intro unfinished
  rcases shape with ⟨_,complete,_,_,_⟩ | ⟨cs,done,csWord,residual,owned⟩
  · exact (unfinished complete).elim
  · have cpos : cs≠[] := by
      intro N
      subst cs
      apply unfinished
      rw [← residual]
      have one : ofDense ([1] : List (ZMod p)) = 1 := by
        ext j
        cases j <;> simp [ofDense,coeff_one]
      simpa only [List.nil_append] using one
    obtain ⟨exit,Y,retWord,retPair,spare⟩ := owned cpos
    obtain ⟨⟨t,ht,T⟩,parse,power,degree⟩ :=
      PublicSerialThirdContinue.inner_done_stride (C := C) live c exit kept l i cs cpos
        row Y csWord (PublicSquarefreeDivision.monic_dense fs) next residual
    have H := liftOrdinaryStride (C := C) live old.m.pad (residualKeep old.v).block (.innerDone c) t
    rw [T] at H
    rw [done] at run
    let ys := denseCoefficientStride p (cs++[1])
    have Q : ChargedSegment (contractedOrdinaryTick live)
        (.ordinary old.m.pad (residualKeep old.v).block (.innerDone c))
        (.ordinary old.m.pad (residualKeep old.v).block (.stride c.m.pad c.extra
          (.stride c.m.wire c.m.flag c.m.d c.m.w c.m.z (residualKeep c.v)
            (.done (PublicSerialResidual.residualSource c.v) (bank ys))))) []
        (1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
          PublicSerialResidual.retiredStrideBudget p cs.length c.v.keep.nextC (bank ys)) :=
      ⟨t,ht,H⟩
    have divides : inner.residual ∣ F :=
      inner.residual_dvd.trans ⟨next.w,((mul_comm next.c next.w).trans next.reconstruct).symm⟩
    have Fdegree : F.natDegree=fs.length := by
      change (ofDense (fs++[1])).natDegree=fs.length
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero)]
      simp
    have strict : (ofDense ys).natDegree < inner.residual.natDegree := residual ▸ degree
    have upper : inner.residual.natDegree≤pre.length := by
      have U := Polynomial.natDegree_le_of_dvd divides (PublicSquarefreeDivision.monic_dense fs).ne_zero
      rw [Fdegree] at U
      exact U.trans small
    have d := ofDense_degree (cs++[1]) (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)
    rw [residual,List.length_append,List.length_singleton,Nat.add_sub_cancel] at d
    have oldRows : cs.length≤pre.length := by rw [← d]; exact upper
    exact ⟨cs,cpos,csWord,retWord,retPair,spare,strict.le.trans upper,oldRows,
      by simpa only [List.append_nil] using run.join Q,parse,residual.symm.trans power,residual ▸ degree⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicSerialResidualContinue
set_option autoImplicit false
variable {C k : ℕ}

inductive RepeatAdvance (C k : ℕ) (live : Lanes) where
  | merge (s : RepeatRelease C k live)
  | advance (park : RepeatPark) (out : PackedHead) (count : WordHead) (reserve : PackedHead)
      (s : ScaleUpdate.State k)
  | returned (next : ContractedOrdinary C k live)

/-- The released cursor remains the reserve. Only the single returned
row and board are loaned while the multiplier updates the scale. -/
def repeatAdvanceTick (live : Lanes) : RepeatAdvance C k live → RepeatAdvance C k live × List Bool
  | .merge (.released park r b out count reserve) =>
    (.advance park out count reserve (ScaleUpdate.start r b),[])
  | .merge s => let q := repeatReleaseTick live s; (.merge q.1,q.2)
  | .advance park out count reserve (.ready r b) =>
    (.returned (park.reenter r b out count reserve),[])
  | .advance park out count reserve s =>
    let q := ScaleUpdate.tick s
    (.advance park out count reserve q.1,q.2)
  | s@(.returned _) => (s,[])

private theorem before_repeat_advance (live : Lanes) {s z : RepeatRelease C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (repeatReleaseTick live) s z events t) :
    ChargedSegment (repeatAdvanceTick live) (.merge s) (.merge z) events t := by
  let test : RepeatRelease C k live → Bool := fun x => match x with | .released .. => true | _ => false
  have idle (x : RepeatRelease C k live) (h : test x=true) : repeatReleaseTick live x=(x,[]) := by
    cases x <;> first | rfl | simp [test] at h
  have go (x : RepeatRelease C k live) (h : test x=false) :
      repeatAdvanceTick live (.merge x)=(.merge (repeatReleaseTick live x).1,(repeatReleaseTick live x).2) := by
    cases x <;> first | rfl | simp [test] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (repeatReleaseTick live) (repeatAdvanceTick live) RepeatAdvance.merge idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem next_scale_advance (live : Lanes) (park : RepeatPark)
    (out : PackedHead) (count : WordHead) (reserve : PackedHead)
    {s z : ScaleUpdate.State k} {t : ℕ} (H : ChargedSegment ScaleUpdate.tick s z [] t) :
    ChargedSegment (repeatAdvanceTick (C := C) live)
      (.advance park out count reserve s) (.advance park out count reserve z) [] t := by
  let test : ScaleUpdate.State k → Bool := fun x => match x with | .ready _ _ => true | _ => false
  let wrap := RepeatAdvance.advance (C := C) (k := k) (live := live) park out count reserve
  have idle (x : ScaleUpdate.State k) (h : test x=true) : ScaleUpdate.tick x=(x,[]) := by
    cases x <;> first | rfl | simp [test] at h
  have go (x : ScaleUpdate.State k) (h : test x=false) :
      repeatAdvanceTick live (wrap x)=(wrap (ScaleUpdate.tick x).1,(ScaleUpdate.tick x).2) := by
    cases x <;> first | rfl | simp [test] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test ScaleUpdate.tick
    (repeatAdvanceTick live) wrap idle go n s z [] N
  exact ⟨j,hj.trans hn,J⟩

/-- After the real release, advance the scale once and reenter with the
same restored row, global right fence and newly empty local reserve. -/
theorem advance_released (live : Lanes) {start : RepeatRelease C k live}
    (park : RepeatPark) (r : Row) (b : Board k) (out : PackedHead) (count : WordHead)
    (reserve : PackedHead) (sword pword : List Bool) (s p : ℕ)
    (source : r.frame.modulus=⟨[],pword⟩) (ready : Ready b sword)
    (sValue : represented id sword=s) (pValue : represented id pword=p)
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment (repeatReleaseTick live) start
      (.released park r b out count reserve) events t) :
    let word := flatBaseMixedProduct sword pword
    ∃ z, Ready z word ∧ represented id word=s*p ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (repeatAdvanceTick live) (.merge start)
        (.returned (park.reenter r z out count reserve)) events
        ((t+1)+ScaleUpdate.cost sword pword+1) := by
  intro word
  obtain ⟨z,R,V,stack,depth,U⟩ := ScaleUpdate.mounted_exact r b sword pword s p source ready sValue pValue
  have A := before_repeat_advance live H
  have B : ChargedSegment (repeatAdvanceTick (C := C) live)
      (.merge (.released park r b out count reserve))
      (.advance park out count reserve (ScaleUpdate.start r b)) [] 1 := ⟨1,by decide,rfl⟩
  have D := next_scale_advance (C := C) live park out count reserve U
  have E : ChargedSegment (repeatAdvanceTick (C := C) live)
      (.advance park out count reserve (ScaleUpdate.stop r z))
      (.returned (park.reenter r z out count reserve)) [] 1 := ⟨1,by decide,rfl⟩
  exact ⟨z,R,V,stack,depth,by simpa only [List.append_nil,word] using (((A.join B).join D).join E)⟩



open PublicQuotientComplete (bank bankRow)
open PublicSerialResidual (residualKeep residualSource)

-- The previous row is the very packed bank that this restart will wipe.
private theorem restartRow_oldFits {p : ℕ} [Fact p.Prime] (r : Row) (old : List (ZMod p))
    {N : ℕ} (H : old.length≤N+1) :
    PublicEuclidChain.UnitSpareFits p N (PublicSerialResidual.restartRow r (bank old)).output := by
  refine ⟨rfl,?_⟩
  change (paddedCoefficients old).length≤(N+1)*(PublicEuclidChain.mountedWidth p+1)
  rw [PublicRemainderFinite.paddedSpan]
  exact Nat.mul_le_mul_right _ H

/-- The actual unfinished nonunit contracted pass scales its emitted records,
releases their local source and enters the next pass with its paid scale. -/
theorem serial_raw_first_repeat_rearm {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (l : ConductorLiveAccumulation.Layout) (i : ℕ) (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let out := (residualKeep old.v).block
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let kept := rootPorts O (residualKeep old.v).original
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      out=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad out last) events cap ∧
      carry.v.keep.row=bankRow (p := p) kept l i ∧
      (inner.residual≠1 → ∃ cs : List (ZMod p), cs≠[] ∧
        let ys := denseCoefficientStride p (cs++[1])
        let root := bank ys
        let r := residualSource carry.v
        let park : RepeatPark := ⟨carry.m.pad,carry.extra,carry.m.wire,carry.m.flag,carry.m.d,carry.m.w,
          carry.v.keep.row.output,carry.v.keep.b,carry.v.keep.spare,carry.v.z,carry.v.tags,root⟩
        let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
        let updated := flatBaseMixedProduct pword pword
        let before := out.rest.reverse++out.past
        let localCells := inner.emitted.flatMap factorFrame
        let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
        let strideCap := cap + (1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
          PublicSerialResidual.retiredStrideBudget p cs.length carry.v.keep.nextC root)
        r=PublicSerialResidual.restartRow (bankRow (p := p) kept l i) (bank (cs++[1])) ∧
        readPadded root.rest=some (ys.length-1,ofDense ys) ∧
        inner.residual=ofDense ys^p ∧ ((ofDense ys).natDegree < inner.residual.natDegree) ∧
        PublicEuclidChain.UnitRetiredFits p pre.length park.spare park.cap ∧ (ofDense ys).natDegree≤pre.length ∧
        cs.length≤pre.length ∧ PublicEuclidChain.UnitSpareFits p pre.length r.output ∧
        ∃ z bits fourth, WordBitView (carry.m.z.bank (wire 0)) ⟨[],bits⟩ ∧
          WordBitView (carry.m.z.bank (wire 3)) ⟨[],fourth⟩ ∧ bits.length ≤ localCells.length ∧
          Ready z updated ∧ represented id updated=p^2 ∧ z.stack=carry.m.z.stack ∧ z.depth=carry.m.z.depth ∧
          ChargedSegment (repeatAdvanceTick live) (.merge (.prior true start))
            (.returned (park.reenter r z ⟨scaled.reverse++before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)) events
            (((((strideCap+1+(eraseCost ([] : List Bool) bits+1))+(Prep.cost C pword fourth+1))+
              ((out.rest.length+1)+(PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length)
                inner.emitted+1+reclaimClock localCells.reverse [])))+1)+ScaleUpdate.cost pword pword+1)) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,rootEq,prior,row,blocks,retained,unfinished⟩ :=
    serial_raw_contracted_next_stride live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  let out := (residualKeep old.v).block
  refine ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,rootEq,prior,row,?_⟩
  intro hres
  obtain ⟨cs,cpos,csWord,retWord,retPair,spare,ceiling,oldRows,stride,parse,power,degree⟩ := unfinished hres
  let ys := denseCoefficientStride p (cs++[1])
  let root := bank ys
  let r := residualSource c.v
  let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
  let park : RepeatPark := ⟨c.m.pad,c.extra,c.m.wire,c.m.flag,c.m.d,c.m.w,
    c.v.keep.row.output,c.v.keep.b,c.v.keep.spare,c.v.z,c.v.tags,root⟩
  have source : r.frame.modulus=⟨[],pword⟩ := by
    change c.v.keep.row.frame.modulus=_
    rw [show c.v.keep.row=bankRow (p := p) kept l i from row]
    exact PublicNonmonicNormalizedLower.liveModulus l (PublicNonmonicPowerIngress.mountedWidth p) p i []
  have value : represented id pword=p :=
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)
  obtain ⟨b₀,bits,fourth,hBits,hFourth,ready,stack,depth,H⟩ :=
    merge_release_from_cutoff live old.m.pad out c root events _ stride retained
      source inner.emitted (initialOrdinaryTagsPositive fs) blocks retWord.1 retPair.forget
  have bitExtent : bits.length ≤ (inner.emitted.flatMap factorFrame).length := by
    have L := retPair.length_le hBits
    simpa only [blocks] using L
  obtain ⟨z,R,V,zs,zd,J⟩ :=
    advance_released live park r b₀ _ ⟨[],[]⟩ ⟨[],[]⟩ pword pword p p source ready value value events _ H
  have src : r=PublicSerialResidual.restartRow (bankRow (p := p) kept l i) (bank (cs++[1])) := by
    simp only [r,residualSource,PublicSerialResidual.restartRow,row,csWord,kept,O]
  have oldFit : PublicEuclidChain.UnitSpareFits p pre.length r.output := by
    rw [src]
    exact restartRow_oldFits (bankRow (p := p) kept l i) (cs++[1]) (by
      simpa only [List.length_append,List.length_singleton] using Nat.add_le_add_right oldRows 1)
  exact ⟨cs,cpos,src,parse,power,degree,spare,ceiling,oldRows,oldFit,z,bits,fourth,hBits,hFourth,bitExtent,R,
    by simpa only [pow_two] using V,zs.trans stack,zd.trans depth,J⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (bank bankRow)
open PublicSerialResidual (ResidualKeep residualKeep residualSource restartRow)
open PublicSerialResidualCross (SerialPark)
open PublicSerialResidualContinue
set_option autoImplicit false
variable {C k : ℕ}

inductive ResumeRepeat (C k : ℕ) (live : Lanes) where
  | prior (s : RepeatAdvance C k live)
  | initializer (reserve : PackedHead) (s : RestartInitializer C k live)

/-- Reentry lends the same returned initializer and recovered reserve
to the existing restart machine. No raw preparation is re-entered. -/
def resumeRepeatTick (live : Lanes) : ResumeRepeat C k live → ResumeRepeat C k live × List Bool
  | .prior (.returned (.front reserve s)) => (.initializer reserve s,[])
  | .prior s => let q := repeatAdvanceTick live s; (.prior q.1,q.2)
  | .initializer reserve s =>
    let q := restartInitializerTick live s
    (.initializer reserve q.1,q.2)

private theorem before_resume_repeat (live : Lanes) {s z : RepeatAdvance C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (repeatAdvanceTick live) s z events t) :
    ChargedSegment (resumeRepeatTick live) (.prior s) (.prior z) events t := by
  let test : RepeatAdvance C k live → Bool := fun x => match x with | .returned (.front ..) => true | _ => false
  have idle (x : RepeatAdvance C k live) (h : test x=true) : repeatAdvanceTick live x=(x,[]) := by
    cases x <;> first | rfl | simp [test] at h
  have go (x : RepeatAdvance C k live) (h : test x=false) :
      resumeRepeatTick live (.prior x)=(.prior (repeatAdvanceTick live x).1,(repeatAdvanceTick live x).2) := by
    cases x with
    | merge _ | advance _ _ _ _ _ => rfl
    | returned a => cases a <;> first | rfl | cases h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (repeatAdvanceTick live) (resumeRepeatTick live) ResumeRepeat.prior idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem on_resume_initializer (live : Lanes) (reserve : PackedHead)
    (s : RestartInitializer C k live) (n : ℕ) :
    execute (resumeRepeatTick live) n (.initializer reserve s) =
      let q := execute (restartInitializerTick live) n s
      (.initializer reserve q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,resumeRepeatTick,ih]

/-- The literal resident entry, after the return gate. This is a
proof-side name for an existing state, not an additional transition. -/
private def RepeatPark.rearmed {live : Lanes} (park : RepeatPark) (r : Row)
    (board : Board k) (out : PackedHead) : ResumeRepeat C k live :=
  let h : ResidualKeep := ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,out,⟨[],[]⟩⟩
  .initializer ⟨[],[]⟩ (.prior (.inl (.inl (.stride park.pad park.extra
    (.stride park.serial park.flag park.d park.w board h (.done r park.root))))))

/-- The measured return gate is charged only by callers that start
before it. -/
private theorem resume_returned_prefix (live : Lanes) {start : RepeatAdvance C k live}
    (reserve : PackedHead) (entry : RestartInitializer C k live) (events : List Bool) (t : ℕ)
    (H : ChargedSegment (repeatAdvanceTick live) start (.returned (.front reserve entry)) events t) :
    ChargedSegment (resumeRepeatTick live) (.prior start) (.initializer reserve entry) events (t+1) := by
  have B : ChargedSegment (resumeRepeatTick live) (.prior (.returned (.front reserve entry)))
      (.initializer reserve entry) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using (before_resume_repeat live H).join B

private theorem resume_rearmed_prefix (live : Lanes) {start : RepeatAdvance C k live}
    (park : RepeatPark) {r : Row} {board : Board k} {out : PackedHead} {events : List Bool} {t : ℕ}
    (H : ChargedSegment (repeatAdvanceTick live) start
      (.returned (park.reenter r board out ⟨[],[]⟩ ⟨[],[]⟩)) events t) :
    ChargedSegment (resumeRepeatTick live) (.prior start) (park.rearmed r board out) events (t+1) :=
  resume_returned_prefix live ⟨[],[]⟩ _ events t H

/-- Compose with the actual current initializer. The first segment may
be the zero-tick segment at an already reached resident entry. -/
private theorem resume_initializer_suffix (live : Lanes) {start : ResumeRepeat C k live}
    (reserve : PackedHead) (s z : RestartInitializer C k live)
    (out ev : List Bool) (t cost : ℕ)
    (H : ChargedSegment (resumeRepeatTick live) start (.initializer reserve s) out t)
    (I : ChargedSegment (restartInitializerTick live) s z ev cost) :
    ChargedSegment (resumeRepeatTick live) start (.initializer reserve z) (out++ev) (t+cost) := by
  obtain ⟨n,hn,N⟩ := I
  have Q : ChargedSegment (resumeRepeatTick live) (.initializer reserve s)
      (.initializer reserve z) ev cost := ⟨n,hn,by rw [on_resume_initializer,N]⟩
  exact H.join Q

/-- Consume the literal returned front, with one measured entry tick
before the same existing restart initializer. -/
theorem resume_returned_initializer (live : Lanes) {start : RepeatAdvance C k live}
    (reserve : PackedHead) (s z : RestartInitializer C k live)
    (out ev : List Bool) (t cost : ℕ)
    (H : ChargedSegment (repeatAdvanceTick live) start (.returned (.front reserve s)) out t)
    (I : ChargedSegment (restartInitializerTick live) s z ev cost) :
    ChargedSegment (resumeRepeatTick live) (.prior start) (.initializer reserve z)
      (out++ev) (t+1+cost) := by
  exact resume_initializer_suffix live reserve s z out ev (t+1) cost
    (resume_returned_prefix live reserve s out t H) I

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (ResidualKeep residualKeep restartRow)
open PublicSerialResidualCross (SerialPark)
open PublicSerialResidualContinue
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The measured regular lead through the reserve release. All wipes
keep the actual previous row or held head as a parameter. -/
def RepeatPark.regularLeadCap (park : RepeatPark) (p oldRows rows degree inlet : ℕ) : ℕ :=
  inlet+((1+PublicSerialResidualCross.regularPositiveCrossCost p park.oldFactor park.cap oldRows rows degree)+
    (settleCoreCap p rows+
      (1+reclaimClock park.spare.past park.spare.rest+reclaimClock park.staleTag.past park.staleTag.rest)))+
    restartReserveCost park.extra

private theorem divisorToEmit_divRows_mono (p records : ℕ) (e : List Bool) {n N : ℕ} (H : n≤N) :
    PublicQuotientFresh.divisorToEmitBudget p records n e≤
      PublicQuotientFresh.divisorToEmitBudget p records N e := by
  let w := PublicQuotientFresh.mountedWidth p
  have div : PublicEuclidMonic.divisorCost p n e≤PublicEuclidMonic.divisorCost p N e := by
    unfold PublicEuclidMonic.divisorCost
    gcongr
  have prep : PublicSquarefreeDivision.prepCost (records*(w+1)) (n*(w+1)) 0 w≤
      PublicSquarefreeDivision.prepCost (records*(w+1)) (N*(w+1)) 0 w := by
    unfold PublicSquarefreeDivision.prepCost PublicRemainderSettle.wipeCost
    gcongr
  have guard : PublicSquarefreeDivision.guardBudget w ((n-1)*(w+1))≤
      PublicSquarefreeDivision.guardBudget w ((N-1)*(w+1)) :=
    Nat.add_le_add_right (PublicEuclidChain.rotation_mono _ _ _
      (Nat.mul_le_mul_right _ (show n-1≤N-1 by omega))) 1
  unfold PublicQuotientFresh.divisorToEmitBudget
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add_right div 1)
    (Nat.add_le_add_right (Nat.add_le_add prep guard) _)

/-- The rearmed regular branch reaches the actual next initializer
without remounting. The reserve, right fence and resident
board move to the returned emission unchanged. -/
theorem rearmed_regular_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (park : RepeatPark) (r : Row) (z : Board k) (out : PackedHead)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (e : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old)) (root : park.root=bank ys)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩) (power : ResultReissue.exponentFold e 0=p-2)
    (positive : 0 < (ofDense ys).derivative.natDegree) (S : (ZMod p)[X]) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys))
    (raised : S=ofDense ys^p) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (park.rearmed r z out) events t) :
    let fs := ys.dropLast
    let R := rootPorts O (bank (fs++[1]))
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let held : Park k := (⟨park.serial,park.flag,park.d,park.w,z⟩,park.original,out)
    ys=fs++[1] ∧ F=Polynomial.contract p S ∧
    ∃ (stop : PublicEuclidChain.Stop) (cross settle : ℕ),
      let leadCost := t+((1+cross)+settle)+restartReserveCost park.extra
      let leadCap := park.regularLeadCap p old.length ys.length (ofDense ys).derivative.natDegree t
      (let owned : PublicSerialResidualCross.Held := ⟨park.original,park.spare,park.staleTag,out,⟨[],[]⟩⟩
       ∃ core : ℕ, settle=core+reclaimBudget owned ∧ core≤settleCoreCap p ys.length ∧
         ∀ N, PublicEuclidChain.UnitSpareFits p N park.spare →
           settle≤core+(1+(2*((N+1)*(PublicEuclidChain.mountedWidth p+1))+3)+
             reclaimClock owned.tags.past owned.tags.rest)) ∧
      (cross=PublicSerialResidualCross.regularPositiveCrossCost p park.oldFactor park.cap old.length ys.length
          (ofDense ys).derivative.natDegree ∧
        (PublicEuclidChain.UnitCapFits p park.cap →
          cross=PublicSerialResidualCross.regularPositiveCrossCostWithCap p park.oldFactor
            (2*PublicEuclidChain.mountedWidth p+3) old.length ys.length (ofDense ys).derivative.natDegree) ∧
        r.output.past=[] ∧ r.output.rest.length=old.length*(PublicEuclidChain.mountedWidth p+1) ∧
        (∀ N, old.length≤N+1 → PublicEuclidChain.UnitCapFits p park.cap →
          cross≤PublicSerialResidualCross.regularPositiveCrossCostWithCap p park.oldFactor
            (2*PublicEuclidChain.mountedWidth p+3) (N+1) ys.length (ofDense ys).derivative.natDegree)) ∧
      ((∃ (gs cs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool),
        ChargedSegment (resumeRepeatTick live) start
          (.initializer ⟨[],[]⟩ (.quotient park.pad held (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs)))))
          (events++ev) (leadCost+PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
        (PublicQuotientComplete.saved R gs q).row.output=bank (fs++[1]) ∧
        CanonicalDense cs ∧ gs≠[] ∧ ofDense (gs++[1])=init.c ∧ ofDense cs=init.w ∧
        leadCost+PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e≤
          leadCap+PublicQuotientFresh.divisorToEmitBudget p ys.length ((ofDense ys).derivative.natDegree+1) e) ∨
      (∃ (l' : Layout) (i' : ℕ) (b : WordHead),
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        ChargedSegment (resumeRepeatTick live) start
          (.initializer ⟨[],[]⟩ (.quotient park.pad held
            (.emit (.unit (PublicQuotientUnit.unitSaved R l' i' fs b) ⟨[],[]⟩))))
          events (leadCost+(PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)) ∧
        init.c=1 ∧ init.w=F ∧
        leadCost+(PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)≤
          leadCap+(PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1))) := by
  intro fs R F init held
  let v : SerialPark k := ⟨park.serial,park.flag,park.d,park.w,z⟩
  let h : ResidualKeep := ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,out,⟨[],[]⟩⟩
  obtain ⟨split,field,stop,cross,settle,bill,crossExact,emitted⟩ := initializer_at_regular_stride (C := C) live
    park.pad park.extra v h r park.root O l i old ys e row root auth power rfl positive S hm read raised
  let owned : PublicSerialResidualCross.Held := ⟨park.original,park.spare,park.staleTag,out,⟨[],[]⟩⟩
  have metered : ∃ core : ℕ, settle=core+reclaimBudget owned ∧ core≤settleCoreCap p ys.length := bill
  obtain ⟨core,cost,coreFit⟩ := metered
  have leadFit : t+((1+cross)+settle)+restartReserveCost park.extra≤
      park.regularLeadCap p old.length ys.length (ofDense ys).derivative.natDegree t := by
    rw [crossExact,cost]
    unfold RepeatPark.regularLeadCap reclaimBudget
    dsimp only [owned,h]
    omega
  have crossCap (fit : PublicEuclidChain.UnitCapFits p park.cap) :
      cross=PublicSerialResidualCross.regularPositiveCrossCostWithCap p park.oldFactor
        (2*PublicEuclidChain.mountedWidth p+3) old.length ys.length (ofDense ys).derivative.natDegree :=
    crossExact.trans (PublicSerialResidualCross.regularPositiveCrossCost_capWidth
      p park.oldFactor park.cap old.length ys.length (ofDense ys).derivative.natDegree fit.1 fit.2)
  have past : r.output.past=[] := by simp only [row,restartRow,bank]
  have cells : r.output.rest.length=old.length*(PublicEuclidChain.mountedWidth p+1) := by
    rw [row]
    exact PublicRemainderFinite.paddedSpan old
  refine ⟨split,field,stop,cross,settle,⟨core,cost,coreFit,?_⟩,⟨crossExact,crossCap,past,cells,?_⟩,?_⟩
  · intro N fit
    rw [cost]
    exact Nat.add_le_add_left (reclaimBudget_spare_le owned fit) core
  · intro N oldRows fit
    rw [crossCap fit]
    have extent := Nat.mul_le_mul_right (PublicNonmonicPowerIngress.mountedWidth p+1) oldRows
    unfold PublicSerialResidualCross.regularPositiveCrossCostWithCap PublicRemainderSettle.wipeCost
    dsimp only
    omega
  · rcases emitted with ⟨gs,cs,q,ev,H,output,can,nonempty,G,W⟩ | ⟨l',i',b,H,G,W⟩
    · have T := resume_initializer_suffix live ⟨[],[]⟩ _ _ events ev t _ run H
      have dvd : init.c ∣ F.derivative := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have same : ofDense ys=F := congrArg ofDense split
      have nz : F.derivative≠0 := by
        intro zero
        rw [same,zero,natDegree_zero] at positive
        exact (Nat.not_lt_zero 0) positive
      have dG : init.c.natDegree=gs.length := by
        rw [← G,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)]
        simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
      have gFit : gs.length+1≤(ofDense ys).derivative.natDegree+1 := by
        rw [← dG,same]
        exact Nat.add_le_add_right (Polynomial.natDegree_le_of_dvd dvd nz) 1
      have rows : fs.length+1=ys.length := by
        simpa only [List.length_append,List.length_singleton] using (congrArg List.length split).symm
      refine Or.inl ⟨gs,cs,q,ev,by simpa only [Nat.add_assoc] using T,output,can,nonempty,G,W,?_⟩
      rw [rows]
      exact Nat.add_le_add leadFit (divisorToEmit_divRows_mono p ys.length e gFit)
    · have T := resume_initializer_suffix live ⟨[],[]⟩ _ _ events [] t _ run H
      obtain ⟨clock,fit,trace⟩ := T
      refine Or.inr ⟨l',i',b,⟨clock,?_,?_⟩,G,W,Nat.add_le_add_right leadFit _⟩
      · simpa only [Nat.add_assoc,fs] using! fit
      · simpa only [List.append_nil,fs,R,held,v,h] using! trace

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicSerialResidualContinue
open PublicSerialResidualCross (SerialPark)
open PublicQuotientComplete (Ports)
open PublicSquarefreeBlockCodec
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The nonloaned fields of the actual unit emit. The coefficient source,
modulus, guide, count, quotient lane and arithmetic board are separate. -/
structure RepeatUnitPark where
  pad : Bool
  wire : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  original : PackedHead
  reserve : PackedHead
  row : PublicSerialIngress.PureOnceBlockRowHold
  contracted : PackedHead
  gcd : PackedHead
  inverse : WordHead
  spareTarget : PackedHead
  spareDivisor : PackedHead

private def repeatUnitPark (pad : Bool) (v : SerialPark k) (original reserve : PackedHead)
    (r : PublicQuotientTerminal.Saved) : RepeatUnitPark :=
  ⟨pad,v.wire,v.flag,v.d,v.w,original,reserve,
    ⟨r.row.frame.roles,r.row.frame.tapes,r.row.frame.multiplier,r.row.frame.here,
      r.row.master,r.row.input,r.row.fixed⟩,
    r.row.output,r.g,r.b,r.work.target,r.work.divisor⟩

structure RepeatUnitSource where
  coefficients : PackedHead
  modulus : WordHead
  guide : List Cell

private def repeatUnitSource (r : PublicQuotientTerminal.Saved) : RepeatUnitSource :=
  ⟨r.x,r.row.frame.modulus,r.row.frame.left⟩

inductive RepeatUnitSeed where
  | bit | delimiter | backDelimiter | backBit

inductive RepeatUnit (C k : ℕ) (live : Lanes) where
  | prior (s : ContractedOrdinary C k live)
  | seed (park : RepeatUnitPark) (loan : RepeatUnitSource) (board : Board k)
      (out : PackedHead) (count : WordHead) (phase : RepeatUnitSeed) (q : PackedHead)
  | tag (park : RepeatUnitPark) (loan : RepeatUnitSource) (s : PackedRecordRelay.State (Context k))
  | body (park : RepeatUnitPark) (board : Board k) (s : MountedPrimeBlock.State)

private def unitTagDone (s : PackedRecordRelay.State (Context k)) : Bool :=
  match s.mode,s.source.rest with
  | .width false,[] => true
  | _,_ => false

/-- In a repeated unit branch the old initializer has already retired q.
Write just a tag one on that head, restore its left fence, and use the
resident scale port. The old global output never leaves its right fence. -/
def repeatUnitTick (live : Lanes) : RepeatUnit C k live → RepeatUnit C k live × List Bool
  | .prior (.front reserve (.quotient pad (v,original,out) (.emit (.unit r q)))) =>
    (.seed (repeatUnitPark pad v original reserve r) (repeatUnitSource r) v.z out
      r.work.coefficient .bit q,[])
  | .prior s => let a := contractedOrdinaryTick live s; (.prior a.1,a.2)
  | st@(.seed park loan board out count ph q) =>
    match ph,q with
    | .bit,⟨ps,[]⟩ => (.seed park loan board out count .delimiter ⟨.data true::ps,[]⟩,[])
    | .delimiter,⟨ps,[]⟩ => (.seed park loan board out count .backDelimiter ⟨.sep::ps,[]⟩,[])
    | .backDelimiter,⟨a::as,rs⟩ => (.seed park loan board out count .backBit ⟨as,a::rs⟩,[])
    | .backBit,⟨a::as,rs⟩ => (.tag park loan ⟨.tag,⟨.load none,board⟩,⟨as,a::rs⟩,out,count⟩,[])
    | _,_ => (st,[])
  | .tag park loan s =>
    if unitTagDone s then
      (.body park s.held.board (.count (loan.modulus.rest.head? == some false)
        loan.modulus loan.guide s.source s.out ⟨.scan,loan.coefficients,s.count⟩),[])
    else let a := PackedRecordRelay.tick tagTick s; (.tag park loan a.1,a.2)
  | .body park board s =>
    let a := MountedPrimeBlock.tick s
    (.body park board a.1,a.2)

private theorem unit_tag_bad (a : PackedRecordRelay.State (Context k)) (h : unitTagDone a=true) :
    (PackedRecordRelay.tick tagTick a).1={a with mode := .bad} := by
  rcases a with ⟨mode,held,⟨past,rest⟩,out,count⟩
  cases mode <;> try cases h
  rename_i nonzero
  cases nonzero <;> cases rest <;> first | rfl | cases h

private theorem unit_tag_idle_bad (a : PackedRecordRelay.State (Context k)) (n : ℕ) :
    execute (PackedRecordRelay.tick tagTick) n {a with mode := .bad} =
      ({a with mode := .bad},[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2]
    change execute (PackedRecordRelay.tick tagTick) n {a with mode := .bad} = _
    exact ih

/-- The legacy tag receipt ends before trying to read a count from the
spent q. On this fence the raw relay would fail, not idle, so a successful
legacy receipt cannot have taken a further step there. -/
private theorem unit_tag_prefix (live : Lanes) (park : RepeatUnitPark) (loan : RepeatUnitSource)
    (a z : PackedRecordRelay.State (Context k)) (n : ℕ) (D : unitTagDone z=true)
    (H : execute (PackedRecordRelay.tick tagTick) n a=(z,[])) :
    execute (repeatUnitTick (C := C) live) n (.tag park loan a)=(.tag park loan z,[]) := by
  induction n generalizing a with
  | zero =>
    have E : (a,([] : List Bool))=(z,[]) := H
    cases (Prod.mk.inj E).1
    rfl
  | succ n ih =>
    change execute (PackedRecordRelay.tick tagTick) n (PackedRecordRelay.tick tagTick a).1=(z,[]) at H
    cases P : unitTagDone a with
    | true =>
      rw [unit_tag_bad a P,unit_tag_idle_bad] at H
      have E : false=unitTagDone z := congrArg (fun x : PackedRecordRelay.State (Context k) × List Bool => unitTagDone x.1) H
      simp only [D,Bool.false_eq_true] at E
    | false =>
      have A : repeatUnitTick (C := C) live (.tag park loan a)=
          (.tag park loan (PackedRecordRelay.tick tagTick a).1,[]) := by
        simp only [repeatUnitTick,P,Bool.false_eq_true,ite_false]
        rfl
      rw [execute.eq_2,A]
      change execute (repeatUnitTick (C := C) live) n
        (.tag park loan (PackedRecordRelay.tick tagTick a).1)=(.tag park loan z,[])
      exact ih _ H

private theorem unit_body_lift (live : Lanes) (park : RepeatUnitPark) (b : Board k)
    (x : MountedPrimeBlock.State) (n : ℕ) :
    execute (repeatUnitTick (C := C) live) n (.body park b x)=
      let q := execute MountedPrimeBlock.tick n x
      (.body park b q.1,q.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,repeatUnitTick,ih]

/-- Shared unit outlet after its issuing switch. The caller owns a real blank
tag head and count, the original dense source, and the same output fence. -/
private theorem repeat_unit_from_seed {p : ℕ} [Fact p.Prime] (live : Lanes)
    (park : RepeatUnitPark) (loan : RepeatUnitSource) (board : Board k) (before : List PackedCell)
    (cs : List (ZMod p)) (can : CanonicalDense cs) (source : loan.coefficients=PublicQuotientComplete.bank cs)
    (low : (loan.modulus.rest.head? == some false)=decide (p=2))
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready board sword) :
    let ws := words cs
    ∃ z, Ready z sword ∧ z.stack=board.stack ∧ z.depth=board.depth ∧
      ChargedSegment (repeatUnitTick (C := C) live)
        (.seed park loan board ⟨before,[]⟩ ⟨[],[]⟩ .bit ⟨[],[]⟩)
        (.body park z (.write (decide (p=2)) loan.modulus loan.guide
          ⟨.done,loan.coefficients,⟨(natFrame 1).reverse,[]⟩,⟨[],[]⟩,
            ⟨(factorFrame (ofDense cs,s)).reverse++before,[]⟩⟩)) []
        ((4+tagCost s 1 sword.length+1)+
          ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws)) := by
  intro ws
  let a : PackedRecordRelay.State (Context k) :=
    ⟨.tag,⟨.load none,board⟩,⟨[],natFrame 1⟩,⟨before,[]⟩,⟨[],[]⟩⟩
  have A : ChargedSegment (repeatUnitTick (C := C) live)
      (.seed park loan board ⟨before,[]⟩ ⟨[],[]⟩ .bit ⟨[],[]⟩)
      (.tag park loan a) [] 4 := ⟨4,by decide,rfl⟩
  obtain ⟨z,R,stack,depth,T⟩ := tag_exact board s 1 sword spos Nat.one_pos value ready
    [] [] before ⟨[],[]⟩
  simp only [Nat.mul_one,List.append_nil] at T
  let q : PackedHead := ⟨(natFrame 1).reverse,[]⟩
  let out : PackedHead := ⟨(natFrame s).reverse++before,[]⟩
  let d : PackedRecordRelay.State (Context k) :=
    ⟨.width false,⟨.load none,z⟩,q,out,⟨[],[]⟩⟩
  have B : ChargedSegment (repeatUnitTick (C := C) live) (.tag park loan a)
      (.tag park loan d) [] (tagCost s 1 sword.length) := by
    obtain ⟨n,hn,N⟩ := T
    exact ⟨n,hn,unit_tag_prefix live park loan a d n rfl N⟩
  let f := MountedPrimeBlock.State.count (decide (p=2)) loan.modulus loan.guide
    q out ⟨.scan,loan.coefficients,⟨[],[]⟩⟩
  have E : ChargedSegment (repeatUnitTick (C := C) live) (.tag park loan d)
      (.body park z f) [] 1 := ⟨1,by decide,by
        simp only [execute.eq_2,repeatUnitTick,d,unitTagDone,execute.eq_1]
        change (RepeatUnit.body park z (.count (loan.modulus.rest.head? == some false)
          loan.modulus loan.guide q out ⟨.scan,loan.coefficients,⟨[],[]⟩⟩),[]) = _
        rw [low]⟩
  have V := MountedPrimeBlock.mounted_from_count s cs can
    loan.modulus loan.guide q before
  let stop := MountedPrimeBlock.State.write (decide (p=2)) loan.modulus loan.guide
    ⟨.done,loan.coefficients,q,⟨[],[]⟩,⟨(factorFrame (ofDense cs,s)).reverse++before,[]⟩⟩
  have W : ChargedSegment (repeatUnitTick (C := C) live) (.body park z f) (.body park z stop)
      [] ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws) := by
    obtain ⟨n,hn,N⟩ := V
    have X : execute MountedPrimeBlock.tick n f=(stop,[]) := by simpa only [f,stop,source,q,out] using N
    exact ⟨n,hn,by rw [unit_body_lift,X]⟩
  exact ⟨z,R,stack,depth,by
    simpa only [List.append_nil,stop,q] using (((A.join B).join E).join W)⟩

/-- At the actual idle unit initializer emission, append the single
squarefree root block with the current resident scale, not just p.
Only the tag uses the retired quotient head; the existing counter and
width writer take the original factor source and original modulus. -/
theorem mounted_repeat_unit {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (v : SerialPark k) (original reserve : PackedHead) (before : List PackedCell)
    (O : Ports) (l : Layout) (i : ℕ) (fs : List (ZMod p)) (b : WordHead)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready v.z sword) :
    let r := PublicQuotientUnit.unitSaved O l i fs b
    let ws := words (fs++[1])
    ∃ z, Ready z sword ∧ z.stack=v.z.stack ∧ z.depth=v.z.depth ∧
      ChargedSegment (repeatUnitTick (C := C) live)
        (.prior (.front reserve (.quotient pad (v,original,⟨before,[]⟩) (.emit (.unit r ⟨[],[]⟩)))))
        (.body (repeatUnitPark pad v original reserve r) z
          (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left
            ⟨.done,r.x,⟨(natFrame 1).reverse,[]⟩,r.work.coefficient,
              ⟨(factorFrame (ofDense (fs++[1]),s)).reverse++before,[]⟩⟩)) []
        ((5+tagCost s 1 sword.length+1)+
          ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws)) := by
  intro r ws
  let park := repeatUnitPark pad v original reserve r
  let loan := repeatUnitSource r
  have A : ChargedSegment (repeatUnitTick (C := C) live)
      (.prior (.front reserve (.quotient pad (v,original,⟨before,[]⟩) (.emit (.unit r ⟨[],[]⟩)))))
      (.seed park loan v.z ⟨before,[]⟩ ⟨[],[]⟩ .bit ⟨[],[]⟩) [] 1 := ⟨1,by decide,rfl⟩
  have can := PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero
  have low : (loan.modulus.rest.head? == some false)=decide (p=2) :=
    PublicSerialIngress.squarefreeKeepPad_bankRow (p := p) O l i
  obtain ⟨z,R,stack,depth,B⟩ :=
    repeat_unit_from_seed (C := C) live park loan v.z before (fs++[1]) can rfl low s sword spos value ready
  exact ⟨z,R,stack,depth,by
    simpa only [List.append_nil,show 5=1+4 by decide,Nat.add_assoc] using! A.join B⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicSerialResidualCross (SerialPark)
open PublicSerialResidual (residualSource)
open PublicSerialResidualContinue
open PublicQuotientComplete (Ports)
open PublicSquarefreeBlockCodec
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

inductive ResumeUnit (C k : ℕ) (live : Lanes) where
  | prior (s : ResumeRepeat C k live)
  | unit (s : RepeatUnit C k live)
  | ordinary (s : ContractedOrdinary C k live)
  | advance (s : RepeatAdvance C k live)
  | terminalClear (park : OddPark) (r : Row) (b : Board k)
      (src out : PackedHead) (count : WordHead) (phase : FlatBaseWipeLanePhase)
  | merged (park : OddPark) (r : Row) (s : PackedRecordRelay.State (Context k))

/-- The singleton lends the real restarted row's output, not a quotient.
Only the released reserve, count and global output leave their old roles. -/
private def repeatSingletonPark (pad : Bool) (v : SerialPark k) (extra : PackedHead)
    (r : Row) (g : PackedHead) (h : PublicSerialResidual.ResidualKeep) : RepeatUnitPark :=
  ⟨pad,v.wire,v.flag,v.d,v.w,h.original,extra,
    ⟨r.frame.roles,r.frame.tapes,r.frame.multiplier,r.frame.here,r.master,r.input,r.fixed⟩,
    h.w,g,h.b,h.spare,h.tags⟩

private def repeatSingletonSource (r : Row) : RepeatUnitSource :=
  ⟨r.output,r.frame.modulus,r.frame.left⟩

private def resumeUnitInlet {live : Lanes} :
    ResumeRepeat C k live → Option (ResumeUnit C k live)
  | .initializer reserve s@(.quotient _ _ (.emit (.unit _ _))) => some (.unit (.prior (.front reserve s)))
  | .initializer reserve s@(.quotient _ _ (.emit (.ready _ _))) => some (.ordinary (.front reserve s))
  | .initializer reserve (.prior (.inl (.inr ((pad,extra),.singleton v r g h)))) =>
    some (.unit (.seed (repeatSingletonPark pad v extra r g h) (repeatSingletonSource r)
      v.z h.block h.count .bit reserve))
  | .initializer reserve s@(.prior (.inl (.inr ((_,_),
      .prior (.prior (.prior (.guard _ _ _ _ _ _ _ (.ready true _)))))))) =>
    some (.advance (.merge (.prior false (.front reserve s))))
  | _ => none

private def resumeOrdinaryInlet {live : Lanes} :
    ContractedOrdinary C k live → Option (ResumeUnit C k live)
  | s@(.ordinary _ _ (.stride _ _ (.stride _ _ _ _ _ _ (.done _ _)))) =>
    some (.advance (.merge (.prior false s)))
  | .ordinary pad out@⟨_,[]⟩ (.innerComplete c) =>
    some (.merged (parkOdd pad c) c.v.keep.row ⟨.between,⟨.load none,c.m.z⟩,c.v.block,out,c.v.count⟩)
  | .ordinary pad out@⟨_,[]⟩ (.residual c (.done .singleton)) =>
    match c.exit with
    | .done => some (.terminalClear (parkOdd pad c) c.v.keep.row c.m.z c.v.block out c.v.count .gather)
    | _ => none
  | _ => none

/-- Dispatch the actual idle reply on the same board. The unit
writer reads the resident scale; the nonunit owner keeps local tags. -/
def resumeUnitTick (live : Lanes) : ResumeUnit C k live → ResumeUnit C k live × List Bool
  | .prior s =>
    match resumeUnitInlet s with
    | some q => (q,[])
    | none => let q := resumeRepeatTick live s; (.prior q.1,q.2)
  | .unit s => let q := repeatUnitTick live s; (.unit q.1,q.2)
  | .advance (.returned (.front reserve s)) => (.prior (.initializer reserve s),[])
  | .advance s => let q := repeatAdvanceTick live s; (.advance q.1,q.2)
  | .ordinary s =>
    match resumeOrdinaryInlet s with
    | some q => (q,[])
    | none => let q := contractedOrdinaryTick live s; (.ordinary q.1,q.2)
  | .terminalClear park row b src out count .ready =>
    (.merged park row ⟨.between,⟨.load none,b⟩,src,out,count⟩,[])
  | .terminalClear park row b src out count ph =>
    let q := flatBaseWipeLaneTick ⟨ph,b.bank (wire 0)⟩
    (.terminalClear park row (setRepeatTag b q.1.pair) src out count q.1.phase,q.2)
  | .merged park row a => let q := PackedRecordRelay.tick tagTick a; (.merged park row q.1,q.2)

private theorem before_resume_unit (live : Lanes) {s z : ResumeRepeat C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (resumeRepeatTick live) s z events t) :
    ChargedSegment (resumeUnitTick live) (.prior s) (.prior z) events t := by
  let test (a : ResumeRepeat C k live) := (resumeUnitInlet a).isSome
  have idle (a : ResumeRepeat C k live) (h : test a=true) : resumeRepeatTick live a=(a,[]) := by
    unfold test resumeUnitInlet at h
    split at h <;> first | rfl | cases h
  have go (a : ResumeRepeat C k live) (h : test a=false) :
      resumeUnitTick live (.prior a)=(.prior (resumeRepeatTick live a).1,(resumeRepeatTick live a).2) := by
    cases E : resumeUnitInlet a with
    | none => simp only [resumeUnitTick,E]
    | some _ => simp [test,E] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test (resumeRepeatTick live)
    (resumeUnitTick live) ResumeUnit.prior idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem on_resume_unit (live : Lanes) (s : RepeatUnit C k live) (n : ℕ) :
    execute (resumeUnitTick live) n (.unit s) =
      let q := execute (repeatUnitTick live) n s
      (.unit q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,resumeUnitTick,ih]

private theorem resumedExhaustedIdle (live : Lanes) (c : PublicSerialThirdContinue.Carry k)
    (exit : c.exit=.done) :
    PublicSerialThirdContinue.tick (C := C) live (.residual c (.done .singleton)) =
      (.residual c (.done .singleton),[]) := by
  rcases c with ⟨m,extra,v,e⟩
  cases e <;> first | rfl | cases exit

private theorem on_resume_ordinary (live : Lanes) {s z : ContractedOrdinary C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (contractedOrdinaryTick live) s z events t) :
    ChargedSegment (resumeUnitTick live) (.ordinary s) (.ordinary z) events t := by
  let test (x : ContractedOrdinary C k live) := (resumeOrdinaryInlet x).isSome
  have idle (x : ContractedOrdinary C k live) (h : test x=true) :
      contractedOrdinaryTick live x=(x,[]) := by
    unfold test resumeOrdinaryInlet at h
    split at h
    · rfl
    · rfl
    · split at h
      · simp only [contractedOrdinaryTick,resumedExhaustedIdle live _ (by assumption)]
      · cases h
    · cases h
  have go (x : ContractedOrdinary C k live) (h : test x=false) :
      resumeUnitTick live (.ordinary x) =
        (.ordinary (contractedOrdinaryTick live x).1,(contractedOrdinaryTick live x).2) := by
    cases E : resumeOrdinaryInlet x with
    | none => simp only [resumeUnitTick,E]
    | some _ => simp [test,E] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (contractedOrdinaryTick live) (resumeUnitTick live) ResumeUnit.ordinary idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem before_resumed_advance (live : Lanes) {s z : RepeatAdvance C k live}
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (repeatAdvanceTick live) s z events t) :
    ChargedSegment (resumeUnitTick live) (.advance s) (.advance z) events t := by
  let test : RepeatAdvance C k live → Bool := fun x => match x with | .returned (.front ..) => true | _ => false
  have idle (x : RepeatAdvance C k live) (h : test x=true) : repeatAdvanceTick live x=(x,[]) := by
    cases x <;> first | rfl | simp [test] at h
  have go (x : RepeatAdvance C k live) (h : test x=false) :
      resumeUnitTick live (.advance x)=(.advance (repeatAdvanceTick live x).1,(repeatAdvanceTick live x).2) := by
    cases x with
    | merge _ | advance _ _ _ _ _ => rfl
    | returned a => cases a <;> first | rfl | cases h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (repeatAdvanceTick live) (resumeUnitTick live) ResumeUnit.advance idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

/-- After an actual nonterminal stride, the same controller splices its
resident merge and scale update. A single gate lends the recovered reserve
to the next live initializer without repeating the raw or ordinary prefix. -/
theorem resumed_advance_on_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeUnit C k live} (pad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (root : PackedHead)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick live) start
      (.ordinary (RepeatPark.nestedStride pad out c root)) events t)
    (s : ℕ) (sword pword : List Bool) (spos : 0<s)
    (sValue : represented id sword=s) (pValue : represented id pword=p)
    (modulus : (residualSource c.v).frame.modulus=⟨[],pword⟩)
    (resident : ReadyOutsideTag c.m.z sword)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩) (count : c.v.count=⟨[],[]⟩)
    (retired : PublicSerialThirdContinue.RetiredPairMeasured c) :
    let park := RepeatPark.ofCarry c root
    let row := residualSource c.v
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    let fence : PackedHead := ⟨scaled.reverse++out.rest.reverse++out.past,[]⟩
    let word := flatBaseMixedProduct sword pword
    ∃ (z : Board k) (bits : List Bool), bits.length ≤ localCells.length ∧
      Ready z word ∧ represented id word=s*p ∧
      ChargedSegment (resumeUnitTick live) start
        (.prior (.initializer ⟨[],[]⟩ (.prior (.inl (.inl
          (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
            ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,fence,⟨[],[]⟩⟩
            (.done row park.root)))))))) events
        (((((t+1)+(0+1+(eraseCost ([] : List Bool) bits+1))+
          ((out.rest.length+1)+
            (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs+1+
              reclaimClock localCells.reverse [])))+1)+ScaleUpdate.cost sword pword+1)+1) := by
  intro park row localCells scaled fence word
  let prev := RepeatPark.nestedStride (C := C) (live := live) pad out c root
  have enter : ChargedSegment (resumeUnitTick live) (.ordinary prev)
      (.advance (.merge (.prior false prev))) [] 1 := ⟨1,by decide,rfl⟩
  have idle : ChargedSegment (contractedOrdinaryTick live) prev prev [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨b,bits,_,extent,r,_,_,release⟩ := merge_release_at_stride live pad out c root [] 0 idle
    s sword spos sValue resident rs tags localWord count retired
  obtain ⟨z,R,V,_,_,advance⟩ := advance_released live park row b
    ⟨scaled.reverse++(out.rest.reverse++out.past),[]⟩ ⟨[],[]⟩ ⟨[],[]⟩
    sword pword s p modulus r sValue pValue [] _ release
  have advance' := before_resumed_advance live advance
  let tail : RestartInitializer C k live := .prior (.inl (.inl
    (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
      ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,fence,⟨[],[]⟩⟩
      (.done row park.root)))))
  have leave : ChargedSegment (resumeUnitTick live)
      (.advance (.returned (.front ⟨[],[]⟩ tail))) (.prior (.initializer ⟨[],[]⟩ tail))
      [] 1 := ⟨1,by decide,rfl⟩
  refine ⟨z,bits,extent,R,V,?_⟩
  have joined := ((run.join enter).join advance').join (show
    ChargedSegment (resumeUnitTick live)
      (.advance (.returned (park.reenter row z ⟨scaled.reverse++(out.rest.reverse++out.past),[]⟩
        ⟨[],[]⟩ ⟨[],[]⟩))) (.prior (.initializer ⟨[],[]⟩ tail)) [] 1 from
      by simpa only [tail,RepeatPark.reenter,fence,List.append_assoc] using leave)
  simpa only [List.append_nil,tail,Nat.add_assoc] using joined

/-- Only the measured resident merge, local release and scale update
after the already reached stride. The right fence pays one admission
tick. Coefficient frames use their own packed width, independently of
the represented scale word; no exponent or canonical padding is assumed. -/
theorem resumed_advance_on_stride_bounded {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeUnit C k live} (pad : Bool) (out : PackedHead)
    (atFence : out.rest=[]) (c : PublicSerialThirdContinue.Carry k) (root : PackedHead)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick live) start
      (.ordinary (RepeatPark.nestedStride pad out c root)) events t)
    (s : ℕ) (sword pword : List Bool) (spos : 0<s)
    (sValue : represented id sword=s) (pValue : represented id pword=p)
    (modulus : (residualSource c.v).frame.modulus=⟨[],pword⟩)
    (resident : ReadyOutsideTag c.m.z sword)
    (rs : List ((ZMod p)[X]×ℕ)) (records : ∀ a∈rs,0<a.1.natDegree ∧ 0<a.2)
    (g : ℕ) (massLe : PostMergeBudget.mass rs≤g)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩) (count : c.v.count=⟨[],[]⟩)
    (retired : PublicSerialThirdContinue.RetiredPairMeasured c) :
    let park := RepeatPark.ofCarry c root
    let row := residualSource c.v
    let Q := width p+1
    let S := sword.length
    let u := PostMergeBudget.mass rs
    let scaled := (rs.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    let fence : PackedHead := ⟨scaled.reverse++out.past,[]⟩
    let word := flatBaseMixedProduct sword pword
    ∃ z, Ready z word ∧ represented id word=s*p ∧
      ChargedSegment (resumeUnitTick live) start
        (.prior (.initializer ⟨[],[]⟩ (.prior (.inl (.inl
          (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
            ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,fence,⟨[],[]⟩⟩
            (.done row park.root)))))))) events
        (t+12+u*(7*S^2+37*S+69+8*Q+6*(width (g+1)+1))+(ScaleUpdate.cost sword pword+2)) := by
  intro park row Q S u scaled fence word
  obtain ⟨z,bits,extent,R,V,n,hn,N⟩ := resumed_advance_on_stride live pad out c root events t run
    s sword pword spos sValue pValue modulus resident rs (fun a ha => (records a ha).2)
    localWord count retired
  refine ⟨z,R,V,n,hn.trans ?_,?_⟩
  · have fit : s<2^S := by
      simpa only [S,sValue] using represented_lt id sword
    let localLen := (rs.flatMap factorFrame).length
    let ap := PackedRecordRelay.appendCost (fun m => 1+tagCost s m S) rs
    let W := width (g+1)+1
    have A : ap ≤ 1+u*(7*S^2+37*S+54+2*Q+6*W) :=
      PostMergeBudget.append_cap Q S s g rfl spos fit rs records massLe
    have B : localLen ≤ (2*Q+5)*u :=
      (PostMergeBudget.old_length Q rfl rs records).trans_eq (by dsimp only [u]; ring)
    have E : 2*bits.length+localLen ≤ u*(6*Q+15) := calc
      _ ≤ 3*localLen := by change bits.length ≤ localLen at extent; omega
      _ ≤ 3*((2*Q+5)*u) := Nat.mul_le_mul_left 3 B
      _ = _ := by ring
    simp only [atFence,List.length_nil,List.length_reverse,eraseCost,reclaimClock]
    change (((((t+1)+(0+1+(0+2*bits.length+2+1))+
      ((0+1)+(ap+1+((0+1)+(0+localLen+1)+1))))+1)+ScaleUpdate.cost sword pword+1)+1) ≤ _
    have U : u*(7*S^2+37*S+54+2*Q+6*W)+u*(6*Q+15) =
        u*(7*S^2+37*S+69+8*Q+6*(width (g+1)+1)) := by dsimp only [W]; ring
    omega
  · simpa only [atFence,List.reverse_nil,List.append_nil,fence] using N

private theorem on_resumed_merge (live : Lanes) (park : OddPark) (r : Row)
    (a : PackedRecordRelay.State (Context k)) (n : ℕ) :
    execute (resumeUnitTick (C := C) live) n (.merged park r a) =
      let q := execute (PackedRecordRelay.tick tagTick) n a
      (.merged park r q.1,q.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,resumeUnitTick,ih]

/-- At the literal completed ordinary reply the right fence is already
current. The resident tag multiplier appends, without replay or remount. -/
theorem finish_resumed_ordinary {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeUnit C k live} (pad : Bool) (before : List PackedCell)
    (c : PublicSerialThirdContinue.Carry k) (s : ℕ) (sword : List Bool)
    (spos : 0<s) (value : represented id sword=s)
    (ready : ReadyOutsideTag c.m.z sword) (blank : PublicHigherCutoffScale.TagPairBlank c.m.z)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩) (count : c.v.count=⟨[],[]⟩)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick live) start
      (.ordinary (.ordinary pad ⟨before,[]⟩ (.innerComplete c))) events t) :
    let source := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    ∃ z, Ready z sword ∧
      ChargedSegment (resumeUnitTick live) start
        (.merged (parkOdd pad c) c.v.keep.row
          ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩)
        events ((t+1)+PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs) := by
  intro source scaled
  have R : Ready c.m.z sword := ⟨ready.scale,blank,ready.product,ready.scratch⟩
  let park := parkOdd pad c
  let row := c.v.keep.row
  have B : ChargedSegment (resumeUnitTick (C := C) live)
      (.ordinary (.ordinary pad ⟨before,[]⟩ (.innerComplete c)))
      (.merged park row ⟨.between,⟨.load none,c.m.z⟩,⟨[],source⟩,⟨before,[]⟩,⟨[],[]⟩⟩) [] 1 :=
    ⟨1,by decide,by simp only [execute.eq_2,execute.eq_1,resumeUnitTick,resumeOrdinaryInlet,List.append_nil,park,row,localWord,count,source]⟩
  obtain ⟨z,hr,_,_,n,fit,trace⟩ := append_scaled_list c.m.z s sword spos value R rs tags before
  have H : ChargedSegment (resumeUnitTick (C := C) live)
      (.merged park row ⟨.between,⟨.load none,c.m.z⟩,⟨[],source⟩,⟨before,[]⟩,⟨[],[]⟩⟩)
      (.merged park row ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩)
      [] (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs) :=
    ⟨n,fit,by rw [on_resumed_merge,show execute (PackedRecordRelay.tick tagTick) n _ = _ from trace]⟩
  exact ⟨z,hr,by simpa only [List.append_nil,park,row] using (run.join B).join H⟩

/-- At the actual nonunit emission, lend the same released reserve to the
ordinary owner. The previous output stays parked; no ingress is replayed. -/
theorem resume_ordinary_on_received (live : Lanes)
    {start : ResumeRepeat C k live} (pad : Bool) (park : Park k)
    (reserve : PackedHead) (q : PublicQuotientTerminal.Saved) (w : PackedHead)
    (last : ContractedOrdinary C k live) (events tail : List Bool) (t cost : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (.initializer reserve (.quotient pad park (.emit (.ready q w)))) events t)
    (suffix : ChargedSegment (contractedOrdinaryTick live)
      (.front reserve (.quotient pad park (.emit (.ready q w)))) last tail cost) :
    ChargedSegment (resumeUnitTick live) (.prior start) (.ordinary last) (events++tail) ((t+1)+cost) := by
  have A := before_resume_unit live run
  have B : ChargedSegment (resumeUnitTick (C := C) live)
      (.prior (.initializer reserve (.quotient pad park (.emit (.ready q w)))))
      (.ordinary (.front reserve (.quotient pad park (.emit (.ready q w))))) [] 1 :=
    ⟨1,by decide,rfl⟩
  have W := on_resume_ordinary live suffix
  simpa only [List.append_nil] using (A.join B).join W

/-- Consume the literal resumed initializer's unit reply and append
the root with its resident scale, not with the original prime tag. -/
theorem resume_unit_on_received {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (pad : Bool) (v : SerialPark k) (original reserve : PackedHead)
    (before : List PackedCell) (O : Ports) (l : Layout) (i : ℕ) (fs : List (ZMod p)) (b : WordHead)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready v.z sword) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (.initializer reserve (.quotient pad (v,original,⟨before,[]⟩)
        (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)))) events t) :
    let r := PublicQuotientUnit.unitSaved O l i fs b
    let ws := words (fs++[1])
    ∃ z, Ready z sword ∧ z.stack=v.z.stack ∧ z.depth=v.z.depth ∧
      ChargedSegment (resumeUnitTick live) (.prior start)
        (.unit (.body (repeatUnitPark pad v original reserve r) z
          (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left
            ⟨.done,r.x,⟨(natFrame 1).reverse,[]⟩,r.work.coefficient,
              ⟨(factorFrame (ofDense (fs++[1]),s)).reverse++before,[]⟩⟩))) events
        ((t+1)+((5+tagCost s 1 sword.length+1)+
          ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws))) := by
  intro r ws
  have A := before_resume_unit live run
  let src : RepeatUnit C k live :=
    .prior (.front reserve (.quotient pad (v,original,⟨before,[]⟩) (.emit (.unit r ⟨[],[]⟩))))
  have B : ChargedSegment (resumeUnitTick live)
      (.prior (.initializer reserve (.quotient pad (v,original,⟨before,[]⟩)
        (.emit (.unit r ⟨[],[]⟩))))) (.unit src) [] 1 := ⟨1,by decide,rfl⟩
  obtain ⟨z,R,stack,depth,n,hn,N⟩ := mounted_repeat_unit (C := C) live pad v original reserve before
    O l i fs b s sword spos value ready
  have T : ChargedSegment (resumeUnitTick live) (.unit src)
      (.unit (.body (repeatUnitPark pad v original reserve r) z
        (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left
          ⟨.done,r.x,⟨(natFrame 1).reverse,[]⟩,r.work.coefficient,
            ⟨(factorFrame (ofDense (fs++[1]),s)).reverse++before,[]⟩⟩))) []
      ((5+tagCost s 1 sword.length+1)+
        ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws)) :=
    ⟨n,hn,by rw [on_resume_unit,show execute (repeatUnitTick live) n src = _ from N]⟩
  exact ⟨z,R,stack,depth,by simpa only [List.append_nil,r] using (A.join B).join T⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (residualKeep residualSource restartRow)
open PublicSerialResidualCross (SerialPark)
open PublicSerialResidualContinue
open PublicSquarefreeBlockCodec
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The real resumed unit branch consumes the received second root.
The output carries the resident scale, not a second copy of the prime. -/
theorem rearmed_regular_unit_output {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (park : RepeatPark) (r : Row) (z : Board k) (before : List PackedCell)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (e : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old)) (root : park.root=bank ys)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩) (power : ResultReissue.exponentFold e 0=p-2)
    (positive : 0 < (ofDense ys).derivative.natDegree)
    (unit : normalize (EuclideanDomain.gcd (ofDense ys) (ofDense ys).derivative)=1)
    (S : (ZMod p)[X]) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys)) (raised : S=ofDense ys^p)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready z sword) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (park.rearmed r z ⟨before,[]⟩) events t) :
    let fs := ys.dropLast
    let R := rootPorts O (bank (fs++[1]))
    let F := ofDense (fs++[1])
    let v : SerialPark k := ⟨park.serial,park.flag,park.d,park.w,z⟩
    let ws := words (fs++[1])
    ys=fs++[1] ∧ F=Polynomial.contract p S ∧
    ∃ (stop : PublicEuclidChain.Stop) (cross settle : ℕ) (l' : Layout) (i' : ℕ) (b : WordHead) (z' : Board k),
      let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
      let g := PublicQuotientUnit.unitSaved R l' i' fs b
      Ready z' sword ∧ z'.stack=z.stack ∧ z'.depth=z.depth ∧
      ChargedSegment (resumeUnitTick live) (.prior start)
        (.unit (.body (repeatUnitPark park.pad v park.original ⟨[],[]⟩ g) z'
          (.write (decide (p=2)) g.row.frame.modulus g.row.frame.left
            ⟨.done,g.x,⟨(natFrame 1).reverse,[]⟩,g.work.coefficient,
              ⟨(factorFrame (F,s)).reverse++before,[]⟩⟩))) events
        (((t+((1+cross)+settle)+restartReserveCost park.extra+
          (PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1))+1)+
          ((5+tagCost s 1 sword.length+1)+
            ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws))) := by
  intro fs R F v ws
  obtain ⟨E,rootEq,stop,cross,settle,_,_,emission⟩ := rearmed_regular_initializer live park r z ⟨before,[]⟩
    O l i old ys e row root auth power positive S hm read raised events t run
  have U : (1 : (ZMod p)[X]) = normalize (EuclideanDomain.gcd F F.derivative) := by
    have EF : ofDense ys=F := congrArg ofDense E
    rw [← EF]
    exact unit.symm
  have A := PublicSquarefreeDivision.initializer_inputs F 1 (PublicSquarefreeDivision.monic_dense fs) U
  rcases emission with ⟨gs,qs,q,ev,_,_,_,nonempty,divisor,_,_⟩ | ⟨l',i',b,T,_,_,_⟩
  · have one : ofDense (gs++[1])=1 := divisor.trans A.1
    have H := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero)
    rw [one,natDegree_one,List.length_append,List.length_singleton,Nat.add_sub_cancel] at H
    exact (nonempty (List.length_eq_zero_iff.mp H.symm)).elim
  · obtain ⟨z',R',stack,depth,J⟩ := resume_unit_on_received live park.pad v park.original
      ⟨[],[]⟩ before R l' i' fs b s sword spos value ready events _ T
    exact ⟨E,rootEq,stop,cross,settle,l',i',b,z',R',stack,depth,J⟩

/-- Packed output at the real completed unit writer or ordinary relay. -/
def resumeUnitOutput {live : Lanes} : ResumeUnit C k live → Option PackedHead
  | .unit (.body _ _ (.write _ _ _ a)) =>
    match a.mode with | .done => some a.out | _ => none
  | .merged _ _ a =>
    match a.mode with | .done => some a.out | _ => none
  | _ => none

/-- The real resumed constant-derivative stop emits its own contracted
word. The previous reserve and count are already clear at reentry, and no
quotient initializer, Euclidean row, or global-output seek is run. -/
theorem rearmed_singleton_output {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (park : RepeatPark) (r : Row) (z : Board k) (before : List PackedCell)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (e : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old)) (root : park.root=bank ys)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩)
    (nonzero : (ofDense ys).derivative≠0) (degreeZero : (ofDense ys).derivative.natDegree=0)
    (S : (ZMod p)[X]) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys)) (raised : S=ofDense ys^p)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready z sword) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (park.rearmed r z ⟨before,[]⟩) events t) :
    let ws := words ys
    ofDense ys=Polynomial.contract p S ∧ IsUnit (ofDense ys).derivative ∧
    ∃ (l' : Layout) (i' : ℕ) (b : ZMod p) (cross : ℕ) (z' : Board k),
      let v : SerialPark k := ⟨park.serial,park.flag,park.d,park.w,z⟩
      let h : PublicSerialResidual.ResidualKeep :=
        ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,⟨before,[]⟩,⟨[],[]⟩⟩
      let r' := restartRow (bankRow (p := p) O l' i') (bank ys)
      let stop : ResumeUnit C k live := .unit (.body (repeatSingletonPark park.pad v park.extra r' (bank [b]) h) z'
        (.write (decide (p=2)) r'.frame.modulus r'.frame.left
          ⟨.done,r'.output,⟨(natFrame 1).reverse,[]⟩,⟨[],[]⟩,
            ⟨(factorFrame (ofDense ys,s)).reverse++before,[]⟩⟩))
      Ready z' sword ∧ z'.stack=z.stack ∧ z'.depth=z.depth ∧
      ChargedSegment (resumeUnitTick live) (.prior start) stop events
        (((t+(1+cross))+1)+((4+tagCost s 1 sword.length+1)+
          ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws))) ∧
      resumeUnitOutput stop=some ⟨(factorFrame (ofDense ys,s)).reverse++before,[]⟩ := by
  intro ws
  let v : SerialPark k := ⟨park.serial,park.flag,park.d,park.w,z⟩
  let h : PublicSerialResidual.ResidualKeep :=
    ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,⟨before,[]⟩,⟨[],[]⟩⟩
  obtain ⟨written,field⟩ := contracted_monic_packet S ys hm read raised
  have can : CanonicalDense ys := by
    rw [written]
    exact PublicHigherDerivativeTrim.canonical_kept _ 1 one_ne_zero
  obtain ⟨l',i',b,cross,unit,U⟩ := singleton_at_stride (C := C) live park.pad park.extra v h
    r park.root O l i old ys e.reverse row root auth nonzero degreeZero
  let r' := restartRow (bankRow (p := p) O l' i') (bank ys)
  let a : ResumeRepeat C k live :=
    .initializer ⟨[],[]⟩ (.prior (.inl (.inr ((park.pad,park.extra),.singleton v r' (bank [b]) h))))
  have P₀ := resume_initializer_suffix live ⟨[],[]⟩ _ _ events [] t _ run U
  have P : ChargedSegment (resumeRepeatTick live) start a events (t+(1+cross)) := by
    simpa only [List.append_nil,a] using P₀
  let hold := repeatSingletonPark park.pad v park.extra r' (bank [b]) h
  let loan := repeatSingletonSource r'
  let inlet : RepeatUnit C k live :=
    .seed hold loan z ⟨before,[]⟩ ⟨[],[]⟩ .bit ⟨[],[]⟩
  have A := before_resume_unit live P
  have B : ChargedSegment (resumeUnitTick live) (.prior a) (.unit inlet) [] 1 :=
    ⟨1,by decide,rfl⟩
  have low : (loan.modulus.rest.head? == some false)=decide (p=2) :=
    PublicSerialIngress.squarefreeKeepPad_bankRow (p := p) O l' i'
  obtain ⟨b',R,stack,depth,n,hn,N⟩ :=
    repeat_unit_from_seed (C := C) live hold loan z before ys can rfl low s sword spos value ready
  let stop : ResumeUnit C k live := .unit (.body hold b'
    (.write (decide (p=2)) r'.frame.modulus r'.frame.left
      ⟨.done,r'.output,⟨(natFrame 1).reverse,[]⟩,⟨[],[]⟩,⟨(factorFrame (ofDense ys,s)).reverse++before,[]⟩⟩))
  have T : ChargedSegment (resumeUnitTick live) (.unit inlet) stop []
      ((4+tagCost s 1 sword.length+1)+
        ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws)) :=
    ⟨n,hn,by rw [on_resume_unit,show execute (repeatUnitTick live) n inlet = _ from N]; rfl⟩
  exact ⟨field,unit,l',i',b,cross,b',R,stack,depth,by
    simpa only [List.append_nil,hold,stop] using ((A.join B).join T),rfl⟩

/-- An actual unfinished first contraction followed by a regular
unit second root appends the canonical p-squared multiplicity. -/
theorem serial_raw_rearmed_positive_unit {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k)
      (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let out := (residualKeep old.v).block
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      out=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad out last) events cap ∧
      (inner.residual≠1 → ∃ cs : List (ZMod p), cs≠[] ∧
        let ys := denseCoefficientStride p (cs++[1])
        let before := out.rest.reverse++out.past
        let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
        inner.residual=ofDense ys^p ∧
        (0 < (ofDense ys).derivative.natDegree →
          normalize (EuclideanDomain.gcd (ofDense ys) (ofDense ys).derivative)=1 →
          ∃ (stop : ResumeUnit C k live) (after : ℕ),
            ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
              stop events (cap+after) ∧
            resumeUnitOutput stop =
              some ⟨(factorFrame (ofDense ys,p^2)).reverse++scaled.reverse++before,[]⟩)) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,rootEq,prior,row,unfinished⟩ :=
    serial_raw_first_repeat_rearm live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  let out := (residualKeep old.v).block
  refine ⟨e,r₀,old,fs,last,events,cap,origin,earlier,rootEq,prior,?_⟩
  intro nonterminal
  obtain ⟨cs,cpos,row',parse,power,degree,_,_,_,_,z,bits,fourth,hBits,hFourth,_,ready,value,stack,depth,H⟩ :=
    unfinished nonterminal
  let ys := denseCoefficientStride p (cs++[1])
  let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
  let update := flatBaseMixedProduct pword pword
  let park : RepeatPark := ⟨c.m.pad,c.extra,c.m.wire,c.m.flag,c.m.d,c.m.w,c.v.keep.row.output,
    c.v.keep.b,c.v.keep.spare,c.v.z,c.v.tags,bank ys⟩
  let before := out.rest.reverse++out.past
  let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
  have auth : kept.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have exp : ResultReissue.exponentFold e 0=p-2 := by
    obtain ⟨_,_,_,_,folded,_,_⟩ := origin
    exact folded
  refine ⟨cs,cpos,power,?_⟩
  intro regular unit
  obtain ⟨split,field,stop,cross,settle,l',i',b,z',ready',stack',depth',trace⟩ :=
    rearmed_regular_unit_output live park (residualSource c.v) z (scaled.reverse++before)
      kept l i (cs++[1]) ys e row' rfl auth exp regular unit inner.residual inner.residual_monic
      parse power (p^2) update (pow_pos (Fact.out : Nat.Prime p).pos _) value ready events _
      (resume_rearmed_prefix live park H)
  obtain ⟨elapsed,_,run⟩ := trace
  refine ⟨_,elapsed-cap,⟨elapsed,by omega,run⟩,?_⟩
  rw [show ofDense ys=ofDense (ys.dropLast++[1]) from congrArg ofDense split]
  simp only [resumeUnitOutput,List.append_assoc]
  rfl

/-- The actual next regular nonunit reply reuses the ordinary suffix with
the same resident scale and the already parked previous output. -/
theorem rearmed_regular_nonunit_ordinary {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (park : RepeatPark) (r : Row) (z : Board k) (out : PackedHead)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (e : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old)) (root : park.root=bank ys)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩) (power : ResultReissue.exponentFold e 0=p-2)
    (width : e.length=PublicNonmonicPowerIngress.mountedWidth p)
    (regular : 0 < (ofDense ys).derivative.natDegree)
    (nonunit : normalize (EuclideanDomain.gcd (ofDense ys) (ofDense ys).derivative)≠1)
    (S : (ZMod p)[X]) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys))
    (raised : S=ofDense ys^p) (sword : List Bool) (Rdy : Ready z sword) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (park.rearmed r z out) events t) :
    let fs := ys.dropLast
    let F := ofDense (fs++[1])
    let R := rootPorts O (bank (fs++[1]))
    let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
    ys=fs++[1] ∧ F=Polynomial.contract p S ∧
    ∃ (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (l' : Layout) (i' : ℕ) (suffix : List Bool) (cap : ℕ),
      ChargedSegment (resumeUnitTick live) (.prior start)
        (.ordinary (.ordinary park.pad out last)) (events++suffix) cap ∧
      carry.v.keep.row=bankRow (p := p) (rootPorts R park.original) l' i' ∧
      carry.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ ∧
      ReadyOutsideTag carry.m.z sword ∧
      ((last=.innerComplete carry ∧ inner.residual=1 ∧
          carry.v.keep.nextC=bank ([1] : List (ZMod p)) ∧ carry.v.count=⟨[],[]⟩ ∧
          PublicHigherCutoffScale.TagPairBlank carry.m.z) ∨
        ∃ cs' : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs'++[1]) ∧ ofDense (cs'++[1])=inner.residual ∧
          (cs'≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            PublicSerialThirdContinue.RetirementWords carry.v ∧ PublicSerialThirdContinue.RetiredPairMeasured carry ∧
            PublicEuclidChain.UnitRetiredFits p fs.length carry.v.keep.spare carry.v.keep.b)) ∧
      (last=.innerDone carry → PublicSerialThirdContinue.RetiredOutput carry) ∧
      OrdinaryTagThreePrefix live (resumeUnitTick live) (.prior start)
        (fun q => .ordinary (.ordinary park.pad out q)) next.w next.c last carry
        (events++suffix) cap := by
  intro fs F R next inner
  obtain ⟨split,field,_,_,_,_,_crossExact,obs⟩ := rearmed_regular_initializer live park r z out O l i old ys e
    row root auth power regular S hm read raised events t run
  have E : ofDense ys=F := congrArg ofDense split
  have d0 : F.derivative≠0 := by
    intro h
    rw [E,h,Polynomial.natDegree_zero] at regular
    exact (Nat.not_lt_zero 0) regular
  have spent : PublicEuclidMonic.Spent p R.fixed := ⟨e,auth,width,power⟩
  let held : Park k := (⟨park.serial,park.flag,park.d,park.w,z⟩,park.original,out)
  have blank : WordBitView (held.1.z.bank (PublicHigherCutoffScale.thresholdWire 3)) ⟨[],[]⟩ :=
    Rdy.tag
  rcases obs with ⟨gs,cs,q,ev,prior,_,can,gp,G,W,_initializerFit⟩ | ⟨_,_,_,_,G,_,_⟩
  · obtain ⟨last,carry,l',i',tail,_,H,row',blocks,off,shape,retiredOutput,tagThree⟩ :=
      contracted_nonunit_from_issued live ⟨[],[]⟩ rfl park.pad held R fs gs cs q rfl
        can gp G W d0 spent [] blank
    have H' := resume_ordinary_on_received live park.pad held ⟨[],[]⟩ _ _ _ _ _ _ _ prior H
    refine ⟨split,field,last,carry,l',i',ev++tail,_,
      by simpa only [List.append_assoc] using H',row',blocks,Rdy.outsideTag off,shape,retiredOutput,?_⟩
    rcases tagThree with early | ⟨armed,innerStart,pre,post,outer,core,eqEvents,eqBudget,prepTrace,bill⟩
    · exact Or.inl early
    · have liftedPrep := resume_ordinary_on_received live park.pad held ⟨[],[]⟩ _ _ _ _ _ _ _ prior prepTrace
      refine Or.inr ⟨armed,innerStart,_,post,_,core,?_,?_,liftedPrep,bill⟩
      · simp only [eqEvents,List.append_assoc]
      · simp only [eqBudget,Nat.add_assoc]
  · exact (nonunit (E ▸ G)).elim

/-- An observed nonunit carry with residual degree still positive runs the
existing stride once and feeds its real stop back through the same controller. -/
theorem resumed_advance_on_inner_done {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeUnit C k live} (pad : Bool) (out : PackedHead)
    (c : PublicSerialThirdContinue.Carry k) (O : Ports) (l : Layout) (i : ℕ)
    (fs cs : List (ZMod p)) (cpos : cs≠[])
    (row : c.v.keep.row=bankRow (p := p) O l i)
    (exit : c.exit=.done) (Y : c.v.keep.y=bank ([1] : List (ZMod p))) (Cword : c.v.keep.nextC=bank (cs++[1]))
    (retWord : PublicSerialThirdContinue.RetirementWords c.v)
    (retPair : PublicSerialThirdContinue.RetiredPairMeasured c)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : ReadyOutsideTag c.m.z sword)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick live) start
      (.ordinary (.ordinary pad out (.innerDone c))) events t) :
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    ofDense (cs++[1])=inner.residual →
    c.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ →
    let ys := denseCoefficientStride p (cs++[1])
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    let park := RepeatPark.ofCarry c (bank ys)
    let r := residualSource c.v
    let old := (inner.emitted.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    let fence : PackedHead := ⟨old.reverse++out.rest.reverse++out.past,[]⟩
    let word := flatBaseMixedProduct sword pword
    readPadded (bank ys).rest=some (ys.length-1,ofDense ys) ∧
    inner.residual=ofDense ys^p ∧ (ofDense ys).natDegree < inner.residual.natDegree ∧
    ∃ (z : Board k) (bits : List Bool) (cap : ℕ),
      bits.length ≤ (inner.emitted.flatMap factorFrame).length ∧
      Ready z word ∧ represented id word=s*p ∧
      ChargedSegment (resumeUnitTick live) start
        (.prior (.initializer ⟨[],[]⟩ (.prior (.inl (.inl
          (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
            ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,fence,⟨[],[]⟩⟩
            (.done r park.root)))))))) events cap := by
  intro F init inner residual blocks ys pword park r old fence word
  obtain ⟨⟨n,hn,N⟩,parse,power,degree⟩ :=
    PublicSerialThirdContinue.inner_done_stride (C := C) live c exit O l i cs cpos
      row Y Cword (PublicSquarefreeDivision.monic_dense fs) init residual
  have H := liftOrdinaryStride (C := C) live pad out (.innerDone c) n
  rw [N] at H
  have Q : ChargedSegment (contractedOrdinaryTick live)
      (.ordinary pad out (.innerDone c)) (RepeatPark.nestedStride pad out c (bank ys)) []
      (1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
        PublicSerialResidual.retiredStrideBudget p cs.length c.v.keep.nextC (bank ys)) := ⟨n,hn,H⟩
  have run' := run.join (on_resume_ordinary live Q)
  have modulus : r.frame.modulus=⟨[],pword⟩ := by
    change c.v.keep.row.frame.modulus=_
    rw [row]
    exact PublicNonmonicNormalizedLower.liveModulus l (PublicNonmonicPowerIngress.mountedWidth p) p i []
  have pValue : represented id pword=p :=
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)
  obtain ⟨z,bits,extent,R,V,paid⟩ := resumed_advance_on_stride live pad out c (bank ys)
    (events++[]) _ run' s sword pword spos value pValue modulus ready inner.emitted
    (initialOrdinaryTagsPositive fs) blocks retWord.1 retPair
  exact ⟨parse,residual.symm.trans power,residual ▸ degree,z,bits,_,extent,R,V,
    by simpa only [List.append_nil,park,r,old,fence,word] using paid⟩

/-- Expose the next selected coefficient word and current output only
at the same controller's resumed live stride. -/
def resumedRootOutput {live : Lanes} : ResumeUnit C k live → Option (PackedHead × PackedHead)
  | .prior (.initializer _ (.prior (.inl (.inl (.stride _ _ (.stride _ _ _ _ _ h (.done _ root))))))) =>
    some (root,h.block)
  | _ => none

private theorem clear_resumed_terminal (live : Lanes) (park : OddPark) (r : Row)
    (board : Board k) (src out : PackedHead) (count : WordHead) (bits : List Bool)
    (old : WordBitView (board.bank (wire 0)) ⟨[],bits⟩) :
    ∃ b, PublicHigherCutoffScale.TagPairBlank b ∧ PublicSerialThirdContinue.OffTagBank board b ∧
      ChargedSegment (resumeUnitTick (C := C) live)
        (.terminalClear park r board src out count .gather)
        (.merged park r ⟨.between,⟨.load none,b⟩,src,out,count⟩)
        [] (eraseCost ([] : List Bool) bits+1) := by
  obtain ⟨q,E,V⟩ := flatBaseWipeEraseRun (board.bank (wire 0)) [] bits old
  let z := setRepeatTag board q
  have other : PublicSerialThirdContinue.OffTagBank board z := by
    intro i ne
    exact Function.update_of_ne ne q board.bank
  have blank : PublicHigherCutoffScale.TagPairBlank z := by
    change WordBitView (z.bank (wire 0)) ⟨[],[]⟩
    simpa only [z,repeatTag_at] using V
  let wrap (a : FlatBaseWipeLane) : ResumeUnit C k live :=
    .terminalClear park r (setRepeatTag board a.pair) src out count a.phase
  let done (a : FlatBaseWipeLane) : Bool := match a.phase with | .ready => true | _ => false
  let next (a : FlatBaseWipeLane) : ResumeUnit C k live :=
    .merged park r ⟨.between,⟨.load none,setRepeatTag board a.pair⟩,src,out,count⟩
  have S : ChargedSegment (resumeUnitTick (C := C) live) (wrap ⟨.gather,board.bank (wire 0)⟩)
      (next ⟨.ready,q⟩) [] (eraseCost ([] : List Bool) bits+1) := by
    refine PublicSquarefreeLayerFrame.relayCharged flatBaseWipeLaneTick done wrap next
      ?_ ?_ ?_ _ ⟨.gather,board.bank (wire 0)⟩ ⟨.ready,q⟩ [] E rfl
    · rintro ⟨m,a⟩ H
      cases m with
      | ready => cases H
      | _ => simp only [wrap,resumeUnitTick,repeatTag_at,repeatTag_twice]
    · rintro ⟨m,a⟩ H
      cases m <;> first | rfl | cases H
    · rintro ⟨m,a⟩ H
      cases m <;> first | rfl | cases H
  exact ⟨z,blank,other,by simpa only [wrap,next,repeatTag_same,z] using S⟩

/-- A genuine exhausted ordinary reply runs the paid constant residual
probe, retires the actual occupied tag, and appends the local output at
the same resident scale. There is no new contraction or scale update. -/
theorem finish_resumed_exhausted {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeUnit C k live} (pad : Bool) (before : List PackedCell)
    (c : PublicSerialThirdContinue.Carry k) (s : ℕ) (sword : List Bool)
    (spos : 0<s) (value : represented id sword=s)
    (ready : ReadyOutsideTag c.m.z sword)
    (Cword : c.v.keep.nextC=bank ([1] : List (ZMod p)))
    (retired : PublicSerialThirdContinue.RetiredOutput c)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2)
    (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick live) start
      (.ordinary (.ordinary pad ⟨before,[]⟩ (.innerDone c))) events t) :
    let source := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,s*x.2))).flatMap factorFrame
    ∃ (z : Board k) (bits : List Bool),
      bits.length ≤ source.length ∧ Ready z sword ∧
      ChargedSegment (resumeUnitTick live) start
        (.merged (parkOdd pad c) c.v.keep.row
          ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩)
        events ((t+(1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)))+1+
          (eraseCost ([] : List Bool) bits+1)+PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs) := by
  intro source scaled
  obtain ⟨exit,count,bits,physical,L⟩ := retired
  have extent : bits.length≤source.length := by simpa only [localWord] using L
  obtain ⟨n,hn,N⟩ := PublicSerialThirdContinue.inner_done_singleton (C := C) live c exit Cword
  have Q : ChargedSegment (contractedOrdinaryTick (C := C) live)
      (.ordinary pad ⟨before,[]⟩ (.innerDone c)) (.ordinary pad ⟨before,[]⟩ (.residual c (.done .singleton))) []
      (1+(PublicEuclidRotation.shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
    have H := liftOrdinaryStride (C := C) live pad ⟨before,[]⟩ (.innerDone c) n
    rw [N] at H
    exact ⟨n,hn,H⟩
  have front := run.join (on_resume_ordinary live Q)
  let park := parkOdd pad c
  let row := c.v.keep.row
  have enter : ChargedSegment (resumeUnitTick (C := C) live)
      (.ordinary (.ordinary pad ⟨before,[]⟩ (.residual c (.done .singleton))))
      (.terminalClear park row c.m.z c.v.block ⟨before,[]⟩ c.v.count .gather) [] 1 :=
    ⟨1,by decide,by simp only [execute.eq_2,execute.eq_1,resumeUnitTick,resumeOrdinaryInlet,
      exit,List.append_nil,park,row]⟩
  obtain ⟨b,blank,off,erase⟩ := clear_resumed_terminal (C := C) live park row c.m.z c.v.block
    ⟨before,[]⟩ c.v.count bits physical
  have R : Ready b sword := by
    refine ⟨?_,blank,?_,?_⟩
    · rw [off _ (by decide : wire 1≠PublicHigherCutoffScale.thresholdWire 3)]
      exact ready.scale
    · rw [off _ (by decide : wire 2≠PublicHigherCutoffScale.thresholdWire 3)]
      exact ready.product
    · intro j
      have ne : wire (Fin.natAdd 3 j) ≠ PublicHigherCutoffScale.thresholdWire 3 := by
        fin_cases j <;> decide
      rw [off _ ne]
      exact ready.scratch j
  obtain ⟨z,Z,_,_,n',h',trace⟩ := append_scaled_list b s sword spos value R rs tags before
  have relay : ChargedSegment (resumeUnitTick (C := C) live)
      (.merged park row ⟨.between,⟨.load none,b⟩,c.v.block,⟨before,[]⟩,c.v.count⟩)
      (.merged park row ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩)
      [] (PackedRecordRelay.appendCost (fun m => 1+tagCost s m sword.length) rs) := by
    refine ⟨n',h',?_⟩
    rw [on_resumed_merge,localWord,count]
    exact congrArg (fun q : PackedRecordRelay.State (Context k) × List Bool =>
      (ResumeUnit.merged (C := C) (live := live) park row q.1,q.2)) trace
  exact ⟨z,bits,extent,Z,by simpa only [List.append_nil,park,row] using ((front.join enter).join erase).join relay⟩

/-- The actual raw first rearm supplies all live inputs for the next
ordinary nonunit round. If that physical round completes, its real
locally emitted records are appended with the resident p-squared scale. -/
theorem serial_raw_rearmed_positive_nonunit {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k)
      (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let out := (residualKeep old.v).block
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      out=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad out last) events cap ∧
      (inner.residual≠1 → ∃ cs : List (ZMod p), cs≠[] ∧
        let ys := denseCoefficientStride p (cs++[1])
        let before := out.rest.reverse++out.past
        let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
        inner.residual=ofDense ys^p ∧
        (0 < (ofDense ys).derivative.natDegree →
          normalize (EuclideanDomain.gcd (ofDense ys) (ofDense ys).derivative)≠1 →
          ∃ (last' : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
            (pad : Bool) (suffix : List Bool) (t : ℕ),
            let ds := ys.dropLast
            let ini := squarefreeInitialize p (ofDense (ds++[1])) (PublicSquarefreeDivision.monic_dense ds)
            let nextSem := squarefreeInner ini.w ini.c 1 ini.w_monic ini.c_monic
            ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
              (.ordinary (.ordinary pad ⟨scaled.reverse++before,[]⟩ last')) (events++suffix) t ∧
            (last'=.innerComplete carry ∨ (last'=.innerDone carry ∧ nextSem.residual=1) → ∃ (stop : ResumeUnit C k live) (after : ℕ),
              ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
                stop (events++suffix) (t+after) ∧
              resumeUnitOutput stop =
                some ⟨((nextSem.emitted.map (fun x => (x.1,p^2*x.2))).flatMap factorFrame).reverse++
                  scaled.reverse++before,[]⟩) ∧
            (nextSem.residual≠1 → ∃ (remaining : List (ZMod p)) (stop : ResumeUnit C k live)
              (paid : ℕ),
              remaining≠[] ∧
              nextSem.residual=ofDense (denseCoefficientStride p (remaining++[1]))^p ∧
              ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
                stop (events++suffix) paid ∧
              resumedRootOutput stop =
                some (bank (denseCoefficientStride p (remaining++[1])),⟨
                  ((nextSem.emitted.map (fun x => (x.1,p^2*x.2))).flatMap factorFrame).reverse++
                  scaled.reverse++before,[]⟩)))) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,rootEq,prior,row,unfinished⟩ :=
    serial_raw_first_repeat_rearm live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  let out := (residualKeep old.v).block
  refine ⟨e,r₀,old,fs,last,events,cap,origin,earlier,rootEq,prior,?_⟩
  intro nonterminal
  obtain ⟨cs,cpos,row',parse,power,degree,_,_,_,_,z,bits,fourth,hBits,hFourth,_,ready,value,stack,depth,H⟩ :=
    unfinished nonterminal
  let ys := denseCoefficientStride p (cs++[1])
  let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
  let update := flatBaseMixedProduct pword pword
  let park : RepeatPark := ⟨c.m.pad,c.extra,c.m.wire,c.m.flag,c.m.d,c.m.w,c.v.keep.row.output,
    c.v.keep.b,c.v.keep.spare,c.v.z,c.v.tags,bank ys⟩
  let before := out.rest.reverse++out.past
  let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
  have auth : kept.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have exp : ResultReissue.exponentFold e 0=p-2 := by
    obtain ⟨_,_,_,_,folded,_,_⟩ := origin
    exact folded
  have width : e.length=PublicNonmonicPowerIngress.mountedWidth p := by
    obtain ⟨_,_,_,_,_,length,_⟩ := origin
    exact length
  refine ⟨cs,cpos,power,?_⟩
  intro regular nonunit
  obtain ⟨_,_,last',carry,l',i',suffix,t,trace,row'',blocks,Rdy,shape,retiredOutput,_⟩ :=
    rearmed_regular_nonunit_ordinary live park (residualSource c.v) z ⟨scaled.reverse++before,[]⟩
      kept l i (cs++[1]) ys e row' rfl auth exp width regular nonunit inner.residual inner.residual_monic
      parse power update ready events _ (resume_rearmed_prefix live park H)
  let ds := ys.dropLast
  let K := ofDense (ds++[1])
  let ini := squarefreeInitialize p K (PublicSquarefreeDivision.monic_dense ds)
  let lastSem := squarefreeInner ini.w ini.c 1 ini.w_monic ini.c_monic
  refine ⟨last',carry,park.pad,suffix,t,trace,?_,?_⟩
  · rintro (terminal | ⟨observed,exhausted⟩)
    · have completed : carry.v.count=⟨[],[]⟩ ∧ PublicHigherCutoffScale.TagPairBlank carry.m.z := by
        rcases shape with ⟨_,_,_,count,blank⟩ | ⟨rest,atDone,_,semEq,retired⟩
        · exact ⟨count,blank⟩
        · rw [terminal] at atDone
          cases atDone
      cases terminal
      obtain ⟨v,V,paid⟩ := finish_resumed_ordinary live park.pad (scaled.reverse++before) carry
        (p^2) update (pow_pos (Fact.out : Nat.Prime p).pos _) value Rdy completed.2
        lastSem.emitted (initialOrdinaryTagsPositive ds) blocks completed.1 (events++suffix) t
        trace
      obtain ⟨elapsed,_,run⟩ := paid
      refine ⟨_,elapsed-t,⟨elapsed,by omega,run⟩,?_⟩
      simp only [resumeUnitOutput,List.append_assoc]
      rfl
    · have Cword : carry.v.keep.nextC=bank ([1] : List (ZMod p)) := by
        rcases shape with ⟨closed,_,_,_,_⟩ | ⟨rem,atDone,Cword,semEq,_⟩
        · rw [observed] at closed
          cases closed
        · have one : ofDense (rem++[1])=1 := semEq.trans exhausted
          have degree := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept rem (1 : ZMod p) one_ne_zero)
          rw [one,natDegree_one,List.length_append,List.length_singleton,Nat.add_sub_cancel] at degree
          simpa only [List.length_eq_zero_iff.mp degree.symm,List.nil_append] using Cword
      have atDone : ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
          (.ordinary (.ordinary park.pad ⟨scaled.reverse++before,[]⟩ (.innerDone carry)))
          (events++suffix) t := observed ▸ trace
      obtain ⟨v,bits,_,V,paid⟩ := finish_resumed_exhausted live park.pad (scaled.reverse++before) carry
        (p^2) update (pow_pos (Fact.out : Nat.Prime p).pos _) value Rdy Cword (retiredOutput observed)
        lastSem.emitted (initialOrdinaryTagsPositive ds) blocks (events++suffix) t atDone
      obtain ⟨elapsed,_,run⟩ := paid
      refine ⟨_,elapsed-t,⟨elapsed,by omega,run⟩,?_⟩
      simp only [resumeUnitOutput,List.append_assoc]
      rfl
  · intro nonterminal'
    rcases shape with ⟨_,complete,_,_,_⟩ | ⟨rem,atDone,Cword,semEq,owns⟩
    · exact (nonterminal' complete).elim
    · have cpos' : rem≠[] := by
        intro no
        subst rem
        apply nonterminal'
        rw [← semEq]
        ext n
        cases n <;> simp [ofDense,coeff_one]
      obtain ⟨exit,Y,retWord,retPair⟩ := owns cpos'
      have observed : ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
          (.ordinary (.ordinary park.pad ⟨scaled.reverse++before,[]⟩ (.innerDone carry)))
          (events++suffix) t := atDone ▸ trace
      obtain ⟨_,powEq,_,z',_,bill,_,Hready,Hvalue,paid⟩ := resumed_advance_on_inner_done live
        park.pad ⟨scaled.reverse++before,[]⟩ carry _ l' i' ds rem cpos' row'' exit Y Cword
        retWord retPair.1 (p^2) update (pow_pos (Fact.out : Nat.Prime p).pos _) value Rdy
        (events++suffix) t observed semEq blocks
      refine ⟨rem,_,bill,cpos',powEq,paid,?_⟩
      simp only [resumedRootOutput,List.append_assoc]
      rfl

private def restartGuardFront {live : Lanes} (hold : PureRepeatHold)
    (q : PublicSerialResidual.RestartState C k) : RestartInitializer C k live :=
  .prior (.inl (.inr ((hold.pad,hold.extra),.prior (.prior (.prior q)))))

private theorem restartGuardFront_trace (live : Lanes) (hold : PureRepeatHold)
    {s z : PublicSerialResidual.RestartState C k} {events : List Bool} {t : ℕ}
    (H : ChargedSegment (PublicSerialResidual.restartTick live) s z events t) :
    ChargedSegment (restartInitializerTick live) (restartGuardFront hold s)
      (restartGuardFront hold z) events t := by
  let test : PublicSerialResidual.RestartState C k → Bool
    | .guard _ _ _ _ _ _ _ (.ready false _) => true
    | _ => false
  let wrap := restartGuardFront (C := C) (k := k) (live := live) hold
  have idle (x : PublicSerialResidual.RestartState C k) (h : test x=true) :
      PublicSerialResidual.restartTick live x=(x,[]) := by
    unfold test at h
    split at h <;> first | rfl | cases h
  have go (x : PublicSerialResidual.RestartState C k) (h : test x=false) :
      restartInitializerTick live (wrap x) =
        (wrap (PublicSerialResidual.restartTick live x).1,(PublicSerialResidual.restartTick live x).2) := by
    cases x with
    | prior _ => rfl
    | guard _ _ _ _ _ _ _ q =>
      cases q with
      | ready b _ => cases b <;> first | rfl | cases h
      | _ => rfl
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (PublicSerialResidual.restartTick live) (restartInitializerTick live) wrap idle go n s z events N
  exact ⟨j,hj.trans hn,J⟩

private theorem restartGuardFront_from_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hold : PureRepeatHold) (r : Row) (b : Board k) (ys : List (ZMod p))
    (M : r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[])
    (pure : (ofDense ys).derivative=0) :
    let s : PublicSerialResidual.ResidualState C k := .stride hold.serial hold.flag hold.d hold.w b hold.keep
      (.done r (bank ys))
    let q := PublicSerialResidual.restartRow r (bank ys)
    ChargedSegment (restartInitializerTick live) (.prior (.inl (.inl (.stride hold.pad hold.extra s))))
      (restartGuardFront hold (.guard hold.serial hold.flag hold.d hold.w b hold.keep r.output (.ready true q)))
      [] (1+(1+(PublicHigherDerivativeGuard.guardCost (PublicNonmonicPowerIngress.mountedWidth p)
        q.output.rest.length ys.length+1))) := by
  intro s q
  have self : ChargedSegment (PublicSerialResidual.serialResidualTick live) s s [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨trace,flag⟩ := PublicSerialResidual.restart_from_contracted live s
    hold.serial hold.flag hold.d hold.w b hold.keep r ys [] 0 self M B
  rw [flag.mpr pure] at trace
  have E : ChargedSegment (restartInitializerTick (C := C) live)
      (.prior (.inl (.inl (.stride hold.pad hold.extra s)))) (restartGuardFront hold (.prior s)) [] 1 :=
    ⟨1,by decide,rfl⟩
  simpa only [List.append_nil,Nat.zero_add,s,q] using E.join (restartGuardFront_trace live hold trace)

/-- Feed the actual pure guard back into the same resumed controller.
No local records are produced. Both existing output and reserve stay put. -/
theorem resumed_advance_on_true_guard {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (hold : PureRepeatHold) (r : Row) (b : Board k)
    (previous : PackedHead) (cs : List (ZMod p)) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (.initializer hold.reserve (restartGuardFront hold
        (.guard hold.serial hold.flag hold.d hold.w b hold.keep previous (.ready true r)))) events t)
    (quiet : previous.past=[]) (coeff : r.output=bank cs)
    (modulus : r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[])
    (positive : 1<cs.length) (monic : cs[cs.length-1]?.getD 0=1)
    (pure : (ofDense cs).derivative=0)
    (s : ℕ) (sword : List Bool) (value : represented id sword=s) (ready : Ready b sword) :
    let ys := denseCoefficientStride p cs
    let next := bank ys
    let park := hold.repark next
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    let word := flatBaseMixedProduct sword pword
    readPadded next.rest=some (ys.length-1,ofDense ys) ∧
    ofDense cs=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense cs).natDegree ∧
    ∃ (z : Board k) (cap : ℕ), Ready z word ∧ represented id word=s*p ∧
      ChargedSegment (resumeUnitTick live) (.prior start)
        (.prior (.initializer hold.reserve (.prior (.inl (.inl
          (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
            ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,hold.keep.block,hold.keep.count⟩
            (.done r next)))))))) events cap := by
  intro ys next park pword word
  let G : PublicSerialResidual.RestartState C k := .guard hold.serial hold.flag hold.d hold.w b
    hold.keep previous (.ready true r)
  let src : ContractedOrdinary C k live := hold.fence r b previous
  have E := before_resume_unit live run
  have enter : ChargedSegment (resumeUnitTick live)
      (.prior (.initializer hold.reserve (restartGuardFront hold G)))
      (.advance (.merge (.prior false src))) [] 1 := ⟨1,by decide,rfl⟩
  have idle : ChargedSegment (contractedOrdinaryTick live) src src [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨release,parse,power,shrink⟩ := release_pure_from_guard live hold r b previous cs [] 0 idle
    quiet coeff modulus blank positive monic pure
  have pValue : represented id pword=p :=
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)
  obtain ⟨z,R,V,_,_,advance⟩ := advance_released live park r b hold.keep.block hold.keep.count hold.reserve
    sword pword s p modulus ready value pValue [] _ release
  let tail : RestartInitializer C k live := .prior (.inl (.inl
    (.stride park.pad park.extra (.stride park.serial park.flag park.d park.w z
      ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,hold.keep.block,hold.keep.count⟩
      (.done r next)))))
  have leave : ChargedSegment (resumeUnitTick live) (.advance (.returned (.front hold.reserve tail)))
      (.prior (.initializer hold.reserve tail)) [] 1 := ⟨1,by decide,rfl⟩
  have J := ((E.join enter).join (before_resumed_advance live advance)).join leave
  exact ⟨parse,power,shrink,z,_,R,V,by simpa only [List.append_nil,tail,G] using J⟩

/-- A real rearmed positive monic root whose derivative is zero makes
the next contraction on the same board. There is no intervening
ordinary factor block and the same reserve reaches the next initializer. -/
theorem rearmed_pure_advance {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} (park : RepeatPark) (r : Row) (z : Board k) (out : PackedHead)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p))
    (row : r=restartRow (bankRow (p := p) O l i) (bank old)) (root : park.root=bank ys)
    (S : (ZMod p)[X]) (hm : S.Monic) (unfinished : S≠1)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys))
    (raised : S=ofDense ys^p) (pure : (ofDense ys).derivative=0)
    (s : ℕ) (sword : List Bool) (value : represented id sword=s) (ready : Ready z sword)
    (events : List Bool) (t : ℕ)
    (run : ChargedSegment (resumeRepeatTick live) start
      (park.rearmed r z out) events t) :
    let next := denseCoefficientStride p ys
    let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
    let word := flatBaseMixedProduct sword pword
    readPadded (bank next).rest=some (next.length-1,ofDense next) ∧
    ofDense ys=ofDense next^p ∧ (ofDense next).natDegree<(ofDense ys).natDegree ∧
    ∃ (b : Board k) (cap : ℕ), Ready b word ∧ represented id word=s*p ∧
      ChargedSegment (resumeUnitTick live) (.prior start)
        (.prior ({park with root:=bank next}.rearmed (restartRow r (bank ys)) b out)) events cap := by
  intro next pword word
  let keep : PublicSerialResidual.ResidualKeep := ⟨park.original,park.cap,park.spare,park.oldFactor,park.staleTag,out,⟨[],[]⟩⟩
  let hold : PureRepeatHold := ⟨park.pad,park.extra,park.serial,park.flag,park.d,park.w,keep,⟨[],[]⟩⟩
  let q := restartRow r (bank ys)
  have M : r.frame.modulus=⟨[],pword⟩ := by
    rw [row]
    exact PublicNonmonicNormalizedLower.liveModulus l (PublicNonmonicPowerIngress.mountedWidth p) p i []
  have B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
    simp [row,restartRow,bankRow,Layout.frame,cycleFrameAt,select_issue]
  have quiet : r.output.past=[] := by rw [row]; rfl
  have E := restartGuardFront_from_stride (C := C) live hold r z ys M B pure
  have T := resume_initializer_suffix live ⟨[],[]⟩ _ _ events [] t _ run
    (by simpa only [RepeatPark.rearmed,root,hold,keep] using E)
  obtain ⟨split,_⟩ := contracted_monic_packet S ys hm read raised
  let fs := ys.dropLast
  have canonical : ys=fs++[1] := split
  have fspos : fs≠[] := by
    intro no
    have single : ys=[1] := by simp [canonical,no]
    have one : ofDense ([1] : List (ZMod p))=1 := by
      ext n
      cases n <;> simp [ofDense,coeff_one]
    exact unfinished (by rw [raised,single,one,one_pow])
  have pos : 1<ys.length := by
    rw [canonical,List.length_append,List.length_singleton]
    exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero (fun h => fspos (List.length_eq_zero_iff.mp h)))
  have monic : ys[ys.length-1]?.getD 0=1 := by
    rw [canonical,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    simp
  obtain ⟨parse,power,shrink,b,cap,R,V,H⟩ := resumed_advance_on_true_guard live hold q z r.output ys
    (events++[]) _ T quiet rfl M B pos monic pure s sword value ready
  exact ⟨parse,power,shrink,b,cap,R,V,by simpa only [List.append_nil,hold,keep,q,word,next,PureRepeatHold.repark,RepeatPark.rearmed] using H⟩

/-- Proof data for the current live contraction. The controller state
is determined by its actual park and row, not by a second machine. -/
structure ResidentRound {p : ℕ} [Fact p.Prime] (k : ℕ) (s : ℕ) where
  park : RepeatPark
  board : Board k
  before : List PackedCell
  origin : Ports
  layout : Layout
  cursor : ℕ
  old : List (ZMod p)
  coeffs : List (ZMod p)
  scaleWord : List Bool
  root : park.root=bank coeffs
  read : readPadded (bank coeffs).rest=some (coeffs.length-1,ofDense coeffs)
  monic : (ofDense coeffs).Monic
  positive : 0<(ofDense coeffs).natDegree
  spent : PublicEuclidMonic.Spent p origin.fixed
  ready : Ready board scaleWord
  scale : represented id scaleWord=s
  scalePositive : 0<s

private def ResidentRound.row {p s : ℕ} [Fact p.Prime] (x : ResidentRound (p := p) k s) : Row :=
  restartRow (bankRow (p := p) x.origin x.layout x.cursor) (bank x.old)

private def ResidentRound.entry {p s : ℕ} [Fact p.Prime] {live : Lanes}
    (x : ResidentRound (p := p) k s) : ResumeRepeat C k live :=
  x.park.rearmed x.row x.board ⟨x.before,[]⟩

private noncomputable def residentFactors {p : ℕ} [Fact p.Prime] (records : List ((ZMod p)[X]×ℕ)) : (ZMod p)[X] :=
  (records.map fun a => a.1^a.2).prod

private def residentScaled {p : ℕ} [Fact p.Prime] (s : ℕ) (records : List ((ZMod p)[X]×ℕ)) :
    List ((ZMod p)[X]×ℕ) := records.map fun a => (a.1,s*a.2)

private theorem resident_weight {p : ℕ} [Fact p.Prime] (s : ℕ) (rs : List ((ZMod p)[X]×ℕ)) :
    residentFactors (residentScaled s rs) = residentFactors rs ^ s := by
  simpa only [residentFactors,residentScaled,Nat.mul_comm s] using (squarefreeScaleTagProduct rs s).symm

/-- Exactly the conditions the degree jobs need on the returned records.
Pairwise coprimality is not used by the per-record job constructor. -/
def ResidentRecordSpec {p : ℕ} [Fact p.Prime] (rs : List ((ZMod p)[X] × ℕ)) : Prop :=
  ∀ a ∈ rs, a.1.Monic ∧ Squarefree a.1 ∧ 0 < a.2

private theorem resident_spec_append {p : ℕ} [Fact p.Prime]
    {a b : List ((ZMod p)[X] × ℕ)} (A : ResidentRecordSpec a) (B : ResidentRecordSpec b) :
    ResidentRecordSpec (a++b) :=
  fun x h => (List.mem_append.mp h).elim (A x) (B x)

private theorem resident_spec_scale {p : ℕ} [Fact p.Prime] (s : ℕ)
    (spos : 0<s) {rs : List ((ZMod p)[X] × ℕ)} (R : ResidentRecordSpec rs) :
    ResidentRecordSpec (residentScaled s rs) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hm,hs,hp⟩ := R b hb
  exact ⟨hm,hs,Nat.mul_pos spos hp⟩

private theorem resident_inner_spec {p : ℕ} [Fact p.Prime] (fs : List (ZMod p)) :
    let init := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    ResidentRecordSpec inner.emitted := by
  intro init inner a ha
  exact ⟨(inner.emitted_monic a ha).1,
    (squarefreeInner_emitted_squarefree inner init.w_squarefree).1 a ha,
    initialOrdinaryTagsPositive fs a ha⟩

private theorem resident_squarefree_of_gcd_one {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (h : normalize (EuclideanDomain.gcd f f.derivative)=1) : Squarefree f := by
  have H : f.Separable := by
    rwa [normalize_eq_one, EuclideanDomain.gcd_isUnit_iff, ← separable_def] at h
  exact H.squarefree

/-- The actual idle resident stop owns the two retired packed heads for
one record receiver. This records their current state, not a paid clear. -/
def ResidentTerminalLoan (p : ℕ) [Fact p.Prime] {live : Lanes}
    (stop : ResumeUnit C k live) : Prop :=
  let ruler : WordHead := ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩
  match stop with
  | .unit (.body park _ (.write _ mu _ w)) =>
      w.mode=.done ∧ w.out.rest=[] ∧ w.count=⟨[],[]⟩ ∧ mu=ruler ∧
        (∃ b : ZMod p, park.gcd=bank [b]) ∧ w.tags=⟨(natFrame 1).reverse,[]⟩
  | .merged _ row a =>
      a.mode=.done ∧ a.out.rest=[] ∧ a.source.rest=[] ∧ a.count=⟨[],[]⟩ ∧
        row.frame.modulus=ruler
  | _ => False

/-- A common outer ceiling bounds this root and the actual retired
spare; the saved cap has one fixed field width. Pure contractions keep
both retired heads, not a smaller bound on the old spare. -/
def ResidentRound.SpareWithin {p s : ℕ} [Fact p.Prime] (x : ResidentRound (p := p) k s)
    (N : ℕ) : Prop :=
  (ofDense x.coeffs).natDegree≤N ∧ PublicEuclidChain.UnitRetiredFits p N x.park.spare x.park.cap

/-- The actual next round either returns canonical local records on the
existing fence, or hands its literal smaller successor to the same entry. -/
private def ResidentRound.Step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) : Prop :=
  ∃ (records : List ((ZMod p)[X]×ℕ)) (clock : ℕ) (events : List Bool),
    let scaled := residentScaled s records
    let before := (scaled.flatMap factorFrame).reverse++x.before
    ResidentRecordSpec records ∧
    ((∃ (stop : ResumeUnit C k live),
        ChargedSegment (resumeUnitTick (C := C) live) (.prior x.entry) stop events clock ∧
        resumeUnitOutput stop=some ⟨before,[]⟩ ∧ residentFactors scaled = ofDense x.coeffs^s ∧
          ResidentTerminalLoan p stop) ∨
    (∃ y : ResidentRound (p := p) k (s*p),
        y.before=before ∧ (ofDense y.coeffs).natDegree < (ofDense x.coeffs).natDegree ∧
        ofDense x.coeffs^s = residentFactors scaled * ofDense y.coeffs^(s*p) ∧
        ChargedSegment (resumeUnitTick (C := C) live) (.prior x.entry) (.prior y.entry) events clock ∧
        (∀ N, x.SpareWithin N → y.SpareWithin N ∧ y.old.length≤N+1 ∧
          PublicEuclidChain.UnitSpareFits p N y.row.output)))

private theorem resident_of_power {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hfpos : 0<f.natDegree) (power : f=g^p) :
    g.Monic ∧ 0<g.natDegree := by
  have E : Polynomial.expand (ZMod p) p g=f := by
    rw [power]
    simpa only [ZMod.frobenius_zmod,Polynomial.map_id] using Polynomial.map_frobenius_expand p g
  have M := (Polynomial.monic_expand_iff (Fact.out : p.Prime).pos).1 (E.symm ▸ hf)
  refine ⟨M,?_⟩
  rw [← E,Polynomial.natDegree_expand] at hfpos
  exact Nat.pos_of_ne_zero (fun Z => by simp only [Z,Nat.zero_mul,Nat.not_lt_zero] at hfpos)

private theorem resident_pure_step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (pure : (ofDense x.coeffs).derivative=0) :
    x.Step (C := C) live := by
  let F := ofDense x.coeffs
  let next := denseCoefficientStride p x.coeffs
  let word := flatBaseMixedProduct x.scaleWord (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
  have notOne : F^p≠1 := by
    intro W
    have d := congrArg natDegree W
    rw [Polynomial.natDegree_pow,natDegree_one] at d
    exact (Nat.ne_of_gt (Nat.mul_pos (Fact.out : p.Prime).pos x.positive)) d
  have entry : ChargedSegment (resumeRepeatTick (C := C) live) x.entry
      (x.park.rearmed x.row x.board ⟨x.before,[]⟩) [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨parse,power,shrink,b,t,R,V,H⟩ := rearmed_pure_advance (C := C) live x.park x.row x.board
    ⟨x.before,[]⟩ x.origin x.layout x.cursor x.old x.coeffs rfl x.root (F^p)
    (x.monic.pow p) notOne x.read rfl pure s x.scaleWord x.scale x.ready [] 0 entry
  obtain ⟨monic,pos⟩ := resident_of_power x.monic x.positive power
  let y : ResidentRound (p := p) k (s*p) :=
    ⟨{x.park with root:=bank next},b,x.before,x.origin,x.layout,x.cursor,x.coeffs,next,word,
      rfl,parse,monic,pos,x.spent,R,V,Nat.mul_pos x.scalePositive (Fact.out : p.Prime).pos⟩
  refine ⟨[],t,[],by simp [ResidentRecordSpec],Or.inr ⟨y,rfl,shrink,?_,?_,?_⟩⟩
  · change F^s=residentFactors (residentScaled s []) * ofDense next^(s*p)
    rw [show F=ofDense next^p from power,← pow_mul,Nat.mul_comm p s]
    simp [residentFactors,residentScaled]
  · simpa only [ResidentRound.entry,ResidentRound.row,y,restartRow] using H
  · intro N bound
    have D := readPadded_degree x.read
    have oldRows : y.old.length≤N+1 := by
      change x.coeffs.length≤N+1
      have root := bound.1
      omega
    exact ⟨⟨shrink.le.trans bound.1,bound.2⟩,oldRows,restartRow_oldFits (bankRow (p := p) y.origin y.layout y.cursor) y.old oldRows⟩

private theorem resident_done_single {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (stop : ResumeUnit C k live) (t : ℕ)
    (run : ChargedSegment (resumeUnitTick (C := C) live) (.prior x.entry) stop [] t)
    (squarefree : Squarefree (ofDense x.coeffs)) (loan : ResidentTerminalLoan p stop)
    (out : resumeUnitOutput stop=some ⟨(factorFrame (ofDense x.coeffs,s)).reverse++x.before,[]⟩) :
    x.Step (C := C) live := by
  have spec : ResidentRecordSpec [(ofDense x.coeffs,1)] := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact ⟨x.monic,squarefree,Nat.zero_lt_one⟩
  refine ⟨[(ofDense x.coeffs,1)],t,[],spec,Or.inl ⟨stop,run,?_,?_,loan⟩⟩
  · simpa only [residentScaled,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Nat.mul_one] using out
  · simp [residentFactors,residentScaled]

private theorem resident_ready_entry {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) :
    ChargedSegment (resumeRepeatTick (C := C) live) x.entry
      (x.park.rearmed x.row x.board ⟨x.before,[]⟩) [] 0 := ⟨0,by decide,rfl⟩

private theorem resident_singleton_step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (nonzero : (ofDense x.coeffs).derivative≠0)
    (degree : (ofDense x.coeffs).derivative.natDegree=0) :
    x.Step (C := C) live := by
  let F := ofDense x.coeffs
  obtain ⟨e,exp,_,_⟩ := x.spent
  obtain ⟨_,unit,l',i',b,_,_,_,_,_,H,output⟩ := rearmed_singleton_output (C := C) live x.park x.row x.board x.before
    x.origin x.layout x.cursor x.old x.coeffs e rfl x.root exp nonzero degree
    (F^p) (x.monic.pow p) x.read rfl s x.scaleWord x.scalePositive x.scale x.ready [] 0
    (resident_ready_entry (C := C) live x)
  have gcd : normalize (EuclideanDomain.gcd F F.derivative)=1 :=
    normalize_eq_one.mpr (isUnit_of_dvd_one
      ((EuclideanDomain.gcd_dvd_right _ _).trans (unit.dvd : F.derivative ∣ 1)))
  refine resident_done_single (C := C) live x _ _ H (resident_squarefree_of_gcd_one F gcd) ?_ output
  exact ⟨rfl,rfl,rfl,PublicNonmonicNormalizedLower.liveModulus l' _ p i' [],⟨b,rfl⟩,rfl⟩

private theorem resident_unit_step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (regular : 0<(ofDense x.coeffs).derivative.natDegree)
    (unit : normalize (EuclideanDomain.gcd (ofDense x.coeffs) (ofDense x.coeffs).derivative)=1) :
    x.Step (C := C) live := by
  let F := ofDense x.coeffs
  obtain ⟨e,exp,_,power⟩ := x.spent
  obtain ⟨split,_,_,_,_,l',i',_,_,_,_,_,H⟩ := rearmed_regular_unit_output (C := C) live x.park x.row x.board x.before
    x.origin x.layout x.cursor x.old x.coeffs e rfl x.root exp power regular unit
    (F^p) (x.monic.pow p) x.read rfl s x.scaleWord x.scalePositive x.scale x.ready [] 0
    (resident_ready_entry (C := C) live x)
  refine resident_done_single (C := C) live x _ _ H (resident_squarefree_of_gcd_one F unit) ?_ ?_
  · exact ⟨rfl,rfl,rfl,PublicNonmonicNormalizedLower.liveModulus l' _ p i' [],⟨1,rfl⟩,rfl⟩
  · rw [show ofDense x.coeffs=ofDense (x.coeffs.dropLast++[1]) from congrArg ofDense split]
    rfl

private theorem resident_done_records {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (rs : List ((ZMod p)[X]×ℕ))
    (stop : ResumeUnit C k live) (t : ℕ) (events : List Bool)
    (run : ChargedSegment (resumeUnitTick live) (.prior x.entry) stop events t)
    (out : resumeUnitOutput stop=some ⟨((residentScaled s rs).flatMap factorFrame).reverse++x.before,[]⟩)
    (spec : ResidentRecordSpec rs) (prod : residentFactors rs = ofDense x.coeffs)
    (loan : ResidentTerminalLoan p stop) : x.Step (C := C) live := by
  refine ⟨rs,t,events,spec,Or.inl ⟨stop,run,out,?_,loan⟩⟩
  rw [resident_weight,prod]

/-- The measured tag-three arm at the ordinary stop of the real resident
step. The original step still uses the same trace; the optional bound
only replaces its tag-three tail estimate, not the previously paid prefix. -/
theorem resident_ordinary_step_metered {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (regular : 0<(ofDense x.coeffs).derivative.natDegree)
    (nonunit : normalize (EuclideanDomain.gcd (ofDense x.coeffs) (ofDense x.coeffs).derivative)≠1) :
    let fs := x.coeffs.dropLast
    let f := ofDense (fs++[1])
    let ini := squarefreeInitialize p f (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner ini.w ini.c 1 ini.w_monic ini.c_monic
    let K := PublicSerialThirdContinue.laterOrdinaryStepCap p (fs.length+1) (fs.length+3)
      (fs.length*(2*(width p+1)+5))
    x.Step (C := C) live ∧
    ∃ (last : PublicSerialThirdContinue.State C k) (c : PublicSerialThirdContinue.Carry k)
      (events : List Bool) (t : ℕ),
      ChargedSegment (resumeUnitTick live) (.prior x.entry)
        (.ordinary (.ordinary x.park.pad ⟨x.before,[]⟩ last)) events t ∧
      c.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ ∧
      OrdinaryTagThreePrefix live (resumeUnitTick live) (.prior x.entry)
        (fun q => .ordinary (.ordinary x.park.pad ⟨x.before,[]⟩ q))
        ini.w ini.c last c events t (fun outer first admit =>
          t≤outer+first+admit+(PublicHigherCutoffScale.writeCost 3+1)+(fs.length+1)*K) := by
  intro fs f ini inner K
  let F := ofDense x.coeffs
  let O := rootPorts (rootPorts x.origin (bank (fs++[1]))) x.park.original
  obtain ⟨e,exp,expWidth,power⟩ := x.spent
  obtain ⟨split,_,last,c,l,i,events,t,trace,row,block,ready,shape,terminal,tagThree⟩ :=
    rearmed_regular_nonunit_ordinary (C := C) live x.park x.row x.board ⟨x.before,[]⟩
      x.origin x.layout x.cursor x.old x.coeffs e rfl x.root exp power expWidth regular nonunit
      (F^p) (x.monic.pow p) x.read rfl x.scaleWord x.ready [] 0 (resident_ready_entry (C := C) live x)
  refine ⟨?_,⟨last,c,events,t,by simpa only [List.nil_append] using trace,block,?_⟩⟩
  swap
  · rcases tagThree with early | ⟨arm,start,pre,post,outer,core,eqEv,eqCap,prep,pay⟩
    · exact Or.inl early
    rcases pay with ⟨m,n,ev₁,ev₂,first,second,stop,splitEv,splitCap,left,right,pay⟩
    rcases pay with ⟨before,entry,a,evA,admit,admission,bill,_⟩
    let W₂ := normalize (EuclideanDomain.gcd ini.w ini.c)
    let G₂ := ini.c /ₘ W₂
    let W₃ := normalize (EuclideanDomain.gcd W₂ G₂)
    let G₃ := G₂ /ₘ W₃
    have w₁ : ini.w≠1 := by
      intro one
      exact arm.1 (normalize_eq_one.mpr
        (isUnit_of_dvd_one (one ▸ EuclideanDomain.gcd_dvd_left ini.w ini.c)))
    obtain ⟨mw₂,_,mg₂,_,eq₂,_,_⟩ :=
      squarefreeFiltrationStep ini.w ini.c ini.w_monic ini.c_monic w₁
    obtain ⟨mw₃,_,mg₃,_,eq₃,_,_⟩ := squarefreeFiltrationStep W₂ G₂ mw₂ mg₂ arm.1
    have df : f.natDegree=fs.length := by
      change (ofDense (fs++[1])).natDegree=fs.length
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs 1 one_ne_zero)]
      simp
    have d₁ : ini.w.natDegree+ini.c.natDegree=fs.length := by
      rw [← Polynomial.natDegree_mul ini.w_monic.ne_zero ini.c_monic.ne_zero,ini.reconstruct,df]
    have d₂ : W₂.natDegree+G₂.natDegree=ini.c.natDegree := by
      change W₂*G₂=ini.c at eq₂
      rw [← Polynomial.natDegree_mul (show W₂.Monic from mw₂).ne_zero
        (show G₂.Monic from mg₂).ne_zero,eq₂]
    have d₃ : W₃.natDegree+G₃.natDegree=G₂.natDegree := by
      change W₃*G₃=G₂ at eq₃
      rw [← Polynomial.natDegree_mul (show W₃.Monic from mw₃).ne_zero
        (show G₃.Monic from mg₃).ne_zero,eq₃]
    have sp : max (W₃.natDegree+1) (G₃.natDegree+1)≤fs.length+1 :=
      max_le_iff.mpr ⟨by omega,by omega⟩
    have tag : 3+G₃.natDegree≤fs.length+3 := by omega
    have pm := PostMergeBudget.product_mass inner.emitted (fun a ha => (inner.emitted_monic a ha).1)
    have mass : PostMergeBudget.mass inner.emitted≤fs.length := by
      have H := congrArg natDegree inner.reconstruct
      rw [pow_one,ini.reconstruct,Polynomial.natDegree_mul pm.1.ne_zero inner.residual_monic.ne_zero,pm.2,df] at H
      omega
    have records : ∀ a ∈ inner.emitted, 0<a.1.natDegree ∧ 0<a.2 := by
      intro a ha
      obtain ⟨monic,ne⟩ := inner.emitted_monic a ha
      exact ⟨PostMergeBudget.monic_degree_pos monic ne, initialOrdinaryTagsPositive fs a ha⟩
    have extent : c.v.block.rest.length≤fs.length*(2*(width p+1)+5) := calc
      _ = (inner.emitted.flatMap factorFrame).length := congrArg (fun h : PackedHead => h.rest.length) block
      _ ≤ 2*PostMergeBudget.mass inner.emitted*(width p+1)+5*PostMergeBudget.mass inner.emitted :=
        PostMergeBudget.old_length (width p+1) rfl inner.emitted records
      _ = PostMergeBudget.mass inner.emitted*(2*(width p+1)+5) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ mass
    have bound := bill (fs.length+1) (fs.length+3) sp tag
    have step := PublicSerialThirdContinue.laterOrdinaryStepCap_mono_extent p (fs.length+1) (fs.length+3) extent
    have product := Nat.mul_le_mul (show G₃.natDegree+1≤fs.length+1 by omega) step
    refine Or.inr ⟨arm,start,pre,post,outer,core,eqEv,eqCap,prep,
      m,n,ev₁,ev₂,first,second,stop,splitEv,splitCap,left,right,
      before,entry,a,evA,admit,admission,bill,?_⟩
    change t≤outer+first+admit+(PublicHigherCutoffScale.writeCost 3+1)+(fs.length+1)*K
    change second≤admit+(PublicHigherCutoffScale.writeCost 3+1)+
      (G₃.natDegree+1)*PublicSerialThirdContinue.laterOrdinaryStepCap p (fs.length+1) (fs.length+3)
        c.v.block.rest.length at bound
    change (G₃.natDegree+1)*PublicSerialThirdContinue.laterOrdinaryStepCap p (fs.length+1)
      (fs.length+3) c.v.block.rest.length≤(fs.length+1)*K at product
    omega
  have EF : F=f := congrArg ofDense split
  have prod : residentFactors inner.emitted * inner.residual=F := by
    have H := inner.reconstruct
    rw [pow_one,ini.reconstruct] at H
    exact H.trans EF.symm
  have complete (one : inner.residual=1) : residentFactors inner.emitted=F := by
    simpa only [one,mul_one] using prod
  have modulus : c.v.keep.row.frame.modulus =
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ := by
    rw [row]
    exact PublicNonmonicNormalizedLower.liveModulus l _ p i []
  rcases shape with ⟨H,one,_,count,blank⟩ | ⟨cs,H,Cword,residual,owned⟩
  · have T : ChargedSegment (resumeUnitTick (C := C) live) (.prior x.entry)
        (.ordinary (.ordinary x.park.pad ⟨x.before,[]⟩ (.innerComplete c))) events t := by
      simpa only [List.nil_append,H] using trace
    obtain ⟨z,_,paid⟩ := finish_resumed_ordinary live x.park.pad x.before c s x.scaleWord
      x.scalePositive x.scale ready blank inner.emitted (initialOrdinaryTagsPositive fs) block count events t T
    exact resident_done_records live x inner.emitted _ _ events paid rfl
      (resident_inner_spec fs) (complete one) ⟨rfl,rfl,rfl,rfl,modulus⟩
  · have T : ChargedSegment (resumeUnitTick (C := C) live) (.prior x.entry)
        (.ordinary (.ordinary x.park.pad ⟨x.before,[]⟩ (.innerDone c))) events t := by
      simpa only [List.nil_append,H] using trace
    by_cases empty : cs=[]
    · have kept : c.v.keep.nextC=bank ([1] : List (ZMod p)) := by simpa only [empty,List.nil_append] using Cword
      have one : inner.residual=1 := by
        rw [← residual,empty,List.nil_append]
        ext j
        cases j <;> simp [ofDense,coeff_one]
      obtain ⟨z,bits,_,_,paid⟩ := finish_resumed_exhausted live x.park.pad x.before c s x.scaleWord
        x.scalePositive x.scale ready kept (terminal H) inner.emitted (initialOrdinaryTagsPositive fs) block events t T
      exact resident_done_records live x inner.emitted _ _ events paid rfl
        (resident_inner_spec fs) (complete one) ⟨rfl,rfl,rfl,rfl,modulus⟩
    · obtain ⟨exit,Y,retWord,retPair,spare⟩ := owned empty
      obtain ⟨parse,hpow,deg,b,bits,cap,_,R,V,paid⟩ :=
        resumed_advance_on_inner_done live x.park.pad ⟨x.before,[]⟩ c O l i fs cs empty row exit Y Cword
          retWord retPair s x.scaleWord x.scalePositive x.scale ready events t T residual block
      let ys := denseCoefficientStride p (cs++[1])
      let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
      let word := flatBaseMixedProduct x.scaleWord pword
      have M : (ofDense ys).Monic := (resident_of_power inner.residual_monic
        (Nat.lt_of_le_of_lt (Nat.zero_le _) deg) hpow).1
      have n1 : ofDense ys≠1 := by
        intro E
        have one : ofDense (cs++[1])=1 := residual.trans (by rw [hpow,E,one_pow])
        have d := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)
        rw [one,natDegree_one,List.length_append,List.length_singleton,Nat.add_sub_cancel] at d
        exact empty (List.length_eq_zero_iff.mp d.symm)
      have pos : 0<(ofDense ys).natDegree := by
        by_contra! h
        exact n1 (Polynomial.eq_one_of_monic_natDegree_zero M (Nat.eq_zero_of_le_zero h))
      have dvd : inner.residual ∣ f := inner.residual_dvd.trans ⟨ini.w,((mul_comm ini.c ini.w).trans ini.reconstruct).symm⟩
      have dec : (ofDense ys).natDegree < F.natDegree := by
        rw [EF]
        exact deg.trans_le (Polynomial.natDegree_le_of_dvd dvd (PublicSquarefreeDivision.monic_dense fs).ne_zero)
      let y : ResidentRound (p := p) k (s*p) :=
        ⟨RepeatPark.ofCarry c (bank ys),b,
          ((residentScaled s inner.emitted).flatMap factorFrame).reverse++x.before,
          O,l,i,cs++[1],ys,word,rfl,parse,M,pos,x.spent,R,V,
          Nat.mul_pos x.scalePositive (Fact.out : p.Prime).pos⟩
      have sameRow : y.row=residualSource c.v := by
        simp only [ResidentRound.row,y,residualSource,restartRow,row,Cword,O,fs]
      refine ⟨inner.emitted,cap,events,resident_inner_spec fs,Or.inr ⟨y,rfl,dec,?_,?_,?_⟩⟩
      · change F^s=residentFactors (residentScaled s inner.emitted) * ofDense ys^(s*p)
        rw [← prod,hpow,mul_pow,← pow_mul,Nat.mul_comm p s,resident_weight]
      · unfold ResidentRound.entry
        rw [sameRow]
        simpa only [y,ResidentRound.entry,RepeatPark.rearmed,List.reverse_nil,List.nil_append,List.append_nil,residentScaled,ys,inner,ini,f,fs]
          using paid
      · intro N bound
        have degree : F.natDegree=fs.length := by
          rw [EF,show f=ofDense (fs++[1]) from rfl,
            ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero)]
          simp
        have oldDegree := ofDense_degree (cs++[1])
          (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)
        rw [residual,List.length_append,List.length_singleton,Nat.add_sub_cancel] at oldDegree
        have residualBound : inner.residual.natDegree≤F.natDegree := by
          rw [EF]
          exact Polynomial.natDegree_le_of_dvd dvd (PublicSquarefreeDivision.monic_dense fs).ne_zero
        have oldPrefix : cs.length≤N := by
          rw [← oldDegree]
          exact residualBound.trans bound.1
        have oldRows : y.old.length≤N+1 := by
          change (cs++[1]).length≤N+1
          simpa only [List.length_append,List.length_singleton] using Nat.add_le_add_right oldPrefix 1
        exact ⟨⟨dec.le.trans bound.1,spare.mono (degree ▸ bound.1)⟩,oldRows,
          restartRow_oldFits (bankRow (p := p) y.origin y.layout y.cursor) y.old oldRows⟩

private theorem resident_ordinary_step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) (regular : 0<(ofDense x.coeffs).derivative.natDegree)
    (nonunit : normalize (EuclideanDomain.gcd (ofDense x.coeffs) (ofDense x.coeffs).derivative)≠1) :
    x.Step (C := C) live :=
  (resident_ordinary_step_metered (C := C) live x regular nonunit).1

/-- One step of the real resident squarefree controller. Analytic guards
select only a proof branch. Execution goes through the existing literal
initializer, and each continuation has strictly smaller degree. -/
theorem resident_round_step {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) : x.Step (C := C) live := by
  by_cases pure : (ofDense x.coeffs).derivative=0
  · exact resident_pure_step live x pure
  by_cases constant : (ofDense x.coeffs).derivative.natDegree=0
  · exact resident_singleton_step live x pure constant
  have regular : 0<(ofDense x.coeffs).derivative.natDegree := Nat.pos_of_ne_zero constant
  by_cases unit : normalize (EuclideanDomain.gcd (ofDense x.coeffs) (ofDense x.coeffs).derivative)=1
  · exact resident_unit_step live x regular unit
  exact resident_ordinary_step live x regular unit

/-- Every authenticated positive resident input reaches actual final
packed output. The induction is on the degree of the literal next root;
events and paid segments are concatenated on the same controller. -/
theorem resident_round_finishes {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) :
    ∃ (rs : List ((ZMod p)[X]×ℕ)) (stop : ResumeUnit C k live) (t : ℕ) (events : List Bool),
      ChargedSegment (resumeUnitTick live) (.prior x.entry) stop events t ∧
      resumeUnitOutput stop=some ⟨(rs.flatMap factorFrame).reverse++x.before,[]⟩ ∧
      residentFactors rs = ofDense x.coeffs^s ∧ ResidentRecordSpec rs ∧ ResidentTerminalLoan p stop := by
  generalize E : (ofDense x.coeffs).natDegree=d
  induction d using Nat.strong_induction_on generalizing s x with
  | ind d ih =>
    obtain ⟨localRs,clock,events,spec,reply⟩ := resident_round_step (C := C) live x
    let scaled := residentScaled s localRs
    rcases reply with ⟨stop,trace,out,product,loan⟩ | ⟨y,fence,shrink,factor,trace,_⟩
    · exact ⟨scaled,stop,clock,events,trace,out,product,resident_spec_scale s x.scalePositive spec,loan⟩
    · have hlt : (ofDense y.coeffs).natDegree<d := by rw [← E]; exact shrink
      obtain ⟨tail,stop,cost,rest,finish,output,product,restSpec,loan⟩ :=
        ih (ofDense y.coeffs).natDegree hlt y rfl
      refine ⟨scaled++tail,stop,clock+cost,events++rest,trace.join finish,?_,?_,
        resident_spec_append (resident_spec_scale s x.scalePositive spec) restSpec,loan⟩
      · simpa only [List.flatMap_append,List.reverse_append,List.append_assoc,fence,scaled] using output
      · rw [residentFactors,List.map_append,List.prod_append,← residentFactors,← residentFactors,product]
        exact factor.symm

/-- Feed the actual paid rearm receipt to the finite resident driver.
Only this entry charges the real gate; subsequent rounds start at the
literal live initializer. This does not claim a uniform bound on the clock. -/
theorem resident_finishes_from_returned {p s : ℕ} [Fact p.Prime] (live : Lanes)
    (x : ResidentRound (p := p) k s) {start : RepeatAdvance C k live} (events : List Bool) (t : ℕ)
    (run : ChargedSegment (repeatAdvanceTick live) start
      (.returned (x.park.reenter x.row x.board ⟨x.before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)) events t) :
    ∃ (rs : List ((ZMod p)[X]×ℕ)) (stop : ResumeUnit C k live) (cost : ℕ) (tail : List Bool),
      ChargedSegment (resumeUnitTick live) (.prior (.prior start)) stop (events++tail) ((t+1)+cost) ∧
      resumeUnitOutput stop=some ⟨(rs.flatMap factorFrame).reverse++x.before,[]⟩ ∧
      residentFactors rs = ofDense x.coeffs^s ∧ ResidentRecordSpec rs ∧ ResidentTerminalLoan p stop := by
  obtain ⟨rs,stop,cost,tail,finish,output,ident,spec,loan⟩ := resident_round_finishes (C := C) live x
  have P := before_resume_unit live (resume_rearmed_prefix live x.park run)
  exact ⟨rs,stop,cost,tail,P.join finish,output,ident,spec,loan⟩

/-- Starting from the existing literal raw nonunit rearm, the resident
loop produces a packed list reconstructing the normalized input.
The initial ordinary and first contracted decisions are explicit;
this statement makes no uniform clock or full factored-output claim. -/
theorem serial_raw_resident_reconstructs {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start : ContractedOrdinary C k live := rawContractedOrdinaryStart modulus raw a b work
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k) (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let out := (residualKeep old.v).block
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      out=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad out last) events cap ∧
      (inner.residual≠1 → ∃ (rs : List ((ZMod p)[X]×ℕ)) (stop : ResumeUnit C k live)
        (paid : ℕ) (tail : List Bool),
        ChargedSegment (resumeUnitTick live) (.prior (.prior (.merge (.prior true start))))
          stop (events++tail) paid ∧
        resumeUnitOutput stop=some ⟨(rs.flatMap factorFrame).reverse,[]⟩ ∧
        residentFactors rs = ofDense (pre'++[1]) ∧ ResidentRecordSpec rs ∧ ResidentTerminalLoan p stop) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,c,l,i,events,cap,origin,earlier,rootEq,prior,row,unfinished⟩ :=
    serial_raw_first_repeat_rearm live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  let out := (residualKeep old.v).block
  refine ⟨e,r₀,old,fs,last,events,cap,origin,earlier,rootEq,prior,?_⟩
  intro ongoing
  obtain ⟨cs,cpos,row',parse,power,degree,_,_,_,_,z,bits,fourth,hBits,hFourth,_,ready,value,stack,depth,H⟩ :=
    unfinished ongoing
  let ys := denseCoefficientStride p (cs++[1])
  let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
  let update := flatBaseMixedProduct pword pword
  let park : RepeatPark := ⟨c.m.pad,c.extra,c.m.wire,c.m.flag,c.m.d,c.m.w,c.v.keep.row.output,
    c.v.keep.b,c.v.keep.spare,c.v.z,c.v.tags,bank ys⟩
  let before := out.rest.reverse++out.past
  let first := residentScaled p inner.emitted
  have P : p.Prime := Fact.out
  have monic : (ofDense ys).Monic := (resident_of_power inner.residual_monic
    (Nat.lt_of_le_of_lt (Nat.zero_le _) degree) power).1
  have pos : 0<(ofDense ys).natDegree := by
    by_contra! h
    have one := Polynomial.eq_one_of_monic_natDegree_zero monic (Nat.eq_zero_of_le_zero h)
    exact ongoing (by rw [power,one,one_pow])
  have spent : PublicEuclidMonic.Spent p kept.fixed := by
    obtain ⟨_,_,_,_,folded,len,_⟩ := origin
    exact ⟨e,rfl,len,folded⟩
  let x : ResidentRound (p := p) k (p^2) :=
    ⟨park,z,(first.flatMap factorFrame).reverse++before,kept,l,i,cs++[1],ys,update,rfl,parse,
      monic,pos,spent,ready,value,pow_pos P.pos _⟩
  have R : x.row=residualSource c.v := row'.symm
  obtain ⟨clock,_,exactRun⟩ := H
  have startRun : ChargedSegment (repeatAdvanceTick live) (.merge (.prior true start))
      (.returned (x.park.reenter x.row x.board ⟨x.before,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)) events clock := by
    rw [R]
    exact ⟨clock,le_rfl,exactRun⟩
  obtain ⟨rs,stop,cost,tail,finish,output,ident,spec,loan⟩ := resident_finishes_from_returned live x events clock startRun
  let f := ofDense (pre'++[1])
  have fpos : 0<f.natDegree := by
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept pre' (1 : ZMod p) one_ne_zero)]
    simpa [pre',PublicQuotientRaw.normPrefix] using (show 0<pre.length by omega)
  have semPower : sem.residual=F^p := by
    obtain ⟨_,power',_,_⟩ := squarefreeResidual_contract p (PublicSquarefreeDivision.monic_dense pre') fpos init sem
    rw [show F=Polynomial.contract p sem.residual from rootEq]
    exact power'
  have original : residentFactors sem.emitted * sem.residual=f := by
    have K := sem.reconstruct
    rw [pow_one,init.reconstruct] at K
    exact K
  have contracted : residentFactors inner.emitted * inner.residual=F := by
    have K := inner.reconstruct
    rw [pow_one,next.reconstruct] at K
    exact K
  refine ⟨(sem.emitted++first)++rs,stop,_,tail,finish,?_,?_,
    resident_spec_append
      (resident_spec_append (resident_inner_spec pre') (resident_spec_scale p P.pos (resident_inner_spec fs)))
      spec,loan⟩
  · have Hout : before=(sem.emitted.flatMap factorFrame).reverse := by
      change (residualKeep old.v).block.rest.reverse++(residualKeep old.v).block.past=_
      rw [earlier]
      simp only [List.append_nil]
      rfl
    simpa only [x,Hout,List.flatMap_append,List.reverse_append,List.append_assoc] using output
  · have prodAppend (a b : List ((ZMod p)[X]×ℕ)) :
      residentFactors (a++b)=residentFactors a*residentFactors b := by
        simp only [residentFactors,List.map_append,List.prod_append]
    have ident' : residentFactors rs = ofDense ys^(p^2) := ident
    rw [prodAppend,prodAppend,show residentFactors first=residentFactors inner.emitted^p from resident_weight _ _,
      ident',Nat.pow_two,pow_mul]
    rw [mul_assoc, ← power, ← mul_pow,contracted,← semPower]
    exact original


namespace ResidentReceive

open PublicSerialResidualContinue.PackedRecordRelay
open PublicRemainderSettle (Wipe)

/-- Exactly the active loans of this suffix. The source is the old global
output head; neither the other terminal tapes nor a copy of the global
output are available as extra workspace. -/
structure Loan where
  ruler : ReceiveOne.Ruler
  source : PackedHead
  metadata : PackedHead
  denseBank : PackedHead
  count : WordHead

private def fencedLoan (r : ReceiveOne.Ruler) (source metadata denseBank : PackedHead)
    (count : WordHead) : Option Loan :=
  match source.rest,count.past,count.rest with
  | [],[],[] => some ⟨r,source,metadata,denseBank,count⟩
  | _,_,_ => none

/-- Select only an actual idle writer/relay. Unit lends its old tag and
gcd; merged lends the parked tag and the spent local source. Neither
packed loan is required to be blank at this switch. -/
def loans {live : Lanes} : ResumeUnit C k live → Option Loan
  | .unit (.body park _ (.write _ mu _ a)) =>
    match a.mode with
    | .done => fencedLoan ⟨mu,park.flag⟩ a.out a.tags park.gcd a.count
    | _ => none
  | .merged park row a =>
    match a.mode with
    | .done => fencedLoan ⟨row.frame.modulus,park.flag⟩ a.out park.staleTag a.source a.count
    | _ => none
  | _ => none

private theorem loans_idle (live : Lanes) (stop : ResumeUnit C k live) (a : Loan)
    (h : loans stop=some a) : resumeUnitTick live stop=(stop,[]) := by
  cases stop with
  | unit u =>
    cases u with
    | body park b w =>
      cases w with
      | write pad mu guide w =>
        cases E : w.mode <;> simp [loans,E] at h
        simp [resumeUnitTick,repeatUnitTick,MountedPrimeBlock.tick,
          PublicSquarefreeBlockCodec.Writer.tickMode,E]
      | _ => cases h
    | _ => cases h
  | merged park row w =>
    cases E : w.mode <;> simp [loans,E] at h
    simp [resumeUnitTick,PackedRecordRelay.tick,E]
  | _ => cases h

private theorem loans_exact {p : ℕ} [Fact p.Prime] {live : Lanes} (stop : ResumeUnit C k live)
    (h : ResidentTerminalLoan p stop) :
    ∃ a : Loan, loans stop=some a ∧ a.count=⟨[],[]⟩ ∧
      a.ruler.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      some a.source=resumeUnitOutput stop := by
  cases stop with
  | unit u =>
    cases u with
    | body park b w =>
      cases w with
      | write pad mu guide w =>
        simp only [ResidentTerminalLoan] at h
        obtain ⟨mode,fence,count,muEq,_,_⟩ := h
        refine ⟨⟨⟨mu,park.flag⟩,w.out,w.tags,park.gcd,w.count⟩,?_,count,muEq,?_⟩
        · simp [loans,fencedLoan,mode,fence,count]
        · simp [resumeUnitOutput,mode]
      | _ => cases h
    | _ => cases h
  | merged park row w =>
    simp only [ResidentTerminalLoan] at h
    obtain ⟨mode,fence,_,count,muEq⟩ := h
    refine ⟨⟨⟨row.frame.modulus,park.flag⟩,w.out,park.staleTag,w.source,w.count⟩,
      ?_,count,muEq,?_⟩
    · simp [loans,fencedLoan,mode,fence,count]
    · simp [resumeUnitOutput,mode]
  | _ => cases h

private theorem rulerLow {p : ℕ} [Fact p.Prime] (r : ReceiveOne.Ruler)
    (h : r.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩) :
    (r.modulus.rest.head? == some false)=decide (p=2) := by
  rw [h]
  change (some (low p) == some false)=decide (p=2)
  obtain hp | hp := (Fact.out : p.Prime).eq_two_or_odd
  · subst p
    rfl
  · have ne : p≠2 := by omega
    simp [low,hp,ne]

private def wipeStart (a : PackedHead) : Wipe PackedCell :=
  ⟨.seek,a.past,a.rest⟩

private def wipeDone (a : Wipe PackedCell) : Bool :=
  match a.mode with | .done => true | _ => false

private def clearCost (a : PackedHead) : ℕ :=
  (a.rest.length+1)+(a.rest.length+a.past.length+1)

def Loan.inletCost (a : Loan) : ℕ :=
  1+clearCost a.metadata+1+clearCost a.denseBank+1+(a.source.past.length+1)

/-- During a wipe the other packed loan is parked in its literal state.
After the second wipe they have separate uses, metadata and dense bank. -/
inductive State (C k : ℕ) (live : Lanes) where
  | prior (s : ResumeUnit C k live)
  | wiping (second : Bool) (r : ReceiveOne.Ruler)
      (source other : PackedHead) (count : WordHead) (w : Wipe PackedCell)
  | rewind (r : ReceiveOne.Ruler) (source metadata denseBank : PackedHead) (count : WordHead)
  | reading (s : ReceiveOne.Machine)
  | empty (r : ReceiveOne.Ruler) (source metadata denseBank : PackedHead) (count : WordHead)

/-- Continue the same resident run. Clear the two retired heads, then
move the global cursor left once. All subsequent cursor moves belong to
the existing one-record reader, not to another global seek. -/
def tick (live : Lanes) : State C k live → State C k live × List Bool
  | .prior s =>
    match loans s with
    | some a => (.wiping false a.ruler a.source a.denseBank a.count (wipeStart a.metadata),[])
    | none => let q := resumeUnitTick live s; (.prior q.1,q.2)
  | .wiping second r source other count w =>
    if wipeDone w then
      let cleared : PackedHead := ⟨w.past,w.rest⟩
      if second then (.rewind r source other cleared count,[])
      else (.wiping true r source cleared count (wipeStart other),[])
    else
      let q := PublicRemainderSettle.wipeTick w
      (.wiping second r source other count q.1,q.2)
  | .rewind r source metadata denseBank count =>
    match source.past with
    | c::cs => (.rewind r ⟨cs,c::source.rest⟩ metadata denseBank count,[])
    | [] =>
      match source.rest with
      | [] => (.empty r source metadata denseBank count,[])
      | _::_ => (.reading (ReceiveOne.start r source metadata denseBank count),[])
  | .reading s => let q := ReceiveOne.step s; (.reading q.1,q.2)
  | s@(.empty ..) => (s,[])

private theorem before_loans (live : Lanes) {start stop : ResumeUnit C k live}
    {events : List Bool} {clock : ℕ}
    (H : ChargedSegment (resumeUnitTick live) start stop events clock) :
    ChargedSegment (tick live) (.prior start) (.prior stop) events clock := by
  let test (s : ResumeUnit C k live) := (loans s).isSome
  have idle (s : ResumeUnit C k live) (h : test s=true) : resumeUnitTick live s=(s,[]) := by
    cases E : loans s with
    | none => simp [test,E] at h
    | some a => exact loans_idle live s a E
  have go (s : ResumeUnit C k live) (h : test s=false) :
      tick live (.prior s)=(.prior (resumeUnitTick live s).1,(resumeUnitTick live s).2) := by
    cases E : loans s with
    | none => simp only [tick,E]
    | some _ => simp [test,E] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test (resumeUnitTick live)
    (tick live) State.prior idle go n start stop events N
  exact ⟨j,hj.trans hn,J⟩

private theorem cleared (live : Lanes) (second : Bool) (r : ReceiveOne.Ruler)
    (source other a : PackedHead) (count : WordHead) :
    ChargedSegment (tick (C := C) (k := k) live)
      (.wiping second r source other count (wipeStart a))
      (.wiping second r source other count ⟨.done,[],[]⟩) [] (clearCost a) := by
  have idle (w : Wipe PackedCell) (h : wipeDone w=true) : PublicRemainderSettle.wipeTick w=(w,[]) := by
    rcases w with ⟨mode,ps,rs⟩
    cases mode <;> first | rfl | cases h
  have go (w : Wipe PackedCell) (h : wipeDone w=false) :
      tick (C := C) (k := k) live (.wiping second r source other count w)=
        (.wiping second r source other count (PublicRemainderSettle.wipeTick w).1,(PublicRemainderSettle.wipeTick w).2) := by
    simp [tick,h]
  exact PublicHigherCutoffFourth.before_switch wipeDone PublicRemainderSettle.wipeTick (tick live)
    (State.wiping second r source other count) idle go (clearCost a) (wipeStart a) ⟨.done,[],[]⟩ []
    (PublicRemainderSettle.wipe_from_split a.past a.rest)

private theorem rewind_to_reader (live : Lanes) (r : ReceiveOne.Ruler)
    (metadata denseBank : PackedHead) (count : WordHead) (ps rs : List PackedCell)
    (nonempty : ps.reverse++rs≠[]) :
    execute (tick (C := C) (k := k) live) (ps.length+1)
      (.rewind r ⟨ps,rs⟩ metadata denseBank count) =
      (.reading (ReceiveOne.start r ⟨[],ps.reverse++rs⟩ metadata denseBank count),[]) := by
  induction ps generalizing rs with
  | nil =>
    cases rs with
    | nil => exact (nonempty rfl).elim
    | cons c cs => rfl
  | cons c ps ih =>
    rw [List.length_cons,execute.eq_2]
    change execute (tick live) (ps.length+1) (.rewind r ⟨ps,c::rs⟩ metadata denseBank count) = _
    have H := ih (c::rs) (by simp)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using H

private theorem on_reader (live : Lanes) (s : ReceiveOne.Machine) (n : ℕ) :
    execute (tick (C := C) (k := k) live) n (.reading s) =
      let q := execute ReceiveOne.step n s
      (.reading q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem one (live : Lanes) {s z : State C k live} (h : tick live s=(z,[])) :
    ChargedSegment (tick live) s z [] 1 :=
  ⟨1,le_rfl,by simp [execute,h]⟩

/-- First record of the *same* successful resident run. There is one
terminal switch, two paid clears, and one global rewind. The reader
leaves the suffix on the same global head and the metadata/dense data
on the two real loans. No further packet is read here. -/
theorem mounted {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start stop : ResumeUnit C k live} {events : List Bool} {clock : ℕ}
    (run : ChargedSegment (resumeUnitTick live) start stop events clock)
    (owned : ResidentTerminalLoan p stop) (g : (ZMod p)[X]) (m : ℕ) (tail : List PackedCell)
    (out : resumeUnitOutput stop=some ⟨(factorFrame (g,m)++tail).reverse,[]⟩) :
    let cs := dense g
    ∃ a : Loan, loans stop=some a ∧
      ChargedSegment (tick live) (.prior start)
        (.reading (.done a.ruler ⟨(natFrame m++natFrame cs.length).reverse,[]⟩
          ⟨(factorFrame (g,m)).reverse,tail⟩ (bank cs) ⟨[],[]⟩))
        events (clock+(a.inletCost+ReceiveOne.cost (decide (p=2)) m cs)) := by
  intro cs
  let packed := factorFrame (g,m)++tail
  obtain ⟨a,choice,count,modulus,source⟩ := loans_exact stop owned
  have src : a.source=⟨packed.reverse,[]⟩ := Option.some.inj (source.trans out)
  have nonempty : packed≠[] := by simp [packed,factorFrame,natFrame,packet]
  let r := a.ruler
  let blank : PackedHead := ⟨[],[]⟩
  let zeroCount : WordHead := ⟨[],[]⟩
  have inlet : tick live (.prior stop)=
      (.wiping false r a.source a.denseBank a.count (wipeStart a.metadata),[]) := by
    simp only [tick,choice,r]
  have first : tick (C := C) (k := k) live (.wiping false r a.source a.denseBank a.count ⟨.done,[],[]⟩)=
      (.wiping true r a.source blank a.count (wipeStart a.denseBank),[]) := rfl
  have second : tick (C := C) (k := k) live (.wiping true r a.source blank a.count ⟨.done,[],[]⟩)=
      (.rewind r a.source blank blank a.count,[]) := rfl
  have rewind : ChargedSegment (tick (C := C) (k := k) live) (.rewind r a.source blank blank a.count)
      (.reading (ReceiveOne.start r ⟨[],packed⟩ blank blank zeroCount)) [] (a.source.past.length+1) := by
    rw [src,count]
    refine ⟨packed.reverse.length+1,le_rfl,?_⟩
    have H := rewind_to_reader (C := C) (k := k) live r blank blank zeroCount packed.reverse []
      (by simpa only [List.reverse_reverse,List.append_nil] using nonempty)
    simpa only [List.reverse_reverse,List.append_nil] using H
  have prep := ((((one live inlet).join (cleared live false r a.source a.denseBank a.metadata a.count)).join
    (one live first)).join (cleared live true r a.source blank a.denseBank a.count)).join
      ((one live second).join rewind)
  obtain ⟨n,hn,N⟩ := ReceiveOne.mounted r (rulerLow r modulus) g m [] tail
  have read : ChargedSegment (tick (C := C) (k := k) live)
      (.reading (ReceiveOne.start r ⟨[],packed⟩ blank blank zeroCount))
      (.reading (.done r ⟨(natFrame m++natFrame cs.length).reverse,[]⟩
        ⟨(factorFrame (g,m)).reverse,tail⟩ (bank cs) ⟨[],[]⟩))
      [] (ReceiveOne.cost (decide (p=2)) m cs) := by
    refine ⟨n,hn,?_⟩
    rw [on_reader,N]
    simp only [List.append_nil]
    rfl
  refine ⟨a,choice,?_⟩
  simpa only [Loan.inletCost,Nat.add_assoc,List.append_nil] using
    (before_loans live run).join (prep.join read)

end ResidentReceive


namespace RegularUnitSquare

open PublicSerialResidualContinue.PackedRecordRelay
open PublicHigherNormalizeRows (Row)
open PublicEuclidMonic.Prep (seedBits)
open PublicRemainderSecond (Workspace)
open PublicRemainderDecision (Compare Tag compareTick)
open PublicRemainderSettle (Wipe)
open PublicSerialResidualCross (SerialPark)

/-- Exact complement of the old p ruler and the two reader loans.
The three additional packed heads are those of the regular unit reply. -/
structure UnitHold where
  row : PublicSerialIngress.PureOnceBlockRowHold
  guide : List Cell
  rowOutput : PackedHead
  dividend : PackedHead
  target : PackedHead
  divisor : PackedHead
  oldFactor : WordHead

private def UnitHold.restore (h : UnitHold) (modulus : WordHead) : Row :=
  ⟨⟨h.row.roles,h.row.tapes,modulus,h.row.multiplier,h.guide,h.row.here⟩,
    h.row.master,h.row.input,h.rowOutput,h.row.fixed⟩

structure RecordHold where
  flag : Bool
  metadata : PackedHead
  suffix : PackedHead

inductive SeedPosition where | low | linear | square

private def SeedPosition.next : SeedPosition → Option SeedPosition
  | .low => some .linear
  | .linear => some .square
  | .square => none

private def SeedPosition.first : SeedPosition → Bool
  | .square => true
  | _ => false

inductive SeedPhase where
  | write (pos : SeedPosition) (first : Bool)
  | backRuler (pos : SeedPosition)
  | backPacket
  | done
  | bad

structure Seed where
  phase : SeedPhase
  row : Row
  dividend : PackedHead

private def withMod (r : Row) (b : WordHead) : Row :=
  {r with frame := {r.frame with modulus := b}}

/-- Append three fixed coefficient rows using the actual ruler to
measure each word. Restore the same ruler after each row, and restore the
single output lane before issuing the existing physical comparison. -/
def seedTick (s : Seed) : Seed × List Bool :=
  let p := s.row.frame.modulus
  let x := s.dividend
  let t : Seed :=
    match s.phase with
    | .write j first =>
      match p.rest,x.rest with
      | a::as,[] => ⟨.write j false,withMod s.row ⟨a::p.past,as⟩,
          ⟨.data (first && j.first)::x.past,[]⟩⟩
      | [],[] => {s with phase := .backRuler j,dividend := ⟨.sep::x.past,[]⟩}
      | _,_ => {s with phase := .bad}
    | .backRuler j =>
      match p.past with
      | a::as => {s with row := withMod s.row ⟨as,a::p.rest⟩}
      | [] =>
        match j.next with
        | some i => {s with phase := .write i true}
        | none => {s with phase := .backPacket}
    | .backPacket =>
      match x.past with
      | a::as => {s with dividend := ⟨as,a::x.rest⟩}
      | [] => {s with phase := .done}
    | .done | .bad => s
  (t,[])

/-- Only consume the real regular initializer reply, before the old
unit writer gate. In particular the singleton inlet is not selected. -/
private def regularEntry {live : Lanes} :
    ResumeRepeat C k live → Option (ResumeUnit C k live)
  | .initializer reserve s@(.quotient _ _ (.emit (.unit _ _))) =>
      some (.unit (.prior (.front reserve s)))
  | _ => none

private def startReader {live : Lanes} :
    ResumeUnit C k live → Option (UnitHold × ResidentReceive.State C k live)
  | s@(.unit (.body park _ (.write _ _ guide _))) =>
    match ResidentReceive.loans s with
    | some a => some
        (⟨park.row,guide,park.contracted,park.reserve,park.spareTarget,park.spareDivisor,park.inverse⟩,
         .wiping false a.ruler a.source a.denseBank a.count ⟨.seek,a.metadata.past,a.metadata.rest⟩)
    | none => none
  | _ => none

inductive State (C k : ℕ) (live : Lanes) where
  | prior (s : ResumeRepeat C k live)
  | unit (s : ResumeUnit C k live)
  | receive (h : UnitHold) (s : ResidentReceive.State C k live)
  | seed (h : RecordHold) (g : PackedHead) (w : Workspace) (b : WordHead) (s : Seed)
  | compare (h : RecordHold) (r : Row) (w : Workspace) (b : WordHead) (s : Compare)
  | capture (h : RecordHold) (s : PublicEuclidRotation.State)
  | reduce (h : RecordHold) (s : PublicRemainderCycle.State)
  | smaller (h : RecordHold) (r : Row) (g x : PackedHead) (w : Workspace) (b : WordHead)

/-- Continue the original regular-unit observation once. Reader outputs
are moved out together, and the same dense packet is the divisor. -/
def tick (live : Lanes) : State C k live → State C k live × List Bool
  | .prior s =>
    match regularEntry s with
    | some u => (.unit u,[])
    | none => let q := resumeRepeatTick live s; (.prior q.1,q.2)
  | .unit s =>
    match startReader s with
    | some (h,v) => (.receive h v,[])
    | none => let q := resumeUnitTick live s; (.unit q.1,q.2)
  | .receive h (.reading (.done r metadata suffix g count)) =>
    (.seed ⟨r.flag,metadata,suffix⟩ g ⟨h.target,h.divisor,count⟩ h.oldFactor
      ⟨.write .low true,h.restore r.modulus,h.dividend⟩,[])
  | .receive h s => let q := ResidentReceive.tick live s; (.receive h q.1,q.2)
  | .seed h g w b s =>
    match s.phase with
    | .done => (.compare h s.row w b ⟨.forward,s.dividend,g⟩,[])
    | _ => let q := seedTick s; (.seed h g w b q.1,q.2)
  | .compare h r w b s =>
    match s.mode with
    | .done .smaller => (.smaller h r s.divisor s.word w b,[])
    | .done .again =>
      (.capture h (.wiping ⟨.seek,b.past,b.rest⟩ ⟨r,s.word,s.divisor,w⟩),[])
    | _ => let q := compareTick s; (.compare h r w b q.1,q.2)
  | .capture h (.started s) => (.reduce h s,[])
  | .capture h s => let q := PublicEuclidRotation.tick s; (.capture h q.1,q.2)
  | .reduce h s => let q := PublicRemainderCycle.tick s; (.reduce h q.1,q.2)
  | z@(.smaller ..) => (z,[])

/-- Only genuine completed exact residue boundaries have a readout.
The source suffix and metadata are still the literal receiver outputs. -/
def output {live : Lanes} : State C k live → Option (RecordHold × Row × PackedHead × PackedHead × Workspace × WordHead)
  | .smaller h r g x w b => some (h,r,g,x,w,b)
  | .reduce h (.done (.ready .smaller r g x b w)) | .reduce h (.done (.zero r g x b w)) =>
      some (h,r,g,x,w,b)
  | _ => none

@[simp] private theorem withMod_twice (r : Row) (a b : WordHead) :
    withMod (withMod r a) b=withMod r b := rfl
@[simp] private theorem withMod_self (r : Row) : withMod r r.frame.modulus=r := by
  cases r with | mk f _ _ _ _ => cases f; rfl

private theorem nextExact {A : Type} {step : A → A × List Bool} {a b : A}
    (h : step a=(b,[])) (n : ℕ) :
    execute step (n+1) a=execute step n b := by simp only [execute.eq_2,h,List.nil_append]

private theorem seedJoin {a b c : Seed} {m n : ℕ}
    (h : execute seedTick m a=(b,[])) (j : execute seedTick n b=(c,[])) :
    execute seedTick (m+n) a=(c,[]) := by simp only [execute_add,h,j,List.nil_append]

private theorem seed_forward (j : SeedPosition) (first : Bool) (r : Row)
    (ps bs : List Bool) (os : List PackedCell) :
    execute seedTick (bs.length+1) ⟨.write j first,withMod r ⟨ps,bs⟩,⟨os,[]⟩⟩ =
      (⟨.backRuler j,withMod r ⟨bs.reverse++ps,[]⟩,
        ⟨(packet (seedBits (first && j.first) bs.length)).reverse++os,[]⟩⟩,[]) := by
  induction bs generalizing ps os first with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,nextExact (show
      seedTick ⟨.write j first,withMod r ⟨ps,a::as⟩,⟨os,[]⟩⟩ =
      (⟨.write j false,withMod r ⟨a::ps,as⟩,⟨.data (first && j.first)::os,[]⟩⟩,[]) from rfl)]
    simpa [seedBits,packet,List.reverse_cons,List.reverse_append,List.append_assoc]
      using ih false (a::ps) (.data (first && j.first)::os)

private def following (j : SeedPosition) : SeedPhase :=
  match j.next with | some i => .write i true | none => .backPacket

private theorem seed_ruler_back (j : SeedPosition) (r : Row) (ps rs : List Bool) (x : PackedHead) :
    execute seedTick (ps.length+1) ⟨.backRuler j,withMod r ⟨ps,rs⟩,x⟩ =
      (⟨following j,withMod r ⟨[],ps.reverse++rs⟩,x⟩,[]) := by
  induction ps generalizing rs with
  | nil => cases j <;> rfl
  | cons a as ih =>
    rw [List.length_cons,nextExact (show seedTick ⟨.backRuler j,withMod r ⟨a::as,rs⟩,x⟩ =
      (⟨.backRuler j,withMod r ⟨as,a::rs⟩,x⟩,[]) from rfl)]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::rs)

private theorem seed_packet_back (r : Row) (ps rs : List PackedCell) :
    execute seedTick (ps.length+1) ⟨.backPacket,r,⟨ps,rs⟩⟩ =
      (⟨.done,r,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,nextExact (show seedTick ⟨.backPacket,r,⟨a::as,rs⟩⟩ =
      (⟨.backPacket,r,⟨as,a::rs⟩⟩,[]) from rfl)]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::rs)

private theorem seed_row (j : SeedPosition) (r : Row) (bs : List Bool) (os : List PackedCell) :
    execute seedTick ((bs.length+1)+(bs.length+1))
      ⟨.write j true,withMod r ⟨[],bs⟩,⟨os,[]⟩⟩ =
      (⟨following j,withMod r ⟨[],bs⟩,⟨(packet (seedBits j.first bs.length)).reverse++os,[]⟩⟩,[]) := by
  have H := seed_forward j true r [] bs os
  simp only [List.append_nil,Bool.true_and] at H
  have K := seed_ruler_back j r bs.reverse [] ⟨(packet (seedBits j.first bs.length)).reverse++os,[]⟩
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at K
  exact seedJoin H K

private theorem seedCanonical (b : Bool) (n : ℕ) (pos : 0<n) :
    seedBits b n=canonicalBits n (bitN b) := by
  have length (a : Bool) (k : ℕ) : (seedBits a k).length=k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [seedBits,ih]
  have value (a : Bool) (k : ℕ) :
      represented id (seedBits a k)=if k=0 then 0 else bitN a := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [seedBits,represented,ih,bitN]
  have fit : bitN b<2^n := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos k
      cases b with
      | false => simp [bitN]
      | true =>
        change 1 < 2^k*2
        omega
  apply sameBits
  · rw [length,canonicalBits_length]
  · rw [value,ite_eq_right (Nat.ne_of_gt pos),readCanonicalBits _ _ fit]

def seedCost (width : ℕ) : ℕ := 9*(width+1)+1

private theorem seed_exact {p : ℕ} [Fact p.Prime] (r : Row)
    (modulus : r.frame.modulus=
      ⟨[],canonicalBits (PublicRemainderCycle.mountedWidth p) p⟩) :
    execute seedTick (seedCost (PublicRemainderCycle.mountedWidth p))
      ⟨.write .low true,r,⟨[],[]⟩⟩ =
      (⟨.done,r,bank ([0,0,1] : List (ZMod p))⟩,[]) := by
  let w := PublicRemainderCycle.mountedWidth p
  let mod := canonicalBits w p
  let z := packet (canonicalBits w 0)
  let a := packet (canonicalBits w 1)
  have wp : 0<w := by
    change 0<rawWidth p+1
    omega
  have mlen : mod.length=w := canonicalBits_length _ _
  have K : withMod r ⟨[],mod⟩=r := by rw [← modulus,withMod_self]
  have H₀ := seed_row .low r mod []
  have H₁ := seed_row .linear r mod z.reverse
  have H₂ := seed_row .square r mod ((z++z).reverse)
  simp only [mlen,SeedPosition.first,seedCanonical false w wp,seedCanonical true w wp,bitN,
    following,SeedPosition.next,List.append_nil,← List.reverse_append,K,Bool.false_eq_true,ite_false,ite_true] at H₀ H₁ H₂
  have H₃ := seed_packet_back r (z++z++a).reverse []
  have len : (z++z++a).length=3*(w+1) := by
    simp [z,a,packet,canonicalBits_length]
    omega
  simp only [List.length_reverse,len,List.reverse_reverse,List.append_nil] at H₃
  have bankEq : (bank ([0,0,1] : List (ZMod p)))=⟨[],z++z++a⟩ := by
    simp [bank,paddedCoefficients,framedWords,PublicNonmonicPowerIngress.padded_word,
      z,a,w,PublicRemainderCycle.mountedWidth,PublicRemainderSecond.mountedWidth,List.append_assoc,
      ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  rw [bankEq]
  have clocks : ((w+1+(w+1))+(w+1+(w+1)))+(w+1+(w+1))+(3*(w+1)+1) = seedCost w := by
    unfold seedCost
    omega
  have Run := seedJoin (seedJoin (seedJoin H₀ H₁) H₂) H₃
  rw [clocks] at Run
  exact Run

private theorem transport {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (test : A → Bool) (wrap : A → B)
    (idle : ∀ a, test a=true → f a=(a,[]))
    (go : ∀ a, test a=false → g (wrap a)=(wrap (f a).1,(f a).2))
    {a b : A} {ev : List Bool} {t : ℕ} (H : ChargedSegment f a b ev t) :
    ChargedSegment g (wrap a) (wrap b) ev t := by
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test f g wrap idle go n a b ev E
  exact ⟨j,hj.trans hn,J⟩

private theorem once (live : Lanes) {a b : State C k live} (h : tick live a=(b,[])) :
    ChargedSegment (tick live) a b [] 1 :=
  ⟨1,le_rfl,by simp [execute,h]⟩

private theorem prior_lift (live : Lanes) {a b : ResumeRepeat C k live}
    {ev : List Bool} {t : ℕ} (H : ChargedSegment (resumeRepeatTick live) a b ev t) :
    ChargedSegment (tick live) (.prior a) (.prior b) ev t := by
  refine transport (resumeRepeatTick live) (tick live) (fun u => (regularEntry u).isSome)
    State.prior ?_ ?_ H
  · intro s hs
    cases s with
    | prior _ => cases hs
    | initializer q s =>
      cases s with
      | quotient pad h s =>
        cases s with
        | emit s => cases s <;> first | rfl | cases hs
        | _ => cases hs
      | _ => cases hs
  · intro s hs
    cases E : regularEntry s with
    | none => simp only [tick,E]
    | some _ => simp [E] at hs

private theorem startReader_loans {live : Lanes} {s : ResumeUnit C k live}
    {x : UnitHold × ResidentReceive.State C k live} (h : startReader s=some x) :
    ∃ a, ResidentReceive.loans s=some a := by
  cases s with
  | unit u =>
    cases u with
    | body park b w =>
      cases w with
      | write pad mu guide w =>
        cases E : ResidentReceive.loans (.unit (.body park b (.write pad mu guide w)) : ResumeUnit C k live) with
        | none => simp [startReader,E] at h
        | some a => exact ⟨a,rfl⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem unit_lift (live : Lanes) {a b : ResumeUnit C k live}
    {ev : List Bool} {t : ℕ} (H : ChargedSegment (resumeUnitTick live) a b ev t) :
    ChargedSegment (tick live) (.unit a) (.unit b) ev t := by
  refine transport (resumeUnitTick live) (tick live) (fun u => (startReader u).isSome)
    State.unit ?_ ?_ H
  · intro s hs
    cases K : startReader s with
    | none => simp [K] at hs
    | some x =>
      obtain ⟨a,E⟩ := startReader_loans K
      exact ResidentReceive.loans_idle live s a E
  · intro s hs
    cases E : startReader s with
    | none => simp only [tick,E]
    | some _ => simp [E] at hs

private def received {live : Lanes} : ResidentReceive.State C k live → Bool
  | .reading (.done ..) => true
  | _ => false

private theorem receive_lift (live : Lanes) (h : UnitHold)
    {a b : ResidentReceive.State C k live} {ev : List Bool} {t : ℕ}
    (H : ChargedSegment (ResidentReceive.tick live) a b ev t) :
    ChargedSegment (tick live) (.receive h a) (.receive h b) ev t := by
  refine transport (ResidentReceive.tick live) (tick live) received (State.receive h) ?_ ?_ H
  · intro s hs
    cases s with
    | reading s => cases s <;> first | rfl | cases hs
    | _ => cases hs
  · intro s hs
    cases s with
    | reading s => cases s <;> first | rfl | cases hs
    | _ => rfl

private theorem seed_lift (live : Lanes) (h : RecordHold) (g : PackedHead)
    (w : Workspace) (b : WordHead) {a z : Seed} {t : ℕ}
    (H : execute seedTick t a=(z,[])) :
    ChargedSegment (tick (C := C) (k := k) live) (.seed h g w b a) (.seed h g w b z) [] t := by
  let done (s : Seed) : Bool := match s.phase with | .done => true | _ => false
  refine transport seedTick (tick live) done (State.seed h g w b) ?_ ?_ ⟨t,le_rfl,H⟩
  · rintro ⟨phase,_,_⟩ hs
    cases phase <;> first | rfl | cases hs
  · rintro ⟨phase,_,_⟩ hs
    cases phase <;> first | rfl | cases hs

private theorem compare_lift (live : Lanes) (h : RecordHold) (r : Row)
    (w : Workspace) (b : WordHead) {a z : Compare} {t : ℕ}
    (H : execute compareTick t a=(z,[])) :
    ChargedSegment (tick (C := C) (k := k) live) (.compare h r w b a) (.compare h r w b z) [] t := by
  let done (s : Compare) : Bool := match s.mode with | .done _ => true | _ => false
  refine transport compareTick (tick live) done (State.compare h r w b) ?_ ?_ ⟨t,le_rfl,H⟩
  · rintro ⟨mode,_,_⟩ hs
    cases mode <;> first | rfl | cases hs
  · rintro ⟨mode,_,_⟩ hs
    cases mode <;> first | rfl | cases hs

private theorem capture_lift (live : Lanes) (h : RecordHold) {a b : PublicEuclidRotation.State}
    {t : ℕ} (H : ChargedSegment PublicEuclidRotation.tick a b [] t) :
    ChargedSegment (tick (C := C) (k := k) live) (.capture h a) (.capture h b) [] t := by
  let done (s : PublicEuclidRotation.State) : Bool := match s with | .started _ => true | _ => false
  refine transport PublicEuclidRotation.tick (tick live) done (State.capture h) ?_ ?_ H
  · intro s hs
    cases s <;> first | rfl | cases hs
  · intro s hs
    cases s <;> first | rfl | cases hs

private theorem on_cycle (live : Lanes) (h : RecordHold) (n : ℕ) (s : PublicRemainderCycle.State) :
    execute (tick (C := C) (k := k) live) n (.reduce h s) =
      let q := execute PublicRemainderCycle.tick n s
      (.reduce h q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem clear_factor (r : Row) (x g : PackedHead) (w : Workspace) (b : WordHead) :
    let h : PublicEuclidRotation.WipeHold := ⟨r,x,g,w⟩
    ChargedSegment PublicEuclidRotation.tick (.wiping ⟨.seek,b.past,b.rest⟩ h)
      (PublicEuclidRotation.afterWipe ⟨.done,[],[]⟩ h) []
      (((b.rest.length+1)+(b.rest.length+b.past.length+1))+1) := by
  intro h
  let done (s : Wipe Bool) : Bool := match s.mode with | .done => true | _ => false
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick done
    (fun s => .wiping s h) (fun s => PublicEuclidRotation.afterWipe s h)
    ?_ ?_ ?_ _ _ _ [] (PublicRemainderSettle.wipe_from_split b.past b.rest) rfl
  all_goals
    rintro ⟨mode,_,_⟩ hs
    cases mode <;> first | rfl | cases hs

/-- Zero is the genuine erased remainder tape; otherwise this is the
literal canonical remainder parser receipt. -/
def ResidueHead {p : ℕ} [Fact p.Prime] (x : PackedHead) (v : (ZMod p)[X]) : Prop :=
  (v=0 ∧ x=⟨[],[]⟩) ∨ ∃ n, x.past=[] ∧ readPadded x.rest=some (n,v)

private theorem literalX2 {p : ℕ} [Fact p.Prime] :
    ofDense ([0,0,1] : List (ZMod p)) = (X : (ZMod p)[X])^2 := by
  ext j
  change ([0,0,1] : List (ZMod p))[j]?.getD 0=((X : (ZMod p)[X])^2).coeff j
  rw [coeff_X_pow]
  rcases j with _ | _ | _ | j <;> simp

def RowRetained (start stop : Row) : Prop :=
  stop.input=start.input ∧ stop.output=start.output ∧ stop.master=start.master ∧
  stop.fixed=start.fixed ∧ stop.frame.modulus=start.frame.modulus

private theorem padded_append {p : ℕ} [Fact p.Prime] (a b : List (ZMod p)) :
    paddedCoefficients (a++b)=paddedCoefficients a++paddedCoefficients b := by
  simp [paddedCoefficients,framedWords,List.flatMap_append]

private theorem padded_last {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    paddedCoefficients [a]=packet (canonicalBits (PublicRemainderCycle.mountedWidth p) a.val) := by
  change packet (rawWord a++[false])++[] = _
  rw [PublicNonmonicPowerIngress.padded_word,List.append_nil]
  rfl

private theorem padded_fence {p : ℕ} [Fact p.Prime] (xs : List (ZMod p)) (hn : xs≠[]) :
    ∃ prior, paddedCoefficients xs=prior++[.sep] := by
  rcases List.eq_nil_or_concat xs with h | ⟨pre,a,e⟩
  · exact (hn h).elim
  · have H : xs=pre++[a] := by simpa only [List.concat_eq_append] using e
    refine ⟨paddedCoefficients pre++(canonicalBits (PublicRemainderCycle.mountedWidth p) a.val).map PackedCell.data,?_⟩
    rw [H,padded_append,padded_last,packet,List.append_assoc]

private theorem finish_regular_square {p : ℕ} [Fact p.Prime] (live : Lanes)
    (h : RecordHold) (O : Ports) (l : Layout) (i : ℕ) (hist : List Bool)
    (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (b : WordHead) (g : (ZMod p)[X]) (monic : g.Monic) (degree : 2≤g.natDegree) :
    let r := bankRow (p := p) O l i
    let G := bank (dense g)
    let w := PublicRemainderSecond.blank
    ∃ stop : State C k live, ∃ t rr x currentFactor,
      ChargedSegment (tick live)
        (.seed h G w b ⟨.write .low true,r,⟨[],[]⟩⟩) stop [] t ∧
      output stop=some (h,rr,G,x,w,currentFactor) ∧ RowRetained r rr ∧
      ResidueHead x (((X : (ZMod p)[X])^2) %ₘ g) := by
  intro r G w
  let W := PublicRemainderCycle.mountedWidth p
  let x := bank ([0,0,1] : List (ZMod p))
  let pword := canonicalBits W p
  have rmod : r.frame.modulus=⟨[],pword⟩ :=
    PublicNonmonicNormalizedLower.liveModulus l W p i []
  have seed := seed_lift (C := C) (k := k) live h G w b (seed_exact r rmod)
  have routing : tick (C := C) (k := k) live (.seed h G w b ⟨.done,r,x⟩)=
      (.compare h r w b ⟨.forward,x,G⟩,[]) := rfl
  have first := seed.join (once live routing)
  let d := dense g
  have dlen : d.length=g.natDegree+1 := by simp [d,dense]
  have span : (x.rest.length < G.rest.length) ↔ 2<g.natDegree := by
    change (paddedCoefficients ([0,0,1] : List (ZMod p))).length <
      (paddedCoefficients d).length ↔ _
    rw [PublicRemainderFinite.paddedSpan,PublicRemainderFinite.paddedSpan,dlen]
    change 3*(W+1)<(g.natDegree+1)*(W+1) ↔ _
    rw [Nat.mul_lt_mul_right (by omega : 0<W+1)]
    omega
  have cmp := PublicRemainderDecision.compare_exact x.rest G.rest
  change execute compareTick _ ⟨.forward,x,G⟩ =
    (⟨.done (if x.rest.length<G.rest.length then .smaller else .again),x,G⟩,[]) at cmp
  by_cases large : 2<g.natDegree
  · simp only [ite_eq_left (span.mpr large)] at cmp
    have read := compare_lift (C := C) (k := k) live h r w b cmp
    have done : tick (C := C) (k := k) live (.compare h r w b ⟨.done .smaller,x,G⟩)=
        (.smaller h r G x w b,[]) := rfl
    refine ⟨_,_,r,x,b,(first.join read).join (once live done),rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    have small : ((X : (ZMod p)[X])^2).degree < g.degree := by
      rw [degree_eq_natDegree (pow_ne_zero _ X_ne_zero),degree_eq_natDegree monic.ne_zero]
      simpa only [natDegree_X_pow,Nat.cast_lt] using large
    rw [(modByMonic_eq_self_iff monic).2 small]
    refine Or.inr ⟨2,rfl,?_⟩
    simpa [x,bank,literalX2] using readPadded_padded ([0,0,1] : List (ZMod p))
      (PublicHigherDerivativeTrim.canonical_kept [0,0] 1 one_ne_zero)
  · simp only [ite_eq_right (fun h => large (span.mp h))] at cmp
    have eqDegree : g.natDegree=2 := by omega
    obtain ⟨gs,gshape⟩ := PublicSquarefreeGcd.leading_one_words d
      (by simpa only [d,ofDense_dense] using monic)
      (by rw [dlen]; simp only [d,ofDense_dense,Nat.add_sub_cancel])
    have glen : gs.length=2 := by
      rw [gshape,List.length_append,List.length_singleton,eqDegree] at dlen
      omega
    have gsem : ofDense (gs++[1])=g := by rw [← gshape]; exact ofDense_dense g
    have gpos : gs≠[] := by intro e; rw [e,List.length_nil] at glen; omega
    let one : WordHead := PublicQuotientComplete.oneWord p
    have oneN : (canonicalBits W ((1 : ZMod p).val)).length=W := canonicalBits_length _ _
    have oneNZ : canonicalBits W ((1 : ZMod p).val)≠[] := by
      intro E
      rw [E,List.length_nil] at oneN
      change 0=rawWidth p+1 at oneN
      omega
    obtain ⟨preCells,lastSep⟩ := padded_fence gs gpos
    have cellsG : G=⟨[],(preCells++[.sep])++packet (canonicalBits W ((1 : ZMod p).val))⟩ := by
      change bank d=_
      rw [gshape]
      change (⟨[],paddedCoefficients (gs++[1])⟩ : PackedHead)=_
      rw [padded_append,padded_last,lastSep]
    let entry : PublicRemainderCycle.State := .upstream (.ready .again r G x one w)
    let started : PublicRemainderCycle.State := .running (PublicRemainderCycle.body r G x one w)
    have cmpRun := compare_lift (C := C) (k := k) live h r w b cmp
    have rotateGate : tick (C := C) (k := k) live (.compare h r w b ⟨.done .again,x,G⟩)=
        (.capture h (.wiping ⟨.seek,b.past,b.rest⟩ ⟨r,x,G,w⟩),[]) := rfl
    have erase := clear_factor r x G w b
    have cap := PublicEuclidRotation.captured_inlet r x w preCells
      (canonicalBits W ((1 : ZMod p).val)) oneNZ
    dsimp only at erase cap
    rw [← cellsG] at cap
    change ChargedSegment PublicEuclidRotation.tick
      (PublicEuclidRotation.afterWipe ⟨.done,[],[]⟩ ⟨r,x,G,w⟩)
      (.inlet entry) [] _ at cap
    have launch := PublicEuclidRotation.launch_cycle r G x one w
    have rotate := capture_lift (C := C) (k := k) live h ((erase.join cap).join launch)
    have ready : tick (C := C) (k := k) live (.capture h (.started started))=
        (.reduce h started,[]) := rfl
    let q : PublicRemainderFinite.Front p := ⟨l,i,[],[0,0],1⟩
    have hasReceipt : Nonempty (PublicRemainderFinite.Receipt 3 1 entry
        O.word O.fixed O.original O.normalized G (1 : ZMod p) ((X : (ZMod p)[X])^2) g) := by
      have F := PublicRemainderFinite.finite_from_again O.word O.fixed O.original O.normalized
        hist spent gs (1 : ZMod p) gpos one_ne_zero q (by simpa only [q,List.length_cons,List.length_nil] using glen.symm)
        (by exact one_ne_zero)
      have rows : q.rows=([0,0,1] : List (ZMod p)) := rfl
      have bankEq : (⟨[],paddedCoefficients (gs++[1])⟩ : PackedHead)=G := by
        rw [← gshape]
        rfl
      have e : PublicRemainderCycle.State.upstream (q.inlet O.word O.fixed O.original O.normalized
          G (1 : ZMod p))=entry := by
        dsimp only [PublicRemainderFinite.Front.inlet]
        rw [rows]
        rfl
      simpa only [rows,literalX2,gsem,eqDegree,natDegree_X_pow,Nat.sub_self,Nat.zero_add,
        List.length_cons,List.length_nil,bankEq,e] using F
    obtain ⟨F⟩ := hasReceipt
    have stepExec : execute PublicRemainderCycle.tick (PublicRemainderFinite.passBudget p 3) entry=(F.final,[]) := by
      simpa only [one_mul] using F.at_budget
    let capClock := PublicRemainderFinite.passBudget p 3
    have cpos : 0<capClock := by
      simp only [capClock,PublicRemainderFinite.passBudget,PublicRemainderCycle.cutCost]
      omega
    have go : PublicRemainderCycle.tick entry=(started,[]) := rfl
    have actual : execute PublicRemainderCycle.tick (capClock-1) started=(F.final,[]) := by
      have same : capClock=capClock-1+1 := by omega
      change execute PublicRemainderCycle.tick capClock entry=(F.final,[]) at stepExec
      rw [same,nextExact go] at stepExec
      exact stepExec
    have terminal : ChargedSegment (tick (C := C) (k := k) live)
        (.reduce h started) (.reduce h F.final) [] (capClock-1) :=
      ⟨_,le_rfl,by rw [on_cycle,actual]⟩
    have done := ((((first.join cmpRun).join (once live rotateGate)).join rotate).join (once live ready)).join terminal
    have congruence : g ∣ (X : (ZMod p)[X])^2-F.value := by
      simpa only [one_pow,map_one,mul_one] using F.scaled
    have small : F.value.degree<g.degree := by
      by_cases Z : F.value=0
      · simpa only [Z,degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr monic.ne_zero)
      · rw [degree_eq_natDegree Z,degree_eq_natDegree monic.ne_zero]
        exact_mod_cast F.smaller
    have residue : (X : (ZMod p)[X])^2 %ₘ g=F.value :=
      (modByMonic_eq_of_dvd_sub monic congruence).trans ((modByMonic_eq_self_iff monic).2 small)
    let rr := bankRow (p := p) O F.layout F.last
    have row : RowRetained r rr :=
      ⟨rfl,rfl,rfl,rfl,(PublicNonmonicNormalizedLower.liveModulus F.layout W p F.last []).trans rmod.symm⟩
    rcases F.observed with ⟨zero,eq⟩ | ⟨_,pre,a,an,eq,parse⟩
    · refine ⟨_,_,rr,⟨[],[]⟩,one,done,?_,row,Or.inl ⟨residue.trans zero,rfl⟩⟩
      rw [eq]
      rfl
    · refine ⟨_,_,rr,bank (pre++[a]),one,done,?_,row,Or.inr ⟨pre.length,rfl,?_⟩⟩
      · rw [eq]; rfl
      · simpa only [residue,bank] using parse

/-- The suffix of the actual observed regular-unit initializer, not an
entry accepting arbitrary finished unit heads. The prior segment is the
one produced by the existing rearmed initializer. The first record may
be in the older output preCells; its literal location is proof data. -/
theorem mounted {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : ResumeRepeat C k live} {events : List Bool} {clock : ℕ}
    (pad : Bool) (v : SerialPark k) (original : PackedHead) (before : List PackedCell)
    (O : Ports) (l : Layout) (i : ℕ) (fs : List (ZMod p)) (b : WordHead)
    (s : ℕ) (sword : List Bool) (spos : 0<s) (value : represented id sword=s)
    (ready : Ready v.z sword) (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (run : let R := rootPorts O (bank (fs++[1]))
      let r := PublicQuotientUnit.unitSaved R l i fs b
      ChargedSegment (resumeRepeatTick live) start
        (.initializer ⟨[],[]⟩ (.quotient pad (v,original,⟨before,[]⟩)
          (.emit (.unit r ⟨[],[]⟩)))) events clock)
    (g : (ZMod p)[X]) (m : ℕ) (tail : List PackedCell) (gm : g.Monic) (degree : 2≤g.natDegree)
    (first : before.reverse++factorFrame (ofDense (fs++[1]),s)=factorFrame (g,m)++tail) :
    let R := rootPorts O (bank (fs++[1]))
    let D := bank (dense g)
    let h : RecordHold := ⟨v.flag,⟨(natFrame m++natFrame (dense g).length).reverse,[]⟩,
      ⟨(factorFrame (g,m)).reverse,tail⟩⟩
    ∃ stop : State C k live, ∃ t rr x currentFactor,
      ChargedSegment (tick live) (.prior start) stop events t ∧
      output stop=some (h,rr,D,x,PublicRemainderSecond.blank,currentFactor) ∧
      RowRetained (bankRow (p := p) R l i) rr ∧
      ResidueHead x (((X : (ZMod p)[X])^2) %ₘ g) := by
  intro R D h
  let r := PublicQuotientUnit.unitSaved R l i fs b
  let q : RestartInitializer C k live :=
    .quotient pad (v,original,⟨before,[]⟩) (.emit (.unit r ⟨[],[]⟩))
  let observed : ResumeRepeat C k live := .initializer ⟨[],[]⟩ q
  let u : RepeatUnit C k live := .prior (.front ⟨[],[]⟩ q)
  let park := repeatUnitPark pad v original ⟨[],[]⟩ r
  let oldOutput : PackedHead := ⟨(factorFrame (ofDense (fs++[1]),s)).reverse++before,[]⟩
  let writer : Writer.State := ⟨.done,r.x,⟨(natFrame 1).reverse,[]⟩,r.work.coefficient,oldOutput⟩
  obtain ⟨z,_,_,_,n,hn,N⟩ := mounted_repeat_unit (C := C) live pad v original ⟨[],[]⟩ before
    R l i fs b s sword spos value ready
  let last : ResumeUnit C k live :=
    .unit (.body park z (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left writer))
  have enter : tick live (.prior observed)=(.unit (.unit u),[]) := rfl
  have U : ChargedSegment (resumeUnitTick live) (.unit u) last [] _ :=
    ⟨n,hn,by rw [on_resume_unit]; exact congrArg (fun z => (ResumeUnit.unit z.1,z.2)) N⟩
  have begin := ((prior_lift live run).join (once live enter)).join (unit_lift live U)
  have out : resumeUnitOutput last=some ⟨(factorFrame (g,m)++tail).reverse,[]⟩ := by
    change some oldOutput=_
    have E := congrArg List.reverse first
    simpa only [List.reverse_append,List.reverse_reverse,oldOutput] using
      congrArg (fun w : List PackedCell => some (⟨w,[]⟩ : PackedHead)) E
  have owned : ResidentTerminalLoan p last :=
    ⟨rfl,rfl,rfl,PublicNonmonicNormalizedLower.liveModulus l _ p i [],⟨1,rfl⟩,rfl⟩
  have zeroRun : ChargedSegment (resumeUnitTick live) last last [] 0 := ⟨0,le_rfl,rfl⟩
  obtain ⟨a,picked,j,hj,J⟩ := ResidentReceive.mounted live zeroRun owned g m tail out
  let ruler : ReceiveOne.Ruler := ⟨r.row.frame.modulus,v.flag⟩
  let actual : ResidentReceive.Loan :=
    ⟨ruler,oldOutput,writer.tags,park.gcd,writer.count⟩
  have readPick : ResidentReceive.loans last=some actual := rfl
  have same : a=actual := Option.some.inj (picked.symm.trans readPick)
  subst a
  let hold : UnitHold :=
    ⟨park.row,r.row.frame.left,park.contracted,park.reserve,park.spareTarget,park.spareDivisor,park.inverse⟩
  let readStart : ResidentReceive.State C k live :=
    .wiping false ruler oldOutput park.gcd writer.count ⟨.seek,writer.tags.past,writer.tags.rest⟩
  let readDone : ResidentReceive.State C k live :=
    .reading (.done ruler h.metadata h.suffix D ⟨[],[]⟩)
  have baseGate : ResidentReceive.tick live (.prior last)=(readStart,[]) := by
    simp only [ResidentReceive.tick,readPick]
    rfl
  have dispatch : tick live (.unit last)=(.receive hold readStart,[]) := by
    simp only [tick,startReader,last,readPick]
    rfl
  have reader : ChargedSegment (ResidentReceive.tick live) readStart readDone []
      (actual.inletCost+ReceiveOne.cost (decide (p=2)) m (dense g)) := by
    cases j with
    | zero => cases J
    | succ j =>
      refine ⟨j,by omega,?_⟩
      simpa only [execute.eq_2,baseGate,List.nil_append] using J
  have seeded : tick live (.receive hold readDone)=
      (.seed h D PublicRemainderSecond.blank b ⟨.write .low true,r.row,⟨[],[]⟩⟩,[]) := by
    cases v
    rfl
  obtain ⟨stop,t,rr,x,currentFactor,finish,readout,row,exactValue⟩ :=
    finish_regular_square (C := C) (k := k) live h R l i hist spent b g gm degree
  exact ⟨stop,_,rr,x,currentFactor,by
    simpa only [List.append_nil] using
      ((((begin.join (once live dispatch)).join (receive_lift live hold reader)).join
        (once live seeded)).join finish),readout,row,exactValue⟩

end RegularUnitSquare

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag
