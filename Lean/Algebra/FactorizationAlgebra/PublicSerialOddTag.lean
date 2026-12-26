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

/-- The count/body relay is shared with the binary path; only the tag
transaction is replaced. The modulus stays resident across all records. -/
theorem append_list {k p : ℕ} [Fact p.Prime] (b : Board k) (pword : List Bool)
    (value : represented id pword=p) (R : Ready b pword)
    (rs : List ((ZMod p)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (before : List PackedCell) :
    let source := rs.flatMap factorFrame
    let scaled := (rs.map (fun x => (x.1,p*x.2))).flatMap factorFrame
    ∃ z, Ready z pword ∧ z.stack=b.stack ∧ z.depth=b.depth ∧
      ChargedSegment (PackedRecordRelay.tick tagTick)
        ⟨.between,⟨.load none,b⟩,⟨[],source⟩,⟨before,[]⟩,⟨[],[]⟩⟩
        ⟨.done,⟨.load none,z⟩,⟨source.reverse,[]⟩,⟨scaled.reverse++before,[]⟩,⟨[],[]⟩⟩
        [] (PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) rs) := by
  let ok (s : Context k) : Prop :=
    s.phase=.load none ∧ Ready s.board pword ∧ s.board.stack=b.stack ∧ s.board.depth=b.depth
  have H := PackedRecordRelay.append_records tagTick ok (fun m => p*m)
    (fun m => 1+tagCost p m pword.length) ?_ rs tags ⟨.load none,b⟩
    ⟨rfl,R,rfl,rfl⟩ [] before
  · intro source scaled
    obtain ⟨⟨ph,z⟩,⟨phase,hz,stack,depth⟩,E⟩ := H
    cases phase
    exact ⟨z,hz,stack,depth,by simpa only [List.append_nil,source,scaled] using E⟩
  · rintro ⟨ph,c⟩ ⟨phase,hc,stack,depth⟩ m positive past tail out
    cases phase
    obtain ⟨z,hz,zstack,zdepth,E⟩ := append_tag c p m pword (Fact.out : Nat.Prime p).pos
      positive value hc past tail out ⟨[],[]⟩
    exact ⟨⟨.load none,z⟩,⟨rfl,hz,zstack.trans stack,zdepth.trans depth⟩,E⟩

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
    ∃ b bits, Ready b pword ∧ b.stack=c.m.z.stack ∧ b.depth=c.m.z.depth ∧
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
  obtain ⟨bits,b,_,R,_,_,stack,depth,P⟩ := Prep.mounted_exact r c.m.z pword source retained blank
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
  exact ⟨z,bits,R',zstack.trans stack,zdepth.trans depth,
    by simpa only [List.append_nil,park,r] using (((((A.join B).join D).join E).join F).join G)⟩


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
      let pword := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p
      let scaled := (inner.emitted.map (fun x => (x.1,p*x.2))).flatMap factorFrame
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧ F=Polynomial.contract p sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start
        (.ordinary old.m.pad (residualKeep old.v).block last) events cap ∧
      (last=.innerComplete carry → inner.residual=1 ∧ ∃ z bits, Ready z pword ∧
        z.stack=carry.m.z.stack ∧ z.depth=carry.m.z.depth ∧
        ChargedSegment (contractedOddTick live) (.prior start)
          (.relay (parkOdd old.m.pad carry) carry.v.keep.row
            ⟨.done,⟨.load none,z⟩,⟨(inner.emitted.flatMap factorFrame).reverse,[]⟩,
              ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) events
          (((cap+1)+Prep.cost C pword bits+1)+(before.length+1)+
            PackedRecordRelay.appendCost (fun m => 1+tagCost p m pword.length) inner.emitted)) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,carry,l,i,events,cap,origin,earlier,root,run,row,blocks,retained,shape⟩ :=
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
    exact ⟨residual,contracted_complete_odd odd live old.m.pad (residualKeep old.v).block carry kept l i
      (sem.emitted.flatMap factorFrame) inner.emitted (initialOrdinaryTagsPositive fs) events cap
      run row earlier blocks count retained blank⟩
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
    obtain ⟨z,bits,R,S,D,old⟩ := contracted_complete_odd P live pad earlier c O l i before rs
      tags [] 0 idle row prev localWord count retained blank
    have first : contractedOddTick live (.prior stop)=(scaleOddStart pad earlier c,[]) := by
      simp [contractedOddTick,oddInlet,scaleOddStart,stop,low]
    have H := replaceGate (ContractedScale.odd (C := C) (k := k) (live := live))
      (new := contractedScaleTick live) (fun _ => rfl) first (start := ContractedScale.prior stop)
      (by simp [contractedScaleTick,stop,low]) (by intro h; cases h) old
    exact ⟨z,bits,R,S,D,by
      simpa only [List.append_nil,Nat.add_assoc,Nat.zero_add] using front.join H⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialOddTag
