import FactorizationAlgebra.PublicHigherLeadingInverse
import PrimeFieldFactorization.RadixOutputWindow

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherNormalizeRows

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicLinearOutput (Rest parked restore same_frame)
open ConductorLiveAccumulation (Layout Product productTick productCost)
open ResultReissue (exponentFold powerBudget)

inductive Direction where | load | emit
inductive Phase where | forward (d : Direction) | back | done | malformed

structure Transfer where
  phase : Phase
  word : WordHead
  input : PackedHead
  output : PackedHead
  guide : List Cell

private def bad (s : Transfer) : Transfer × List Bool := ({s with phase := .malformed},[])

/-- Reversible local head movement around a fixed-length word. A load
overwrites occupied cells in place and leaves the original cursor after
the consumed delimiter. An emit writes the real word to the old blank
packet output lane. The borrowed guide restores the arithmetic cursor
without scanning its arbitrary historical prefix. -/
def transferTick (s : Transfer) : Transfer × List Bool :=
  match s.phase with
  | .done | .malformed => (s,[])
  | .forward .load =>
    match s.word.rest,s.input.rest with
    | _::bs,.data a::xs =>
      ({s with word := s.word.advance a bs,input := ⟨.data a::s.input.past,xs⟩,guide := .stop::s.guide},[])
    | [],.sep::xs => ({s with phase := .back,input := ⟨.sep::s.input.past,xs⟩},[])
    | _,_ => bad s
  | .forward .emit =>
    match s.word.rest,s.output.rest with
    | a::bs,[] =>
      ({s with word := s.word.advance a bs,output := ⟨.data a::s.output.past,[]⟩,guide := .stop::s.guide},[])
    | [],[] => ({s with phase := .back,output := ⟨.sep::s.output.past,[]⟩},[])
    | _,_ => bad s
  | .back =>
    match s.guide,s.word.past with
    | .stop::gs,b::bs => ({s with word := ⟨bs,b::s.word.rest⟩,guide := gs},[])
    | [.start],_ => ({s with phase := .done},[])
    | _,_ => bad s

private theorem loadForwards (s : Transfer) (bs old wp : List Bool) (ps rs : List PackedCell)
    (gs : List Cell) (h : old.length = bs.length) :
    execute transferTick (bs.length+1)
      {s with phase := .forward .load,word := ⟨wp,old⟩,input := ⟨ps,packet bs++rs⟩,guide := gs} =
      ({s with phase := .back,word := ⟨bs.reverse++wp,[]⟩,input := ⟨(packet bs).reverse++ps,rs⟩,guide := List.replicate bs.length .stop++gs},[]) := by
  induction bs generalizing old wp ps gs with
  | nil =>
    cases old with
    | nil => rfl
    | cons o os => simp at h
  | cons b bs ih =>
    cases old with
    | nil => simp at h
    | cons o old =>
      have he : old.length = bs.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      change (let e := execute transferTick (bs.length+1) {s with phase := .forward .load,word := ⟨b::wp,old⟩,input := ⟨.data b::ps,packet bs++rs⟩,guide := .stop::gs}; (e.1,[]++e.2)) = _
      rw [ih _ _ _ _ he]
      simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc,List.replicate_succ']

private theorem emitForwards (s : Transfer) (bs wp : List Bool) (ps : List PackedCell) (gs : List Cell) :
    execute transferTick (bs.length+1)
      {s with phase := .forward .emit,word := ⟨wp,bs⟩,output := ⟨ps,[]⟩,guide := gs} =
      ({s with phase := .back,word := ⟨bs.reverse++wp,[]⟩,output := ⟨(packet bs).reverse++ps,[]⟩,guide := List.replicate bs.length .stop++gs},[]) := by
  induction bs generalizing wp ps gs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute transferTick (bs.length+1) {s with phase := .forward .emit,word := ⟨b::wp,bs⟩,output := ⟨.data b::ps,[]⟩,guide := .stop::gs}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc,List.replicate_succ']

private theorem backwards (s : Transfer) (xs ps rs : List Bool) :
    execute transferTick (xs.length+1)
      {s with phase := .back,word := ⟨xs++ps,rs⟩,guide := List.replicate xs.length .stop++[.start]} =
      ({s with phase := .done,word := ⟨ps,xs.reverse++rs⟩,guide := [.start]},[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute transferTick (xs.length+1) {s with phase := .back,word := ⟨xs++ps,b::rs⟩,guide := List.replicate xs.length .stop++[.start]}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def transferCost (n : Nat) := (n+1)+(n+1)

theorem load_exact (s : Transfer) (bs old wp : List Bool) (ps rs : List PackedCell) (h : old.length = bs.length) :
    execute transferTick (transferCost bs.length)
      {s with phase := .forward .load,word := ⟨wp,old⟩,input := ⟨ps,packet bs++rs⟩,guide := [.start]} =
      ({s with phase := .done,word := ⟨wp,bs⟩,input := ⟨(packet bs).reverse++ps,rs⟩,guide := [.start]},[]) := by
  unfold transferCost
  rw [execute_add,loadForwards s bs old wp ps rs [.start] h]
  change (let e := execute transferTick (bs.length+1) {s with phase := .back,word := ⟨bs.reverse++wp,[]⟩,input := ⟨(packet bs).reverse++ps,rs⟩,guide := List.replicate bs.length .stop++[.start]}; (e.1,[]++e.2)) = _
  have hx := backwards ({s with input := ⟨(packet bs).reverse++ps,rs⟩} : Transfer) bs.reverse wp []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hx
  rw [hx]
  rfl

theorem emit_exact (s : Transfer) (bs wp : List Bool) (ps : List PackedCell) :
    execute transferTick (transferCost bs.length)
      {s with phase := .forward .emit,word := ⟨wp,bs⟩,output := ⟨ps,[]⟩,guide := [.start]} =
      ({s with phase := .done,word := ⟨wp,bs⟩,output := ⟨(packet bs).reverse++ps,[]⟩,guide := [.start]},[]) := by
  unfold transferCost
  rw [execute_add,emitForwards s bs wp ps [.start]]
  change (let e := execute transferTick (bs.length+1) {s with phase := .back,word := ⟨bs.reverse++wp,[]⟩,output := ⟨(packet bs).reverse++ps,[]⟩,guide := List.replicate bs.length .stop++[.start]}; (e.1,[]++e.2)) = _
  have hx := backwards ({s with output := ⟨(packet bs).reverse++ps,[]⟩} : Transfer) bs.reverse wp []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hx
  rw [hx]
  rfl

/-- Overwrite one occupied raw window. All three return moves are
bounded by the width ruler, not by either head's old left history. -/
def rawOverwriteTick (s : RadixWindow) : RadixWindow × List Bool :=
  match s.phase with
  | .copy =>
    match s.width.rest,s.product.rest,s.chunk.rest with
    | a::as,b::bs,_::ds =>
      ({s with product := s.product.advance b bs, width := s.width.advance a as, chunk := s.chunk.advance b ds},[])
    | [],_,_ => ({s with phase := .back},[])
    | _,_,_ => (s,[])
  | _ => radixLoanTick s

private theorem rawOverwriteForward (r src dst sp sr dp dr rp : List Bool)
    (hs : src.length = r.length) (hd : dst.length = r.length) :
    execute rawOverwriteTick (r.length+1)
      ⟨.copy,⟨sp,src++sr⟩,⟨rp,r⟩,⟨dp,dst++dr⟩⟩ =
      (⟨.back,⟨src.reverse++sp,sr⟩,⟨r.reverse++rp,[]⟩,⟨src.reverse++dp,dr⟩⟩,[]) := by
  induction r generalizing src dst sp dp rp with
  | nil => cases src <;> cases dst <;> simp_all [rawOverwriteTick,execute]
  | cons a r ih =>
    cases src with
    | nil => simp at hs
    | cons b src =>
      cases dst with
      | nil => simp at hd
      | cons d dst =>
        simp only [List.length_cons,Nat.succ_inj] at hs hd
        rw [List.length_cons,execute.eq_2]
        simp only [List.cons_append,rawOverwriteTick,WordHead.advance,ih src dst (b::sp) (b::dp) (a::rp) hs hd,List.nil_append]
        simp [List.reverse_cons,List.append_assoc]

private theorem rawOverwriteBack (r src sp dp sr dr rr : List Bool)
    (h : src.length = r.length) :
    execute rawOverwriteTick (r.length+1)
      ⟨.back,⟨src++sp,sr⟩,⟨r,rr⟩,⟨src++dp,dr⟩⟩ =
      (⟨.ready,⟨sp,src.reverse++sr⟩,⟨[],r.reverse++rr⟩,⟨dp,src.reverse++dr⟩⟩,[]) := by
  induction r generalizing src sr dr rr with
  | nil => cases src <;> simp_all [rawOverwriteTick,radixLoanTick,execute]
  | cons a r ih =>
    cases src with
    | nil => simp at h
    | cons b src =>
      simp only [List.length_cons,Nat.succ_inj] at h
      rw [List.length_cons,execute.eq_2]
      simp only [List.cons_append,rawOverwriteTick,radixLoanTick,ih src (b::sr) (b::dr) (a::rr) h,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

/-- A raw reducer result can replace an already occupied block in
exactly two local passes. Neither tail beyond the block nor either
older head history is changed, and all three cursors return. -/
theorem rawOverwrite_exact (r src dst sp sr dp dr : List Bool)
    (hs : src.length = r.length) (hd : dst.length = r.length) :
    execute rawOverwriteTick (transferCost r.length)
      ⟨.copy,⟨sp,src++sr⟩,⟨[],r⟩,⟨dp,dst++dr⟩⟩ =
      (⟨.ready,⟨sp,src++sr⟩,⟨[],r⟩,⟨dp,src++dr⟩⟩,[]) := by
  unfold transferCost
  rw [execute_add,rawOverwriteForward r src dst sp sr dp dr [] hs hd]
  have B := rawOverwriteBack r.reverse src.reverse sp dp sr dr []
    (by simpa only [List.length_reverse] using hs)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  simpa only [List.append_nil,List.nil_append] using B

structure Fixed where
  raw : WordHead
  degree : WordHead
  leading : WordHead
  spentExponent : WordHead

structure Row where
  frame : CycleFrame
  master : WordHead
  input : PackedHead
  output : PackedHead
  fixed : Fixed

structure Loan where
  rest : Rest
  master : WordHead
  fixed : Fixed

structure ProductHold where
  input : PackedHead
  output : PackedHead
  fixed : Fixed

/-- Swap the *ownership* of two preexisting different heads. The actual
inverse becomes the fixed master and the occupied retired exponent
scratch becomes the writable accumulator role; neither is re-encoded. -/
def launchRows (r : CycleFrame) (b e : WordHead) (h : PublicHigherLeadingInverse.Held) : Row :=
  ⟨restore (parked r) h.scratch r.left,(selectRoles r.roles r.tapes).t0,
    h.orig.packed,h.orig.kept.output,⟨h.orig.kept.raw,h.orig.kept.degree,b,e⟩⟩

def takeLoan (d : Direction) (s : Row) : Transfer × Loan :=
  (⟨.forward d,(selectRoles s.frame.roles s.frame.tapes).t0,s.input,s.output,s.frame.left⟩,
    ⟨parked s.frame,s.master,s.fixed⟩)

def release (z : Transfer) (l : Loan) : Row :=
  ⟨restore l.rest z.word z.guide,l.master,z.input,z.output,l.fixed⟩

private def toProduct (s : Row) : Product × ProductHold :=
  (.start s.frame s.master,⟨s.input,s.output,s.fixed⟩)

private def fromProduct (r : CycleFrame) (m : WordHead) (f : ProductHold) : Row :=
  ⟨r,m,f.input,f.output,f.fixed⟩

inductive State where
  | prior (s : PublicHigherLeadingInverse.State)
  | next (s : Row)
  | loading (z : Transfer) (l : Loan)
  | multiplying (s : Product) (h : ProductHold)
  | emitting (z : Transfer) (l : Loan)
  | rewind (s : Row)
  | ready (s : Row)
  | malformed (s : Row)

def admission : PublicHigherLeadingInverse.State → Option Row
  | .powering h (.done r b e) => some (launchRows r b e h)
  | _ => none

def tick : State → State × List Bool
  | .prior s =>
    match admission s with
    | some a => (.next a,[])
    | none =>
      let r := PublicHigherLeadingInverse.tick s
      (.prior r.1,r.2)
  | .next s =>
    match s.input.rest with
    | [] => (.rewind s,[])
    | _::_ =>
      let r := takeLoan .load s
      (.loading r.1 r.2,[])
  | .loading z l =>
    match z.phase with
    | .done =>
      let r := toProduct (release z l)
      (.multiplying r.1 r.2,[])
    | _ => (.loading (transferTick z).1 l,[])
  | .multiplying (.done r m) h =>
    let z := takeLoan .emit (fromProduct r m h)
    (.emitting z.1 z.2,[])
  | .multiplying s h => (.multiplying (productTick s).1 h,[])
  | .emitting z l =>
    match z.phase with
    | .done => (.next (release z l),[])
    | _ => (.emitting (transferTick z).1 l,[])
  | .rewind s =>
    match s.input.past,s.output.past with
    | c::cs,b::bs => (.rewind {s with input := ⟨cs,c::s.input.rest⟩, output := ⟨bs,b::s.output.rest⟩},[])
    | [],[] => (.ready s,[])
    | _,_ => (.malformed s,[])
  | s@(.ready _) | s@(.malformed _) => (s,[])

def fromRaw (p : Nat) (src : List Bool) : State :=
  .prior (PublicHigherLeadingInverse.fromRaw p src)

private theorem phase {A : Type} (f : A → A × List Bool) (wrap next : A → State)
    (done : A → Bool)
    (idle : ∀ a, done a = true → f a = (a,[]))
    (go : ∀ a, done a = false → tick (wrap a) = (wrap (f a).1,[]))
    (stop : ∀ a, done a = true → tick (wrap a) = (next a,[]))
    (a z : A) (n : Nat) (H : (execute f n a).1 = z) (Z : done z = true) :
    ChargedSegment tick (wrap a) (next z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a = z at H
    subst a
    exact ⟨1,by omega,by simp [execute,stop z Z]⟩
  | succ n ih =>
    cases K : done a with
    | true =>
      have P (j : Nat) : execute f j a = (a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
      rw [P] at H
      change a = z at H
      subst a
      exact ⟨1,by omega,by simp [execute,stop z Z]⟩
    | false =>
      rw [execute.eq_2] at H
      have N : (execute f n (f a).1).1 = z := H
      obtain ⟨j,hj,E⟩ := ih _ N
      exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,E,List.nil_append]⟩

private def transferDone (s : Transfer) : Bool :=
  match s.phase with | .done => true | _ => false

private def productDone : Product → Bool
  | .done _ _ => true
  | _ => false

private theorem loadPhase (l : Loan) (a z : Transfer) (n : Nat)
    (h : execute transferTick n a = (z,[])) (hd : z.phase = .done) :
    let q := toProduct (release z l)
    ChargedSegment tick (.loading a l) (.multiplying q.1 q.2) [] (n+1) := by
  apply phase transferTick (fun s => .loading s l)
    (fun s => let q := toProduct (release s l); .multiplying q.1 q.2) transferDone
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    simp [transferTick,e]
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    all_goals simp [tick,e]
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    simp [tick,e]
  · exact congrArg Prod.fst h
  · simp [transferDone,hd]

private theorem emitPhase (l : Loan) (a z : Transfer) (n : Nat)
    (h : execute transferTick n a = (z,[])) (hd : z.phase = .done) :
    ChargedSegment tick (.emitting a l) (.next (release z l)) [] (n+1) := by
  apply phase transferTick (fun s => .emitting s l) (fun s => .next (release s l)) transferDone
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    simp [transferTick,e]
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    all_goals simp [tick,e]
  · intro s hs
    cases e : s.phase <;> simp [transferDone,e] at hs
    simp [tick,e]
  · exact congrArg Prod.fst h
  · simp [transferDone,hd]

private def beginEmit (s : Product) (h : ProductHold) : State :=
  match s with
  | .done r m =>
    let z := takeLoan .emit (fromProduct r m h)
    .emitting z.1 z.2
  | _ => .multiplying s h

private theorem mulPhase (h : ProductHold) (a : Product) (r : CycleFrame) (m : WordHead) (n : Nat)
    (hs : ChargedSegment productTick a (.done r m) [] n) :
    ChargedSegment tick (.multiplying a h) (beginEmit (.done r m) h) [] (n+1) := by
  obtain ⟨j,hj,E⟩ := hs
  have K := phase productTick (fun s => .multiplying s h) (fun s => beginEmit s h) productDone
    (by intro s hs; cases s <;> first | rfl | cases hs)
    (by intro s hs; cases s <;> first | rfl | cases hs)
    (by intro s hs; cases s <;> first | rfl | cases hs)
    a (.done r m) j (congrArg Prod.fst E) rfl
  obtain ⟨v,hv,V⟩ := K
  exact ⟨v,by omega,V⟩

private theorem yColumns (n a x p b : Nat) :
    (encode n a x p).map Digit.y = (encode n b x p).map Digit.y := by
  induction n generalizing a x p b with
  | zero => rfl
  | succ n ih =>
    simp only [encode,List.map_cons]
    rw [ih]

private theorem head (l : Layout) (n p a : Nat) (pm : List Bool) :
    (selectRoles (l.frame n p a pm).roles (l.frame n p a pm).tapes).t0 =
      ⟨l.accPast,canonicalBits n a⟩ := by
  simp [Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]

private theorem parkedIndependent (l : Layout) (n p a b : Nat) (pm : List Bool) :
    parked (l.frame n p a pm) = parked (l.frame n p b pm) := by
  have hM := (PublicNonmonicNormalizedLower.liveModulus l n p a pm).trans
    (PublicNonmonicNormalizedLower.liveModulus l n p b pm).symm
  unfold parked
  have hh : (⟨pm,(encode n a l.companion p).map Digit.p⟩ : WordHead) =
      ⟨pm,(encode n b l.companion p).map Digit.p⟩ := hM
  simp only [Layout.frame,cycleFrameAt,select_issue,yColumns n a l.companion p b,hh]

/-- Overwriting the physically selected current word is exactly the
same arithmetic frame with only that word changed. This is a proof
identity, not the operation used by the controller. -/
theorem frameWord (l : Layout) (n p a b : Nat) (pm : List Bool) :
    restore (parked (l.frame n p a pm)) ⟨l.accPast,canonicalBits n b⟩ [.start] =
      l.frame n p b pm := by
  rw [parkedIndependent l n p a b pm,← head l n p b pm]
  exact same_frame (l.frame n p b pm)

def rowCost (n : Nat) : Nat := 1+(transferCost n+1)+(productCost n+1)+(transferCost n+1)

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length = n :=
  canonicalBits_length _ _

/-- One complete streaming transaction. The original source cursor
advances exactly one framed row, the output gets the computed padded
row, and the same master inverse and reused bank can service the next
row. No subsequent source coefficient is read. -/
theorem row_exact (l : Layout) (n p old x inv : Nat) (pm : List Bool)
    (master : WordHead) (f : Fixed) (ps rs os : List PackedCell)
    (hp : p < 2^n) (hx : x < p) (hi : inv < p) (hm : master.rest = canonicalBits n inv) :
    let bs := canonicalBits n x
    let r := l.frame n p old pm
    let z : Row := ⟨r,master,⟨ps,packet bs++rs⟩,⟨os,[]⟩,f⟩
    ∃ t : Layout, t.companion < p ∧
      ChargedSegment tick (.next z)
        (.next ⟨t.frame n p ((x*inv)%p) pm,master,⟨(packet bs).reverse++ps,rs⟩,
          ⟨(packet (canonicalBits n ((x*inv)%p))).reverse++os,[]⟩,f⟩) [] (rowCost n) := by
  let bs := canonicalBits n x
  let ds := canonicalBits n ((x*inv)%p)
  let r := l.frame n p old pm
  let z : Row := ⟨r,master,⟨ps,packet bs++rs⟩,⟨os,[]⟩,f⟩
  let L : Loan := ⟨parked r,master,f⟩
  let a : Transfer := ⟨.forward .load,⟨l.accPast,canonicalBits n old⟩,⟨ps,packet bs++rs⟩,⟨os,[]⟩,[.start]⟩
  let c : Transfer := ⟨.done,⟨l.accPast,bs⟩,⟨(packet bs).reverse++ps,rs⟩,⟨os,[]⟩,[.start]⟩
  have H₀ : ChargedSegment tick (.next z) (.loading a L) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : takeLoan .load z = (a,L) := by
      simp [a,L,z,takeLoan,r,Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]
    have ht : tick (.next z) = (.loading (takeLoan .load z).1 (takeLoan .load z).2,[]) := by
      cases hbs : bs <;> simp [tick,z,hbs,packet]
    rw [H] at ht
    simp [execute,ht]
  have H₁ : execute transferTick (transferCost n) a = (c,[]) := by
    have he := load_exact a bs (canonicalBits n old) l.accPast ps rs (by simp [bs,canonical_len])
    simpa only [a,c,bs,canonical_len] using he
  have Q : toProduct (release c L) =
      (.start (l.frame n p x pm) master,⟨⟨(packet bs).reverse++ps,rs⟩,⟨os,[]⟩,f⟩) := by
    simp only [release,toProduct,c,L,r,bs,frameWord]
  have H₂ := loadPhase L a c _ H₁ rfl
  rw [Q] at H₂
  obtain ⟨t,ht,his,Prod⟩ := ConductorLiveAccumulation.product_reuses l n p x inv pm master hp hx hi hm
  let r' := t.frame n p ((x*inv)%p) pm
  let f' : ProductHold := ⟨⟨(packet bs).reverse++ps,rs⟩,⟨os,[]⟩,f⟩
  let L' : Loan := ⟨parked r',master,f⟩
  let eq : Transfer := ⟨.forward .emit,⟨t.accPast,ds⟩,f'.input,⟨os,[]⟩,[.start]⟩
  let done : Transfer := ⟨.done,⟨t.accPast,ds⟩,f'.input,⟨(packet ds).reverse++os,[]⟩,[.start]⟩
  have H₃ := mulPhase f' (.start (l.frame n p x pm) master) r' master _ Prod
  have E : beginEmit (.done r' master) f' = .emitting eq L' := by
    simp [beginEmit,takeLoan,fromProduct,eq,L',f',r',ds,Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]
  rw [E] at H₃
  have H₄ : execute transferTick (transferCost n) eq = (done,[]) := by
    have he := emit_exact eq ds t.accPast os
    simpa only [eq,done,ds,canonical_len] using he
  have H₅ := emitPhase L' eq done _ H₄ rfl
  have F : release done L' =
      ⟨r',master,⟨(packet bs).reverse++ps,rs⟩,⟨(packet ds).reverse++os,[]⟩,f⟩ := by
    simp only [release,done,L',f',r',ds]
    rw [← head t n p ((x*inv)%p) pm]
    exact congrArg (fun r : CycleFrame => (⟨r,master,⟨(packet bs).reverse++ps,rs⟩,⟨(packet ds).reverse++os,[]⟩,f⟩ : Row))
      (same_frame (t.frame n p ((x*inv)%p) pm))
  rw [F] at H₅
  refine ⟨t,ht,?_⟩
  simpa only [List.nil_append,rowCost,z,r',ds] using ((H₀.join H₂).join H₃).join H₅

def packets (n : Nat) (xs : List Nat) : List PackedCell :=
  xs.flatMap (fun b => packet (canonicalBits n b))

def normalized (n p inv : Nat) (xs : List Nat) : List PackedCell :=
  packets n (xs.map fun x => (x*inv)%p)

theorem packets_length (n : Nat) (xs : List Nat) :
    (packets n xs).length = xs.length*(n+1) := by
  induction xs with
  | nil => simp [packets]
  | cons x xs ih =>
    change (packet (canonicalBits n x)++packets n xs).length = _
    simp [List.length_append,packet,canonicalBits_length,ih,Nat.add_mul,Nat.add_comm,Nat.add_assoc]

/-- Every supplied occupied row is consumed once and its actual
normalized coefficient appended once. The same master head is retained
across the entire stream, and an arbitrary unread tail is preserved. -/
theorem streamRows (l : Layout) (n p old inv : Nat) (pm : List Bool)
    (master : WordHead) (f : Fixed) (ps rs os : List PackedCell) (xs : List Nat)
    (hp : p < 2^n) (hi : inv < p) (hm : master.rest = canonicalBits n inv)
    (hx : ∀ a ∈ xs, a < p) :
    ∃ (t : Layout) (last : Nat),
      ChargedSegment tick (.next ⟨l.frame n p old pm,master,⟨ps,packets n xs++rs⟩,⟨os,[]⟩,f⟩)
        (.next ⟨t.frame n p last pm,master,⟨(packets n xs).reverse++ps,rs⟩,
          ⟨(normalized n p inv xs).reverse++os,[]⟩,f⟩) [] (xs.length*rowCost n) := by
  induction xs generalizing l old ps os with
  | nil => exact ⟨l,old,0,by simp,rfl⟩
  | cons a xs ih =>
    have ha := hx a List.mem_cons_self
    have hs : ∀ x ∈ xs, x < p := fun x h => hx x (List.mem_cons_of_mem _ h)
    obtain ⟨u,_,A⟩ := row_exact l n p old a inv pm master f ps (packets n xs++rs) os hp ha hi hm
    obtain ⟨t,last,B⟩ := ih u ((a*inv)%p) ((packet (canonicalBits n a)).reverse++ps)
      ((packet (canonicalBits n ((a*inv)%p))).reverse++os) hs
    have J := A.join B
    refine ⟨t,last,?_⟩
    have h₁ : packets n (a::xs) = packet (canonicalBits n a)++packets n xs := rfl
    have h₂ : normalized n p inv (a::xs) =
        packet (canonicalBits n ((a*inv)%p))++normalized n p inv xs := rfl
    simpa only [h₁,h₂,List.length_cons,Nat.succ_mul,Nat.add_comm,List.nil_append,List.reverse_append,List.append_assoc] using J

private theorem rewindPair (s : Row) (ps qs rs ts : List PackedCell) (h : ps.length = qs.length) :
    execute tick (ps.length+1) (.rewind {s with input := ⟨ps,rs⟩,output := ⟨qs,ts⟩}) =
      (.ready {s with input := ⟨[],ps.reverse++rs⟩,output := ⟨[],qs.reverse++ts⟩},[]) := by
  induction ps generalizing qs rs ts with
  | nil =>
    cases qs with
    | nil => rfl
    | cons b qs => simp at h
  | cons c ps ih =>
    cases qs with
    | nil => simp at h
    | cons b qs =>
      have he : ps.length = qs.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      simp only [tick,ih _ _ _ he,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

/-- The final actual terminal blank causes both heads to rewind,
charging every occupied cell of the two equal-size packets. -/
theorem sealRows (s : Row) (ps qs : List PackedCell) (h : ps.length = qs.length) :
    ChargedSegment tick (.next {s with input := ⟨ps,[]⟩,output := ⟨qs,[]⟩})
      (.ready {s with input := ⟨[],ps.reverse⟩,output := ⟨[],qs.reverse⟩}) [] (ps.length+2) := by
  refine ⟨_,Nat.le_refl _,?_⟩
  rw [show ps.length+2 = (ps.length+1)+1 by omega,execute.eq_2]
  change (let e := execute tick (ps.length+1) (.rewind {s with input := ⟨ps,[]⟩,output := ⟨qs,[]⟩}); (e.1,[]++e.2)) = _
  rw [rewindPair _ _ _ _ _ h]
  simp

private theorem priorIdle (s : PublicHigherLeadingInverse.State) {a : Row}
    (h : admission s = some a) (n : Nat) :
    execute PublicHigherLeadingInverse.tick n s = (s,[]) := by
  have he : PublicHigherLeadingInverse.tick s = (s,[]) := by
    cases s with
    | input => cases h
    | booting => cases h
    | powering fixed q =>
      cases q <;> simp [admission] at h
      rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enter (s : PublicHigherLeadingInverse.State) (a : Row) (n : Nat)
    (h : admission (execute PublicHigherLeadingInverse.tick n s).1 = some a) :
    ∃ j ≤ n+1, execute tick j (.prior s) =
      (.next a,(execute PublicHigherLeadingInverse.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s with
    | some b =>
      rw [priorIdle s e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,H⟩ := ih (PublicHigherLeadingInverse.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,H]⟩

theorem unopened (s : PublicHigherLeadingInverse.State) (n : Nat)
    (h : admission (execute PublicHigherLeadingInverse.tick n s).1 = none) :
    execute tick n (.prior s) =
      (let z := execute PublicHigherLeadingInverse.tick n s; (.prior z.1,z.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admission s with
    | some a =>
      rw [priorIdle s e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

theorem throughInverse (s z : PublicHigherLeadingInverse.State) (r : Row)
    (out : List Bool) (n : Nat) (h : ChargedSegment PublicHigherLeadingInverse.tick s z out n)
    (hz : admission z = some r) :
    ChargedSegment tick (.prior s) (.next r) out (n+1) := by
  obtain ⟨i,hi,E⟩ := h
  have A : admission (execute PublicHigherLeadingInverse.tick i s).1 = some r := by rw [E]; exact hz
  obtain ⟨j,hj,H⟩ := enter s r i A
  rw [E] at H
  exact ⟨j,by omega,H⟩

/-- At the role loan, the scratch replacing t0 has its own blank past;
the retired inverse retains its actual, possibly nonempty prefix. -/
theorem swapFrame (l : Layout) (n p a b : Nat) (pm : List Bool) :
    restore (parked (l.frame n p a pm)) ⟨[],canonicalBits n b⟩ [.start] =
      ({l with accPast := []} : Layout).frame n p b pm := by
  let t : Layout := {l with accPast := []}
  have e : parked (l.frame n p a pm) = parked (t.frame n p b pm) := by
    rw [parkedIndependent l n p a b pm]
    simp [t,parked,Layout.frame,cycleFrameAt,select_issue]
  rw [e,show (⟨[],canonicalBits n b⟩ : WordHead) = (selectRoles (t.frame n p b pm).roles (t.frame n p b pm).tapes).t0 from (head t n p b pm).symm]
  exact same_frame (t.frame n p b pm)

section Field

variable {p : Nat} [Fact p.Prime]

def packetResult (pre : List (ZMod p)) (b : ZMod p) : List PackedCell :=
  paddedCoefficients ((pre++[b]).map fun c => c*b⁻¹)

def rowBudget (pre : List (ZMod p)) (b : ZMod p) (e : List Bool) : Nat :=
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let ws := PublicHigherLeadingCapture.words pre b
  PublicHigherLeadingInverse.readyBudget pre b+powerBudget n e+1+
    (pre.length+1)*rowCost n+((framedWords ws).length+2)

def fixedRaw (pre : List (ZMod p)) (b : ZMod p) (e : List Bool) : Fixed :=
  ⟨⟨(PublicHigherLeadingCapture.words pre b).flatten.reverse,[]⟩,
    ⟨[],List.replicate pre.length true⟩,⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) b.val⟩,
    ⟨e.reverse,[]⟩⟩

private theorem pFits (p : Nat) : p < 2^PublicNonmonicPowerIngress.mountedWidth p := by
  unfold PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem packetValues (xs : List (ZMod p)) :
    packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) = paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val) ++
      packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord c++[false])++paddedCoefficients xs
    rw [← PublicNonmonicPowerIngress.padded_word c,ih]

private theorem normalizedValues (b : ZMod p) (xs : List (ZMod p)) :
    normalized (PublicNonmonicPowerIngress.mountedWidth p) p (b⁻¹).val (xs.map ZMod.val) =
      paddedCoefficients (xs.map fun c => c*b⁻¹) := by
  have one (c : ZMod p) : (c.val*(b⁻¹).val)%p = (c*b⁻¹).val := by
    have H := ZMod.val_natCast_of_lt (Nat.mod_lt (c.val*(b⁻¹).val) (Fact.out : p.Prime).pos)
    have hc : (((c.val*(b⁻¹).val)%p : Nat) : ZMod p) = c*b⁻¹ := by
      rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [hc] at H
    exact H.symm
  unfold normalized
  rw [← packetValues (xs.map fun c => c*b⁻¹)]
  simp [List.map_map,Function.comp_def,one]

omit [Fact (Nat.Prime p)] in
private theorem scratchValue {e : List Bool} (he : exponentFold e 0 = p-2)
    (hlen : e.length = PublicNonmonicPowerIngress.mountedWidth p) :
    e.reverse = canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (p-2) := by
  apply sameBits
  · rw [List.length_reverse,canonical_len,hlen]
  · have H := PublicNonmonicPowerIngress.reverseExponent e.reverse 0
    rw [List.reverse_reverse,Nat.mul_zero,Nat.zero_add,he] at H
    rw [readCanonicalBits _ _ (by have := pFits p; omega),← H]

/-- The actual raw higher inverse is loaned as a single master. Each
original row is normalized by one real fixed-factor multiplication
and copied to the original blank output lane. The original source
and output are both physically rewound after the last row, and the
result is the existing padded input packet for the monic polynomial. -/
theorem raw_normalized (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length) (hb : b ≠ 0) :
    ∃ (e : List Bool) (l : Layout) (last : Nat) (master : WordHead) (out : List Bool),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      master.rest = canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (b⁻¹).val ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.ready ⟨l.frame (PublicNonmonicPowerIngress.mountedWidth p) p last [],master,
          ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩,⟨[],packetResult pre b⟩,fixedRaw pre b e⟩)
        out (rowBudget pre b e) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let ws := PublicHigherLeadingCapture.words pre b
  let cs := pre++[b]
  let xs := cs.map ZMod.val
  let inv := (b⁻¹).val
  have hc : framedWords ws = packets n xs := by
    rw [packetValues]
    simp [paddedCoefficients,ws,cs,PublicHigherLeadingCapture.words]
  have hn : normalized n p inv xs = packetResult pre b := normalizedValues b cs
  have hx : ∀ a ∈ xs, a < p := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt x
  obtain ⟨e,l,out,he,hE,Old⟩ := PublicHigherLeadingInverse.raw_inverse pre b h hb
  let l₀ : Layout := {l with accPast := []}
  let oldFrame := l.frame n p inv []
  let bHead : WordHead := ⟨[],canonicalBits n b.val⟩
  let eHead : WordHead := ⟨e.reverse,[]⟩
  let oldKept : PublicHigherLeadingInverse.Held := ⟨PublicHigherLeadingInverse.original pre b,⟨[],e.reverse⟩⟩
  let master := (selectRoles oldFrame.roles oldFrame.tapes).t0
  let f := fixedRaw pre b e
  have hm : master.rest = canonicalBits n inv := PublicNonmonicNormalizedLower.liveWord l n p inv []
  have startEq : launchRows oldFrame bHead eHead oldKept =
      (⟨l₀.frame n p (p-2) [],master,⟨[],packets n xs⟩,⟨[],[]⟩,f⟩ : Row) := by
    have s := swapFrame l n p inv (p-2) []
    change (⟨restore (parked oldFrame) ⟨[],e.reverse⟩ [.start],master,⟨[],framedWords ws⟩,
      ⟨[],[]⟩,f⟩ : Row) = _
    rw [hc,scratchValue he hE]
    rw [s]
  have A := throughInverse _ _ (launchRows oldFrame bHead eHead oldKept) out _ Old rfl
  rw [startEq] at A
  obtain ⟨t,last,Rows⟩ := streamRows l₀ n p (p-2) inv [] master f [] [] [] xs (pFits p) (ZMod.val_lt _) hm hx
  simp only [List.append_nil] at Rows
  let k : Row := ⟨t.frame n p last [],master,⟨(packets n xs).reverse,[]⟩,
    ⟨(normalized n p inv xs).reverse,[]⟩,f⟩
  have hEq : (packets n xs).reverse.length = (normalized n p inv xs).reverse.length := by
    simp [normalized,packets_length]
  have Z := sealRows k (packets n xs).reverse (normalized n p inv xs).reverse hEq
  simp only [List.reverse_reverse,List.length_reverse] at Z
  refine ⟨e,t,last,master,out,he,hE,hm,?_⟩
  have hn' : xs.length = pre.length+1 := by simp [xs,cs]
  have R := (A.join Rows).join Z
  simpa only [k,rowBudget,fromRaw,n,ws,f,hn',← hc,hn,List.append_nil] using R

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherNormalizeRows
