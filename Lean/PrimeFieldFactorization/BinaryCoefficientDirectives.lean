import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive DirectivePhase where
  | scan (expired : Bool) | dec (borrow : Bool) | counterBack (expired : Bool)
  | sourceBack | seekBack | selectBack | ready

structure DirectiveHeads where
  phase : DirectivePhase
  source : PackedHead
  count : WordHead
  seek : WordHead
  select : WordHead

/-- An n-bit coefficient packet consumes exactly one query instruction.
Before underflow this is a select; after underflow it is a seek. The query
counter is little-endian. Its raw bits are scanned and rewound, not decoded
into a machine natural or used to index the source. -/
def directiveTick (s : DirectiveHeads) : DirectiveHeads × List Bool :=
  match s.phase with
  | .scan expired =>
    match s.source.rest with
    | [] => ({s with phase := .sourceBack},[])
    | .data b::rs => ({s with source := ⟨.data b::s.source.past,rs⟩},[])
    | .sep::rs =>
      let q := {s with source := ⟨.sep::s.source.past,rs⟩}
      if expired then ({q with seek := ⟨true::q.seek.past,[]⟩},[])
      else ({q with phase := .dec true},[])
  | .dec b =>
    match s.count.rest with
    | [] => ({s with phase := .counterBack b},[])
    | x::xs =>
      ({s with phase := .dec (b && !x),count := ⟨(if b then !x else x)::s.count.past,xs⟩},[])
  | .counterBack expired =>
    match s.count.past with
    | [] => ({s with phase := .scan expired,select := ⟨false::s.select.past,[]⟩},[])
    | x::xs => ({s with count := ⟨xs,x::s.count.rest⟩},[])
  | .sourceBack =>
    match s.source.past with
    | [] => ({s with phase := .seekBack},[])
    | x::xs => ({s with source := ⟨xs,x::s.source.rest⟩},[])
  | .seekBack =>
    match s.seek.past with
    | [] => ({s with phase := .selectBack},[])
    | x::xs => ({s with seek := ⟨xs,x::s.seek.rest⟩},[])
  | .selectBack =>
    match s.select.past with
    | [] => ({s with phase := .ready},[])
    | x::xs => ({s with select := ⟨xs,x::s.select.rest⟩},[])
  | .ready => (s,[])

/-- Proof model of scanning a fixed-width binary number with an incoming
borrow. The Boolean returned is the final borrow. -/
private def subWord : Bool → List Bool → Bool × List Bool
  | b, [] => (b,[])
  | b,x::xs =>
    let t := subWord (b && !x) xs
    (t.1,(if b then !x else x)::t.2)

private theorem subWordLength (b : Bool) (xs : List Bool) :
    (subWord b xs).2.length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [subWord,ih]

private theorem subWordCopy (xs : List Bool) : subWord false xs = (false,xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subWord,ih]

private theorem subWordValue (xs : List Bool) :
    let t := subWord true xs
    (t.1 = true → represented id xs = 0) ∧
    (t.1 = false → represented id xs = represented id t.2 + 1) := by
  induction xs with
  | nil => simp [subWord,represented]
  | cons x xs ih =>
    cases x with
    | true => simp [subWord,subWordCopy,represented,bitN]; omega
    | false =>
      simp [subWord,represented,bitN]
      obtain ⟨Z,P⟩ := ih
      exact ⟨fun h => by rw [Z h], fun h => by rw [P h]; omega⟩

private theorem decScan (s : DirectiveHeads) (b : Bool) (bits pre : List Bool) :
    let t := subWord b bits
    execute directiveTick (bits.length+1) {s with phase := .dec b,count := ⟨pre,bits⟩} =
      ({s with phase := .counterBack t.1,count := ⟨t.2.reverse++pre,[]⟩},[]) := by
  induction bits generalizing b pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [directiveTick,subWord,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem decBack (s : DirectiveHeads) (e : Bool) (bits post pre : List Bool) :
    execute directiveTick (bits.length+1) {s with phase := .counterBack e,count := ⟨bits,post⟩,select := ⟨pre,[]⟩} =
      ({s with phase := .scan e,count := ⟨[],bits.reverse++post⟩,select := ⟨false::pre,[]⟩},[]) := by
  induction bits generalizing post with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [directiveTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem readData (s : DirectiveHeads) (e : Bool) (bits : List Bool) (pre post : List PackedCell) :
    execute directiveTick bits.length {s with phase := .scan e,source := ⟨pre,bits.map PackedCell.data++post⟩} =
      ({s with phase := .scan e,source := ⟨(bits.map PackedCell.data).reverse++pre,post⟩},[]) := by
  induction bits generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,directiveTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem readActive (s : DirectiveHeads) (data bits se : List Bool) (pre post : List PackedCell) :
    let t := subWord true bits
    execute directiveTick ((data.length+1)+(2*bits.length+2))
      {s with phase := .scan false,source := ⟨pre,packet data++post⟩,count := ⟨[],bits⟩,select := ⟨se,[]⟩} =
      ({s with phase := .scan t.1,source := ⟨(packet data).reverse++pre,post⟩,
               count := ⟨[],t.2⟩,select := ⟨false::se,[]⟩},[]) := by
  dsimp only
  rw [show (data.length+1)+(2*bits.length+2) =
      data.length+(((bits.length+1)+(bits.length+1))+1) by omega,execute_add]
  simp only [packet,List.append_assoc,List.singleton_append]
  have R := readData {s with count := ⟨[],bits⟩,select := ⟨se,[]⟩} false data pre (.sep::post)
  dsimp only at R
  rw [R]
  dsimp only
  rw [execute.eq_2]
  simp only [directiveTick,Bool.false_eq_true,ite_false,List.nil_append]
  have Q := decScan {s with source := ⟨.sep::((data.map PackedCell.data).reverse++pre),post⟩,
                             select := ⟨se,[]⟩} true bits []
  dsimp only at Q
  simp only [List.append_nil] at Q
  rw [execute_add,Q]
  dsimp only
  have B := decBack
    {s with source := ⟨.sep::((data.map PackedCell.data).reverse++pre),post⟩}
    (subWord true bits).1 (subWord true bits).2.reverse [] se
  simp only [List.length_reverse,subWordLength,List.append_nil,List.reverse_reverse] at B
  rw [B]
  simp [List.reverse_append]

private theorem readExpired (s : DirectiveHeads) (data sk : List Bool) (pre post : List PackedCell) :
    execute directiveTick (data.length+1)
      {s with phase := .scan true,source := ⟨pre,packet data++post⟩,seek := ⟨sk,[]⟩} =
    ({s with phase := .scan true,source := ⟨(packet data).reverse++pre,post⟩,seek := ⟨true::sk,[]⟩},[]) := by
  rw [execute_add]
  simp only [packet,List.append_assoc,List.singleton_append]
  have R := readData {s with seek := ⟨sk,[]⟩} true data pre (.sep::post)
  dsimp only at R
  rw [R]
  simp [execute,directiveTick,List.reverse_append]

private theorem packCons (n x : Nat) (xs : List Nat) :
    packNat n (x::xs) = packet (canonicalBits n x) ++ packNat n xs := rfl

private theorem repeatAppend (n : Nat) (b : Bool) (ts : List Bool) :
    List.replicate n b ++ b::ts = List.replicate (n+1) b ++ ts := by
  rw [List.replicate_succ',List.append_assoc]; rfl

private theorem skipRun (s : DirectiveHeads) (n : Nat) (ws : List Nat)
    (sk : List Bool) (pre post : List PackedCell) :
    execute directiveTick ((n+1)*ws.length)
      {s with phase := .scan true,source := ⟨pre,packNat n ws++post⟩,seek := ⟨sk,[]⟩} =
      ({s with phase := .scan true,source := ⟨(packNat n ws).reverse++pre,post⟩,
               seek := ⟨List.replicate ws.length true++sk,[]⟩},[]) := by
  induction ws generalizing sk pre with
  | nil => rfl
  | cons x xs ih =>
    have H := readExpired s (canonicalBits n x) sk pre (packNat n xs++post)
    rw [canonicalBits_length] at H
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((n+1)*xs.length) (n+1),execute_add,packCons,List.append_assoc,H]
    dsimp only
    rw [ih]
    simp only [List.reverse_append,List.append_assoc,repeatAppend,List.nil_append]

private theorem countRun (s : DirectiveHeads) (n : Nat) (ws : List Nat)
    (k : Nat) (counter sk se : List Bool) (pre post : List PackedCell)
    (hk : k < ws.length) (hv : represented id counter = k) :
    ∃ bits, execute directiveTick ((n+1)*ws.length+(2*counter.length+2)*(k+1))
      {s with phase := .scan false,source := ⟨pre,packNat n ws++post⟩,
              count := ⟨[],counter⟩,seek := ⟨sk,[]⟩,select := ⟨se,[]⟩} =
      ({s with phase := .scan true,source := ⟨(packNat n ws).reverse++pre,post⟩, count := ⟨[],bits⟩,
               seek := ⟨List.replicate (ws.length-(k+1)) true++sk,[]⟩, select := ⟨List.replicate (k+1) false++se,[]⟩},[]) := by
  induction ws generalizing k counter sk se pre with
  | nil => simp at hk
  | cons x xs ih =>
    let t := subWord true counter
    have H := readActive {s with seek := ⟨sk,[]⟩} (canonicalBits n x) counter se pre (packNat n xs++post)
    simp only [canonicalBits_length] at H
    obtain ⟨Z,P⟩ := subWordValue counter
    cases e : t.1 with
    | true =>
      have kz : k = 0 := hv.symm.trans (Z e)
      rw [kz]
      simp only [show (subWord true counter).1 = true from e] at H
      refine ⟨t.2,?_⟩
      rw [show (n+1)*(x::xs).length+(2*counter.length+2)*(0+1) =
          ((n+1)+(2*counter.length+2))+(n+1)*xs.length by
        simp only [List.length_cons,Nat.mul_succ,Nat.zero_add]; omega]
      rw [execute_add,packCons,List.append_assoc,H]
      dsimp only
      have T := skipRun {s with count := ⟨[],t.2⟩, select := ⟨false::se,[]⟩} n xs sk
        ((packet (canonicalBits n x)).reverse++pre) post
      dsimp only at T
      rw [T]
      simp [List.reverse_append,List.append_assoc]
    | false =>
      have pa := P e
      have kp : k = represented id t.2 + 1 := hv.symm.trans pa
      have tt : represented id t.2 < xs.length := by simp only [List.length_cons] at hk; omega
      obtain ⟨bits,R⟩ := ih (represented id t.2) t.2 sk (false::se)
        ((packet (canonicalBits n x)).reverse++pre) tt rfl
      have len : t.2.length = counter.length := subWordLength true counter
      rw [len] at R
      simp only [show (subWord true counter).1 = false from e] at H
      refine ⟨bits,?_⟩
      rw [show (n+1)*(x::xs).length+(2*counter.length+2)*(k+1) =
          ((n+1)+(2*counter.length+2))+((n+1)*xs.length+(2*counter.length+2)*(represented id t.2+1)) by
        rw [kp]
        simp only [List.length_cons,Nat.mul_succ]; omega]
      rw [execute_add,packCons,List.append_assoc,H]
      dsimp only
      rw [R]
      have S : (x::xs).length-(k+1) = xs.length-(represented id t.2+1) := by
        simp only [List.length_cons]; omega
      rw [S,kp]
      simp only [List.reverse_append,List.append_assoc,repeatAppend,List.nil_append]

private theorem sourceBackRun (s : DirectiveHeads) (ps rs : List PackedCell) :
    execute directiveTick (ps.length+1) {s with phase := .sourceBack,source := ⟨ps,rs⟩} =
      ({s with phase := .seekBack,source := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [directiveTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem seekBackRun (s : DirectiveHeads) (ps rs : List Bool) :
    execute directiveTick (ps.length+1) {s with phase := .seekBack,seek := ⟨ps,rs⟩} =
      ({s with phase := .selectBack,seek := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [directiveTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem selectBackRun (s : DirectiveHeads) (ps rs : List Bool) :
    execute directiveTick (ps.length+1) {s with phase := .selectBack,select := ⟨ps,rs⟩} =
      ({s with phase := .ready,select := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [directiveTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem packLength (n : Nat) (ws : List Nat) :
    (packNat n ws).length = (n+1)*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [packCons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [packet,canonicalBits_length,Nat.add_comm]

/-- Initial data is a source with real packet delimiters and the user-supplied
binary query word. No unary stream or packet count is mounted. -/
def directiveInput (n : Nat) (xs : List Nat) (counter : List Bool) : DirectiveHeads :=
  ⟨.scan false,⟨[],packNat n xs⟩,⟨[],counter⟩,⟨[],[]⟩,⟨[],[]⟩⟩

/-- Two source passes, two binary-counter scans per selected packet, one
rewind per emitted directive, and four control transitions. -/
def directiveSteps (n c m k : Nat) :=
  (2*(n+1)+1)*m+(2*c+2)*(k+1)+4

/-- Local directive generation and rewind are paid on one run. The binary
query value and coefficient count are used only in the proof. The actual
source is restored; both directive heads are ready to consume. -/
theorem binaryDirectivesRun (n k : Nat) (ws : List Nat) (counter : List Bool)
    (hk : k < ws.length) (hv : represented id counter = k) :
    ∃ bits, execute directiveTick (directiveSteps n counter.length ws.length k)
      (directiveInput n ws counter) =
      (⟨.ready,⟨[],packNat n ws⟩,⟨[],bits⟩,
          ⟨[],List.replicate (ws.length-(k+1)) true⟩,⟨[],List.replicate (k+1) false⟩⟩,[]) := by
  let s := directiveInput n ws counter
  let x := packNat n ws
  let sk := List.replicate (ws.length-(k+1)) true
  let se := List.replicate (k+1) false
  let K := (n+1)*ws.length+(2*counter.length+2)*(k+1)
  obtain ⟨bits,E⟩ := countRun s n ws k counter [] [] [] [] hk hv
  let t : DirectiveHeads := ⟨.scan true,⟨x.reverse,[]⟩,⟨[],bits⟩,⟨sk,[]⟩,⟨se,[]⟩⟩
  have E' : execute directiveTick K s = (t,[]) := by
    simpa only [s,directiveInput,K,t,x,sk,se,List.append_nil] using E
  let a := {t with phase := .sourceBack}
  let b := {a with phase := .seekBack,source := (⟨[],x⟩ : PackedHead)}
  let c := {b with phase := .selectBack,seek := (⟨[],sk⟩ : WordHead)}
  have A : execute directiveTick 1 t = (a,[]) := rfl
  have B : execute directiveTick (x.reverse.length+1) a = (b,[]) := by
    simpa only [a,b,t,List.reverse_reverse,List.append_nil] using sourceBackRun a x.reverse []
  have C : execute directiveTick (sk.length+1) b = (c,[]) := by
    simpa only [b,c,a,t,sk,List.reverse_replicate,List.append_nil] using seekBackRun b sk []
  have F := selectBackRun c se []
  have cost : directiveSteps n counter.length ws.length k =
      K+(1+((x.reverse.length+1)+((sk.length+1)+(se.length+1)))) := by
    simp only [K,x,sk,se,directiveSteps,List.length_reverse,packLength,List.length_replicate,Nat.add_mul,Nat.mul_assoc]
    omega
  refine ⟨bits,?_⟩
  rw [cost]
  change execute directiveTick _ s = _
  rw [execute_add,E']
  dsimp only
  rw [execute_add,A]
  dsimp only
  rw [execute_add,B]
  dsimp only
  rw [execute_add,C]
  dsimp only
  simpa only [c,b,a,t,x,sk,se,List.reverse_replicate,List.append_nil,List.nil_append] using F

end PrimeFieldTapeLedger.ReducedAddTape
