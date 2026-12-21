import FactorizationAlgebra.PublicFactorInputCodec

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicPackedRangeGate

/-- Only three length classes and the last word's nonzero flag are live. -/
inductive Shape where
  | empty | one (nz : Bool) | many (nz : Bool)
  deriving DecidableEq

def Shape.note : Shape → Bool → Shape
  | .empty, nz => .one nz
  | .one _, nz | .many _, nz => .many nz

def Shape.accepts : Shape → Bool
  | .empty => false
  | .one _ => true
  | .many nz => nz

inductive Phase where
  | between | scan (borrow nz : Bool) | backMod | backPacked | ready | bad
  deriving DecidableEq

structure Gate where
  phase : Phase
  shape : Shape
  raw : WordHead
  packed : PackedHead
  modulus : WordHead

/-- Admission loans the very same returned heads. A nonready framer
cannot enter the comparator. -/
def fromFramer (s : RawFramer) : Gate :=
  ⟨(match s.phase with | .ready => .between | _ => .bad),.empty,s.input,s.output,s.ruler⟩

/-- The gate makes no data writes. Each scan compares two current bits,
each rewind moves one current head, and the terminal tests are finite. -/
def tick (s : Gate) : Gate × List Bool :=
  match s.phase with
  | .ready | .bad => (s,[])
  | .between =>
    match s.packed.rest with
    | [] => ({s with phase := if s.shape.accepts then .backPacked else .bad},[])
    | .sep::_ => ({s with phase := .bad},[])
    | .data _::_ => ({s with phase := .scan false false},[])
  | .scan b v =>
    match s.packed.rest, s.modulus.rest with
    | .data x::xs, y::ys =>
      (⟨.scan (borrowOut x y b) (v || x),s.shape,s.raw,
        ⟨.data x::s.packed.past,xs⟩,s.modulus.advance y ys⟩,[])
    | .sep::tail, [] =>
      if b then (⟨.backMod,s.shape.note v,s.raw,⟨.sep::s.packed.past,tail⟩,s.modulus⟩,[])
      else ({s with phase := .bad},[])
    | _,_ => ({s with phase := .bad},[])
  | .backMod =>
    match s.modulus.past with
    | [] => ({s with phase := .between},[])
    | b::bs => ({s with modulus := ⟨bs,b::s.modulus.rest⟩},[])
  | .backPacked =>
    match s.packed.past with
    | [] => ({s with phase := .ready},[])
    | c::cs => ({s with packed := ⟨cs,c::s.packed.rest⟩},[])

/-- Early separator or an extra data cell is a width failure at the
actual current heads, without advancing either one. -/
theorem widthMismatch (b v : Bool) (sh : Shape) (raw : WordHead)
    (pre post : List PackedCell) (mp ms : List Bool) (x y : Bool) :
    tick ⟨.scan b v,sh,raw,⟨pre,.sep::post⟩,⟨mp,y::ms⟩⟩ =
      (⟨.bad,sh,raw,⟨pre,.sep::post⟩,⟨mp,y::ms⟩⟩,[]) ∧
    tick ⟨.scan b v,sh,raw,⟨pre,.data x::post⟩,⟨mp,[]⟩⟩ =
      (⟨.bad,sh,raw,⟨pre,.data x::post⟩,⟨mp,[]⟩⟩,[]) := ⟨rfl,rfl⟩

/-- Proof-only fold of the same latch used at each visited column. -/
def borrowScan : List Bool → List Bool → Bool → Bool
  | x::xs, y::ys, b => borrowScan xs ys (borrowOut x y b)
  | _,_, b => b

theorem borrowScan_correct (xs ps : List Bool) (h : xs.length = ps.length) (b : Bool) :
    borrowScan xs ps b = true ↔ represented id xs < represented id ps + bitN b := by
  induction xs generalizing ps b with
  | nil =>
    cases ps with
    | nil => cases b <;> decide
    | cons => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length = ys.length := Nat.succ.inj h
      rw [borrowScan, ih ys he]
      cases x <;> cases y <;> cases b <;>
        simp [represented, borrowOut, carryOut, bitN] <;> omega

/-- Proof-only fold of the nonzero flag; it is an OR, not a word value. -/
def seenScan : List Bool → Bool → Bool
  | [], v => v
  | x::xs, v => seenScan xs (v || x)

theorem seenScan_correct (xs : List Bool) (v : Bool) :
    seenScan xs v = false ↔ v = false ∧ represented id xs = 0 := by
  induction xs generalizing v with
  | nil => simp [seenScan,represented]
  | cons x xs ih =>
    rw [seenScan, ih]
    cases x <;> cases v <;> simp [represented,bitN]

private theorem walk (xs ps : List Bool) (hx : xs.length = ps.length)
    (b v : Bool) (sh : Shape) (raw : WordHead) (pre post : List PackedCell) (mp : List Bool) :
    execute tick xs.length ⟨.scan b v,sh,raw,⟨pre,packet xs++post⟩,⟨mp,ps⟩⟩ =
      (⟨.scan (borrowScan xs ps b) (seenScan xs v),sh,raw,
        ⟨(xs.map PackedCell.data).reverse++pre,.sep::post⟩,⟨ps.reverse++mp,[]⟩⟩,[]) := by
  induction xs generalizing ps b v pre mp with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => simp at hx
  | cons x xs ih =>
    cases ps with
    | nil => simp at hx
    | cons y ps =>
      have he : xs.length = ps.length := Nat.succ.inj hx
      rw [List.length_cons,execute.eq_2]
      change (let t := execute tick xs.length ⟨.scan (borrowOut x y b) (v || x),sh,raw,
        ⟨.data x::pre,packet xs++post⟩,⟨y::mp,ps⟩⟩; (t.1,t.2)) = _
      rw [ih ps he]
      simp [borrowScan,seenScan,List.reverse_cons,List.append_assoc]

private theorem rewindMod (s : Gate) (ps rs : List Bool) :
    execute tick (ps.length+1) {s with phase := .backMod, modulus := ⟨ps,rs⟩} =
      ({s with phase := .between, modulus := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindPacked (s : Gate) (ps rs : List PackedCell) :
    execute tick (ps.length+1) {s with phase := .backPacked, packed := ⟨ps,rs⟩} =
      ({s with phase := .ready, packed := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- A good record charges its pair reads, delimiter, and paid rewind of
the original modulus. Its following packed suffix has not been consumed. -/
theorem word_accept (xs ps : List Bool) (hp : 0 < ps.length) (hlen : xs.length = ps.length)
    (hval : represented id xs < represented id ps) (sh : Shape) (raw : WordHead)
    (pre post : List PackedCell) :
    execute tick (2*ps.length+3) ⟨.between,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩ =
      (⟨.between,sh.note (seenScan xs false),raw,⟨(packet xs).reverse++pre,post⟩,⟨[],ps⟩⟩,[]) := by
  have E : tick ⟨.between,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩ =
      (⟨.scan false false,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩,[]) := by
    cases xs with
    | nil => simp at hlen; omega
    | cons => rfl
  have hbor : borrowScan xs ps false = true := (borrowScan_correct xs ps hlen false).2
    (by simpa [bitN] using hval)
  rw [show 2*ps.length+3 = (xs.length+((ps.length+1)+1))+1 by omega, execute.eq_2,E]
  simp only [List.nil_append]
  rw [execute_add, walk xs ps hlen false false sh raw pre post []]
  simp only [hbor,List.append_nil,List.nil_append]
  rw [execute.eq_2]
  simp only [tick, ite_true, List.nil_append]
  let s : Gate := ⟨.backMod,sh.note (seenScan xs false),raw,⟨.sep::(xs.map PackedCell.data).reverse++pre,post⟩,⟨ps.reverse,[]⟩⟩
  have h := rewindMod s ps.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  simpa [s,packet,List.reverse_append,List.append_assoc] using h

/-- At the first bad range delimiter, the unread next record is still
on the same tape. In particular comparison is strict, so equality fails. -/
theorem word_reject_range (xs ps : List Bool) (hp : 0 < ps.length) (hlen : xs.length = ps.length)
    (hval : represented id ps ≤ represented id xs) (sh : Shape) (raw : WordHead)
    (pre post : List PackedCell) :
    execute tick (ps.length+2) ⟨.between,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩ =
      (⟨.bad,sh,raw,⟨(xs.map PackedCell.data).reverse++pre,.sep::post⟩,⟨ps.reverse,[]⟩⟩,[]) := by
  have E : tick ⟨.between,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩ =
      (⟨.scan false false,sh,raw,⟨pre,packet xs++post⟩,⟨[],ps⟩⟩,[]) := by
    cases xs with
    | nil => simp at hlen; omega
    | cons => rfl
  have hb : borrowScan xs ps false = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hh := (borrowScan_correct xs ps hlen false).mp ht
    simp [bitN] at hh
    omega
  rw [show ps.length+2 = (xs.length+1)+1 by omega,execute.eq_2,E]
  simp only [List.nil_append]
  rw [execute_add, walk xs ps hlen false false sh raw pre post []]
  simp [hb,execute,tick]

def rows (ws : List (List Bool)) : List PackedCell := ws.flatMap packet

def rowShape : Shape → List (List Bool) → Shape
  | sh, [] => sh
  | sh, w::ws => rowShape (sh.note (seenScan w false)) ws

private theorem shape_keeps_seen (ws : List (List Bool)) (sh : Shape) (h : sh ≠ .empty) :
    rowShape sh ws ≠ .empty := by
  induction ws generalizing sh with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    cases sh <;> simp [Shape.note]

private theorem shape_snoc (ws : List (List Bool)) (w : List Bool) (sh : Shape) :
    rowShape sh (ws++[w]) = (rowShape sh ws).note (seenScan w false) := by
  induction ws generalizing sh with
  | nil => rfl
  | cons u ws ih => exact ih _

/-- The saturating finite state enforces precisely the dense shape:
one word (possibly zero), or multiple words with a nonzero top word. -/
theorem shape_accepts_iff (ws : List (List Bool)) :
    (rowShape .empty ws).accepts = true ↔
      ws.length = 1 ∨ (1 < ws.length ∧ represented id (ws.getLastD []) ≠ 0) := by
  rcases List.eq_nil_or_concat ws with h | ⟨pre,w,h⟩
  · subst ws
    decide
  · subst ws
    rw [List.concat_eq_append]
    rw [shape_snoc, List.getLastD_concat,List.length_append,List.length_singleton]
    have hn : seenScan w false = true ↔ represented id w ≠ 0 := by
      have hh := seenScan_correct w false
      constructor
      · intro ht hz
        have hf := hh.mpr ⟨rfl,hz⟩
        rw [ht] at hf
        contradiction
      · intro hz
        apply Bool.eq_true_of_ne_false
        intro hf
        exact hz (hh.mp hf).2
    cases pre with
    | nil => simp [rowShape,Shape.note,Shape.accepts]
    | cons u us =>
      have hh : rowShape .empty (u::us) ≠ .empty := by
        change rowShape (.one (seenScan u false)) us ≠ .empty
        exact shape_keeps_seen us _ (by intro h; cases h)
      cases h' : rowShape .empty (u::us) with
      | empty => exact False.elim (hh h')
      | one nz | many nz => simp [Shape.note,Shape.accepts,hn]

private theorem scanRows (ws : List (List Bool)) (ps : List Bool) (hp : 0 < ps.length)
    (h : ∀ w ∈ ws, w.length = ps.length ∧ represented id w < represented id ps)
    (sh : Shape) (raw : WordHead) (pre post : List PackedCell) :
    execute tick ((2*ps.length+3)*ws.length) ⟨.between,sh,raw,⟨pre,rows ws++post⟩,⟨[],ps⟩⟩ =
      (⟨.between,rowShape sh ws,raw,⟨(rows ws).reverse++pre,post⟩,⟨[],ps⟩⟩,[]) := by
  induction ws generalizing sh pre with
  | nil => simp [rows,rowShape,execute]
  | cons w ws ih =>
    obtain ⟨hl,hv⟩ := h w List.mem_cons_self
    have ht : ∀ a ∈ ws, a.length = ps.length ∧ represented id a < represented id ps :=
      fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hc : rows (w::ws) = packet w ++ rows ws := rfl
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,execute_add,hc,List.append_assoc,
      word_accept w ps hp hl hv]
    simp only [List.nil_append]
    rw [ih ht]
    simp [rowShape,List.reverse_append,List.append_assoc]

private theorem rows_length (ws : List (List Bool)) (n : Nat)
    (h : ∀ w ∈ ws, w.length = n) : (rows ws).length = (n+1)*ws.length := by
  induction ws with
  | nil => simp [rows]
  | cons w ws ih =>
    have hl := h w List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (packet w++rows ws).length = _
    simp only [List.length_append,packet,List.length_map,List.length_cons,List.length_nil,hl,ht,Nat.mul_succ]
    omega

def gateSteps (n count : Nat) : Nat := (3*n+4)*count+2

/-- Every checked word is scanned and rewound against the original ruler;
the whole packed input is then physically rewound in place. -/
theorem gate_accept (ws : List (List Bool)) (ps : List Bool) (hp : 0 < ps.length)
    (h : ∀ w ∈ ws, w.length = ps.length ∧ represented id w < represented id ps)
    (hc : (rowShape .empty ws).accepts = true) (raw : WordHead) :
    execute tick (gateSteps ps.length ws.length) ⟨.between,.empty,raw,⟨[],rows ws⟩,⟨[],ps⟩⟩ =
      (⟨.ready,rowShape .empty ws,raw,⟨[],rows ws⟩,⟨[],ps⟩⟩,[]) := by
  have hlen := rows_length ws ps.length (fun w hw => (h w hw).1)
  have he := scanRows ws ps hp h .empty raw [] []
  simp only [List.append_nil] at he
  rw [show gateSteps ps.length ws.length = (2*ps.length+3)*ws.length+(((rows ws).length+1)+1) by
    rw [gateSteps,hlen]; ring,execute_add,he]
  simp only [List.nil_append]
  rw [execute.eq_2]
  simp only [tick,hc,ite_true,List.nil_append]
  let s : Gate := ⟨.backPacked,rowShape .empty ws,raw,⟨(rows ws).reverse,[]⟩,⟨[],ps⟩⟩
  have hr := rewindPacked s (rows ws).reverse []
  simpa only [s,List.length_reverse,List.reverse_reverse,List.append_nil] using hr

/-- The final shape guard rejects even when every scalar range check
passed. It does not confuse trailing high padding with canonical zero. -/
theorem gate_reject_shape (ws : List (List Bool)) (ps : List Bool) (hp : 0 < ps.length)
    (h : ∀ w ∈ ws, w.length = ps.length ∧ represented id w < represented id ps)
    (hc : (rowShape .empty ws).accepts = false) (raw : WordHead) :
    execute tick ((2*ps.length+3)*ws.length+1) ⟨.between,.empty,raw,⟨[],rows ws⟩,⟨[],ps⟩⟩ =
      (⟨.bad,rowShape .empty ws,raw,⟨(rows ws).reverse,[]⟩,⟨[],ps⟩⟩,[]) := by
  have he := scanRows ws ps hp h .empty raw [] []
  simp only [List.append_nil] at he
  rw [execute_add,he]
  simp [execute,tick,hc]

/-- Literal continuation from the existing physical RawFramer. The
reference source below is used only to state what that already executed
framer returned. The gate's actual starting heads are those in its result. -/
theorem gate_after_rawFramer (m : Nat) (ws : List (List Bool)) (ps : List Bool)
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ w ∈ ws, w.length = m)
    (hval : ∀ w ∈ ws, represented id (w++[false]) < represented id ps)
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true) :
    let fr := (execute rawFramerTick (framingSteps m ws.length) (rawFramerInput ws.flatten ps)).1
    execute tick (gateSteps ps.length ws.length) (fromFramer fr) =
      (⟨.ready,rowShape .empty (ws.map fun w => w++[false]),
        fr.input,fr.output,fr.ruler⟩,[]) := by
  dsimp only
  rw [rawFramingRun m ws ps hm hp hw]
  let zs := ws.map fun w => w++[false]
  have hrows : rows zs = framedWords ws := by
    simp only [zs,rows,framedWords,List.flatMap_map]
  have hh : ∀ w ∈ zs, w.length = ps.length ∧ represented id w < represented id ps := by
    intro w hw'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw'
    refine ⟨?_,hval u hu⟩
    simp [hw u hu,hp]
  have hr := gate_accept zs ps (by omega) hh hc ⟨ws.flatten.reverse,[]⟩
  have hz : zs.length = ws.length := List.length_map _
  rw [hz] at hr
  change execute tick (gateSteps ps.length ws.length)
    ⟨.between,.empty,⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩⟩ = _
  rw [hrows] at hr
  exact hr

end PrimeFieldTapeLedger.ReducedAddTape.PublicPackedRangeGate
