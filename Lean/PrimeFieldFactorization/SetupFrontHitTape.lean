import PrimeFieldFactorization.PrimarySetupLedger
import PrimeFieldFactorization.TapeStages

/-! A mounted, paid cache read after front insertion.  No key or value width
is stored in the finite control; each head consults only its current cell.
The tape whose movement is modeled by a zipper is not modified, and is
rewound to the identical cell before the next request.  Query input is a
one-way tape; output is an append-only one-symbol-per-tick channel. -/
namespace PrimeFieldSetupLedger.FrontHitTape
open PrimeFieldTapeLedger

inductive Frag where
  | bit (b : Bool) | sep | stop
  deriving DecidableEq

inductive Cell where
  | mark | data (f : Frag)
  deriving DecidableEq

inductive Phase where
  | compare | read | rewind | reject
  deriving DecidableEq

structure State where
  mode : Phase
  query : List (Option Bool)
  left : List Cell
  right : List Cell
  deriving DecidableEq

/-- This implements a read-only head's left move, not a branch in the
finite control on the adjacent cell.  A malformed left boundary rejects. -/
def retreat (q : List (Option Bool)) (l r : List Cell) : State :=
  match l with
  | [] => ⟨.reject, q, [], r⟩
  | c :: cs => ⟨.rewind, q, cs, c :: r⟩

def tick (s : State) : State × List (Option Bool) :=
  match s.mode with
  | .compare =>
    match s.query, s.right with
    | some a :: qs, .data (.bit b) :: rs =>
      if a = b then (⟨.compare, qs, .data (.bit b) :: s.left, rs⟩, [])
      else ({s with mode := .reject}, [])
    | none :: qs, .data .sep :: rs =>
      (⟨.read, qs, .data .sep :: s.left, rs⟩, [])
    | _, _ => ({s with mode := .reject}, [])
  | .read =>
    match s.right with
    | .data (.bit b) :: rs =>
      (⟨.read, s.query, .data (.bit b) :: s.left, rs⟩, [some b])
    | .data .stop :: _ => (retreat s.query s.left s.right, [none])
    | _ => ({s with mode := .reject}, [])
  | .rewind =>
    match s.right with
    | .mark :: rs => (⟨.compare, s.query, .mark :: s.left, rs⟩, [])
    | .data _ :: _ => (retreat s.query s.left s.right, [])
    | _ => ({s with mode := .reject}, [])
  | .reject => (s, [])

def cells : List Frag → List Cell := List.map Cell.data
def bits : List Bool → List Frag := List.map Frag.bit
def frame (bs : List Bool) : List (Option Bool) := bs.map some ++ [none]

def ready (q : List (Option Bool)) (r : List Cell) : State :=
  ⟨.compare, q, [.mark], r⟩

private def backStart (p : List Frag) (r : List Cell) (q : List (Option Bool)) : State :=
  match p with
  | [] => ⟨.rewind, q, [], .mark :: r⟩
  | x :: xs => ⟨.rewind, q, cells xs ++ [.mark], .data x :: r⟩

private theorem rewind_correct (p : List Frag) (r : List Cell) (q : List (Option Bool)) :
    execute tick (p.length+1) (backStart p r q) =
      (ready q (cells p.reverse ++ r), []) := by
  induction p generalizing r with
  | nil => rfl
  | cons x xs ih =>
    have h : tick (backStart (x::xs) r q) = (backStart xs (.data x :: r) q, []) := by
      cases xs <;> rfl
    rw [List.length_cons, execute.eq_2, h]
    change ((execute tick (xs.length+1) (backStart xs (.data x :: r) q)).1,
      [] ++ (execute tick (xs.length+1) (backStart xs (.data x :: r) q)).2) = _
    rw [ih]
    simp [cells,List.append_assoc]


private def readStart (p : List Frag) (v : List Bool)
    (tail : List Cell) (q : List (Option Bool)) : State :=
  ⟨.read, q, cells p ++ [.mark], cells (bits v) ++ .data .stop :: tail⟩

private theorem read_correct (p : List Frag) (v : List Bool) (tail : List Cell)
    (q : List (Option Bool)) :
    execute tick (v.length+1) (readStart p v tail q) =
      (backStart ((bits v).reverse ++ p) (.data .stop :: tail) q, frame v) := by
  induction v generalizing p with
  | nil => cases p <;> rfl
  | cons b vs ih =>
    have h : tick (readStart p (b::vs) tail q) =
        (readStart (.bit b :: p) vs tail q, [some b]) := rfl
    rw [List.length_cons, execute.eq_2, h]
    change ((execute tick (vs.length+1) (readStart (.bit b :: p) vs tail q)).1,
      [some b] ++ (execute tick (vs.length+1) (readStart (.bit b :: p) vs tail q)).2) = _
    rw [ih]
    simp [bits,frame,List.append_assoc]


private def cmpStart (p : List Frag) (x v : List Bool)
    (tail : List Cell) (q : List (Option Bool)) : State :=
  ⟨.compare, frame x ++ q, cells p ++ [.mark],
    cells (bits x) ++ .data .sep :: (cells (bits v) ++ .data .stop :: tail)⟩

private theorem compare_correct (p : List Frag) (x v : List Bool)
    (tail : List Cell) (q : List (Option Bool)) :
    execute tick (x.length+1) (cmpStart p x v tail q) =
      (readStart (.sep :: (bits x).reverse ++ p) v tail q, []) := by
  induction x generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have h : tick (cmpStart p (b::bs) v tail q) =
        (cmpStart (.bit b :: p) bs v tail q, []) := by cases b <;> rfl
    rw [List.length_cons, execute.eq_2, h]
    change ((execute tick (bs.length+1) (cmpStart (.bit b :: p) bs v tail q)).1,
      [] ++ (execute tick (bs.length+1) (cmpStart (.bit b :: p) bs v tail q)).2) = _
    rw [ih]
    simp [bits,List.append_assoc]


def record (k v : List Bool) : List Cell :=
  cells (bits k) ++ .data .sep :: (cells (bits v) ++ [.data .stop])

def hitTime (k v : List Bool) := 2*k.length + 2*v.length + 4

/-- One complete front-hit cycle; the old cache suffix and next query input
are arbitrary, and no free reset or output conversion is used. -/
theorem one_hit (k v : List Bool) (tail : List Cell) (q : List (Option Bool)) :
    execute tick (hitTime k v) (ready (frame k ++ q) (record k v ++ tail)) =
      (ready q (record k v ++ tail), frame v) := by
  let p := Frag.sep :: (bits k).reverse
  let u := (bits v).reverse ++ p
  have ht : hitTime k v = ((k.length+1) + (v.length+1)) + (u.length+1) := by
    simp [hitTime,u,p,bits]; omega
  have hstart : ready (frame k ++ q) (record k v ++ tail) = cmpStart [] k v tail q := by
    simp [ready,record,cmpStart,cells,List.append_assoc]
  have hc : execute tick (k.length+1) (cmpStart [] k v tail q) =
      (readStart p v tail q, []) := by simpa [p] using compare_correct [] k v tail q
  rw [hstart,ht,execute_add,execute_add,hc]
  simp only [read_correct, List.nil_append]
  change ((execute tick (u.length+1) (backStart u (.data .stop :: tail) q)).1,
    frame v ++ (execute tick (u.length+1) (backStart u (.data .stop :: tail) q)).2) = _
  rw [rewind_correct]
  simp [u,p,record,cells,List.append_assoc]

/-- Fixed public binary, little-endian key representation, including one
zero bit for zero.  Encoding is an interface specification, not done by tick. -/
def keyBits (k : Nat) := (List.range (k.log2+1)).map k.testBit

def pack (encode : V → List Bool) : List (Nat × V) → List Cell
  | [] => []
  | (k,v) :: xs => record (keyBits k) (encode v) ++ pack encode xs

def frames (bs : List Bool) : Nat → List (Option Bool)
  | 0 => []
  | n+1 => frame bs ++ frames bs n

/-- Split the actual measured front-cycle cost between the official key
and value tariffs. No claim is made for misses or a non-front hit. -/
def frontCmp (k _j : Nat) := 2*(keyBits k).length+2
def frontRead (encode : V → List Bool) (_k : Nat) (v : V) := 2*(encode v).length+2

/-- For n already-mounted consecutive requests of the current front key:
the official values, absence of installations, zero construction, unchanged
cache and exact access tariff all agree with a single uninterrupted physical
run. The first insertion, external serialization and framing are excluded. -/
theorem repeated_front_hits (encode : V → List Bool) (store : Nat → V → Nat)
    (build : Nat → V × Nat) (k : Nat) (v : V) (s : List (Nat × V))
    (n : Nat) (q : List (Option Bool)) :
    let cache := (k,v)::s
    let r := run frontCmp (frontRead encode) store build (List.replicate n k) cache
    r.values = List.replicate n v ∧ r.cache = cache ∧ r.installed = [] ∧
    r.cost.construction = 0 ∧ r.cost.accesses = n * hitTime (keyBits k) (encode v) ∧
    execute tick r.cost.accesses (ready (frames (keyBits k) n ++ q) (pack encode cache)) =
      (ready q (pack encode cache), frames (encode v) n) := by
  induction n with
  | zero => simp [run,frames,execute]
  | succ n ih =>
    obtain ⟨hv, hc, hi, hcon, ha, he⟩ := ih
    simp only [List.replicate_succ, run, request, lookup, ite_true,
      List.nil_append, Nat.zero_add]
    refine ⟨by rw [hv], hc, hi, hcon, ?_, ?_⟩
    · rw [ha,Nat.succ_mul]
      simp only [frontCmp,frontRead,hitTime]; omega
    · rw [ha] at he ⊢
      have ht : frontCmp k k + frontRead encode k v = hitTime (keyBits k) (encode v) := by
        simp [frontCmp,frontRead,hitTime]; omega
      rw [ht, execute_add]
      simp only [frames,List.append_assoc,pack,one_hit]
      simpa only [pack] using congrArg (fun z : State × List (Option Bool) =>
        (z.1, frame (encode v) ++ z.2)) he

end PrimeFieldSetupLedger.FrontHitTape
