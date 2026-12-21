import PrimeFieldFactorization.MountedWordFrameStack
import PrimeFieldFactorization.ConductorGateTape

namespace PrimeFieldSetupLedger.RawCandidateLower
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job Stage)
abbrev Cell := WordFrameCell Unit

/-- The input zipper keeps both the actual consumed history and the
unopened candidate suffix. The payload is the existing one-slot word
frame layout: little-endian data, port, continuation tag. -/
structure Cursor where
  past : List Cell
  rest : List Cell

inductive State where
  | loading (source : Cursor) (backwards : List Bool) (later : List Job)
  | rewind (source : Cursor) (backwards forward : List Bool) (later : List Job)
  | expectTag (source : Cursor) (word : List Bool) (later : List Job)
  | gate (mounted : ConductorGateTape.State) (unopened : Cursor)
  | malformed (source : Cursor) (operand : WordHead) (later : List Job)

def start (source : Cursor) (later : List Job) : State := .loading source [] later

def lowerAt (bs : List Bool) (later : List Job) : ConductorGateTape.State :=
  .running (.lower ⟨.low,[],bs⟩) later []

/-- A raw bit tick advances the source and writes a bit behind the
destination head. Rewind moves only that actual destination head.
The tag tick moves the physical operand into the original gate
controller; no numeric decode or tape encoder is executed there. -/
def tick : State → State × List (Stage × Bool)
  | .loading s dst todo =>
    match s.rest with
    | .data b::tail => (.loading ⟨.data b::s.past,tail⟩ (b::dst) todo,[])
    | .port::tail => (.rewind ⟨.port::s.past,tail⟩ dst [] todo,[])
    | _ => (.malformed s ⟨dst,[]⟩ todo,[])
  | .rewind s dst rev todo =>
    match dst with
    | [] => (.expectTag s rev todo,[])
    | b::tail => (.rewind s tail (b::rev) todo,[])
  | .expectTag s word todo =>
    match s.rest with
    | .frame ()::tail => (.gate (lowerAt word todo) ⟨.frame ()::s.past,tail⟩,[])
    | _ => (.malformed s ⟨[],word⟩ todo,[])
  | .gate q s =>
    let z := ConductorGateTape.tick q
    (.gate z.1 s,z.2)
  | s@(.malformed _ _ _) => (s,[])

/-- Encoding of the existing single-slot frame, only used in statements
about genuine source input and in fixtures. -/
def frame (bs : List Bool) : List Cell :=
  bs.map .data++[.port,.frame ()]

theorem frame_compatible (bs : List Bool) (rest : List Cell) :
    wordFrameImage (fun _ => bs) 1 () rest=frame bs++rest := by
  simp [wordFrameImage,wordFramePrefix,frame,List.append_assoc]

def installed (bs : List Bool) (past rest : List Cell) : Cursor :=
  ⟨(frame bs).reverse++past,rest⟩

private theorem read_prefix (bs dst : List Bool) (past rest : List Cell) (todo : List Job) :
    execute tick bs.length (.loading ⟨past,bs.map .data++rest⟩ dst todo) =
      (.loading ⟨bs.reverse.map .data++past,rest⟩ (bs.reverse++dst) todo,[]) := by
  induction bs generalizing past dst with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,tick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewind_word (bs rest : List Bool) (source : Cursor) (todo : List Job) :
    execute tick (bs.length+1) (.rewind source bs rest todo) =
      (.expectTag source (bs.reverse++rest) todo,[]) := by
  induction bs generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.cons_append]

private theorem before_tag (bs : List Bool) (past rest : List Cell) (todo : List Job) :
    execute tick (2*bs.length+2) (start ⟨past,bs.map .data++ .port::rest⟩ todo) =
      (.expectTag ⟨.port::(bs.reverse.map .data++past),rest⟩ bs todo,[]) := by
  have P := read_prefix bs [] past (.port::rest) todo
  let c : Cursor := ⟨.port::(bs.reverse.map .data++past),rest⟩
  have Q : tick (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ (bs.reverse++[]) todo) =
      (.rewind c bs.reverse [] todo,[]) := by simp [tick,c]
  have R := rewind_word bs.reverse [] c todo
  have sum : 2*bs.length+2=bs.length+(bs.reverse.length+1+1) := by
    simp only [List.length_reverse]
    omega
  rw [sum,start,execute_add,P]
  change execute tick (bs.reverse.length+1+1)
      (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ (bs.reverse++[]) todo) =
    (.expectTag c bs todo,[])
  rw [execute.eq_2,Q]
  simp only [R,List.reverse_reverse,List.append_nil]

/-- Exactly one genuine framed word is consumed. The original lower
job gets the physically rewound data and the other jobs and candidate
suffix remain literally unchanged. -/
theorem framed_to_lower (bs : List Bool) (past rest : List Cell) (todo : List Job) :
    execute tick (2*bs.length+3) (start ⟨past,frame bs++rest⟩ todo) =
      (.gate (lowerAt bs todo) (installed bs past rest),[]) := by
  have E : frame bs++rest=bs.map .data++ .port::.frame ()::rest := by
    simp [frame,List.append_assoc]
  rw [E,show 2*bs.length+3=(2*bs.length+2)+1 by omega,execute_add,before_tag]
  simp [installed,frame,execute,tick,List.reverse_append,List.map_reverse]

/-- For canonical input the gate is literally the existing conductor
start state. Only its first job is now made from raw input; the other
five jobs are still supplied. The specification list is not evaluated
by this runtime loader. -/
theorem canonical_gate (w q : Nat) (d : PrimeFieldFactorization.ConductorScan.Data)
    (past rest : List Cell) :
    let bs := canonicalBits w q
    let todo := ((ConductorGateTape.specs w d q).map ConductorGateTape.Spec.job).tail
    execute tick (2*w+3) (start ⟨past,frame bs++rest⟩ todo) =
      (.gate (ConductorGateTape.start w d q) (installed bs past rest),[]) := by
  have W : (canonicalBits w q).length=w := by simp [canonicalBits,encode_length]
  have E : lowerAt (canonicalBits w q) (((ConductorGateTape.specs w d q).map ConductorGateTape.Spec.job).tail) =
      ConductorGateTape.start w d q := by rfl
  simpa only [W,E] using framed_to_lower (canonicalBits w q) past rest
    (((ConductorGateTape.specs w d q).map ConductorGateTape.Spec.job).tail)

def hasTag : List Cell → Bool
  | .frame ()::_ => true
  | _ => false

/-- A missing frame tag is reported as malformed without reading a
candidate cell further into the suffix and without a gate event. -/
theorem missing_tag (bs : List Bool) (past rest : List Cell) (todo : List Job)
    (absent : hasTag rest=false) :
    execute tick (2*bs.length+3) (start ⟨past,bs.map .data++ .port::rest⟩ todo) =
      (.malformed ⟨.port::(bs.reverse.map .data++past),rest⟩ ⟨[],bs⟩ todo,[]) := by
  rw [show 2*bs.length+3=(2*bs.length+2)+1 by omega,execute_add,before_tag]
  cases rest with
  | nil => rfl
  | cons marker tail =>
    cases marker with
    | data | port => rfl
    | frame u => cases u; cases absent

/-- A frame tag before the word's port delimiter is likewise rejected
at that position; the tag and all following cells are unopened. -/
theorem missing_port (bs : List Bool) (past rest : List Cell) (todo : List Job) :
    execute tick (bs.length+1) (start ⟨past,bs.map .data++ .frame ()::rest⟩ todo) =
      (.malformed ⟨bs.reverse.map .data++past,.frame ()::rest⟩ ⟨bs.reverse,[]⟩ todo,[]) := by
  rw [start,execute_add,read_prefix]
  simp [execute,tick]

/-- After handoff, the real gate clock, including the first lower probe,
is the sole execution; it never consults the unread candidate suffix. -/
theorem gate_clock (q : ConductorGateTape.State) (s : Cursor) (n : Nat) :
    execute tick n (.gate q s) =
      let z := execute ConductorGateTape.tick n q
      (.gate z.1 s,z.2) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

/-- The first original lower-job transition reads the actual loaded
low bit, advances that operand head, and leaves the other jobs and
the input cursor unchanged. -/
theorem first_lower_tick (b : Bool) (bs : List Bool) (past rest : List Cell) (todo : List Job) :
    execute tick (2*(b::bs).length+4) (start ⟨past,frame (b::bs)++rest⟩ todo) =
      (.gate (.running (.lower ⟨.high false,[b],bs⟩) todo []) (installed (b::bs) past rest),[]) := by
  rw [show 2*(b::bs).length+4=(2*(b::bs).length+3)+1 by omega,execute_add,framed_to_lower]
  rfl

/-- Literal composition with any subsequent segment of the original
gate controller. This includes the actual first lower test and probe,
not merely equality of the mounted data. -/
theorem canonical_gate_clock (w q n : Nat) (d : PrimeFieldFactorization.ConductorScan.Data)
    (past rest : List Cell) :
    let bs := canonicalBits w q
    let todo := ((ConductorGateTape.specs w d q).map ConductorGateTape.Spec.job).tail
    let z := execute ConductorGateTape.tick n (ConductorGateTape.start w d q)
    execute tick (2*w+3+n) (start ⟨past,frame bs++rest⟩ todo) =
      (.gate z.1 (installed bs past rest),z.2) := by
  dsimp only
  rw [execute_add,canonical_gate]
  simp only [gate_clock,List.nil_append]

end PrimeFieldSetupLedger.RawCandidateLower
