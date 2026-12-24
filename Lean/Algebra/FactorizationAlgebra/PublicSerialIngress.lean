import FactorizationAlgebra.PublicFirstBranchTape
import FactorizationAlgebra.PublicNonmonicLinearOutput

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress

set_option autoImplicit false

open PrimeFieldFactorization Polynomial PublicFactorInputCodec

/-- Each header datum is encoded as (1, b); a lone 0 finishes the
modulus. The remainder is the existing unescaped coefficient stream. -/
def header : List Bool → List Bool
  | [] => []
  | b::bs => true::b::header bs

def wire (modulus raw : List Bool) : List Bool := header modulus ++ false :: raw

theorem header_length (xs : List Bool) : (header xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [header,List.length_cons,ih]; omega

inductive Axis where
  | input | modulus | payload

inductive Mode where
  | tag | digit | payload | back (a : Axis) | done | bad

structure Heads where
  input : WordHead
  modulus : WordHead
  payload : WordHead

structure Loader where
  mode : Mode
  heads : Heads

def axisGet (a : Axis) (s : Heads) : WordHead :=
  match a with
  | .input => s.input
  | .modulus => s.modulus
  | .payload => s.payload

def axisSet (a : Axis) (s : Heads) (h : WordHead) : Heads :=
  match a with
  | .input => {s with input := h}
  | .modulus => {s with modulus := h}
  | .payload => {s with payload := h}

def nextMode : Axis → Mode
  | .input => .back .modulus
  | .modulus => .back .payload
  | .payload => .done

def appendBit (h : WordHead) (b : Bool) : WordHead := ⟨b::h.past, h.rest⟩

/-- One step reads at most the current input cell, writes at most one
destination, or moves one selected head by one cell. No decoding of a
host natural or creation of a mounted word occurs in the transition. -/
def loadTick (s : Loader) : Loader × List Bool :=
  let H := s.heads
  match s.mode with
  | .tag =>
    match H.input.rest with
    | [] => (⟨.bad,H⟩,[])
    | true::rs => (⟨.digit,{H with input := H.input.advance true rs}⟩,[])
    | false::rs => (⟨.payload,{H with input := H.input.advance false rs}⟩,[])
  | .digit =>
    match H.input.rest with
    | [] => (⟨.bad,H⟩,[])
    | b::rs => (⟨.tag,{H with input := H.input.advance b rs, modulus := appendBit H.modulus b}⟩,[])
  | .payload =>
    match H.input.rest with
    | [] => (⟨.back .input,H⟩,[])
    | b::rs => (⟨.payload,{H with input := H.input.advance b rs, payload := appendBit H.payload b}⟩,[])
  | .back a =>
    match axisGet a H with
    | ⟨[],_⟩ => (⟨nextMode a,H⟩,[])
    | ⟨b::bs,rs⟩ => (⟨.back a, axisSet a H ⟨bs,b::rs⟩⟩,[])
  | .done | .bad => (s,[])

theorem read_header (ps tail ip mp rp wp wr : List Bool) :
    execute loadTick (2*ps.length+1)
      ⟨.tag,⟨⟨ip,wire ps tail⟩,⟨mp,rp⟩,⟨wp,wr⟩⟩⟩ =
      (⟨.payload,⟨⟨false::(header ps).reverse++ip,tail⟩,⟨ps.reverse++mp,rp⟩,⟨wp,wr⟩⟩⟩,[]) := by
  induction ps generalizing ip mp with
  | nil => rfl
  | cons b ps ih =>
    rw [show 2*(b::ps).length+1 = (2*ps.length+1)+1+1 by simp; omega]
    simp only [execute.eq_2,wire,header,List.cons_append,loadTick,WordHead.advance,appendBit,List.nil_append]
    change execute loadTick (2*ps.length+1)
      ⟨.tag,⟨⟨b::true::ip,wire ps tail⟩,⟨b::mp,rp⟩,⟨wp,wr⟩⟩⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem read_payload (raw ip pp pr : List Bool) (m : WordHead) :
    execute loadTick (raw.length+1) ⟨.payload,⟨⟨ip,raw⟩,m,⟨pp,pr⟩⟩⟩ =
      (⟨.back .input,⟨⟨raw.reverse++ip,[]⟩,m,⟨raw.reverse++pp,pr⟩⟩⟩,[]) := by
  induction raw generalizing ip pp with
  | nil => rfl
  | cons b raw ih =>
    rw [show (b::raw).length+1= (raw.length+1)+1 by simp,execute.eq_2]
    simp only [loadTick,WordHead.advance,appendBit,List.nil_append,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem get_set (a : Axis) (H : Heads) (h : WordHead) :
    axisGet a (axisSet a H h) = h := by cases a <;> rfl

theorem set_set (a : Axis) (H : Heads) (h h' : WordHead) :
    axisSet a (axisSet a H h) h' = axisSet a H h' := by cases a <;> rfl

theorem rewind_axis (a : Axis) (H : Heads) (bs rs : List Bool) :
    execute loadTick (bs.length+1) ⟨.back a,axisSet a H ⟨bs,rs⟩⟩ =
      (⟨nextMode a,axisSet a H ⟨[],bs.reverse++rs⟩⟩,[]) := by
  induction bs generalizing rs with
  | nil => simp [execute,loadTick,get_set]
  | cons b bs ih =>
    rw [show (b::bs).length+1= (bs.length+1)+1 by simp,execute.eq_2]
    simp only [loadTick,get_set,set_set,List.nil_append,ih]
    simp [List.reverse_cons,List.append_assoc]

def initial (w : List Bool) : Loader := ⟨.tag,⟨⟨[],w⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩

def loadBudget (ps raw : List Bool) : Nat := 5*ps.length+3*raw.length+6

/-- Externally only the one serialized input is mounted. After loading,
the old dispatch takes ownership of the exact two working heads, while
the original tape remains physically restored. -/
inductive State where
  | loading (s : Loader)
  | dispatch (wire : WordHead) (s : PublicFirstBranchTape.State)

def handoff (H : Heads) : PublicFirstBranchTape.State :=
  .loading (.preparing (.framing ⟨.start,H.payload,H.modulus,⟨[],[]⟩⟩) ⟨[],[]⟩)

def tick : State → State × List Bool
  | .loading s =>
    match s.mode with
    | .done => (.dispatch s.heads.input (handoff s.heads),[])
    | _ => let q := loadTick s; (.loading q.1,q.2)
  | .dispatch w s =>
    let q := PublicFirstBranchTape.tick s
    (.dispatch w q.1,q.2)

private theorem load_lift_stable (s : Loader) (n : Nat)
    (H : ∀ i, i < n → (execute loadTick i s).1.mode ≠ .done) :
    execute tick n (.loading s) =
      let q := execute loadTick n s
      (.loading q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h : s.mode ≠ .done := H 0 (Nat.zero_lt_succ n)
    have E : tick (.loading s) = (.loading (loadTick s).1,(loadTick s).2) := by
      cases z : s.mode <;> simp [tick,z] at h ⊢
    simp only [execute.eq_2,E]
    rw [ih]
    intro i hi
    have hh := H (i+1) (by omega)
    rw [execute.eq_2] at hh
    exact hh

private theorem rewind_axis_wait (a : Axis) (H : Heads) (bs rs : List Bool) :
    execute loadTick bs.length ⟨.back a,axisSet a H ⟨bs,rs⟩⟩ =
      (⟨.back a,axisSet a H ⟨[],bs.reverse++rs⟩⟩,[]) := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [loadTick,get_set,set_set,List.nil_append,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem loader_last (ps raw : List Bool) :
    execute loadTick (loadBudget ps raw - 1) (initial (wire ps raw)) =
      (⟨.back .payload,⟨⟨[],wire ps raw⟩,⟨[],ps⟩,⟨[],raw⟩⟩⟩,[]) := by
  let L := (wire ps raw).length
  have E : loadBudget ps raw - 1 =
      (2*ps.length+1)+(raw.length+1)+(L+1)+(ps.length+1)+raw.length := by
    unfold loadBudget L wire
    simp only [List.length_append,List.length_cons,header_length]
    omega
  rw [E,execute_add,execute_add,execute_add,execute_add]
  simp only [initial,read_header,List.append_nil,List.nil_append,read_payload]
  have F : (wire ps raw).reverse = raw.reverse ++ false :: (header ps).reverse := by
    simp [wire,List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [← F]
  have rin := rewind_axis .input
       ⟨⟨[],[]⟩,⟨ps.reverse,[]⟩,⟨raw.reverse,[]⟩⟩ (wire ps raw).reverse []
  have rmod := rewind_axis .modulus
       ⟨⟨[],wire ps raw⟩,⟨[],[]⟩,⟨raw.reverse,[]⟩⟩ ps.reverse []
  have rpayload := rewind_axis_wait .payload
       ⟨⟨[],wire ps raw⟩,⟨[],ps⟩,⟨[],[]⟩⟩ raw.reverse []
  simp only [axisSet,nextMode,List.length_reverse,List.reverse_reverse,List.append_nil] at rin rmod rpayload
  dsimp only [L]
  simp only [rin,rmod,rpayload,List.nil_append]

theorem loader_exact (ps raw : List Bool) :
    execute loadTick (loadBudget ps raw) (initial (wire ps raw)) =
      (⟨.done,⟨⟨[],wire ps raw⟩,⟨[],ps⟩,⟨[],raw⟩⟩⟩,[]) := by
  rw [show loadBudget ps raw = loadBudget ps raw - 1 + 1 by unfold loadBudget; omega,
    execute_add,loader_last]
  rfl

private theorem done_idle (s : Loader) (h : s.mode = .done) (n : Nat) :
    execute loadTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,loadTick,h,ih,List.nil_append]

private theorem not_done_early (ps raw : List Bool) (i : Nat) (hi : i < loadBudget ps raw) :
    (execute loadTick i (initial (wire ps raw))).1.mode ≠ .done := by
  intro hiDone
  have E : loadBudget ps raw - 1 = i+(loadBudget ps raw - 1-i) := by omega
  have H := loader_last ps raw
  rw [E,execute_add] at H
  dsimp only at H
  rw [done_idle _ hiDone] at H
  have Hm := congrArg (fun q : Loader × List Bool => q.1.mode) H
  simp [hiDone] at Hm

def launchBudget (ps raw : List Bool) : Nat := loadBudget ps raw + 1

theorem launchBudget_linear (ps raw : List Bool) :
    launchBudget ps raw ≤ 3*(wire ps raw).length+4 := by
  unfold launchBudget loadBudget wire
  simp only [List.length_append,List.length_cons,header_length]
  omega

def start (w : List Bool) : State := .loading (initial w)

theorem launch_exact (ps raw : List Bool) :
    execute tick (launchBudget ps raw) (start (wire ps raw)) =
      (.dispatch ⟨[],wire ps raw⟩ (.loading (PublicUnaryDegreeTape.input raw ps)),[]) := by
  rw [launchBudget,start,execute_add,load_lift_stable _ _ (not_done_early ps raw),loader_exact]
  rfl

private theorem dispatch_lift (w : WordHead) (s : PublicFirstBranchTape.State) (n : Nat) :
    execute tick n (.dispatch w s) =
      let q := execute PublicFirstBranchTape.tick n s
      (.dispatch w q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

theorem serial_dispatch (ps raw : List Bool) (n : Nat) :
    execute tick (launchBudget ps raw+n) (start (wire ps raw)) =
      let q := execute PublicFirstBranchTape.tick n (.loading (PublicUnaryDegreeTape.input raw ps))
      (.dispatch ⟨[],wire ps raw⟩ q.1,q.2) := by
  simp only [execute_add,launch_exact,dispatch_lift,List.nil_append]

/-- Proof-side encoder for a prime field. The serial loader above does
not call this encoder and receives neither p nor the width as a host
argument. Primality is still the input domain, not a loaded prime test. -/
def encode {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) : List Bool :=
  wire (canonicalBits (rawWidth p+1) p) (encodeRaw f)

theorem encoded_dispatch {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) (n : Nat) :
    execute tick (launchBudget (canonicalBits (rawWidth p+1) p) (encodeRaw f)+n) (start (encode f)) =
      let q := execute PublicFirstBranchTape.tick n (PublicFirstBranchTape.fromRaw p (encodeRaw f))
      (.dispatch ⟨[],encode f⟩ q.1,q.2) :=
  serial_dispatch _ _ _


inductive NonmonicState where
  | prior (s : State)
  | running (wire : WordHead) (s : PublicNonmonicLinearOutput.State)

private def nonmonicEntry (s : PublicFirstBranchTape.State) :
    PublicNonmonicLinearOutput.State :=
  .before (.before (.input (.base (.input s ⟨[],[]⟩)) PublicNonmonicPowerIngress.blank))

def nonmonicStart (w : List Bool) : NonmonicState := .prior (start w)

def nonmonicTick : NonmonicState → NonmonicState × List Bool
  | .prior (.dispatch w s) => (.running w (nonmonicEntry s),[])
  | .prior (.loading s) =>
    let q := tick (.loading s)
    (.prior q.1,q.2)
  | .running w s =>
    let q := PublicNonmonicLinearOutput.tick s
    (.running w q.1,q.2)

private def stillLoading : State → Prop
  | .loading _ => True
  | .dispatch _ _ => False

private theorem nonmonicPrelude (s : State) (n : Nat)
    (H : ∀ i, i < n → stillLoading (execute tick i s).1) :
    execute nonmonicTick n (.prior s) =
      let q := execute tick n s
      (.prior q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := H 0 (Nat.zero_lt_succ n)
    have E : nonmonicTick (.prior s) = (.prior (tick s).1,(tick s).2) := by
      cases s with
      | loading _ => rfl
      | dispatch _ _ => exact False.elim h
    simp only [execute.eq_2,E]
    rw [ih]
    intro i hi
    have hh := H (i+1) (by omega)
    rw [execute.eq_2] at hh
    exact hh

private theorem nonmonicLaunch (ps raw : List Bool) :
    execute nonmonicTick (launchBudget ps raw+1) (nonmonicStart (wire ps raw)) =
      (.running ⟨[],wire ps raw⟩
        (nonmonicEntry (.loading (PublicUnaryDegreeTape.input raw ps))),[]) := by
  have H (i : Nat) (hi : i < launchBudget ps raw) :
      stillLoading (execute tick i (start (wire ps raw))).1 := by
    change i < loadBudget ps raw+1 at hi
    have H' (j : Nat) (hj : j < i) :
        (execute loadTick j (initial (wire ps raw))).1.mode ≠ .done :=
      not_done_early ps raw j (by omega)
    rw [start,load_lift_stable _ _ H']
    trivial
  rw [execute_add,nonmonicStart,nonmonicPrelude _ _ H,launch_exact]; rfl

private theorem nonmonicRunLift (w : WordHead) (s : PublicNonmonicLinearOutput.State) (n : Nat) :
    execute nonmonicTick n (.running w s) =
      let q := execute PublicNonmonicLinearOutput.tick n s
      (.running w q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,nonmonicTick,ih]

/-- The extra row changes only the controller; the modulus and payload
were supplied by the actual serial loader, not mounted again. -/
theorem nonmonic_raw_run (p : Nat) (raw : List Bool) (n : Nat) :
    let ps := canonicalBits (rawWidth p+1) p
    execute nonmonicTick (launchBudget ps raw+1+n) (nonmonicStart (wire ps raw)) =
      let q := execute PublicNonmonicLinearOutput.tick n (PublicNonmonicLinearOutput.fromRaw p raw)
      (.running ⟨[],wire ps raw⟩ q.1,q.2) := by
  intro ps
  rw [execute_add,nonmonicLaunch]
  simp only [nonmonicRunLift,List.nil_append]; rfl

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress
