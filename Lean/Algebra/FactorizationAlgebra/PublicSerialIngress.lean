import FactorizationAlgebra.PublicFirstBranchTape
import FactorizationAlgebra.PublicNonmonicLinearOutput
import FactorizationAlgebra.PublicHigherDerivativeShapeJoin
import PrimeFieldFactorization.ThreeRowTapeLedger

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

private theorem loaderPrelude {S : Type} (step : S → S × List Bool) (wrap : State → S)
    (one : ∀ s, stillLoading s → step (wrap s) = (wrap (tick s).1,(tick s).2))
    (s : State) (n : Nat) (H : ∀ i, i < n → stillLoading (execute tick i s).1) :
    execute step n (wrap s) = let q := execute tick n s; (wrap q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := H 0 (Nat.zero_lt_succ n)
    simp only [execute.eq_2,one s h]
    rw [ih]
    intro i hi
    have hh := H (i+1) (by omega)
    rw [execute.eq_2] at hh
    exact hh

private theorem loading_until_launch (ps raw : List Bool) (i : Nat) (hi : i < launchBudget ps raw) :
    stillLoading (execute tick i (start (wire ps raw))).1 := by
  change i < loadBudget ps raw+1 at hi
  have H (j : Nat) (hj : j < i) :
      (execute loadTick j (initial (wire ps raw))).1.mode ≠ .done :=
    not_done_early ps raw j (by omega)
  rw [start,load_lift_stable _ _ H]
  trivial

private theorem nonmonicLaunch (ps raw : List Bool) :
    execute nonmonicTick (launchBudget ps raw+1) (nonmonicStart (wire ps raw)) =
      (.running ⟨[],wire ps raw⟩
        (nonmonicEntry (.loading (PublicUnaryDegreeTape.input raw ps))),[]) := by
  have H := loaderPrelude nonmonicTick NonmonicState.prior
    (fun s hs => by cases s with
      | loading _ => rfl
      | dispatch _ _ => exact False.elim hs)
    (start (wire ps raw)) (launchBudget ps raw) (loading_until_launch ps raw)
  rw [execute_add,nonmonicStart,H,launch_exact]; rfl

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

section Higher

open PublicHigherCutoffOperands (Work)
open PublicHigherDerivativeRoute (Origin reached routeBudget scanBudget)
open PublicHigherDerivativeGuard (normalizedCoeffs derivativeSeen)
open PublicHigherNormalizeRows (Row)
open PrimeFieldFactorization.PublicDispatcher (small)

/-- Reserve the same work at serial startup, and keep the original wire
parked through a single chosen higher-degree body. -/
inductive HigherState (S : Type) (k : ℕ) where
  | prior (s : State) (a b : BaseBitPair) (w : Work k)
  | running (wire : WordHead) (s : S)

private def serialBodyTick {S : Type} {k : ℕ}
    (entry : PublicFirstBranchTape.State → BaseBitPair → BaseBitPair → Work k → S)
    (step : S → S × List Bool) : HigherState S k → HigherState S k × List Bool
  | .prior (.dispatch wire s) a b w => (.running wire (entry s a b w),[])
  | .prior (.loading s) a b w =>
    let q := tick (.loading s)
    (.prior q.1 a b w,q.2)
  | .running wire s =>
    let q := step s
    (.running wire q.1,q.2)

private theorem serial_body_launch {S : Type} {k : ℕ}
    (entry : PublicFirstBranchTape.State → BaseBitPair → BaseBitPair → Work k → S)
    (step : S → S × List Bool)
    (ps raw : List Bool) (a b : BaseBitPair) (w : Work k) :
    ChargedSegment (serialBodyTick entry step) (.prior (start (wire ps raw)) a b w)
      (.running ⟨[],wire ps raw⟩ (entry (.loading (PublicUnaryDegreeTape.input raw ps)) a b w))
      [] (launchBudget ps raw+1) := by
  have H := loaderPrelude (serialBodyTick entry step) (fun s => HigherState.prior (S := S) s a b w)
    (fun s hs => by cases s with
      | loading _ => rfl
      | dispatch _ _ => exact False.elim hs)
    (start (wire ps raw)) (launchBudget ps raw) (loading_until_launch ps raw)
  refine ⟨_,Nat.le_refl _,?_⟩
  rw [execute_add,H,launch_exact]
  rfl

private theorem serial_body_run {S : Type} {k : ℕ}
    (entry : PublicFirstBranchTape.State → BaseBitPair → BaseBitPair → Work k → S)
    (step : S → S × List Bool) (wire : WordHead) (s : S) (t : ℕ) :
    execute (serialBodyTick entry step) t (.running wire s) =
      let q := execute step t s
      (.running wire q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialBodyTick,ih]

private theorem serial_body_segment {S : Type} {k : ℕ}
    (entry : PublicFirstBranchTape.State → BaseBitPair → BaseBitPair → Work k → S)
    (step : S → S × List Bool) (wire : WordHead) {s z : S}
    {out : List Bool} {cost : ℕ} (H : ChargedSegment step s z out cost) :
    ChargedSegment (serialBodyTick entry step) (.running wire s) (.running wire z) out cost := by
  obtain ⟨t,ht,E⟩ := H
  exact ⟨t,ht,by rw [serial_body_run,E]⟩

/-- Views of the same freshly loaded frame and the reserved workspace;
the original wire remains parked, and no raw frame is rebuilt. -/
private def higherEntry {C k : ℕ} (s : PublicFirstBranchTape.State)
    (a b : BaseBitPair) (w : Work k) : PublicHigherDerivativeRoute.State C k :=
  let leading : PublicHigherLeadingCapture.State := .prior (nonmonicEntry s) ⟨[],[]⟩
  let inverse : PublicHigherLeadingInverse.State := .input leading
  let monic : PublicHigherNormalizeRows.State := .prior inverse
  let degree : PublicHigherCutoffDegree.State := .prior monic (UnaryIndexTape.start [])
  let width : PublicHigherCutoffWidth.State := .prior degree (UnaryIndexTape.start [])
  let operands : PublicHigherCutoffOperands.State k := .prior width a b w
  let product : PublicHigherCutoffProduct.State k := .prior operands
  let base : PublicHigherCutoffBase.State k := .prior product
  let fourth : PublicHigherCutoffFourth.State k := .prior base
  let scale : PublicHigherCutoffScale.State C k := .prior fourth
  let order : PublicHigherCutoffOrder.State C k := .prior scale
  .prior (.prior order ⟨[],[]⟩)

def higherStart {C k : ℕ} (inWire : List Bool) (a b : BaseBitPair) (w : Work k) :
    HigherState (PublicHigherDerivativeRoute.State C k) k := .prior (start inWire) a b w

def higherTick {C k : ℕ} : HigherState (PublicHigherDerivativeRoute.State C k) k →
    HigherState (PublicHigherDerivativeRoute.State C k) k × List Bool :=
  serialBodyTick higherEntry PublicHigherDerivativeRoute.tick

variable {C k : ℕ}

theorem higher_launch (p : ℕ) (raw : List Bool) (a b : BaseBitPair) (w : Work k) :
    let ps := canonicalBits (rawWidth p+1) p
    ChargedSegment (higherTick (C := C) (k := k)) (higherStart (wire ps raw) a b w)
      (.running ⟨[],wire ps raw⟩ (PublicHigherDerivativeRoute.fromRaw C p raw a b w))
      [] (launchBudget ps raw+1) :=
  serial_body_launch higherEntry PublicHigherDerivativeRoute.tick _ raw a b w

theorem higher_segment (wire : WordHead) {s z : PublicHigherDerivativeRoute.State C k}
    {out : List Bool} {cost : ℕ} (H : ChargedSegment PublicHigherDerivativeRoute.tick s z out cost) :
    ChargedSegment higherTick (.running wire s) (.running wire z) out cost :=
  serial_body_segment higherEntry PublicHigherDerivativeRoute.tick wire H

/-- The actual serial load and unified launch have a setup charge on the
same transition function that runs the entire reached derivative path. -/
theorem higher_loader_setup (p : ℕ) (raw : List Bool) (a b : BaseBitPair) (w : Work k) :
    let ps := canonicalBits (rawWidth p+1) p
    RowPlan (higherTick (C := C) (k := k)) (higherStart (wire ps raw) a b w)
      (.running ⟨[],wire ps raw⟩ (PublicHigherDerivativeRoute.fromRaw C p raw a b w))
      [] ⟨0,0,launchBudget ps raw+1⟩ := by
  intro ps
  simpa only [ps,RowCost.add,Nat.zero_add,List.append_nil] using
    (RowPlan.thenDo .setup (higher_launch (C := C) p raw a b w) (RowPlan.done _))

/-- The measured loader is the setup prefix of this same machine;
its setup charge fits the dyadic row without spending a source loss. -/
theorem higher_loader_setup_fits (p N A B : ℕ) (raw : List Bool)
    (hN : 1 ≤ N) (hRaw : raw.length ≤ N * rawWidth p)
    (hA : N ≤ 2^A) (hB : rawWidth p+1 ≤ 2^B)
    (a b : BaseBitPair) (w : Work k) :
    let ps := canonicalBits (rawWidth p+1) p
    let used : RowCost := ⟨0,0,launchBudget ps raw+1⟩
    RowPlan (higherTick (C := C) (k := k)) (higherStart (wire ps raw) a b w)
      (.running ⟨[],wire ps raw⟩ (PublicHigherDerivativeRoute.fromRaw C p raw a b w))
      [] used ∧ Fits used A B 4 0 := by
  intro ps used
  refine ⟨higher_loader_setup p raw a b w,Nat.zero_le _,Nat.zero_le _,?_⟩
  have hp : ps.length = rawWidth p+1 := by simp [ps,canonicalBits_length]
  have hL : rawWidth p+1 ≤ N * (rawWidth p+1) := by
    simpa using Nat.mul_le_mul_right (rawWidth p+1) hN
  have hRL : N * rawWidth p ≤ N * (rawWidth p+1) := Nat.mul_le_mul_left N (by omega)
  have he : N * (rawWidth p+1) ≤ 2^A * 2^B := Nat.mul_le_mul hA hB
  have hExp : A+B ≤ (276*A+368*B+91)/92 := by omega
  change launchBudget ps raw+1 ≤ 2^4 * 2^0 * dyadicRow A B 276 368
  calc
    _ ≤ 16 * (N * (rawWidth p+1)) := by
      rw [launchBudget,loadBudget,hp]
      have hR := hRaw.trans hRL
      have hPos : 1 ≤ N * (rawWidth p+1) := by omega
      omega
    _ ≤ 16 * (2^A * 2^B) := Nat.mul_le_mul_left _ he
    _ ≤ _ := by
      rw [← Nat.pow_add]
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hExp)

/-- The serially supplied coefficient word reaches the same normalized
row and measured cutoff/derivative result. The launch and body charges
are separate, without quoting the raw-start contract as a full bound. -/
theorem higher_wire_derivative (p : ℕ) [Fact p.Prime] (hC : 1 ≤ C)
    (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    let raw := (PublicHigherLeadingCapture.words pre lead).flatten
    let ps := canonicalBits (rawWidth p+1) p
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let ys' := (normalizedCoeffs pre lead).map ZMod.val
      let flag := small C p pre.length
      let zero := !derivativeSeen p 0 ys'
      Origin pre lead e r ∧
      (zero = true ↔ (PublicFactorOutputCodec.ofDense (normalizedCoeffs pre lead)).derivative = 0) ∧
      (flag = false → zero = false) ∧
      ChargedSegment (higherTick (C := C) (k := k)) (higherStart (wire ps raw) a b w)
        (.running ⟨[],wire ps raw⟩ (reached flag zero r (UnaryIndexTape.ready [] xs)
          (UnaryIndexTape.ready [] ys) z)) out
        ((launchBudget ps raw+1) + (routeBudget pre lead e C xs ys+1+
          (if flag then scanBudget (PublicNonmonicPowerIngress.mountedWidth p) r ys' else 0))) := by
  intro raw ps
  obtain ⟨e,r,out,xs,ys,z,H,hZero,hFlag,E⟩ :=
    PublicHigherDerivativeRoute.raw_derivative_route C hC pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,H,hZero,hFlag,(higher_launch p raw a b w).join (higher_segment _ E)⟩

open PublicHigherDerivativeShapeJoin (Lanes)

private def shapeEntry (live : Lanes) (s : PublicFirstBranchTape.State)
    (a b : BaseBitPair) (w : Work k) : PublicHigherDerivativeShapeJoin.State C k :=
  .prior (.prior (.prior (.prior (higherEntry s a b w)))) live

def serialShapeStart (inWire : List Bool) (a b : BaseBitPair) (w : Work k) :
    HigherState (PublicHigherDerivativeShapeJoin.State C k) k :=
  .prior (start inWire) a b w

def serialShapeTick (live : Lanes) : HigherState (PublicHigherDerivativeShapeJoin.State C k) k →
    HigherState (PublicHigherDerivativeShapeJoin.State C k) k × List Bool :=
  serialBodyTick (shapeEntry live) PublicHigherDerivativeShapeJoin.tick

def shapeRawStart (C p : ℕ) (raw : List Bool) (a b : BaseBitPair) (w : Work k) (live : Lanes) :
    PublicHigherDerivativeShapeJoin.State C k :=
  .prior (.prior (.prior (PublicHigherDerivativeStrideJoin.fromRaw C p raw a b w))) live

theorem serial_shape_launch (p : ℕ) (raw : List Bool) (a b : BaseBitPair) (w : Work k)
    (live : Lanes) :
    let ps := canonicalBits (rawWidth p+1) p
    ChargedSegment (serialShapeTick (C := C) live) (serialShapeStart (wire ps raw) a b w)
      (.running ⟨[],wire ps raw⟩ (shapeRawStart C p raw a b w live)) [] (launchBudget ps raw+1) :=
  serial_body_launch (shapeEntry live) PublicHigherDerivativeShapeJoin.tick _ raw a b w

/-- An existing checked stride/stream/trim/shape run now starts from
the wire, paying the same loader prefix and never remounting its input. -/
theorem serial_shape_reaches (p : ℕ) (raw : List Bool) (a b : BaseBitPair) (w : Work k)
    (live : Lanes) (z : PublicHigherDerivativeShapeJoin.State C k) (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeShapeJoin.tick (shapeRawStart C p raw a b w live) z events t) :
    let ps := canonicalBits (rawWidth p+1) p
    ChargedSegment (serialShapeTick live) (serialShapeStart (wire ps raw) a b w)
      (.running ⟨[],wire ps raw⟩ z) events (launchBudget ps raw+1+t) := by
  intro ps
  exact (serial_shape_launch p raw a b w live).join
    (serial_body_segment (shapeEntry live) PublicHigherDerivativeShapeJoin.tick _ H)

/-- Finish the first fraction-free cancellation on the live serial
driver. Use the already paid shape decision and the same original row,
not a new trim/capture run. The cutoff tapes and the original wire stay
parked. The result is the actual input to remainder classification. -/
theorem serial_positive_cross {p : ℕ} [Fact p.Prime] (live : Lanes)
    (start : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (l : ConductorLiveAccumulation.Layout)
    (i : ℕ) (m : WordHead) (orig : PackedHead) (f : PublicHigherNormalizeRows.Fixed)
    (hist : List Bool) (lo hi gs : List (ZMod p)) (b : ZMod p)
    (nonempty : gs ≠ []) (len : hi.length = (gs ++ [b]).length)
    (spent : f.spentExponent = ⟨hist,[]⟩) (events : List Bool) (t : ℕ)
    (H : let n := PublicRemainderCancel.mountedWidth p
         let r : Row := ⟨l.frame n p i [],m,orig,⟨[],paddedCoefficients (lo++hi)⟩,f⟩
         ChargedSegment (serialShapeTick live) start
           (.running wire (.shape flag (.cross (.prior (.ready r
             ⟨[],paddedCoefficients (gs++[b])⟩) ⟨[],[]⟩ ⟨[],[]⟩) live.bank) d w z)) events t) :
    let n := PublicRemainderCancel.mountedWidth p
    ∃ (l' : ConductorLiveAccumulation.Layout) (j : ℕ),
      let r : Row := ⟨l'.frame n p j [],m,orig,⟨[],paddedCoefficients (lo++hi)⟩,f⟩
      ChargedSegment (serialShapeTick live) start
        (.running wire (.shape flag (.cross (.ready r ⟨[],paddedCoefficients (gs++[b])⟩
          ⟨[],paddedCoefficients (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b)⟩
          ⟨[],canonicalBits n b.val⟩) live.bank) d w z)) events
        (t + PublicRemainderCancel.callCost n (paddedCoefficients (lo++hi)).length
          (paddedCoefficients (gs++[b])).length (lo++hi).length (gs++[b]).length
            (paddedCoefficients gs).length) := by
  let n := PublicRemainderCancel.mountedWidth p
  let r : Row := ⟨l.frame n p i [],m,orig,⟨[],paddedCoefficients (lo++hi)⟩,f⟩
  let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
  let s : PublicHigherDerivativeTrim.State := .ready r g
  have P : ChargedSegment PublicHigherDerivativeTrim.tick s s [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨l',j,a,ha,A⟩ := PublicRemainderCancel.mounted_cross s l i m f orig hist
    lo hi gs b nonempty len spent [] 0 P
  rw [Nat.zero_add] at ha
  have E (q : PublicRemainderCancel.Call) (a : ℕ) :
      execute (PublicHigherDerivativeShapeJoin.tick (C := C) (k := k)) a
        (.shape flag (.cross q live.bank) d w z) =
        let v := execute PublicRemainderCancel.callTick a q
        (.shape flag (.cross v.1 live.bank) d w z,v.2) := by
    induction a generalizing q with
    | zero => rfl
    | succ a ih =>
      simp only [execute.eq_2,PublicHigherDerivativeShapeJoin.tick,PublicInitialDerivativeShape.tick,ih]
  have J : ChargedSegment PublicHigherDerivativeShapeJoin.tick
      (.shape flag (.cross (.prior s ⟨[],[]⟩ ⟨[],[]⟩) live.bank) d w z) _ [] _ :=
    ⟨a,ha,by rw [E,A]⟩
  have K := serial_body_segment (shapeEntry live) PublicHigherDerivativeShapeJoin.tick wire J
  exact ⟨l',j,by simpa only [List.append_nil] using H.join K⟩

end Higher

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress
