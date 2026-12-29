import FactorizationAlgebra.PublicFirstBranchTape
import FactorizationAlgebra.PublicNonmonicLinearOutput
import FactorizationAlgebra.PublicHigherDerivativeShapeJoin
import FactorizationAlgebra.PublicQuotientRaw
import FactorizationAlgebra.PublicQuotientUnit
import FactorizationAlgebra.PublicSquarefreeLayerFrame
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

theorem loader_not_done_early (ps raw : List Bool) (i : Nat) (hi : i < loadBudget ps raw) :
    (execute loadTick i (initial (wire ps raw))).1.mode ≠ .done :=
  not_done_early ps raw i hi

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
          (if flag then scanBudget (PublicNonmonicPowerIngress.mountedWidth p) r ys' else 0))) ∧
      PublicHigherCutoffScale.TagPairBlank z := by
  intro raw ps
  obtain ⟨e,r,out,xs,ys,z,H,hZero,hFlag,E,tag⟩ :=
    PublicHigherDerivativeRoute.raw_derivative_route C hC pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,H,hZero,hFlag,(higher_launch p raw a b w).join (higher_segment _ E),tag.1⟩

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

/-- The raw pure-power branch returns its already written and rewound
stride packet. The serial wire, normalized row, cutoff heads and reserved
workspace are retained; neither a derivative stream nor a restart is run. -/
theorem serial_raw_pure_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (zero : (PublicFactorOutputCodec.ofDense (normalizedCoeffs pre lead)).derivative=0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let F := normalizedCoeffs pre lead
    let root := PrimeFieldFactorization.denseCoefficientStride p F
    let output := PublicHigherStride.stridePacket pre lead
    let n := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)),
      let vals := F.map ZMod.val
      Origin pre lead e r ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      small C p pre.length = true ∧
      readPadded output = some (root.length-1,PublicFactorOutputCodec.ofDense root) ∧
      PublicFactorOutputCodec.ofDense F = PublicFactorOutputCodec.ofDense root ^ p ∧
      (PublicFactorOutputCodec.ofDense root).natDegree < (PublicFactorOutputCodec.ofDense F).natDegree ∧
      ChargedSegment (serialShapeTick (C := C) live) (serialShapeStart (wire ps raw) a b work)
        (.running ⟨[],wire ps raw⟩ (.pure true r ⟨[],output⟩ live
          (UnaryIndexTape.ready [] xs) (UnaryIndexTape.ready [] ys) z)) events
        (launchBudget ps raw+1+(routeBudget pre lead e C xs ys+1+scanBudget n r vals+
          PublicHigherDerivativeStrideJoin.strideBudget true true n p r vals+3)) := by
  intro raw ps F root output n
  let vals := F.map ZMod.val
  let flag := small C p pre.length
  let dz := !derivativeSeen p 0 vals
  obtain ⟨e,r,events,xs,ys,z,origin,hZero,hLarge,H,tag⟩ :=
    PublicHigherDerivativeStrideJoin.raw_stride_route C hC pre lead h hl a b work X Y B
  have Z : dz=true := hZero.mpr zero
  have S : flag=true := by
    cases E : flag with
    | false => rw [show dz=false from hLarge E] at Z; cases Z
    | true => rfl
  obtain ⟨disp,parse,power,descent⟩ :=
    PublicHigherDerivativeStrideJoin.reached_pure_reread pre lead h hl r flag dz hZero hLarge zero
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let s := PublicHigherDerivativeStrideJoin.fromRaw C p raw a b work
  let out : PackedHead := ⟨[],output⟩
  let routeT := routeBudget pre lead e C xs ys+1+scanBudget n r vals+
    PublicHigherDerivativeStrideJoin.strideBudget true true n p r vals
  have stride : ChargedSegment PublicHigherDerivativeStrideJoin.tick s
      (.stride true (.done r out) d w z) events routeT := by
    change ChargedSegment PublicHigherDerivativeStrideJoin.tick s
      (.stride flag (PublicHigherDerivativeStrideJoin.disposition flag dz r
        (PublicHigherDerivativeStrideJoin.strideWord n p vals)) d w z) events
      (routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
        PublicHigherDerivativeStrideJoin.strideBudget flag dz n p r vals) at H
    rw [disp,S,Z] at H
    exact H
  have rows := PublicHigherDerivativeStreamJoin.from_pure s true r out d w z events routeT stride
  have trim := PublicHigherDerivativeTrimJoin.from_pure (.prior s) true r out d w z events (routeT+1) rows
  have shape := PublicHigherDerivativeShapeJoin.from_pure (.prior (.prior s)) true r out live d w z
    events (routeT+1+1) trim
  have endRun := serial_shape_reaches (C := C) p raw a b work live (.pure true r out live d w z)
    events (routeT+1+1+1) shape
  refine ⟨e,r,events,xs,ys,z,origin,tag.1,S,parse,power,descent,?_⟩
  simpa only [routeT,Nat.add_assoc] using endRun

/-- The initial pure branch has no retired layer. Park its original
normalized packet and use the exact reached root as the scanner's row. -/
inductive PureRestartState (C k : ℕ) where
  | prior (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
  | guard (wire : WordHead) (live : Lanes) (old : PackedHead) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicHigherDerivativeGuard.State)

private def pureRestartInlet :
    HigherState (PublicHigherDerivativeShapeJoin.State C k) k → Option (PureRestartState C k)
  | .running wire (.pure true r root live d w z) =>
    let g := PublicHigherDerivativeGuard.loan {r with output := root}
    some (.guard wire live r.output d w z (.scanning g.1 g.2))
  | _ => none

def serialPureRestartTick (live : Lanes) : PureRestartState C k →
    PureRestartState C k × List Bool
  | .prior s =>
    match pureRestartInlet s with
    | some a => (a,[])
    | none => let q := serialShapeTick live s; (.prior q.1,q.2)
  | .guard wire held old d w z s =>
    let q := PublicHigherDerivativeGuard.tick s
    (.guard wire held old d w z q.1,q.2)

private theorem pure_restart_lift (live held : Lanes) (wire : WordHead) (old : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (s : PublicHigherDerivativeGuard.State) (t : ℕ) :
    execute (serialPureRestartTick (C := C) live) t (.guard wire held old d w z s) =
      let q := execute PublicHigherDerivativeGuard.tick t s
      (.guard wire held old d w z q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialPureRestartTick,ih]

/-- Consume the literal pure-stride fence once, without reloading or
normalizing. One admission row starts the ordinary derivative guard on
the selected packet. Its restored modulus is still the original p. -/
theorem serial_pure_restart_guard {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (wire : WordHead) (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (old : Row)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (O : Origin pre lead e old) (tag : PublicHigherCutoffScale.TagPairBlank z)
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment (serialShapeTick live) s
      (.running wire (.pure true old ⟨[],PublicHigherStride.stridePacket pre lead⟩ live d w z))
      events t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
    let r : Row := {old with output := ⟨[],PublicHigherStride.stridePacket pre lead⟩}
    let zero := !derivativeSeen p 0 (ys.map ZMod.val)
    PublicHigherCutoffScale.TagPairBlank z ∧ r.frame.modulus=⟨[],canonicalBits n p⟩ ∧
    (zero=true ↔ (PublicFactorOutputCodec.ofDense ys).derivative=0) ∧
    ChargedSegment (serialPureRestartTick live) (.prior s)
      (.guard wire live old.output d w z (.ready zero r)) events
      (t+1+(PublicHigherDerivativeGuard.guardCost n r.output.rest.length ys.length+1)) := by
  intro n ys r zero
  let src : HigherState (PublicHigherDerivativeShapeJoin.State C k) k :=
    .running wire (.pure true old r.output live d w z)
  let get (u : HigherState (PublicHigherDerivativeShapeJoin.State C k) k) :=
    (pureRestartInlet u).getD (.prior u)
  obtain ⟨i,hi,E⟩ := H
  have P : ChargedSegment (serialPureRestartTick live) (.prior s) (get src) events (i+1) := by
    refine PublicSquarefreeLayerFrame.relayCharged (serialShapeTick live)
      (fun u => (pureRestartInlet u).isSome) PureRestartState.prior get ?_ ?_ ?_ i s src events E rfl
    · intro u hu
      cases D : pureRestartInlet u with
      | none => simp [serialPureRestartTick,D]
      | some a => simp [D] at hu
    · intro u hu
      cases D : pureRestartInlet u with
      | none => simp [D] at hu
      | some a => simp [serialPureRestartTick,get,D]
    · intro u hu
      cases u with
      | prior _ _ _ _ => simp [pureRestartInlet] at hu
      | running _ q =>
        cases q with
        | prior _ _ => simp [pureRestartInlet] at hu
        | shape _ _ _ _ _ => simp [pureRestartInlet] at hu
        | pure _ _ _ _ _ _ _ => rfl
  let g := PublicHigherDerivativeGuard.loan r
  have F : ChargedSegment (serialPureRestartTick live) (.prior s)
      (.guard wire live old.output d w z (.scanning g.1 g.2)) events (t+1) := by
    obtain ⟨j,hj,J⟩ := P
    exact ⟨j,hj.trans (Nat.add_le_add_right hi 1),J⟩
  obtain ⟨M,_,B⟩ := PublicHigherDerivativeRoute.origin_reads pre lead e old O
  let vals := ys.map ZMod.val
  have pk : r.output=⟨[],PublicHigherNormalizeRows.packets n vals⟩ := by
    rw [PublicHigherStride.mountedPackets]
    rfl
  have allFit : ∀ a ∈ vals, a<p := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt c
  obtain ⟨j,hj,J⟩ := PublicHigherDerivativeGuard.scanning_exact r n p vals
    (Fact.out : p.Prime).pos (PublicNonmonicPowerIngress.mountedWidth_fits p) allFit pk M B
  have T : ChargedSegment (serialPureRestartTick (C := C) live)
      (.guard wire live old.output d w z (.scanning g.1 g.2))
      (.guard wire live old.output d w z (.ready zero r)) []
      (PublicHigherDerivativeGuard.guardCost n r.output.rest.length ys.length+1) :=
    ⟨j,by simpa only [vals,List.length_map] using hj,by
      rw [pure_restart_lift (C := C) live live wire old.output d w z _ j,J]⟩
  refine ⟨tag,M,?_,by simpa only [List.append_nil] using F.join T⟩
  change (!derivativeSeen p 0 (ys.map ZMod.val))=true ↔ _
  rw [Bool.not_eq_true']
  exact PublicHigherDerivativeGuard.derivative_zero ys

/-- The restarted guard lends only the work packet. The earlier packet,
cutoff heads, and other startup workspace stay parked. -/
inductive PureRootRowsState (C k : ℕ) where
  | prior (s : PureRestartState C k)
  | rows (wire : WordHead) (old : PackedHead) (cap : WordHead)
      (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicHigherDerivativeRows.State)

private def pureRootRowsInlet :
    PureRestartState C k → Option (PureRootRowsState C k × List Bool)
  | .guard wire held old d w z s@(.ready _ _) =>
    let q := PublicHigherDerivativeRows.tick (.prior (.prior s held.work))
    some (.rows wire old held.cap held.bank d w z q.1,q.2)
  | _ => none

def serialPureRootRowsTick (live : Lanes) : PureRootRowsState C k →
    PureRootRowsState C k × List Bool
  | .prior s =>
    match pureRootRowsInlet s with
    | some a => a
    | none => let q := serialPureRestartTick live s; (.prior q.1,q.2)
  | .rows wire old cap bank d w z s =>
    let q := PublicHigherDerivativeRows.tick s
    (.rows wire old cap bank d w z q.1,q.2)

private theorem pure_root_rows_lift (live : Lanes) (wire : WordHead) (old : PackedHead)
    (cap : WordHead) (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (s : PublicHigherDerivativeRows.State) (t : ℕ) :
    execute (serialPureRootRowsTick (C := C) live) t (.rows wire old cap bank d w z s) =
      let q := execute PublicHigherDerivativeRows.tick t s
      (.rows wire old cap bank d w z q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialPureRootRowsTick,ih]

private theorem splice_pure_root_rows (live : Lanes) {s : PureRestartState C k}
    (wire : WordHead) (old : PackedHead) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (b : Bool) (r : Row)
    (out : PublicHigherDerivativeRows.State) (ev : List Bool) (t cap : ℕ)
    (H : ChargedSegment (serialPureRestartTick live) s
      (.guard wire live old d w z (.ready b r)) ev t)
    (J : ChargedSegment PublicHigherDerivativeRows.tick (.prior (.prior (.ready b r) live.work)) out [] cap)
    (moved : out ≠ .prior (.prior (.ready b r) live.work)) :
    ChargedSegment (serialPureRootRowsTick live) (.prior s)
      (.rows wire old live.cap live.bank d w z out) ev (t+cap) := by
  let stop : PureRestartState C k := .guard wire live old d w z (.ready b r)
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (pureRootRowsInlet s).isSome) (serialPureRestartTick live) (serialPureRootRowsTick live)
    PureRootRowsState.prior (fun s h => by
      cases s with
      | prior _ => simp [pureRootRowsInlet] at h
      | guard _ _ _ _ _ _ q => cases q <;> first | rfl | simp [pureRootRowsInlet] at h)
    (fun s h => by cases D : pureRootRowsInlet s with
      | none => simp [serialPureRootRowsTick,D]
      | some a => simp [D] at h) i s stop ev E
  have P : ChargedSegment (serialPureRootRowsTick live) (.prior s) (.prior stop) ev t :=
    ⟨j,hj.trans hi,K⟩
  obtain ⟨u,hu,U⟩ := J
  cases u with
  | zero => exact (moved (congrArg Prod.fst U).symm).elim
  | succ u =>
    have Q : ChargedSegment (serialPureRootRowsTick live) (.prior stop)
        (.rows wire old live.cap live.bank d w z out) [] cap := ⟨u+1,hu,by
      have W := congrArg (fun q : PublicHigherDerivativeRows.State × List Bool =>
        (PureRootRowsState.rows (C := C) wire old live.cap live.bank d w z q.1,q.2)) U
      simpa only [execute.eq_2,stop,serialPureRootRowsTick,pureRootRowsInlet,pure_root_rows_lift] using W⟩
    simpa only [List.append_nil] using P.join Q

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense) in
private theorem first_pure_root_words {p : ℕ} [Fact p.Prime] (pre : List (ZMod p))
    (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (originalZero : (ofDense (normalizedCoeffs pre lead)).derivative=0) :
    let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
    1<ys.length ∧ ys[ys.length-1]?.getD 0=1 := by
  intro ys
  let F := normalizedCoeffs pre lead
  obtain ⟨_,read,pow,_⟩ := PublicHigherStride.stridePacket_semantics pre lead h hl originalZero
  have rowF : F=PublicQuotientRaw.normPrefix pre lead++[1] := PublicQuotientRaw.normalized_rows pre lead hl
  have degF : (ofDense F).natDegree=pre.length := by
    rw [rowF,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept _ _ one_ne_zero)]
    simp [PublicQuotientRaw.normPrefix]
  have Gdeg : (ofDense ys).natDegree=ys.length-1 := readPadded_degree read
  have pw : ofDense F=ofDense ys ^ p := pow
  have degPow := congrArg Polynomial.natDegree pw
  rw [degF,Polynomial.natDegree_pow,Gdeg] at degPow
  have pos : 1<ys.length := by
    by_contra! A
    rw [show ys.length-1=0 by omega,Nat.mul_zero] at degPow
    omega
  have last : ys[ys.length-1]?.getD 0=1 := by
    have E := PrimeFieldFactorization.denseCoefficientStride_getD p (Fact.out : p.Prime).pos F (ys.length-1)
    change ys[ys.length-1]?.getD 0=F[(ys.length-1)*p]?.getD 0 at E
    rw [E,Nat.mul_comm (ys.length-1) p,← degPow]
    have monic : (ofDense F).Monic := by
      rw [rowF]
      exact PublicSquarefreeDivision.monic_dense _
    change (ofDense F).coeff pre.length=1
    rw [← degF]
    exact monic.coeff_natDegree
  exact ⟨pos,last⟩

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense) in
/-- Finish the actual restarted guard on its one reserved work packet.
The switch executes the first Rows tick, rather than charging another
selector. The two outputs use exactly the existing physical row passes. -/
theorem serial_pure_guard_rows {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PureRestartState C k) (wire : WordHead) (pre : List (ZMod p)) (lead : ZMod p)
    (e : List Bool) (old : Row) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (h : 2 ≤ pre.length) (hl : lead≠0)
    (originalZero : (ofDense (normalizedCoeffs pre lead)).derivative=0)
    (O : Origin pre lead e old) (blank : live.work=⟨[],[]⟩)
    (tag : PublicHigherCutoffScale.TagPairBlank z) (ev : List Bool) (t : ℕ)
    (H : let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
         let r : Row := {old with output := ⟨[],PublicHigherStride.stridePacket pre lead⟩}
         ChargedSegment (serialPureRestartTick live) s
           (.guard wire live old.output d w z (.ready (!derivativeSeen p 0 (ys.map ZMod.val)) r)) ev t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
    let r : Row := {old with output := ⟨[],PublicHigherStride.stridePacket pre lead⟩}
    let zero := !derivativeSeen p 0 (ys.map ZMod.val)
    let next := PrimeFieldFactorization.denseCoefficientStride p ys
    let ds := PublicHigherDerivativeRows.coefficients 1 ys.tail
    let wrap := PureRootRowsState.rows (C := C) wire old.output live.cap live.bank d w z
    PublicHigherCutoffScale.TagPairBlank z ∧
    ((zero=true ∧ readPadded (paddedCoefficients next)=some (next.length-1,ofDense next) ∧
      ofDense ys=ofDense next ^ p ∧ (ofDense next).natDegree<(ofDense ys).natDegree ∧
      ChargedSegment (serialPureRootRowsTick live) (.prior s)
        (wrap (.pure r ⟨[],paddedCoefficients next⟩)) ev
        (t+(PublicHigherStride.extraBudget n r.output.rest.length ys.length
          (paddedCoefficients next).length+1))) ∨
    (zero=false ∧ ofDense ds=(ofDense ys).derivative ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
      ChargedSegment (serialPureRootRowsTick live) (.prior s)
        (wrap (.regular {r with frame := l.frame n p j []} ⟨[],paddedCoefficients ds⟩)) ev
        (t+(1+PublicHigherDerivativeRows.stageBudget n r.output.rest.length ys.tail.length
          (paddedCoefficients ds).length)))) := by
  intro n ys r zero next ds wrap
  obtain ⟨pos,last⟩ := first_pure_root_words pre lead h hl originalZero
  change 1<ys.length at pos
  obtain ⟨M,_,B⟩ := PublicHigherDerivativeRoute.origin_reads pre lead e old O
  let vs := ys.map ZMod.val
  have pk : r.output=⟨[],PublicHigherNormalizeRows.packets n vs⟩ := by
    rw [PublicHigherStride.mountedPackets]
    rfl
  have fit (xs : List (ZMod p)) : ∀ a ∈ xs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt c
  refine ⟨tag,?_⟩
  cases Z : zero with
  | true =>
    have Hz : (ofDense ys).derivative=0 := by
      apply (PublicHigherDerivativeGuard.derivative_zero ys).mp
      change (!derivativeSeen p 0 vs)=true at Z
      rwa [Bool.not_eq_true'] at Z
    obtain ⟨packet,rd,P,D⟩ := PublicHigherStride.selected_packet_semantics ys pos last Hz
    let cur : PublicHigherDerivativeGuard.State := .ready true r
    have I : ChargedSegment PublicHigherDerivativeGuard.tick cur cur [] 0 := ⟨0,by decide,rfl⟩
    have S := PublicHigherStride.ready_true cur r [] 0 n p vs (Fact.out : p.Prime).pos
      (PublicNonmonicPowerIngress.mountedWidth_fits p) (fit ys) I pk M B
    change PublicHigherNormalizeRows.packets n (PublicHigherStride.chosen p 0 vs)=paddedCoefficients next at packet
    rw [packet] at S
    have J := PublicHigherDerivativeRows.preserve_pure (.prior cur ⟨[],[]⟩) r _ [] _ S
    have U : ChargedSegment PublicHigherDerivativeRows.tick (.prior (.prior (.ready true r) live.work))
        (.pure r ⟨[],paddedCoefficients next⟩) []
        (PublicHigherStride.extraBudget n r.output.rest.length ys.length (paddedCoefficients next).length+1) := by
      simpa only [blank,cur,vs,List.length_map,Nat.zero_add] using J
    have A : ChargedSegment (serialPureRestartTick live) s
        (.guard wire live old.output d w z (.ready true r)) ev t := by simpa only [← Z] using H
    exact Or.inl ⟨rfl,rd,P,D,splice_pure_root_rows live wire old.output d w z true r _ ev t _ A U (by intro E; cases E)⟩
  | false =>
    obtain ⟨a,rest,rows⟩ := List.exists_cons_of_ne_nil (show ys≠[] by intro E; rw [E,List.length_nil] at pos; omega)
    have Eq : r.output=⟨[],PublicHigherNormalizeRows.packets n (a.val::rest.map ZMod.val)⟩ := by
      simpa only [vs,rows,List.map_cons] using pk
    obtain ⟨l,i,master,eq,_,_,_⟩ := O
    have frame : old.frame=l.frame n p i [] := congrArg Row.frame eq
    have spent : old.fixed.spentExponent=⟨e.reverse,[]⟩ := by rw [eq]; rfl
    let row : Row := ⟨l.frame n p i [],old.master,old.input,
      ⟨[],PublicHigherNormalizeRows.packets n (a.val::rest.map ZMod.val)⟩,old.fixed⟩
    have R : row=r := by
      dsimp only [row]
      rw [← frame,← Eq]
    let cur : PublicHigherDerivativeGuard.State := .ready false r
    have I : ChargedSegment PublicHigherDerivativeGuard.tick cur cur [] 0 := ⟨0,by decide,rfl⟩
    have V : ChargedSegment PublicHigherStride.tick (.prior cur ⟨[],[]⟩)
        (.regular row ⟨[],[]⟩) [] 1 := by
      rw [R]
      exact PublicHigherStride.ready_false cur r [] 0 ⟨[],[]⟩ I
    obtain ⟨l',j,J⟩ := PublicHigherDerivativeRows.mounted_regular (.prior cur ⟨[],[]⟩)
      l n p i a.val old.master old.fixed old.input e.reverse (rest.map ZMod.val) [] 1
      (Fact.out : p.Prime).one_lt (PublicNonmonicPowerIngress.mountedWidth_fits p) (fit rest) spent V
    have outEq : PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 (rest.map ZMod.val))=
        paddedCoefficients ds := by
      rw [PublicHigherDerivativeRows.products_coefficients_packet]
      simp only [ds,rows,List.tail_cons]
    have rowEq : (⟨l'.frame n p j [],old.master,old.input,
        ⟨[],PublicHigherNormalizeRows.packets n (a.val::rest.map ZMod.val)⟩,old.fixed⟩ : Row)=
        {r with frame := l'.frame n p j []} := by rw [← Eq]
    have lenEq := congrArg (fun q : PackedHead => q.rest.length) Eq
    rw [outEq,rowEq,← lenEq] at J
    have U : ChargedSegment PublicHigherDerivativeRows.tick (.prior (.prior (.ready false r) live.work))
        (.regular {r with frame := l'.frame n p j []} ⟨[],paddedCoefficients ds⟩) []
        (1+PublicHigherDerivativeRows.stageBudget n r.output.rest.length ys.tail.length (paddedCoefficients ds).length) := by
      simpa only [blank,cur,rows,List.tail_cons,List.length_map] using J
    have A : ChargedSegment (serialPureRestartTick live) s
        (.guard wire live old.output d w z (.ready false r)) ev t := by simpa only [← Z] using H
    have deriv : ofDense ds=(ofDense ys).derivative := by
      simpa only [ds,rows,List.tail_cons] using PublicHigherDerivativeRows.coefficients_exact (a::rest)
    exact Or.inr ⟨rfl,deriv,l',j,splice_pure_root_rows live wire old.output d w z false r _ ev t _ A U (by intro E; cases E)⟩

/-- Once a pure pass has returned the next root, erase just its retired
source packet. The original normalized packet stays parked. -/
inductive PureRootRecycleState (C k : ℕ) where
  | prior (s : PureRootRowsState C k)
  | wipe (wire : WordHead) (old : PackedHead) (cap : WordHead)
      (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (row : Row) (s : PublicRemainderSettle.Wipe PackedCell)
  | restart (s : PureRestartState C k)

private def pureRootRecycleInlet :
    PureRootRowsState C k → Option (PureRootRecycleState C k × List Bool)
  | .rows wire old cap bank d w z (.pure r next) =>
    let q := PublicRemainderSettle.wipeTick ⟨.begin,r.output.past,r.output.rest⟩
    some (.wipe wire old cap bank d w z {r with output := next} q.1,q.2)
  | _ => none

private def pureRootWiped : PublicRemainderSettle.Wipe PackedCell → Bool
  | ⟨.done,[],[]⟩ => true
  | _ => false

private def pureRootAfterWipe (wire : WordHead) (old : PackedHead) (cap : WordHead)
    (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (row : Row)
    (s : PublicRemainderSettle.Wipe PackedCell) : PureRootRecycleState C k :=
  let g := PublicHigherDerivativeGuard.loan row
  .restart (.guard wire ⟨⟨s.past,s.rest⟩,cap,bank⟩ old d w z (.scanning g.1 g.2))

def serialPureRootRecycleTick (live : Lanes) : PureRootRecycleState C k →
    PureRootRecycleState C k × List Bool
  | .prior s =>
    match pureRootRecycleInlet s with
    | some a => a
    | none => let q := serialPureRootRowsTick live s; (.prior q.1,q.2)
  | .wipe wire old cap bank d w z row s =>
    if pureRootWiped s then (pureRootAfterWipe wire old cap bank d w z row s,[])
    else let q := PublicRemainderSettle.wipeTick s; (.wipe wire old cap bank d w z row q.1,q.2)
  | .restart s =>
    let q := serialPureRestartTick live s
    (.restart q.1,q.2)

/-- The pure-output switch is the real first wipe row. The subsequent
guard loan uses the returned blank cursor, not a supplied work packet. -/
theorem serial_pure_root_recycle (live : Lanes) (s : PureRootRowsState C k)
    (wire : WordHead) (old : PackedHead) (cap : WordHead) (bank : PublicRemainderSecond.Workspace)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (r : Row)
    (next : PackedHead) (left : r.output.past=[])
    (tag : PublicHigherCutoffScale.TagPairBlank z) (ev : List Bool) (t : ℕ)
    (H : ChargedSegment (serialPureRootRowsTick live) s
      (.rows wire old cap bank d w z (.pure r next)) ev t) :
    let row : Row := {r with output := next}
    let g := PublicHigherDerivativeGuard.loan row
    PublicHigherCutoffScale.TagPairBlank z ∧
    ChargedSegment (serialPureRootRecycleTick live) (.prior s)
      (.restart (.guard wire ⟨⟨[],[]⟩,cap,bank⟩ old d w z (.scanning g.1 g.2))) ev
      (t+(PublicRemainderSettle.wipeCost r.output.rest.length+1)) := by
  intro row g
  let stop : PureRootRowsState C k := .rows wire old cap bank d w z (.pure r next)
  let wrap := PureRootRecycleState.wipe (C := C) wire old cap bank d w z row
  let nextState := pureRootAfterWipe (C := C) wire old cap bank d w z row
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (pureRootRecycleInlet s).isSome)
    (serialPureRootRowsTick live) (serialPureRootRecycleTick live) PureRootRecycleState.prior
    (fun s h => by
      cases s with
      | prior _ => simp [pureRootRecycleInlet] at h
      | rows _ _ _ _ _ _ _ q => cases q <;> first | rfl | simp [pureRootRecycleInlet] at h)
    (fun s h => by cases D : pureRootRecycleInlet s with
      | none => simp [serialPureRootRecycleTick,D]
      | some a => simp [D] at h) i s stop ev E
  have P : ChargedSegment (serialPureRootRecycleTick live) (.prior s) (.prior stop) ev t :=
    ⟨j,hj.trans hi,K⟩
  let seek : PublicRemainderSettle.Wipe PackedCell := ⟨.seek,[],r.output.rest⟩
  let done : PublicRemainderSettle.Wipe PackedCell := ⟨.done,[],[]⟩
  have S : ChargedSegment (serialPureRootRecycleTick live) (.prior stop) (wrap seek) [] 1 :=
    ⟨1,by decide,by
      simp only [execute.eq_2,execute.eq_1,stop,serialPureRootRecycleTick,pureRootRecycleInlet,
        PublicRemainderSettle.wipeTick,left,List.nil_append,wrap,seek,row]⟩
  have W : ChargedSegment (serialPureRootRecycleTick live) (wrap seek) (nextState done) []
      ((r.output.rest.length+1)+(r.output.rest.length+0+1)+1) := by
    refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick pureRootWiped
      wrap nextState ?_ ?_ ?_ _ seek done [] (PublicRemainderSettle.wipe_from_split [] r.output.rest) rfl
    · intro a ha
      simp only [wrap,serialPureRootRecycleTick,ha,Bool.false_eq_true,ite_false]
    · intro a ha
      simp only [wrap,nextState,serialPureRootRecycleTick,ha,ite_true]
    · rintro ⟨m,ps,rs⟩ ha
      cases m <;> first | rfl | simp [pureRootWiped] at ha
  exact ⟨tag,by
    simpa only [nextState,done,pureRootAfterWipe,g,PublicRemainderSettle.wipeCost,
      Nat.add_assoc,Nat.add_zero,List.append_nil] using (P.join S).join W⟩

/-- Close the existing recycle port by returning to the same Rows inlet.
The reissue row is the first Rows tick, not an extra selector. -/
def serialPureRootLoopTick (live : Lanes) : PureRootRecycleState C k →
    PureRootRecycleState C k × List Bool
  | q@(.restart s) =>
    match pureRootRowsInlet s with
    | some a => (.prior a.1,a.2)
    | none => serialPureRootRecycleTick live q
  | q => serialPureRootRecycleTick live q

private def pureLoopResume : PureRootRecycleState C k → Bool
  | .restart s => (pureRootRowsInlet s).isSome
  | _ => false

private theorem pure_root_loop_prefix (live : Lanes) {s q : PureRootRecycleState C k}
    {ev : List Bool} {t : ℕ} (H : ChargedSegment (serialPureRootRecycleTick live) s q ev t) :
    ChargedSegment (serialPureRootLoopTick live) s q ev t := by
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch pureLoopResume
    (serialPureRootRecycleTick live) (serialPureRootLoopTick live) id
    (fun s h => by
      cases s with
      | prior _ => simp [pureLoopResume] at h
      | wipe _ _ _ _ _ _ _ _ _ => simp [pureLoopResume] at h
      | restart s =>
        cases s with
        | prior _ => simp [pureLoopResume,pureRootRowsInlet] at h
        | guard _ _ _ _ _ _ q => cases q <;> first | rfl | simp [pureLoopResume,pureRootRowsInlet] at h)
    (fun s h => by
      cases s with
      | prior _ | wipe _ _ _ _ _ _ _ _ _ => rfl
      | restart s =>
        cases D : pureRootRowsInlet s with
        | none => simp [serialPureRootLoopTick,D]
        | some a => simp [pureLoopResume,D] at h) i s q ev E
  exact ⟨j,hj.trans hi,J⟩

private def pureLoopGuardReady : PublicHigherDerivativeGuard.State → Bool
  | .ready _ _ => true
  | _ => false

private theorem pure_root_loop_scan (live held : Lanes) (wire : WordHead) (old : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    {s : PublicHigherDerivativeGuard.State} {b : Bool} {r : Row} {t : ℕ}
    (H : ChargedSegment PublicHigherDerivativeGuard.tick s (.ready b r) [] t) :
    ChargedSegment (serialPureRootLoopTick (C := C) live)
      (.restart (.guard wire held old d w z s))
      (.restart (.guard wire held old d w z (.ready b r))) [] t := by
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch pureLoopGuardReady
    PublicHigherDerivativeGuard.tick (serialPureRootLoopTick (C := C) live)
    (fun s => .restart (.guard wire held old d w z s))
    (fun s h => by cases s <;> first | rfl | simp [pureLoopGuardReady] at h)
    (fun s h => by cases s <;> first | rfl | simp [pureLoopGuardReady] at h)
    i s (.ready b r) [] E
  exact ⟨j,hj.trans hi,J⟩

private def pureLoopRowsDone : PublicHigherDerivativeRows.State → Bool
  | .pure _ _ => true
  | _ => false

private theorem pure_root_loop_rows (live held : Lanes) (wire : WordHead) (old : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (b : Bool) (r : Row) {out : PublicHigherDerivativeRows.State} {t : ℕ}
    (H : ChargedSegment PublicHigherDerivativeRows.tick (.prior (.prior (.ready b r) held.work)) out [] t)
    (moved : out ≠ .prior (.prior (.ready b r) held.work)) :
    ChargedSegment (serialPureRootLoopTick (C := C) live)
      (.restart (.guard wire held old d w z (.ready b r)))
      (.prior (.rows wire old held.cap held.bank d w z out)) [] t := by
  let src : PublicHigherDerivativeRows.State := .prior (.prior (.ready b r) held.work)
  let wrap (q : PublicHigherDerivativeRows.State) : PureRootRecycleState C k :=
    .prior (.rows wire old held.cap held.bank d w z q)
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch pureLoopRowsDone
    PublicHigherDerivativeRows.tick (serialPureRootLoopTick (C := C) live) wrap
    (fun s h => by cases s <;> first | rfl | simp [pureLoopRowsDone] at h)
    (fun s h => by cases s <;> first | rfl | simp [pureLoopRowsDone] at h) i src out [] E
  cases j with
  | zero =>
    have A : src=out := by
      simpa [wrap,execute] using congrArg Prod.fst J
    exact (moved A.symm).elim
  | succ j =>
    have eq : serialPureRootLoopTick (C := C) live (.restart (.guard wire held old d w z (.ready b r))) =
        serialPureRootLoopTick live (wrap src) := rfl
    exact ⟨j+1,hj.trans hi,by simpa only [execute.eq_2,eq] using J⟩

section PureRootLoop

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (bank)

/-- The trace is proof data. Its empty case pays the final regular
Rows pass; each cons pays one guard, stride and retired-packet wipe. -/
def pureRootLoopCost (p : ℕ) [Fact p.Prime] : List (ZMod p) → List (List (ZMod p)) → ℕ
  | xs,[] =>
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let L := (paddedCoefficients xs).length
    (PublicHigherDerivativeGuard.guardCost n L xs.length+1)+
      (1+PublicHigherDerivativeRows.stageBudget n L xs.tail.length
        (paddedCoefficients (PublicHigherDerivativeRows.coefficients 1 xs.tail)).length)
  | xs,ys::trace =>
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let L := (paddedCoefficients xs).length
    (PublicHigherDerivativeGuard.guardCost n L xs.length+1)+
      (PublicHigherStride.extraBudget n L xs.length (paddedCoefficients ys).length+1)+
      (PublicRemainderSettle.wipeCost L+1)+pureRootLoopCost p ys trace

private def pureLoopRow (p : ℕ) [Fact p.Prime] (l : Layout) (i : ℕ)
    (master : WordHead) (raw : PackedHead) (f : PublicHigherNormalizeRows.Fixed)
    (cs : List (ZMod p)) : Row :=
  ⟨l.frame (PublicNonmonicPowerIngress.mountedWidth p) p i [],master,raw,bank cs,f⟩

private def pureLoopStart (wire : WordHead) (old : PackedHead) (cap : WordHead)
    (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (row : Row) : PureRootRecycleState C k :=
  let g := PublicHigherDerivativeGuard.loan row
  .restart (.guard wire ⟨⟨[],[]⟩,cap,bank⟩ old d w z (.scanning g.1 g.2))

private theorem pure_root_loop_mounted {p : ℕ} [Fact p.Prime] (live : Lanes)
    (wire : WordHead) (old : PackedHead) (cap : WordHead) (work : PublicRemainderSecond.Workspace)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (l : Layout) (i : ℕ) (master : WordHead) (raw : PackedHead)
    (f : PublicHigherNormalizeRows.Fixed) (hist : List Bool) (spent : f.spentExponent=⟨hist,[]⟩)
    (tag : PublicHigherCutoffScale.TagPairBlank z) (fs : List (ZMod p)) (positive : fs≠[]) :
    ∃ (gs : List (ZMod p)) (trace : List (List (ZMod p))) (l' : Layout) (j : ℕ),
      gs≠[] ∧ (ofDense (gs++[1])).derivative≠0 ∧
      ofDense (fs++[1])=ofDense (gs++[1]) ^ (p^trace.length) ∧
      ChargedSegment (serialPureRootLoopTick (C := C) live)
        (pureLoopStart wire old cap work d w z (pureLoopRow p l i master raw f (fs++[1])))
        (.prior (.rows wire old cap work d w z
          (.regular (pureLoopRow p l' j master raw f (gs++[1]))
            (bank (PublicHigherDerivativeRows.coefficients 1 (gs++[1]).tail))))) []
        (pureRootLoopCost p (fs++[1]) trace) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let cs := fs++[1]
  let r := pureLoopRow p l i master raw f cs
  let held : Lanes := ⟨⟨[],[]⟩,cap,work⟩
  let vals := cs.map ZMod.val
  let b := !derivativeSeen p 0 vals
  have fit (xs : List (ZMod p)) : ∀ a ∈ xs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt c
  have pk : r.output=⟨[],PublicHigherNormalizeRows.packets n vals⟩ := by
    rw [PublicHigherStride.mountedPackets]
    rfl
  have M : r.frame.modulus=⟨[],canonicalBits n p⟩ :=
    PublicNonmonicNormalizedLower.liveModulus l n p i []
  have B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
    simp [r,pureLoopRow,Layout.frame,cycleFrameAt,select_issue]
  have scan := PublicHigherDerivativeGuard.scanning_exact r n p vals (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) (fit cs) pk M B
  have A : ChargedSegment (serialPureRootLoopTick (C := C) live)
      (pureLoopStart wire old cap work d w z r)
      (.restart (.guard wire held old d w z (.ready b r))) []
      (PublicHigherDerivativeGuard.guardCost n r.output.rest.length cs.length+1) := by
    simpa only [vals,List.length_map,pureLoopStart,held,b] using
      pure_root_loop_scan (C := C) live held wire old d w z scan
  have flag : b=true ↔ (ofDense cs).derivative=0 := by
    change (!derivativeSeen p 0 vals)=true ↔ _
    rw [Bool.not_eq_true']
    exact PublicHigherDerivativeGuard.derivative_zero cs
  cases E : b with
  | false =>
    have NZ : (ofDense cs).derivative≠0 := by
      intro G
      have F := flag.mpr G
      rw [E] at F
      cases F
    obtain ⟨a,rest,split⟩ := List.exists_cons_of_ne_nil (show cs≠[] by simp [cs])
    let cur : PublicHigherDerivativeGuard.State := .ready false r
    have I : ChargedSegment PublicHigherDerivativeGuard.tick cur cur [] 0 := ⟨0,by decide,rfl⟩
    have srcEq : (⟨[],PublicHigherNormalizeRows.packets n (a.val::rest.map ZMod.val)⟩ : PackedHead)=r.output := by
      rw [pk,show vals=a.val::rest.map ZMod.val by simp only [vals,split,List.map_cons]]
    have P : ChargedSegment PublicHigherStride.tick (.prior cur ⟨[],[]⟩)
        (.regular ⟨l.frame n p i [],master,raw,
          ⟨[],PublicHigherNormalizeRows.packets n (a.val::rest.map ZMod.val)⟩,f⟩ ⟨[],[]⟩) [] 1 := by
      rw [srcEq]
      exact PublicHigherStride.ready_false cur r [] 0 ⟨[],[]⟩ I
    obtain ⟨l',j,J⟩ := PublicHigherDerivativeRows.mounted_regular (.prior cur ⟨[],[]⟩)
      l n p i a.val master f raw hist (rest.map ZMod.val) [] 1 (Fact.out : p.Prime).one_lt
      (PublicNonmonicPowerIngress.mountedWidth_fits p) (fit rest) spent P
    have outEq : PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 (rest.map ZMod.val))=
        paddedCoefficients (PublicHigherDerivativeRows.coefficients 1 cs.tail) := by
      rw [PublicHigherDerivativeRows.products_coefficients_packet]
      simp only [split,List.tail_cons]
    have lenEq := congrArg (fun q : PackedHead => q.rest.length) srcEq
    rw [outEq,srcEq,lenEq] at J
    have W := pure_root_loop_rows (C := C) live held wire old d w z false r J (by intro X; cases X)
    rw [E] at A
    refine ⟨fs,[],l',j,positive,NZ,by simp,?_⟩
    simpa only [held,r,pureLoopRow,cs,cur,bank,n,pureRootLoopCost,split,List.tail_cons,
      List.length_map,List.append_nil] using A.join W
  | true =>
    have HZ := flag.mp E
    have len : 1<cs.length := by simpa [cs] using List.length_pos_iff.mpr positive
    have last : cs[cs.length-1]?.getD 0=1 := by
      simp only [cs,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    let next := PrimeFieldFactorization.denseCoefficientStride p cs
    obtain ⟨op,read,pow,smaller⟩ := PublicHigherStride.selected_packet_semantics cs len last HZ
    have deg : (ofDense cs).natDegree=fs.length := by
      change (ofDense (fs++[1])).natDegree=fs.length
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept _ _ one_ne_zero)]
      simp
    have nextDeg : (ofDense next).natDegree=next.length-1 := readPadded_degree read
    have power : ofDense cs=ofDense next ^ p := pow
    have D := congrArg Polynomial.natDegree power
    rw [deg,Polynomial.natDegree_pow,nextDeg] at D
    have top : next[next.length-1]?.getD 0=1 := by
      rw [show next[next.length-1]?.getD 0=cs[(next.length-1)*p]?.getD 0 from
          PrimeFieldFactorization.denseCoefficientStride_getD p (Fact.out : p.Prime).pos cs _,
        Nat.mul_comm (next.length-1) p,← D,show fs.length=cs.length-1 by simp [cs]]
      exact last
    have monic : (ofDense next).Monic := by
      change (ofDense next).coeff (ofDense next).natDegree = 1
      rw [nextDeg]
      exact top
    obtain ⟨ys,forms⟩ := PublicSquarefreeGcd.leading_one_words next monic nextDeg
    have dec : ys.length<fs.length := by
      have L : (ofDense next).natDegree<(ofDense cs).natDegree := smaller
      rw [nextDeg,forms,deg,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at L
      exact L
    have ysPos : ys≠[] := by
      intro Y
      rw [forms,Y,List.nil_append,List.length_cons,List.length_nil,Nat.sub_self,Nat.mul_zero] at D
      exact positive (List.length_eq_zero_iff.mp D)
    let cur : PublicHigherDerivativeGuard.State := .ready true r
    have I : ChargedSegment PublicHigherDerivativeGuard.tick cur cur [] 0 := ⟨0,by decide,rfl⟩
    have S := PublicHigherStride.ready_true cur r [] 0 n p vals (Fact.out : p.Prime).pos
      (PublicNonmonicPowerIngress.mountedWidth_fits p) (fit cs) I pk M B
    change PublicHigherNormalizeRows.packets n (PublicHigherStride.chosen p 0 vals)=paddedCoefficients next at op
    rw [op] at S
    have J := PublicHigherDerivativeRows.preserve_pure (.prior cur ⟨[],[]⟩) r _ [] _ S
    have J₀ : ChargedSegment PublicHigherDerivativeRows.tick (.prior (.prior (.ready true r) held.work))
        (.pure r (bank next)) []
        (PublicHigherStride.extraBudget n r.output.rest.length cs.length (paddedCoefficients next).length+1) := by
      simpa only [held,cur,bank,vals,List.length_map,Nat.zero_add] using J
    have W := pure_root_loop_rows (C := C) live held wire old d w z true r J₀ (by intro X; cases X)
    rw [E] at A
    let fence : PureRootRowsState C k := .rows wire old cap work d w z (.pure r (bank next))
    have Z : ChargedSegment (serialPureRootRowsTick live) fence fence [] 0 := ⟨0,by decide,rfl⟩
    obtain ⟨_,R⟩ := serial_pure_root_recycle live fence wire old cap work d w z r (bank next) rfl tag [] 0 Z
    have R₀ : ChargedSegment (serialPureRootLoopTick live) (.prior fence)
        (pureLoopStart wire old cap work d w z (pureLoopRow p l i master raw f (ys++[1]))) []
        (PublicRemainderSettle.wipeCost r.output.rest.length+1) := by
      simpa only [forms,n,r,pureLoopRow,pureLoopStart,Nat.zero_add] using pure_root_loop_prefix live R
    obtain ⟨gs,trace,l',j,gsPos,NZ,P,T⟩ :=
      pure_root_loop_mounted live wire old cap work d w z l i master raw f hist spent tag ys ysPos
    refine ⟨gs,next::trace,l',j,gsPos,NZ,?_,?_⟩
    · calc
        ofDense cs = ofDense next ^ p := power
        _ = (ofDense (gs++[1]) ^ (p^trace.length)) ^ p := by rw [forms,P]
        _ = _ := by rw [← pow_mul,List.length_cons,pow_succ]
    · have R₁ := ((A.join W).join R₀).join T
      simpa only [← forms,r,pureLoopRow,cs,held,fence,bank,n,pureRootLoopCost,
        List.append_nil] using R₁
termination_by fs.length

/-- On one already mounted positive monic root, the alternating work
and root packets suffice until an actual regular derivative is written.
The number of pure steps is a proof witness, not a physical tag. -/
theorem serial_pure_root_loop {p : ℕ} [Fact p.Prime] (live : Lanes) (s : PureRootRecycleState C k)
    (wire : WordHead) (old : PackedHead) (cap : WordHead) (work : PublicRemainderSecond.Workspace)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (l : Layout) (i : ℕ) (master : WordHead) (raw : PackedHead)
    (f : PublicHigherNormalizeRows.Fixed) (hist : List Bool) (spent : f.spentExponent=⟨hist,[]⟩)
    (tag : PublicHigherCutoffScale.TagPairBlank z) (fs : List (ZMod p)) (positive : fs≠[])
    (ev : List Bool) (t : ℕ)
    (H : ChargedSegment (serialPureRootRecycleTick live) s
      (pureLoopStart wire old cap work d w z (pureLoopRow p l i master raw f (fs++[1]))) ev t) :
    PublicHigherCutoffScale.TagPairBlank z ∧
    ∃ (gs : List (ZMod p)) (trace : List (List (ZMod p))) (l' : Layout) (j : ℕ),
      gs≠[] ∧ (ofDense (gs++[1])).derivative≠0 ∧
      ofDense (fs++[1])=ofDense (gs++[1]) ^ (p^trace.length) ∧
      ChargedSegment (serialPureRootLoopTick live) s
        (.prior (.rows wire old cap work d w z
          (.regular (pureLoopRow p l' j master raw f (gs++[1]))
            (bank (PublicHigherDerivativeRows.coefficients 1 (gs++[1]).tail))))) ev
        (t+pureRootLoopCost p (fs++[1]) trace) := by
  obtain ⟨gs,trace,l',j,NZ,G,P,J⟩ :=
    pure_root_loop_mounted live wire old cap work d w z l i master raw f hist spent tag fs positive
  exact ⟨tag,gs,trace,l',j,NZ,G,P,by
    simpa only [List.append_nil] using (pure_root_loop_prefix live H).join J⟩

end PureRootLoop

/-- Trim and classify the derivative in its own returned lane. The two
workspace packets are parked, not lent to a fictitious cross. -/
inductive PureRootShapeState (C k : ℕ) where
  | prior (s : PureRootRecycleState C k)
  | trim (wire : WordHead) (old : PackedHead) (cap : WordHead)
      (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicHigherDerivativeTrim.State)
  | inspect (wire : WordHead) (old : PackedHead) (cap : WordHead)
      (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (row : Row) (s : PublicEuclidRotation.Scan)

private def pureRootShapeInlet :
    PureRootRecycleState C k → Option (PureRootShapeState C k × List Bool)
  | .prior (.rows wire old cap bank d w z a@(.regular _ _)) =>
    let q := PublicHigherDerivativeTrim.tick (.prior a)
    some (.trim wire old cap bank d w z q.1,q.2)
  | _ => none

def serialPureRootShapeTick (live : Lanes) : PureRootShapeState C k →
    PureRootShapeState C k × List Bool
  | .prior s =>
    match pureRootShapeInlet s with
    | some a => a
    | none => let q := serialPureRootLoopTick live s; (.prior q.1,q.2)
  | .trim wire old cap bank d w z (.ready r x) =>
    let q := PublicEuclidRotation.shapeTick ⟨.first false,x⟩
    (.inspect wire old cap bank d w z r q.1,q.2)
  | .trim wire old cap bank d w z s =>
    let q := PublicHigherDerivativeTrim.tick s
    (.trim wire old cap bank d w z q.1,q.2)
  | .inspect wire old cap bank d w z r s =>
    let q := PublicEuclidRotation.shapeTick s
    (.inspect wire old cap bank d w z r q.1,q.2)

private def pureRootTrimReady : PublicHigherDerivativeTrim.State → Bool
  | .ready _ _ => true
  | _ => false

private theorem pure_root_trim_first (live : Lanes) {s : PureRootRecycleState C k}
    (wire : WordHead) (old : PackedHead) (cap : WordHead) (bank : PublicRemainderSecond.Workspace)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (r : Row)
    (x y : PackedHead) (ev : List Bool) (t u : ℕ)
    (H : ChargedSegment (serialPureRootLoopTick live) s
      (.prior (.rows wire old cap bank d w z (.regular r x))) ev t)
    (J : ChargedSegment PublicHigherDerivativeTrim.tick (.prior (.regular r x)) (.ready r y) [] u) :
    ChargedSegment (serialPureRootShapeTick live) (.prior s)
      (.trim wire old cap bank d w z (.ready r y)) ev (t+u) := by
  let stop : PureRootRecycleState C k := .prior (.rows wire old cap bank d w z (.regular r x))
  let wrap (q : PublicHigherDerivativeTrim.State) : PureRootShapeState C k :=
    .trim wire old cap bank d w z q
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (pureRootShapeInlet s).isSome) (serialPureRootLoopTick live) (serialPureRootShapeTick live)
    PureRootShapeState.prior (fun s h => by
      cases s with
      | wipe _ _ _ _ _ _ _ _ _ | restart _ => simp [pureRootShapeInlet] at h
      | prior s =>
        cases s with
        | prior _ => simp [pureRootShapeInlet] at h
        | rows _ _ _ _ _ _ _ q => cases q <;> first | rfl | simp [pureRootShapeInlet] at h)
    (fun s h => by cases D : pureRootShapeInlet s with
      | none => simp [serialPureRootShapeTick,D]
      | some a => simp [D] at h) i s stop ev E
  have P : ChargedSegment (serialPureRootShapeTick live) (.prior s) (.prior stop) ev t :=
    ⟨j,hj.trans hi,K⟩
  obtain ⟨a,ha,D⟩ := J
  obtain ⟨m,hm,M⟩ := PublicHigherCutoffFourth.before_switch pureRootTrimReady
    PublicHigherDerivativeTrim.tick (serialPureRootShapeTick (C := C) live) wrap
    (fun q h => by cases q <;> first | rfl | simp [pureRootTrimReady] at h)
    (fun q h => by cases q <;> first | rfl | simp [pureRootTrimReady] at h)
    a (.prior (.regular r x)) (.ready r y) [] D
  cases m with
  | zero =>
    have E := congrArg Prod.fst M
    simp [wrap,execute] at E
  | succ m =>
    have same : serialPureRootShapeTick live (.prior stop) =
        serialPureRootShapeTick live (wrap (.prior (.regular r x))) := rfl
    have Q : ChargedSegment (serialPureRootShapeTick live) (.prior stop)
        (wrap (.ready r y)) [] u :=
      ⟨m+1,hm.trans ha,by simpa only [execute.eq_2,same] using M⟩
    simpa only [List.append_nil,wrap] using P.join Q

private theorem pure_root_inspect_lift (live : Lanes) (wire : WordHead) (old : PackedHead)
    (cap : WordHead) (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : Row) (s : PublicEuclidRotation.Scan) (t : ℕ) :
    execute (serialPureRootShapeTick (C := C) live) t (.inspect wire old cap bank d w z r s) =
      let q := execute PublicEuclidRotation.shapeTick t s
      (.inspect wire old cap bank d w z r q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialPureRootShapeTick,ih]

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense) in
/-- Finish the actual regular Rows output with its paid in-place trim
and restored singleton/positive shape. Neither route opens the bank. -/
theorem serial_pure_root_shape {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PureRootRecycleState C k) (wire : WordHead) (old : PackedHead) (cap : WordHead)
    (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : Row) (fs : List (ZMod p)) (positive : fs≠[])
    (current : r.output=⟨[],paddedCoefficients (fs++[1])⟩)
    (nz : (ofDense (fs++[1])).derivative≠0) (tag : PublicHigherCutoffScale.TagPairBlank z)
    (ev : List Bool) (t : ℕ)
    (H : let ds := PublicHigherDerivativeRows.coefficients 1 (fs++[1]).tail
         ChargedSegment (serialPureRootLoopTick live) s
           (.prior (.rows wire old cap bank d w z (.regular r ⟨[],paddedCoefficients ds⟩))) ev t) :
    let ds := PublicHigherDerivativeRows.coefficients 1 (fs++[1]).tail
    let n := PublicNonmonicPowerIngress.mountedWidth p
    r.output=⟨[],paddedCoefficients (fs++[1])⟩ ∧ PublicHigherCutoffScale.TagPairBlank z ∧
    ∃ (gs : List (ZMod p)) (a : ZMod p) (j : ℕ),
      a≠0 ∧ ds=(gs++[a])++List.replicate j 0 ∧
      (gs++[a]).length≤fs.length ∧
      readPadded (paddedCoefficients (gs++[a]))=some (gs.length,(ofDense (fs++[1])).derivative) ∧
      ChargedSegment (serialPureRootShapeTick live) (.prior s)
        (.inspect wire old cap bank d w z r
          ⟨.done (if gs.isEmpty then .singleton else .positive),⟨[],paddedCoefficients (gs++[a])⟩⟩) ev
        (t+PublicHigherDerivativeTrim.extraBudget p (paddedCoefficients ds).length
          (paddedCoefficients gs).length j+PublicEuclidRotation.shapeCost n) := by
  intro ds n
  have sem : ofDense ds=(ofDense (fs++[1])).derivative := PublicHigherDerivativeRows.coefficients_exact _
  obtain ⟨gs,a,j,ha,E⟩ := PublicHigherDerivativeTrim.highestNonzero ds (by rwa [sem])
  let g : PackedHead := ⟨[],paddedCoefficients (gs++[a])⟩
  let x : PackedHead := ⟨[],paddedCoefficients ds⟩
  let trimT := PublicHigherDerivativeTrim.extraBudget p x.rest.length (paddedCoefficients gs).length j
  have D : ofDense (gs++[a])=(ofDense (fs++[1])).derivative := by
    rw [E,PublicHigherDerivativeTrim.trailing_zeros] at sem
    exact sem
  have can := PublicHigherDerivativeTrim.canonical_kept gs a ha
  have dg : (ofDense (gs++[a])).natDegree=gs.length := by
    rw [ofDense_degree _ can]
    simp
  have df : (ofDense (fs++[1])).natDegree=fs.length := by
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept _ _ one_ne_zero)]
    simp
  have span : (gs++[a]).length≤fs.length := by
    have L := Polynomial.natDegree_derivative_lt
      (show (ofDense (fs++[1])).natDegree≠0 by rw [df]; exact (List.length_pos_iff.mpr positive).ne')
    rw [← D,dg,df] at L
    simpa using L
  have R := readPadded_padded (gs++[a]) can
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,D] at R
  let q : PublicHigherDerivativeRows.State := .regular r x
  have I : ChargedSegment PublicHigherDerivativeRows.tick q
      (.regular r ⟨[],paddedCoefficients ((gs++[a])++List.replicate j 0)⟩) [] 0 := by
    rw [← E]
    exact ⟨0,by decide,rfl⟩
  have J := PublicHigherDerivativeTrim.mounted_trim q r gs a ha j [] 0 I
  have U : ChargedSegment PublicHigherDerivativeTrim.tick (.prior (.regular r x))
      (.ready r g) [] trimT := by simpa only [q,g,x,trimT,← E,Nat.zero_add] using J
  have P := pure_root_trim_first live wire old cap bank d w z r x g ev t trimT H U
  let shape := if gs.isEmpty then PublicEuclidRotation.Shape.singleton else .positive
  have shapeRun : execute PublicEuclidRotation.shapeTick (PublicEuclidRotation.shapeCost n)
      ⟨.first false,g⟩=(⟨.done shape,g⟩,[]) := by
    have K := (PublicSquarefreeLayerFrame.canonical_word_view (gs++[a]) can).1
    rw [show PublicSquarefreeLayerFrame.mountedWidth p=n from rfl] at K
    cases gs <;> simpa [shape,g,PublicQuotientComplete.bank,PublicSquarefreeDisposition.useFirst] using K
  let m := PublicEuclidRotation.shapeCost n-1
  have mEq : m+1=PublicEuclidRotation.shapeCost n := by
    dsimp only [m,PublicEuclidRotation.shapeCost]
    omega
  have S : ChargedSegment (serialPureRootShapeTick (C := C) live)
      (.trim wire old cap bank d w z (.ready r g))
      (.inspect wire old cap bank d w z r ⟨.done shape,g⟩) []
      (PublicEuclidRotation.shapeCost n) := ⟨m+1,mEq.le,by
    rw [← mEq] at shapeRun
    have K := congrArg (fun q : PublicEuclidRotation.Scan × List Bool =>
      (PureRootShapeState.inspect (C := C) wire old cap bank d w z r q.1,q.2)) shapeRun
    simpa only [execute.eq_2,serialPureRootShapeTick,pure_root_inspect_lift] using K⟩
  exact ⟨current,tag,gs,a,j,ha,E,span,R,by simpa only [List.append_nil] using P.join S⟩

/-- At the first root only, an actual request for another contraction
stays parked at the Rows end. The other phases are exactly the old
shape driver, and no new lane is reserved. -/
def serialPureOnceShapeTick (live : Lanes) (s : PureRootShapeState C k) :
    PureRootShapeState C k × List Bool :=
  match s with
  | .prior (.prior (.rows _ _ _ _ _ _ _ (.pure _ _))) => (s,[])
  | _ => serialPureRootShapeTick live s

theorem pure_once_second_park (live : Lanes) (wire : WordHead) (old : PackedHead)
    (cap : WordHead) (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : Row) (next : PackedHead) :
    let s : PureRootShapeState C k := .prior (.prior (.rows wire old cap bank d w z (.pure r next)))
    serialPureOnceShapeTick live s=(s,[]) := rfl

private def pureOnceRowsDone : PureRootRowsState C k → Bool
  | .rows _ _ _ _ _ _ _ (.pure _ _) | .rows _ _ _ _ _ _ _ (.regular _ _) => true
  | _ => false

private theorem pure_once_rows_prefix (live : Lanes) {s q : PureRootRowsState C k}
    {ev : List Bool} {t : ℕ} (H : ChargedSegment (serialPureRootRowsTick live) s q ev t) :
    ChargedSegment (serialPureOnceShapeTick live) (.prior (.prior s)) (.prior (.prior q)) ev t := by
  obtain ⟨i,hi,E⟩ := H
  let wrap (s : PureRootRowsState C k) : PureRootShapeState C k := .prior (.prior s)
  have idle (s : PureRootRowsState C k) (hs : pureOnceRowsDone s=true) :
      serialPureRootRowsTick live s=(s,[]) := by
    cases s with
    | prior _ => simp [pureOnceRowsDone] at hs
    | rows _ _ _ _ _ _ _ m => cases m <;> first | rfl | simp [pureOnceRowsDone] at hs
  have go (s : PureRootRowsState C k) (hs : pureOnceRowsDone s=false) :
      serialPureOnceShapeTick live (wrap s)=(wrap (serialPureRootRowsTick live s).1,(serialPureRootRowsTick live s).2) := by
    cases s with
    | prior _ => rfl
    | rows _ _ _ _ _ _ _ m => cases m <;> first | rfl | simp [pureOnceRowsDone] at hs
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch pureOnceRowsDone
    (serialPureRootRowsTick live) (serialPureOnceShapeTick live) wrap idle go i s q ev E
  exact ⟨j,hj.trans hi,J⟩

private def pureOnceActive : PureRootShapeState C k → Bool
  | .prior (.prior (.rows _ _ _ _ _ _ _ (.regular _ _))) => true
  | .trim .. | .inspect .. => true
  | _ => false

private theorem pure_once_active_tick (live : Lanes) (s : PureRootShapeState C k)
    (H : pureOnceActive s=true) :
    serialPureOnceShapeTick live s=serialPureRootShapeTick live s ∧
      pureOnceActive (serialPureRootShapeTick live s).1=true := by
  cases s with
  | prior q =>
    cases q with
    | prior q =>
      cases q with
      | prior _ => simp [pureOnceActive] at H
      | rows _ _ _ _ _ _ _ m =>
        cases m <;> first | exact ⟨rfl,rfl⟩ | simp [pureOnceActive] at H
    | wipe _ _ _ _ _ _ _ _ _ => simp [pureOnceActive] at H
    | restart _ => simp [pureOnceActive] at H
  | trim _ _ _ _ _ _ _ q => cases q <;> exact ⟨rfl,rfl⟩
  | inspect _ _ _ _ _ _ _ _ _ => exact ⟨rfl,rfl⟩

private theorem pure_once_execute (live : Lanes) (s : PureRootShapeState C k) (t : ℕ)
    (H : pureOnceActive s=true) :
    execute (serialPureOnceShapeTick live) t s=execute (serialPureRootShapeTick live) t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    obtain ⟨step,next⟩ := pure_once_active_tick live s H
    simp only [execute.eq_2,step,ih _ next]

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense) in
private theorem pure_once_finish_singleton {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PureRootRowsState C k) (wire : WordHead) (old : PackedHead) (cap : WordHead)
    (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : Row) (fs : List (ZMod p)) (positive : fs≠[])
    (current : r.output=⟨[],paddedCoefficients (fs++[1])⟩)
    (nz : (ofDense (fs++[1])).derivative≠0)
    (degree : (ofDense (fs++[1])).derivative.natDegree=0)
    (tag : PublicHigherCutoffScale.TagPairBlank z) (ev : List Bool) (t : ℕ)
    (H : let ds := PublicHigherDerivativeRows.coefficients 1 (fs++[1]).tail
         ChargedSegment (serialPureRootRowsTick live) s
           (.rows wire old cap bank d w z (.regular r ⟨[],paddedCoefficients ds⟩)) ev t) :
    let ds := PublicHigherDerivativeRows.coefficients 1 (fs++[1]).tail
    let n := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (a : ZMod p) (j : ℕ),
      a≠0 ∧ ds=[a]++List.replicate j 0 ∧
      readPadded (paddedCoefficients [a])=some (0,(ofDense (fs++[1])).derivative) ∧
      ChargedSegment (serialPureOnceShapeTick live) (.prior (.prior s))
        (.inspect wire old cap bank d w z r ⟨.done .singleton,⟨[],paddedCoefficients [a]⟩⟩) ev
        (t+(PublicHigherDerivativeTrim.extraBudget p (paddedCoefficients ds).length 0 j+
          PublicEuclidRotation.shapeCost n)) := by
  intro ds n
  let src : PureRootRecycleState C k :=
    .prior (.rows wire old cap bank d w z (.regular r ⟨[],paddedCoefficients ds⟩))
  have J : ChargedSegment (serialPureRootLoopTick live) src src [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨_,_,gs,a,j,ha,E,_,R,S⟩ :=
    serial_pure_root_shape live src wire old cap bank d w z r fs positive current nz tag [] 0 J
  have gs0 : gs=[] := List.length_eq_zero_iff.mp ((readPadded_degree R).symm.trans degree)
  subst gs
  have P : ChargedSegment (serialPureOnceShapeTick live) (.prior (.prior s)) (.prior src) ev t :=
    pure_once_rows_prefix live H
  obtain ⟨q,hq,Q⟩ := S
  rw [← pure_once_execute live (.prior src) q rfl] at Q
  have D : ChargedSegment (serialPureOnceShapeTick live) (.prior src)
      (.inspect wire old cap bank d w z r ⟨.done .singleton,⟨[],paddedCoefficients [a]⟩⟩) []
      (PublicHigherDerivativeTrim.extraBudget p (paddedCoefficients ds).length 0 j+
        PublicEuclidRotation.shapeCost n) :=
    ⟨q,by simp only [Nat.zero_add] at hq; exact hq,Q⟩
  exact ⟨a,j,ha,E,R,by simpa only [List.append_nil] using P.join D⟩

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense) in
/-- The actual first raw pure contraction reaches a rewound root and
its nonzero constant derivative. No later contraction or writer runs. -/
theorem serial_raw_first_pure_singleton {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead≠0)
    (originalZero : (ofDense (normalizedCoeffs pre lead)).derivative=0)
    (nz : let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
      (ofDense ys).derivative≠0)
    (degree : let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
      (ofDense ys).derivative.natDegree=0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let whead : WordHead := ⟨[],wire ps raw⟩
    let source := serialShapeStart (C := C) (wire ps raw) a b work
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let vals := (normalizedCoeffs pre lead).map ZMod.val
    let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
    let L := (PublicHigherStride.stridePacket pre lead).length
    ∃ (e : List Bool) (orig : Row) (events xs widthBits : List Bool) (z : WiredSchoolbookState k (Fin 6))
      (l : ConductorLiveAccumulation.Layout) (i : ℕ) (fs : List (ZMod p)) (c : ZMod p) (j : ℕ),
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] widthBits
      let r : Row := ⟨l.frame n p i [],orig.master,orig.input,⟨[],paddedCoefficients (fs++[1])⟩,orig.fixed⟩
      let ds := PublicHigherDerivativeRows.coefficients 1 ys.tail
      let pureT := launchBudget ps raw+1+(routeBudget pre lead e C xs widthBits+1+scanBudget n orig vals+
        PublicHigherDerivativeStrideJoin.strideBudget true true n p orig vals+3)
      let guardT := pureT+1+(PublicHigherDerivativeGuard.guardCost n L ys.length+1)
      let rowsT := guardT+(1+PublicHigherDerivativeRows.stageBudget n L ys.tail.length
        (paddedCoefficients ds).length)
      Origin pre lead e orig ∧ PublicHigherCutoffScale.TagPairBlank z ∧ live.bank=PublicRemainderSecond.blank ∧
      ys=fs++[1] ∧ fs≠[] ∧ c≠0 ∧ ofDense (normalizedCoeffs pre lead)=ofDense (fs++[1])^p ∧
      r.frame.modulus=⟨[],canonicalBits n p⟩ ∧ r.frame.left=[.start] ∧
      readPadded (paddedCoefficients [c])=some (0,(ofDense (fs++[1])).derivative) ∧
      ChargedSegment (serialPureOnceShapeTick live) (.prior (.prior (.prior (.prior source))))
        (.inspect whead orig.output live.cap live.bank d w z r
          ⟨.done .singleton,⟨[],paddedCoefficients [c]⟩⟩) events
        (rowsT+(PublicHigherDerivativeTrim.extraBudget p (paddedCoefficients ds).length 0 j+
          PublicEuclidRotation.shapeCost n)) := by
  intro raw ps whead source n vals ys L
  obtain ⟨e,orig,events,xs,widthBits,z,O,tag,_,read,pow,_,H⟩ :=
    serial_raw_pure_stride (C := C) live hC pre lead h hl originalZero a b work X Y B
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] widthBits
  let pureT := launchBudget ps raw+1+(routeBudget pre lead e C xs widthBits+1+scanBudget n orig vals+
    PublicHigherDerivativeStrideJoin.strideBudget true true n p orig vals+3)
  obtain ⟨tag',_,zeroSpec,G⟩ := serial_pure_restart_guard live source whead pre lead e orig d w z O tag events pureT H
  let guardT := pureT+1+(PublicHigherDerivativeGuard.guardCost n L ys.length+1)
  let restart : PureRestartState C k := .prior source
  obtain ⟨_,rows⟩ := serial_pure_guard_rows live restart whead pre lead e orig d w z h hl originalZero
    O hWork tag' events guardT G
  rcases rows with ⟨ztrue,_,_,_,_⟩ | ⟨_,_,l,i,J⟩
  · exact (nz (zeroSpec.mp ztrue)).elim
  · obtain ⟨pos,last⟩ := first_pure_root_words pre lead h hl originalZero
    have semDeg : (ofDense ys).natDegree=ys.length-1 := readPadded_degree read
    have monic : (ofDense ys).Monic := by
      change ys[(ofDense ys).natDegree]?.getD 0=1
      rw [semDeg]
      exact last
    obtain ⟨fs,rootEq⟩ := PublicSquarefreeGcd.leading_one_words ys monic semDeg
    have fspos : fs≠[] := by
      change 1<ys.length at pos
      intro E
      rw [rootEq,E] at pos
      exact (Nat.lt_irrefl 1) pos
    let r : Row := ⟨l.frame n p i [],orig.master,orig.input,⟨[],paddedCoefficients (fs++[1])⟩,orig.fixed⟩
    let rowsT := guardT+(1+PublicHigherDerivativeRows.stageBudget n L ys.tail.length
      (paddedCoefficients (PublicHigherDerivativeRows.coefficients 1 ys.tail)).length)
    let atRows : PureRootRowsState C k := .prior restart
    have rEq : ({orig with frame := l.frame n p i [], output := ⟨[],paddedCoefficients ys⟩} : Row)=r := by
      rw [rootEq]
    have rowsRun : ChargedSegment (serialPureRootRowsTick live) atRows
        (.rows whead orig.output live.cap live.bank d w z
          (.regular {orig with frame := l.frame n p i [], output := ⟨[],paddedCoefficients ys⟩}
            ⟨[],paddedCoefficients (PublicHigherDerivativeRows.coefficients 1 ys.tail)⟩)) events rowsT := J
    have rowsRun' : let ds := PublicHigherDerivativeRows.coefficients 1 (fs++[1]).tail
        ChargedSegment (serialPureRootRowsTick live) atRows
          (.rows whead orig.output live.cap live.bank d w z
            (.regular r ⟨[],paddedCoefficients ds⟩)) events rowsT := by
      rw [rEq,rootEq] at rowsRun
      exact rowsRun
    have nz' : (ofDense (fs++[1])).derivative≠0 := by
      change (ofDense ys).derivative≠0 at nz
      rwa [rootEq] at nz
    have degree' : (ofDense (fs++[1])).derivative.natDegree=0 := by
      change (ofDense ys).derivative.natDegree=0 at degree
      rwa [rootEq] at degree
    obtain ⟨c,j,hc,_,parsed,run⟩ := pure_once_finish_singleton live atRows whead orig.output
      live.cap live.bank d w z r fs fspos rfl nz' degree' tag' events rowsT rowsRun'
    have hPow : ofDense (normalizedCoeffs pre lead)=ofDense (fs++[1])^p :=
      pow.trans (congrArg (fun ws => ofDense ws^p) rootEq)
    refine ⟨e,orig,events,xs,widthBits,z,l,i,fs,c,j,O,tag',hBank,rootEq,fspos,hc,hPow,
      PublicNonmonicNormalizedLower.liveModulus l n p i [],rfl,parsed,?_⟩
    rw [← rootEq] at run
    exact run

/-- The nonloaned row fields stay parked while the block writer owns
the root, modulus, guide and the original three workspace lanes. -/
structure PureOnceBlockRowHold where
  roles : TapeRoles
  tapes : ThreeTapes
  multiplier : WordHead
  here : List Cell
  master : WordHead
  input : PackedHead
  fixed : PublicHigherNormalizeRows.Fixed

private def pureOnceBlockHold (r : Row) : PureOnceBlockRowHold :=
  ⟨r.frame.roles,r.frame.tapes,r.frame.multiplier,r.frame.here,r.master,r.input,r.fixed⟩

inductive PureOnceBlockState (C k : ℕ) where
  | prior (s : PureRootShapeState C k)
  | block (wire : WordHead) (old : PackedHead) (cap : WordHead)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
      (derivative : PackedHead) (row : PureOnceBlockRowHold)
      (s : PublicSquarefreeBlockCodec.MountedPrimeBlock.State)

private def pureOnceBlockInlet : PureRootShapeState C k → Option (PureOnceBlockState C k)
  | .inspect wire old cap bank d w z r ⟨.done .singleton,x⟩ =>
    some (.block wire old cap d w z x (pureOnceBlockHold r)
      (.start r.output r.frame.modulus r.frame.left bank))
  | _ => none

/-- Only the completed singleton releases its loans. In particular
the second-pure stop of the exact-one shape driver remains parked. -/
def serialPureOnceBlockTick (live : Lanes) : PureOnceBlockState C k → PureOnceBlockState C k × List Bool
  | .prior s =>
    match pureOnceBlockInlet s with
    | some q => (q,[])
    | none => let q := serialPureOnceShapeTick live s; (.prior q.1,q.2)
  | .block wire old cap d w z x r s =>
    let q := PublicSquarefreeBlockCodec.MountedPrimeBlock.tick s
    (.block wire old cap d w z x r q.1,q.2)

theorem pure_once_block_second_park (live : Lanes) (wire : WordHead) (old : PackedHead)
    (cap : WordHead) (bank : PublicRemainderSecond.Workspace) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : Row) (next : PackedHead) :
    let s : PureOnceBlockState C k := .prior (.prior (.prior (.rows wire old cap bank d w z (.pure r next))))
    serialPureOnceBlockTick live s=(s,[]) := rfl

private theorem pure_once_block_admit (live : Lanes) {s : PureRootShapeState C k}
    (wire : WordHead) (old : PackedHead) (cap : WordHead) (bank : PublicRemainderSecond.Workspace)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (r : Row) (x : PackedHead)
    {events : List Bool} {t : ℕ}
    (H : ChargedSegment (serialPureOnceShapeTick live) s
      (.inspect wire old cap bank d w z r ⟨.done .singleton,x⟩) events t) :
    ChargedSegment (serialPureOnceBlockTick live) (.prior s)
      (.block wire old cap d w z x (pureOnceBlockHold r)
        (.start r.output r.frame.modulus r.frame.left bank)) events (t+1) := by
  obtain ⟨i,hi,E⟩ := H
  let test (q : PureRootShapeState C k) := (pureOnceBlockInlet q).isSome
  let next (q : PureRootShapeState C k) := (pureOnceBlockInlet q).getD (.prior q)
  have go (q : PureRootShapeState C k) (B : test q=false) :
      serialPureOnceBlockTick live (.prior q)=
        (.prior (serialPureOnceShapeTick live q).1,(serialPureOnceShapeTick live q).2) := by
    cases D : pureOnceBlockInlet q with
    | none => simp [serialPureOnceBlockTick,D]
    | some _ => simp [test,D] at B
  have stop (q : PureRootShapeState C k) (B : test q=true) :
      serialPureOnceBlockTick live (.prior q)=(next q,[]) := by
    cases D : pureOnceBlockInlet q with
    | none => simp [test,D] at B
    | some _ => simp [serialPureOnceBlockTick,next,D]
  have idle (q : PureRootShapeState C k) (B : test q=true) :
      serialPureOnceShapeTick live q=(q,[]) := by
    cases q with
    | prior _ | trim _ _ _ _ _ _ _ _ => simp [test,pureOnceBlockInlet] at B
    | inspect _ _ _ _ _ _ _ _ scan =>
      rcases scan with ⟨m,_⟩
      cases m with
      | done _ => rfl
      | first _ | ahead | back _ => simp [test,pureOnceBlockInlet] at B
  obtain ⟨j,hj,J⟩ := PublicSquarefreeLayerFrame.relayCharged (step := serialPureOnceBlockTick live)
    (serialPureOnceShapeTick live) test PureOnceBlockState.prior next go stop idle i s _ events E rfl
  exact ⟨j,hj.trans (Nat.add_le_add_right hi 1),J⟩

private theorem pure_once_block_execute (live : Lanes) (wire : WordHead) (old : PackedHead)
    (cap : WordHead) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (x : PackedHead) (r : PureOnceBlockRowHold) (s : PublicSquarefreeBlockCodec.MountedPrimeBlock.State)
    (t : ℕ) :
    execute (serialPureOnceBlockTick (C := C) live) t (.block wire old cap d w z x r s) =
      let q := execute PublicSquarefreeBlockCodec.MountedPrimeBlock.tick t s
      (.block wire old cap d w z x r q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialPureOnceBlockTick,ih]

open PublicSquarefreeBlockCodec (words rowCount) in
/-- The writer's charge after the one ingress switch. The tag is the
original mounted prime, not a supplied tag tape. -/
def pureOnceBlockCost {p : ℕ} (cs : List (ZMod p)) : ℕ :=
  let ws := words cs
  PublicSquarefreeBlockCodec.MountedPrimeBlock.tagCost p+
    (PublicSquarefreeBlockCodec.Counter.cost (ws.map (·++[false]))+1)+
    PublicSquarefreeBlockCodec.Writer.widthCost (rowCount ws) ws

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense factorFrame) in
/-- A raw pure input whose first coefficient-stride root has a nonzero
constant derivative emits one canonical packed block with multiplicity
the mounted prime. The original wire, old normalized input and cap
stay parked. The block is at its right fence, not rewound. -/
theorem serial_raw_first_pure_singleton_block {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead≠0)
    (originalZero : (ofDense (normalizedCoeffs pre lead)).derivative=0)
    (nz : let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
      (ofDense ys).derivative≠0)
    (degree : let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
      (ofDense ys).derivative.natDegree=0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let whead : WordHead := ⟨[],wire ps raw⟩
    let source := serialShapeStart (C := C) (wire ps raw) a b work
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let vals := (normalizedCoeffs pre lead).map ZMod.val
    let ys := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
    let L := (PublicHigherStride.stridePacket pre lead).length
    ∃ (e : List Bool) (orig : Row) (events xs widthBits : List Bool) (z : WiredSchoolbookState k (Fin 6))
      (l : ConductorLiveAccumulation.Layout) (i : ℕ) (fs : List (ZMod p)) (c : ZMod p) (j : ℕ),
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] widthBits
      let cs := fs++[1]
      let r : Row := ⟨l.frame n p i [],orig.master,orig.input,⟨[],paddedCoefficients cs⟩,orig.fixed⟩
      let ds := PublicHigherDerivativeRows.coefficients 1 ys.tail
      let pureT := launchBudget ps raw+1+(routeBudget pre lead e C xs widthBits+1+scanBudget n orig vals+
        PublicHigherDerivativeStrideJoin.strideBudget true true n p orig vals+3)
      let guardT := pureT+1+(PublicHigherDerivativeGuard.guardCost n L ys.length+1)
      let rowsT := guardT+(1+PublicHigherDerivativeRows.stageBudget n L ys.tail.length
        (paddedCoefficients ds).length)
      let shapeT := rowsT+(PublicHigherDerivativeTrim.extraBudget p (paddedCoefficients ds).length 0 j+
        PublicEuclidRotation.shapeCost n)
      Origin pre lead e orig ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      ys=cs ∧ fs≠[] ∧ c≠0 ∧ ofDense (normalizedCoeffs pre lead)=(ofDense cs)^p ∧
      readPadded (paddedCoefficients [c])=some (0,(ofDense cs).derivative) ∧
      ChargedSegment (serialPureOnceBlockTick live) (.prior (.prior (.prior (.prior (.prior source)))))
        (.block whead orig.output live.cap d w z ⟨[],paddedCoefficients [c]⟩ (pureOnceBlockHold r)
          (.write (decide (p=2)) ⟨[],canonicalBits n p⟩ [.start]
            ⟨.done,r.output,live.bank.divisor,live.bank.coefficient,
              ⟨(factorFrame (ofDense cs,p)).reverse,[]⟩⟩)) events
        (shapeT+1+pureOnceBlockCost cs) := by
  intro raw ps whead source n vals ys L
  obtain ⟨e,orig,events,xs,widthBits,z,l,i,fs,c,j,O,T,virgin,rootEq,nonempty,hc,pow,mu,guide,derivative,H⟩ :=
    serial_raw_first_pure_singleton (C := C) live hC pre lead h hl originalZero nz degree a b work X Y B hWork hBank
  dsimp only at O T virgin rootEq nonempty hc pow mu guide derivative H
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] widthBits
  let cs := fs++[1]
  let r : Row := ⟨l.frame n p i [],orig.master,orig.input,⟨[],paddedCoefficients cs⟩,orig.fixed⟩
  let x : PackedHead := ⟨[],paddedCoefficients [c]⟩
  have enter := pure_once_block_admit live whead orig.output live.cap live.bank d w z r x H
  have can : CanonicalDense cs :=
    PublicHigherDerivativeTrim.canonical_kept fs 1 one_ne_zero
  have run := PublicSquarefreeBlockCodec.MountedPrimeBlock.mounted cs can live.bank.divisor []
  have bankEq : (⟨⟨[],[]⟩,live.bank.divisor,⟨[],[]⟩⟩ : PublicRemainderSecond.Workspace)=live.bank := by
    rw [virgin]
    rfl
  have countEq : (⟨[],[]⟩ : WordHead)=live.bank.coefficient := by rw [virgin]; rfl
  simp only [List.append_nil] at run
  rw [bankEq,countEq] at run
  have src : PublicQuotientComplete.bank cs=r.output := rfl
  rw [src,← mu,← guide] at run
  obtain ⟨m,hm,M⟩ := run
  have write : ChargedSegment (serialPureOnceBlockTick (C := C) live)
      (.block whead orig.output live.cap d w z x (pureOnceBlockHold r)
        (.start r.output r.frame.modulus r.frame.left live.bank))
      (.block whead orig.output live.cap d w z x (pureOnceBlockHold r)
        (.write (decide (p=2)) r.frame.modulus r.frame.left
          ⟨.done,r.output,live.bank.divisor,live.bank.coefficient,
            ⟨(factorFrame (ofDense cs,p)).reverse,[]⟩⟩)) []
      (pureOnceBlockCost cs) :=
    ⟨m,hm,by rw [pure_once_block_execute,M]⟩
  have mu' : r.frame.modulus=⟨[],canonicalBits n p⟩ := mu
  have guide' : r.frame.left=[.start] := guide
  refine ⟨e,orig,events,xs,widthBits,z,l,i,fs,c,j,O,T,rootEq,nonempty,hc,pow,derivative,?_⟩
  simpa only [List.append_nil,mu',guide'] using enter.join write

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

/-- The first classified remainder enters the existing physical Euclidean
chain. The serial wire and measured cutoff state are parked throughout. -/
inductive GcdState (C k : ℕ) where
  | prior (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
  | chain (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicEuclidChain.State)

private def gcdInlet : HigherState (PublicHigherDerivativeShapeJoin.State C k) k →
    Option (GcdState C k)
  | .running wire (.shape flag (.cross (.ready r g x b) bank) d w z) =>
    some (.chain wire flag d w z
      (.remainder (.upstream (.finishing (PublicRemainderSettle.admit r g x b) bank))))
  | _ => none

def serialGcdTick (live : Lanes) : GcdState C k → GcdState C k × List Bool
  | .prior s =>
    match gcdInlet s with
    | some q => (q,[])
    | none => let q := serialShapeTick live s; (.prior q.1,q.2)
  | .chain wire flag d w z s =>
    let q := PublicEuclidChain.tick s
    (.chain wire flag d w z q.1,q.2)

private theorem gcd_inlet_idle (live : Lanes)
    (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (h : (gcdInlet s).isSome = true) : serialShapeTick live s = (s,[]) := by
  cases s with
  | prior _ _ _ _ => simp [gcdInlet] at h
  | running wire sh =>
    cases sh with
    | prior _ _ => simp [gcdInlet] at h
    | pure _ _ _ _ _ _ _ => simp [gcdInlet] at h
    | shape flag derivative d w z =>
      cases derivative <;> simp [gcdInlet] at h
      case cross q bank => cases q <;> first | rfl | simp at h

private theorem gcd_prefix (live : Lanes)
    {s q : HigherState (PublicHigherDerivativeShapeJoin.State C k) k} {out : List Bool} {t : ℕ}
    (H : ChargedSegment (serialShapeTick live) s q out t) :
    ChargedSegment (serialGcdTick live) (.prior s) (.prior q) out t := by
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (gcdInlet s).isSome) (serialShapeTick live) (serialGcdTick live)
    GcdState.prior (gcd_inlet_idle live) (fun s h => by
      cases D : gcdInlet s with
      | none => simp [serialGcdTick,D]
      | some q => simp [D] at h) i s q out E
  exact ⟨j,hj.trans hi,J⟩

private theorem on_chain (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (s : PublicEuclidChain.State) (t : ℕ) :
    execute (serialGcdTick (C := C) live) t (.chain wire flag d w z s) =
      let q := execute PublicEuclidChain.tick t s
      (.chain wire flag d w z q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialGcdTick,ih]

open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (Ports bank bankRow)
open PublicQuotientRaw (decisionBound rotationBound)

private theorem serial_chain_lift (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    {s q : PublicEuclidChain.State} {out : List Bool} {t : ℕ}
    (H : ChargedSegment PublicEuclidChain.tick s q out t) :
    ChargedSegment (serialGcdTick (C := C) live) (.chain wire flag d w z s)
      (.chain wire flag d w z q) out t := by
  obtain ⟨i,hi,E⟩ := H
  exact ⟨i,hi,by rw [on_chain,E]⟩

/-- After the reached first cross, finish the real Euclidean chain in
place. The classifier is run once on the current remainder and the
authentic old divisor. Its zero case retains that divisor, and the
two nonzero cases reuse the same bounded continuation as raw inputs.
The bound here charges this suffix, not the whole squarefree driver. -/
theorem serial_positive_gcd {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (l : Layout) (i : ℕ)
    (gs cs : List (ZMod p)) (b : ZMod p) (hg : gs ≠ []) (hb : b ≠ 0) (ne : cs ≠ [])
    (hist : List Bool) (spent : O.fixed.spentExponent = ⟨hist,[]⟩)
    (N : ℕ) (gSpan : (gs++[b]).length ≤ N) (cSpan : cs.length ≤ N)
    (blank : live.bank = PublicRemainderSecond.blank) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialShapeTick live) s
      (.running wire (.shape flag (.cross (.ready (bankRow (p := p) O l i)
        (bank (gs++[b])) (bank cs) ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩)
        live.bank) d w z)) out t) :
    let T := normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))
    ∃ (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]),
      ChargedSegment (serialGcdTick live) (.prior s) (.chain wire flag d w z (.done stop)) out
        (t+1+(decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))) ∧
      PublicEuclidChain.Physical O.word O.fixed O.original O.normalized stop P ∧ normalize P = T := by
  let r := bankRow (p := p) O l i
  let g := bank (gs++[b])
  let x := bank cs
  let bh : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
  let q : PublicRemainderCancel.Call := .ready r g x bh
  let a := PublicRemainderSettle.State.finishing (PublicRemainderSettle.admit r g x bh)
    PublicRemainderSecond.blank
  let T := normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))
  let lim := decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N)
  have front : ChargedSegment (serialGcdTick live) (.prior s)
      (.chain wire flag d w z (.remainder (.upstream a))) out (t+1) := by
    have I : ChargedSegment (serialGcdTick (C := C) live)
        (.prior (.running wire (.shape flag (.cross q live.bank) d w z)))
        (.chain wire flag d w z (.remainder (.upstream a))) [] 1 :=
      ⟨1,by decide,by simp [execute,serialGcdTick,gcdInlet,q,a,blank]⟩
    simpa only [List.append_nil] using (gcd_prefix live H).join I
  suffices B : PublicQuotientRaw.BoundedPhysicalRun lim O T (.remainder (.upstream a)) [] by
    obtain ⟨stop,P,J,phys,gcd⟩ := B
    refine ⟨stop,P,?_,phys,gcd⟩
    simpa only [List.append_nil] using front.join (serial_chain_lift live wire flag d w z J)
  have Q : ChargedSegment PublicRemainderCancel.callTick q q [] 0 := ⟨0,by decide,rfl⟩
  have canon := PublicHigherDerivativeTrim.canonical_kept gs b hb
  have M := PublicNonmonicNormalizedLower.liveModulus l (PublicQuotientRaw.width p) p i []
  rcases PublicRemainderDecision.finish_classification q r bh cs (gs++[b]) ne canon [] 0 M Q with
    ⟨zero,J⟩ | ⟨_,pre,c,j,hc,rows,J,_⟩
  · rw [Nat.zero_add] at J
    have S := PublicRemainderSettle.throughAdmission r g x bh PublicRemainderSecond.blank _ _ _ J rfl
    let done := PublicRemainderCycle.State.done (.zero r g ⟨[],[]⟩ bh PublicRemainderSecond.blank)
    have A := PublicRemainderCycle.throughUpstream a _ done [] _ S rfl
    have U := PublicEuclidChain.throughRemainder _ _ (.done
      (PublicQuotientRaw.divisorStop O l i gs b)) [] _ A rfl
    have Z : normalize (ofDense (gs++[b])) = T := by
      simp only [T,zero,EuclideanDomain.gcd_zero_right]
    have K : PublicQuotientRaw.BoundedPhysicalRun
        (PublicRemainderDecision.zeroCostTotal p cs.length+1+1) O T (.remainder (.upstream a)) [] :=
      ⟨_,_,U,.divisor l i gs b hg hb,Z⟩
    have W : PublicRemainderDecision.zeroCostTotal p cs.length ≤ decisionBound p N :=
      PublicRemainderFinite.zero_cost_le_span p _ _ _ cSpan
    exact K.weaken (by dsimp only [lim]; omega)
  · rw [Nat.zero_add] at J
    have n : cs.length = (pre++[c]).length+j := by
      rw [rows,List.length_append,List.length_replicate]
    have size : (pre++[c]).length ≤ N := by omega
    have size' : pre.length ≤ N := by simp at size; omega
    have pack (xs : List (ZMod p)) (h : xs.length ≤ N) :
        (paddedCoefficients xs).length ≤ N*(PublicQuotientRaw.width p+1) := by
      rw [PublicRemainderFinite.paddedSpan]
      exact Nat.mul_le_mul_right _ h
    have cost := PublicRemainderFinite.finish_cost_le_span p _ _ _ _ _ N _
      cSpan (pack pre size') (show j≤N by omega) (pack (pre++[c]) size) (pack (gs++[b]) gSpan)
    have P : ofDense cs = ofDense (pre++[c]) := by
      rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
    rw [P] at J
    have S := PublicRemainderSettle.throughAdmission r g x bh PublicRemainderSecond.blank _ _ _ J rfl
    have Z : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense (pre++[c]))) = T := by
      rw [← P]
    have K := PublicQuotientRaw.continue_classified_bounded O l i gs pre b c hg hb hc
      S hist spent T Z N gSpan size
    exact K.weaken (Nat.add_le_add_right (Nat.add_le_add_right cost 2) _)

/-- The extra packed head is reserved from the original serial inlet.
It is passed to the quotient controller once, never manufactured by
copying or discarding a head at the Euclidean stop. -/
inductive SquarefreeState (C k : ℕ) where
  | prior (s : GcdState C k) (q : PackedHead)
  | quotient (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicQuotientLoop.State)

private def quotientInlet (q : PackedHead) : GcdState C k → Option (SquarefreeState C k)
  | .chain wire flag d w z (.done stop) => some (.quotient wire flag d w z
      (.run (.first (.prior (.prior (PublicEuclidMonic.admit stop)) q))))
  | .prior (.running wire (.shape flag (.unit (.ready v)) d w z)) =>
    some (.quotient wire flag d w z (.run (.first (.prior (PublicSquarefreeDivision.admit v) q))))
  | _ => none

def serialSquarefreeTick (live : Lanes) : SquarefreeState C k → SquarefreeState C k × List Bool
  | .prior s q =>
    match quotientInlet q s with
    | some v => (v,[])
    | none => let v := serialGcdTick live s; (.prior v.1 q,v.2)
  | .quotient wire flag d w z s =>
    let v := PublicQuotientLoop.tick s
    (.quotient wire flag d w z v.1,v.2)

private theorem ready_quotient (live : Lanes) (q : PackedHead) (s : GcdState C k)
    (H : (quotientInlet q s).isSome = true) : serialGcdTick live s = (s,[]) := by
  cases s with
  | prior s =>
    cases s with
    | prior _ _ _ _ => simp [quotientInlet] at H
    | running wire sh =>
      cases sh with
      | prior _ _ => simp [quotientInlet] at H
      | pure _ _ _ _ _ _ _ => simp [quotientInlet] at H
      | shape flag q d w z =>
        cases q <;> simp [quotientInlet] at H
        case unit m => cases m <;> first | rfl | simp at H
  | chain wire flag d w z state => cases state <;> first | rfl | simp [quotientInlet] at H

private theorem squarefree_prefix (live : Lanes) {s v : GcdState C k} {out : List Bool} {t : ℕ}
    (H : ChargedSegment (serialGcdTick live) s v out t) :
    ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩) (.prior v ⟨[],[]⟩) out t := by
  let q : PackedHead := ⟨[],[]⟩
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (quotientInlet q s).isSome) (serialGcdTick live) (serialSquarefreeTick live)
    (fun s => SquarefreeState.prior s q) (ready_quotient live q) (fun s hs => by
      cases D : quotientInlet q s with
      | none => simp [serialSquarefreeTick,D]
      | some z => simp [D] at hs) i s v out E
  exact ⟨j,hj.trans hi,J⟩

private theorem from_gcd_inlet (live : Lanes) {s v : GcdState C k} {u : SquarefreeState C k}
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialGcdTick live) s v out t)
    (Q : quotientInlet ⟨[],[]⟩ v = some u) :
    ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩) u out (t+1) := by
  let q : PackedHead := ⟨[],[]⟩
  have P := squarefree_prefix live H
  have A : ChargedSegment (serialSquarefreeTick live) (.prior v q) u [] 1 :=
    ⟨1,by decide,by simp [execute,serialSquarefreeTick,q,Q]⟩
  simpa only [List.append_nil] using P.join A

private theorem from_gcd_stop (live : Lanes) {s : GcdState C k}
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (stop : PublicEuclidChain.Stop)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialGcdTick live) s (.chain wire flag d w z (.done stop)) out t) :
    ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩)
      (.quotient wire flag d w z (PublicQuotientFresh.fresh (.prior (PublicEuclidMonic.admit stop))))
      out (t+1) :=
  from_gcd_inlet live out t H rfl

private theorem on_quotient (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (s : PublicQuotientLoop.State) (t : ℕ) :
    execute (serialSquarefreeTick (C := C) live) t (.quotient wire flag d w z s) =
      let q := execute PublicQuotientLoop.tick t s
      (.quotient wire flag d w z q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialSquarefreeTick,ih]

open PublicQuotientComplete (Terminal saved oneWord)
open PrimeFieldFactorization.PublicFactorOutputCodec (natFrame)

private theorem splice_quotient (live : Lanes) {s : GcdState C k}
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (stop : PublicEuclidChain.Stop)
    (out ev : List Bool) (t cap : ℕ) (u : PublicQuotientLoop.State)
    (H : ChargedSegment (serialGcdTick live) s (.chain wire flag d w z (.done stop)) out t)
    (J : ChargedSegment PublicQuotientLoop.tick
      (PublicQuotientFresh.fresh (.prior (PublicEuclidMonic.admit stop))) u ev cap) :
    ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩)
      (.quotient wire flag d w z u) (out++ev) (t+1+cap) := by
  obtain ⟨j,hj,E⟩ := J
  exact (from_gcd_stop live wire flag d w z stop out t H).join
    ⟨j,hj,by rw [on_quotient,E]⟩

/-- Consume the idle initial singleton's actual monic result. The original
quotient head remains parked and the monic-unit write is not replayed. -/
theorem serial_singleton_from_shape {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (l : Layout) (i : ℕ)
    (fs : List (ZMod p)) (oldG : List PackedCell) (a : ZMod p)
    (hout : O.normalized=bank (fs++[1])) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialShapeTick live) s
      (.running wire (.shape flag (.unit (.ready ⟨bankRow (p := p) O l i,⟨[],oldG⟩,
        bank [a],live.cap,⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩)) d w z)) out t) :
    ChargedSegment (serialSquarefreeTick live) (.prior (.prior s) ⟨[],[]⟩)
      (.quotient wire flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs live.cap) ⟨[],[]⟩)))
      out (t+1+PublicQuotientUnit.normalizedUnitCost p (paddedCoefficients (fs++[1])).length oldG.length+1) := by
  let owned : PublicEuclidMonic.Returned :=
    ⟨bankRow (p := p) O l i,⟨[],oldG⟩,bank [a],live.cap,⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩
  let u := PublicQuotientFresh.fresh (PublicSquarefreeDivision.admit owned)
  let v : GcdState C k := .prior (.running wire (.shape flag (.unit (.ready owned)) d w z))
  have before : ChargedSegment (serialGcdTick live) (.prior s) v out t := gcd_prefix live H
  have P : ChargedSegment (serialSquarefreeTick live) (.prior (.prior s) ⟨[],[]⟩)
      (.quotient wire flag d w z u) out (t+1) := from_gcd_inlet live out t before rfl
  have S := PublicQuotientUnit.from_normalized_unit_bounded O l i fs oldG live.cap a hout
  obtain ⟨j,hj,J⟩ := S
  change execute PublicQuotientLoop.tick j u=(PublicQuotientUnit.unitInlet O l i fs live.cap,[]) at J
  have A : ChargedSegment (serialSquarefreeTick live) (.quotient wire flag d w z u)
      (.quotient wire flag d w z (PublicQuotientUnit.unitInlet O l i fs live.cap)) []
      (PublicQuotientUnit.normalizedUnitCost p (paddedCoefficients (fs++[1])).length oldG.length) :=
    ⟨j,hj,by rw [on_quotient (C := C) live wire flag d w z u j,J]⟩
  have E : ChargedSegment (serialSquarefreeTick (C := C) live)
      (.quotient wire flag d w z (PublicQuotientUnit.unitInlet O l i fs live.cap))
      (.quotient wire flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs live.cap) ⟨[],[]⟩))) [] 1 :=
    ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using (P.join A).join E

/-- Consume the literal bounded Euclidean stop without replaying it.
The two output tags are physically distinct: recorded quotient for
a nonunit gcd, or an alias of the original normalized input for a
unit gcd. Both preserve the original wire and measured branch. -/
theorem serial_squarefree_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : GcdState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (stop : PublicEuclidChain.Stop)
    (O : Ports) (fs : List (ZMod p)) (P : (ZMod p)[X]) (e : List Bool)
    (hout : O.normalized = bank (fs++[1]))
    (auth : O.fixed.spentExponent = ⟨e.reverse,[]⟩)
    (power : ResultReissue.exponentFold e 0 = p-2)
    (phys : PublicEuclidChain.Physical O.word O.fixed O.original O.normalized stop P)
    (gcd : normalize P = normalize (EuclideanDomain.gcd (ofDense (fs++[1]))
      (ofDense (fs++[1])).derivative))
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialGcdTick live) s (.chain wire flag d w z (.done stop)) out t) :
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    (∃ (gs cs : List (ZMod p)) (q : Terminal p) (ev : List Bool),
      ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩)
        (.quotient wire flag d w z (.emit (.ready (saved O gs q) (bank cs)))) (out++ev)
        (t+1+PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
      (saved O gs q).row.output = bank (fs++[1]) ∧ CanonicalDense cs ∧ gs≠[] ∧
      ofDense (gs++[1]) = init.c ∧ ofDense cs = init.w) ∨
    (∃ (l : Layout) (i : ℕ) (b : WordHead),
      let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
      ChargedSegment (serialSquarefreeTick live) (.prior s ⟨[],[]⟩)
        (.quotient wire flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)))
        out (t+1+PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1) ∧
      init.c = 1 ∧ init.w = F) := by
  dsimp only
  cases phys with
  | divisor l i oldGs b hgs hb =>
    let G := ofDense ((oldGs.map (· * b⁻¹))++[1])
    have A : G = normalize (ofDense (oldGs++[b])) := by
      simpa only [G,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
        PublicEuclidMonic.normalized_dense oldGs b hb
    have B := PublicSquarefreeDivision.initializer_inputs (ofDense (fs++[1])) G
      (PublicSquarefreeDivision.monic_dense fs) (A.trans gcd)
    have dvd : G ∣ ofDense (fs++[1]) :=
      (modByMonic_eq_zero_iff_dvd (PublicSquarefreeDivision.monic_dense _)).mp B.2.2.1
    obtain ⟨ev,q,cs,j,hj,J,K,_,value,_,_⟩ :=
      PublicQuotientFresh.from_euclid_divisor_bounded O l i fs oldGs b hgs hb e auth power hout dvd
    have S := splice_quotient live wire flag d w z _ out ev t
      (PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (oldGs.length+1) e) _ H ⟨j,hj,J⟩
    refine Or.inl ⟨_,cs,q,ev,?_,hout,K,by simpa using hgs,B.1.symm,value.trans B.2.1.symm⟩
    simpa only [List.length_map] using S
  | unit l i oldG b a ha =>
    have A : (1 : (ZMod p)[X]) = normalize (EuclideanDomain.gcd
        (ofDense (fs++[1])) (ofDense (fs++[1])).derivative) :=
      (normalize_eq_one.mpr ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C)).symm.trans gcd
    have B := PublicSquarefreeDivision.initializer_inputs (ofDense (fs++[1])) 1
      (PublicSquarefreeDivision.monic_dense fs) A
    have E := PublicQuotientUnit.from_owned_unit_bounded O l i fs oldG b a hout
    have Q : ChargedSegment PublicQuotientLoop.tick (PublicQuotientUnit.unitInlet O l i fs b)
        (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)) [] 1 :=
      ⟨1,by decide,rfl⟩
    have S := splice_quotient live wire flag d w z _ out [] t _ _ H (E.join Q)
    refine Or.inr ⟨l,i,b,?_,B.1,B.2.1.trans (divByMonic_one _)⟩
    simpa only [List.append_nil,Nat.add_assoc] using S

open PublicQuotientTerminal (Saved)
open PublicSquarefreeLayerFrame (Keep tagLaunch nextTag frameBudget frameBudgetMode)
open PublicSquarefreeBlockCodec (words)
open PublicSquarefreeDisposition (tagCost)
open PrimeFieldFactorization.PublicFactorOutputCodec (factorFrame readFactors readFactors_frames)

private def unitKeep (out : Saved) (added : PackedHead) : Keep :=
  ⟨out.row,out.g,out.b,added,out.work.divisor⟩

/-- Only the current low bit of the canonical prime ruler is inspected.
For prime input this is precisely the exceptional two-bit public width. -/
def squarefreeKeepPad (r : Row) : Bool :=
  r.frame.modulus.rest.head? == some false

theorem squarefreeKeepPad_bankRow {p : ℕ} [Fact p.Prime] (O : Ports) (l : Layout) (i : ℕ) :
    squarefreeKeepPad (bankRow (p := p) O l i)=decide (p=2) := by
  change (some (low p) == some false)=decide (p=2)
  obtain hp|hp := (Fact.out : p.Prime).eq_two_or_odd
  · subst p
    rfl
  · have ne : p ≠ 2 := by omega
    simp [low,hp,ne]

private theorem unit_keep_pad {p : ℕ} [Fact p.Prime] (O : Ports) (l : Layout) (i : ℕ)
    (fs : List (ZMod p)) (b : WordHead) :
    squarefreeKeepPad (PublicQuotientUnit.unitSaved O l i fs b).row=decide (p=2) :=
  squarefreeKeepPad_bankRow (p := p) O l i

theorem squarefree_output_width (p : ℕ) [Fact p.Prime] :
    PrimeFieldFactorization.PublicFactorOutputCodec.width p =
      rawWidth p + (decide (p=2) : Bool).toNat := by
  by_cases e : p=2
  · subst p
    decide
  · have H : 2<p := by have hp := (Fact.out : p.Prime).two_le; omega
    simp [e,PublicNonmonicLinearOutput.nonmonic_width H]

/-- The extra packed head is reserved from wire ingress; it is not
opened by the unit branch. The tag and frame writer use the actual
returned quotient and scratch heads. -/
inductive FirstBlockState (C k : ℕ) where
  | prior (s : SquarefreeState C k) (added : PackedHead)
  | unitBlock (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool) (s : PublicSquarefreeLayerFrame.State)

  | inner (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (s : PublicSquarefreeGcd.State)

private def firstBlockInlet (added : PackedHead) : SquarefreeState C k → Option (FirstBlockState C k)
  | .quotient wire flag d w z (.emit (.unit out q)) =>
    some (.unitBlock wire flag d w z (squarefreeKeepPad out.row)
      (tagLaunch true (unitKeep out added) out.x q out.work.target out.work.coefficient))
  | .quotient wire flag d w z (.emit (.ready out q)) =>
    if PublicSquarefreeGcd.preflight out q added then
      some (.inner wire flag d w z (PublicSquarefreeGcd.start out q added))
    else none
  | _ => none

def serialFirstBlockTick (live : Lanes) : FirstBlockState C k → FirstBlockState C k × List Bool
  | .prior s added =>
    match firstBlockInlet added s with
    | some v => (v,[])
    | none => let v := serialSquarefreeTick live s; (.prior v.1 added,v.2)
  | .unitBlock wire flag d w z keepPad s =>
    let v := PublicSquarefreeLayerFrame.tickMode keepPad s
    (.unitBlock wire flag d w z keepPad v.1,v.2)

  | .inner wire flag d w z s =>
    let v := PublicSquarefreeGcd.tick s
    (.inner wire flag d w z v.1,v.2)

private theorem ready_first_block (live : Lanes) (added : PackedHead) (s : SquarefreeState C k)
    (H : (firstBlockInlet added s).isSome = true) : serialSquarefreeTick live s = (s,[]) := by
  cases s with
  | prior _ _ => simp [firstBlockInlet] at H
  | quotient wire flag d w z state =>
    cases state with
    | run _ => simp [firstBlockInlet] at H
    | emit q => cases q <;> first | rfl | simp [firstBlockInlet] at H

private theorem first_block_prefix (live : Lanes) (added : PackedHead) {s v : SquarefreeState C k}
    {out : List Bool} {t : ℕ} (H : ChargedSegment (serialSquarefreeTick live) s v out t) :
    ChargedSegment (serialFirstBlockTick live) (.prior s added) (.prior v added) out t := by
  obtain ⟨i₀,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (firstBlockInlet added s).isSome) (serialSquarefreeTick live) (serialFirstBlockTick live)
    (fun s => FirstBlockState.prior s added) (ready_first_block live added)
    (fun s hs => by cases D : firstBlockInlet added s with
      | none => simp [serialFirstBlockTick,D]
      | some v => simp [D] at hs) i₀ s v out E
  exact ⟨j,hj.trans hi,J⟩

private theorem on_unit_block (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (keepPad : Bool) (s : PublicSquarefreeLayerFrame.State) (t : ℕ) :
    execute (serialFirstBlockTick (C := C) live) t (.unitBlock wire flag d w z keepPad s) =
      let q := execute (PublicSquarefreeLayerFrame.tickMode keepPad) t s
      (.unitBlock wire flag d w z keepPad q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialFirstBlockTick,ih]

set_option maxHeartbeats 650000 in
/-- From the reached unit alias, the carried normalized polynomial is
the sole squarefree block. The old normalized input stays parked; only
the copy already made by the initializer is read by the writer. -/
theorem serial_unit_first_block_exact {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : SquarefreeState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (l : Layout) (i : ℕ)
    (fs : List (ZMod p)) (positive : fs ≠ []) (b : WordHead)
    (added : PackedHead) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialSquarefreeTick live) s
      (.quotient wire flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)))
      out t) :
    let F := ofDense (fs++[1])
    let buf := factorFrame (F,1)
    let k := unitKeep (PublicQuotientUnit.unitSaved O l i fs b) added
    ChargedSegment (serialFirstBlockTick live) (.prior s added)
      (.unitBlock wire flag d w z (decide (p=2))
        (.ready ⟨k,bank (fs++[1]),nextTag true,⟨[],buf⟩,⟨[],[]⟩⟩)) out
      (t+1+(tagCost true+1+frameBudgetMode (decide (p=2)) (words (fs++[1])))) ∧
    0 < F.natDegree ∧ readFactors 1 buf = some ([(F,1)],[]) := by
  dsimp only
  let v : SquarefreeState C k := .quotient wire flag d w z
    (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩))
  let h := unitKeep (PublicQuotientUnit.unitSaved O l i fs b) added
  have P := first_block_prefix live added H
  have A : ChargedSegment (serialFirstBlockTick live) (.prior v added)
      (.unitBlock wire flag d w z (decide (p=2)) (tagLaunch true h (bank (fs++[1])) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩))
      [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,serialFirstBlockTick,firstBlockInlet,v,unit_keep_pad,h]
    rfl
  have can := PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero
  have W := PublicSquarefreeLayerFrame.one_from_tag_mode (decide (p=2)) (squarefree_output_width p) h (fs++[1]) can
  obtain ⟨m,hm,M⟩ := W
  have B : ChargedSegment (serialFirstBlockTick (C := C) live)
      (.unitBlock wire flag d w z (decide (p=2)) (tagLaunch true h (bank (fs++[1])) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩))
      (.unitBlock wire flag d w z (decide (p=2)) (.ready ⟨h,bank (fs++[1]),nextTag true,
        ⟨[],factorFrame (ofDense (fs++[1]),1)⟩,⟨[],[]⟩⟩)) []
      (tagCost true+1+frameBudgetMode (decide (p=2)) (words (fs++[1]))) := ⟨m,hm,by rw [on_unit_block,M]⟩
  refine ⟨?_,?_,?_⟩
  · simpa only [List.append_nil] using (P.join A).join B
  · rw [ofDense_degree _ can]
    simpa using List.length_pos_iff.mpr positive
  · simpa only [List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using readFactors_frames [(ofDense (fs++[1]),1)] (by simp) []

theorem serial_unit_first_block {p : ℕ} [Fact p.Prime] (pOdd : 2<p) (live : Lanes)
    (s : SquarefreeState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (l : Layout) (i : ℕ)
    (fs : List (ZMod p)) (positive : fs ≠ []) (b : WordHead)
    (added : PackedHead) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialSquarefreeTick live) s
      (.quotient wire flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)))
      out t) :
    let F := ofDense (fs++[1])
    let buf := factorFrame (F,1)
    let k := unitKeep (PublicQuotientUnit.unitSaved O l i fs b) added
    ChargedSegment (serialFirstBlockTick live) (.prior s added)
      (.unitBlock wire flag d w z false
        (.ready ⟨k,bank (fs++[1]),nextTag true,⟨[],buf⟩,⟨[],[]⟩⟩)) out
      (t+1+(tagCost true+1+frameBudget (words (fs++[1])))) ∧
    0 < F.natDegree ∧ readFactors 1 buf = some ([(F,1)],[]) := by
  have E := serial_unit_first_block_exact live s wire flag d w z O l i fs positive b added out t H
  simpa only [Nat.ne_of_gt pOdd,decide_false,PublicSquarefreeLayerFrame.frameBudgetMode_false] using E

private theorem on_inner (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (s : PublicSquarefreeGcd.State) (t : ℕ) :
    execute (serialFirstBlockTick (C := C) live) t (.inner wire flag d w z s) =
      let q := execute PublicSquarefreeGcd.tick t s
      (.inner wire flag d w z q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialFirstBlockTick,ih]

/-- Route the live nonunit initializer into its existing inner Euclid
launch. The authenticated pair is copied once by the original paid
controller; no input is remounted. Keep the actual ordered chain
receipt, before a polynomial-only result would hide it. -/
theorem serial_nonunit_inner_admit {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : SquarefreeState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (term : Terminal p)
    (ws gs : List (ZMod p)) (wpos : ws ≠ []) (gpos : gs ≠ [])
    (auth : PublicEuclidMonic.Spent p O.fixed) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialSquarefreeTick live) s
      (.quotient wire flag d w z (.emit (.ready (saved O gs term) (bank (ws++[1]))))) out t) :
    let start := PublicSquarefreeGcd.start (saved O gs term) (bank (ws++[1])) ⟨[],[]⟩
    ∃ a : PublicSquarefreeGcd.InnerAdmission p start (ofDense (ws++[1])) (ofDense (gs++[1])),
      a.ports=O ∧ a.ws=ws ∧ a.cs=gs ∧
      a.receipt.budget ≤ PublicEuclidChain.spanBudget p (max (ws.length+1) (gs.length+1)) ∧
      a.cost=PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (ws++[1])).length
        (paddedCoefficients (gs++[1])).length ∧
      ChargedSegment (serialFirstBlockTick live) (.prior s ⟨[],[]⟩)
        (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (ws++[1]),bank (gs++[1])⟩))
        (out++a.events) (t+1+a.cost) := by
  let added : PackedHead := ⟨[],[]⟩
  let v : SquarefreeState C k := .quotient wire flag d w z
    (.emit (.ready (saved O gs term) (bank (ws++[1]))))
  let start := PublicSquarefreeGcd.start (saved O gs term) (bank (ws++[1])) added
  obtain ⟨i,hi,E⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (firstBlockInlet added s).isSome) (serialSquarefreeTick live) (serialFirstBlockTick live)
    (fun s => FirstBlockState.prior s added) (ready_first_block live added)
    (fun s hs => by cases D : firstBlockInlet added s with
      | none => simp [serialFirstBlockTick,D]
      | some v => simp [D] at hs) i s v out E
  have P : ChargedSegment (serialFirstBlockTick live) (.prior s added) (.prior v added) out t :=
    ⟨j,hj.trans hi,J⟩
  have I : ChargedSegment (serialFirstBlockTick live) (.prior v added)
      (.inner wire flag d w z start) [] 1 := ⟨1,by decide,rfl⟩
  obtain ⟨a,hO,hws,hgs,ha⟩ := PublicSquarefreeGcd.mounted_admission_exact O ws gs term wpos gpos auth
  have S := a.launch
  rw [hws,hgs] at S
  obtain ⟨m,hm,M⟩ := S
  have Q : ChargedSegment (serialFirstBlockTick (C := C) live) (.inner wire flag d w z start)
      (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (ws++[1]),bank (gs++[1])⟩))
      a.events a.cost := ⟨m,hm,by rw [on_inner,M]⟩
  have cap := a.spanBound
  rw [hws,hgs] at cap
  exact ⟨a,hO,hws,hgs,cap,ha,by simpa only [List.append_nil] using (P.join I).join Q⟩

open PublicRemainderSettle (Wipe wipeCost)

/-- Keep the measured serial state while the genuine first filtration
uses the actual inner return. The two quotient runs and frame writer
have the existing first-layer transition function. -/
inductive FramedState (C k : ℕ) where
  | prior (s : FirstBlockState C k)
  | frame (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (fromUnit keepPad : Bool) (s : PublicSquarefreeLayerFrame.State)

  | unitWipe (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (r : PublicSquarefreeGcd.Result) (x : Wipe PackedCell)

private def unitFramePreflight (r : PublicSquarefreeGcd.Result) : Bool :=
  r.answer.x.past.isEmpty && !r.answer.x.rest.isEmpty &&
    r.restored.w.past.isEmpty && PublicSquarefreeGcd.virgin r.answer.workspace.divisor &&
    r.answer.workspace.coefficient.past.isEmpty && r.answer.workspace.coefficient.rest.isEmpty

private def unitInnerKeep (r : PublicSquarefreeGcd.Result) : PublicSquarefreeLayerFrame.Keep :=
  ⟨r.answer.row,r.answer.workspace.target,r.answer.b,r.restored.c,r.answer.g⟩

private def unitWiped (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

private def unitFrame (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (r : PublicSquarefreeGcd.Result) (x : Wipe PackedCell) :
    FramedState C k :=
  .frame wire flag d w z true (squarefreeKeepPad r.answer.row) (tagLaunch true (unitInnerKeep r) r.restored.w ⟨x.past,x.rest⟩
    r.answer.workspace.divisor r.answer.workspace.coefficient)

private def frameInlet : FirstBlockState C k → Option (FramedState C k)
  | .inner wire flag d w z (.ready r) =>
    if PublicSquarefreeFirstQuotients.preflight r then
      some (.frame wire flag d w z false (squarefreeKeepPad r.answer.row) (.prior (PublicSquarefreeFirstQuotients.start r)))
    else if unitFramePreflight r then
      some (.unitWipe wire flag d w z r ⟨.begin,r.answer.x.past,r.answer.x.rest⟩)
    else none
  | _ => none

def serialFramedTick (live : Lanes) : FramedState C k → FramedState C k × List Bool
  | .prior s =>
    match frameInlet s with
    | some v => (v,[])
    | none => let v := serialFirstBlockTick live s; (.prior v.1,v.2)
  | .frame wire flag d w z fromUnit keepPad s =>
    let v := PublicSquarefreeLayerFrame.tickMode keepPad s
    (.frame wire flag d w z fromUnit keepPad v.1,v.2)

  | .unitWipe wire flag d w z r x =>
    if unitWiped x then (unitFrame wire flag d w z r x,[])
    else let v := PublicRemainderSettle.wipeTick x; (.unitWipe wire flag d w z r v.1,v.2)

private theorem through_unit_wipe (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (r : PublicSquarefreeGcd.Result) (xs : List PackedCell) :
    ChargedSegment (serialFramedTick (C := C) live)
      (.unitWipe wire flag d w z r ⟨.begin,[],xs⟩)
      (unitFrame wire flag d w z r ⟨.done,[],[]⟩) [] (wipeCost xs.length+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick unitWiped
    (.unitWipe wire flag d w z r) (unitFrame wire flag d w z r) ?_ ?_ ?_
    _ _ _ [] (PublicRemainderSettle.wipe_exact xs) rfl
  · intro x h
    simp only [serialFramedTick,h,Bool.false_eq_true,ite_false]
  · intro x h
    simp only [serialFramedTick,h,ite_true]
  · rintro ⟨m,ps,rs⟩ h
    cases m <;> first | rfl | cases h

private theorem ready_frame (live : Lanes) (s : FirstBlockState C k)
    (H : (frameInlet s).isSome = true) : serialFirstBlockTick live s = (s,[]) := by
  cases s with
  | prior _ _ => simp [frameInlet] at H
  | unitBlock _ _ _ _ _ _ _ => simp [frameInlet] at H
  | inner wire flag d w z s => cases s <;> first | rfl | simp [frameInlet] at H

private theorem on_frame (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (s : PublicSquarefreeLayerFrame.State) (t : ℕ) {fromUnit keepPad : Bool} :
    execute (serialFramedTick (C := C) live) t (.frame wire flag d w z fromUnit keepPad s) =
      let q := execute (PublicSquarefreeLayerFrame.tickMode keepPad) t s
      (.frame wire flag d w z fromUnit keepPad q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialFramedTick,ih]

open PublicSquarefreeFirstQuotients (Outcome owned ownedCost)

/-- The first block for a nonunit inner gcd comes from the actual
bounded two-quotient return, not from replaying its final division.
The source and next-c heads in the output are the retained ones. -/
theorem serial_nonunit_first_layer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FirstBlockState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (ws cs : List (ZMod p))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let W := ofDense (ws++[1])
    let C₀ := ofDense (cs++[1])
    let Y := normalize (EuclideanDomain.gcd W C₀)
    let blocks := PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)
    ∃ (r : PublicSquarefreeFirstQuotients.Result) (v : PublicSquarefreeLayerFrame.Result)
      (ys zs : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      ChargedSegment (serialFramedTick live) (.prior s) (.frame wire flag d w z false (decide (p=2)) (.ready v)) (out++ev)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          (ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length+1+
            PublicSquarefreeLayerFrame.budgetMode (decide (p=2)) p zs)) ∧
      Outcome O Y W C₀ r ∧ v.keep.y=r.out.g ∧ v.keep.nextC=r.nextC ∧ v.keep.row.output=O.normalized ∧
      v.block=⟨[],blocks.flatMap factorFrame⟩ ∧
      
      (∀ tail, readFactors blocks.length (v.block.rest++tail)=some (blocks,tail)) ∧
      ∃ last : Terminal p,
        v.keep.row=bankRow (p := p) O last.layout last.pos ∧ v.keep.b=oneWord p ∧
        v.keep.y=bank (ys++[1]) ∧ v.keep.spare=⟨[],[]⟩ ∧ v.count=⟨[],[]⟩ ∧
        v.z=bank zs ∧ v.tags.rest=natFrame 2 := by
  dsimp only
  have noUnit : normalize (EuclideanDomain.gcd R G) ≠ 1 := same ▸ nonunit
  obtain ⟨l,i,ys,retired,b,e,inv,ev,ht,sz,hi,hy,Y,P⟩ :=
    PublicSquarefreeFirstQuotients.gcd_owned_metered O ws cs E auth noUnit
  have gp := Y.trans same
  have A : ofDense (ys++[1]) ∣ ofDense (ws++[1]) := by
    rw [gp,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have B : ofDense (ys++[1]) ∣ ofDense (cs++[1]) := by
    rw [gp,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  let r₀ := owned O l i ws cs ys retired b inv
  have pad : squarefreeKeepPad r₀.answer.row=decide (p=2) := squarefreeKeepPad_bankRow (p := p) O l i
  let k₀ := E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1
  obtain ⟨a,ha,pa⟩ := P
  have I : ChargedSegment (serialFirstBlockTick (C := C) live)
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      (.inner wire flag d w z (.ready r₀)) ev k₀ := ⟨a,ha,by rw [on_inner,pa]⟩
  let stop : FirstBlockState C k := .inner wire flag d w z (.ready r₀)
  obtain ⟨b₀,hb,E₀⟩ := H.join I
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (frameInlet s).isSome) (serialFirstBlockTick live) (serialFramedTick live)
    FramedState.prior (ready_frame live) (fun s hs => by cases D : frameInlet s with
      | none => simp [serialFramedTick,D]
      | some v => simp [D] at hs) b₀ s stop (out++ev) E₀
  have front : ChargedSegment (serialFramedTick live) (.prior s) (.prior stop) (out++ev) (t+k₀) :=
    ⟨j,hj.trans hb,J⟩
  have gate : ChargedSegment (serialFramedTick live) (.prior stop)
      (.frame wire flag d w z false (decide (p=2)) (.prior (PublicSquarefreeFirstQuotients.start r₀))) [] 1 := by
    refine ⟨1,by decide,?_⟩
    have pre : PublicSquarefreeFirstQuotients.preflight r₀=true :=
      PublicSquarefreeFirstQuotients.owned_preflight O l i ws cs ys retired b inv
    simp [execute,serialFramedTick,frameInlet,stop,pre,pad]
  obtain ⟨r,T,Hr,hBlank,hMonic,last,hs⟩ :=
    PublicSquarefreeFirstQuotients.both_from_owned_bounded O l i ws cs ys hy e.reverse ht retired b inv B A
  obtain ⟨zs,can,word,hz⟩ := Hr.z
  have clean : PublicSquarefreeLayerFrame.Clean r := ⟨Hr.remainderBlank,
    by rw [hBlank]; rfl,by rw [hBlank]; rfl⟩
  have fPre := clean.preflight (by rw [word]; rfl)
  have fMonic : (ofDense zs).Monic := hz.symm ▸ hMonic
  have A₀ := PublicSquarefreeLayerFrame.through_quotients_mode (decide (p=2)) _ r [] _ T fPre
  have B₀ := PublicSquarefreeLayerFrame.from_clean_return_mode (decide (p=2)) (squarefree_output_width p) r zs clean word can fMonic
  let v := PublicSquarefreeLayerFrame.serialized r (PublicSquarefreeDisposition.useFirst zs)
    ((PublicSquarefreeLayerFrame.semanticBlocks (ofDense zs)).flatMap factorFrame)
  obtain ⟨q,hq,Q⟩ := A₀.join B₀
  have tail : ChargedSegment (serialFramedTick (C := C) live)
      (.frame wire flag d w z false (decide (p=2)) (.prior (PublicSquarefreeFirstQuotients.start r₀)))
      (.frame wire flag d w z false (decide (p=2)) (.ready v)) []
      (ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length+1+
        PublicSquarefreeLayerFrame.budgetMode (decide (p=2)) p zs) := ⟨q,hq,by rw [on_frame (C := C) live wire flag d w z _ q,Q]; rfl⟩
  have hz' : ofDense zs = ofDense (ws++[1]) /ₘ
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) := hz.trans (by rw [gp])
  have read := PublicSquarefreeLayerFrame.read_next_layer r zs can fMonic
  rw [gp] at Hr
  refine ⟨r,v,ys,zs,retired,e,inv,ev,?_,Hr,rfl,rfl,Hr.parked.1,?_,?_,?_⟩
  · simpa only [k₀,List.append_nil] using (front.join gate).join tail
  · dsimp [v,PublicSquarefreeLayerFrame.serialized]; rw [hz']
  · intro l
    have H := (read l).2
    change readFactors (PublicSquarefreeLayerFrame.semanticBlocks (ofDense zs)).length
      (v.block.rest++l)=some (PublicSquarefreeLayerFrame.semanticBlocks (ofDense zs),l) at H
    rwa [hz'] at H

  · refine ⟨last,?_,?_,?_,?_,rfl,word,rfl⟩ <;>
      simp only [v,PublicSquarefreeLayerFrame.serialized,PublicSquarefreeLayerFrame.parked,hs,
        saved,PublicRemainderSecond.blank]

/-- For a unit inner gcd, the existing w and c are already the first
block and the residual. Only the occupied scalar lane is erased. -/
theorem serial_unit_inner_layer_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FirstBlockState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (ws cs : List (ZMod p))
    (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (unit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let W := ofDense (ws++[1])
    ∃ (v : PublicSquarefreeLayerFrame.Result),
      ChargedSegment (serialFramedTick live) (.prior s) (.frame wire flag d w z true (decide (p=2)) (.ready v)) out
        (t+(E.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          (wipeCost (PublicEuclidMonic.mountedWidth p+1)+1)+
          (tagCost true+1+frameBudgetMode (decide (p=2)) (words (ws++[1])))) ∧
      0<W.natDegree ∧ v.z=bank (ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧
      v.keep.nextC=bank (cs++[1]) ∧ v.keep.row.output=O.normalized ∧
      v.block=⟨[],factorFrame (W,1)⟩ ∧
      v.keep.row.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      (selectRoles v.keep.row.frame.roles v.keep.row.frame.tapes).t2.rest=[] ∧
      (∀ tail, readFactors 1 (v.block.rest++tail)=some ([(W,1)],tail)) ∧
      v.count=⟨[],[]⟩ ∧ v.tags=nextTag true ∧
      (∃ (l : Layout) (i : ℕ), v.keep.row=bankRow (p := p) O l i) ∧
      PublicEuclidChain.UnitRetiredFits p span v.keep.spare v.keep.b := by
  dsimp only
  obtain ⟨l,i,g,b,a,P,spare⟩ :=
    PublicSquarefreeGcd.unit_return_bounded_with_spare O ws cs E (same.trans unit)
  let r : PublicSquarefreeGcd.Result := ⟨⟨bank (ws++[1]),bank (cs++[1])⟩,
    ⟨bankRow (p := p) O l i,g,bank [a],b,⟨bank ([1] : List (ZMod p)),⟨[],[]⟩,⟨[],[]⟩⟩⟩⟩
  let stop : FirstBlockState C k := .inner wire flag d w z (.ready r)
  let cap := E.budget+1+PublicEuclidMonic.unitCost p+1
  obtain ⟨j,hj,J⟩ := P
  have I : ChargedSegment (serialFirstBlockTick (C := C) live)
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) stop [] cap :=
    ⟨j,hj,by rw [on_inner,J]⟩
  obtain ⟨n,hn,N⟩ := H.join I
  obtain ⟨q,hq,Q⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (frameInlet s).isSome) (serialFirstBlockTick live) (serialFramedTick live)
    FramedState.prior (ready_frame live) (fun s hs => by cases D : frameInlet s with
      | none => simp [serialFramedTick,D]
      | some v => simp [D] at hs) n s stop (out++[]) N
  have front : ChargedSegment (serialFramedTick live) (.prior s) (.prior stop) out (t+cap) :=
    ⟨q,hq.trans hn,by simpa only [List.append_nil] using Q⟩
  have L : (paddedCoefficients [a]).length=PublicEuclidMonic.mountedWidth p+1 := by
    rw [PublicRemainderFinite.paddedSpan]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
    rfl
  have ne : paddedCoefficients [a] ≠ [] := by
    intro N
    rw [N,List.length_nil] at L
    omega
  have gate : ChargedSegment (serialFramedTick live) (.prior stop)
      (.unitWipe wire flag d w z r ⟨.begin,[],paddedCoefficients [a]⟩) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,serialFramedTick,frameInlet,unitFramePreflight,stop,
      PublicSquarefreeFirstQuotients.preflight,PublicSquarefreeGcd.virgin,
      bank, r,ne]
  have clean := through_unit_wipe (C := C) live wire flag d w z r (paddedCoefficients [a])
  rw [L] at clean
  let h := unitInnerKeep r
  let v : PublicSquarefreeLayerFrame.Result := ⟨h,bank (ws++[1]),nextTag true,
    ⟨[],factorFrame (ofDense (ws++[1]),1)⟩,⟨[],[]⟩⟩
  have can := PublicHigherDerivativeTrim.canonical_kept ws (1 : ZMod p) one_ne_zero
  obtain ⟨a₀,ha₀,A⟩ := PublicSquarefreeLayerFrame.one_from_tag_mode (decide (p=2)) (squarefree_output_width p) h (ws++[1]) can
  have tail : ChargedSegment (serialFramedTick (C := C) live)
      (.frame wire flag d w z true (decide (p=2)) (tagLaunch true h (bank (ws++[1])) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩))
      (.frame wire flag d w z true (decide (p=2)) (.ready v)) [] (tagCost true+1+frameBudgetMode (decide (p=2)) (words (ws++[1]))) :=
    ⟨a₀,ha₀,by rw [on_frame (C := C) live wire flag d w z _ a₀, A]⟩
  have Hclean : ChargedSegment (serialFramedTick (C := C) live)
      (.unitWipe wire flag d w z r ⟨.begin,[],paddedCoefficients [a]⟩)
      (.frame wire flag d w z true (decide (p=2)) (tagLaunch true h (bank (ws++[1])) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩))
      [] (wipeCost (PublicEuclidMonic.mountedWidth p+1)+1) := by
    have pad : squarefreeKeepPad r.answer.row=decide (p=2) := squarefreeKeepPad_bankRow (p := p) O l i
    simpa only [unitFrame,pad] using clean
  refine ⟨v,?_,?_,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,⟨l,i,rfl⟩,spare⟩
  · simpa only [cap,List.append_nil] using ((front.join gate).join Hclean).join tail
  · rw [ofDense_degree _ can]
    simpa using List.length_pos_iff.mpr wpos
  · exact PublicNonmonicNormalizedLower.liveModulus l _ p i []
  · simp [v,h,unitInnerKeep,r,bankRow,Layout.frame,cycleFrameAt,select_issue]
  · intro l
    simpa only [v,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using readFactors_frames [(ofDense (ws++[1]),1)] (by simp) l

/-- The same execution, forgetting the retired-divisor extent. -/
theorem serial_unit_inner_layer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FirstBlockState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (ws cs : List (ZMod p))
    (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (unit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let W := ofDense (ws++[1])
    ∃ (v : PublicSquarefreeLayerFrame.Result),
      ChargedSegment (serialFramedTick live) (.prior s) (.frame wire flag d w z true (decide (p=2)) (.ready v)) out
        (t+(E.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          (wipeCost (PublicEuclidMonic.mountedWidth p+1)+1)+
          (tagCost true+1+frameBudgetMode (decide (p=2)) (words (ws++[1])))) ∧
      0<W.natDegree ∧ v.z=bank (ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧
      v.keep.nextC=bank (cs++[1]) ∧ v.keep.row.output=O.normalized ∧
      v.block=⟨[],factorFrame (W,1)⟩ ∧
      v.keep.row.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      (selectRoles v.keep.row.frame.roles v.keep.row.frame.tapes).t2.rest=[] ∧
      (∀ tail, readFactors 1 (v.block.rest++tail)=some ([(W,1)],tail)) ∧
      v.count=⟨[],[]⟩ ∧ v.tags=nextTag true ∧
      ∃ (l : Layout) (i : ℕ), v.keep.row=bankRow (p := p) O l i := by
  obtain ⟨v,T,deg,Z,Y,Cword,row,block,modulus,blank,parsed,count,tag,layout,_⟩ :=
    serial_unit_inner_layer_with_spare live s wire flag d w z O ws cs wpos E same unit out t H
  exact ⟨v,T,deg,Z,Y,Cword,row,block,modulus,blank,parsed,count,tag,layout⟩

private theorem positive_packet_head {p : ℕ} [Fact p.Prime]
    (gs : List (ZMod p)) (c : ZMod p) (hg : gs ≠ []) :
    ∃ (bs : List Bool) (x : Bool) (tail : List PackedCell),
      bs ≠ [] ∧ bs.length=PublicNonmonicPowerIngress.mountedWidth p ∧
      paddedCoefficients (gs++[c])=packet bs++PackedCell.data x::tail := by
  obtain ⟨u,us,hgs⟩ := List.exists_cons_of_ne_nil hg
  let bs := rawWord u++[false]
  have L : bs.length=PublicNonmonicPowerIngress.mountedWidth p := by
    rw [show bs=_ from PublicNonmonicPowerIngress.padded_word u,canonicalBits_length]
  obtain ⟨v,vs,hv⟩ := List.exists_cons_of_ne_nil (show us++[c]≠[] by simp)
  obtain ⟨x,xt,ht⟩ := List.exists_cons_of_ne_nil (show rawWord v++[false]≠[] by simp)
  refine ⟨bs,x,xt.map PackedCell.data++[.sep]++paddedCoefficients vs,by simp [bs],L,?_⟩
  rw [hgs, List.cons_append, hv]
  change packet bs ++ (packet (rawWord v++[false]) ++ paddedCoefficients vs) = _
  rw [ht]
  simp only [packet,List.map_cons,List.cons_append,List.append_assoc]

/-- On the regular branch with positive derivative degree, the original
serial wire admits the actual first cross, keeping both live shape heads
and the exact parked cutoff board. No cross has yet executed. -/
theorem serial_raw_positive_prior {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (positive : 0 < (ofDense (normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let F := normalizedCoeffs pre lead
    let flag := small C p pre.length
    let n := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (l : Layout) (i : ℕ)
      (gs : List (ZMod p)) (c : ZMod p) (trailing : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r.master
      let g := gs++[c]
      let vals := F.map ZMod.val
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      Origin pre lead e r ∧ PublicEuclidMonic.Spent p O.fixed ∧
      PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      gs ≠ [] ∧ c ≠ 0 ∧ g.length ≤ pre.length ∧
      ofDense g=(ofDense F).derivative ∧
      ChargedSegment (serialShapeTick (C := C) live) (serialShapeStart (wire ps raw) a b work)
        (.running ⟨[],wire ps raw⟩
          (.shape flag (.cross (.prior (.ready (bankRow (p := p) O l i) (bank g))
            live.work live.cap) live.bank) d w z))
        events
        (launchBudget ps raw+1+
          ((routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
              PublicHigherDerivativeStrideJoin.strideBudget flag false n p r vals)+
            PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length
              (PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)).length+
            PublicHigherDerivativeTrim.extraBudget p
              (PublicHigherDerivativeRows.derivativePacket pre lead).length
              (paddedCoefficients gs).length trailing+
            (1+PublicEuclidRotation.shapeCost n+1))) := by
  intro raw ps F flag n
  let vals := F.map ZMod.val
  obtain ⟨e,r,events,xs,ys,z,O,hZero,_,S₀,tag,scale⟩ :=
    PublicHigherDerivativeStrideJoin.raw_stride_route C hC pre lead h hl a b work X Y B
  have hnz : (ofDense F).derivative ≠ 0 := by
    intro Z
    rw [Z,Polynomial.natDegree_zero] at positive
    exact (Nat.lt_irrefl 0) positive
  have zero : (!derivativeSeen p 0 vals) = false := by
    cases D : !derivativeSeen p 0 vals with
    | false => rfl
    | true => exact (hnz (hZero.mp D)).elim
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let qₛ := PublicHigherDerivativeStrideJoin.fromRaw C p raw a b work
  let qᵣ : PublicHigherDerivativeStreamJoin.State C k := .prior qₛ
  let qₜ : PublicHigherDerivativeTrimJoin.State C k := .prior qᵣ
  let routeT := routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
    PublicHigherDerivativeStrideJoin.strideBudget flag false n p r vals
  have S : ChargedSegment PublicHigherDerivativeStrideJoin.tick qₛ
      (.stride flag (.regular r ⟨[],[]⟩) d w z) events routeT := by
    rw [zero] at S₀
    simp only [PublicHigherDerivativeStrideJoin.disposition,Bool.and_false,Bool.false_eq_true,ite_false] at S₀
    exact S₀
  let derivWord := PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)
  let rowsT := routeT + PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length derivWord.length
  obtain ⟨l,i,J₀⟩ := PublicHigherDerivativeStreamJoin.from_regular qₛ pre lead e r flag d w z events routeT O S
  let r₁ := {r with frame := l.frame n p i []}
  have J : ChargedSegment PublicHigherDerivativeStreamJoin.tick qᵣ
      (.rows flag (.regular r₁ ⟨[],derivWord⟩) d w z) events rowsT := J₀
  obtain ⟨gs,c,trailing,hc,gcoef,_,T₀⟩ := PublicHigherDerivativeTrimJoin.from_regular qᵣ pre lead r₁ flag d w z
    events rowsT hnz J
  let g := gs++[c]
  let trimT := rowsT + PublicHigherDerivativeTrim.extraBudget p
    (PublicHigherDerivativeRows.derivativePacket pre lead).length (paddedCoefficients gs).length trailing
  have T : ChargedSegment PublicHigherDerivativeTrimJoin.tick qₜ
      (.trimmed flag (.ready r₁ (bank g)) d w z) events trimT := T₀
  have gSem : ofDense g = (ofDense F).derivative := by
    have V := PublicHigherDerivativeRows.derivative_packet_exact pre lead
    rw [gcoef,PublicHigherDerivativeTrim.trailing_zeros,← PublicHigherDerivativeGuard.normalized_poly] at V
    exact V
  have gdeg : (ofDense g).natDegree=gs.length := by
    rw [ofDense_degree g (PublicHigherDerivativeTrim.canonical_kept gs c hc)]
    simp [g]
  have hg : gs ≠ [] := by
    intro Z
    rw [← gSem,gdeg,Z,List.length_nil] at positive
    exact (Nat.lt_irrefl 0) positive
  have gsize : g.length ≤ pre.length := by
    have E := congrArg List.length gcoef
    rw [PublicRemainderCancel.derivative_rows_length,List.length_append,List.length_replicate] at E
    change (gs++[c]).length ≤ pre.length
    omega
  obtain ⟨bs,x,tail,hbs,blen,hpacket⟩ := positive_packet_head gs c hg
  let gPacked : PackedHead := ⟨[],packet bs++PackedCell.data x::tail⟩
  have packEq : bank g=gPacked := congrArg (fun ws => (⟨[],ws⟩ : PackedHead)) hpacket
  have Tpacked : ChargedSegment PublicHigherDerivativeTrimJoin.tick qₜ
      (.trimmed flag (.ready r₁ gPacked) d w z) events trimT := by rw [← packEq]; exact T
  have P₀ := PublicHigherDerivativeShapeJoin.from_positive qₜ flag r₁ bs x tail hbs live d w z events trimT Tpacked
  let shapeT := trimT + (1+PublicEuclidRotation.shapeCost n+1)
  have K := O
  obtain ⟨l₀,i₀,m,rEq,power,eLen,_⟩ := K
  let ports := PublicQuotientRaw.rawPorts pre lead e r.master
  have rowEq : r₁=bankRow (p := p) ports l i := by
    simp only [r₁,ports,rEq]
    rfl
  let qₓ : PublicHigherDerivativeShapeJoin.State C k :=
    .shape flag (.cross (.prior (.ready (bankRow (p := p) ports l i) (bank g)) live.work live.cap) live.bank) d w z
  have P : ChargedSegment PublicHigherDerivativeShapeJoin.tick (shapeRawStart C p raw a b work live)
      qₓ events shapeT := by
    change ChargedSegment PublicHigherDerivativeShapeJoin.tick (.prior qₜ live) _ _ _
    change ChargedSegment PublicHigherDerivativeShapeJoin.tick (.prior qₜ live)
      (.shape flag (.cross (.prior (.ready _ gPacked) live.work live.cap) live.bank) d w z) events
      (trimT+(1+PublicEuclidRotation.shapeCost bs.length+1)) at P₀
    rw [← packEq, rowEq, blen] at P₀
    exact P₀
  have H := serial_shape_reaches (C := C) p raw a b work live qₓ events shapeT P
  exact ⟨e,r,events,xs,ys,z,l,i,gs,c,trailing,O,⟨e,rfl,eLen,power⟩,tag,scale,hg,hc,gsize,gSem,H⟩

/-- For the actual positive prior, finish the single cross at its symbolic
front cost. Only this call needs the two mounted work heads to be blank. -/
theorem serial_cross_from_positive_prior {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : HigherState (PublicHigherDerivativeShapeJoin.State C k) k)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (O : Ports) (l : Layout) (i : ℕ)
    (F gs : List (ZMod p)) (c : ZMod p)
    (hg : gs ≠ []) (hc : c ≠ 0) (gBound : (gs++[c]).length ≤ F.length)
    (gSem : ofDense (gs++[c])=(ofDense F).derivative)
    (norm : O.normalized=bank F)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (tag : PublicHigherCutoffScale.TagPairBlank z) (events : List Bool) (frontT : ℕ)
    (H₀ : ChargedSegment (serialShapeTick live) s
      (.running wire (.shape flag (.cross (.prior (.ready (bankRow (p := p) O l i)
        (bank (gs++[c]))) live.work live.cap) live.bank) d w z)) events frontT) :
    let n := PublicRemainderCancel.mountedWidth p
    let g := gs++[c]
    let lo := F.take (F.length-g.length)
    let hi := F.drop (F.length-g.length)
    let R := PublicRemainderCancel.crossCoeffs lo hi g c
    let crossT := PublicRemainderCancel.callCost n (paddedCoefficients (lo++hi)).length
      (paddedCoefficients g).length (lo++hi).length g.length (paddedCoefficients gs).length
    ∃ (l' : Layout) (i' : ℕ),
      PublicHigherCutoffScale.TagPairBlank z ∧ R.length=F.length ∧
      normalize (EuclideanDomain.gcd (ofDense g) (ofDense R)) =
        normalize (EuclideanDomain.gcd (ofDense F) (ofDense F).derivative) ∧
      ChargedSegment (serialShapeTick live) s
        (.running wire (.shape flag (.cross (.ready (bankRow (p := p) O l' i') (bank g) (bank R)
          ⟨[],canonicalBits n c.val⟩) live.bank) d w z)) events (frontT+crossT) := by
  intro n g lo hi R crossT
  have gLen : g.length ≤ F.length := gBound
  have splitF : lo++hi=F := List.take_append_drop _ _
  have hhi : hi.length=g.length := by
    dsimp only [hi]
    rw [List.length_drop]
    omega
  have rsize : R.length=F.length := by
    simp only [R,PublicRemainderCancel.crossCoeffs,List.length_append,List.length_map,
      List.length_zipWith,hhi,Nat.min_self]
    simpa only [List.length_append,hhi] using congrArg List.length splitF
  have crossEq : ofDense R=ofDense F*Polynomial.C c-X^lo.length*ofDense g :=
    (PublicRemainderCancel.cross_formula lo hi g c hhi).trans
      (congrArg (fun as => ofDense as*Polynomial.C c-X^lo.length*ofDense g) splitF)
  have gEnt := (congrArg (fun Q : (ZMod p)[X] => normalize (EuclideanDomain.gcd (ofDense g) Q)) crossEq).trans
    ((PublicRemainderCancel.normalized_gcd_preserved (ofDense F) (ofDense g) c hc lo.length).trans
      (congrArg (fun Q : (ZMod p)[X] => normalize (EuclideanDomain.gcd (ofDense F) Q)) gSem))
  let rowAt (L : Layout) (j : ℕ) : Row :=
    ⟨L.frame n p j [],O.word,O.original,bank (lo++hi),O.fixed⟩
  have rowBank (L : Layout) (j : ℕ) : rowAt L j=bankRow (p := p) O L j := by
    dsimp only [rowAt,bankRow]
    rw [norm,splitF]
    rfl
  have H : ChargedSegment (serialShapeTick live) s
      (.running wire (.shape flag (.cross (.prior (.ready (rowAt l i) (bank g))
        ⟨[],[]⟩ ⟨[],[]⟩) live.bank) d w z)) events frontT := by
    rw [rowBank,← hWork,← hCap]
    exact H₀
  obtain ⟨l',i',U₀⟩ := serial_positive_cross (C := C) live s wire flag d w z l i O.word O.original O.fixed
    hist lo hi gs c hg hhi spent events frontT H
  have U₁ : ChargedSegment (serialShapeTick live) s
      (.running wire (.shape flag (.cross (.ready (rowAt l' i') (bank g) (bank R)
        ⟨[],canonicalBits n c.val⟩) live.bank) d w z)) events (frontT+crossT) := U₀
  refine ⟨l',i',tag,rsize,gEnt,?_⟩
  rw [← rowBank]
  exact U₁

/-- The measured source prefix already paid by `serial_raw_positive_cross`.
This name is only for composing its exact charged segment. -/
def rawPositiveCrossCost {p : ℕ} [Fact p.Prime] (C : ℕ)
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (r₀ : Row)
    (xs ys : List Bool) (gs : List (ZMod p)) (c : ZMod p) (trailing : ℕ) : ℕ :=
  let raw := PublicQuotientRaw.raw pre lead
  let ps := canonicalBits (rawWidth p+1) p
  let F := normalizedCoeffs pre lead
  let flag := small C p pre.length
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let g := gs++[c]
  let lo := F.take (F.length-g.length)
  let hi := F.drop (F.length-g.length)
  let vals := F.map ZMod.val
  launchBudget ps raw+1+
    ((routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r₀ vals else 0)+
        PublicHigherDerivativeStrideJoin.strideBudget flag false n p r₀ vals)+
      PublicHigherDerivativeRows.stageBudget n r₀.output.rest.length pre.length
        (PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)).length+
      PublicHigherDerivativeTrim.extraBudget p
        (PublicHigherDerivativeRows.derivativePacket pre lead).length
        (paddedCoefficients gs).length trailing+
      (1+PublicEuclidRotation.shapeCost n+1))+
    PublicRemainderCancel.callCost n (paddedCoefficients (lo++hi)).length
      (paddedCoefficients g).length (lo++hi).length g.length (paddedCoefficients gs).length

/-- Use the actual raw positive prior once, then perform its first cross on
the initially mounted blank heads. The returned cross has the same normalized
gcd as the original input and derivative, on the same cutoff board. -/
theorem serial_raw_positive_cross {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (positive : 0 < (ofDense (normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work = ⟨[],[]⟩) (hCap : live.cap = ⟨[],[]⟩) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let F := normalizedCoeffs pre lead
    let flag := small C p pre.length
    let n := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (e : List Bool) (r₀ : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (l : Layout) (i : ℕ)
      (gs : List (ZMod p)) (c : ZMod p) (trailing : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let g := gs++[c]
      let lo := F.take (F.length-g.length)
      let hi := F.drop (F.length-g.length)
      let R := PublicRemainderCancel.crossCoeffs lo hi g c
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      Origin pre lead e r₀ ∧ PublicEuclidMonic.Spent p O.fixed ∧
      PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      gs ≠ [] ∧ c ≠ 0 ∧ g.length ≤ pre.length ∧ R.length=pre.length+1 ∧
      ofDense g=(ofDense F).derivative ∧
      normalize (EuclideanDomain.gcd (ofDense g) (ofDense R)) =
        normalize (EuclideanDomain.gcd (ofDense F) (ofDense F).derivative) ∧
      ChargedSegment (serialShapeTick (C := C) live) (serialShapeStart (wire ps raw) a b work)
        (.running ⟨[],wire ps raw⟩
          (.shape flag (.cross (.ready (bankRow (p := p) O l i) (bank g) (bank R)
            ⟨[],canonicalBits n c.val⟩) live.bank) d w z))
        events
        (rawPositiveCrossCost C pre lead e r₀ xs ys gs c trailing) := by
  intro raw ps F flag n
  obtain ⟨e,r,events,xs,ys,z,l,i,gs,c,trailing,O,spent,tag,scale,hg,hc,gsize,gSem,H₀⟩ :=
    serial_raw_positive_prior (C := C) live hC pre lead h hl positive a b work X Y B
  let ports := PublicQuotientRaw.rawPorts pre lead e r.master
  let g := gs++[c]
  have FL : F.length=pre.length+1 := by simp [F,normalizedCoeffs]
  have gBound : g.length ≤ F.length := by
    have D : g.length ≤ pre.length := gsize
    omega
  let vals := F.map ZMod.val
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let routeT := routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
    PublicHigherDerivativeStrideJoin.strideBudget flag false n p r vals
  let derivWord := PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)
  let rowsT := routeT + PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length derivWord.length
  let trimT := rowsT + PublicHigherDerivativeTrim.extraBudget p
    (PublicHigherDerivativeRows.derivativePacket pre lead).length (paddedCoefficients gs).length trailing
  let shapeT := trimT + (1+PublicEuclidRotation.shapeCost n+1)
  let frontT := launchBudget ps raw+1+shapeT
  let s := serialShapeStart (C := C) (wire ps raw) a b work
  let wireH : WordHead := ⟨[],wire ps raw⟩
  have H : ChargedSegment (serialShapeTick live) s
      (.running wireH (.shape flag (.cross (.prior (.ready (bankRow (p := p) ports l i) (bank g))
        live.work live.cap) live.bank) d w z)) events frontT := H₀
  obtain ⟨l',i',tag',rsize,gEnt,U⟩ := serial_cross_from_positive_prior live s wireH flag d w z
    ports l i F gs c hg hc gBound gSem rfl e.reverse rfl hWork hCap tag events frontT H
  exact ⟨e,r,events,xs,ys,z,l',i',gs,c,trailing,O,spent,tag',scale,hg,hc,gsize,rsize.trans FL,gSem,gEnt,U⟩

/-- On the original positive-derivative raw wire, consume the actually reached
first cross through the existing Euclid and initializer ports. The blank
quotient head is part of the outer start, not supplied at chain completion. -/
theorem serial_raw_positive_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (positive : 0 < (ofDense (normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let whead : WordHead := ⟨[],wire ps raw⟩
    let flag := small C p pre.length
    let source : GcdState C k := .prior (serialShapeStart (wire ps raw) a b work)
    let start : SquarefreeState C k := .prior source ⟨[],[]⟩
    let N := pre.length+1
    ∃ (e : List Bool) (r₀ : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (gs₀ : List (ZMod p)) (c : ZMod p) (trailing : ℕ)
      (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      let t := rawPositiveCrossCost C pre lead e r₀ xs ys gs₀ c trailing+1+
        (decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))
      Origin pre lead e r₀ ∧ PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      ChargedSegment (serialGcdTick live) source (.chain whead flag d w z (.done stop)) events t ∧
      PublicEuclidChain.Physical O.word O.fixed O.original O.normalized stop P ∧
      normalize P = normalize (EuclideanDomain.gcd F F.derivative) ∧
      ((∃ (gs cs : List (ZMod p)) (q : Terminal p) (ev : List Bool),
        ChargedSegment (serialSquarefreeTick live) start
          (.quotient whead flag d w z (.emit (.ready (saved O gs q) (bank cs)))) (events++ev)
          (t+1+PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
        (saved O gs q).row.output=bank (fs++[1]) ∧ CanonicalDense cs ∧ gs≠[] ∧
        ofDense (gs++[1])=init.c ∧ ofDense cs=init.w) ∨
      (∃ (l : Layout) (i : ℕ) (b : WordHead),
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        ChargedSegment (serialSquarefreeTick live) start
          (.quotient whead flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs b) ⟨[],[]⟩)))
          events (t+1+PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1) ∧
        init.c=1 ∧ init.w=F)) := by
  intro raw ps fs F init whead flag source start N
  obtain ⟨e,r₀,events,xs,ys,z,l,i,gs,c,trailing,origin,_,tag,scale,hg,hc,gSize,rSize,_,gcd,H⟩ :=
    serial_raw_positive_cross (C := C) live hC pre lead h hl positive a b work X Y B hWork hCap
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let rows := normalizedCoeffs pre lead
  let g := gs++[c]
  let lo := rows.take (rows.length-g.length)
  let hi := rows.drop (rows.length-g.length)
  let R := PublicRemainderCancel.crossCoeffs lo hi g c
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let s := serialShapeStart (C := C) (wire ps raw) a b work
  let rawCap := rawPositiveCrossCost C pre lead e r₀ xs ys gs c trailing
  let gcdCap := rawCap+1+
    (decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))
  have cross : ChargedSegment (serialShapeTick live) s
      (.running whead (.shape flag (.cross (.ready (bankRow (p := p) O l i) (bank g) (bank R)
        ⟨[],canonicalBits (PublicQuotientRaw.width p) c.val⟩) live.bank) d w z)) events rawCap := H
  have rSpan : R.length=N := rSize
  have ne : R≠[] := by
    intro E
    rw [E,List.length_nil] at rSpan
    dsimp only [N] at rSpan
    omega
  have gSpan : g.length≤N := gSize.trans (Nat.le_succ _)
  have spent : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have power : ResultReissue.exponentFold e 0=p-2 := by
    obtain ⟨_,_,_,_,E,_,_⟩ := origin
    exact E
  obtain ⟨stop,P,J,phys,gcd'⟩ := serial_positive_gcd live s whead flag d w z O l i gs R c hg hc ne
    e.reverse spent N gSpan rSpan.le hBank events rawCap cross
  have eqRows : rows=fs++[1] := PublicQuotientRaw.normalized_rows pre lead hl
  have hout : O.normalized=bank (fs++[1]) := by
    change bank rows=_
    rw [eqRows]
  have target : normalize P = normalize (EuclideanDomain.gcd F F.derivative) := by
    change normalize (EuclideanDomain.gcd (ofDense g) (ofDense R)) =
      normalize (EuclideanDomain.gcd (ofDense rows) (ofDense rows).derivative) at gcd
    rw [eqRows] at gcd
    exact gcd'.trans gcd
  have K : ChargedSegment (serialGcdTick live) source
      (.chain whead flag d w z (.done stop)) events gcdCap := J
  have result := serial_squarefree_initializer live source whead flag d w z stop O fs P e
    hout spent power phys target events gcdCap K
  exact ⟨e,r₀,events,xs,ys,z,gs,c,trailing,stop,P,origin,tag,scale,K,phys,target,result⟩

/-- Continue the original positive-derivative raw wire through the actual
first block. A unit initializer finishes the existing tag-one writer; the
nonunit initializer admits the first inner GCD on its actual retained lanes. -/
theorem serial_raw_positive_first_admission {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (positive : 0 < (ofDense (normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let whead : WordHead := ⟨[],wire ps raw⟩
    let flag := small C p pre.length
    let N := pre.length+1
    let start : FirstBlockState C k := .prior
      (.prior (.prior (serialShapeStart (wire ps raw) a b work)) ⟨[],[]⟩) ⟨[],[]⟩
    ∃ (e : List Bool) (r₀ : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (gs₀ : List (ZMod p)) (c : ZMod p) (trailing : ℕ)
      (stop : PublicEuclidChain.Stop),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      let t := rawPositiveCrossCost C pre lead e r₀ xs ys gs₀ c trailing+1+
        (decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))
      Origin pre lead e r₀ ∧ PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      ((∃ (ws gs : List (ZMod p)) (q : Terminal p) (ev : List Bool)
          (j : PublicSquarefreeGcd.InnerAdmission p
            (PublicSquarefreeGcd.start (saved O gs q) (bank (ws++[1])) ⟨[],[]⟩)
            (ofDense (ws++[1])) (ofDense (gs++[1]))),
        j.ports=O ∧ j.ws=ws ∧ j.cs=gs ∧ j.ws≠[] ∧ j.cs≠[] ∧
        ofDense (ws++[1])=init.w ∧ ofDense (gs++[1])=init.c ∧
        j.receipt.budget ≤ PublicEuclidChain.spanBudget p (max (ws.length+1) (gs.length+1)) ∧
        j.cost=PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (ws++[1])).length
          (paddedCoefficients (gs++[1])).length ∧
        ChargedSegment (serialFirstBlockTick live) start
          (.inner whead flag d w z (.run (.prior j.chain) ⟨bank (j.ws++[1]),bank (j.cs++[1])⟩))
          ((events++ev)++j.events)
          (t+1+PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e+1+j.cost)) ∨
      (∃ (v : PublicSquarefreeLayerFrame.Result) (l : Layout) (i : ℕ),
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        let pay := PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired
        init.c=1 ∧ init.w=F ∧
        ChargedSegment (serialFirstBlockTick live) start
          (.unitBlock whead flag d w z (decide (p=2)) (.ready v)) events
          (t+1+pay+1+1+(tagCost true+1+frameBudgetMode (decide (p=2)) (words (fs++[1])))) ∧
        v.keep.row=bankRow (p := p) O l i ∧ v.keep.nextC=⟨[],[]⟩ ∧
        v.block=⟨[],factorFrame (F,1)⟩ ∧ readFactors 1 v.block.rest=some ([(F,1)],[]))) := by
  intro raw ps fs F init whead flag N start
  obtain ⟨e,r₀,events,xs,ys,z,gs₀,c,trailing,stop,_,origin,tag,scale,_,_,_,result⟩ :=
    serial_raw_positive_initializer (C := C) live hC pre lead h hl positive a b work X Y B hWork hCap hBank
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let s : SquarefreeState C k := .prior (.prior (serialShapeStart (wire ps raw) a b work)) ⟨[],[]⟩
  let t := rawPositiveCrossCost C pre lead e r₀ xs ys gs₀ c trailing+1+
    (decisionBound p N+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))
  refine ⟨e,r₀,events,xs,ys,z,gs₀,c,trailing,stop,origin,tag,scale,?_⟩
  rcases result with ⟨gs,cs,q,ev,H,_,can,gp,G,W⟩ | ⟨l,i,b,H,G,W⟩
  · have auth : PublicEuclidMonic.Spent p O.fixed := by
      obtain ⟨_,_,_,_,power,len,_⟩ := origin
      exact ⟨e,rfl,len,power⟩
    obtain ⟨ws,rows⟩ := PublicSquarefreeGcd.leading_one_words cs (W.symm ▸ init.w_monic)
      (ofDense_degree cs can)
    rw [rows] at H W
    have dpos : 0<F.derivative.natDegree := by
      simpa only [PublicQuotientRaw.normalized_rows pre lead hl] using positive
    have d0 : F.derivative≠0 := by intro E; simp [E] at dpos
    have Fpos : F.natDegree≠0 := by
      intro E
      exact d0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero E,Polynomial.derivative_C])
    have wp : ws≠[] := by
      intro E
      have Wone : init.w=1 := by
        rw [E,List.nil_append] at W
        rw [← W]
        ext n
        cases n <;> simp [ofDense,coeff_one]
      have cF : init.c=F := by simpa only [Wone,one_mul] using init.reconstruct
      have dvd : init.c ∣ F.derivative := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
      rw [cF] at dvd
      exact (not_lt.mpr (Polynomial.natDegree_le_of_dvd dvd d0)) (Polynomial.natDegree_derivative_lt Fpos)
    obtain ⟨j,jO,jW,jC,span,cost,J⟩ := serial_nonunit_inner_admit live s whead flag d w z
      O q ws gs wp gp auth (events++ev) _ H
    exact Or.inl ⟨ws,gs,q,ev,j,jO,jW,jC,by rwa [jW],by rwa [jC],W,G,span,cost,
      by simpa only [jW,jC] using J⟩
  · have fspos : fs≠[] := by
      intro E
      have L : fs.length=pre.length := by simp [fs,PublicQuotientRaw.normPrefix]
      rw [E,List.length_nil] at L
      omega
    obtain ⟨J,_,parsed⟩ := serial_unit_first_block_exact live s whead flag d w z O l i fs fspos b
      ⟨[],[]⟩ events _ H
    exact Or.inr ⟨_,l,i,G,W,J,rfl,rfl,rfl,parsed⟩

/-- Exact front meter for the initial constant derivative and its one
monic-unit write. The later normalized suffix has its own cost. -/
def rawSingletonShapeCost {p : ℕ} [Fact p.Prime] (C : ℕ)
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (r : Row)
    (xs ys : List Bool) (trailing : ℕ) : ℕ :=
  let raw := PublicQuotientRaw.raw pre lead
  let ps := canonicalBits (rawWidth p+1) p
  let vals := (normalizedCoeffs pre lead).map ZMod.val
  let flag := small C p pre.length
  let n := PublicNonmonicPowerIngress.mountedWidth p
  launchBudget ps raw+1+
    ((routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
        PublicHigherDerivativeStrideJoin.strideBudget flag false n p r vals)+
      PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length
        (PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)).length+
      PublicHigherDerivativeTrim.extraBudget p
        (PublicHigherDerivativeRows.derivativePacket pre lead).length
        (paddedCoefficients ([] : List (ZMod p))).length trailing+
      (1+PublicEuclidRotation.shapeCost n+1+PublicEuclidMonic.unitCost p))

/-- The nonzero constant-derivative raw wire reaches the real idle
singleton writer's return, with the original cutoff board parked. -/
theorem serial_raw_singleton_shape {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (hnz : (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0)
    (degree : (ofDense (normalizedCoeffs pre lead)).derivative.natDegree=0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let flag := small C p pre.length
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (l : Layout) (i : ℕ) (c : ZMod p) (trailing : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      Origin pre lead e r ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      IsUnit ((ofDense (normalizedCoeffs pre lead)).derivative) ∧
      ChargedSegment (serialShapeTick (C := C) live) (serialShapeStart (wire ps raw) a b work)
        (.running ⟨[],wire ps raw⟩
          (.shape flag (.unit (.ready ⟨bankRow (p := p) O l i,live.work,bank [c],live.cap,
            ⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩)) d w z))
        events (rawSingletonShapeCost C pre lead e r xs ys trailing) := by
  intro raw ps flag
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let vals := (normalizedCoeffs pre lead).map ZMod.val
  obtain ⟨e,r,events,xs,ys,z,O,hZero,_,S₀,tag⟩ :=
    PublicHigherDerivativeStrideJoin.raw_stride_route C hC pre lead h hl a b work X Y B
  have zero : (!derivativeSeen p 0 vals) = false := by
    cases D : !derivativeSeen p 0 vals with
    | false => rfl
    | true => exact (hnz (hZero.mp D)).elim
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let qₛ := PublicHigherDerivativeStrideJoin.fromRaw C p raw a b work
  let qᵣ : PublicHigherDerivativeStreamJoin.State C k := .prior qₛ
  let qₜ : PublicHigherDerivativeTrimJoin.State C k := .prior qᵣ
  let routeT := routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r vals else 0)+
    PublicHigherDerivativeStrideJoin.strideBudget flag false n p r vals
  have S : ChargedSegment PublicHigherDerivativeStrideJoin.tick qₛ
      (.stride flag (.regular r ⟨[],[]⟩) d w z) events routeT := by
    rw [zero] at S₀
    simp only [PublicHigherDerivativeStrideJoin.disposition,Bool.and_false,Bool.false_eq_true,ite_false] at S₀
    exact S₀
  let derivWord := PublicHigherNormalizeRows.packets n (PublicHigherDerivativeRows.products p 1 vals.tail)
  let rowsT := routeT + PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length derivWord.length
  obtain ⟨l,i,J₀⟩ := PublicHigherDerivativeStreamJoin.from_regular qₛ pre lead e r flag d w z events routeT O S
  let r₁ := {r with frame := l.frame n p i []}
  have J : ChargedSegment PublicHigherDerivativeStreamJoin.tick qᵣ
      (.rows flag (.regular r₁ ⟨[],derivWord⟩) d w z) events rowsT := J₀
  obtain ⟨gs,c,trailing,hc,gcoef,_,T₀⟩ := PublicHigherDerivativeTrimJoin.from_regular qᵣ pre lead r₁ flag d w z
    events rowsT hnz J
  have gSem : ofDense (gs++[c]) = (ofDense (normalizedCoeffs pre lead)).derivative := by
    have V := PublicHigherDerivativeRows.derivative_packet_exact pre lead
    rw [gcoef,PublicHigherDerivativeTrim.trailing_zeros,← PublicHigherDerivativeGuard.normalized_poly] at V
    exact V
  have gdeg : (ofDense (gs++[c])).natDegree=gs.length := by
    rw [ofDense_degree (gs++[c]) (PublicHigherDerivativeTrim.canonical_kept gs c hc)]
    simp
  have empty : gs=[] := List.length_eq_zero_iff.mp (gdeg.symm.trans (congrArg Polynomial.natDegree gSem |>.trans degree))
  subst gs
  let trimT := rowsT + PublicHigherDerivativeTrim.extraBudget p
    (PublicHigherDerivativeRows.derivativePacket pre lead).length (paddedCoefficients ([] : List (ZMod p))).length trailing
  have T : ChargedSegment PublicHigherDerivativeTrimJoin.tick qₜ
      (.trimmed flag (.ready r₁ (bank [c])) d w z) events trimT := T₀
  obtain ⟨unit,P₀⟩ := PublicHigherDerivativeShapeJoin.from_singleton qₜ flag r₁ c hc live hBank d w z events trimT T
  have cEq : ofDense [c]=Polynomial.C c := by
    ext j
    cases j <;> simp [ofDense,coeff_C]
  have derivUnit : IsUnit ((ofDense (normalizedCoeffs pre lead)).derivative) := (cEq.symm.trans gSem) ▸ unit
  let shapeT := trimT + (1+PublicEuclidRotation.shapeCost n+1+PublicEuclidMonic.unitCost p)
  have K := O
  obtain ⟨l₀,i₀,m,rEq,_,_,_⟩ := K
  let ports := PublicQuotientRaw.rawPorts pre lead e r.master
  have rowEq : r₁=bankRow (p := p) ports l i := by
    simp only [r₁,ports,rEq]
    rfl
  let q : PublicHigherDerivativeShapeJoin.State C k :=
    .shape flag (.unit (.ready ⟨bankRow (p := p) ports l i,live.work,bank [c],live.cap,
      ⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩)) d w z
  have P : ChargedSegment PublicHigherDerivativeShapeJoin.tick (shapeRawStart C p raw a b work live)
      q events shapeT := by
    rw [rowEq] at P₀
    exact P₀
  have H := serial_shape_reaches (C := C) p raw a b work live q events shapeT P
  exact ⟨e,r,events,xs,ys,z,l,i,c,trailing,O,tag.1,derivUnit,H⟩

/-- The raw singleton's already paid monic unit flows into the actual
unit alias on the same board, through the shared normalized suffix. -/
theorem serial_raw_singleton_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (hnz : (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0)
    (degree : (ofDense (normalizedCoeffs pre lead)).derivative.natDegree=0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) (hWork : live.work.past=[]) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let whead : WordHead := ⟨[],wire ps raw⟩
    let flag := small C p pre.length
    let source := serialShapeStart (C := C) (wire ps raw) a b work
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (l : Layout) (i trailing : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      Origin pre lead e r ∧ PublicHigherCutoffScale.TagPairBlank z ∧ init.c=1 ∧ init.w=F ∧
      ChargedSegment (serialSquarefreeTick live) (.prior (.prior source) ⟨[],[]⟩)
        (.quotient whead flag d w z (.emit (.unit (PublicQuotientUnit.unitSaved O l i fs live.cap) ⟨[],[]⟩))) events
        (rawSingletonShapeCost C pre lead e r xs ys trailing+1+
          PublicQuotientUnit.normalizedUnitCost p (paddedCoefficients (fs++[1])).length live.work.rest.length+1) := by
  intro raw ps fs F init whead flag source
  obtain ⟨e,r,events,xs,ys,z,l,i,c,trailing,origin,tag,unit,H₀⟩ :=
    serial_raw_singleton_shape (C := C) live hC pre lead h hl hnz degree a b work X Y B hBank
  let O := PublicQuotientRaw.rawPorts pre lead e r.master
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let shapeT := rawSingletonShapeCost C pre lead e r xs ys trailing
  have eqRows : normalizedCoeffs pre lead=fs++[1] := PublicQuotientRaw.normalized_rows pre lead hl
  have hout : O.normalized=bank (fs++[1]) := congrArg bank eqRows
  have workEq : live.work = ⟨[],live.work.rest⟩ := by
    cases E : live.work with
    | mk pa rs =>
      rw [E] at hWork
      cases hWork
      rfl
  have H : ChargedSegment (serialShapeTick live) source
      (.running whead (.shape flag (.unit (.ready ⟨bankRow (p := p) O l i,⟨[],live.work.rest⟩,
        bank [c],live.cap,⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩)) d w z)) events shapeT := by
    rw [← workEq]
    exact H₀
  have U : IsUnit F.derivative := by rwa [eqRows] at unit
  have gcd : normalize (EuclideanDomain.gcd F F.derivative)=1 :=
    normalize_eq_one.mpr (isUnit_of_dvd_one ((EuclideanDomain.gcd_dvd_right _ _).trans (U.dvd : F.derivative ∣ 1)))
  have S := PublicSquarefreeDivision.initializer_inputs F 1 (PublicSquarefreeDivision.monic_dense fs) gcd.symm
  have J := serial_singleton_from_shape live source whead flag d w z O l i fs live.work.rest c hout events shapeT H
  exact ⟨e,r,events,xs,ys,z,l,i,trailing,origin,tag,S.1,S.2.1.trans (divByMonic_one F),J⟩

/-- The three initial observable boundaries on the existing first-block
controller. This is proof data, not a new selector or machine state. -/
inductive RawFirstBoundary {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pre : List (ZMod p)) (lead : ZMod p) (r : Row) (O : Ports)
    (fs : List (ZMod p)) (init : SquarefreeInitialization p (ofDense (fs++[1])))
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) : FirstBlockState C k → Prop where
  | pure
      (zero : (ofDense (normalizedCoeffs pre lead)).derivative=0)
      (small : flag=true)
      (parsed : let root := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
        readPadded (PublicHigherStride.stridePacket pre lead) = some (root.length-1,ofDense root))
      (power : let root := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
        ofDense (normalizedCoeffs pre lead)=ofDense root^p)
      (drop : let root := PrimeFieldFactorization.denseCoefficientStride p (normalizedCoeffs pre lead)
        (ofDense root).natDegree<(ofDense (normalizedCoeffs pre lead)).natDegree) :
      RawFirstBoundary live pre lead r O fs init wire flag d w z
        (.prior (.prior (.prior (.running wire
          (.pure true r ⟨[],PublicHigherStride.stridePacket pre lead⟩ live d w z))) ⟨[],[]⟩) ⟨[],[]⟩)
  | unit (v : PublicSquarefreeLayerFrame.Result) (l : Layout) (i : ℕ)
      (nonzero : (ofDense (normalizedCoeffs pre lead)).derivative≠0)
      (ic : init.c=1) (iw : init.w=ofDense (fs++[1]))
      (row : v.keep.row=bankRow (p := p) O l i) (next : v.keep.nextC=⟨[],[]⟩)
      (block : v.block=⟨[],factorFrame (ofDense (fs++[1]),1)⟩)
      (parsed : readFactors 1 v.block.rest=some ([(ofDense (fs++[1]),1)],[])) :
      RawFirstBoundary live pre lead r O fs init wire flag d w z
        (.unitBlock wire flag d w z (decide (p=2)) (.ready v))
  | inner {ws gs : List (ZMod p)} (q : Terminal p)
      (j : PublicSquarefreeGcd.InnerAdmission p
        (PublicSquarefreeGcd.start (saved O gs q) (bank (ws++[1])) ⟨[],[]⟩)
        (ofDense (ws++[1])) (ofDense (gs++[1])))
      (positive : 0<(ofDense (normalizedCoeffs pre lead)).derivative.natDegree)
      (ports : j.ports=O) (hw : j.ws=ws) (hc : j.cs=gs)
      (wp : j.ws≠[]) (cp : j.cs≠[])
      (iw : ofDense (ws++[1])=init.w) (ic : ofDense (gs++[1])=init.c)
      (span : j.receipt.budget ≤ PublicEuclidChain.spanBudget p (max (ws.length+1) (gs.length+1))) :
      RawFirstBoundary live pre lead r O fs init wire flag d w z
        (.inner wire flag d w z (.run (.prior j.chain) ⟨bank (j.ws++[1]),bank (j.cs++[1])⟩))

/-- Select only in the proof. The actual charged segment in each arm starts
at the same existing serial first-block startup with its parked lanes. A
pure-power arm stops at the actual parked stride packet, not a restart. -/
theorem serial_raw_first_boundary {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (work : Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
    let whead : WordHead := ⟨[],wire ps raw⟩
    let flag := small C p pre.length
    let source := serialShapeStart (C := C) (wire ps raw) a b work
    let start : FirstBlockState C k := .prior (.prior (.prior source) ⟨[],[]⟩) ⟨[],[]⟩
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)) (stop : FirstBlockState C k) (t : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      Origin pre lead e r ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      ChargedSegment (serialFirstBlockTick live) start stop events t ∧
      RawFirstBoundary live pre lead r O fs init whead flag d w z stop := by
  intro raw ps fs init whead flag source start
  let D := (ofDense (normalizedCoeffs pre lead)).derivative
  by_cases zero : D=0
  · obtain ⟨e,r,events,xs,ys,z,origin,tag,smallFlag,parsed,power,drop,H⟩ :=
      serial_raw_pure_stride (C := C) live hC pre lead h hl zero a b work X Y B
    have H' := first_block_prefix live ⟨[],[]⟩ (squarefree_prefix live (gcd_prefix live H))
    exact ⟨e,r,events,xs,ys,z,_,_,origin,tag,H',.pure zero smallFlag parsed power drop⟩
  · by_cases d0 : D.natDegree=0
    · obtain ⟨e,r,events,xs,ys,z,l,i,trailing,origin,tag,ic,iw,H⟩ :=
        serial_raw_singleton_initializer (C := C) live hC pre lead h hl zero d0
          a b work X Y B hBank (by rw [hWork])
      let O := PublicQuotientRaw.rawPorts pre lead e r.master
      let d := UnaryIndexTape.ready [] xs
      let w := UnaryIndexTape.ready [] ys
      let s : SquarefreeState C k := .prior (.prior source) ⟨[],[]⟩
      let shapeT := rawSingletonShapeCost C pre lead e r xs ys trailing
      let t := shapeT+1+PublicQuotientUnit.normalizedUnitCost p
        (paddedCoefficients (fs++[1])).length live.work.rest.length+1
      have fspos : fs≠[] := by
        intro E
        have L : fs.length=pre.length := by simp [fs,PublicQuotientRaw.normPrefix]
        rw [E,List.length_nil] at L
        omega
      obtain ⟨J,_,parsed⟩ := serial_unit_first_block_exact live s whead flag d w z O l i
        fs fspos live.cap ⟨[],[]⟩ events t H
      exact ⟨e,r,events,xs,ys,z,_,_,origin,tag,J,.unit _ l i zero ic iw rfl rfl rfl parsed⟩
    · have positive : 0<D.natDegree := Nat.pos_of_ne_zero d0
      obtain ⟨e,r,events,xs,ys,z,_,_,_,_,origin,tag,_,res⟩ :=
        serial_raw_positive_first_admission (C := C) live hC pre lead h hl positive
          a b work X Y B hWork hCap hBank
      rcases res with ⟨ws,gs,q,ev,j,ports,hw,hc,wp,cp,iw,ic,span,_,H⟩ |
        ⟨v,l,i,ic,iw,H,row,next,block,parsed⟩
      · exact ⟨e,r,_,xs,ys,z,_,_,origin,tag,H,.inner q j positive ports hw hc wp cp iw ic span⟩
      · exact ⟨e,r,events,xs,ys,z,_,_,origin,tag,H,.unit v l i zero ic iw row next block parsed⟩

end Higher

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress
