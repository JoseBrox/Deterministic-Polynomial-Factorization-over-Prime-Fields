import PrimeFieldFactorization.ReciprocalCorrectionTape
import PrimeFieldFactorization.LocalWorkspaceErase

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The opaque multiplier gets the actual two input heads, product port,
and one reusable workspace. Its certified run must return those same
inputs and the same workspace configuration. -/
structure ReusableProductPorts (B : Type) where
  bank : B
  left : WordHead
  right : WordHead
  product : WordHead

structure ReusableMountedProduct (B S : Type) where
  enter : ReusableProductPorts B → S
  tick : S → S × List Bool
  leave : S → Option (ReusableProductPorts B)

/-- Supplied kernel obligation, including its workspace cleanup. The
output is a possibly shortened exact product, rewound at the original
product port. No sequential bit implementation is inferred from this
predicate. -/
structure ReusableMountedProductBound {B S : Type} (P : ReusableMountedProduct B S)
    (bank : B) (X Y budget : Nat) : Prop where
  idle : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[])
  run : ∀ (x y : List Bool), x.length = X → y.length = Y →
    ∃ k ≤ budget, ∃ prod : List Bool,
      P.leave (execute P.tick k (P.enter ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩)).1 =
        some ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],prod⟩⟩ ∧
      (execute P.tick k (P.enter ⟨bank,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩)).2 = [] ∧
      represented id prod = represented id x * represented id y ∧
      prod.length ≤ X+Y

structure ReciprocalHardware (B : Type) where
  multiplier : B
  seed : WordHead
  divisor : WordHead
  width : WordHead
  outputWidth : WordHead
  product : WordHead
  quotient : WordHead
  workPast : List (Bool × Bool)
  workRest : List (Bool × Bool)

private structure ResidueOutputPorts where
  ruler : WordHead
  workPast : List (Bool × Bool)
  workRest : List (Bool × Bool)
  output : WordHead

private structure ResidueFirstHold (B : Type) where
  bank : B
  block : WordHead
  seed : WordHead
  divisor : WordHead
  out : ResidueOutputPorts

private structure ResidueSecondHold where
  block : WordHead
  seed : WordHead
  width : WordHead
  out : ResidueOutputPorts

private structure ResidueFinalHold (B : Type) where
  bank : B
  seed : WordHead
  block : WordHead
  divisor : WordHead
  width : WordHead
  out : ResidueOutputPorts

inductive MountedReciprocalState (B S : Type) where
  | first (s : S) (divisor width quotient : WordHead) (out : ResidueOutputPorts)
  | shift (s : ReciprocalShiftState) (hold : ResidueFirstHold B) (quotient : WordHead)
  | copy (s : RadixWindow) (hold : ResidueFirstHold B)
  | wipeFirst (s : EraseHead Bool) (hold : ResidueFirstHold B) (width quotient : WordHead)
  | second (s : S) (hold : ResidueSecondHold)
  | correction (s : ReciprocalCorrectionState) (bank : B) (seed quotient : WordHead)
  | wipeLast (s : EraseHead Bool × EraseHead Bool) (hold : ResidueFinalHold B)
  | ready (hardware : ReciprocalHardware B) (block output : WordHead)
  | bad

private def eraseStart (h : WordHead) : EraseHead Bool := ⟨.gather,h.past,h.rest⟩
private def eraseWord (h : EraseHead Bool) : WordHead := ⟨h.past,h.rest⟩
private def eraseFinished (h : EraseHead Bool) : Bool :=
  match h.phase with
  | .ready => true
  | _ => false

private def mountedErasePair (s : EraseHead Bool × EraseHead Bool) :
    (EraseHead Bool × EraseHead Bool) × List Bool :=
  (((eraseHeadTick s.1).1,(eraseHeadTick s.2).1),[])

private def erasePairFinished (s : EraseHead Bool × EraseHead Bool) : Bool :=
  eraseFinished s.1 && eraseFinished s.2

private def shiftFinished (s : ReciprocalShiftState) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def copyFinished (s : RadixWindow) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def correctionFinished (s : ReciprocalCorrectionState) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def route {A T : Type} (f : A → A × List Bool) (done : A → Bool)
    (stay exit : A → T) (a : A) : T × List Bool :=
  if done a then (exit a,[])
  else let u := f a; (stay u.1,u.2)

private def firstExit {B S : Type} (P : ReusableMountedProduct B S)
    (divisor width quotient : WordHead) (out : ResidueOutputPorts) (s : S) :
    MountedReciprocalState B S :=
  match P.leave s with
  | none => .bad
  | some p => .shift ⟨.skip,p.product,width⟩ ⟨p.bank,p.left,p.right,divisor,out⟩ quotient

private def shiftExit {B S : Type} (h : ResidueFirstHold B) (quotient : WordHead)
    (s : ReciprocalShiftState) : MountedReciprocalState B S :=
  .copy ⟨.copy,s.product,s.width,quotient⟩ h

private def copyExit {B S : Type} (h : ResidueFirstHold B) (s : RadixWindow) :
    MountedReciprocalState B S :=
  .wipeFirst (eraseStart s.product) h s.width s.chunk

private def eraseFirstExit {B S : Type} (P : ReusableMountedProduct B S)
    (h : ResidueFirstHold B) (width quotient : WordHead) (s : EraseHead Bool) :
    MountedReciprocalState B S :=
  .second (P.enter ⟨h.bank,quotient,h.divisor,eraseWord s⟩) ⟨h.block,h.seed,width,h.out⟩

private def secondExit {B S : Type} (P : ReusableMountedProduct B S)
    (h : ResidueSecondHold) (s : S) : MountedReciprocalState B S :=
  match P.leave s with
  | none => .bad
  | some p =>
    .correction ⟨.scan false false,h.block,p.product,p.right,h.width,h.out.ruler,
      h.out.workPast,h.out.workRest,h.out.output⟩ p.bank h.seed p.left

private def correctionExit {B S : Type} (bank : B) (seed quotient : WordHead)
    (s : ReciprocalCorrectionState) : MountedReciprocalState B S :=
  .wipeLast (eraseStart s.trial,eraseStart quotient)
    ⟨bank,seed,s.block,s.divisor,s.width,⟨s.outputWidth,s.past,s.rest,s.out⟩⟩

private def eraseLastExit {B S : Type} (h : ResidueFinalHold B)
    (s : EraseHead Bool × EraseHead Bool) : MountedReciprocalState B S :=
  .ready ⟨h.bank,h.seed,h.divisor,h.width,h.out.ruler,eraseWord s.1,eraseWord s.2,
    h.out.workPast,h.out.workRest⟩ h.block h.out.output

/-- The actual buffers are passed through seven routed phases. No phase
mounts a list computed in the proof. In particular the second multiplier
uses the erased first product port and a separately copied, rewound
quotient, not the offset first product cursor. -/
def mountedReciprocalTick {B S : Type} (P : ReusableMountedProduct B S) :
    MountedReciprocalState B S → MountedReciprocalState B S × List Bool
  | .first s d w q o => route P.tick (fun t => (P.leave t).isSome)
      (fun t => .first t d w q o) (firstExit P d w q o) s
  | .shift s h q => route reciprocalShiftTick shiftFinished
      (fun t => .shift t h q) (shiftExit h q) s
  | .copy s h => route radixWindowTick copyFinished (fun t => .copy t h) (copyExit h) s
  | .wipeFirst s h w q => route eraseHeadTick eraseFinished
      (fun t => .wipeFirst t h w q) (eraseFirstExit P h w q) s
  | .second s h => route P.tick (fun t => (P.leave t).isSome) (fun t => .second t h)
      (secondExit P h) s
  | .correction s bank seed q => route reciprocalCorrectionTick correctionFinished
      (fun t => .correction t bank seed q) (correctionExit bank seed q) s
  | .wipeLast s h => route mountedErasePair erasePairFinished
      (fun t => .wipeLast t h) (eraseLastExit h) s
  | s@(.ready _ _ _) => (s,[])
  | .bad => (.bad,[])

private theorem phaseRun {A T : Type} (f : A → A × List Bool) (g : T → T × List Bool)
    (done : A → Bool) (stay exit : A → T)
    (rule : ∀ a, g (stay a) = route f done stay exit a)
    (idle : ∀ a, done a = true → f a = (a,[]))
    {start stop : A} {k : Nat} {out : List Bool}
    (run : execute f k start = (stop,out)) (finish : done stop = true) :
    ChargedSegment g (stay start) (exit stop) out (k+1) := by
  induction k generalizing start out with
  | zero =>
    cases run
    exact ⟨1,by omega,by simp [execute,rule,route,finish]⟩
  | succ k ih =>
    cases F : done start with
    | true =>
      have I (n : Nat) : execute f n start = (start,[]) := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [execute.eq_2,idle start F,ih,List.nil_append]
      rw [I] at run
      cases run
      exact ⟨1,by omega,by simp [execute,rule,route,F]⟩
    | false =>
      obtain ⟨l,hl,L⟩ := ih (start := (f start).1) (out := (execute f k (f start).1).2) (by
        have E := congrArg Prod.fst run
        rw [execute.eq_2] at E
        exact Prod.ext E rfl)
      refine ⟨l+1,by omega,?_⟩
      rw [execute.eq_2,rule]
      simp only [route,F,Bool.false_eq_true,ite_false]
      rw [L]
      simpa only [execute.eq_2] using congrArg (fun e => (exit stop,e.2)) run

private theorem eraseIdle (s : EraseHead Bool) (H : eraseFinished s = true) :
    eraseHeadTick s = (s,[]) := by
  cases s with
  | mk phase p r => cases phase <;> first | rfl | contradiction

private theorem shiftIdle (s : ReciprocalShiftState) (H : shiftFinished s = true) :
    reciprocalShiftTick s = (s,[]) := by
  cases s with
  | mk phase p r => cases phase <;> first | rfl | contradiction

private theorem copyIdle (s : RadixWindow) (H : copyFinished s = true) :
    radixWindowTick s = (s,[]) := by
  cases s with
  | mk phase p r b => cases phase <;> first | rfl | contradiction

private theorem correctIdle (s : ReciprocalCorrectionState) (H : correctionFinished s = true) :
    reciprocalCorrectionTick s = (s,[]) := by
  cases s with
  | mk phase _ _ _ _ _ _ _ _ => cases phase <;> first | rfl | contradiction

private theorem erasePairIdle (s : EraseHead Bool × EraseHead Bool)
    (H : erasePairFinished s = true) : mountedErasePair s = (s,[]) := by
  obtain ⟨a,b⟩ := s
  simp only [erasePairFinished,Bool.and_eq_true] at H
  simp [mountedErasePair,eraseIdle a H.1,eraseIdle b H.2]

private theorem erasePairRun (a b : EraseHead Bool) (k : Nat) :
    execute mountedErasePair k (a,b) =
      (((execute eraseHeadTick k a).1,(execute eraseHeadTick k b).1),[]) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,mountedErasePair,ih,List.nil_append]

/-- Initial hardware is a supplied mounted seed, divisor, and two width
rulers with blank auxiliary ports. The per-block controller proves it
returns this exact entire configuration for the next block. -/
def mountedReciprocalHardware {B : Type} (bank : B) (seed divisor width outWidth : List Bool) :
    ReciprocalHardware B :=
  ⟨bank,⟨[],seed⟩,⟨[],divisor⟩,⟨[],width⟩,⟨[],outWidth⟩,⟨[],[]⟩,⟨[],[]⟩,[],[]⟩

def mountedReciprocalEnter {B S : Type} (P : ReusableMountedProduct B S)
    (h : ReciprocalHardware B) (block out : WordHead) : MountedReciprocalState B S :=
  .first (P.enter ⟨h.multiplier,block,h.seed,h.product⟩) h.divisor h.width h.quotient
    ⟨h.outputWidth,h.workPast,h.workRest,out⟩

/-- Compatibility projection of the persistent controller for
`radixDecodeTick`. The stronger charged theorem below keeps the hardware
in both actual endpoints of the run. -/
def mountedReciprocalKernel {B S : Type} (P : ReusableMountedProduct B S)
    (h : ReciprocalHardware B) : MountedResidueKernel (MountedReciprocalState B S) :=
  ⟨mountedReciprocalTick P,mountedReciprocalEnter P h,fun s => match s with
    | .ready _ block out => some (block,out)
    | _ => none⟩

def mountedReciprocalBudget (firstCost secondCost w m : Nat) : Nat :=
  firstCost+secondCost+12*w+2*m+22


/-- Two supplied mounted product calls, one physical bank. The controller
pays for all its non-multiplication setup and cleanup, then returns the
identical permanent hardware, a blank window, and the canonical appended
output. `P` is never asked to act on an offset head. -/
theorem mountedReciprocalResidueRun {B S : Type} (P : ReusableMountedProduct B S) (bank : B)
    (seed divisor width outWidth block past : List Bool) {p firstCost secondCost : Nat}
    (hs : seed.length = width.length) (hdLen : divisor.length = outWidth.length+1)
    (hBlock : block.length = width.length) (hwm : outWidth.length+1 ≤ width.length)
    (hp : 0 < p) (hpm : p ≤ 2^outWidth.length) (hd : represented id divisor = p)
    (cert : ReciprocalCertificate p width.length (represented id seed))
    (M₁ : ReusableMountedProductBound P bank width.length width.length firstCost)
    (M₂ : ReusableMountedProductBound P bank width.length (outWidth.length+1) secondCost) :
    let hw := mountedReciprocalHardware bank seed divisor width outWidth
    let bits := canonicalBits outWidth.length (represented id block % p)
    ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalEnter P hw ⟨[],block⟩ ⟨past,[]⟩)
      (.ready hw ⟨[],[]⟩ ⟨bits.reverse++past,[]⟩) bits
      (mountedReciprocalBudget firstCost secondCost width.length outWidth.length) := by
  let w := width.length
  let m := outWidth.length
  let localOutput : ResidueOutputPorts := ⟨⟨[],outWidth⟩,[],[],⟨past,[]⟩⟩
  let hold₁ : ResidueFirstHold B :=
    ⟨bank,⟨[],block⟩,⟨[],seed⟩,⟨[],divisor⟩,localOutput⟩
  let a := P.enter ⟨bank,⟨[],block⟩,⟨[],seed⟩,⟨[],[]⟩⟩
  obtain ⟨i,hi,z,Z,ZT,ZV,ZL⟩ := M₁.run block seed hBlock hs
  change P.leave (execute P.tick i a).1 = _ at Z
  change (execute P.tick i a).2 = _ at ZT
  have E₁ : execute P.tick i a = ((execute P.tick i a).1,[]) := Prod.ext rfl ZT
  let shiftState : ReciprocalShiftState := ⟨.skip,⟨[],z⟩,⟨[],width⟩⟩
  have F₁ : ChargedSegment (mountedReciprocalTick P)
      (.first a ⟨[],divisor⟩ ⟨[],width⟩ ⟨[],[]⟩ localOutput)
      (.shift shiftState hold₁ ⟨[],[]⟩) [] (i+1) := by
    have H := phaseRun P.tick (mountedReciprocalTick P) (fun s => (P.leave s).isSome)
      (fun s => .first s ⟨[],divisor⟩ ⟨[],width⟩ ⟨[],[]⟩ localOutput)
      (firstExit P ⟨[],divisor⟩ ⟨[],width⟩ ⟨[],[]⟩ localOutput) (fun _ => rfl) M₁.idle
      E₁ (by rw [Z]; rfl)
    simpa [firstExit,Z,shiftState,hold₁] using H
  let high := z.drop w
  let offset := (z.take w).reverse
  let cursor : WordHead := ⟨offset,high⟩
  let window : RadixWindow := ⟨.copy,cursor,⟨[],width⟩,⟨[],[]⟩⟩
  have E₂ : execute reciprocalShiftTick (2*w+2) shiftState =
      (⟨.ready,cursor,⟨[],width⟩⟩,[]) := (mountedReciprocalShift z width).1
  have F₂ : ChargedSegment (mountedReciprocalTick P)
      (.shift shiftState hold₁ ⟨[],[]⟩) (.copy window hold₁) [] (2*w+3) := by
    exact phaseRun reciprocalShiftTick (mountedReciprocalTick P) shiftFinished
      (fun s => .shift s hold₁ ⟨[],[]⟩) (shiftExit hold₁ ⟨[],[]⟩)
      (fun _ => rfl) shiftIdle E₂ rfl
  have Many : high.length ≤ w := by
    unfold high
    rw [List.length_drop]
    change z.length ≤ w+w at ZL
    omega
  have All : high.reverse++offset = z.reverse := by
    unfold high offset
    rw [← List.reverse_append,List.take_append_drop]
  let q := paddedWindow w high
  have Qlen : q.length = w := paddedWindowLength _ _
  have Qval : represented id q = represented id z / 2^w := by
    change represented id (paddedWindow w high) = _
    rw [paddedWindowValue,List.take_of_length_le Many]
    exact (mountedReciprocalShift z width).2
  have E₃ : execute radixWindowTick (2*w+2) window =
      (⟨.ready,⟨z.reverse,[]⟩,⟨[],width⟩,⟨[],q⟩⟩,[]) := by
    simpa [List.take_of_length_le Many,List.drop_eq_nil_of_le Many,All,w,window,cursor,q] using
      (radixWindowRun width high offset)
  let erase₁ : EraseHead Bool := ⟨.gather,z.reverse,[]⟩
  have F₃ : ChargedSegment (mountedReciprocalTick P)
      (.copy window hold₁) (.wipeFirst erase₁ hold₁ ⟨[],width⟩ ⟨[],q⟩) [] (2*w+3) := by
    exact phaseRun radixWindowTick (mountedReciprocalTick P) copyFinished
      (fun s => .copy s hold₁) (copyExit hold₁) (fun _ => rfl) copyIdle E₃ rfl
  let hold₂ : ResidueSecondHold := ⟨⟨[],block⟩,⟨[],seed⟩,⟨[],width⟩,localOutput⟩
  let b := P.enter ⟨bank,⟨[],q⟩,⟨[],divisor⟩,⟨[],[]⟩⟩
  let clean : EraseHead Bool := ⟨.ready,[],[]⟩
  have E₄ : execute eraseHeadTick (2*w+2) erase₁ = (clean,[]) := by
    have A : eraseCost z.reverse ([] : List Bool) ≤ 2*w+2 := by
      simp only [eraseCost,List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero]
      omega
    exact eraseHeadAtCap z.reverse [] (2*w+2) A
  have F₄ : ChargedSegment (mountedReciprocalTick P)
      (.wipeFirst erase₁ hold₁ ⟨[],width⟩ ⟨[],q⟩) (.second b hold₂) [] (2*w+3) := by
    exact phaseRun eraseHeadTick (mountedReciprocalTick P) eraseFinished
      (fun s => .wipeFirst s hold₁ ⟨[],width⟩ ⟨[],q⟩) (eraseFirstExit P hold₁ ⟨[],width⟩ ⟨[],q⟩)
      (fun _ => rfl) eraseIdle E₄ rfl
  obtain ⟨j,hj,t,T,TT,TV,TL⟩ := M₂.run q divisor Qlen hdLen
  change P.leave (execute P.tick j b).1 = _ at T
  change (execute P.tick j b).2 = _ at TT
  have E₅ : execute P.tick j b = ((execute P.tick j b).1,[]) := Prod.ext rfl TT
  let arith := reciprocalCorrectionInput block t divisor width outWidth past
  have F₅ : ChargedSegment (mountedReciprocalTick P)
      (.second b hold₂) (.correction arith bank ⟨[],seed⟩ ⟨[],q⟩) [] (j+1) := by
    have H := phaseRun P.tick (mountedReciprocalTick P) (fun s => (P.leave s).isSome)
      (fun s => .second s hold₂) (secondExit P hold₂) (fun _ => rfl) M₂.idle
      E₅ (by rw [T]; rfl)
    simpa [secondExit,T,arith,reciprocalCorrectionInput,hold₂,localOutput] using H
  let bits := canonicalBits m (represented id block % p)
  let answer : WordHead := ⟨bits.reverse++past,[]⟩
  have TV' : represented id t = (represented id block * represented id seed / 2^w)*p := by
    rw [TV,Qval,ZV,hd]
  let result := reciprocalCorrectionOutput t divisor width outWidth past bits
  have E₆ : execute reciprocalCorrectionTick (4*w+5) arith = (result,bits) :=
    mountedReciprocalCorrectionFromValue block t divisor width outWidth past
      hBlock hwm hp hpm hd cert TV'
  let hold₃ : ResidueFinalHold B :=
    ⟨bank,⟨[],seed⟩,⟨[],[]⟩,⟨[],divisor⟩,⟨[],width⟩,⟨⟨[],outWidth⟩,[],[],answer⟩⟩
  let waste : EraseHead Bool × EraseHead Bool := (⟨.gather,[],t⟩,⟨.gather,[],q⟩)
  have F₆ : ChargedSegment (mountedReciprocalTick P)
      (.correction arith bank ⟨[],seed⟩ ⟨[],q⟩)
      (.wipeLast waste hold₃) bits (4*w+6) := by
    exact phaseRun reciprocalCorrectionTick (mountedReciprocalTick P) correctionFinished
      (fun s => .correction s bank ⟨[],seed⟩ ⟨[],q⟩)
      (correctionExit bank ⟨[],seed⟩ ⟨[],q⟩) (fun _ => rfl) correctIdle E₆ rfl
  let wipeTime := 2*(w+m+1)+2
  have E₇ : execute mountedErasePair wipeTime waste = ((clean,clean),[]) := by
    change t.length ≤ w+(m+1) at TL
    have Ht : eraseCost ([] : List Bool) t ≤ wipeTime := by
      unfold wipeTime eraseCost; simp only [List.length_nil,Nat.zero_add]; omega
    have Hq : eraseCost ([] : List Bool) q ≤ wipeTime := by
      unfold wipeTime eraseCost; simp only [List.length_nil,Nat.zero_add]; omega
    simp only [waste,erasePairRun,eraseHeadAtCap [] t _ Ht,eraseHeadAtCap [] q _ Hq]
    rfl
  let hw := mountedReciprocalHardware bank seed divisor width outWidth
  have F₇ : ChargedSegment (mountedReciprocalTick P)
      (.wipeLast waste hold₃) (.ready hw ⟨[],[]⟩ answer) [] (wipeTime+1) := by
    exact phaseRun mountedErasePair (mountedReciprocalTick P) erasePairFinished
      (fun s => .wipeLast s hold₃) (eraseLastExit hold₃) (fun _ => rfl) erasePairIdle E₇ rfl
  obtain ⟨k,hk,K⟩ := ((((((F₁.join F₂).join F₃).join F₄).join F₅).join F₆).join F₇)
  refine ⟨k,?_,?_⟩
  · change k ≤ mountedReciprocalBudget firstCost secondCost w m
    unfold mountedReciprocalBudget wipeTime at *
    omega
  · change execute (mountedReciprocalTick P) k
      (.first a ⟨[],divisor⟩ ⟨[],width⟩ ⟨[],[]⟩ localOutput) =
      (.ready hw ⟨[],[]⟩ answer,bits)
    simpa only [List.nil_append,List.append_nil] using K

/-- Instantiates the existing radix decoder's named residue-hook bound.
No residue primitive is assumed: only the two exact reusable integer
product calls and an explicitly prepared certified reciprocal. -/
theorem mountedReciprocalResidueBound {B S : Type} (P : ReusableMountedProduct B S) (bank : B)
    (seed divisor width outWidth : List Bool) {p firstCost secondCost : Nat}
    (hs : seed.length = width.length) (hdLen : divisor.length = outWidth.length+1)
    (hwm : outWidth.length+1 ≤ width.length)
    (hp : 0 < p) (hpm : p ≤ 2^outWidth.length) (hd : represented id divisor = p)
    (cert : ReciprocalCertificate p width.length (represented id seed))
    (M₁ : ReusableMountedProductBound P bank width.length width.length firstCost)
    (M₂ : ReusableMountedProductBound P bank width.length (outWidth.length+1) secondCost) :
    MountedResidueBound
      (mountedReciprocalKernel P (mountedReciprocalHardware bank seed divisor width outWidth))
      p outWidth.length width.length (mountedReciprocalBudget firstCost secondCost width.length outWidth.length) := by
  constructor
  · intro s h
    cases s <;> first | rfl | contradiction
  · intro block past hBlock
    obtain ⟨k,h,K⟩ := mountedReciprocalResidueRun P bank seed divisor width outWidth block past
      hs hdLen hBlock hwm hp hpm hd cert M₁ M₂
    exact ⟨k,h,by rw [show (mountedReciprocalKernel P _).tick = mountedReciprocalTick P from rfl,
      show (mountedReciprocalKernel P _).enter = mountedReciprocalEnter P _ from rfl,K]; rfl⟩

/-- Re-expose the original first stage while a concrete mounted product
takes physical steps. Its parked heads remain unchanged. -/
def mountedReciprocalFirstFrame {B S : Type} (h : ReciprocalHardware B) (s : S) (output : WordHead) :
    MountedReciprocalState B S :=
  .first s h.divisor h.width h.quotient ⟨h.outputWidth,h.workPast,h.workRest,output⟩

/-- Name the exact original first-success target without opening its
private held-packet representation. No cursor shift takes place here. -/
def mountedReciprocalShiftFrame {B S : Type} (h : ReciprocalHardware B) (block product output : WordHead) :
    MountedReciprocalState B S :=
  .shift ⟨.skip,product,h.width⟩
    ⟨h.multiplier,block,h.seed,h.divisor,⟨h.outputWidth,h.workPast,h.workRest,output⟩⟩ h.quotient

/-- Existing first-product offset-copy state, with the original held
block and output handles still attached. -/
def mountedReciprocalCopyFrame {B S : Type} (h : ReciprocalHardware B) (block output : WordHead)
    (s : RadixWindow) : MountedReciprocalState B S :=
  .copy s ⟨h.multiplier,block,h.seed,h.divisor,⟨h.outputWidth,h.workPast,h.workRest,output⟩⟩

theorem mountedReciprocalShiftToCopy {B S : Type} (P : ReusableMountedProduct B S) (h : ReciprocalHardware B)
    (block output : WordHead) (z width : List Bool) (W : h.width=⟨[],width⟩) :
    ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalShiftFrame h block ⟨[],z⟩ output)
      (mountedReciprocalCopyFrame h block output
        ⟨.copy,⟨(z.take width.length).reverse,z.drop width.length⟩,h.width,h.quotient⟩) []
      (2*width.length+3) := by
  let hold : ResidueFirstHold B :=
    ⟨h.multiplier,block,h.seed,h.divisor,⟨h.outputWidth,h.workPast,h.workRest,output⟩⟩
  have Run : execute reciprocalShiftTick (2*width.length+2) ⟨.skip,⟨[],z⟩,h.width⟩ =
      (⟨.ready,⟨(z.take width.length).reverse,z.drop width.length⟩,h.width⟩,[]) := by
    rw [W]
    exact (mountedReciprocalShift z width).1
  exact phaseRun reciprocalShiftTick (mountedReciprocalTick P) shiftFinished
    (fun s => .shift s hold h.quotient) (shiftExit hold h.quotient) (fun _ => rfl) shiftIdle Run rfl


/-- Same held block, seed and output ports while the actual second
multiply works on the copied quotient and parked divisor. -/
def mountedReciprocalSecondFrame {B S : Type} (h : ReciprocalHardware B) (block output : WordHead) (s : S) :
    MountedReciprocalState B S :=
  .second s ⟨block,h.seed,h.width,⟨h.outputWidth,h.workPast,h.workRest,output⟩⟩

/-- The original quotient-ready gate and actual erase run consume the
first product's passed cells, reusing its now blank port for the next
product. No arithmetic outcome from the second call is assumed here. -/
theorem mountedReciprocalCopyReadyToSecond {B S : Type} (P : ReusableMountedProduct B S)
    (h : ReciprocalHardware B) (block output quotient : WordHead) (z : List Bool) :
    ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalCopyFrame h block output ⟨.ready,⟨z.reverse,[]⟩,h.width,quotient⟩)
      (mountedReciprocalSecondFrame h block output (P.enter ⟨h.multiplier,quotient,h.divisor,⟨[],[]⟩⟩))
      [] (z.length+4) := by
  let hold : ResidueFirstHold B :=
    ⟨h.multiplier,block,h.seed,h.divisor,⟨h.outputWidth,h.workPast,h.workRest,output⟩⟩
  let start : EraseHead Bool := ⟨.gather,z.reverse,[]⟩
  let n := eraseCost z.reverse ([] : List Bool)
  have E : execute eraseHeadTick n start=(⟨.ready,[],[]⟩,[]) := eraseHeadRun z.reverse []
  have A : ChargedSegment (mountedReciprocalTick P)
      (mountedReciprocalCopyFrame h block output ⟨.ready,⟨z.reverse,[]⟩,h.width,quotient⟩)
      (.wipeFirst start hold h.width quotient) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have B := phaseRun eraseHeadTick (mountedReciprocalTick P) eraseFinished
    (fun s => .wipeFirst s hold h.width quotient) (eraseFirstExit P hold h.width quotient)
    (fun _ => rfl) eraseIdle E rfl
  obtain ⟨t,T,Run⟩ := A.join B
  exact ⟨t,by simpa [n,eraseCost,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using T,Run⟩


/-- Original terminal correction gate and parallel wipe of the actual
trial and quotient. The completed decoder output remains parked at
its append frontier for the caller. -/
theorem mountedReciprocalCorrectionReadyReturn {B S : Type} (P : ReusableMountedProduct B S)
    (bank : B) (seed divisor width outWidth trial quotient past bits : List Bool) :
    let hw := mountedReciprocalHardware bank seed divisor width outWidth
    let cap := max (2*trial.length+2) (2*quotient.length+2)
    ChargedSegment (mountedReciprocalTick P)
      (.correction (reciprocalCorrectionOutput trial divisor width outWidth past bits) bank ⟨[],seed⟩ ⟨[],quotient⟩)
      (.ready hw ⟨[],[]⟩ ⟨bits.reverse++past,[]⟩) [] (cap+2) := by
  intro hw cap
  let output : WordHead := ⟨bits.reverse++past,[]⟩
  let hold : ResidueFinalHold B :=
    ⟨bank,⟨[],seed⟩,⟨[],[]⟩,⟨[],divisor⟩,⟨[],width⟩,⟨⟨[],outWidth⟩,[],[],output⟩⟩
  let waste : EraseHead Bool × EraseHead Bool := (⟨.gather,[],trial⟩,⟨.gather,[],quotient⟩)
  let clean : EraseHead Bool := ⟨.ready,[],[]⟩
  have E : execute mountedErasePair cap waste=((clean,clean),[]) := by
    have T : eraseCost ([] : List Bool) trial≤cap := by simpa [eraseCost,cap] using Nat.le_max_left (2*trial.length+2) (2*quotient.length+2)
    have Q : eraseCost ([] : List Bool) quotient≤cap := by simpa [eraseCost,cap] using Nat.le_max_right (2*trial.length+2) (2*quotient.length+2)
    simp only [waste,erasePairRun,eraseHeadAtCap [] trial _ T,eraseHeadAtCap [] quotient _ Q]
    rfl
  have Gate : ChargedSegment (mountedReciprocalTick P)
      (.correction (reciprocalCorrectionOutput trial divisor width outWidth past bits) bank ⟨[],seed⟩ ⟨[],quotient⟩)
      (.wipeLast waste hold) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have W := phaseRun mountedErasePair (mountedReciprocalTick P) erasePairFinished
    (fun s => .wipeLast s hold) (eraseLastExit hold) (fun _ => rfl) erasePairIdle E rfl
  obtain ⟨n,N,Run⟩ := Gate.join W
  exact ⟨n,by omega,Run⟩


end PrimeFieldTapeLedger.ReducedAddTape
