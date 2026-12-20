import PrimeFieldFactorization.RadixReductionRun

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- External exact integer multiplier on two mounted little-endian bit
buffers. Returning a head means the actual product has been rewound, not
that a host has reconstructed it from a natural number. Its finite-head
implementation and its bound M are separate supplied evidence. -/
structure MountedIntegerProduct (T : Type) where
  tick : T → T × List Bool
  enter : WordHead → WordHead → T
  leave : T → Option WordHead

structure MountedIntegerBound {T : Type} (P : MountedIntegerProduct T) (X Y M : Nat) : Prop where
  idle : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[])
  run : ∀ (x y : List Bool), x.length = X → y.length = Y →
    ∃ k ≤ M, ∃ prod,
      P.leave (execute P.tick k (P.enter ⟨[],x⟩ ⟨[],y⟩)).1 = some ⟨[],prod⟩ ∧
      represented id prod = represented id x * represented id y

structure InactiveRadixSource where
  raw : WordHead
  width : WordHead
  padding : WordHead

private def holdSource (s : RadixEmitter) : InactiveRadixSource :=
  ⟨s.raw,s.width,s.padding⟩

inductive RadixMultiplyState (T S : Type) where
  | left (x y : RadixEmitter) (width count : WordHead)
  | right (x : WordHead) (holdX : InactiveRadixSource) (y : RadixEmitter) (width count : WordHead)
  | multiply (q : T) (holdX holdY : InactiveRadixSource) (width count : WordHead)
  | decode (s : RadixDecodeState S) (holdX holdY : InactiveRadixSource)

private def beginRight {T S : Type} (y : RadixEmitter) (width count : WordHead) (x : RadixEmitter) :
    RadixMultiplyState T S := .right x.out (holdSource x) y width count

private def beginInteger {T S : Type} (P : MountedIntegerProduct T) (x : WordHead)
    (hx : InactiveRadixSource) (width count : WordHead) (y : RadixEmitter) : RadixMultiplyState T S :=
  .multiply (P.enter x y.out) hx (holdSource y) width count

private def beginDecode {T S : Type} (P : MountedIntegerProduct T) (hx hy : InactiveRadixSource)
    (width count : WordHead) (q : T) : RadixMultiplyState T S :=
  match P.leave q with
  | some prod => .decode (.choose ⟨prod,width,count⟩ ⟨[],[]⟩ ⟨[],[]⟩) hx hy
  | none => .multiply q hx hy width count

/-- Phase routing passes the actually written heads on ordinary stationary
transitions. No unpack/repack or remote access to the result occurs between
components. Raw input and ruler heads are retained as inactive tapes. -/
def radixMultiplyTick {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S) :
    RadixMultiplyState T S → RadixMultiplyState T S × List Bool
  | .left x y width count =>
    match x.phase with
    | .ready => (beginRight y width count x,[])
    | _ => let u := radixEmitTick x; (.left u.1 y width count,u.2)
  | .right x hx y width count =>
    match y.phase with
    | .ready => (beginInteger P x hx width count y,[])
    | _ => let u := radixEmitTick y; (.right x hx u.1 width count,u.2)
  | .multiply q hx hy width count =>
    match P.leave q with
    | some _ => (beginDecode P hx hy width count q,[])
    | none => let u := P.tick q; (.multiply u.1 hx hy width count,u.2)
  | .decode s hx hy =>
    let u := radixDecodeTick R s
    (.decode u.1 hx hy,u.2)

private theorem untilBoundary {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (start finish : A → B) (terminal : A → Bool)
    (idle : ∀ a, terminal a = true → f a = (a,[]))
    (advance : ∀ a, terminal a = false → g (start a) = (start (f a).1,(f a).2))
    (switch : ∀ a, terminal a = true → g (start a) = (finish a,[]))
    (k : Nat) (a : A) (h : terminal (execute f k a).1 = true) :
    ∃ i ≤ k+1, execute g i (start a) =
      (finish (execute f k a).1,(execute f k a).2) := by
  induction k generalizing a with
  | zero =>
    refine ⟨1,by omega,?_⟩
    rw [execute.eq_2,switch a h]
    rfl
  | succ k ih =>
    cases t : terminal a with
    | true =>
      have I (j : Nat) : execute f j a = (a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle a t,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [I,execute.eq_2,switch a t]
      rfl
    | false =>
      rw [execute.eq_2] at h
      obtain ⟨i,hi,H⟩ := ih (f a).1 h
      exact ⟨i+1,by omega,by simp only [execute.eq_2,advance a t,H]⟩

private def emitterDone (s : RadixEmitter) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem leftBridge {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    (x y : RadixEmitter) (width count : WordHead) (k : Nat)
    (h : emitterDone (execute radixEmitTick k x).1 = true) :
    ∃ i ≤ k+1, execute (radixMultiplyTick P R) i (.left x y width count) =
      (beginRight y width count (execute radixEmitTick k x).1,(execute radixEmitTick k x).2) := by
  apply untilBoundary radixEmitTick (radixMultiplyTick P R) (fun s => .left s y width count)
    (beginRight y width count) emitterDone _ _ _ k x h
  all_goals intro s H; cases s; rename_i phase _ _ _ _; cases phase <;> first | rfl | contradiction

private theorem rightBridge {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    (x : WordHead) (hx : InactiveRadixSource) (y : RadixEmitter) (width count : WordHead) (k : Nat)
    (h : emitterDone (execute radixEmitTick k y).1 = true) :
    ∃ i ≤ k+1, execute (radixMultiplyTick P R) i (.right x hx y width count) =
      (beginInteger P x hx width count (execute radixEmitTick k y).1,(execute radixEmitTick k y).2) := by
  apply untilBoundary radixEmitTick (radixMultiplyTick P R) (fun s => .right x hx s width count)
    (beginInteger P x hx width count) emitterDone _ _ _ k y h
  all_goals intro s H; cases s; rename_i phase _ _ _ _; cases phase <;> first | rfl | contradiction

private theorem integerBridge {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    (idle : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[]))
    (q : T) (hx hy : InactiveRadixSource) (width count : WordHead) (k : Nat)
    (h : (P.leave (execute P.tick k q).1).isSome = true) :
    ∃ i ≤ k+1, execute (radixMultiplyTick P R) i (.multiply q hx hy width count) =
      (beginDecode P hx hy width count (execute P.tick k q).1,(execute P.tick k q).2) := by
  apply untilBoundary P.tick (radixMultiplyTick P R) (fun s => .multiply s hx hy width count)
    (beginDecode P hx hy width count) (fun s => (P.leave s).isSome) idle _ _ k q h
  · intro s H
    cases E : P.leave s with
    | none => simp [radixMultiplyTick,E]
    | some z => simp [E] at H
  · intro s H
    cases E : P.leave s with
    | none => simp [E] at H
    | some z => simp [radixMultiplyTick,E]

private theorem decodeLift {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    (s : RadixDecodeState S) (hx hy : InactiveRadixSource) (k : Nat) :
    execute (radixMultiplyTick P R) k (.decode s hx hy) =
      let u := execute (radixDecodeTick R) k s
      (.decode u.1 hx hy,u.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,radixMultiplyTick,ih]

/-- Initial transport state. The same contents can be mounted on separate
constant-many width tapes; neither a width counter nor zero padding is
supplied per coefficient. -/
def radixMultiplyInput {T S : Type} (rawX rawY width padding readWidth count : List Bool) :
    RadixMultiplyState T S :=
  .left (radixEmitInput rawX width padding) (radixEmitInput rawY width padding) ⟨[],readWidth⟩ ⟨[],count⟩

/-- Exact composition around one supplied integer kernel and a repeated
supplied residue kernel. Both interfaces are explicit charged, mounted
machine hypotheses. Only transport, finite-head routing and termination
of this surrounding controller are established here. -/
theorem radixMultiplyRun {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    (xs ys : List (List Bool)) (width pad readWidth : List Bool) (p m count M C : Nat)
    (hx : ∀ bits ∈ xs, bits.length = width.length) (hy : ∀ bits ∈ ys, bits.length = width.length)
    (hw : 0 < width.length) (hr : readWidth.length = width.length+pad.length)
    (IP : MountedIntegerBound P (radixPadded pad.length xs).length (radixPadded pad.length ys).length M)
    (RR : MountedResidueBound R p m readWidth.length C) :
    let w := readWidth.length
    ∃ steps prod trace,
      steps ≤ (3*w+5)*(xs.length+ys.length)+(2*w+C+m+5)*count+M+9 ∧
      represented id prod = represented id (radixPadded pad.length xs) * represented id (radixPadded pad.length ys) ∧
      execute (radixMultiplyTick P R) steps
        (radixMultiplyInput xs.flatten ys.flatten width pad readWidth (List.replicate count true)) =
      (.decode (.ready ⟨⟨(prod.take (w*count)).reverse,prod.drop (w*count)⟩,⟨[],readWidth⟩,
          ⟨List.replicate count true,[]⟩⟩ ⟨[],[]⟩ ⟨[],decodedRadixBits p m w count prod⟩)
          ⟨⟨xs.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩
          ⟨⟨ys.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩,trace) := by
  let w := readWidth.length
  let a := radixEmitInput xs.flatten width pad
  let b := radixEmitInput ys.flatten width pad
  let rwidth : WordHead := ⟨[],readWidth⟩
  let n : WordHead := ⟨[],List.replicate count true⟩
  have E := radixEmitterRun xs width pad hx hw
  have F := radixEmitterRun ys width pad hy hw
  rw [← hr] at E F
  change execute radixEmitTick ((3*w+5)*xs.length+2) a = _ at E
  change execute radixEmitTick ((3*w+5)*ys.length+2) b = _ at F
  obtain ⟨i,hi,I⟩ := leftBridge P R a b rwidth n _ (by rw [E]; rfl)
  rw [E] at I
  let fx : WordHead := ⟨[],radixPadded pad.length xs⟩
  let fy : WordHead := ⟨[],radixPadded pad.length ys⟩
  let holdX : InactiveRadixSource := ⟨⟨xs.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩
  let holdY : InactiveRadixSource := ⟨⟨ys.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩
  change execute (radixMultiplyTick P R) i (.left a b rwidth n) = (.right fx holdX b rwidth n,[]) at I
  obtain ⟨j,hj,J⟩ := rightBridge P R fx holdX b rwidth n _ (by rw [F]; rfl)
  rw [F] at J
  let q := P.enter fx fy
  change execute (radixMultiplyTick P R) j (.right fx holdX b rwidth n) = (.multiply q holdX holdY rwidth n,[]) at J
  obtain ⟨k,hk,prod,K,V⟩ := IP.run (radixPadded pad.length xs) (radixPadded pad.length ys) rfl rfl
  change P.leave (execute P.tick k q).1 = some ⟨[],prod⟩ at K
  obtain ⟨k',hk',KK⟩ := integerBridge P R IP.idle q holdX holdY rwidth n k (by rw [K]; rfl)
  let d := radixDecodeInput (S := S) prod readWidth (List.replicate count true)
  have KK' : execute (radixMultiplyTick P R) k' (.multiply q holdX holdY rwidth n) =
      (.decode d holdX holdY,(execute P.tick k q).2) := by
    simpa [beginDecode,K,d,radixDecodeInput,rwidth,n] using KK
  obtain ⟨l,trace,hl,L⟩ := radixReductionRun R readWidth prod count RR
  change execute (radixDecodeTick R) l d = _ at L
  let em := (execute P.tick k q).2
  refine ⟨i+(j+(k'+l)),prod,em++trace,?_,V,?_⟩
  · change _ ≤ (3*w+5)*(xs.length+ys.length)+(2*w+C+m+5)*count+M+9
    rw [Nat.mul_add]
    change l ≤ (2*w+C+m+5)*count+2 at hl
    omega
  · change execute (radixMultiplyTick P R) _ (.left a b rwidth n) = _
    rw [execute_add,I]
    dsimp only
    rw [execute_add,J]
    dsimp only
    rw [execute_add,KK']
    dsimp only
    rw [decodeLift,L]
    simp only [List.nil_append]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape
