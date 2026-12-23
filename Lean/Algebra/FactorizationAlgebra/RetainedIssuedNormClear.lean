module

public import FactorizationAlgebra.RetainedIssuedNormCheck

/-! The selected receiver shares the exact row-zero denominator of
its old clearing pass with the norm guard. A failed norm check never
starts the finite refresh. An accepted word uses the literal old
cleared numerator and denominator, not another clearance. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedNormClear

open DenseN4Wrap (Block Fraction Word)
open DenseN4Central (clear runCapturedPre capturedColumn)
open MountedOwnerNormalize (Size readWord)
open IssuedNormCheck (sameWord normWord)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s u v z : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J

/-- Compare with a *passed-in* denominator word. In the actual
receiver this is the already computed output of `clear`. -/
def checkWithDen {l : ℕ} (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (num : Block K Q) (den : DenseMaskRow K l) : Bool :=
  !sameWord den (Fin.elim0 : DenseMaskRow K 0) &&
    sameWord (normWord f ζ num) (DenseRefreshMod.convolution target den)

theorem check_with_cleared_den (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (a : Fraction K Q) :
    checkWithDen f ζ target a.num (clear f ζ a).den = IssuedNormCheck.check f ζ target a := by
  have H : normWord f ζ a.den = (clear f ζ a).den := funext (denseMaskFreeze_apply _)
  simp only [checkWithDen,IssuedNormCheck.check,H]
  rfl

abbrev PreTail (n s v : ℕ) (a : Fraction K (n+1)) (shift : Fin (n+1) → ℕ) :=
  (k : DenseRefreshKernel.Output K n (DenseN4Central.refreshWidth n s v a.den.width)) ×
    DensePivotRun.State K (n+1) (DenseRefreshPivot.width k shift) × ℕ

/-- The old pivot finish, stated independently of how the refresh
rows and their scalar denominator were obtained. -/
def finishPre {l : ℕ} (row : Option (DenseRefreshKernel.Output K n l)) (shift : J → ℕ) :
    Option ((k : DenseRefreshKernel.Output K n l) ×
      DensePivotRun.State K Q (DenseRefreshPivot.width k shift) × ℕ) :=
  row.bind fun k =>
    match DenseRefreshPivot.run k shift with
    | .done bank spare => some ⟨k,bank,spare⟩
    | _ => none

theorem finishPre_captured (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (out : DenseOrbitAllGrades.Output K Q u v) (a : Fraction K Q) (shift : J → ℕ) :
    finishPre (DenseN4Central.runRefresh hn f out.ready.g ζ a out.rows) shift =
      runCapturedPre hn f ζ out a shift := by
  unfold finishPre runCapturedPre
  cases hr : DenseN4Central.runRefresh hn f out.ready.g ζ a out.rows with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    cases hp : DenseRefreshPivot.run k shift <;> rfl

/-- A single clearing pass serves both the guard and the old finite
controller. Materialize its scalar denominator once; both consumers
read those same coefficients. Left is a norm refusal, right/none
an old refresh refusal, and right/some the unchanged pre-bank. -/
def checkedPre (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (a : Fraction K Q) (shift : J → ℕ) :
    Unit ⊕ Option (PreTail n s v a shift) :=
  let p := clear f ζ a
  let den := denseMaskFreeze p.den
  if checkWithDen f ζ target a.num den then
    .inr (finishPre (DenseRefreshKernel.run hn f out.ready.g ζ p.num
      (DenseN4Central.scalarRows den) out.rows) shift)
  else .inl ()

theorem checkedPre_exact (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (a : Fraction K Q) (shift : J → ℕ) :
    checkedPre hn f ζ target out a shift =
      if IssuedNormCheck.check f ζ target a then
        .inr (runCapturedPre hn f ζ out a shift) else .inl () := by
  have H : denseMaskFreeze (clear f ζ a).den = (clear f ζ a).den := funext (denseMaskFreeze_apply _)
  have R : DenseRefreshKernel.run hn f out.ready.g ζ (clear f ζ a).num
      (DenseN4Central.scalarRows (clear f ζ a).den) out.rows =
        DenseN4Central.runRefresh hn f out.ready.g ζ a out.rows := rfl
  simp only [checkedPre,H,check_with_cleared_den,R]
  exact congrArg (fun x : Option (PreTail n s v a shift) =>
    if IssuedNormCheck.check f ζ target a then (Sum.inr x : Unit ⊕ Option _) else Sum.inl ())
    (finishPre_captured hn f ζ out a shift)

/-- Common entry for the already chosen physical multiplier and the
literal affine wrap. No second choice, wrap, or clearance. -/
def afterWord (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (w : Ix → ℕ) (x : Word (N2KernelIndex Q) w F)
    (a : Fraction K Q) :
    Unit ⊕ Option (MountedOwnerWrap.Received K n s v F w shift) :=
  match checkedPre hn f ζ target out a shift with
  | .inl _ => .inl ()
  | .inr r => .inr (r.map (fun p => ⟨x,a,p⟩))

theorem afterWord_exact (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (w : Ix → ℕ) (x : Word (N2KernelIndex Q) w F)
    (a : Fraction K Q) :
    afterWord hn f ζ target out shift w x a =
      if IssuedNormCheck.check f ζ target a then
        .inr ((runCapturedPre hn f ζ out a shift).map (fun p => ⟨x,a,p⟩)) else .inl () := by
  by_cases h : IssuedNormCheck.check f ζ target a = true
  · simp only [afterWord,checkedPre_exact,ite_eq_left h]
  · simp only [afterWord,checkedPre_exact,ite_eq_right h]

/-- Actual shared-selected receiver. The old common solver word is
read once, and the same affine fraction enters the shared passage. -/
noncomputable def receiveSelected (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (w : Ix → ℕ) (common : Fin (Size n w F) → K[X]) :
    Unit ⊕ Option (MountedOwnerWrap.Received K n s v F w shift) :=
  let x := readWord w F common t
  let a := DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) x
  afterWord hn f ζ target out shift w x a

theorem receiveSelected_exact (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (w : Ix → ℕ) (common : Fin (Size n w F) → K[X]) :
    let a := DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) (readWord w F common t)
    receiveSelected F hn f ζ t target out shift w common =
      if IssuedNormCheck.check f ζ target a then
        .inr (MountedOwnerWrap.receiveSelected F hn f ζ t target out shift w common) else .inl () := by
  unfold receiveSelected MountedOwnerWrap.receiveSelected
  rw [afterWord_exact]

theorem receiveSelected_accepted (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (w : Ix → ℕ) (common : Fin (Size n w F) → K[X])
    (data : MountedOwnerWrap.Received K n s v F w shift)
    (h : receiveSelected F hn f ζ t target out shift w common = .inr (some data)) :
    MountedOwnerWrap.receiveSelected F hn f ζ t target out shift w common = some data ∧
      IssuedNormCheck.check f ζ target data.2.1 = true := by
  let x := readWord w F common t
  let a := DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) x
  have H := receiveSelected_exact F hn f ζ t target out shift w common
  change receiveSelected F hn f ζ t target out shift w common =
    if IssuedNormCheck.check f ζ target a then
      .inr (MountedOwnerWrap.receiveSelected F hn f ζ t target out shift w common) else .inl () at H
  rw [H] at h
  split at h
  · rename_i hNorm
    have old := Sum.inr.inj h
    refine ⟨old,?_⟩
    change (runCapturedPre hn f ζ out a shift).map (fun p => ⟨x,a,p⟩) = some data at old
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp old
    exact hNorm
  · cases h

abbrev MountedData (F : K[X]) (out : DenseOrbitAllGrades.Output K Q u v) (shift : J → ℕ) :=
  (r : Word (N2KernelIndex Q) (DenseN4Central.capturedWidth out) F × Fraction K Q) ×
    PreTail n s v r.2 shift

/-- The single-owner literal mounted receiver also reuses its
already selected word and one clearing pass. No old call is made
by this program to obtain or compare acceptance. -/
noncomputable def mountedReceive {m : ℕ} (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ : K) (target : DenseMaskRow K v) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (input : DenseReducedN4Leading.Input K Q m s) :
    Option (Unit ⊕ Option (MountedData (s := s) F out shift)) :=
  (DenseN4Wrap.run (F := F) (DenseN4Central.capturedWidth out)
    (fun sb i => denseCertificatePolynomial (input.finite.finite sb i)) (n2KernelCols ζ)
    input.leading f ζ target Prod.fst (capturedColumn out)).map fun src =>
    match checkedPre hn f ζ target out src.2 shift with
    | .inl _ => .inl ()
    | .inr p => .inr (p.map fun tail => ⟨src,tail⟩)

set_option maxHeartbeats 500000 in
/-- Proof-only comparison, exposing the same received raw pair and
the actual unchanged old ordered result. -/
theorem mountedReceive_accepted {m : ℕ} (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ : K) (target : DenseMaskRow K v) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (input : DenseReducedN4Leading.Input K Q m s)
    (data : MountedData (s := s) F out shift)
    (hOld : MountedReachedN4.receive (F := F) hn f ζ target out shift input = some data)
    (hCheck : IssuedNormCheck.check f ζ target data.1.2 = true) :
    mountedReceive F hn f ζ target out shift input = some (.inr (some data)) := by
  unfold MountedReachedN4.receive DenseN4Central.runCapturedWithN4 at hOld
  obtain ⟨r,hr,hTail⟩ := Option.bind_eq_some_iff.mp hOld
  obtain ⟨p,hp,e⟩ := Option.map_eq_some_iff.mp hTail
  cases e
  obtain ⟨x,a⟩ := r
  rw [mountedReceive,hr,Option.map_some,checkedPre_exact,ite_eq_left hCheck,hp]
  rfl

end PrimeFieldFactorization.RiemannRoch.IssuedNormClear
