module

public import FactorizationAlgebra.RetainedMarkedGreedyPivot
public import FactorizationAlgebra.BoundedNormRelation

/-! Normalize the first passing native kernel column of the already reached marked rank state. -/
@[expose] public section

open scoped Polynomial Matrix
open Polynomial PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {N : ℕ}

def markedKernelOfState (st : MarkedRankState K N) (fallback : Fin N)
    (nativeFree : Fin (N-st.cols.length)) (i : Fin N) : K[X] :=
  let slots := permutationSlots fallback st.cols st.cols.length
  match (indices st.cols.length (N-st.cols.length)).find? (fun k => slots k == i) with
  | none => 0
  | some (.inl k) =>
      -(st.matrix (permutationSlots fallback st.rows st.cols.length (.inl k))
        (slots (.inr nativeFree)))
  | some (.inr k) => if k = nativeFree then 1 else 0

inductive MarkedKernelReply (K : Type) [Semiring K] (N : ℕ) where
  | empty (checks : ℕ)
  | mixed (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | selected (free : ℕ) (row : Fin N → K[X]) (checks : ℕ)

def markedHomogenizeLoop (F : K[X]) (u : Fin N) {m : ℕ}
    (cols : Fin m → Fin N → K[X]) : List (Fin m) → ℕ → MarkedKernelReply K N
  | [], t => .empty t
  | j :: js, t =>
    let a := cols j u
    match markedGuard F a with
    | .zero => markedHomogenizeLoop F u cols js (t+1)
    | .unit b => .selected j.val (fun i => (b * cols j i) %ₘ F) (t+1)
    | .mixed g c => .mixed j.val a g c (t+1)

def finishMarkedNativeKernel (F : K[X]) (u : Fin N) (st : MarkedRankState K N) :
    MarkedKernelReply K N :=
  markedHomogenizeLoop F u (markedKernelOfState st ⟨0,Nat.zero_lt_of_lt u.isLt⟩)
    (List.finRange (N-st.cols.length)) st.checks

def MarkedHomogenizeExact (F : K[X]) (u : Fin N) {m : ℕ}
    (cols : Fin m → Fin N → K[X]) (js : List (Fin m)) (out : MarkedKernelReply K N) : Prop :=
  match out with
  | .empty _ => ∀ x, F.eval x = 0 →
      firstCertifiedTest (fun j => (cols j u).eval x ≠ 0) js = none
  | .selected k row _ => ∃ j : Fin m, j.val = k ∧
      ∀ x, F.eval x = 0 →
        firstCertifiedTest (fun j => (cols j u).eval x ≠ 0) js = some j ∧
        (fun i => (row i).eval x) = (((cols j u).eval x)⁻¹) • (fun i => (cols j i).eval x)
  | .mixed _ word g c _ => MarkedOriginalSplit F word g c

theorem markedHomogenizeLoop_exact {F : K[X]} (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (u : Fin N) {m : ℕ} (cols : Fin m → Fin N → K[X])
    (js : List (Fin m)) (t : ℕ) :
    MarkedHomogenizeExact F u cols js (markedHomogenizeLoop F u cols js t) := by
  induction js generalizing t with
  | nil => simp [markedHomogenizeLoop, MarkedHomogenizeExact, firstCertifiedTest]
  | cons j js ih =>
    rw [markedHomogenizeLoop]
    dsimp only
    have H := markedGuard_exact (a := cols j u) hm hs hsep
    cases h : markedGuard F (cols j u) with
    | zero =>
      rw [h] at H
      change ∀ x, F.eval x = 0 → (cols j u).eval x = 0 at H
      specialize ih (t+1)
      cases h' : markedHomogenizeLoop F u cols js (t+1) with
      | empty =>
          rw [h'] at ih
          intro x hx
          simpa [firstCertifiedTest, H x hx] using ih x hx
      | selected k row s =>
          rw [h'] at ih
          obtain ⟨j',hj',H'⟩ := ih
          refine ⟨j',hj',fun x hx => ?_⟩
          simpa [firstCertifiedTest, H x hx] using H' x hx
      | mixed => rwa [h'] at ih
    | unit b =>
      rw [h] at H
      refine ⟨j,rfl,fun x hx => ⟨?_,?_⟩⟩
      · simp [firstCertifiedTest,(H x hx).1]
      · funext i
        rw [splitPivotResidue_eval F _ x hx, eval_mul, (H x hx).2]
        rfl
    | mixed g c =>
      rw [h] at H
      exact H

/-- The comparison packet made from the same reached state, not from
a repeated Gaussian elimination. -/
def markedKernelPacketAt (st : MarkedRankState K N) (fallback : Fin N) (x : K) :
    FirstPassKernel K N :=
  let s : DiscoveryState K N := ⟨markedSpecialize st.matrix x,st.rows,st.cols⟩
  let r := permutationSlots fallback st.rows st.cols.length
  let c := permutationSlots fallback st.cols st.cols.length
  ⟨st.cols.length,r,c,emittedBasis (freeBlock (firstPassBlock s fallback))⟩

omit [DecidableEq K] in
theorem markedKernelOfState_specialize (st : MarkedRankState K N)
    (fallback : Fin N) (x : K) (j : Fin (N-st.cols.length)) (i : Fin N) :
    (markedKernelOfState st fallback j i).eval x =
      (markedKernelPacketAt st fallback x).nativeColumn j i := by
  unfold markedKernelOfState FirstPassKernel.nativeColumn
  dsimp only [markedKernelPacketAt]
  cases h : (indices st.cols.length (N-st.cols.length)).find?
      (fun k => permutationSlots fallback st.cols st.cols.length k == i) with
  | none => simp
  | some k =>
    cases k with
    | inl z => simp [emittedBasis,freeBlock,firstPassBlock,markedSpecialize]
    | inr z =>
      change eval x (if z = j then (1 : K[X]) else 0) = if z = j then 1 else 0
      split <;> simp

theorem markedKernelPacketAt_eq (st : MarkedRankState K N) (u : Fin N) (x : K)
    (A : Matrix (Fin N) (Fin N) K)
    (h : finalScan A = ⟨markedSpecialize st.matrix x,st.rows,st.cols⟩) :
    buildFirstPassKernel A (Nat.zero_lt_of_lt u.isLt) =
      some (markedKernelPacketAt st ⟨0,Nat.zero_lt_of_lt u.isLt⟩ x) := by
  unfold buildFirstPassKernel markedKernelPacketAt
  have H := (normalOK_spec _).mpr (firstPassBlock_echelon A ⟨0,Nat.zero_lt_of_lt u.isLt⟩)
  dsimp only at H ⊢
  rw [H]
  simp only [ite_true]
  exact congrArg (fun s : DiscoveryState K N => some (⟨s.cols.length,
    permutationSlots ⟨0,Nat.zero_lt_of_lt u.isLt⟩ s.rows s.cols.length,
    permutationSlots ⟨0,Nat.zero_lt_of_lt u.isLt⟩ s.cols s.cols.length,
    emittedBasis (freeBlock (firstPassBlock s ⟨0,Nat.zero_lt_of_lt u.isLt⟩))⟩ :
    FirstPassKernel K N)) h

def MarkedKernelScalarExact (F : K[X]) (u : Fin N)
    (A : K → Matrix (Fin N) (Fin N) K) : MarkedKernelReply K N → Prop
  | .empty _ => ∀ x, F.eval x = 0 → solveNormalizedNativeKernel (A x) u = none
  | .selected _ v _ => ∀ x, F.eval x = 0 →
      solveNormalizedNativeKernel (A x) u = some (fun i => (v i).eval x)
  | .mixed _ word g c _ => MarkedOriginalSplit F word g c

theorem finishMarkedNativeKernel_exact {F : K[X]} (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (u : Fin N) (st : MarkedRankState K N)
    (A : K → Matrix (Fin N) (Fin N) K)
    (hA : ∀ x, F.eval x = 0 →
      finalScan (A x) = ⟨markedSpecialize st.matrix x,st.rows,st.cols⟩) :
    MarkedKernelScalarExact F u A (finishMarkedNativeKernel F u st) := by
  let u0 : Fin N := ⟨0,Nat.zero_lt_of_lt u.isLt⟩
  let c := markedKernelOfState st u0
  let js := List.finRange (N-st.cols.length)
  have H := markedHomogenizeLoop_exact hm hs hsep u c js st.checks
  unfold finishMarkedNativeKernel
  change MarkedKernelScalarExact F u A (markedHomogenizeLoop F u c js st.checks)
  have P (x : K) (hx : F.eval x = 0) := markedKernelPacketAt_eq st u x (A x) (hA x hx)
  have E (x : K) (j : Fin (N-st.cols.length)) (i : Fin N) :
      (c j i).eval x = (markedKernelPacketAt st u0 x).nativeColumn j i :=
    markedKernelOfState_specialize st u0 x j i
  cases h : markedHomogenizeLoop F u c js st.checks with
  | empty t =>
      rw [h] at H
      intro x hx
      unfold solveNormalizedNativeKernel
      rw [P x hx,Option.bind_some]
      have W := H x hx
      simp only [E] at W
      exact congrArg (Option.map (fun j : Fin (N-st.cols.length) =>
        ((markedKernelPacketAt st u0 x).nativeColumn j u)⁻¹ •
          (markedKernelPacketAt st u0 x).nativeColumn j)) W
  | selected j v t =>
      rw [h] at H
      obtain ⟨k,_,Hk⟩ := H
      intro x hx
      obtain ⟨Htest,Hvalue⟩ := Hk x hx
      simp only [E] at Htest Hvalue
      unfold solveNormalizedNativeKernel
      rw [P x hx,Option.bind_some]
      have H' := congrArg (Option.map (fun j : Fin (N-st.cols.length) =>
        ((markedKernelPacketAt st u0 x).nativeColumn j u)⁻¹ •
          (markedKernelPacketAt st u0 x).nativeColumn j)) Htest
      exact H'.trans (congrArg some Hvalue.symm)
  | mixed j a g c t =>
      rwa [h] at H

def markedKernelChecks : MarkedKernelReply K N → ℕ
  | .empty t | .mixed _ _ _ _ t | .selected _ _ t => t

theorem markedHomogenizeLoop_checks (F : K[X]) (u : Fin N) {m : ℕ}
    (cols : Fin m → Fin N → K[X]) (js : List (Fin m)) (t : ℕ) :
    markedKernelChecks (markedHomogenizeLoop F u cols js t) ≤ t + js.length := by
  induction js generalizing t with
  | nil => simp [markedHomogenizeLoop,markedKernelChecks]
  | cons j js ih =>
    rw [markedHomogenizeLoop]
    dsimp only
    cases h : markedGuard F (cols j u) with
    | zero => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (t+1)
    | unit b => simp [markedKernelChecks]
    | mixed g c => simp [markedKernelChecks]

theorem markedHomogenizeLoop_reduced (F : K[X]) (hm : F.Monic) (hn : F ≠ 1)
    (u : Fin N) {m : ℕ} (cols : Fin m → Fin N → K[X]) (js : List (Fin m)) (t : ℕ)
    (j : ℕ) (v : Fin N → K[X]) (k : ℕ)
    (he : markedHomogenizeLoop F u cols js t = .selected j v k) :
    ∀ a, (v a).natDegree < F.natDegree := by
  induction js generalizing t with
  | nil => simp [markedHomogenizeLoop] at he
  | cons u0 js ih =>
    rw [markedHomogenizeLoop] at he
    dsimp only at he
    cases h : markedGuard F (cols u0 u) with
    | zero => rw [h] at he; exact ih (t+1) he
    | unit b =>
      rw [h] at he
      cases he
      intro a
      exact natDegree_modByMonic_lt _ hm hn
    | mixed g c => rw [h] at he; contradiction

end
end PrimeFieldFactorization.RiemannRoch
