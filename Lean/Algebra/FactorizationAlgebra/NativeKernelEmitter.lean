module

public import FactorizationAlgebra.BerlekampSplitReduction

@[expose] public section

namespace PrimeFieldFactorization.NativeKernel

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Row operations use only runtime coefficients; zero scaling and equal-row
shears are explicitly interpreted as no-ops. -/
inductive RowOp (K I : Type*)
  | swap (r s : I)
  | scale (r : I) (a : K)
  | shear (dst src : I) (a : K)

def rowStep {I J : Type*} [DecidableEq I] [DecidableEq K]
    (o : RowOp K I) (A : Matrix I J K) : Matrix I J K :=
  match o with
  | .swap r s => fun i j => A (if i = r then s else if i = s then r else i) j
  | .scale r a => fun i j => if i = r ∧ a ≠ 0 then a * A i j else A i j
  | .shear r s a => fun i j => if i = r ∧ r ≠ s then A i j + a * A s j else A i j

theorem rowStep_kernel {I J : Type*} [DecidableEq I] [DecidableEq K] [Fintype J]
    (o : RowOp K I) (A : Matrix I J K) (x : J → K) :
    (rowStep o A).mulVec x = 0 ↔ A.mulVec x = 0 := by
  let L : I → K := A.mulVec x
  have C : ∀ i, L i = ∑ j, A i j * x j := fun _ => rfl
  change _ ↔ L = 0
  cases o with
  | swap r s =>
    let σ (i : I) := if i = r then s else if i = s then r else i
    have H (i : I) : (rowStep (.swap r s) A).mulVec x i = L (σ i) := rfl
    have hσ (i : I) : σ (σ i) = i := by
      by_cases rs : r = s
      · subst s; by_cases h : i = r <;> simp [σ, h]
      · by_cases hr : i = r
        · subst i; simp [σ, Ne.symm rs]
        · by_cases hs : i = s
          · subst i; simp [σ, Ne.symm rs]
          · simp [σ, hr, hs]
    constructor
    · intro h
      funext i
      have E := congrFun h (σ i)
      simpa [H, hσ] using E
    · intro h
      funext i
      simp [H, h]
  | scale r a =>
    have H (i : I) : (rowStep (.scale r a) A).mulVec x i =
        if i = r ∧ a ≠ 0 then a * L i else L i := by
      change (∑ j, (rowStep (.scale r a) A) i j * x j) = _
      by_cases h : i = r ∧ a ≠ 0
      · simp [rowStep, h, C, mul_assoc, Finset.mul_sum]
      · simp [rowStep, h, C]
    constructor
    · intro h
      funext i
      have E := congrFun h i
      rw [H] at E
      by_cases hc : i = r ∧ a ≠ 0
      · exact (mul_eq_zero.mp (by simpa [hc] using E)).resolve_left hc.2
      · simpa [hc] using E
    · intro h
      funext i
      simp [H, h]
  | shear r s a =>
    have H (i : I) : (rowStep (.shear r s a) A).mulVec x i =
        if i = r ∧ r ≠ s then L i + a * L s else L i := by
      change (∑ j, (rowStep (.shear r s a) A) i j * x j) = _
      by_cases h : i = r ∧ r ≠ s
      · simp [rowStep, h, C, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      · simp [rowStep, h, C]
    constructor
    · intro h
      have hs : L s = 0 := by
        have E := congrFun h s
        rw [H, ite_eq_right (by rintro ⟨e,ne⟩; exact ne e.symm)] at E
        exact E
      funext i
      have E := congrFun h i
      simpa [H, hs] using E
    · intro h
      funext i
      simp [H, h]

def replayRows {I J : Type*} [DecidableEq I] [DecidableEq K]
    (ops : List (RowOp K I)) (A : Matrix I J K) : Matrix I J K :=
  ops.foldl (fun A o => rowStep o A) A

theorem replayRows_kernel {I J : Type*} [DecidableEq I] [DecidableEq K] [Fintype J]
    (ops : List (RowOp K I)) (A : Matrix I J K) (x : J → K) :
    (replayRows ops A).mulVec x = 0 ↔ A.mulVec x = 0 := by
  induction ops generalizing A with
  | nil => rfl
  | cons o ops ih =>
    change (replayRows ops (rowStep o A)).mulVec x = 0 ↔ _
    exact (ih (rowStep o A)).trans (rowStep_kernel o A x)


section Block
variable {p f z : ℕ}

abbrev Rows (p z : ℕ) := Fin p ⊕ Fin z
abbrev Cols (p f : ℕ) := Fin p ⊕ Fin f

def freeBlock (R : Matrix (Rows p z) (Cols p f) K) : Matrix (Fin p) (Fin f) K :=
  fun i j => R (.inl i) (.inr j)

def echelon (W : Matrix (Fin p) (Fin f) K) : Matrix (Rows p z) (Cols p f) K :=
  fun r c => match r,c with
    | .inl i,.inl j => if i = j then 1 else 0
    | .inl i,.inr j => W i j
    | .inr _,_ => 0

def indices (a b : ℕ) : List (Fin a ⊕ Fin b) :=
  (List.finRange a).map Sum.inl ++ (List.finRange b).map Sum.inr

theorem mem_indices (i : Fin a ⊕ Fin b) : i ∈ indices a b := by
  cases i <;> simp [indices, List.mem_finRange]

def normalOK [DecidableEq K] (R : Matrix (Rows p z) (Cols p f) K) : Bool :=
  (indices p z).all fun r => (indices p f).all fun c =>
    decide (R r c = echelon (freeBlock R) r c)

theorem normalOK_spec [DecidableEq K] (R : Matrix (Rows p z) (Cols p f) K) :
    normalOK R = true ↔ R = echelon (freeBlock R) := by
  simp only [normalOK, List.all_eq_true, mem_indices, true_implies, decide_eq_true_eq]
  exact ⟨fun h => funext (fun r => funext (h r)), fun h r c => congrFun (congrFun h r) c⟩

def fillFree (W : Matrix (Fin p) (Fin f) K) (c : Fin f → K) : Cols p f → K
  | .inl i => -((List.finRange f).map (fun j => W i j * c j)).sum
  | .inr j => c j

theorem fillFree_left (W : Matrix (Fin p) (Fin f) K) (c : Fin f → K) (i : Fin p) :
    fillFree W c (.inl i) = -(∑ j, W i j * c j) := by
  have E : (List.finRange f).toFinset = Finset.univ := by ext j; simp
  rw [← E, List.sum_toFinset _ (List.nodup_finRange f)]
  rfl

theorem echelon_kernel_iff (W : Matrix (Fin p) (Fin f) K) (x : Cols p f → K) :
    (echelon (z := z) W).mulVec x = 0 ↔
      x = fillFree W (fun j => x (.inr j)) := by
  have top (i : Fin p) :
      (echelon (z := z) W).mulVec x (.inl i) = x (.inl i) + ∑ j, W i j * x (.inr j) := by
    simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, echelon, Finset.sum_ite_eq]
  have bot (i : Fin z) : (echelon (z := z) W).mulVec x (.inr i) = 0 := by
    simp [Matrix.mulVec_apply, dotProduct, echelon]
  constructor
  · intro h
    funext j
    cases j with
    | inr j => rfl
    | inl i =>
      have E := congrFun h (.inl i)
      rw [top] at E
      rw [fillFree_left]
      exact eq_neg_of_add_eq_zero_left E
  · intro h
    funext j
    cases j with
    | inr i => exact bot i
    | inl i =>
      rw [top]
      have E := congrFun h (.inl i)
      rw [fillFree_left] at E
      rw [E, neg_add_cancel]
      rfl

def emittedBasis (W : Matrix (Fin p) (Fin f) K) (j : Fin f) : Cols p f → K
  | .inl i => -W i j
  | .inr k => if k = j then 1 else 0

/-- Canonical pivot positions and free-variable positions are typed into
the output. Actual row operations are replayed; no inverse is supplied. -/
def emitKernel [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K)
    (ops : List (RowOp K (Rows p z))) : Option (Fin f → Cols p f → K) :=
  let R := replayRows ops A
  if normalOK R then some (emittedBasis (freeBlock R)) else none

theorem fillFree_expansion (W : Matrix (Fin p) (Fin f) K) (c : Fin f → K) :
    fillFree W c = ∑ j, c j • emittedBasis W j := by
  funext k
  cases k with
  | inl i =>
    simp [fillFree_left, emittedBasis, Finset.sum_apply, ← Finset.sum_neg_distrib, mul_comm]
  | inr i =>
    simp [fillFree, emittedBasis, Finset.sum_apply, Finset.sum_ite_eq, mul_ite]

theorem emitKernel_exact [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K)
    (ops : List (RowOp K (Rows p z))) (basis : Fin f → Cols p f → K)
    (h : emitKernel A ops = some basis) :
    (∀ j, A.mulVec (basis j) = 0) ∧
    (∀ j k, basis j (.inr k) = if k = j then 1 else 0) ∧
    ∀ x, A.mulVec x = 0 ↔ ∃! c : Fin f → K, x = ∑ j, c j • basis j := by
  let R := replayRows ops A
  let W := freeBlock R
  change (if normalOK R then some (emittedBasis W) else none) = some basis at h
  by_cases g : normalOK R = true
  · have hb : emittedBasis W = basis := by simpa [g] using h
    subst basis
    have H (x : Cols p f → K) : A.mulVec x = 0 ↔ x = fillFree W (fun j => x (.inr j)) := by
      rw [← replayRows_kernel ops]
      change R.mulVec x = 0 ↔ _
      have E : R = echelon W := (normalOK_spec R).mp g
      rw [E, echelon_kernel_iff]
    have coord (c : Fin f → K) (k : Fin f) :
        (∑ j, c j • emittedBasis W j) (.inr k) = c k := by
      rw [← fillFree_expansion]
      rfl
    refine ⟨?_, fun _ _ => rfl, ?_⟩
    · intro j
      apply (H _).mpr
      funext i
      cases i with
      | inl i =>
        rw [fillFree_left]
        simp [emittedBasis, mul_ite]
      | inr i => rfl
    · intro x
      rw [H]
      constructor
      · intro hx
        refine ⟨(fun j => x (.inr j)), hx.trans (fillFree_expansion _ _), ?_⟩
        intro c hc
        funext k
        simpa [coord] using (congrFun hc (.inr k)).symm
      · rintro ⟨c,hc,_⟩
        have E : (fun j => x (.inr j)) = c := by
          funext k
          simpa [coord] using congrFun hc (.inr k)
        rw [E, fillFree_expansion]
        exact hc
  · simp [g] at h


/-- Search the unprocessed rows in a fixed order for the next designated
pivot column. The guarded issuer below refuses if this partition is wrong. -/
def pivotStep [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K) (j : Fin p) :
    Option (List (RowOp K (Rows p z))) :=
  let pred (r : Rows p z) : Bool :=
    let unseen : Bool := match r with
      | .inl k => decide (j.val ≤ k.val)
      | .inr _ => true
    unseen && decide (A r (.inl j) ≠ 0)
  ((indices p z).find? pred).map fun r =>
    let target : Rows p z := .inl j
    let sw : RowOp K (Rows p z) := .swap target r
    let B := rowStep sw A
    let sc : RowOp K (Rows p z) := .scale target (B target (.inl j))⁻¹
    let C := rowStep sc B
    let eliminators := ((indices p z).filter (· ≠ target)).map
      (fun s => RowOp.shear s target (-C s (.inl j)))
    sw :: sc :: eliminators

def findRowScript [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K) :
    List (Fin p) → Option (List (RowOp K (Rows p z)))
  | [] => some []
  | j :: js => do
      let fresh ← pivotStep A j
      let later ← findRowScript (replayRows fresh A) js
      pure (fresh ++ later)

def buildKernel [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K) :
    Option (Fin f → Cols p f → K) := do
  let ops ← findRowScript A (List.finRange p)
  emitKernel A ops

theorem buildKernel_exact [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K)
    (basis : Fin f → Cols p f → K) (h : buildKernel A = some basis) :
    (∀ j, A.mulVec (basis j) = 0) ∧
    (∀ j k, basis j (.inr k) = if k = j then 1 else 0) ∧
    ∀ x, A.mulVec x = 0 ↔ ∃! c : Fin f → K, x = ∑ j, c j • basis j := by
  cases hs : findRowScript A (List.finRange p) with
  | none => simp [buildKernel, hs] at h
  | some ops =>
    exact emitKernel_exact A ops basis (by simpa [buildKernel, hs] using h)


/-- The selected free-coordinate rows of the emitted column matrix form
the identity. The next table stage can use inverse I, without finding
another minor or doing a second solve. -/
theorem buildKernel_free_minor [DecidableEq K] (A : Matrix (Rows p z) (Cols p f) K)
    (basis : Fin f → Cols p f → K) (h : buildKernel A = some basis) :
    (fun i j => basis j (.inr i)) = (1 : Matrix (Fin f) (Fin f) K) := by
  ext i j
  simpa [Matrix.one_apply] using (buildKernel_exact A basis h).2.1 j i

end Block


namespace FrobeniusFixture
open Polynomial

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev K₅ := ZMod 5

-- Audit’s translated h=X³+3X²+3: F−I in monomial coefficient
-- order has rows (0,3,4), (0,3,4), (0,0,0).
-- The pivot coordinate is the x coefficient.
private def ri : Rows 1 2 → Fin 3
  | .inl _ => 0
  | .inr j => j.succ

private def ci : Cols 1 2 → Fin 3
  | .inl _ => 1
  | .inr j => if j = 0 then 0 else 2

def fq : Matrix (Fin 3) (Fin 3) K₅ := !![0,3,4; 0,3,4; 0,0,0]
noncomputable def h : K₅[X] := X^3 + C 3 * X^2 + C 3
noncomputable def x : AdjoinRoot h := AdjoinRoot.root h
private theorem H : x^3 = AdjoinRoot.of h 2 * x^2 + AdjoinRoot.of h 2 := by
  have E := AdjoinRoot.mk_self (f := h)
  simp only [h] at E
  change x^3 + AdjoinRoot.of h 3 * x^2 + AdjoinRoot.of h 3 = 0 at E
  have K : -(AdjoinRoot.of h 3) = AdjoinRoot.of h 2 := by rw [← map_neg]; congr 1
  linear_combination E + x^2 * K + K
private theorem H5 : x^5 = AdjoinRoot.of h 4 * x + AdjoinRoot.of h 3 := by
  let c := AdjoinRoot.of h
  have E4 : x^4 = c 4 * x^2 + c 2 * x + c 4 := by
     calc
       x^4 = x^3*x := by ring
       _ = (c 2*x^2+c 2)*x := by rw [H]
       _ = c 2*x^3+c 2*x := by ring
       _ = _ := by
         rw [H]
         have E : c 2 * c 2 = c 4 := by rw [← map_mul]; congr 1
         linear_combination (x^2 + 1) * E
  calc
    x^5 = x^4*x := by ring
    _ = _ := by
      rw [E4]
      calc
        (c 4*x^2+c 2*x+c 4)*x = c 4*x^3+c 2*x^2+c 4*x := by ring
        _ = _ := by
          rw [H]
          have E : c 4*c 2 = c 3 := by rw [← map_mul]; congr 1
          have F : c 3 + c 2 = 0 := by rw [← map_add]; exact map_zero c
          linear_combination (x^2 + 1) * E + x^2 * F
private theorem H10 : x^10 = x^2 + AdjoinRoot.of h 4 * x + AdjoinRoot.of h 4 := by
  let c := AdjoinRoot.of h
  have E1 : c 4 * c 4 = 1 := by rw [← map_mul]; exact map_one c
  have E2 : c 4 * c 3 + c 4 * c 3 = c 4 := by
    rw [← map_mul, ← map_add]; rfl
  have E3 : c 3 * c 3 = c 4 := by rw [← map_mul]; rfl
  calc
    x^10 = (x^5)^2 := by ring
    _ = _ := by
      rw [H5]
      linear_combination x^2 * E1 + x * E2 + E3
theorem frobeniusFixture_columns (j : Fin 3) :
    (x ^ j.val)^5 - x ^ j.val =
      AdjoinRoot.of h (fq 0 j) +
      AdjoinRoot.of h (fq 1 j) * x +
      AdjoinRoot.of h (fq 2 j) * x^2 := by
  fin_cases j
  · change (x ^ 0)^5 - x^0 = AdjoinRoot.of h 0 + AdjoinRoot.of h 0 * x +
        AdjoinRoot.of h 0 * x^2
    simp
  · change (x ^ 1)^5 - x^1 = AdjoinRoot.of h 3 + AdjoinRoot.of h 3 * x +
        AdjoinRoot.of h 0 * x^2
    rw [pow_one, H5, map_zero, zero_mul, add_zero]
    have E : AdjoinRoot.of h 4 - 1 = AdjoinRoot.of h 3 := by
      rw [← map_one (AdjoinRoot.of h), ← map_sub]; rfl
    linear_combination x*E
  · change (x ^ 2)^5 - x^2 = AdjoinRoot.of h 4 + AdjoinRoot.of h 4 * x +
        AdjoinRoot.of h 0 * x^2
    rw [← pow_mul]
    change x^10 - x^2 = _
    rw [H10, map_zero, zero_mul, add_zero]
    ring

private def af : Matrix (Rows 1 2) (Cols 1 2) K₅ := fun i j => fq (ri i) (ci j)
private def bf : Fin 2 → Cols 1 2 → K₅ :=
  fun j i => match i with
  | .inl _ => if j = 0 then 0 else 2
  | .inr k => if k = j then 1 else 0

def fixtureSerialized (result : Option (Fin 2 → Cols 1 2 → K₅)) :
    Option (List (List K₅)) :=
  result.map (fun b => (List.finRange 2).map (fun j => (indices 1 2).map (b j)))


/-- Kernel regression uses the same successful row operations with the
scale 2 explicitly supplied, independently of implementation of inversion. -/
example : fixtureSerialized
    (emitKernel af [.scale (.inl 0) 2, .shear (.inr 0) (.inl 0) 2]) =
      some [[0,1,0],[2,0,1]] := by decide

private def wrongPartition : Matrix (Rows 1 2) (Cols 1 2) K₅ :=
  fun i j => fq (ri i) (ri j)

example : (buildKernel wrongPartition).isNone = true := by decide
example : (emitKernel af []).isNone = true := by decide

end FrobeniusFixture

end PrimeFieldFactorization.NativeKernel
