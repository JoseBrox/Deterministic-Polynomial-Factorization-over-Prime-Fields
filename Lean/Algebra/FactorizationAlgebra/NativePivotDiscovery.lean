module

public import FactorizationAlgebra.NativeKernelEmitter

@[expose] public section

namespace PrimeFieldFactorization.NativeKernel
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- Greedy native-column scan. The working matrix is the actual row-update
state, not an external rank predicate. Selected pivot rows are never
reused; each accepted column causes exact Gauss–Jordan row updates. -/
def discoverLoop (A : Matrix (Fin n) (Fin n) K)
    (rs cs : List (Fin n)) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => (rs.reverse, cs.reverse)
  | j :: js =>
    let pred (r : Fin n) : Bool := decide (r ∉ rs) && decide (A r j ≠ 0)
    match (List.finRange n).find? pred with
    | none => discoverLoop A rs cs js
    | some r =>
      let S := rowStep (RowOp.scale r (A r j)⁻¹) A
      let fresh := ((List.finRange n).filter (· ≠ r)).map
        (fun i => RowOp.shear i r (-S i j))
      discoverLoop (replayRows fresh S) (r::rs) (j::cs) js

def discoverPivots (A : Matrix (Fin n) (Fin n) K) : List (Fin n) × List (Fin n) :=
  discoverLoop A [] [] (List.finRange n)

def complement (xs : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (· ∉ xs)

def permutationSlots (fallback : Fin n) (xs : List (Fin n)) (p : ℕ) :
    Fin p ⊕ Fin (n-p) → Fin n
  | .inl i => xs.getD i.val fallback
  | .inr i => (complement xs).getD i.val fallback

def scanBijective (u : Fin a ⊕ Fin b → Fin n) : Bool :=
  ((indices a b).all fun i => (indices a b).all fun j => decide (u i = u j → i = j)) &&
  ((List.finRange n).all fun i => (indices a b).any fun j => decide (u j = i))

private theorem scanBijective_spec (u : Fin a ⊕ Fin b → Fin n) :
    scanBijective u = true ↔ Function.Bijective u := by
  simp only [scanBijective, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    mem_indices, List.mem_finRange, decide_eq_true_eq, true_implies, true_and,
    Function.Bijective, Function.Injective, Function.Surjective]

/-- Successful packet records native coordinates, the checked normalized
replay script, and the basis on pivot/free coordinates. -/
structure DiscoveredKernel (K : Type*) (n : ℕ) where
  pivots : ℕ
  rowMap : Rows pivots (n-pivots) → Fin n
  colMap : Cols pivots (n-pivots) → Fin n
  script : List (RowOp K (Rows pivots (n-pivots)))
  basis : Fin (n-pivots) → Cols pivots (n-pivots) → K

/-- Discover columns from A, check the exact relabelling, and obtain an
independent normalized transcript using the old native checker on the
reordered original matrix. It deliberately does not trust a cached RREF. -/
def discoverKernel (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n) :
    Option (DiscoveredKernel K n) := do
  let rc := discoverPivots A
  let p := rc.2.length
  let zero : Fin n := ⟨0, hn⟩
  let r := permutationSlots zero rc.1 p
  let c := permutationSlots zero rc.2 p
  if scanBijective r && scanBijective c then
    let B : Matrix (Rows p (n-p)) (Cols p (n-p)) K := fun i j => A (r i) (c j)
    (findRowScript B (List.finRange p)).bind (fun ops =>
      (emitKernel B ops).map (fun b => ⟨p,r,c,ops,b⟩))
  else none

omit [DecidableEq K] in
private theorem relabel_kernel {p : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (r : Rows p (n-p) → Fin n) (c : Cols p (n-p) → Fin n)
    (hr : Function.Bijective r) (hc : Function.Bijective c) (x : Fin n → K) :
    (Matrix.of (fun i j => A (r i) (c j))).mulVec (x ∘ c) = 0 ↔ A.mulVec x = 0 := by
  classical
  let e := Equiv.ofBijective c hc
  have E (i : Rows p (n-p)) :
      (Matrix.of (fun i j => A (r i) (c j))).mulVec (x ∘ c) i = A.mulVec x (r i) := by
    change (∑ j, A (r i) (c j) * x (c j)) = ∑ j, A (r i) j * x j
    exact e.sum_comp (fun j => A (r i) j * x j)
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := hr.2 j
    rw [← E]
    exact congrFun h i
  · intro h
    funext i
    rw [E]
    exact congrFun h (r i)

theorem discoverKernel_exact (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n)
    (out : DiscoveredKernel K n) (ok : discoverKernel A hn = some out) :
    Function.Bijective out.rowMap ∧ Function.Bijective out.colMap ∧
      (∀ j k, out.basis j (.inr k) = if k = j then 1 else 0) ∧
      ∀ x : Fin n → K, A.mulVec x = 0 ↔
        ∃! c : Fin (n-out.pivots) → K, x ∘ out.colMap = ∑ j, c j • out.basis j := by
  let rc := discoverPivots A
  let p := rc.2.length
  let r := permutationSlots ⟨0,hn⟩ rc.1 p
  let c := permutationSlots ⟨0,hn⟩ rc.2 p
  let B : Matrix (Rows p (n-p)) (Cols p (n-p)) K := fun i j => A (r i) (c j)
  change (if scanBijective r && scanBijective c then
      (findRowScript B (List.finRange p)).bind (fun ops =>
        (emitKernel B ops).map (fun b => ⟨p,r,c,ops,b⟩)) else none) = some out at ok
  by_cases g : (scanBijective r && scanBijective c) = true
  · have hg : scanBijective r = true ∧ scanBijective c = true := by
      simpa only [Bool.and_eq_true] using g
    have hr := (scanBijective_spec r).mp hg.1
    have hc := (scanBijective_spec c).mp hg.2
    rw [ite_eq_left g] at ok
    cases hs : findRowScript B (List.finRange p) with
    | none => simp [hs] at ok
    | some ops =>
      cases hb : emitKernel B ops with
      | none => simp [hs,hb] at ok
      | some b =>
        have ho : (⟨p,r,c,ops,b⟩ : DiscoveredKernel K n) = out := by
          simpa [hs,hb] using ok
        subst out
        have E := emitKernel_exact B ops b hb
        refine ⟨hr,hc,E.2.1,fun x => ?_⟩
        exact (relabel_kernel A r c hr hc x).symm.trans (E.2.2 (x ∘ c))
  · simp [g] at ok



section Fixture
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F₅ := ZMod 5

private def nativeFrobFixture : Matrix (Fin 3) (Fin 3) F₅ := !![0,3,4;0,3,4;0,0,0]

private def serialize (r : DiscoveredKernel F₅ n) :
    ℕ × List (Fin n) × List (Fin n) × List (List F₅) :=
  (r.pivots, (indices r.pivots (n-r.pivots)).map r.rowMap,
    (indices r.pivots (n-r.pivots)).map r.colMap,
    (List.finRange (n-r.pivots)).map (fun j => (indices r.pivots (n-r.pivots)).map (r.basis j)))


example : (discoverKernel (0 : Matrix (Fin 2) (Fin 2) F₅) (by decide)).map serialize =
    some (0,[0,1],[0,1],[[1,0],[0,1]]) := by decide

end Fixture

end PrimeFieldFactorization.NativeKernel
