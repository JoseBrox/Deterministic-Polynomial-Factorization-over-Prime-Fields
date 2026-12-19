module

public import FactorizationAlgebra.FaddeevLeverrier

@[expose] public section

namespace PrimeFieldFactorization.ArrayLeverrier
open scoped BigOperators

inductive Op
  | add | mul | neg | inv | natCast
  deriving DecidableEq

abbrev Bill := Op → ℕ
def addBill (a b : Bill) : Bill := fun k => a k + b k
def zeroBill : Bill := fun _ => 0
def oneBill (k : Op) : Bill := fun l => if l = k then 1 else 0
def scaleBill (n : ℕ) (b : Bill) : Bill := fun l => n * b l

structure Rated (A : Type*) where
  value : A
  bill : Bill

/-- All tabs are materialized as bounded machine arrays (Lean Vector).
Combining bills only traverses the resulting cells, not the field program. -/
def tab {A : Type*} {n : ℕ} (f : Fin n → Rated A) : Rated (Vector A n) :=
  let cells := Vector.ofFn f
  ⟨cells.map Rated.value, fun k => (cells.toList.map (fun v => v.bill k)).sum⟩

theorem tab_val {A : Type*} {n : ℕ} (f : Fin n → Rated A) (i : Fin n) :
    (tab f).value.get i = (f i).value := by
  change ((Vector.ofFn f).map Rated.value)[i.val] = _
  simp only [Vector.getElem_map, Vector.getElem_ofFn]

theorem sum_const_ofFn {n : ℕ} (f : Fin n → ℕ) (v : ℕ) (h : ∀ i, f i = v) :
    (List.ofFn f).sum = n*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, h 0, ih _ (fun i => h i.succ), Nat.succ_mul, Nat.add_comm]

theorem tab_bill {A : Type*} {n : ℕ} (f : Fin n → Rated A) (v : Bill)
    (h : ∀ i, (f i).bill = v) :
    (tab f).bill = scaleBill n v := by
  funext k
  change (((Vector.ofFn f).toList.map (fun r => r.bill k)).sum) = n*v k
  rw [Vector.toList_ofFn, List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map]
  exact sum_const_ofFn _ _ (fun i => congrFun (h i) k)

variable {K : Type*} [Field K]

def sAdd (a b : Rated K) : Rated K :=
  ⟨a.value + b.value, addBill (addBill a.bill b.bill) (oneBill .add)⟩

def sMul (a b : K) : Rated K := ⟨a*b, oneBill .mul⟩

def sumExec {I : Type*} (is : List I) (f : I → Rated K) : Rated K :=
  is.foldl (fun a i => sAdd a (f i)) ⟨0, zeroBill⟩

theorem sumFold_value {I : Type*} (is : List I) (f : I → Rated K) (z : Rated K) :
    (is.foldl (fun a i => sAdd a (f i)) z).value =
      z.value + (is.map (fun i => (f i).value)).sum := by
  induction is generalizing z with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp [sAdd, add_assoc]

theorem sumExec_value {I : Type*} (is : List I) (f : I → Rated K) :
    (sumExec is f).value = (is.map (fun i => (f i).value)).sum := by
  simp [sumExec, sumFold_value]

theorem sumFold_bill {I : Type*} (is : List I) (f : I → Rated K) (z : Rated K)
    (v : Bill) (h : ∀ i, (f i).bill = v) :
    (is.foldl (fun a i => sAdd a (f i)) z).bill =
      addBill z.bill (scaleBill is.length (addBill v (oneBill .add))) := by
  induction is generalizing z with
  | nil =>
    funext k
    simp [addBill, scaleBill]
  | cons i is ih =>
    rw [List.foldl_cons, ih _]
    funext k
    simp only [sAdd, h i, addBill, scaleBill, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sumExec_bill {I : Type*} (is : List I) (f : I → Rated K) (v : Bill)
    (h : ∀ i, (f i).bill = v) :
    (sumExec is f).bill = scaleBill is.length (addBill v (oneBill .add)) := by
  rw [sumExec, sumFold_bill _ _ _ _ h]
  funext k
  simp [addBill, zeroBill]

abbrev RowsArray (K : Type*) (b : ℕ) := Vector (Vector K b) b

def readMat {b : ℕ} (M : RowsArray K b) : Matrix (Fin b) (Fin b) K :=
  fun i j => (M.get i).get j

def writeMat {b : ℕ} (M : Matrix (Fin b) (Fin b) K) : RowsArray K b :=
  Vector.ofFn fun i => Vector.ofFn fun j => M i j

omit [Field K] in
theorem read_write {b : ℕ} (M : Matrix (Fin b) (Fin b) K) :
    readMat (writeMat M) = M := by
  ext i j
  change ((Vector.ofFn fun i => Vector.ofFn fun j => M i j)[i.val])[j.val] = _
  simp only [Vector.getElem_ofFn]

def denseMul {b : ℕ} (M N : RowsArray K b) : Rated (RowsArray K b) :=
  tab fun i => tab fun j => sumExec (List.finRange b) fun k =>
    sMul ((M.get i).get k) ((N.get k).get j)

def mulBill (b : ℕ) : Bill := scaleBill (b*b*b) (addBill (oneBill .mul) (oneBill .add))

theorem denseMul_read {b : ℕ} (M N : RowsArray K b) :
    readMat (denseMul M N).value = readMat M * readMat N := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [readMat, denseMul, tab_val, sumExec_value, sMul]
  have H : (List.finRange b).toFinset = Finset.univ := by ext k; simp
  rw [← H]
  exact (List.sum_toFinset _ (List.nodup_finRange b)).symm

theorem denseMul_bill {b : ℕ} (M N : RowsArray K b) :
    (denseMul M N).bill = mulBill b := by
  rw [denseMul, tab_bill _ (scaleBill b (scaleBill b (addBill (oneBill .mul) (oneBill .add))))]
  · funext k
    simp [scaleBill, mulBill, Nat.mul_assoc]
  · intro i
    apply tab_bill
    intro j
    rw [sumExec_bill _ _ (oneBill .mul) (fun _ => rfl)]
    simp

def denseTrace {b : ℕ} (M : RowsArray K b) : Rated K :=
  sumExec (List.finRange b) fun i => ⟨(M.get i).get i, zeroBill⟩

theorem denseTrace_read {b : ℕ} (M : RowsArray K b) :
    (denseTrace M).value = (readMat M).trace := by
  simp only [denseTrace, sumExec_value, Matrix.trace, Matrix.diag, readMat]
  have H : (List.finRange b).toFinset = Finset.univ := by ext k; simp
  rw [← H]
  exact (List.sum_toFinset _ (List.nodup_finRange b)).symm

theorem denseTrace_bill {b : ℕ} (M : RowsArray K b) :
    (denseTrace M).bill = scaleBill b (oneBill .add) := by
  rw [denseTrace, sumExec_bill _ _ zeroBill (fun _ => rfl)]
  funext k
  simp [scaleBill, addBill, zeroBill]


def diagonalEdit {b : ℕ} (M : RowsArray K b) (c : K) :
    Rated (RowsArray K b) :=
  tab fun i =>
    let row := M.get i
    ⟨row.set i.val (row.get i+c) i.isLt, oneBill .add⟩

theorem diagonalEdit_read {b : ℕ} (M : RowsArray K b) (c : K) :
    readMat (diagonalEdit M c).value = readMat M + c • (1 : SqMat b K) := by
  ext i j
  change ((tab fun i => (⟨(M.get i).set i.val ((M.get i).get i+c) i.isLt, oneBill .add⟩ :
    Rated (Vector K b))).value.get i).get j = _
  rw [tab_val]
  change ((M.get i).set i.val ((M.get i).get i+c) i.isLt)[j.val] = _
  rw [Vector.getElem_set]
  by_cases h : i = j
  · subst j
    simp [readMat, Vector.get]
  · have hh : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [readMat, Vector.get, h, hh]
    rfl

theorem diagonalEdit_bill {b : ℕ} (M : RowsArray K b) (c : K) :
    (diagonalEdit M c).bill = scaleBill b (oneBill .add) :=
  tab_bill _ _ (fun _ => rfl)

def scalarBill : Bill :=
  addBill (oneBill .natCast) (addBill (oneBill .inv) (addBill (oneBill .neg) (oneBill .mul)))

def scalarExec (k : ℕ) (tr : K) : Rated K :=
  let v : K := k
  let i := v⁻¹
  let z := -i
  ⟨z*tr, scalarBill⟩

def stepBill (b : ℕ) : Bill :=
  addBill (mulBill b) (addBill (scaleBill b (oneBill .add))
    (addBill scalarBill (scaleBill b (oneBill .add))))

structure State (K : Type*) (b k : ℕ) where
  mat : RowsArray K b
  coeff : Vector K (k+1)
  bill : Bill

/-- Literal retained state: materialize D once, read its trace once, write
one diagonal addition per row, and push one coefficient. -/
def run {b : ℕ} (M : RowsArray K b) : (k : ℕ) → State K b k
  | 0 => ⟨writeMat 1, Vector.singleton 1, zeroBill⟩
  | k+1 =>
      let old := run M k
      let D := denseMul M old.mat
      let tr := denseTrace D.value
      let c := scalarExec (k+1) tr.value
      let nxt := diagonalEdit D.value c.value
      ⟨nxt.value, old.coeff.push c.value,
        addBill old.bill (addBill D.bill (addBill tr.bill (addBill c.bill nxt.bill)))⟩

theorem run_bill {b : ℕ} (M : RowsArray K b) (k : ℕ) :
    (run M k).bill = scaleBill k (stepBill b) := by
  induction k with
  | zero =>
    funext l
    simp [run, zeroBill, scaleBill]
  | succ k ih =>
    simp only [run, ih, denseMul_bill, denseTrace_bill, scalarExec, diagonalEdit_bill]
    funext l
    change k * stepBill b l + stepBill b l = (k+1) * stepBill b l
    rw [Nat.succ_mul]

theorem run_matrix {b : ℕ} (M : RowsArray K b) (k : ℕ) :
    readMat (run M k).mat = (faddeev (readMat M) k).1 := by
  induction k with
  | zero => simp [run, read_write, faddeev]
  | succ k ih =>
    simp only [run, diagonalEdit_read]
    change readMat (denseMul M (run M k).mat).value +
      flScalar (k+1) ((denseTrace (denseMul M (run M k).mat).value).value) • 1 = _
    rw [denseTrace_read, denseMul_read, ih]
    rfl

theorem run_coeff {b : ℕ} (M : RowsArray K b) (k i : ℕ) (hi : i ≤ k) :
    (run M k).coeff[i] = (faddeev (readMat M) k).2 i := by
  induction k with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases h : i = k+1
    · subst i
      change ((run M k).coeff.push
        (scalarExec (k+1) (denseTrace (denseMul M (run M k).mat).value).value).value)[k+1] = _
      rw [Vector.getElem_push_eq]
      change flScalar (k+1) (denseTrace (denseMul M (run M k).mat).value).value = _
      rw [denseTrace_read, denseMul_read, run_matrix]
      simp only [faddeev, ite_true]
    · have hsmall : i < k+1 := by omega
      change ((run M k).coeff.push
        (scalarExec (k+1) (denseTrace (denseMul M (run M k).mat).value).value).value)[i] = _
      rw [Vector.getElem_push_lt hsmall, ih (by omega)]
      simp only [faddeev, ite_eq_right h]

/-- Compute all b+1 ascending coefficients together, then reverse once.
Following reads don't recur through the state machine. -/
def coefficients {b : ℕ} (M : RowsArray K b) : Rated (Vector K (b+1)) :=
  let final := run M b
  ⟨final.coeff.reverse, final.bill⟩

theorem coefficients_read {b : ℕ} (M : RowsArray K b) (i : Fin (b+1)) :
    (coefficients M).value.get i = faddeevCoeff (readMat M) i.val := by
  have H : i.val ≤ b := by omega
  change (run M b).coeff.reverse[i.val] = _
  rw [Vector.getElem_reverse]
  change (run M b).coeff[b-i.val] = _
  rw [run_coeff M b (b-i.val) (by omega)]
  simp [faddeevCoeff,H]

theorem coefficients_counts {b : ℕ} (M : RowsArray K b) :
    let a := (coefficients M).bill
    a .add = b^4+2*b^2 ∧ a .mul = b^4+b ∧
      a .neg = b ∧ a .inv = b ∧ a .natCast = b := by
  dsimp only [coefficients]
  rw [run_bill]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [stepBill, mulBill, scalarBill, oneBill, scaleBill, addBill] <;> ring


/-- Port view of a single materialized run from the old matrix input type.
The closure retains the vector, not the recurrence. -/
def retainCoeff {b : ℕ} (M : SqMat b K) : ℕ → K :=
  let v := (coefficients (writeMat M)).value
  fun i => if h : i < b+1 then v.get ⟨i,h⟩ else 0

theorem retainCoeff_eq {b : ℕ} (M : SqMat b K) :
    retainCoeff M = faddeevCoeff M := by
  funext i
  by_cases h : i < b+1
  · have H := coefficients_read (writeMat M) ⟨i,h⟩
    rw [read_write] at H
    simpa only [retainCoeff, dite_eq_left h] using H
  · have H : ¬ i ≤ b := by omega
    simp [retainCoeff,faddeevCoeff,H]

section Controls
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private def test (A : SqMat b (ZMod 11)) :
    List (ZMod 11) × List ℕ :=
  let out := coefficients (writeMat A)
  (out.value.toList, [.add,.mul,.neg,.inv,.natCast].map out.bill)

example : test (1 : SqMat 0 (ZMod 11)) = ([1],[0,0,0,0,0]) := by decide
end Controls

end PrimeFieldFactorization.ArrayLeverrier
