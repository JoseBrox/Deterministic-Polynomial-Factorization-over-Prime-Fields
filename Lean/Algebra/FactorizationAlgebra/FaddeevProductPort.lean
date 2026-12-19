module

public import FactorizationAlgebra.ArrayFaddeevCost

@[expose] public section

namespace PrimeFieldFactorization.ArrayLeverrier

variable {K : Type*} [Field K] {b : ℕ}

abbrev ProductExec (K : Type*) (b : ℕ) :=
  RowsArray K b → RowsArray K b → Rated (RowsArray K b)

/-- A replacement can be used only with this exact semantic contract.
Actual backend operation receipts and their bounds are separate fields. -/
def ProductCorrect (prod : ProductExec K b) : Prop :=
  ∀ A B, readMat (prod A B).value = readMat A * readMat B

def ProductCap (prod : ProductExec K b) (cap : Bill) : Prop :=
  ∀ A B op, (prod A B).bill op ≤ cap op

def scalarRound (b : ℕ) : Bill :=
  addBill (scaleBill b (oneBill .add))
    (addBill scalarBill (scaleBill b (oneBill .add)))

structure HookState (K : Type*) (b k : ℕ) where
  state : State K b k
  products : Vector Bill k

/-- Bounded materialized array machine, with a receipt pushed exactly at
each literal backend call. No charpoly or complexity theorem is assumed. -/
def runHook (prod : ProductExec K b) (M : RowsArray K b) :
    (k : ℕ) → HookState K b k
  | 0 => ⟨run M 0,#v[]⟩
  | k+1 =>
      let old := runHook prod M k
      let D := prod M old.state.mat
      let tr := denseTrace D.value
      let c := scalarExec (k+1) tr.value
      let nxt := diagonalEdit D.value c.value
      ⟨⟨nxt.value, old.state.coeff.push c.value,
        addBill old.state.bill (addBill D.bill (addBill tr.bill (addBill c.bill nxt.bill)))⟩,
        old.products.push D.bill⟩

def summarize {k : ℕ} (entries : Vector Bill k) (op : Op) : ℕ :=
  (entries.toList.map (fun h => h op)).sum

theorem summarize_push {k : ℕ} (entries : Vector Bill k) (bill : Bill) (op : Op) :
    summarize (entries.push bill) op = summarize entries op + bill op := by
  simp [summarize, Vector.toList_push, List.sum_append]

theorem runHook_receipt (prod : ProductExec K b) (M : RowsArray K b)
    (k : ℕ) (op : Op) :
    (runHook prod M k).state.bill op =
      summarize (runHook prod M k).products op + k * scalarRound b op := by
  induction k with
  | zero => simp [runHook, run, summarize, zeroBill]
  | succ k ih =>
    simp only [runHook, addBill, denseTrace_bill, scalarExec, diagonalEdit_bill,
      summarize_push, ih, Nat.succ_mul]
    change _ = _ + (_ + (_ + (_ + _)))
    simp only [scalarRound, addBill]
    omega

theorem runHook_cap (prod : ProductExec K b) (cap : Bill) (ok : ProductCap prod cap)
    (M : RowsArray K b) (k : ℕ) (op : Op) :
    summarize (runHook prod M k).products op ≤ k * cap op := by
  induction k with
  | zero => simp [runHook, summarize]
  | succ k ih =>
    rw [runHook, summarize_push, Nat.succ_mul]
    exact Nat.add_le_add ih (ok _ _ _)

omit [Field K] in
theorem readMat_injective {b : ℕ} :
    Function.Injective (readMat (K := K) (b := b)) := by
  intro A B h
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩

/-- Proof consumes only actual backend read equality; no assumed
assertion about the product's runtime or its array representation costs. -/
theorem hook_payload (prod : ProductExec K b) (ok : ProductCorrect prod)
    (M : RowsArray K b) (k : ℕ) :
    (runHook prod M k).state.mat = (run M k).mat ∧
      (runHook prod M k).state.coeff = (run M k).coeff := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have H : (prod M (runHook prod M k).state.mat).value =
        (denseMul M (run M k).mat).value := by
      apply readMat_injective
      rw [ok, denseMul_read, ih.1]
    constructor <;> simp only [runHook, run, H, ih.2]

structure HookResult (K : Type*) (b : ℕ) where
  coeff : Vector K (b+1)
  productReceipts : Vector Bill b
  bill : Bill

def collectHook (prod : ProductExec K b) (M : RowsArray K b) : HookResult K b :=
  let out := runHook prod M b
  ⟨out.state.coeff.reverse,out.products,out.state.bill⟩

theorem collectHook_coeff (prod : ProductExec K b) (ok : ProductCorrect prod)
    (M : RowsArray K b) :
    (collectHook prod M).coeff = (coefficients M).value := by
  simp [collectHook, coefficients, (hook_payload prod ok M b).2]

theorem collectHook_bound (prod : ProductExec K b) (cap : Bill)
    (ok : ProductCap prod cap) (M : RowsArray K b) (op : Op) :
    (collectHook prod M).bill op ≤ b * cap op + b * scalarRound b op := by
  change (runHook prod M b).state.bill op ≤ _
  rw [runHook_receipt]
  exact Nat.add_le_add_right (runHook_cap prod cap ok M b op) _


structure CallReceipt (b : ℕ) where
  answer : Option ℕ
  tried : List (ℕ × Vector Bill b)
  bill : Bill

/-- Literal short-circuit shape of the caller: one prepared matrix per
attempted parameter; test consumes its already-materialized coefficients.
Matrix preparation and the test itself are outside this FL receipt. -/
def searchHook (prod : ProductExec K b)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) :
    List ℕ → CallReceipt b
  | [] => ⟨none,[],zeroBill⟩
  | t::ts =>
      let q := collectHook prod (make t)
      if test q.coeff then ⟨some t,[(t,q.productReceipts)],q.bill⟩
      else
        let r := searchHook prod make test ts
        ⟨r.answer,(t,q.productReceipts)::r.tried,addBill q.bill r.bill⟩

theorem searchHook_prefix (prod : ProductExec K b)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) (ts : List ℕ) :
    ((searchHook prod make test ts).tried.map Prod.fst).IsPrefix ts := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    dsimp only [searchHook]
    split
    · exact ⟨ts,rfl⟩
    · obtain ⟨suffix,hs⟩ := ih
      exact ⟨suffix,congrArg (t::·) hs⟩


/-- The accounting scan has the same visited-candidate semantics as the
existing first-certified-test consumer, not an eager evaluation of b³+1
matrices. The actual scalar guard remains a separately certified function. -/
theorem searchHook_choice_count (prod : ProductExec K b)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) (ts : List ℕ) :
    let out := searchHook prod make test ts
    (out.answer,out.tried.length) =
      firstCertifiedTestCounted (fun t => test (collectHook prod (make t)).coeff = true) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : test (collectHook prod (make t)).coeff = true
    · simp [searchHook,firstCertifiedTestCounted,h]
    · simp [searchHook,firstCertifiedTestCounted,h,← ih]

def CallReceipt.issuedMatrices (out : CallReceipt b) : ℕ :=
  (out.tried.flatMap (fun x => x.2.toList)).length

theorem CallReceipt.issuedMatrices_eq (out : CallReceipt b) :
    out.issuedMatrices = out.tried.length * b := by
  unfold CallReceipt.issuedMatrices
  let l := out.tried
  change (l.flatMap (fun x => x.2.toList)).length = l.length*b
  clear_value l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, Vector.length_toList, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

def spentProducts (out : CallReceipt b) (op : Op) : ℕ :=
  (out.tried.map (fun x => summarize x.2 op)).sum

theorem searchHook_receipt (prod : ProductExec K b)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) (ts : List ℕ) (op : Op) :
    let out := searchHook prod make test ts
    out.bill op = spentProducts out op + out.tried.length * b * scalarRound b op := by
  induction ts with
  | nil => simp [searchHook,spentProducts,zeroBill]
  | cons t ts ih =>
    dsimp only [searchHook]
    split
    · simpa [collectHook, spentProducts] using runHook_receipt prod (make t) b op
    · simp only [spentProducts, List.map_cons, List.sum_cons, List.length_cons, addBill,
        collectHook, runHook_receipt, ih, Nat.succ_mul]
      ring

theorem searchHook_budget (prod : ProductExec K b) (cap : Bill) (ok : ProductCap prod cap)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) (ts : List ℕ) (op : Op) :
    let out := searchHook prod make test ts
    out.bill op ≤ (out.tried.length*b) * (cap op + scalarRound b op) := by
  induction ts with
  | nil => simp [searchHook,zeroBill]
  | cons t ts ih =>
    dsimp only [searchHook]
    have H := collectHook_bound prod cap ok (make t) op
    rw [← Nat.mul_add] at H
    split
    · simpa using H
    · simp only [addBill, List.length_cons, Nat.succ_mul]
      rw [Nat.add_mul, Nat.add_comm ((searchHook prod make test ts).tried.length*b *
        (cap op + scalarRound b op))]
      exact Nat.add_le_add H ih

/-- Literal public enumeration has b³+1 candidate parameters. Geometric
or safeguard tests may stop earlier; all earlier attempts are charged. -/
theorem publicSchedule_bound (prod : ProductExec K b) (cap : Bill) (ok : ProductCap prod cap)
    (make : ℕ → RowsArray K b) (test : Vector K (b+1) → Bool) (op : Op) :
    let out := searchHook prod make test (List.range (b^3+1))
    out.issuedMatrices ≤ (b^3+1)*b ∧
      out.bill op ≤ ((b^3+1)*b) * (cap op + scalarRound b op) := by
  dsimp only
  let out := searchHook prod make test (List.range (b^3+1))
  have H := (searchHook_prefix prod make test (List.range (b^3+1))).length_le
  have E : out.tried.length ≤ b^3+1 := by simpa [out] using H
  refine ⟨?_,?_⟩
  · rw [CallReceipt.issuedMatrices_eq]
    exact Nat.mul_le_mul_right _ E
  · exact Nat.le_trans (searchHook_budget prod cap ok make test _ op)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ E))



/-- Explicit caller-facing arithmetic tariff, not a bit compiler. Each
specified operation rate must already account for its own implementation.
No cost for array motion, external test, or construction is inserted here. -/
def weighted (rates : Op → ℕ) (bill : Bill) : ℕ :=
  rates .add * bill .add + rates .mul * bill .mul +
    rates .neg * bill .neg + rates .inv * bill .inv +
    rates .natCast * bill .natCast

theorem scalarRound_weighted (rates : Op → ℕ) (b : ℕ) :
    weighted rates (scalarRound b) =
      2*b*rates .add + rates .mul + rates .neg + rates .inv + rates .natCast := by
  simp [weighted,scalarRound,scalarBill,addBill,scaleBill,oneBill]
  ring

theorem weighted_public_bound (prod : ProductExec K b) (cap : Bill)
    (ok : ProductCap prod cap) (make : ℕ → RowsArray K b)
    (test : Vector K (b+1) → Bool) (rates : Op → ℕ) :
    weighted rates (searchHook prod make test (List.range (b^3+1))).bill ≤
      ((b^3+1)*b) * (weighted rates cap +
        (2*b*rates .add + rates .mul + rates .neg + rates .inv + rates .natCast)) := by
  rw [← scalarRound_weighted]
  let q := (b^3+1)*b
  have H (op : Op) := (publicSchedule_bound prod cap ok make test op).2
  calc
    _ ≤ weighted rates (fun op => q * (cap op + scalarRound b op)) := by
      unfold weighted
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (H .add)) (Nat.mul_le_mul_left _ (H .mul)))
        (Nat.mul_le_mul_left _ (H .neg))) (Nat.mul_le_mul_left _ (H .inv)))
        (Nat.mul_le_mul_left _ (H .natCast))
    _ = _ := by unfold weighted; change _ = q * _; ring

/-- Concrete naive backend is checked independently of any proposed fast
replacement. The replacement needs its own implementation, correctness,
per-call charge, and a sequential model if a bit estimate is desired. -/
theorem naiveProductCorrect : ProductCorrect (denseMul (K := K) (b := b)) :=
  denseMul_read

theorem naiveProductCap : ProductCap (denseMul (K := K) (b := b)) (mulBill b) :=
  fun A B op => Nat.le_of_eq (congrFun (denseMul_bill A B) op)

section Controls
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private def offer (t : ℕ) : RowsArray (ZMod 11) 2 :=
  writeMat (if t=0 then !![2,0;0,2] else !![2,1;0,3])
private def matchSix (a : Vector (ZMod 11) (2+1)) : Bool := decide (a.get 0 = 6)
private def testReceipt := searchHook denseMul offer matchSix (List.range 9)
end Controls

end PrimeFieldFactorization.ArrayLeverrier
