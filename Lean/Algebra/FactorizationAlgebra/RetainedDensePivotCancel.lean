module

public import FactorizationAlgebra.RetainedStreamingPivotBank
public import FactorizationAlgebra.RetainedDenseMaskGcd

/-! Literal fixed-width cancellation and one-step refinement of the
streaming pivot bank. The width includes the shift allowance: one must
not use unshifted input width for an arbitrary row of a cancelling column. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DensePivotCancel
open PrimeFieldFactorization
open StreamingPivotBank (Column)

variable {K : Type} [Field K] [DecidableEq K] {q n : ℕ}

abbrev Rows (K : Type) (q n : ℕ) := Fin q → DenseMaskRow K n

noncomputable def reveal (a : Rows K q n) : Column K q := fun i =>
  denseCertificatePolynomial (a i)

def rowNZ (a : DenseMaskRow K n) : Prop := ∃ i, a i ≠ 0

instance (a : DenseMaskRow K n) : Decidable (rowNZ a) := by
  unfold rowNZ
  infer_instance

omit [DecidableEq K] in
theorem rowNZ_exact (a : DenseMaskRow K n) : rowNZ a ↔ denseCertificatePolynomial a ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ hh
    have H := congrArg (fun p : K[X] => p.coeff i.val) hh
    simp [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt] at H
    exact hi H
  · intro hn
    by_contra h
    apply hn
    unfold denseCertificatePolynomial
    apply Finset.sum_eq_zero
    intro i _
    have hi : a i = 0 := by
      by_contra hne
      exact h ⟨i,hne⟩
    simp [hi]

def rowKey (w : Fin q → ℕ) (a : Rows K q n) (i : Fin q) : ℕ :=
  if rowNZ (a i) then q * (denseMaskDegree (a i)+w i) + i.val + 1 else 0

def key (w : Fin q → ℕ) (a : Rows K q n) : ℕ :=
  Finset.univ.sup (rowKey w a)

theorem rowKey_exact (w : Fin q → ℕ) (a : Rows K q n) (i : Fin q) :
    rowKey w a i = shiftedRowKey w (reveal a) i := by
  by_cases h : rowNZ (a i)
  · simp [rowKey, shiftedRowKey, reveal, h, (rowNZ_exact _).mp h,denseMaskDegree_exact]
  · have hh : denseCertificatePolynomial (a i) = 0 := by
      by_contra hn
      exact h ((rowNZ_exact _).mpr hn)
    simp [rowKey, shiftedRowKey, reveal, h, hh]

theorem key_exact (w : Fin q → ℕ) (a : Rows K q n) : key w a = shiftedColumnKey w (reveal a) := by
  unfold key shiftedColumnKey
  rw [show rowKey w a = shiftedRowKey w (reveal a) from funext (rowKey_exact w a)]

def isPivot (w : Fin q → ℕ) (a : Rows K q n) (i : Fin q) : Prop :=
  rowNZ (a i) ∧ rowKey w a i = key w a

instance (w : Fin q → ℕ) (a : Rows K q n) (i : Fin q) : Decidable (isPivot w a i) := by
  unfold isPivot
  infer_instance

theorem isPivot_exact (w : Fin q → ℕ) (a : Rows K q n) (i : Fin q) :
    isPivot w a i ↔ ShiftPivot w (reveal a) i := by
  rw [isPivot, ShiftPivot, rowNZ_exact, rowKey_exact, key_exact]
  rfl

def pivot (w : Fin q → ℕ) (a : Rows K q n) : Option (Fin q) :=
  firstCertifiedTest (isPivot w a) (List.ofFn id)

private theorem test_congr {α : Type} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) (xs : List α) :
    firstCertifiedTest P xs = firstCertifiedTest Q xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hi : P i
    · simp [firstCertifiedTest, hi, (h i).mp hi]
    · have hq : ¬ Q i := fun hq => hi ((h i).mpr hq)
      simp [firstCertifiedTest, hi, hq, ih]

theorem pivot_exact (w : Fin q → ℕ) (a : Rows K q n) :
    pivot w a = StreamingPivotBank.pivot w (reveal a) :=
  test_congr _ _ (isPivot_exact w a) _

def isZero (a : Rows K q n) : Prop := ¬ ∃ i, rowNZ (a i)

instance (a : Rows K q n) : Decidable (isZero a) := by
  unfold isZero
  infer_instance

omit [DecidableEq K] in
theorem isZero_exact (a : Rows K q n) : isZero a ↔ reveal a = 0 := by
  constructor
  · intro h
    funext j
    by_contra hj
    exact h ⟨j,(rowNZ_exact _).mpr hj⟩
  · intro h
    rintro ⟨j,hj⟩
    exact (rowNZ_exact _).mp hj (congrFun h j)

def leading (a : DenseMaskRow K n) : K :=
  denseCertificateRead a (denseMaskDegree a)

theorem leading_exact (a : DenseMaskRow K n) :
    leading a = (denseCertificatePolynomial a).leadingCoeff := by
  rw [leading,denseMaskDegree_exact,← denseCertificatePolynomial_coeff,coeff_natDegree]

def gap (r b : Rows K q n) (i : Fin q) : ℕ :=
  denseMaskDegree (r i) - denseMaskDegree (b i)

def ratio (r b : Rows K q n) (i : Fin q) : K :=
  leading (r i) / leading (b i)

theorem leading_nonzero {w : Fin q → ℕ} {a : Rows K q n} {i : Fin q}
    (h : ShiftPivot w (reveal a) i) : leading (a i) ≠ 0 := by
  rw [leading_exact]
  exact leadingCoeff_ne_zero.mpr h.1

def cancel (r b : Rows K q n) (i : Fin q) : Rows K q n :=
  fun l => denseMaskCancel (r l) (b l) (gap r b i) (ratio r b i)

/-- The literal guard corresponding to no truncation of any source row. -/
def fits (r b : Rows K q n) (i : Fin q) : Prop :=
  ∀ l, gap r b i + denseMaskDegree (b l) < n

instance (r b : Rows K q n) (i : Fin q) : Decidable (fits r b i) := by
  unfold fits
  infer_instance

private theorem rowShifted_le_of_pivot {w : Fin q → ℕ} {a : Column K q} {i l : Fin q}
    (hp : ShiftPivot w a i) (hl : a l ≠ 0) :
    (a l).natDegree+w l ≤ (a i).natDegree+w i := by
  have H := (shiftedRowKey_le w a l).trans (le_of_eq hp.2.symm)
  simp only [shiftedRowKey, hp.1, hl, ite_false] at H
  by_contra! HH
  have HM := Nat.mul_le_mul_left q (show (a i).natDegree+w i+1 ≤ (a l).natDegree+w l by omega)
  rw [Nat.mul_add,Nat.mul_one] at HM
  have iL := i.isLt
  omega

/-- A shifted pivot below height n prevents any row of the shifted
cancelling source from running off its literal n-cell buffer. -/
theorem fits_of_pivots {w : Fin q → ℕ} {r b : Rows K q n} {i : Fin q}
    (hr : ShiftPivot w (reveal r) i) (hb : ShiftPivot w (reveal b) i)
    (hle : (reveal b i).natDegree ≤ (reveal r i).natDegree)
    (hkey : shiftedColumnKey w (reveal r) ≤ q*n) : fits r b i := by
  intro l
  have hL := (StreamingPivotBank.keyBound_iff w n (reveal r)).mp hkey i hr.1
  unfold gap
  simp only [denseMaskDegree_exact]
  change ((reveal r i).natDegree - (reveal b i).natDegree) + (reveal b l).natDegree < n
  by_cases hl : reveal b l = 0
  · rw [hl,natDegree_zero]
    omega
  · have H := rowShifted_le_of_pivot hb hl
    omega

omit [DecidableEq K] in
private theorem shifted_coeff (a : DenseMaskRow K n) (e d : ℕ) (u : K) :
    (monomial e u * denseCertificatePolynomial a).coeff d =
      if e ≤ d then u * (denseCertificatePolynomial a).coeff (d-e) else 0 := by
  by_cases hh : e ≤ d
  · rw [ite_eq_left hh]
    conv_lhs => rw [show d = d-e+e by omega]
    exact coeff_monomial_mul _ _ _ _
  · rw [ite_eq_right hh,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,X_pow_mul,coeff_mul_X_pow']
    simp [hh]

omit [DecidableEq K] in
private theorem row_cancel_exact (r b : DenseMaskRow K n) (e : ℕ) (u : K)
    (h : e+(denseCertificatePolynomial b).natDegree < n) :
    denseCertificatePolynomial (denseMaskCancel r b e u) =
      denseCertificatePolynomial r - monomial e u * denseCertificatePolynomial b := by
  ext d
  rw [coeff_sub,shifted_coeff,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hd : d < n
  · simp only [denseCertificateRead,hd,dite_true,denseMaskCancel,denseMaskFreeze_apply]
    by_cases he : e ≤ d
    · have hd' : d-e < n := by omega
      simp [he,hd',denseCertificatePolynomial_coeff,denseCertificateRead]
    · simp [he]
  · have he : e ≤ d := by omega
    rw [ite_eq_left he,coeff_eq_zero_of_natDegree_lt (show (denseCertificatePolynomial b).natDegree < d-e by omega)]
    simp [denseCertificateRead,hd]

theorem cancel_exact (r b : Rows K q n) (i : Fin q) (h : fits r b i) :
    reveal (cancel r b i) = shiftedCancelColumn (reveal r) (reveal b) i := by
  funext l
  have hv := h l
  rw [denseMaskDegree_exact] at hv
  change denseCertificatePolynomial (denseMaskCancel (r l) (b l) (gap r b i) (ratio r b i)) = _
  rw [row_cancel_exact _ _ _ _ hv]
  simp only [gap,ratio,leading_exact,denseMaskDegree_exact]
  rfl

structure State (K : Type) (q n : ℕ) where
  loaded : ℕ
  cols : Option (Fin q) → Rows K q n

def start : State K q n := ⟨0,fun _ _ _ => 0⟩

noncomputable def readState (s : State K q n) : StreamingPivotBank.State K q :=
  ⟨s.loaded,fun i => reveal (s.cols i)⟩

def load (s : State K q n) (v : Rows K q n) : State K q n :=
  ⟨s.loaded+1,Function.update s.cols none v⟩

def swap (s : State K q n) (i : Fin q) : Option (Fin q) → Rows K q n :=
  s.cols ∘ Equiv.swap none (some i)

def deposit (s : State K q n) (i : Fin q) : State K q n := ⟨s.loaded,swap s i⟩

def collide (s : State K q n) (i : Fin q) : State K q n :=
  let c := s.cols none
  let b := s.cols (some i)
  let C := if denseMaskDegree (b i) ≤ denseMaskDegree (c i) then s.cols else swap s i
  ⟨s.loaded,Function.update C none (cancel (C none) (C (some i)) i)⟩

def next (w : Fin q → ℕ) (xs : List (Rows K q n)) (s : State K q n) : Option (State K q n) :=
  match pivot w (s.cols none) with
  | none => xs[s.loaded]?.map (load s)
  | some i => if isZero (s.cols (some i)) then some (deposit s i) else some (collide s i)

omit [DecidableEq K] in
theorem read_start : readState (start : State K q n) = StreamingPivotBank.start := by
  suffices H : (fun _ : Option (Fin q) => reveal (fun (_ : Fin q) (_ : Fin n) => (0 : K))) = 0 from
    congrArg (StreamingPivotBank.State.mk 0) H
  funext i l
  simp [reveal,denseCertificatePolynomial]

omit [DecidableEq K] in
theorem read_load (s : State K q n) (v : Rows K q n) :
    readState (load s v) = StreamingPivotBank.load (readState s) (reveal v) := by
  suffices H : (fun i => reveal (Function.update s.cols none v i)) =
      Function.update (fun i => reveal (s.cols i)) none (reveal v) from
    congrArg (StreamingPivotBank.State.mk (s.loaded+1)) H
  funext i
  cases i <;> simp

omit [DecidableEq K] in
theorem read_deposit (s : State K q n) (i : Fin q) :
    readState (deposit s i) = StreamingPivotBank.deposit (readState s) i := rfl

theorem read_collide {w : Fin q → ℕ} (s : State K q n) (i : Fin q)
    (hc : ShiftPivot w (reveal (s.cols none)) i) (hb : ShiftPivot w (reveal (s.cols (some i))) i)
    (hK : StreamingPivotBank.KeyBound w (q*n) (readState s)) :
    readState (collide s i) = StreamingPivotBank.collide (readState s) i := by
  have HH (C : Option (Fin q) → Rows K q n)
      (hf : fits (C none) (C (some i)) i) :
      (fun j => reveal (Function.update C none (cancel (C none) (C (some i)) i) j)) =
        shiftedCancelAt (fun j => reveal (C j)) none (some i) i := by
    funext j
    cases j with
    | none => simpa [shiftedCancelAt] using cancel_exact (C none) (C (some i)) i hf
    | some j => simp [shiftedCancelAt]
  by_cases h : (reveal (s.cols (some i)) i).natDegree ≤ (reveal (s.cols none) i).natDegree
  · have hf := fits_of_pivots hc hb h (hK none)
    have hd : denseMaskDegree (s.cols (some i) i) ≤ denseMaskDegree (s.cols none i) := by
      simpa only [denseMaskDegree_exact,reveal] using h
    simpa only [collide,StreamingPivotBank.collide,hd,h,ite_true,readState] using
      congrArg (StreamingPivotBank.State.mk s.loaded) (HH s.cols hf)
  · have h' : (reveal (s.cols none) i).natDegree ≤ (reveal (s.cols (some i)) i).natDegree := by omega
    have hf := fits_of_pivots hb hc h' (hK (some i))
    have hd : ¬ denseMaskDegree (s.cols (some i) i) ≤ denseMaskDegree (s.cols none i) := by
      simpa only [denseMaskDegree_exact,reveal] using h
    have hf' : fits (swap s i none) (swap s i (some i)) i := by simpa [swap] using hf
    simpa only [collide,StreamingPivotBank.collide,hd,h,ite_false,readState,
      StreamingPivotBank.swapCarry,swap,Function.comp_def] using
      congrArg (StreamingPivotBank.State.mk s.loaded) (HH (swap s i) hf')

/-- One step reads exactly the old controller's next state without a second
reduction. Collision safety uses only the old state's proved invariants. -/
theorem next_exact (w : Fin q → ℕ) (xs : List (Rows K q n)) (s : State K q n)
    (hs : StreamingPivotBank.SlotOK w (readState s))
    (hk : StreamingPivotBank.KeyBound w (q*n) (readState s)) :
    (next w xs s).map readState =
      StreamingPivotBank.next w (xs.map reveal) (readState s) := by
  unfold next StreamingPivotBank.next
  have HE : StreamingPivotBank.pivot w ((readState s).cols none) = pivot w (s.cols none) :=
    (pivot_exact w (s.cols none)).symm
  rw [HE]
  cases h : pivot w (s.cols none) with
  | none =>
    rw [show (readState s).loaded = s.loaded from rfl, List.getElem?_map]
    cases hq : xs[s.loaded]? with
    | none => rfl
    | some v => exact congrArg some (read_load s v)
  | some i =>
    by_cases hz : isZero (s.cols (some i))
    · have hz' := (isZero_exact _).mp hz
      simp only [hz,ite_true,Option.map_some,read_deposit]
      rw [show (readState s).cols (some i) = reveal (s.cols (some i)) from rfl, ite_eq_left hz']
    · have hz' : reveal (s.cols (some i)) ≠ 0 := fun hh => hz ((isZero_exact _).mpr hh)
      have hp := StreamingPivotBank.pivot_some w _ ((pivot_exact w (s.cols none)).symm.trans h)
      have hb := (hs i).resolve_left hz'
      have HE := read_collide s i hp hb hk
      simp only [hz,ite_false,Option.map_some,HE]
      rw [show (readState s).cols (some i) = reveal (s.cols (some i)) from rfl, ite_eq_right hz']

/-- The selected dense successor carries the exact old slot, prefix-span,
width and progress certificate, without supplying a second polynomial
successor. -/
theorem next_sound (w : Fin q → ℕ) (xs : List (Rows K q n)) (s : State K q n)
    (hs : StreamingPivotBank.WellFormed w (q*n) (xs.map reveal) (readState s))
    (hv : ∀ a ∈ xs, shiftedColumnKey w (reveal a) ≤ q*n)
    {t : State K q n} (ht : next w xs s = some t) :
    StreamingPivotBank.WellFormed w (q*n) (xs.map reveal) (readState t) ∧
      StreamingPivotBank.measure w (q*n) xs.length (readState t) <
      StreamingPivotBank.measure w (q*n) xs.length (readState s) := by
  have H := next_exact w xs s hs.1 hs.2.1
  rw [ht, Option.map_some] at H
  have hv' (a) (ha : a ∈ xs.map reveal) : shiftedColumnKey w a ≤ q*n := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hv b hb
  simpa only [List.length_map] using
    StreamingPivotBank.next_sound w (q*n) _ _ hs hv' H.symm

end PrimeFieldFactorization.RiemannRoch.DensePivotCancel
