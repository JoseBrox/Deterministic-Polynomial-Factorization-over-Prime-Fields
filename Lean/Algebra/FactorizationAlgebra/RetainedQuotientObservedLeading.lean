module

public import FactorizationAlgebra.RetainedQuotientBranchFrame
public import FactorizationAlgebra.RetainedDenseReducedN4Leading

/-! The N4 solver reads the lower rows and the (0,0) entry of each
changed leading matrix, not the whole conjugated matrix. Read those
entries directly, with one shared grade/sheet gauge table and the
same protected finite quotient frame. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.QuotientObservedLeading

variable {K : Type} [Field K] [DecidableEq K] {n s z : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "rot" => Equiv.symm (finRotate Q)
local notation "E" => DenseReducedGrades.Entry K Q

/-- Gauge rows have one stored value and one destination. -/
def sparse (dest : J → J) (v : J → K) : Matrix J J K :=
  fun i j => if dest i = j then v i else 0

/-- The actual observer after the all-sheet boundary change. For the
zeroth column use row sums; otherwise only the original row and row 0. -/
def observe (dest : J → J) (v : J → K) : NormLeadingRow n → K
  | .inr _ => v 0
  | .inl (i,j) =>
    if j = 0 then v i.succ - v 0 else
      sparse dest v i.succ j - sparse dest v 0 j

set_option maxHeartbeats 850000 in
omit [DecidableEq K] in
theorem observe_exact (dest : J → J) (v : J → K) (s : NormLeadingRow n) :
    observe dest v s = normLeadingObserve s
      (normBoundaryChange (fun _ : J => 1) (sparse dest v)) := by
  let e : J → K := Pi.single 0 1
  let w : J → K := fun _ => 1
  let G := sparse dest v
  let B := (1-normBoundaryShift w)*G
  have HB (i j : J) : B i j = G i j - (1-e i)*G 0 j := by
    change ((1-normBoundaryShift w)*G) i j = _
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,normBoundaryShift,Matrix.vecMulVec_mul]
    simp only [Matrix.vecMulVec_apply,Matrix.single_one_vecMul,Pi.sub_apply]
    rfl
  have hZero (i : J) : (B*(1+normBoundaryShift w)) i 0 = ∑ j : J, B i j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.add_apply,normBoundaryShift,Matrix.vecMulVec_apply]
    by_cases h : j = 0
    · subst j
      simp [w]
    · simp [w,h]
  have hOther (i j : J) (hj : j ≠ 0) : (B*(1+normBoundaryShift w)) i j = B i j := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,normBoundaryShift,Matrix.mul_vecMulVec]
    simp [Matrix.vecMulVec_apply,hj]
  have hSum (i : J) : (∑ j : J, G i j) = v i := by
    simp [G,sparse]
  have hBSum (i : J) : (∑ j : J, B i j) = v i - (1-e i)*v 0 := by
    simp_rw [HB]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hSum,hSum]
  cases s with
  | inr j =>
    change v 0 = (B*(1+normBoundaryShift w)) 0 0
    rw [hZero,hBSum]
    simp [e]
  | inl pair =>
    obtain ⟨i,j⟩ := pair
    change (if j = 0 then v i.succ-v 0 else G i.succ j-G 0 j) =
      (B*(1+normBoundaryShift w)) i.succ j
    split_ifs with hj
    · subst j
      rw [hZero,hBSum]
      simp [e,Fin.succ_ne_zero]
    · rw [hOther _ _ hj,HB]
      simp [e,Fin.succ_ne_zero]

/-- Cache the single leading coefficient of the actual nonmonic
target, and share its cyclic twists and destinations across all
basis columns of each grade. -/
def gaugeTable (target : DenseMaskRow K z) : J → J → J × K :=
  let g := denseNormLead target
  let a := Vector.ofFn fun b : J => Vector.ofFn fun j : J =>
    (rot^[b.val] j,normGaugeResidueTwist g b.val j)
  fun b j => a[b.val][j.val]

theorem gaugeTable_exact (target : DenseMaskRow K z) (b j : J) :
    gaugeTable target b j = (rot^[b.val] j,normGaugeResidueTwist (denseNormLead target) b.val j) := by
  simp only [gaugeTable,Vector.getElem_ofFn]

/-- Keep each weighted numeric read once; only the solver's actual
boundary entries are exposed. -/
def normalizeObserved (target : DenseMaskRow K z) (read : Ix → J → Option K) :
    NormLeadingRow n → Ix → K :=
  let g := gaugeTable target
  let a := Vector.ofFn fun b : J => Vector.ofFn fun i : J => Vector.ofFn fun j : J =>
    (read (b,i) j).getD 0 * (g b j).2
  fun k i => observe (fun j => (g i.1 j).1) (fun j => a[i.1.val][i.2.val][j.val]) k

theorem normalizeObserved_exact (target : DenseMaskRow K z) (read : Ix → J → Option K) :
    normalizeObserved target read =
      normLeadingEntries (Fintype.linearCombination K (DenseReducedN4Leading.normalizeColumns target read)) := by
  funext k i
  rw [normLeadingEntries,Fintype.linearCombination_apply_single,one_smul,
    DenseReducedN4Leading.normalizeColumns_exact]
  simp only [normalizeObserved,Vector.getElem_ofFn,gaugeTable_exact]
  exact observe_exact _ _ _

def prepare (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) :
    Option (NormLeadingRow n → Ix → K) :=
  let read := DenseReducedN4Leading.frozen f d pole α rows
  if ∀ a : Ix × J, (read a.1 a.2).isSome then some (normalizeObserved target read)
  else none

/-- Same guard, same entries of the same normalized frame, but no
formation or projection of the full changed basis matrices. -/
theorem prepare_exact (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) :
    prepare f target d pole α rows =
      (DenseReducedN4Leading.prepare f target d pole α rows).map normLeadingEntries := by
  unfold prepare DenseReducedN4Leading.prepare DenseReducedN4Leading.prepareColumns
  dsimp only
  split_ifs
  · rw [Option.map_some,Option.map_some,normalizeObserved_exact]
  · rfl

structure Input (K : Type) (n s : ℕ) where
  rows : Fin (n+1) → Fin (n+1) → DenseReducedGrades.Entry K (n+1)
  finite : (Fin (n+1) × Fin (n+1)) → (Fin (n+1) × Fin (n+1)) → DenseMaskRow K s
  leading : NormLeadingRow n → (Fin (n+1) × Fin (n+1)) → K

/-- The original quotient guard and grade ladder run once. The leading
read uses the same issued rows and the same literal target. -/
def mount {w : ℕ} (f : DenseMaskRow K s) (cardK : ℕ) (target : DenseMaskRow K z)
    (t : K) (r : ℕ) (ζ : K) (rho : DenseMaskRow K w)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) :
    Option (Input K n s) := do
  let c ← QuotientBranchFrame.mount f cardK target t r ζ rho rows
  let b ← prepare f target d pole α rows
  return ⟨rows,c,b⟩

noncomputable def solve (F : K[X]) (ζ : K) (out : Input K n s) :
    Option ((Ix → K[X]) × (N2KernelIndex Q → K[X])) :=
  solveBoundedNormRelation (fun i => (out.rows i.2 i.1).2) F
    (fun sb i => denseCertificatePolynomial (out.finite sb i)) (n2KernelCols ζ)
    out.leading normLeadingTarget

/-- Substitute just the already-proved identical finite frame. The
scheduled quotient path passes the same widths, phase columns and
observed leading rows to the same bounded solver. -/
theorem mount_same_input {w m : ℕ} (f : DenseMaskRow K s)
    (cardK : ℕ) (target : DenseMaskRow K z) (t : K) (r : ℕ) (ζ : K) (rho : DenseMaskRow K w)
    (d : ℕ) (pole : ℤ) (α : J → K) (old : DenseReducedN4Frame.Output K Q m s)
    (input : DenseReducedN4Leading.Input K Q m s)
    (hFinite : QuotientBranchFrame.mount f cardK target t r ζ rho old.rows = some old.finite)
    (hLead : DenseReducedN4Leading.mount f target d pole α old = some input) :
    mount f cardK target t r ζ rho d pole α old.rows =
      some ⟨old.rows,old.finite,normLeadingEntries input.leading⟩ ∧
    ∀ F, solve F ζ ⟨old.rows,old.finite,normLeadingEntries input.leading⟩ =
      DenseReducedN4Leading.solve F ζ input := by
  unfold DenseReducedN4Leading.mount at hLead
  obtain ⟨b,hb,hb'⟩ := Option.map_eq_some_iff.mp hLead
  subst input
  constructor
  · unfold mount
    rw [hFinite,prepare_exact,hb]
    rfl
  · intro F
    rfl

end PrimeFieldFactorization.RiemannRoch.QuotientObservedLeading
