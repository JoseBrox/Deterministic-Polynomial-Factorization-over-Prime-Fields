module

public import FactorizationAlgebra.QuadraticConductorBatch
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace PrimeFieldFactorization.ConductorCalibration

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

structure Row (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  conductor : Nat
  linear : V →ₗ[K] K
  offset : K

def nullspace : List (Row K V) → Submodule K V
  | [] => ⊤
  | row :: rows => nullspace rows ⊓ LinearMap.ker row.linear

def vanishes (rows : List (Row K V)) (x : V) : Prop :=
  ∀ row ∈ rows, row.linear x + row.offset = 0

theorem mem_nullspace (rows : List (Row K V)) (x : V) :
    x ∈ nullspace rows ↔ ∀ row ∈ rows, row.linear x = 0 := by
  induction rows with
  | nil => simp [nullspace]
  | cons row rows ih =>
    simp [nullspace, ih, LinearMap.mem_ker, or_imp, forall_and, and_comm]

theorem codim_one (S : Submodule K V) (f : V →ₗ[K] K) (x : V)
    [FiniteDimensional K V] (hx : x ∈ S) (hn : f x ≠ 0) :
    Module.finrank K (S ⊓ LinearMap.ker f : Submodule K V) + 1 = Module.finrank K S := by
  have hd (y : K) : f ((y / f x) • x) = y := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
  have hsurj : Function.Surjective f := fun y => ⟨(y / f x) • x, hd y⟩
  have htop : S ⊔ LinearMap.ker f = ⊤ := by
    apply top_unique
    intro w _
    rw [Submodule.mem_sup]
    let z := (f w / f x) • x
    refine ⟨z, S.smul_mem _ hx, w-z, ?_, ?_⟩
    · simp [LinearMap.mem_ker, map_sub, z, hd]
    · abel
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hdim
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker f)
  rw [htop, finrank_top] at hsum
  omega

/-- An accepted event must certify the exact probe on the provided current
vector and its decoded row. Its witness is not selected by this relation. -/
inductive Trace (accept : List (Row K V) → V → Row K V → Prop) :
    List (Row K V) → Nat → Prop
  | start : Trace accept [] 0
  | extend {rows n} (prev : Trace accept rows n) (x : V) (row : Row K V)
      (inKernel : x ∈ nullspace rows) (nonzero : row.linear x ≠ 0)
      (fresh : row.conductor ∉ rows.map Row.conductor)
      (receipt : accept rows x row) :
      Trace accept (row :: rows) (n+1)

theorem Trace.length_eq {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) : rows.length = n := by
  induction h with
  | start => rfl
  | extend _ _ _ _ _ _ _ ih => simp [ih]

theorem Trace.distinct {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) : (rows.map Row.conductor).Nodup := by
  induction h with
  | start => simp
  | extend _ _ _ _ _ hf _ ih => simpa using List.nodup_cons.mpr ⟨hf,ih⟩

theorem Trace.exact_drop [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) :
    Module.finrank K (nullspace rows) + n = Module.finrank K V := by
  induction h with
  | start =>
    change Module.finrank K (⊤ : Submodule K V) + 0 = _
    rw [add_zero, finrank_top]
  | @extend rows n _ x row hx hn _ _ ih =>
    change Module.finrank K (nullspace rows ⊓ LinearMap.ker row.linear : Submodule K V) + (n+1) = _
    rw [show n+1 = 1+n by omega, ← Nat.add_assoc, codim_one (nullspace rows) row.linear x hx hn]
    exact ih

theorem Trace.completed_iff [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) :
    nullspace rows = ⊥ ↔ n = Module.finrank K V := by
  have hr := h.exact_drop
  constructor
  · intro hn
    rw [hn, finrank_bot, zero_add] at hr
    exact hr
  · intro hn
    apply Submodule.finrank_eq_zero.mp
    omega

theorem Trace.nonzero_direction [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) (hn : n < Module.finrank K V) :
    ∃ x ∈ nullspace rows, x ≠ 0 := by
  exact (nullspace rows).ne_bot_iff.mp (fun h0 => hn.ne (h.completed_iff.mp h0))

theorem Trace.affine_unique [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) (hn : n = Module.finrank K V)
    {x y : V} (hx : vanishes rows x) (hy : vanishes rows y) : x = y := by
  have hk : x-y ∈ nullspace rows := (mem_nullspace rows _).mpr (by
    intro row hr
    have ex := hx row hr
    have ey := hy row hr
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact add_right_cancel (ex.trans ey.symm))
  rw [h.completed_iff.mpr hn, Submodule.mem_bot] at hk
  exact sub_eq_zero.mp hk

/-- Given the genuinely solved old affine zero and one accepted distinct
final conductor that detects it, no class can pass the enlarged system. -/
theorem Trace.final_incompatible [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) (hn : n = Module.finrank K V)
    (x : V) (hx : vanishes rows x) (row : Row K V)
    (hf : row.conductor ∉ rows.map Row.conductor)
    (hnz : row.linear x + row.offset ≠ 0) :
    (row :: rows).length = Module.finrank K V + 1 ∧
      ((row :: rows).map Row.conductor).Nodup ∧ ¬ ∃ y, vanishes (row :: rows) y := by
  refine ⟨by simp [h.length_eq, hn], ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨hf,h.distinct⟩
  · rintro ⟨y, hy⟩
    have hold : vanishes rows y := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    have he := h.affine_unique hn hx hold
    exact hnz (he ▸ hy row (by simp))

theorem zero_dim_no_calibration [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) (hd : Module.finrank K V = 0) :
    rows = [] ∧ n = 0 := by
  have he := h.exact_drop
  have hr := h.length_eq
  exact ⟨List.length_eq_zero_iff.mp (by omega), by omega⟩

/-- Explicit nullspace correction for the affine coordinates. This is a
finite-field formula, not a construction of the represented Bézout/CM
ideal data or a machine implementation. -/
def correctAffineStep (row : Row K V) (x y : V) : V :=
  y - ((row.linear y + row.offset) / row.linear x) • x

theorem correctAffineStep_sound (rows : List (Row K V)) (row : Row K V)
    (x y : V) (hx : x ∈ nullspace rows) (hn : row.linear x ≠ 0)
    (hy : vanishes rows y) : vanishes (row :: rows) (correctAffineStep row x y) := by
  intro z hz
  rcases List.mem_cons.mp hz with he | he
  · subst z
    unfold correctAffineStep
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
    abel
  · have hh := (mem_nullspace rows x).mp hx z he
    simpa [correctAffineStep, map_sub, map_smul, hh] using hy z he

theorem Trace.affine_exists {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) : ∃ y, vanishes rows y := by
  induction h with
  | start => exact ⟨0, by simp [vanishes]⟩
  | @extend rows n _ x row hx hn _ _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨correctAffineStep row x y, correctAffineStep_sound rows row x y hx hn hy⟩

theorem Trace.affine_existsUnique [FiniteDimensional K V]
    {accept : List (Row K V) → V → Row K V → Prop}
    {rows n} (h : Trace accept rows n) (hn : n = Module.finrank K V) :
    ∃! y, vanishes rows y := by
  obtain ⟨y, hy⟩ := h.affine_exists
  exact ⟨y, hy, fun z hz => h.affine_unique hn hz hy⟩

/-- The arithmetic batch flag is linked to the represented input of the
same kernel vector, without identifying it with the later oriented log. -/
def BatchReceipt (r T N : Nat)
    (encode : V → QuadraticConductorBatch.IntPair × QuadraticConductorBatch.IntPair)
    (_ : List (Row K V)) (x : V) (row : Row K V) : Prop :=
  ∃ bound i : Nat, i < bound-1 ∧ row.conductor = i+2 ∧
    ((QuadraticConductorBatch.batchSymbols bound r T N
      (encode x).1 (encode x).2)[i]?.map Prod.fst = some true)

theorem Trace.extend_batch (r T N bound i : Nat)
    (encode : V → QuadraticConductorBatch.IntPair × QuadraticConductorBatch.IntPair)
    {rows : List (Row K V)} {n : Nat}
    (h : Trace (BatchReceipt r T N encode) rows n)
    (x : V) (row : Row K V) (hx : x ∈ nullspace rows)
    (hn : row.linear x ≠ 0) (hf : row.conductor ∉ rows.map Row.conductor)
    (hi : i < bound-1) (hq : row.conductor = i+2)
    (hb : ((QuadraticConductorBatch.batchSymbols bound r T N
      (encode x).1 (encode x).2)[i]?.map Prod.fst = some true)) :
    Trace (BatchReceipt r T N encode) (row::rows) (n+1) :=
  .extend h x row hx hn hf ⟨bound,i,hi,hq,hb⟩

end PrimeFieldFactorization.ConductorCalibration
