module

public import FactorizationAlgebra.PredictableDegree
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace PrimeFieldFactorization.RiemannRoch

variable {K F I J : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype I]

/-- Retained finite chart: the fractions are the columns of the rational
Hermite basis, already interpreted in the function field. -/
noncomputable def hermiteEval (x : F) (basis : I → F) (p : I → K[X]) : F :=
  ∑ i, (aeval x) (p i) * basis i

/-- Width is per Hermite multiplier, and width zero permits only zero. -/
abbrev CoeffIndex (width : I → ℕ) := Σ i : I, Fin (width i)

noncomputable def multipliers (width : I → ℕ) (u : CoeffIndex width → K) (i : I) : K[X] :=
  ∑ e : Fin (width i), monomial e.val (u ⟨i,e⟩)

omit [Fintype I] in
theorem coeff_multipliers (width : I → ℕ) (u : CoeffIndex width → K)
    (i : I) (e : Fin (width i)) :
    (multipliers width u i).coeff e.val = u ⟨i,e⟩ := by
  classical
  unfold multipliers
  simp only [finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    have hh : j.val ≠ e.val := fun h => hj (Fin.ext h)
    simp [hh]
  · simp

omit [Fintype I] in
theorem multipliers_coeff_inverse (width : I → ℕ) (p : I → K[X])
    (h : ∀ i e, width i ≤ e → (p i).coeff e = 0) :
    multipliers width (fun a => (p a.1).coeff a.2) = p := by
  funext i
  ext e
  by_cases he : e < width i
  · exact coeff_multipliers width _ i ⟨e,he⟩
  · rw [h i e (Nat.le_of_not_gt he)]
    unfold multipliers
    simp only [finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ e := fun h => he (h ▸ j.isLt)
    simp [hj]

/-- Actual function checked by the kernel, not an independent infinity label. -/
noncomputable def sectionValue (x : F) (basis : I → F) (width : I → ℕ)
    (u : CoeffIndex width → K) : F :=
  hermiteEval x basis (multipliers width u)

theorem sectionValue_ne_zero (x : F) (basis : I → F) (width : I → ℕ)
    (hfree : ∀ p : I → K[X], hermiteEval x basis p = 0 → p = 0)
    (u : CoeffIndex width → K) (hu : u ≠ 0) :
    sectionValue x basis width u ≠ 0 := by
  intro hz
  have hp := hfree _ hz
  apply hu
  funext a
  obtain ⟨i,e⟩ := a
  rw [← coeff_multipliers width u i e, hp]
  simp

/-- The finite rows needed from each infinity series, and no higher precision. -/
abbrev JetIndex (order : J → ℕ) := Σ j : J, Fin (order j)

variable [DecidableEq I]

def jetMatrix (width : I → ℕ) (order : J → ℕ)
    (jet : JetIndex order → CoeffIndex width → K)
    (u : CoeffIndex width → K) (r : JetIndex order) : K :=
  ∑ a, jet r a * u a

/-- Authentication only on individual columns suffices, not on all possible
linear combinations. Here the local map's domain is the bounded multipliers:
multiplication by a common local parameter power clears all their poles. -/
theorem jetMatrix_eq_coeff
    (width : I → ℕ) (order : J → ℕ)
    (S : J → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex width → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (u : CoeffIndex width → K) (r : JetIndex order) :
    jetMatrix width order jet u r = PowerSeries.coeff r.2 (S r.1 u) := by
  classical
  have hu : u = ∑ a, u a • Pi.single a (1 : K) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_rhs => rw [hu]
  rw [map_sum]
  simp only [PowerSeries.coeff, map_sum, map_smul, smul_eq_mul]
  unfold jetMatrix
  apply Finset.sum_congr rfl
  intro a _
  rw [hauth, mul_comm]
  rfl

/-- Reversal uses a *top* shifted jet for each nonempty column. Since
(s=1/X) at the paper's split infinities, multiplication by the original
(X^e) moves that top jet right by exactly width-1-e. Rows below that
offset are zero, not wrapped. -/
def reversedJet (width : I → ℕ) (order : J → ℕ)
    (top : (j : J) → I → Fin (order j) → K)
    (r : JetIndex order) (a : CoeffIndex width) : K :=
  if width a.1 - 1 - a.2.val ≤ r.2.val then
    top r.1 a.1 ⟨r.2.val - (width a.1 - 1 - a.2.val),
      lt_of_le_of_lt (Nat.sub_le ..) r.2.isLt⟩
  else 0

omit [Fintype I] in
/-- Only the retained top-column jet must be authenticated explicitly;
the lower columns follow from reversal in the genuine local chart. -/
theorem reversedJet_auth
    (width : I → ℕ) (order : J → ℕ)
    (S : J → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (A : J → I → PowerSeries K)
    (top : (j : J) → I → Fin (order j) → K)
    (htop : ∀ j i e, top j i e = PowerSeries.coeff e (A j i))
    (hrev : ∀ j (a : CoeffIndex width), S j (Pi.single a 1) =
      PowerSeries.X ^ (width a.1 - 1 - a.2.val) * A j a.1) :
    ∀ r a, reversedJet width order top r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)) := by
  intro r a
  rw [hrev, PowerSeries.coeff_X_pow_mul']
  unfold reversedJet
  split_ifs <;> simp [*]

/-- The shifted jet order is exactly the integer pole test, for a nonzero
section. The order of the zero series is deliberately not coerced to ℤ. -/
theorem shifted_order_iff {s : PowerSeries K} (hs : s ≠ 0)
    (required v : ℤ) (shift : ℕ) (order : ℕ)
    (horder : (order : ℤ) = required + shift)
    (hv : (s.order.toNat : ℤ) = v + shift) :
    ((order : ℕ∞) ≤ s.order) ↔ required ≤ v := by
  have ht : s.order ≠ ⊤ := mt PowerSeries.order_eq_top.mp hs
  rw [← ENat.natCast_toNat ht, Nat.cast_le]
  exact_mod_cast (show (order : ℤ) ≤ (s.order.toNat : ℤ) ↔ required ≤ v by omega)

theorem jetMatrix_zero_iff
    (width : I → ℕ) (order : J → ℕ)
    (S : J → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex width → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (u : CoeffIndex width → K) :
    (∀ r, jetMatrix width order jet u r = 0) ↔
      ∀ j, (order j : ℕ∞) ≤ (S j u).order := by
  constructor
  · intro h j
    apply PowerSeries.nat_le_order
    intro e he
    rw [← jetMatrix_eq_coeff width order S jet hauth u ⟨j,⟨e,he⟩⟩]
    exact h _
  · intro h r
    rw [jetMatrix_eq_coeff width order S jet hauth]
    exact PowerSeries.coeff_of_lt_order r.2
      (lt_of_lt_of_le (Nat.cast_lt.mpr r.2.isLt) (h r.1))

/-- A nonzero kernel vector yields precisely one actual nonzero RR section.
The two places of input soundness are separate: finite Hermite membership,
and the exact shifted order of the same function at each infinity place. -/
theorem authentic_meet_section
    (x : F) (basis : I → F) (width : I → ℕ)
    (hfree : ∀ p : I → K[X], hermiteEval x basis p = 0 → p = 0)
    {P : Type*} (finiteVal : P → F → ℤ) (finiteReq : P → ℤ)
    (hfinite : ∀ p : I → K[X], hermiteEval x basis p ≠ 0 →
      ∀ P, finiteReq P ≤ finiteVal P (hermiteEval x basis p))
    (inftyVal : J → F → ℤ) (inftyReq : J → ℤ)
    (shift order : J → ℕ)
    (horder : ∀ j, (order j : ℤ) = inftyReq j + shift j)
    (S : J → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex width → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (hS : ∀ u j, sectionValue x basis width u ≠ 0 →
      S j u ≠ 0 ∧ ((S j u).order.toNat : ℤ) =
        inftyVal j (sectionValue x basis width u) + shift j)
    (u : CoeffIndex width → K) (hu : u ≠ 0) :
    (∀ r, jetMatrix width order jet u r = 0) ↔
      ∃ g : F, g = sectionValue x basis width u ∧ g ≠ 0 ∧
        (∀ P, finiteReq P ≤ finiteVal P g) ∧ (∀ j, inftyReq j ≤ inftyVal j g) := by
  have hn := sectionValue_ne_zero x basis width hfree u hu
  have hs : (∀ j, (order j : ℕ∞) ≤ (S j u).order) ↔
      (∀ j, inftyReq j ≤ inftyVal j (sectionValue x basis width u)) := by
    exact forall_congr' (fun j => shifted_order_iff (hS u j hn).1 _ _ _ _
      (horder j) (hS u j hn).2)
  rw [jetMatrix_zero_iff width order S jet hauth, hs]
  constructor
  · intro h
    exact ⟨_, rfl, hn, hfinite _ hn, h⟩
  · rintro ⟨g, rfl, _, _, h⟩
    exact h

/-- Executable validation of a *supplied* finite kernel witness. A rejected
candidate is not a certificate of a zero Riemann–Roch space. -/
def checkMeet [Fintype J] [DecidableEq K] (width : I → ℕ) (order : J → ℕ)
    (jet : JetIndex order → CoeffIndex width → K) (u : CoeffIndex width → K) : Bool :=
  decide ((∃ a, u a ≠ 0) ∧ (∀ r, jetMatrix width order jet u r = 0))

omit [DecidableEq I] in
theorem checkMeet_iff [Fintype J] [DecidableEq K] (width : I → ℕ) (order : J → ℕ)
    (jet : JetIndex order → CoeffIndex width → K) (u : CoeffIndex width → K) :
    checkMeet width order jet u = true ↔
      u ≠ 0 ∧ (∀ r, jetMatrix width order jet u r = 0) := by
  rw [checkMeet, decide_eq_true_eq]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨a, ha⟩ h
    exact ha (congrFun h a)
  · intro hn
    by_contra! h
    exact hn (funext h)

/-- The only extra completeness claim is the coordinate bound from the
manuscript: an actual section has a bounded expansion in the finite
Hermite columns. It is not assumed to be a kernel vector. -/
theorem meets_existence_iff
    (x : F) (basis : I → F) (width : I → ℕ)
    (hfree : ∀ p : I → K[X], hermiteEval x basis p = 0 → p = 0)
    {P : Type*} (finiteVal : P → F → ℤ) (finiteReq : P → ℤ)
    (hfinite : ∀ p : I → K[X], hermiteEval x basis p ≠ 0 →
      ∀ P, finiteReq P ≤ finiteVal P (hermiteEval x basis p))
    (inftyVal : J → F → ℤ) (inftyReq : J → ℤ)
    (shift order : J → ℕ)
    (horder : ∀ j, (order j : ℤ) = inftyReq j + shift j)
    (S : J → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex width → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (hS : ∀ u j, sectionValue x basis width u ≠ 0 →
      S j u ≠ 0 ∧ ((S j u).order.toNat : ℤ) =
        inftyVal j (sectionValue x basis width u) + shift j)
    (hbound : ∀ g : F, g ≠ 0 → (∀ P, finiteReq P ≤ finiteVal P g) →
      (∀ j, inftyReq j ≤ inftyVal j g) →
      ∃ p : I → K[X], g = hermiteEval x basis p ∧
        ∀ i e, width i ≤ e → (p i).coeff e = 0) :
    (∃ u : CoeffIndex width → K, u ≠ 0 ∧ ∀ r, jetMatrix width order jet u r = 0) ↔
      ∃ g : F, g ≠ 0 ∧ (∀ P, finiteReq P ≤ finiteVal P g) ∧
        (∀ j, inftyReq j ≤ inftyVal j g) := by
  have hm := authentic_meet_section x basis width hfree finiteVal finiteReq hfinite
    inftyVal inftyReq shift order horder S jet hauth hS
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨g, _, hrest⟩ := (hm u hu).mp h
    exact ⟨g, hrest⟩
  · rintro ⟨g, hn, hf, hi⟩
    obtain ⟨p, hp, hb⟩ := hbound g hn hf hi
    let u : CoeffIndex width → K := fun a => (p a.1).coeff a.2
    have hg : g = sectionValue x basis width u := by
      unfold sectionValue u
      rw [multipliers_coeff_inverse width p hb]
      exact hp
    have hu : u ≠ 0 := by
      intro he
      apply hn
      rw [hg, he]
      simp [sectionValue, hermiteEval, multipliers]
    exact ⟨u, hu, (hm u hu).mpr ⟨g, hg, hn, hf, hi⟩⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Both infinity rows are indispensable; a proposed zero vector is never a
member certificate. Two places, one condition per place, over F7. -/
theorem meet_two_places_fixture :
    let jet : JetIndex (fun _ : Fin 2 => 1) → CoeffIndex (fun _ : Fin 2 => 1) → ZMod 7 :=
      fun r a => if r.1 = 0 then 1 else if a.1 = 0 then 1 else -1
    let u : CoeffIndex (fun _ : Fin 2 => 1) → ZMod 7 :=
      fun a => if a.1 = 0 then 1 else -1
    jetMatrix _ _ jet u ⟨0,0⟩ = 0 ∧ jetMatrix _ _ jet u ⟨1,0⟩ = 2 ∧
      checkMeet _ _ jet u = false ∧ checkMeet _ _ jet 0 = false := by
  decide

end PrimeFieldFactorization.RiemannRoch
