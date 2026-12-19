module

public import FactorizationAlgebra.BranchStripY
public import FactorizationAlgebra.ProperSplit

@[expose] public section

open scoped Polynomial
open Polynomial WithZero
open PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Result tags are disjoint: a regular fraction is not a split, and
fuel refusal is represented by none rather than by a negative answer. -/
inductive BranchRegularOrSplitOutput (K : Type*) [Field K]
  | regular (N D : K[X][X])
  | split (left right : K[X])

def branchDenomGcd (D : K[X][X]) : K[X] :=
  normalize (EuclideanDomain.gcd F (D.coeff 0))

/-- The arithmetic trichotomy always uses the same original F.
Each recursive call performs one checked Y-strip, spending one fuel. -/
def branchRegularOrSplit : ℕ → K[X][X] → K[X][X] → Option (BranchRegularOrSplitOutput K)
  | 0, N, D =>
    let g := branchDenomGcd F D
    if g = 1 then some (.regular N D)
    else if g = F then none
    else some (.split g (F /ₘ g))
  | fuel + 1, N, D =>
    let g := branchDenomGcd F D
    if g = 1 then some (.regular N D)
    else if g = F then
      if N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0 then
        branchRegularOrSplit fuel (stripBranchY F q N) (stripBranchY F q D)
      else none
    else some (.split g (F /ₘ g))

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem branchDenomGcd_proper (hm : F.Monic) (hsep : F.Separable) (D : K[X][X])
    (hu : branchDenomGcd F D ≠ 1) (hf : branchDenomGcd F D ≠ F) :
    ProperSplit F (branchDenomGcd F D) (F /ₘ branchDenomGcd F D) := by
  let g := branchDenomGcd F D
  obtain ⟨hl,hr,hprod,_,_,_⟩ := split_test_monic_gcd F (D.coeff 0) hm hsep
  change g.Monic at hl
  change (F /ₘ g).Monic at hr
  change g * (F /ₘ g) = F at hprod
  have hp : 0 < g.natDegree := Nat.pos_of_ne_zero (fun e => hu (hl.natDegree_eq_zero.mp e))
  have hcp : 0 < (F /ₘ g).natDegree := Nat.pos_of_ne_zero (fun e => hf (by
    have hc := hr.natDegree_eq_zero.mp e
    simpa only [hc, mul_one] using hprod))
  apply properSplit_of_degree_test hm hl hprod hp
  rw [← hprod, hl.natDegree_mul hr]
  exact Nat.lt_add_of_pos_right hcp

/-- Exact specification tied to the caller's original F and same h. -/
def branchRegularOrSplitSpec (h : CoverFunctionField F q) :
    BranchRegularOrSplitOutput K → Prop
  | .regular N D =>
    ∃ r : CommonBranchFraction F q h,
      r.numerator = branchChartMk F q N ∧ r.denominator = branchChartMk F q D
  | .split g c => ProperSplit F g c

theorem branchRegularOrSplit_sound (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q) (fuel : ℕ) (N D : K[X][X])
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (out : BranchRegularOrSplitOutput K)
    (he : branchRegularOrSplit F q fuel N D = some out) :
    branchRegularOrSplitSpec F q h out := by
  have hregular (A B : K[X][X])
      (hv : branchCoverMk F q A = h * branchCoverMk F q B)
      (hu : branchDenomGcd F B = 1) :
      branchRegularOrSplitSpec F q h (.regular A B) :=
    ⟨⟨branchChartMk F q A, branchChartMk F q B, hv,
      (branchDenomReady_iff F q hm hs hsep B).mp hu⟩, rfl,rfl⟩
  induction fuel generalizing N D with
  | zero =>
    by_cases hu : branchDenomGcd F D = 1
    · simp [branchRegularOrSplit, hu] at he
      subst out
      exact hregular N D hrep hu
    · by_cases hf : branchDenomGcd F D = F
      · simp only [branchRegularOrSplit, ite_eq_right hu, ite_eq_left hf, reduceCtorEq] at he
      · simp [branchRegularOrSplit, hu, hf] at he
        subst out
        exact branchDenomGcd_proper F hm hsep D hu hf
  | succ fuel ih =>
    by_cases hu : branchDenomGcd F D = 1
    · simp [branchRegularOrSplit, hu] at he
      subst out
      exact hregular N D hrep hu
    · by_cases hf : branchDenomGcd F D = F
      · by_cases hr : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
        · apply ih (stripBranchY F q N) (stripBranchY F q D)
            (stripBranchPair_preserves F q hm h N D hr.1 hr.2 hrep)
          simpa only [branchRegularOrSplit, ite_eq_right hu, ite_eq_left hf, ite_eq_left hr] using he
        · simp only [branchRegularOrSplit, ite_eq_right hu, ite_eq_left hf, ite_eq_right hr, reduceCtorEq] at he
      · simp [branchRegularOrSplit, hu, hf] at he
        subst out
        exact branchDenomGcd_proper F hm hsep D hu hf

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem branchDenomGcd_eq_full_iff
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (D : K[X][X]) :
    branchDenomGcd F D = F ↔ ∀ t, F.IsRoot t → (D.coeff 0).eval t = 0 :=
  (split_test_endpoints F (D.coeff 0) hm hs hsep).1

/-- A full gcd means D vanishes at every mark, not that h is zero.
The shared actual identity and order-zero condition for h imply that
N vanishes too. Hence the two monic division guards really pass. -/
theorem branchRegularOrSplit_full_rows (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q)
    (hh : ∀ t (ht : F.IsRoot t), stripMarkValuation F q hsep t ht h = 1)
    (N D : K[X][X]) (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (hf : branchDenomGcd F D = F) :
    N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0 := by
  have hd := (branchDenomGcd_eq_full_iff F hm hs hsep D).mp hf
  refine ⟨stripConstantRow_of_vanish F hm hs hsep N (fun t ht => ?_),
    stripConstantRow_of_vanish F hm hs hsep D hd⟩
  apply (stripMarkValuation_lt_one_iff F q hsep t ht N).mp
  rw [hrep, map_mul, hh t ht, one_mul]
  exact (stripMarkValuation_lt_one_iff F q hsep t ht D).mpr (hd t ht)

/-- One actual integer order at any original mark gives a sufficient
fuel cap. If orders differ, splitting can occur sooner; no minimum or
root is computed by the arithmetic rule. -/
theorem branchRegularOrSplit_complete_of_one_order
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q)
    (hh : ∀ x (hx : F.IsRoot x), stripMarkValuation F q hsep x hx h = 1)
    (t : K) (ht : F.IsRoot t) (m fuel : ℕ) (hcap : m ≤ fuel)
    (N D : K[X][X]) (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (hord : stripMarkValuation F q hsep t ht (branchCoverMk F q D) = exp (-(m : ℤ))) :
    ∃ out, branchRegularOrSplit F q fuel N D = some out := by
  induction fuel generalizing m N D with
  | zero =>
    have hm0 : m = 0 := by omega
    by_cases hu : branchDenomGcd F D = 1
    · exact ⟨.regular N D, by simp [branchRegularOrSplit, hu]⟩
    · have hnot : branchDenomGcd F D ≠ F := by
        intro hf
        have hd := (branchDenomGcd_eq_full_iff F hm hs hsep D).mp hf t ht
        have hv := (stripMarkValuation_lt_one_iff F q hsep t ht D).mpr hd
        rw [hord, hm0] at hv
        simp at hv
      exact ⟨.split (branchDenomGcd F D) (F /ₘ branchDenomGcd F D), by simp [branchRegularOrSplit, hu, hnot]⟩
  | succ fuel ih =>
    by_cases hu : branchDenomGcd F D = 1
    · exact ⟨.regular N D, by simp [branchRegularOrSplit, hu]⟩
    · by_cases hf : branchDenomGcd F D = F
      · have hd := (branchDenomGcd_eq_full_iff F hm hs hsep D).mp hf t ht
        have hv := (stripMarkValuation_lt_one_iff F q hsep t ht D).mpr hd
        rw [hord, exp_lt_one_iff] at hv
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hr := branchRegularOrSplit_full_rows F q hm hs hsep h hh N D hrep hf
        have hr' := stripBranchPair_preserves F q hm h N D hr.1 hr.2 hrep
        have hord' : stripMarkValuation F q hsep t ht
            (branchCoverMk F q (stripBranchY F q D)) = exp (-(m : ℤ)) := by
          have H := congrArg (fun x => stripMarkValuation F q hsep t ht (coverChartMap F q x))
            (stripBranchY_mul F q D hr.2)
          change stripMarkValuation F q hsep t ht
            (coverChartMap F q (yCoord F q * branchChartMk F q (stripBranchY F q D))) =
              stripMarkValuation F q hsep t ht (branchCoverMk F q D) at H
          rw [map_mul, map_mul, stripMarkValuation_y F q hsep t ht, hord] at H
          rw [show -(↑(m+1) : ℤ) = -1 + -(m : ℤ) by omega, exp_add] at H
          exact mul_left_cancel₀ WithZero.exp_ne_zero H
        obtain ⟨out,he⟩ := ih m (by omega) _ _ hr' hord'
        refine ⟨out, ?_⟩
        rw [branchRegularOrSplit, ite_eq_right hu, ite_eq_left hf, ite_eq_left hr]
        exact he
      · exact ⟨.split (branchDenomGcd F D) (F /ₘ branchDenomGcd F D), by simp [branchRegularOrSplit, hu, hf]⟩

/-- An inequality certificate at one mark suffices: the denominator
has valuation at least exp(−fuel). No exact integer order must be
provided to the caller. -/
theorem branchRegularOrSplit_complete_of_bound (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (h : CoverFunctionField F q)
    (hh : ∀ x (hx : F.IsRoot x), stripMarkValuation F q hsep x hx h = 1)
    (t : K) (ht : F.IsRoot t) (fuel : ℕ) (N D : K[X][X])
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (hbound : exp (-(fuel : ℤ)) ≤
      stripMarkValuation F q hsep t ht (branchCoverMk F q D)) :
    ∃ out, branchRegularOrSplit F q fuel N D = some out := by
  let hp := branchRootProof F q t ht
  have hder := stripRootDerivative F hsep t ht
  have hd : branchCoverMk F q D ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hbound
    exact WithZero.exp_ne_zero (le_antisymm hbound zero_le)
  obtain ⟨m,u,hu⟩ := branchSignedUnit_exists F q t hp ht hder _ hd
  have hmv :
      stripMarkValuation F q hsep t ht (branchCoverMk F q D) = exp (-m) :=
    (branchValuation_of_signedUnit F q t hp ht hder _ m u hu).1
  have hnon :
      stripMarkValuation F q hsep t ht (branchCoverMk F q D) ≤ 1 := by
    change branchValuation F q t hp ht hder
      (coverChartMap F q (branchChartMk F q D)) ≤ 1
    rw [← coverMarkFieldMap_on_chart F (NeZero.ne q) t hp]
    exact branchValuation_le_one_map F q t hp ht hder _
  rw [hmv, ← exp_zero, exp_le_exp] at hnon
  rw [hmv, exp_le_exp] at hbound
  have hmto : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  apply branchRegularOrSplit_complete_of_one_order F q hm hs hsep h hh t ht
    m.toNat fuel (by omega) N D hrep
  rwa [hmto]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Every success of the original uniform stripper is retained, with
exactly its released numerator and denominator. -/
theorem branchRegularOrSplit_agrees_on_regular
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (fuel : ℕ)
    (N D N' D' : K[X][X])
    (he : stripBranchPair F q fuel N D = some (N',D')) :
    branchRegularOrSplit F q fuel N D = some (.regular N' D') := by
  induction fuel generalizing N D with
  | zero =>
    by_cases hr : branchDenomReady F D
    · have hgu : branchDenomGcd F D = 1 := hr
      simp [stripBranchPair, hr] at he
      rcases he with ⟨rfl,rfl⟩
      simp [branchRegularOrSplit, hgu]
    · simp [stripBranchPair, hr] at he
  | succ fuel ih =>
    by_cases hr : branchDenomReady F D
    · have hgu : branchDenomGcd F D = 1 := hr
      simp [stripBranchPair, hr] at he
      rcases he with ⟨rfl,rfl⟩
      simp [branchRegularOrSplit, hgu]
    · have hgu : branchDenomGcd F D ≠ 1 := hr
      by_cases hc : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
      · have hf : branchDenomGcd F D = F := by
          apply (branchDenomGcd_eq_full_iff F hm hs hsep D).mpr
          intro t ht
          obtain ⟨p,hp⟩ := (modByMonic_eq_zero_iff_dvd hm).mp hc.2
          rw [hp, eval_mul, show F.eval t = 0 from ht, zero_mul]
        rw [branchRegularOrSplit, ite_eq_right hgu, ite_eq_left hf, ite_eq_left hc]
        apply ih
        simpa [stripBranchPair, hr, hc] using he
      · simp [stripBranchPair, hr, hc] at he

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- An actual hit and miss in the current denominator force an immediate
factor and exact complementary quotient, including at fuel zero. -/
theorem branchRegularOrSplit_mixed_marks
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (a b : K) (ha : F.IsRoot a) (hb : F.IsRoot b) (fuel : ℕ)
    (N D : K[X][X]) (hzero : (D.coeff 0).eval a = 0)
    (hnon : (D.coeff 0).eval b ≠ 0) :
    branchRegularOrSplit F q fuel N D =
      some (.split (branchDenomGcd F D) (F /ₘ branchDenomGcd F D)) ∧
    ProperSplit F (branchDenomGcd F D) (F /ₘ branchDenomGcd F D) := by
  have hu : branchDenomGcd F D ≠ 1 := by
    intro he
    exact ((split_test_endpoints F (D.coeff 0) hm hs hsep).2.1.mp he a ha) hzero
  have hf : branchDenomGcd F D ≠ F := by
    intro he
    exact hnon ((branchDenomGcd_eq_full_iff F hm hs hsep D).mp he b hb)
  refine ⟨?_, branchDenomGcd_proper F hm hsep D hu hf⟩
  cases fuel <;> simp [branchRegularOrSplit, hu, hf]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- The prior mixed-order refusal now returns a proper factor of F. -/
theorem branchRegularOrSplit_mixed_root_splits
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (a b : K) (ha : F.IsRoot a) (hb : F.IsRoot b) (hba : b ≠ a) (fuel : ℕ) :
    let P : K[X][X] := C (X - C a)
    branchRegularOrSplit F q fuel P P = some (.split (X - C a) (F /ₘ (X - C a))) ∧
      ProperSplit F (X - C a) (F /ₘ (X - C a)) := by
  let P : K[X][X] := C (X - C a)
  have h0 : (P.coeff 0).eval a = 0 := by simp [P]
  have hn : (P.coeff 0).eval b ≠ 0 := by
    simpa only [P, coeff_C_zero, eval_sub, eval_X, eval_C, sub_ne_zero] using hba
  obtain ⟨he,hp⟩ := branchRegularOrSplit_mixed_marks F q hm hs hsep a b ha hb fuel P P h0 hn
  have hd : branchDenomGcd F P ∣ X - C a := by
    simpa only [branchDenomGcd, P, coeff_C_zero] using
      (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right F (X - C a)))
  have hg : branchDenomGcd F P = X - C a :=
    (eq_of_monic_of_dvd_of_natDegree_le hp.leftMonic (monic_X_sub_C a) hd
      (by rw [natDegree_X_sub_C]; exact hp.leftPositive)).symm
  rw [hg] at he hp
  exact ⟨he,hp⟩

end

end FactorizationAlgebra.CyclicCoverMarks
