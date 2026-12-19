module

public import FactorizationAlgebra.BranchRegularOrSplit

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Only nonzero represented rows contribute, so absent high rows do
not impose fictitious fuel. X-degree is measured inside each Y-row. -/
def branchRowWeight (P : K[X][X]) : ℕ :=
  ((Finset.range q).filter (fun j => P.coeff j ≠ 0)).sup
    (fun j => q * (P.coeff j).natDegree + j)

omit [NeZero q] in
theorem branchRowWeight_le (P : K[X][X]) (j : ℕ) (hj : j < q) (hn : P.coeff j ≠ 0) :
    q * (P.coeff j).natDegree + j ≤ branchRowWeight q P := by
  apply Finset.le_sup (f := fun i => q * (P.coeff i).natDegree + i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hn⟩

omit [NeZero q] in
theorem branchRowWeight_attained (P : K[X][X]) (hr : P.natDegree < q) (hn : P ≠ 0) :
    ∃ j < q, P.coeff j ≠ 0 ∧ branchRowWeight q P = q * (P.coeff j).natDegree + j := by
  have H : ((Finset.range q).filter (fun j => P.coeff j ≠ 0)).Nonempty :=
    ⟨P.natDegree, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hr, by rwa [coeff_natDegree, leadingCoeff_ne_zero]⟩⟩
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup _ H (fun j => q * (P.coeff j).natDegree + j)
  exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, he⟩

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Raw coefficient update, before using that the input is q-reduced. -/
theorem stripBranchY_coeff (P : K[X][X]) (j : ℕ) :
    (stripBranchY F q P).coeff j =
      P.coeff (j + 1) + if j = q - 1 then P.coeff 0 /ₘ F else 0 := by
  have hdiv : (P /ₘ X).coeff j = P.coeff (j+1) := by
    simpa using coeff_divByMonic_X_sub_C_rec P 0 j
  rw [stripBranchY, coeff_add, hdiv, C_mul_X_pow_eq_monomial, coeff_monomial]
  split_ifs with h₁ <;> simp_all [eq_comm]

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_reduced (P : K[X][X]) (hr : P.natDegree < q) :
    (stripBranchY F q P).natDegree < q := by
  suffices hh : (stripBranchY F q P).natDegree ≤ q - 1 by
    have := NeZero.pos q
    omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [stripBranchY_coeff, ite_eq_right (by omega), add_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Exact weight drop of a nonzero wrapped row. Its degree loses
deg F by the checked exact division, while its Y-index becomes q−1. -/
theorem stripBranchY_wrapped_drop (hm : F.Monic) (hpos : 0 < F.natDegree)
    (P : K[X][X]) (hc : P.coeff 0 %ₘ F = 0) (hn : P.coeff 0 /ₘ F ≠ 0) :
    (q * (P.coeff 0 /ₘ F).natDegree + (q - 1)) + (q * (F.natDegree - 1) + 1) =
      q * (P.coeff 0).natDegree := by
  have he := modByMonic_add_div (P.coeff 0) F
  rw [hc, zero_add] at he
  have hd := congrArg natDegree he
  rw [natDegree_mul hm.ne_zero hn] at hd
  rw [← hd, Nat.mul_add]
  have hq := NeZero.pos q
  have hh := Nat.mul_add q (F.natDegree - 1) 1
  rw [Nat.sub_add_cancel hpos, Nat.mul_one] at hh
  omega

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_row_lt (hm : F.Monic) (hpos : 0 < F.natDegree)
    (P : K[X][X]) (hr : P.natDegree < q) (hc : P.coeff 0 %ₘ F = 0)
    (j : ℕ) (hj : j < q) (hn : (stripBranchY F q P).coeff j ≠ 0) :
    q * ((stripBranchY F q P).coeff j).natDegree + j < branchRowWeight q P := by
  by_cases he : j = q - 1
  · have hjq : j+1=q := by have := NeZero.pos q; omega
    have hcoeff : (stripBranchY F q P).coeff j = P.coeff 0 /ₘ F := by
      rw [stripBranchY_coeff, ite_eq_left he, hjq, coeff_eq_zero_of_natDegree_lt hr, zero_add]
    have hn' : P.coeff 0 /ₘ F ≠ 0 := hcoeff ▸ hn
    have hp : P.coeff 0 ≠ 0 := by
      intro hz
      simp [hz] at hn'
    have hle := branchRowWeight_le q P 0 (NeZero.pos q) hp
    have hdrop := stripBranchY_wrapped_drop F q hm hpos P hc hn'
    rw [hcoeff, he]
    omega
  · have hcoeff : (stripBranchY F q P).coeff j = P.coeff (j+1) := by
      rw [stripBranchY_coeff, ite_eq_right he, add_zero]
    have hle := branchRowWeight_le q P (j+1) (by omega) (hcoeff ▸ hn)
    rw [hcoeff]
    omega

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_weight_le (hm : F.Monic) (hpos : 0 < F.natDegree)
    (P : K[X][X]) (hr : P.natDegree < q) (hc : P.coeff 0 %ₘ F = 0) :
    branchRowWeight q (stripBranchY F q P) ≤ branchRowWeight q P := by
  apply Finset.sup_le
  intro j hj
  have H := Finset.mem_filter.mp hj
  exact (stripBranchY_row_lt F q hm hpos P hr hc j (Finset.mem_range.mp H.1) H.2).le

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_weight_lt (hm : F.Monic) (hpos : 0 < F.natDegree)
    (P : K[X][X]) (hr : P.natDegree < q) (hc : P.coeff 0 %ₘ F = 0)
    (hn : stripBranchY F q P ≠ 0) :
    branchRowWeight q (stripBranchY F q P) < branchRowWeight q P := by
  obtain ⟨j,hj,hj0,he⟩ := branchRowWeight_attained q (stripBranchY F q P)
    (stripBranchY_reduced F q P hr) hn
  rw [he]
  exact stripBranchY_row_lt F q hm hpos P hr hc j hj hj0

theorem branchRowWeight_zero_scalar (P : K[X][X]) (hr : P.natDegree < q)
    (hn : P ≠ 0) (hw : branchRowWeight q P = 0) :
    ∃ a : K, a ≠ 0 ∧ P = C (C a) := by
  obtain ⟨j,hj,hj0,he⟩ := branchRowWeight_attained q P hr hn
  rw [hw] at he
  have hjz : j = 0 := by omega
  subst j
  have hd0 : (P.coeff 0).natDegree = 0 := by
    exact (Nat.mul_eq_zero.mp (by omega : q * (P.coeff 0).natDegree = 0)).resolve_left (NeZero.ne q)
  have he0 := eq_C_of_natDegree_eq_zero hd0
  let a := (P.coeff 0).coeff 0
  refine ⟨a, ?_, ?_⟩
  · intro ha
    apply hj0
    rw [he0, show (P.coeff 0).coeff 0 = 0 from ha, C_0]
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change P.coeff i = (C (C a) : K[X][X]).coeff i
    by_cases hi : i = 0
    · subst i
      simpa only [coeff_C_zero] using he0
    · rw [coeff_C, ite_eq_right hi]
      by_cases hil : i < q
      · by_contra! hne
        have hle := branchRowWeight_le q P i hil hne
        omega
      · exact coeff_eq_zero_of_natDegree_lt (by omega)

omit [NeZero q] in
/-- Raw width yields a bound on the weighted denominator work without
visiting a marked point. The bound is strict for a nonzero reduced row
polynomial. Weight itself stays monotone also on the numerator. -/
theorem branchRowWeight_lt_width (P : K[X][X]) (hr : P.natDegree < q) (hn : P ≠ 0)
    (W : ℕ) (hw : ∀ j < q, P.coeff j ≠ 0 → (P.coeff j).natDegree < W) :
    branchRowWeight q P < q * W := by
  obtain ⟨j,hj,hj0,he⟩ := branchRowWeight_attained q P hr hn
  rw [he]
  have hdeg := hw j hj hj0
  calc
    _ < q * ((P.coeff j).natDegree + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ q * W := Nat.mul_le_mul_left q hdeg

/-- A full strip simultaneously preserves syntactic reducedness of both
polynomials, the denominator's nonzero value in the real cover, and
the actual equation N=hD. -/
theorem branchWeight_strip_invariants (hm : F.Monic) (hpos : 0 < F.natDegree)
    (h : CoverFunctionField F q) (N D : K[X][X])
    (hNr : N.natDegree < q) (hDr : D.natDegree < q)
    (hd : branchCoverMk F q D ≠ 0)
    (hc : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    (stripBranchY F q N).natDegree < q ∧ (stripBranchY F q D).natDegree < q ∧
    branchCoverMk F q (stripBranchY F q D) ≠ 0 ∧
    branchCoverMk F q (stripBranchY F q N) = h * branchCoverMk F q (stripBranchY F q D) ∧
    branchRowWeight q (stripBranchY F q D) < branchRowWeight q D ∧
    branchRowWeight q (stripBranchY F q N) ≤ branchRowWeight q N := by
  have hd' : branchCoverMk F q (stripBranchY F q D) ≠ 0 := by
    intro hz
    have H := congrArg (coverChartMap F q) (stripBranchY_mul F q D hc.2)
    rw [map_mul] at H
    change coverChartMap F q (yCoord F q) * branchCoverMk F q (stripBranchY F q D) =
      branchCoverMk F q D at H
    rw [hz, mul_zero] at H
    exact hd H.symm
  have hd_raw : stripBranchY F q D ≠ 0 := by
    intro hz
    apply hd'
    change coverChartMap F q (AdjoinRoot.mk (equation F q) (stripBranchY F q D)) = 0
    rw [hz, map_zero, map_zero]
  exact ⟨stripBranchY_reduced F q N hNr, stripBranchY_reduced F q D hDr, hd',
    stripBranchPair_preserves F q hm h N D hc.1 hc.2 hrep,
    stripBranchY_weight_lt F q hm hpos D hDr hc.2 hd_raw,
    stripBranchY_weight_le F q hm hpos N hNr hc.1⟩

/-- A deterministic fuel derived from the exact representation. All
outputs still use the same original F; the caller need not supply an
order, a root, a coverage list, or an estimated local minimum. -/
def branchWeightedRegularOrSplit (N D : K[X][X]) : Option (BranchRegularOrSplitOutput K) :=
  branchRegularOrSplit F q (branchRowWeight q D) N D

theorem branchRegularOrSplit_complete_of_weight
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (h : CoverFunctionField F q)
    (hh : ∀ t (ht : F.IsRoot t), stripMarkValuation F q hsep t ht h = 1)
    (fuel : ℕ) (N D : K[X][X]) (hNr : N.natDegree < q) (hDr : D.natDegree < q)
    (hd : branchCoverMk F q D ≠ 0) (hcap : branchRowWeight q D ≤ fuel)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    ∃ out, branchRegularOrSplit F q fuel N D = some out := by
  induction fuel generalizing N D with
  | zero =>
    have hd_raw : D ≠ 0 := by
      intro hz
      apply hd
      change coverChartMap F q (AdjoinRoot.mk (equation F q) D) = 0
      rw [hz, map_zero, map_zero]
    obtain ⟨a,ha,he⟩ := branchRowWeight_zero_scalar q D hDr hd_raw (by omega)
    have hready : branchDenomGcd F D = 1 := by
      apply (split_test_endpoints F (D.coeff 0) hm hs hsep).2.1.mpr
      intro t ht
      simpa only [he, coeff_C_zero, eval_C] using ha
    exact ⟨.regular N D, by simp [branchRegularOrSplit, hready]⟩
  | succ fuel ih =>
    by_cases hu : branchDenomGcd F D = 1
    · exact ⟨.regular N D, by simp [branchRegularOrSplit, hu]⟩
    · by_cases hf : branchDenomGcd F D = F
      · have hc := branchRegularOrSplit_full_rows F q hm hs hsep h hh N D hrep hf
        obtain ⟨hnr,hdr,hd0,hr,hw,_⟩ := branchWeight_strip_invariants F q hm hpos
          h N D hNr hDr hd hc hrep
        obtain ⟨out,he⟩ := ih _ _ hnr hdr hd0 (by omega) hr
        refine ⟨out, ?_⟩
        rw [branchRegularOrSplit, ite_eq_right hu, ite_eq_left hf, ite_eq_left hc]
        exact he
      · exact ⟨.split (branchDenomGcd F D) (F /ₘ branchDenomGcd F D),
          by simp [branchRegularOrSplit, hu, hf]⟩

theorem branchWeightedRegularOrSplit_checked
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (h : CoverFunctionField F q)
    (hh : ∀ t (ht : F.IsRoot t), stripMarkValuation F q hsep t ht h = 1)
    (N D : K[X][X]) (hNr : N.natDegree < q) (hDr : D.natDegree < q)
    (hd : branchCoverMk F q D ≠ 0)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    ∃ out, branchWeightedRegularOrSplit F q N D = some out ∧
      branchRegularOrSplitSpec F q h out := by
  obtain ⟨out,he⟩ := branchRegularOrSplit_complete_of_weight F q hm hs hsep hpos h hh
      (branchRowWeight q D) N D hNr hDr hd le_rfl hrep
  exact ⟨out,he,branchRegularOrSplit_sound F q hm hs hsep h _ N D hrep out he⟩

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_wrap_only (hm : F.Monic) :
    stripBranchY F q (C F) = X ^ (q - 1) := by
  have hf := modByMonic_add_div F F
  rw [(modByMonic_eq_zero_iff_dvd hm).mpr dvd_rfl, zero_add] at hf
  have hdiv : F /ₘ F = 1 := mul_left_cancel₀ hm.ne_zero (hf.trans (mul_one F).symm)
  have hc : ((C F : K[X][X]) /ₘ X) = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    change (((C F : K[X][X]) /ₘ X).coeff j) = 0
    simpa [coeff_C] using coeff_divByMonic_X_sub_C_rec (C F) (0 : K[X]) j
  simp [stripBranchY, hc, hdiv]

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- A full wrap control, also valid at q=1: raw Y^q=F returns to the
nonzero scalar after exactly q applications of the represented rule. -/
theorem stripBranchY_full_turn (hm : F.Monic) :
    (stripBranchY F q)^[q] (C F) = 1 := by
  have hpow (n : ℕ) : (stripBranchY F q)^[n] (X ^ n) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, pow_succ', stripBranchY_visible_factor F q]
      exact ih
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (NeZero.pos q)
  calc
    _ = (stripBranchY F q)^[(q-1)+1] (C F) :=
      congrArg (fun n => (stripBranchY F q)^[n] (C F)) hq.symm
    _ = _ := by
      rw [Function.iterate_succ_apply, stripBranchY_wrap_only F q hm]
      exact hpow (q-1)

end

end FactorizationAlgebra.CyclicCoverMarks
