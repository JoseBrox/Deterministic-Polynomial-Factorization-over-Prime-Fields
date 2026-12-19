module

public import FactorizationAlgebra.CommonBranchResidue

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain
open PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Divide a raw Y-polynomial by one Y on the actual curve, when its
constant row is divisible by F. The correction uses Y^q=F(X). -/
def stripBranchY (P : K[X][X]) : K[X][X] :=
  P /ₘ X + C (P.coeff 0 /ₘ F) * X ^ (q - 1)

abbrev branchChartMk (P : K[X][X]) : Chart F q :=
  AdjoinRoot.mk (equation F q) P

abbrev branchCoverMk (P : K[X][X]) : CoverFunctionField F q :=
  coverChartMap F q (branchChartMk F q P)

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripBranchY_mul (P : K[X][X]) (hc : P.coeff 0 %ₘ F = 0) :
    yCoord F q * branchChartMk F q (stripBranchY F q P) = branchChartMk F q P := by
  have hp := modByMonic_add_div P X
  rw [modByMonic_X, ← coeff_zero_eq_eval_zero] at hp
  have hf := modByMonic_add_div (P.coeff 0) F
  rw [hc, zero_add] at hf
  have hy : yCoord F q ^ q = AdjoinRoot.of (equation F q) F :=
    sub_eq_zero.mp (by simpa [equation, yCoord] using AdjoinRoot.eval₂_root (equation F q))
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (NeZero.pos q)
  have hp' := congrArg (AdjoinRoot.mk (equation F q)) hp
  simp only [map_add, map_mul, AdjoinRoot.mk_C] at hp'
  change _ = (AdjoinRoot.mk (equation F q)) P
  rw [← hp']
  change _ = _ + yCoord F q * branchChartMk F q (P /ₘ X)
  simp only [stripBranchY, map_add, map_mul, map_pow, AdjoinRoot.mk_C, mul_add]
  change yCoord F q * branchChartMk F q (P /ₘ X) +
      yCoord F q * (AdjoinRoot.of (equation F q) (P.coeff 0 /ₘ F) * yCoord F q ^ (q - 1)) = _
  rw [show yCoord F q * (AdjoinRoot.of (equation F q) (P.coeff 0 /ₘ F) * yCoord F q ^ (q - 1)) =
      (yCoord F q ^ (q - 1) * yCoord F q) * AdjoinRoot.of (equation F q) (P.coeff 0 /ₘ F) by ring,
    ← pow_succ, hq, hy, ← map_mul, hf, add_comm]

omit [DecidableEq K] in
theorem branchCoverY_ne_zero (hm : F.Monic) :
    coverChartMap F q (yCoord F q) ≠ 0 := by
  intro hz
  have hy : yCoord F q ^ q = AdjoinRoot.of (equation F q) F :=
    sub_eq_zero.mp (by simpa [equation, yCoord] using AdjoinRoot.eval₂_root (equation F q))
  have H := congrArg (coverChartMap F q) hy
  rw [map_pow, hz, zero_pow (NeZero.ne q), coverChartMap_of] at H
  exact RatFunc.algebraMap_ne_zero hm.ne_zero
    ((algebraMap (RatFunc K) (CoverFunctionField F q)).injective
      (H.symm.trans (map_zero _).symm))

omit [DecidableEq K] in
theorem stripBranchPair_preserves (hm : F.Monic) (h : CoverFunctionField F q)
    (N D : K[X][X]) (hn : N.coeff 0 %ₘ F = 0) (hd : D.coeff 0 %ₘ F = 0)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    branchCoverMk F q (stripBranchY F q N) = h * branchCoverMk F q (stripBranchY F q D) := by
  have hN := congrArg (coverChartMap F q) (stripBranchY_mul F q N hn)
  have hD := congrArg (coverChartMap F q) (stripBranchY_mul F q D hd)
  rw [map_mul] at hN hD
  change coverChartMap F q (branchChartMk F q N) = h * coverChartMap F q (branchChartMk F q D) at hrep
  rw [← hN, ← hD, mul_left_comm h] at hrep
  exact mul_left_cancel₀ (branchCoverY_ne_zero F q hm) hrep

/-- An arithmetic denominator guard on the original f, in base polynomial
coordinates. A false result means this representation is not ready. -/
def branchDenomReady (P : K[X][X]) : Prop :=
  normalize (EuclideanDomain.gcd F (P.coeff 0)) = 1

instance (P : K[X][X]) : Decidable (branchDenomReady F P) :=
  inferInstanceAs (Decidable (normalize (EuclideanDomain.gcd F (P.coeff 0)) = 1))

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem branchDenomReady_iff (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (P : K[X][X]) :
    branchDenomReady F P ↔ ∀ t (ht : F.IsRoot t),
      branchEval F q t (branchRootProof F q t ht) (branchChartMk F q P) ≠ 0 := by
  rw [branchDenomReady, (split_test_endpoints F (P.coeff 0) hm hs hsep).2.1]
  apply forall_congr' (fun t => forall_congr' (fun ht => ?_))
  change _ ↔ evalPoint F q t 0 (branchRootProof F q t ht) (AdjoinRoot.mk (equation F q) P) ≠ 0
  rw [finite_mark_value]

/-- At each step either emit the current regular pair, or check actual
divisibility of both constant rows before one Y-removal. No root list
or local fraction list is inspected. Fuel exhaustion is a decline. -/
def stripBranchPair : ℕ → K[X][X] → K[X][X] → Option (K[X][X] × K[X][X])
  | 0, N, D => if branchDenomReady F D then some (N,D) else none
  | fuel + 1, N, D =>
    if branchDenomReady F D then some (N,D)
    else if N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0 then
      stripBranchPair fuel (stripBranchY F q N) (stripBranchY F q D)
    else none

theorem stripBranchPair_sound (hm : F.Monic)
    (h : CoverFunctionField F q) (fuel : ℕ) (N D N' D' : K[X][X])
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (he : stripBranchPair F q fuel N D = some (N',D')) :
    branchCoverMk F q N' = h * branchCoverMk F q D' ∧ branchDenomReady F D' := by
  induction fuel generalizing N D with
  | zero =>
    by_cases hr : branchDenomReady F D
    · simp [stripBranchPair, hr] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨hrep,hr⟩
    · simp [stripBranchPair, hr] at he
  | succ fuel ih =>
    by_cases hr : branchDenomReady F D
    · simp [stripBranchPair, hr] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨hrep,hr⟩
    · by_cases hh : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
      · apply ih (stripBranchY F q N) (stripBranchY F q D)
          (stripBranchPair_preserves F q hm h N D hh.1 hh.2 hrep)
        simpa only [stripBranchPair, ite_eq_right hr, ite_eq_left hh] using he
      · simp [stripBranchPair, hr, hh] at he

/-- Semantic return adapter: a checked successful strip actually provides
the single same-function affine-chart fraction used by CommonBranchResidue. -/
def stripBranchPair_reply (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q) (fuel : ℕ) (N D N' D' : K[X][X])
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (he : stripBranchPair F q fuel N D = some (N',D')) : CommonBranchFraction F q h where
  numerator := branchChartMk F q N'
  denominator := branchChartMk F q D'
  sameValue := (stripBranchPair_sound F q hm h fuel N D N' D' hrep he).1
  regular := (branchDenomReady_iff F q hm hs hsep D').mp
    (stripBranchPair_sound F q hm h fuel N D N' D' hrep he).2

omit [DecidableEq K] in
theorem stripRootDerivative (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    F.derivative.eval t ≠ 0 := by
  have H := Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id K) hsep
    (show F.eval₂ (RingHom.id K) t = 0 by rw [eval₂_id]; exact ht)
  simpa only [eval₂_id] using H

/-- An original root of the separable polynomial has a genuine simple
marked valuation, not merely a supplied list of local orders. -/
def stripMarkValuation (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    Valuation (CoverFunctionField F q) ℤᵐ⁰ :=
  branchValuation F q t (branchRootProof F q t ht) ht
    (stripRootDerivative F hsep t ht)

omit [DecidableEq K] in
theorem stripMarkValuation_y (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    stripMarkValuation F q hsep t ht (coverChartMap F q (yCoord F q)) = exp (-1 : ℤ) := by
  let hp := branchRootProof F q t ht
  have he : coverChartMap F q (yCoord F q) =
      branchFieldMap F q t hp (↑(1 : (BranchRing F q t hp)ˣ)) *
        branchFieldMap F q t hp (branchY F q t hp) ^ (1 : ℤ) := by
    simp only [Units.val_one, map_one, zpow_one, one_mul]
    exact (coverMarkFieldMap_on_chart F (NeZero.ne q) t hp (yCoord F q)).symm
  exact (branchValuation_of_signedUnit F q t hp ht (stripRootDerivative F hsep t ht) _ 1 1 he).1

omit [DecidableEq K] in
/-- Strictly positive order of a chart element is exactly vanishing of
the represented constant row at the original mark. -/
theorem stripMarkValuation_lt_one_iff (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (P : K[X][X]) :
    stripMarkValuation F q hsep t ht (branchCoverMk F q P) < 1 ↔ (P.coeff 0).eval t = 0 := by
  let hp := branchRootProof F q t ht
  let R := BranchRing F q t hp
  let : IsDomain R := branchRing_domain F q t hp
  let : IsLocalRing R := branchRing_local F q t hp
  let : IsDiscreteValuationRing R := branchRing_dvr F q t hp ht
    (stripRootDerivative F hsep t ht)
  let : IsDedekindDomain R := inferInstance
  let : Algebra R (CoverFunctionField F q) := (branchFieldMap F q t hp).toAlgebra
  let : IsFractionRing R (CoverFunctionField F q) := branchField_isFractionRing F q t hp
  change stripMarkValuation F q hsep t ht (coverChartMap F q (branchChartMk F q P)) < 1 ↔ _
  rw [← coverMarkFieldMap_on_chart F (NeZero.ne q) t hp]
  unfold stripMarkValuation branchValuation
  dsimp only
  change (HeightOneSpectrum.valuation (CoverFunctionField F q) _)
    (algebraMap R (CoverFunctionField F q)
      (algebraMap (Chart F q) R (branchChartMk F q P))) < 1 ↔ _
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  change ¬ IsUnit (algebraMap (Chart F q) R (branchChartMk F q P)) ↔ _
  rw [← localResidue_ne_zero_iff_unit (branchEval F q t hp), not_not, localResidue_map]
  change evalPoint F q t 0 hp (branchChartMk F q P) = 0 ↔ _
  rw [finite_mark_value]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem stripConstantRow_of_vanish (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (P : K[X][X]) (hv : ∀ t, F.IsRoot t → (P.coeff 0).eval t = 0) :
    P.coeff 0 %ₘ F = 0 := by
  apply (modByMonic_eq_zero_iff_dvd hm).mpr
  apply AdjoinRoot.mk_eq_zero.mp
  apply mark_zero_of_all_specializations F hm hs hsep
  intro t ht
  rw [mark_specialization_mk, hv t ht]

/-- Complete, not just sound, on the uniform-order case: if the actual
same-function denominator has order m at every original mark, and the
correcting function is a unit at each of those marks, m coherent
strips find a common regular fraction. The program itself reads no
orders; it uses only the checked residue and divisibility operations. -/
theorem stripBranchPair_uniform_complete (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q) (hh : ∀ t (ht : F.IsRoot t), stripMarkValuation F q hsep t ht h = 1)
    (m : ℕ) (N D : K[X][X])
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D)
    (hord : ∀ t (ht : F.IsRoot t),
      stripMarkValuation F q hsep t ht (branchCoverMk F q D) = exp (-(m : ℤ))) :
    ∃ N' D', stripBranchPair F q m N D = some (N',D') := by
  induction m generalizing N D with
  | zero =>
    have hd : branchDenomReady F D := by
      apply (PrimeFieldFactorization.split_test_endpoints F (D.coeff 0) hm hs hsep).2.1.mpr
      intro t ht hz
      have hv := (stripMarkValuation_lt_one_iff F q hsep t ht D).mpr hz
      rw [hord t ht] at hv
      simp at hv
    exact ⟨N,D,by simp [stripBranchPair, hd]⟩
  | succ m ih =>
    by_cases hr : branchDenomReady F D
    · exact ⟨N,D,by simp [stripBranchPair, hr]⟩
    · have hDl (t : K) (ht : F.IsRoot t) :
          stripMarkValuation F q hsep t ht (branchCoverMk F q D) < 1 := by
        rw [hord t ht, exp_lt_one_iff]
        omega
      have hNl (t : K) (ht : F.IsRoot t) :
          stripMarkValuation F q hsep t ht (branchCoverMk F q N) < 1 := by
        rw [hrep, map_mul, hh t ht, one_mul]
        exact hDl t ht
      have hD := stripConstantRow_of_vanish F hm hs hsep D
        (fun t ht => (stripMarkValuation_lt_one_iff F q hsep t ht D).mp (hDl t ht))
      have hN := stripConstantRow_of_vanish F hm hs hsep N
        (fun t ht => (stripMarkValuation_lt_one_iff F q hsep t ht N).mp (hNl t ht))
      have hr' := stripBranchPair_preserves F q hm h N D hN hD hrep
      have hord' (t : K) (ht : F.IsRoot t) :
          stripMarkValuation F q hsep t ht (branchCoverMk F q (stripBranchY F q D)) =
            exp (-(m : ℤ)) := by
        have H := congrArg (fun x => stripMarkValuation F q hsep t ht (coverChartMap F q x))
          (stripBranchY_mul F q D hD)
        change stripMarkValuation F q hsep t ht
          (coverChartMap F q (yCoord F q * branchChartMk F q (stripBranchY F q D))) =
            stripMarkValuation F q hsep t ht (branchCoverMk F q D) at H
        rw [map_mul, map_mul, stripMarkValuation_y F q hsep t ht, hord t ht] at H
        rw [show -(↑(m+1) : ℤ) = -1 + -(m : ℤ) by omega, exp_add] at H
        exact mul_left_cancel₀ WithZero.exp_ne_zero H
      obtain ⟨N',D',he⟩ := ih (stripBranchY F q N) (stripBranchY F q D) hr' hord'
      exact ⟨N',D',by simpa [stripBranchPair, hr, hN, hD] using he⟩


omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] in
/-- A larger fuel cap cannot change a successful result. In particular
the caller may use an upper bound without knowing the uniform order. -/
theorem stripBranchPair_fuel_mono (a b : ℕ) (hab : a ≤ b) (N D N' D' : K[X][X])
    (he : stripBranchPair F q a N D = some (N',D')) :
    stripBranchPair F q b N D = some (N',D') := by
  induction a generalizing b N D with
  | zero =>
    by_cases hr : branchDenomReady F D
    · have hpair : some (N,D) = some (N',D') := by simpa [stripBranchPair, hr] using he
      cases b <;> simpa [stripBranchPair, hr] using hpair
    · simp [stripBranchPair, hr] at he
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      by_cases hr : branchDenomReady F D
      · simpa [stripBranchPair, hr] using he
      · by_cases hc : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
        · rw [stripBranchPair, ite_eq_right hr, ite_eq_left hc]
          apply ih b (by omega)
          simpa [stripBranchPair, hr, hc] using he
        · simp [stripBranchPair, hr, hc] at he

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] in
theorem stripBranchY_visible_factor (P : K[X][X]) :
    stripBranchY F q (X * P) = P := by
  have hc : (X * P).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_X, zero_mul]
  have H := modByMonic_add_div (X * P) X
  rw [modByMonic_X, ← coeff_zero_eq_eval_zero, hc, C_0, zero_add] at H
  have hdiv := mul_left_cancel₀ (X_ne_zero (R := K[X])) H
  simp [stripBranchY, hc, hdiv]

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] in
/-- Reachability control: the initially nonregular pair (Y·P,Y) is
normalized to (P,1) by one actual iteration, for every P. -/
theorem stripBranchPair_reaches_visible_factor (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (hpos : 0 < F.natDegree) (P : K[X][X]) :
    stripBranchPair F q 1 (X * P) X = some (P, 1) := by
  have hx : ¬ branchDenomReady F (X : K[X][X]) := by
    change ¬ normalize (EuclideanDomain.gcd F ((X : K[X][X]).coeff 0)) = 1
    rw [coeff_X_zero, EuclideanDomain.gcd_zero_right, hm.normalize_eq_self]
    intro he
    rw [he, natDegree_one] at hpos
    omega
  have h1 : branchDenomReady F (1 : K[X][X]) := by
    apply (PrimeFieldFactorization.split_test_endpoints F _ hm hs hsep).2.1.mpr
    intro t ht
    simp
  have hc : (X * P).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_X, zero_mul]
  have hdiv : stripBranchY F q (X : K[X][X]) = 1 := by
    simpa only [mul_one] using stripBranchY_visible_factor F q (1 : K[X][X])
  simp [stripBranchPair, hx, hc, stripBranchY_visible_factor, hdiv, h1]

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] in
/-- A real limit: (X−a)/(X−a) is the same constant function but its
denominator vanishes at a and not at another root b. No amount of
simultaneous Y-stripping normalizes this particular representation. -/
theorem stripBranchPair_mixed_root_declines (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (a b : K) (ha : F.IsRoot a) (hb : F.IsRoot b) (hba : b ≠ a)
    (fuel : ℕ) :
    stripBranchPair F q fuel (C (X - C a)) (C (X - C a)) = none := by
  let P : K[X][X] := C (X - C a)
  have hnr : ¬ branchDenomReady F P := by
    intro hr
    have H := (PrimeFieldFactorization.split_test_endpoints F (P.coeff 0) hm hs hsep).2.1.mp hr a ha
    apply H
    simp [P]
  have hnd : ¬ P.coeff 0 %ₘ F = 0 := by
    intro hzero
    have hdiv := (modByMonic_eq_zero_iff_dvd hm).mp hzero
    have hroot := Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hb).trans hdiv)
    apply hba
    simpa [P, Polynomial.IsRoot, sub_eq_zero] using hroot
  change stripBranchPair F q fuel P P = none
  cases fuel <;> simp [stripBranchPair, hnr, hnd]

end

end FactorizationAlgebra.CyclicCoverMarks
