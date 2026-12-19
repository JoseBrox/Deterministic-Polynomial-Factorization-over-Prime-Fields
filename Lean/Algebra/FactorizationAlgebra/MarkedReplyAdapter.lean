module

public import FactorizationAlgebra.MarkedCyclicCaller
public import FactorizationAlgebra.SplitTests

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- Every old mark is a proof-side projection; together they detect zero in
the split, squarefree one-mark algebra. -/
theorem mark_zero_of_all_specializations [DecidableEq K] (P : K[X])
    (hm : P.Monic) (hs : P.Splits) (hsep : P.Separable)
    (a : MarkAlgebra P)
    (ha : ∀ t (ht : P.IsRoot t), markSpecialization P t ht a = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  show Ideal.Quotient.mk (Ideal.span {P}) p = 0
  apply (split_test_zero_and_unit P p hm hs hsep).1.mpr
  intro t
  have ht : P.IsRoot (t : K) := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  simpa only [mark_specialization_mk] using ha t ht

/-- All projections at pairs detect zero in the *actual* simultaneous
quotient. The proof uses a reduced second-coordinate representative and
first-coordinate split evaluation, without introducing a runtime root list. -/
theorem pair_zero_of_all_projections [DecidableEq K] (P F : K[X])
    (hPm : P.Monic) (hPs : P.Splits) (hPsep : P.Separable) (hPpos : 0 < P.natDegree)
    (hFm : F.Monic) (hFs : F.Splits) (hFsep : F.Separable) (hFpos : 0 < F.natDegree)
    (a : RamificationMarkAlgebra P F)
    (ha : ∀ t u (ht : P.IsRoot t) (hu : F.IsRoot u),
      ramificationPairProjection P F t u ht hu a = 0) : a = 0 := by
  let _ : Nontrivial (MarkAlgebra P) := (AdjoinRoot.nontrivial_iff_of_monic hPm).mpr
    (Polynomial.natDegree_pos_iff_degree_pos.mp hPpos)
  let G := F.map (AdjoinRoot.of P)
  have hG : G.Monic := hFm.map _
  let r := AdjoinRoot.modByMonicHom hG a
  have hr : AdjoinRoot.mk G r = a := AdjoinRoot.mk_leftInverse hG a
  have hgdeg : G.natDegree = F.natDegree := hFm.natDegree_map _
  have hg1 : G ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hgdeg; omega
  have hd : r.natDegree < F.natDegree := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    change (AdjoinRoot.modByMonicHom hG (AdjoinRoot.mk G f)).natDegree < _
    rw [AdjoinRoot.modByMonicHom_mk, ← hgdeg]
    exact Polynomial.natDegree_modByMonic_lt _ hG hg1
  have hcard : F.roots.toFinset.card = F.natDegree :=
    (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hFsep)).trans
      hFs.natDegree_eq_card_roots.symm
  have hz (t : K) (ht : P.IsRoot t) : r.map (markSpecialization P t ht) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ F.roots.toFinset
    · intro u hu
      have hu' := (mem_roots hFm.ne_zero).mp (Multiset.mem_toFinset.mp hu)
      have hh := ha t u ht hu'
      rw [← hr, ramificationPairProjection, AdjoinRoot.lift_mk] at hh
      simpa only [eval_map] using hh
    · rw [hcard]
      exact Polynomial.natDegree_map_le.trans_lt hd
  have hrzero : r = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    apply mark_zero_of_all_specializations P hPm hPs hPsep
    intro t ht
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun f : K[X] => f.coeff n) (hz t ht)
  rw [← hr, hrzero, map_zero]

theorem pair_eq_iff_all_projections [DecidableEq K] (P F : K[X])
    (hPm : P.Monic) (hPs : P.Splits) (hPsep : P.Separable) (hPpos : 0 < P.natDegree)
    (hFm : F.Monic) (hFs : F.Splits) (hFsep : F.Separable) (hFpos : 0 < F.natDegree)
    (a b : RamificationMarkAlgebra P F) :
    a = b ↔ ∀ t u (ht : P.IsRoot t) (hu : F.IsRoot u),
      ramificationPairProjection P F t u ht hu a = ramificationPairProjection P F t u ht hu b := by
  constructor
  · rintro rfl
    simp
  · intro h
    apply sub_eq_zero.mp
    apply pair_zero_of_all_projections P F hPm hPs hPsep hPpos hFm hFs hFsep hFpos
    intro t u ht hu
    rw [map_sub, h t u ht hu, sub_self]

private theorem inverse_power_ok [Fintype K] (a : K) :
    a * a ^ (Fintype.card K - 2) = 1 ↔ a ≠ 0 := by
  constructor
  · intro h ha
    simp [ha] at h
  · intro h
    have hc : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have he : Fintype.card K - 2 + 1 = Fintype.card K - 1 := by omega
    rw [← pow_succ', he]
    exact FiniteField.pow_card_sub_one_eq_one a h

/-- Reduced Y-coordinate rows for the polynomial numerator and denominator
of a proposed returned fraction, plus the norm-root scalar. No inverse or
interpretation at a mark is supplied with this representation. -/
structure CyclicPolynomialReply (P : K[X]) (q : ℕ) where
  numerator : Fin q → (MarkAlgebra P)[X]
  denominator : Fin q → (MarkAlgebra P)[X]
  gamma : MarkAlgebra P

/-- Assemble the actual bounded Y-coordinate polynomial. -/
def cyclicReplyPolynomial {R : Type*} [CommRing R] {q : ℕ} (a : Fin q → R[X]) : R[X][X] :=
  ∑ j : Fin q, C (a j) * X ^ j.val

/-- At the ramification divisor Y=0, evaluation reads exactly row 0 of
the represented polynomial. The positive degree guard supplies the row. -/
theorem cyclic_reply_row_zero (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (a : Fin q → (MarkAlgebra P)[X]) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) :
    relativeFibreMark P F q hq t u ht hu (AdjoinRoot.mk _ (cyclicReplyPolynomial a)) =
      (a ⟨0, Nat.pos_of_ne_zero hq⟩).eval₂ (markSpecialization P t ht) u := by
  let e := Polynomial.eval₂RingHom (markSpecialization P t ht) u
  let eval := Polynomial.eval₂RingHom e (0 : K)
  let zeroRow : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
  change eval (cyclicReplyPolynomial a) = _
  rw [cyclicReplyPolynomial, map_sum, Finset.sum_eq_single zeroRow]
  · simp [eval, e, zeroRow, coe_eval₂RingHom]
  · intro j _ hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [eval, coe_eval₂RingHom, zero_pow hn]
  · simp

/-- The arithmetic reply adapter constructs candidate inverses by finite-field
powering in the aggregate quotients, leaving the global checks to the guard. -/
def adaptCyclicPolynomialReply [Fintype K] (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (raw : CyclicPolynomialReply P q) : MarkedLocalReply P F q :=
  let n : RelativeCyclicCover P F q := AdjoinRoot.mk _ (cyclicReplyPolynomial raw.numerator)
  let d : RelativeCyclicCover P F q := AdjoinRoot.mk _ (cyclicReplyPolynomial raw.denominator)
  ⟨n, d, (ramificationMarkMap P F q hq d) ^ (Fintype.card K - 2),
    raw.gamma, raw.gamma ^ (Fintype.card K - 2)⟩

/-- The adapter checks independent global identities; a failed check is a
representation refusal, not a conclusion on existence of a factor or divisor. -/
def checkCyclicPolynomialReply [Fintype K] (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (raw : CyclicPolynomialReply P q) : Option (MarkedLocalReply P F q) := by
  classical
  let r := adaptCyclicPolynomialReply P F q hq raw
  exact if MarkedReplyValid P F q hq r then some r else none

/-- The finite-field use here is entirely internal to the presented mark
algebras, which may have zero divisors. We never invert a nonzero residue
merely because it is nonzero globally. -/
theorem cyclic_reply_acceptance_iff_local [Fintype K] [DecidableEq K] (P F : K[X])
    (hPm : P.Monic) (hPs : P.Splits) (hPsep : P.Separable) (hPpos : 0 < P.natDegree)
    (hFm : F.Monic) (hFs : F.Splits) (hFsep : F.Separable) (hFpos : 0 < F.natDegree)
    (q : ℕ) (hq : q ≠ 0) (raw : CyclicPolynomialReply P q) :
    let r := adaptCyclicPolynomialReply P F q hq raw
    checkCyclicPolynomialReply P F q hq raw = some r ↔
      (∀ t (ht : P.IsRoot t), markSpecialization P t ht r.gamma ≠ 0) ∧
      (∀ t u (ht : P.IsRoot t) (hu : F.IsRoot u),
        let e := relativeFibreMark P F q hq t u ht hu
        e r.denominator ≠ 0 ∧
          ((e r.numerator / e r.denominator) / markSpecialization P t ht r.gamma) ^ q = 1) := by
  classical
  let r := adaptCyclicPolynomialReply P F q hq raw
  change checkCyclicPolynomialReply P F q hq raw = some r ↔ _
  have hcheck : checkCyclicPolynomialReply P F q hq raw = some r ↔ MarkedReplyValid P F q hq r := by
    by_cases h : MarkedReplyValid P F q hq r <;> simp [checkCyclicPolynomialReply, r, h]
  rw [hcheck]
  constructor
  · intro hr
    refine ⟨?_, ?_⟩
    · intro t ht
      have h := congrArg (markSpecialization P t ht) hr.2.1
      rw [map_mul, map_one] at h
      exact left_ne_zero_of_mul_eq_one h
    · intro t u ht hu
      let e := ramificationPairProjection P F t u ht hu
      let v := relativeFibreMark P F q hq t u ht hu
      have he : e (ramificationMarkMap P F q hq r.denominator) = v r.denominator :=
        RingHom.congr_fun (ramification_mark_specializes P F q hq t u ht hu) r.denominator
      have hi := congrArg e hr.1
      rw [map_mul, map_one, he] at hi
      have hv := marked_reply_phase_specializes P F q hq t u ht hu r hr
      exact ⟨left_ne_zero_of_mul_eq_one hi, by rw [← hv.1]; exact hv.2⟩
  · rintro ⟨hg, hd⟩
    have hi₀ : r.gamma * r.gammaInverse = 1 := by
      apply sub_eq_zero.mp
      apply mark_zero_of_all_specializations P hPm hPs hPsep
      intro t ht
      rw [map_sub, map_one, map_mul, sub_eq_zero]
      have hpow : r.gammaInverse = r.gamma ^ (Fintype.card K - 2) := rfl
      rw [hpow, map_pow]
      exact (inverse_power_ok _).mpr (hg t ht)
    have hi₁ : ramificationMarkMap P F q hq r.denominator * r.denominatorInverse = 1 := by
      apply (pair_eq_iff_all_projections P F hPm hPs hPsep hPpos hFm hFs hFsep hFpos _ _).mpr
      intro t u ht hu
      rw [map_mul, map_one]
      have hpow : r.denominatorInverse =
          (ramificationMarkMap P F q hq r.denominator) ^ (Fintype.card K - 2) := rfl
      rw [hpow, map_pow]
      have he := RingHom.congr_fun (ramification_mark_specializes P F q hq t u ht hu) r.denominator
      change ramificationPairProjection P F t u ht hu
        (ramificationMarkMap P F q hq r.denominator) = _ at he
      rw [he]
      exact (inverse_power_ok _).mpr (hd t u ht hu).1
    refine ⟨hi₁, hi₀, ?_⟩
    apply (pair_eq_iff_all_projections P F hPm hPs hPsep hPpos hFm hFs hFsep hFpos _ _).mpr
    intro t u ht hu
    let e := ramificationPairProjection P F t u ht hu
    let e₀ := markSpecialization P t ht
    let v := relativeFibreMark P F q hq t u ht hu
    have he (z) : e (ramificationMarkMap P F q hq z) = v z :=
      RingHom.congr_fun (ramification_mark_specializes P F q hq t u ht hu) z
    have hc (z) : e (AdjoinRoot.of _ z) = e₀ z := by simp [e, e₀, ramificationPairProjection]
    have hv₁ : v r.denominator * e r.denominatorInverse = 1 := by
      simpa only [map_mul, map_one, he] using congrArg e hi₁
    have hv₂ : e₀ r.gamma * e₀ r.gammaInverse = 1 := by
      simpa only [map_mul, map_one] using congrArg e₀ hi₀
    change e (markedReplyPhase P F q hq r ^ q) = e 1
    rw [map_pow, map_one]
    change e (ramificationMarkMap P F q hq r.numerator * r.denominatorInverse *
      AdjoinRoot.of _ r.gammaInverse) ^ q = 1
    rw [map_mul, map_mul, he, hc, eq_inv_of_mul_eq_one_right hv₁,
      eq_inv_of_mul_eq_one_right hv₂, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (hd t u ht hu).2

/-- The gate can be stated directly on the solver's coordinate rows.
The labels are consequences; no hypothesis asserts any particular one. -/
theorem cyclic_reply_acceptance_iff_rows [Fintype K] [DecidableEq K] (P F : K[X])
    (hPm : P.Monic) (hPs : P.Splits) (hPsep : P.Separable) (hPpos : 0 < P.natDegree)
    (hFm : F.Monic) (hFs : F.Splits) (hFsep : F.Separable) (hFpos : 0 < F.natDegree)
    (q : ℕ) (hq : q ≠ 0) (raw : CyclicPolynomialReply P q) :
    let j₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
    checkCyclicPolynomialReply P F q hq raw = some (adaptCyclicPolynomialReply P F q hq raw) ↔
      (∀ t (ht : P.IsRoot t), markSpecialization P t ht raw.gamma ≠ 0) ∧
      (∀ t u (ht : P.IsRoot t) (_hu : F.IsRoot u),
        let s := markSpecialization P t ht
        let n := (raw.numerator j₀).eval₂ s u
        let d := (raw.denominator j₀).eval₂ s u
        d ≠ 0 ∧ ((n / d) / s raw.gamma) ^ q = 1) := by
  let r := adaptCyclicPolynomialReply P F q hq raw
  have he (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u) :
      relativeFibreMark P F q hq t u ht hu r.numerator =
        (raw.numerator ⟨0, Nat.pos_of_ne_zero hq⟩).eval₂ (markSpecialization P t ht) u ∧
      relativeFibreMark P F q hq t u ht hu r.denominator =
        (raw.denominator ⟨0, Nat.pos_of_ne_zero hq⟩).eval₂ (markSpecialization P t ht) u :=
    ⟨cyclic_reply_row_zero P F q hq raw.numerator t u ht hu,
      cyclic_reply_row_zero P F q hq raw.denominator t u ht hu⟩
  have hh := cyclic_reply_acceptance_iff_local P F hPm hPs hPsep hPpos hFm hFs hFsep hFpos q hq raw
  change checkCyclicPolynomialReply P F q hq raw = some r ↔ _ at hh
  change checkCyclicPolynomialReply P F q hq raw = some r ↔ _
  rw [hh]
  apply and_congr Iff.rfl
  constructor <;> intro h t u ht hu
  · have hh := h t u ht hu
    change relativeFibreMark P F q hq t u ht hu r.denominator ≠ 0 ∧ _ at hh
    rw [(he t u ht hu).1, (he t u ht hu).2] at hh
    exact hh
  · change relativeFibreMark P F q hq t u ht hu r.denominator ≠ 0 ∧ _
    rw [(he t u ht hu).1, (he t u ht hu).2]
    exact h t u ht hu

/-- Compose the actual caller with one raw marked solver reply and the checked
polynomial adapter. Roots occur only in correctness statements below. -/
def callCheckedCyclicReply [Fintype K] (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (CyclicPolynomialReply F q)) : Option (Fin q → RamificationMarkAlgebra F F) :=
  callMarkedReadout F q hq ζ input
    (fun data mark => (solve data mark).bind (checkCyclicPolynomialReply F F q hq))

theorem call_checked_cyclic_reply_exact [Fintype K] [DecidableEq K]
    (F : K[X]) (q : ℕ) (hq : q ≠ 0) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (CyclicPolynomialReply F q))
    (raw : CyclicPolynomialReply F q)
    (hsolve : solve input (tautologicalCyclicMark F q hq) = some raw)
    (hcheck : checkCyclicPolynomialReply F F q hq raw = some (adaptCyclicPolynomialReply F F q hq raw)) :
    ∃ masks, callCheckedCyclicReply F q hq ζ input solve = some masks ∧
      ∀ t u (ht : F.IsRoot t) (hu : F.IsRoot u) (j : Fin q),
        let s := markSpecialization F t ht
        let j₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
        let phase := (((raw.numerator j₀).eval₂ s u) / ((raw.denominator j₀).eval₂ s u)) /
          s raw.gamma
        ramificationPairProjection F F t u ht hu (masks j) =
          if phase = ζ ^ j.val then 1 else 0 := by
  classical
  let r := adaptCyclicPolynomialReply F F q hq raw
  have hv : MarkedReplyValid F F q hq r := by
    by_contra hn
    simp [checkCyclicPolynomialReply, r, hn] at hcheck
  have hh : (solve input (tautologicalCyclicMark F q hq)).bind
      (checkCyclicPolynomialReply F F q hq) = some r := by
    rw [hsolve]
    exact hcheck
  obtain ⟨masks, hm, hs⟩ := call_marked_readout_correct F q hq ζ hζ input
    (fun data mark => (solve data mark).bind (checkCyclicPolynomialReply F F q hq)) r hh hv
  refine ⟨masks, hm, ?_⟩
  intro t u ht hu j
  have h := (hs t u ht hu).2 j
  change ramificationPairProjection F F t u ht hu (masks j) =
    (if (relativeFibreMark F F q hq t u ht hu r.numerator /
      relativeFibreMark F F q hq t u ht hu r.denominator) /
        markSpecialization F t ht raw.gamma = ζ ^ j.val then 1 else 0) at h
  have hn := cyclic_reply_row_zero F F q hq raw.numerator t u ht hu
  have hd := cyclic_reply_row_zero F F q hq raw.denominator t u ht hu
  change relativeFibreMark F F q hq t u ht hu r.numerator = _ at hn
  change relativeFibreMark F F q hq t u ht hu r.denominator = _ at hd
  rw [hn, hd] at h
  exact h

theorem call_checked_cyclic_reply_declines [Fintype K] (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (CyclicPolynomialReply F q)) (raw : CyclicPolynomialReply F q)
    (hsolve : solve input (tautologicalCyclicMark F q hq) = some raw)
    (hr : checkCyclicPolynomialReply F F q hq raw = none) :
    callCheckedCyclicReply F q hq ζ input solve = none := by
  simp [callCheckedCyclicReply, callMarkedReadout, hsolve, hr]

/-- Compare two accepted replies by cross multiplication after incorporating
their norm-root scalars. No choice of point or equality of labels is an input. -/
theorem checked_cyclic_reply_phase_eq_iff_cross (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (r s : MarkedLocalReply P F q)
    (hr : MarkedReplyValid P F q hq r) (hs : MarkedReplyValid P F q hq s) :
    let m := ramificationMarkMap P F q hq
    let d := fun a : MarkedLocalReply P F q => m a.denominator * AdjoinRoot.of _ a.gamma
    markedReplyPhase P F q hq r = markedReplyPhase P F q hq s ↔
      m r.numerator * d s = m s.numerator * d r := by
  let m := ramificationMarkMap P F q hq
  let d := fun a : MarkedLocalReply P F q => m a.denominator * AdjoinRoot.of _ a.gamma
  let inv := fun a : MarkedLocalReply P F q => a.denominatorInverse * AdjoinRoot.of _ a.gammaInverse
  let phase := markedReplyPhase P F q hq
  change phase r = phase s ↔ m r.numerator * d s = m s.numerator * d r
  have hi (a : MarkedLocalReply P F q) (ha : MarkedReplyValid P F q hq a) : d a * inv a = 1 := by
    calc
      d a * inv a = (m a.denominator * a.denominatorInverse) *
          AdjoinRoot.of _ (a.gamma * a.gammaInverse) := by
        simp only [d, inv, map_mul]
        ac_rfl
      _ = 1 := by rw [ha.1, ha.2.1, map_one, one_mul]
  have hp (a : MarkedLocalReply P F q) (ha : MarkedReplyValid P F q hq a) :
      phase a * d a = m a.numerator := by
    calc
      phase a * d a = m a.numerator * (d a * inv a) := by
        simp only [phase, markedReplyPhase, inv]
        ac_rfl
      _ = _ := by rw [hi a ha, mul_one]
  have hL : (phase r * d r) * d s = phase r * (d r * d s) := by ac_rfl
  have hR : (phase s * d s) * d r = phase s * (d r * d s) := by ac_rfl
  rw [← hp r hr, ← hp s hs, hL, hR]
  constructor
  · intro he
    rw [he]
  · intro he
    have h := congrArg (fun z => z * (inv r * inv s)) he
    have hc : (d r * d s) * (inv r * inv s) = 1 := by
      calc
        _ = (d r * inv r) * (d s * inv s) := by ac_rfl
        _ = 1 := by rw [hi r hr, hi s hs, one_mul]
    change (phase r * (d r * d s)) * (inv r * inv s) =
      (phase s * (d r * d s)) * (inv r * inv s) at h
    rw [mul_assoc (phase r), mul_assoc (phase s), hc, mul_one, mul_one] at h
    exact h

/-- On accepted replies, the cross-product certificate preserves every exact
test mask, and so is stronger than pointwise agreement on a chosen sublist. -/
theorem checked_cyclic_reply_mask_agreement [Fintype K] (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) (r s : MarkedLocalReply P F q)
    (hr : MarkedReplyValid P F q hq r) (hs : MarkedReplyValid P F q hq s)
    (hcross : let m := ramificationMarkMap P F q hq
      let d := fun a : MarkedLocalReply P F q => m a.denominator * AdjoinRoot.of _ a.gamma
      m r.numerator * d s = m s.numerator * d r) :
    ∀ j, markedPhaseTest P F q hq ζ r j = markedPhaseTest P F q hq ζ s j := by
  intro j
  rw [markedPhaseTest, markedPhaseTest,
    (checked_cyclic_reply_phase_eq_iff_cross P F q hq r s hr hs).mpr hcross]

/-- A raw denominator equal to Y cannot pass regular-at-all-marks verification.
Even when the rational expression Y/Y simplifies to 1, the unnormalized
reply has no unit denominator certificate at a ramification mark. -/
theorem checked_cyclic_reply_y_denominator_rejected [Fintype K] (P F : K[X])
    (q : ℕ) (hq : q ≠ 0) (raw : CyclicPolynomialReply P q)
    (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u)
    (hd : (adaptCyclicPolynomialReply P F q hq raw).denominator = AdjoinRoot.root _) :
    checkCyclicPolynomialReply P F q hq raw = none := by
  classical
  have h : ¬ MarkedReplyValid P F q hq (adaptCyclicPolynomialReply P F q hq raw) := by
    intro hv
    have hh := hv.1
    rw [hd] at hh
    have hz : ramificationMarkMap P F q hq (AdjoinRoot.root _) = 0 := by
      simp [ramificationMarkMap]
    rw [hz, zero_mul] at hh
    have hn := congrArg (ramificationPairProjection P F t u ht hu) hh
    simp only [map_zero, map_one, zero_ne_one] at hn
  simp [checkCyclicPolynomialReply, h]

end
end PrimeFieldFactorization

