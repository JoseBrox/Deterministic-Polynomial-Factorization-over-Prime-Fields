module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- Affine equation Y^q - F(X), with the outer polynomial variable standing for Y. -/
def cyclicAffineEquation {R : Type*} [CommRing R] (F : R[X]) (q : ℕ) :
    R[X][X] :=
  X ^ q - C F

/-- The caller works over the outer split algebra K[T]/F(T), not over a chosen root. -/
abbrev MarkAlgebra (F : K[X]) := AdjoinRoot F

/-- The actual ring presented by Y^q - F(X) after coefficient base change to the mark algebra. -/
abbrev SimultaneousCyclicCover (F : K[X]) (q : ℕ) :=
  AdjoinRoot (cyclicAffineEquation (F.map (AdjoinRoot.of F)) q)

/-- A root specialization is a proof-side probe, not part of caller input. -/
def markSpecialization (F : K[X]) (t : K) (ht : F.IsRoot t) :
    MarkAlgebra F →+* K :=
  AdjoinRoot.lift (RingHom.id K) t (by simpa only [eval₂_id, Polynomial.IsRoot] using ht)

theorem mark_specialization_mk (F P : K[X]) (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (AdjoinRoot.mk F P) = P.eval t := by
  simp [markSpecialization]

private theorem marked_map_root (F : K[X]) :
    (F.map (AdjoinRoot.of F)).eval (AdjoinRoot.root F) = 0 := by
  rw [eval_map]
  exact AdjoinRoot.eval₂_root F

/-- Arithmetic evaluation at the single tautological point (T,0) over the
represented mark algebra. No list of roots is involved. -/
def tautologicalCyclicMark (F : K[X]) (q : ℕ) (hq : q ≠ 0) :
    SimultaneousCyclicCover F q →+* MarkAlgebra F :=
  AdjoinRoot.lift (Polynomial.evalRingHom (AdjoinRoot.root F)) 0
    (by simp [cyclicAffineEquation, zero_pow hq, marked_map_root])

/-- Actual evaluation at the original degree-one mark (t,0) in a fibre. -/
def cyclicFibreMark (F : K[X]) (q : ℕ) (hq : q ≠ 0) (t : K) (ht : F.IsRoot t) :
    SimultaneousCyclicCover F q →+* K :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (markSpecialization F t ht) t) 0 (by
      simp only [cyclicAffineEquation, eval₂_sub, eval₂_pow, eval₂_X,
        zero_pow hq, eval₂_C, zero_sub, neg_eq_zero]
      change (F.map (AdjoinRoot.of F)).eval₂ (markSpecialization F t ht) t = 0
      rw [eval₂_map]
      have h : (markSpecialization F t ht).comp (AdjoinRoot.of F) = RingHom.id K := by
        ext a
        simp [markSpecialization]
      rw [h, eval₂_id]
      exact ht)

/-- Both coordinate values are exact in the represented mark algebra. -/
theorem tautological_cyclic_coordinates (F : K[X]) (q : ℕ) (hq : q ≠ 0) :
    tautologicalCyclicMark F q hq (AdjoinRoot.of _ X) = AdjoinRoot.root F ∧
    tautologicalCyclicMark F q hq (AdjoinRoot.root _) = 0 := by
  simp [tautologicalCyclicMark]

/-- Specializing the simultaneous output at t agrees with evaluating at
the original marked point. Proven for every cover element, not just coordinates. -/
theorem cyclic_mark_specializes (F : K[X]) (q : ℕ) (hq : q ≠ 0) (t : K)
    (ht : F.IsRoot t) :
    (markSpecialization F t ht).comp (tautologicalCyclicMark F q hq) =
      cyclicFibreMark F q hq t ht := by
  apply RingHom.ext
  intro a
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  simp only [RingHom.comp_apply, tautologicalCyclicMark, cyclicFibreMark, AdjoinRoot.lift_mk,
    hom_eval₂, map_zero]
  congr 1
  apply RingHom.ext
  intro w
  change markSpecialization F t ht (w.eval (AdjoinRoot.root F)) =
    w.eval₂ (markSpecialization F t ht) t
  rw [← eval₂_id, hom_eval₂]
  simp [markSpecialization]

/-- Outer coefficient marks P(T)=0 and ramification marks F(U)=0 remain independent.
Specializing the two equal polynomials at distinct roots is allowed. -/
abbrev RamificationMarkAlgebra (P F : K[X]) :=
  AdjoinRoot (F.map (AdjoinRoot.of P))

abbrev RelativeCyclicCover (P F : K[X]) (q : ℕ) :=
  AdjoinRoot (cyclicAffineEquation (F.map (AdjoinRoot.of P)) q)

/-- Send the parameter T to the outer mark, the curve coordinate X to the independent
ramification mark U, and Y to zero. This single algebra map retains every mark. -/
def ramificationMarkMap (P F : K[X]) (q : ℕ) (hq : q ≠ 0) :
    RelativeCyclicCover P F q →+* RamificationMarkAlgebra P F :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (AdjoinRoot.of _) (AdjoinRoot.root _)) 0
    (by
      simp only [cyclicAffineEquation, eval₂_sub, eval₂_pow, eval₂_X,
        zero_pow hq, eval₂_C, zero_sub, neg_eq_zero]
      exact AdjoinRoot.eval₂_root _)

private theorem mark_specialization_of (P : K[X]) (t : K) (ht : P.IsRoot t) :
    (markSpecialization P t ht).comp (AdjoinRoot.of P) = RingHom.id K := by
  ext a
  simp [markSpecialization]

/-- Projection for any original pair (t,u), not just for pairs on the diagonal. -/
def ramificationPairProjection (P F : K[X]) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) : RamificationMarkAlgebra P F →+* K :=
  AdjoinRoot.lift (markSpecialization P t ht) u
    (by rw [eval₂_map, mark_specialization_of, eval₂_id]; exact hu)

/-- Direct specialization of one output into the affine fibre followed by
evaluation at the mark (u,0) of that fibre. -/
def relativeFibreMark (P F : K[X]) (q : ℕ) (hq : q ≠ 0) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) : RelativeCyclicCover P F q →+* K :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (markSpecialization P t ht) u) 0
    (by
      simp only [cyclicAffineEquation, eval₂_sub, eval₂_pow, eval₂_X, zero_pow hq,
        eval₂_C, zero_sub, neg_eq_zero]
      change (F.map (AdjoinRoot.of P)).eval₂ (markSpecialization P t ht) u = 0
      rw [eval₂_map, mark_specialization_of, eval₂_id]
      exact hu)

theorem ramification_mark_coordinates (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u) :
    let e := ramificationPairProjection P F t u ht hu
    let m := ramificationMarkMap P F q hq
    e (m (AdjoinRoot.of _ (C (AdjoinRoot.root P)))) = t ∧
    e (m (AdjoinRoot.of _ X)) = u ∧ e (m (AdjoinRoot.root _)) = 0 := by
  simp [ramificationPairProjection, ramificationMarkMap, markSpecialization,
    coe_eval₂RingHom]

/-- Root-by-root verification of exact transport, not a simultaneous solver
that consumes a pair of named roots. -/
theorem ramification_mark_specializes (P F : K[X]) (q : ℕ) (hq : q ≠ 0) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) :
    (ramificationPairProjection P F t u ht hu).comp (ramificationMarkMap P F q hq) =
      relativeFibreMark P F q hq t u ht hu := by
  apply RingHom.ext
  intro a
  obtain ⟨W, rfl⟩ := AdjoinRoot.mk_surjective a
  simp only [RingHom.comp_apply, ramificationMarkMap, relativeFibreMark, AdjoinRoot.lift_mk,
    hom_eval₂, map_zero]
  congr 1
  apply RingHom.ext
  intro w
  simp only [RingHom.comp_apply, coe_eval₂RingHom, hom_eval₂]
  congr 1
  · apply RingHom.ext
    intro z
    simp [ramificationPairProjection]
  · simp [ramificationPairProjection]

/-- The selected-section padding generator X−T vanishes on the distinguished mark,
not on all ramification marks. The constant-field attribute t is a proof probe. -/
theorem selected_mark_padding_generator (P F : K[X]) (q : ℕ) (hq : q ≠ 0) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) :
    relativeFibreMark P F q hq t u ht hu
      (AdjoinRoot.of _ (X - C (AdjoinRoot.root P))) = u - t := by
  simp [relativeFibreMark, coe_eval₂RingHom, markSpecialization]

/-- Local ramification-readout data. Both scalars gamma are indexed only by
the outer fibre; neither is allowed to vary with the second mark. -/
structure MarkedLocalReply (P F : K[X]) (q : ℕ) where
  numerator : RelativeCyclicCover P F q
  denominator : RelativeCyclicCover P F q
  denominatorInverse : RamificationMarkAlgebra P F
  gamma : MarkAlgebra P
  gammaInverse : MarkAlgebra P

/-- Normalize the returned value simultaneously at every ramification mark. -/
def markedReplyPhase (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (r : MarkedLocalReply P F q) : RamificationMarkAlgebra P F :=
  ramificationMarkMap P F q hq r.numerator * r.denominatorInverse *
    AdjoinRoot.of _ r.gammaInverse

/-- Exact, verifiable algebraic checks, not a hypothesis of correct projected labels.
A failed check says only that the returned representation has not passed verification. -/
def MarkedReplyValid (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (r : MarkedLocalReply P F q) : Prop :=
  ramificationMarkMap P F q hq r.denominator * r.denominatorInverse = 1 ∧
    r.gamma * r.gammaInverse = 1 ∧ markedReplyPhase P F q hq r ^ q = 1

/-- The inverse witnesses survive every pair projection, and the actual
projected phase is the returned h(t;u,0)/gamma(t). -/
theorem marked_reply_phase_specializes (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u) (r : MarkedLocalReply P F q)
    (hr : MarkedReplyValid P F q hq r) :
    ramificationPairProjection P F t u ht hu (markedReplyPhase P F q hq r) =
      (relativeFibreMark P F q hq t u ht hu r.numerator /
        relativeFibreMark P F q hq t u ht hu r.denominator) / markSpecialization P t ht r.gamma ∧
    (ramificationPairProjection P F t u ht hu (markedReplyPhase P F q hq r)) ^ q = 1 := by
  let e := ramificationPairProjection P F t u ht hu
  let e₀ := markSpecialization P t ht
  let m := ramificationMarkMap P F q hq
  let v := relativeFibreMark P F q hq t u ht hu
  have he (z) : e (m z) = v z := RingHom.congr_fun (ramification_mark_specializes P F q hq t u ht hu) z
  have hc (z) : e (AdjoinRoot.of _ z) = e₀ z := by simp [e, e₀, ramificationPairProjection]
  have inv₁ : v r.denominator * e r.denominatorInverse = 1 := by
    have h := congrArg e hr.1
    change e (m r.denominator * r.denominatorInverse) = e 1 at h
    simpa only [map_mul, map_one, he] using h
  have inv₂ : e₀ r.gamma * e₀ r.gammaInverse = 1 := by
    simpa only [map_mul, map_one] using congrArg e₀ hr.2.1
  constructor
  · change e (m r.numerator * r.denominatorInverse * AdjoinRoot.of _ r.gammaInverse) =
      (v r.numerator / v r.denominator) / e₀ r.gamma
    rw [map_mul, map_mul, he, hc, eq_inv_of_mul_eq_one_right inv₁,
      eq_inv_of_mul_eq_one_right inv₂, div_eq_mul_inv, div_eq_mul_inv]
  · simpa only [map_pow, map_one] using congrArg e hr.2.2

/-- Actual arithmetic phase-equality test; it creates no explicit list of roots. -/
def markedPhaseTest [Fintype K] (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) (r : MarkedLocalReply P F q) (j : ℕ) : RamificationMarkAlgebra P F :=
  1 - (markedReplyPhase P F q hq r -
    AdjoinRoot.of _ (AdjoinRoot.of P (ζ ^ j))) ^ (Fintype.card K - 1)

/-- The mask is exactly 1 at the j-th phase and 0 otherwise, at every original mark. -/
theorem marked_phase_test_specializes [Fintype K] [DecidableEq K] (P F : K[X])
    (q : ℕ) (hq : q ≠ 0) (ζ : K) (r : MarkedLocalReply P F q) (j : ℕ)
    (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u) :
    ramificationPairProjection P F t u ht hu (markedPhaseTest P F q hq ζ r j) =
      if ramificationPairProjection P F t u ht hu (markedReplyPhase P F q hq r) =
        ζ ^ j then 1 else 0 := by
  have hcard : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  have hc : ramificationPairProjection P F t u ht hu (AdjoinRoot.of _ (AdjoinRoot.of P ζ)) = ζ := by
    simp [ramificationPairProjection, markSpecialization]
  simp only [markedPhaseTest, map_sub, map_one, map_pow, hc]
  split
  · rename_i h
    rw [h, sub_self, zero_pow hcard, sub_zero]
  · rename_i h
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h), sub_self]

/-- Every checked reply admits exactly one phase index per original pair. -/
theorem marked_reply_unique_phase [Fintype K] (P F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) (r : MarkedLocalReply P F q)
    (hr : MarkedReplyValid P F q hq r) (t u : K) (ht : P.IsRoot t) (hu : F.IsRoot u) :
    ∃! j : Fin q, ramificationPairProjection P F t u ht hu
      (markedPhaseTest P F q hq ζ r j.val) = 1 := by
  classical
  let _ : NeZero q := ⟨hq⟩
  let z := ramificationPairProjection P F t u ht hu (markedReplyPhase P F q hq r)
  have hz : z ^ q = 1 := (marked_reply_phase_specializes P F q hq t u ht hu r hr).2
  obtain ⟨j, hj, hjz⟩ := hζ.eq_pow_of_pow_eq_one hz
  have hiff (l : Fin q) : ramificationPairProjection P F t u ht hu
      (markedPhaseTest P F q hq ζ r l.val) = 1 ↔ z = ζ ^ l.val := by
    rw [marked_phase_test_specializes]
    change (if z = ζ ^ l.val then (1 : K) else 0) = 1 ↔ _
    by_cases h : z = ζ ^ l.val <;> simp [h]
  refine ⟨⟨j,hj⟩, (hiff _).mpr hjz.symm, ?_⟩
  intro l hl
  apply Fin.ext
  exact hζ.pow_inj l.isLt hj (((hiff l).mp hl).symm.trans hjz.symm)

/-- Add the supplied valuation residue to the phase index, as in the
ramification-value formula. This uses cyclic convolution of actual masks;
the tests do not cast the residue to the coefficient field. -/
def ramificationLabelTest {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    (valuationMasks phaseMasks : Fin q → R) (j : Fin q) : R :=
  ∑ a : Fin q, ∑ b : Fin q,
    if a + b = j then valuationMasks a * phaseMasks b else 0

/-- Finite exact rule for the valuation-plus-phase label. The valuation mask
certificate is supplied by the existing divisor representation; no such
representation is silently manufactured by this algebraic lemma. -/
theorem ramification_label_test_map {R : Type*} [CommRing R] [DecidableEq K]
    {q : ℕ} [NeZero q] (e : R →+* K)
    (valuationMasks phaseMasks : Fin q → R) (v phase j : Fin q)
    (hv : ∀ a, e (valuationMasks a) = if a = v then 1 else 0)
    (hp : ∀ b, e (phaseMasks b) = if b = phase then 1 else 0) :
    e (ramificationLabelTest valuationMasks phaseMasks j) =
      if v + phase = j then 1 else 0 := by
  have he (a b : Fin q) :
      e (if a + b = j then valuationMasks a * phaseMasks b else 0) =
        if a + b = j then (if a = v then 1 else 0) * (if b = phase then 1 else 0) else 0 := by
    by_cases h : a + b = j <;> simp [h, hv, hp]
  simp only [ramificationLabelTest, map_sum, he]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single phase]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · simp

/-- Narrow adapter for the retained solver: it receives the exact tautological point
and the divisor/norm payload. Only the local reply to the caller is modeled. -/
def callMarkedReadout [Fintype K] (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (MarkedLocalReply F F q)) : Option (Fin q → RamificationMarkAlgebra F F) := by
  classical
  exact (solve input (tautologicalCyclicMark F q hq)).bind fun r =>
    if MarkedReplyValid F F q hq r then some (fun j => markedPhaseTest F F q hq ζ r j.val)
    else none

/-- A supplied solver call with these checked local identities returns the exact
phase-test family at all original ramification points of every marked fibre. -/
theorem call_marked_readout_correct [Fintype K] [DecidableEq K] (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (MarkedLocalReply F F q))
    (r : MarkedLocalReply F F q)
    (hsolve : solve input (tautologicalCyclicMark F q hq) = some r)
    (hr : MarkedReplyValid F F q hq r) :
    ∃ masks, callMarkedReadout F q hq ζ input solve = some masks ∧
      ∀ t u (ht : F.IsRoot t) (hu : F.IsRoot u),
        (∃! j : Fin q, ramificationPairProjection F F t u ht hu (masks j) = 1) ∧
        ∀ j : Fin q, ramificationPairProjection F F t u ht hu (masks j) =
          if (relativeFibreMark F F q hq t u ht hu r.numerator /
            relativeFibreMark F F q hq t u ht hu r.denominator) /
              markSpecialization F t ht r.gamma = ζ ^ j.val then 1 else 0 := by
  classical
  refine ⟨fun j => markedPhaseTest F F q hq ζ r j.val, ?_, ?_⟩
  · simp [callMarkedReadout, hsolve, hr]
  · intro t u ht hu
    refine ⟨marked_reply_unique_phase F F q hq ζ hζ r hr t u ht hu, ?_⟩
    intro j
    rw [marked_phase_test_specializes, (marked_reply_phase_specializes F F q hq t u ht hu r hr).1]

/-- End of the local marked caller: a proof that the supplied valuation masks encode
the divisor residue at a pair, together with the actual phase, entails precisely
the manuscript's sum of residues. The arithmetic output is the explicit family
of label masks, not a proof-side selected mark or label. -/
theorem call_marked_ramification_labels [Fintype K] [DecidableEq K] (F : K[X]) (q : ℕ) [NeZero q]
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (MarkedLocalReply F F q))
    (r : MarkedLocalReply F F q)
    (hsolve : solve input (tautologicalCyclicMark F q (NeZero.ne q)) = some r)
    (hr : MarkedReplyValid F F q (NeZero.ne q) r)
    (valuationMasks : Fin q → RamificationMarkAlgebra F F) :
    ∃ phaseMasks, callMarkedReadout F q (NeZero.ne q) ζ input solve = some phaseMasks ∧
      ∀ t u (ht : F.IsRoot t) (hu : F.IsRoot u) (v phase : Fin q),
        (∀ a, ramificationPairProjection F F t u ht hu (valuationMasks a) =
          if a = v then 1 else 0) →
        (relativeFibreMark F F q (NeZero.ne q) t u ht hu r.numerator /
          relativeFibreMark F F q (NeZero.ne q) t u ht hu r.denominator) /
          markSpecialization F t ht r.gamma = ζ ^ phase.val →
        ∀ j, ramificationPairProjection F F t u ht hu
          (ramificationLabelTest valuationMasks phaseMasks j) =
          if v + phase = j then 1 else 0 := by
  classical
  obtain ⟨phaseMasks, hret, hm⟩ :=
    call_marked_readout_correct F q (NeZero.ne q) ζ hζ input solve r hsolve hr
  refine ⟨phaseMasks, hret, ?_⟩
  intro t u ht hu v phase hv hphase j
  apply ramification_label_test_map _ _ _ v phase j hv
  intro b
  rw [(hm t u ht hu).2 b]
  have he : ζ ^ phase.val = ζ ^ b.val ↔ b = phase := by
    constructor
    · intro he'
      apply Fin.ext
      exact hζ.pow_inj b.isLt phase.isLt he'.symm
    · rintro rfl
      rfl
  simp [hphase, he]

/-- No algorithmic “no factor” conclusion is drawn from an invalid local reply. -/
theorem call_marked_readout_rejects [Fintype K] (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (ζ : K) {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover F q →+* MarkAlgebra F) →
      Option (MarkedLocalReply F F q))
    (r : MarkedLocalReply F F q)
    (hsolve : solve input (tautologicalCyclicMark F q hq) = some r)
    (hr : ¬ MarkedReplyValid F F q hq r) :
    callMarkedReadout F q hq ζ input solve = none := by
  classical
  simp [callMarkedReadout, hsolve, hr]

end

end PrimeFieldFactorization

