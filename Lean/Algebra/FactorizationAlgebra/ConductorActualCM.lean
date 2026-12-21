import FactorizationAlgebra.ConductorActualCompositum
import Mathlib.NumberTheory.NumberField.CMField

namespace PrimeFieldFactorization.ConductorActualCM

open Polynomial IntermediateField NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorAffineOffsets ConductorGaussReduce
  ConductorAffineRadicand ConductorCyclotomicNonpower ConductorActualCompositum
open SharedCMWitness (discriminantSize)
open scoped NumberField ComplexConjugate

noncomputable section

variable {a : ℕ} [Fact a.Prime]

/-- The pure square root, not the shifted integral order generator. -/
abbrev pure (a : ℕ) : RawCM a := QuadraticAlgebra.omega

omit [Fact a.Prime] in
theorem pure_ne_zero : pure a ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.im h
  simp [pure] at hh

theorem pure_sq : pure a ^ 2 = -(a : RawCM a) := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [Algebra.smul_def]

/-- The image of the pure square root is anti-invariant under complex
conjugation for every embedding of the actual quadratic model. -/
theorem embedding_pure_conj (φ : RawCM a →+* ℂ) : star (φ (pure a)) = -φ (pure a) := by
  let z := φ (pure a)
  have hz : z ^ 2 = -(a : ℂ) := by
    simpa [z, map_pow] using congrArg φ (pure_sq (a := a))
  have hi : z.im ≠ 0 := by
    intro ht
    have hh := congrArg Complex.re hz
    simp [pow_two, Complex.mul_re, ht] at hh
    have hp : (0 : ℝ) < a := by exact_mod_cast (Fact.out : a.Prime).pos
    nlinarith [sq_nonneg z.re]
  have hRe : z.re = 0 := by
    have hh := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at hh
    have hprod : z.re * z.im = 0 := by nlinarith only [hh]
    exact (mul_eq_zero.mp hprod).resolve_right hi
  change star z = -z
  apply Complex.ext <;> simp [hRe]

/-- The involution used in the literal signed packet is the conjugation
under every complex embedding of its quadratic field. -/
theorem embedding_star (φ : RawCM a →+* ℂ) (x : RawCM a) :
    φ (star x) = star (φ x) := by
  rcases x with ⟨x,y⟩
  rw [QuadraticAlgebra.star_mk]
  simp only [zero_mul, add_zero, QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def,
    map_add, map_mul, map_neg, eq_ratCast, map_ratCast, star_add, star_mul,
    star_ratCast]
  rw [embedding_pure_conj φ]
  ring

/-- RawCM has no real embedding, since its nonzero pure square root
changes sign under conjugation. -/
theorem rawCM_totallyComplex : IsTotallyComplex (RawCM a) := by
  refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hv
  have he := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)
  have hz : star (v.embedding (pure a)) = v.embedding (pure a) := DFunLike.congr_fun he _
  rw [embedding_pure_conj] at hz
  have hz0 : v.embedding (pure a) = 0 := by linear_combination -(1/2 : ℂ) * hz
  exact pure_ne_zero (v.embedding.injective (by simpa using hz0))

section OverRawCM

variable (L : Type*) [Field L] [NumberField L] [Algebra (RawCM a) L]

abbrev pureIn : L := algebraMap (RawCM a) L (pure a)
abbrev realAdj : IntermediateField (maximalRealSubfield L) L :=
  (maximalRealSubfield L)⟮pureIn (a := a) L⟯

omit [NumberField L] in
theorem pureIn_ne_zero : pureIn (a := a) L ≠ 0 :=
  (map_ne_zero_iff (algebraMap (RawCM a) L) (algebraMap (RawCM a) L).injective).2 pure_ne_zero

omit [NumberField L] in
theorem pureIn_sq : pureIn (a := a) L ^ 2 = -(a : L) := by
  simpa [pureIn, map_pow] using congrArg (algebraMap (RawCM a) L) (pure_sq (a := a))

omit [NumberField L] in
theorem embedding_pureIn_conj (φ : L →+* ℂ) :
    star (φ (pureIn (a := a) L)) = -φ (pureIn (a := a) L) :=
  embedding_pure_conj (φ.comp (algebraMap (RawCM a) L))

omit [NumberField L] in
/-- The whole literal quadratic field is already contained in the extension
of the maximal real subfield by the image of its pure square root. -/
theorem raw_mem_realAdj (x : RawCM a) : algebraMap (RawCM a) L x ∈ realAdj (a := a) L := by
  rcases x with ⟨x,y⟩
  simp only [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, eq_ratCast,
    map_add, map_mul, map_ratCast]
  let S := realAdj (a := a) L
  exact S.add_mem (SubfieldClass.ratCast_mem S.toSubfield x)
    (S.mul_mem (SubfieldClass.ratCast_mem S.toSubfield y) (mem_adjoin_simple_self _ _))

omit [NumberField L] in
/-- A generator conjugated to its inverse under every embedding belongs to
the same quadratic enlargement of the maximal real subfield. -/
theorem inv_conj_mem_realAdj {u : L} (hu : ∀ φ : L →+* ℂ, star (φ u) = (φ u)⁻¹) :
    u ∈ realAdj (a := a) L := by
  let w := pureIn (a := a) L
  let R := maximalRealSubfield L
  let T := realAdj (a := a) L
  have hplus : u + u⁻¹ ∈ R := by
    rw [mem_maximalRealSubfield_iff]
    intro φ
    rw [map_add, star_add, map_inv₀, hu φ, star_inv₀, hu φ, inv_inv, add_comm]
  have hminus : (u - u⁻¹) / w ∈ R := by
    rw [mem_maximalRealSubfield_iff]
    intro φ
    rw [map_div₀, map_sub, map_inv₀, star_div₀, star_sub, hu φ, star_inv₀, hu φ, inv_inv,
      embedding_pureIn_conj]
    rw [← neg_sub, neg_div_neg_eq]
  have hplusT : u + u⁻¹ ∈ T := T.algebraMap_mem ⟨_,hplus⟩
  have hminusT : (u - u⁻¹) / w ∈ T := T.algebraMap_mem ⟨_,hminus⟩
  have hw : w ∈ T := mem_adjoin_simple_self R _
  have htwo : (2 : L) ∈ T := T.natCast_mem 2
  have he : u = ((u+u⁻¹) + w*((u-u⁻¹)/w))/2 := by
    have hw0 : w ≠ 0 := pureIn_ne_zero L
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap (RawCM a) L).injective
    rw [mul_comm w, div_mul_cancel₀ _ hw0]
    apply (eq_div_iff (by norm_num : (2 : L) ≠ 0)).mpr
    ring
  rw [he]
  exact T.div_mem (T.add_mem hplusT (T.mul_mem hw hminusT)) htwo

/-- A field exhausted by the single quadratic enlargement is CM; this
argument neither assumes nor proves that the field is Galois over Q. -/
theorem isCM_of_realAdj_top (h : realAdj (a := a) L = ⊤) : IsCMField L := by
  let R := maximalRealSubfield L
  let w := pureIn (a := a) L
  have hwint : IsIntegral R w := by
    refine ⟨X^2 - C (-(a : R)), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [w, pureIn_sq]
  have hwle : (minpoly R w).natDegree ≤ 2 := by
    have he : aeval w ((X^2 - C (-(a : R))) : R[X]) = 0 := by
      simp [w, pureIn_sq]
    have hm := natDegree_le_of_dvd (minpoly.dvd R w he)
      (monic_X_pow_sub_C (-(a : R)) (by decide : (2:ℕ) ≠ 0)).ne_zero
    rwa [natDegree_X_pow_sub_C] at hm
  have hwn : w ∉ R := by
    rw [mem_maximalRealSubfield_iff]
    intro he
    let φ : L →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    have hh := he φ
    rw [embedding_pureIn_conj] at hh
    have hz : φ w = 0 := by linear_combination -(1/2 : ℂ) * hh
    exact (pureIn_ne_zero L) (φ.injective (by simpa using hz))
  have hw2 : (minpoly R w).natDegree = 2 := by
    have hwpos := minpoly.natDegree_pos hwint
    have hwne : (minpoly R w).natDegree ≠ 1 := by
      intro hd
      have hb : w ∈ (⊥ : IntermediateField R L) :=
        finrank_adjoin_simple_eq_one_iff.mp ((IntermediateField.adjoin.finrank hwint).trans hd)
      obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hb
      exact hwn (hx ▸ x.property)
    omega
  let _ : IsTotallyComplex (RawCM a) := rawCM_totallyComplex
  refine { to_isTotallyComplex := isTotallyComplex_of_algebra (RawCM a) L
           is_quadratic := ⟨?_⟩ }
  rw [← IntermediateField.finrank_top', ← h, IntermediateField.adjoin.finrank hwint, hw2]

end OverRawCM

/-- Close a genuine simple adjunction inside a chosen subfield of a larger
field. This carries the same generator through the tower maps. -/
private theorem mem_of_simple_adjoin {B C L : Type*} [Field B] [Field C] [Field L]
    [Algebra B C] [Algebra C L] [Algebra B L] [IsScalarTower B C L]
    (T : Subfield L) {u : C} (hgen : B⟮u⟯ = ⊤)
    (hB : ∀ b : B, algebraMap B L b ∈ T) (hu : algebraMap C L u ∈ T)
    (c : C) : algebraMap C L c ∈ T := by
  let P := (T.comap (algebraMap C L)).toIntermediateField
    (fun b : B => show algebraMap C L (algebraMap B C b) ∈ T by
      rw [← IsScalarTower.algebraMap_apply]; exact hB b)
  have hP : B⟮u⟯ ≤ P := adjoin_le_iff.2 (Set.singleton_subset_iff.mpr hu)
  exact (hgen ▸ hP) (show c ∈ (⊤ : IntermediateField B C) from trivial)

private theorem conj_inv_of_norm_one {L : Type*} [Field L]
    {u : L} (φ : L →+* ℂ) (h : ‖φ u‖ = 1) : star (φ u) = (φ u)⁻¹ := by
  exact (Complex.inv_eq_conj h).symm

/-- A root of unity remains on the unit circle under an arbitrary embedding. -/
theorem rootOfUnity_embedding_conj_inv {L : Type*} [Field L] {u : L} {n : ℕ}
    (hn : 0 < n) (hu : u ^ n = 1) (φ : L →+* ℂ) : star (φ u) = (φ u)⁻¹ := by
  apply conj_inv_of_norm_one φ
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
  rw [← norm_pow, ← map_pow, hu, map_one, norm_one]

/-- The actual quadratic norm-one condition gives ordinary complex modulus
one under every embedding, including both orientations. -/
theorem raw_norm_one_embedding (β : RawCM a) (hβ : β * star β = 1) (φ : RawCM a →+* ℂ) :
    ‖φ β‖ = 1 := by
  have h := congrArg φ hβ
  rw [map_mul, embedding_star, map_one] at h
  change φ β * conj (φ β) = 1 at h
  rw [Complex.mul_conj'] at h
  have h₂ : ‖φ β‖ ^ 2 = (1:ℝ) := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp h₂


private theorem conjugate_radical {L : Type*} [Field L] [Algebra (RawCM a) L]
    {β : RawCM a} (hβ : β * star β = 1) {r : ℕ} (hr : 0 < r)
    {u : L} (hp : u ^ r = algebraMap (RawCM a) L β) (φ : L →+* ℂ) :
    star (φ u) = (φ u)⁻¹ := by
  apply conj_inv_of_norm_one φ
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hr.ne').mp
  rw [← norm_pow, ← map_pow, hp]
  exact raw_norm_one_embedding β hβ (φ.comp (algebraMap (RawCM a) L))

variable {r : ℕ}

/-- The chosen primitive power's own generated subfield has the expected
generator when viewed as a field in its own right. -/
theorem base_gen (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    (RawCM a)⟮baseRoot τ⟯ = ⊤ := by
  have hp : IsIntegral (RawCM a) (τ^r) :=
    ((hτ.pow (Nat.mul_pos hr.pos hr.pos) rfl).isIntegral hr.pos).tower_top
  exact IntermediateField.adjoin_eq_top_of_algebra (RawCM a) _
    (IntermediateField.adjoin.powerBasis hp).adjoin_gen_eq_top

/-- The actual larger field is generated by the very same primitive root
that defines the base, not by a replacement generator. -/
theorem large_gen (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    (RawCM a)⟮τ⟯ = ⊤ := by
  let _ : NeZero (r*r) := ⟨mul_ne_zero hr.ne_zero hr.ne_zero⟩
  let _ : NeZero ((r*r : ℕ) : RawCM a) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  rw [← IntermediateField.toSubalgebra_inj,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (hτ.isIntegral (Nat.mul_pos hr.pos hr.pos)).tower_top.isAlgebraic,
    IntermediateField.top_toSubalgebra]
  exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hτ

private theorem baseImage_mem {L : Type*} [Field L] [Algebra (RawCM a) L]
    {τ : Large a r} [Algebra (Base τ) L] [IsScalarTower (RawCM a) (Base τ) L]
    (hr : r.Prime) (hτ : IsPrimitiveRoot τ (r*r)) (x : Base τ) :
    algebraMap (Base τ) L x ∈ realAdj (a := a) L := by
  apply mem_of_simple_adjoin (realAdj (a := a) L).toSubfield (base_gen hr hτ)
      (raw_mem_realAdj L) _ x
  apply inv_conj_mem_realAdj L
  apply rootOfUnity_embedding_conj_inv hr.pos
  rw [← map_pow, (baseRoot_primitive hr hτ).pow_eq_one, map_one]

private theorem largeImage_mem {L : Type*} [Field L] [Algebra (RawCM a) L]
    {τ : Large a r} [Algebra (Large a r) L] [IsScalarTower (RawCM a) (Large a r) L]
    (hr : r.Prime) (hτ : IsPrimitiveRoot τ (r*r)) (x : Large a r) :
    algebraMap (Large a r) L x ∈ realAdj (a := a) L := by
  apply mem_of_simple_adjoin (realAdj (a := a) L).toSubfield (large_gen hr hτ)
      (raw_mem_realAdj L) _ x
  apply inv_conj_mem_realAdj L
  apply rootOfUnity_embedding_conj_inv (Nat.mul_pos hr.pos hr.pos)
  rw [← map_pow, hτ.pow_eq_one, map_one]

/-- The exact cyclotomic base is CM. -/
theorem base_cm (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    IsCMField (Base τ) := by
  let _ : NumberField (Large a r) := large_numberField hr
  apply isCM_of_realAdj_top (a := a) (Base τ)
  apply top_unique
  intro x _
  simpa using baseImage_mem (L := Base τ) hr hτ x

/-- The exact larger cyclotomic field is CM. -/
theorem large_cm (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    IsCMField (Large a r) := by
  let _ : NumberField (Large a r) := large_numberField hr
  apply isCM_of_realAdj_top (a := a) (Large a r)
  apply top_unique
  intro x _
  simpa using largeImage_mem (L := Large a r) hr hτ x

variable (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]

/-- The exact ambient field with the carried radical has a maximal real field
of index two, without any absolute Galois premise. -/
theorem ambient_cm (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (hβ : β * star β = 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    IsCMField (Ambient β r) := by
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  apply isCM_of_realAdj_top (a := a) (Ambient β r)
  apply top_unique
  intro x _
  have hx := mem_of_simple_adjoin (realAdj (a := a) (Ambient β r)).toSubfield
    (IntermediateField.adjoin_root_eq_top (radicalPolynomial β r))
    (largeImage_mem (L := Ambient β r) hr hτ) (c := x)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx
  exact hx (inv_conj_mem_realAdj _ (conjugate_radical hβ hr.pos (radicalRoot_pow β)))

/-- The generator of the smaller radical field is the same carried root. -/
abbrev smallRoot (τ : Large a r) : Radical τ β :=
  ⟨radicalRoot β r,mem_adjoin_simple_self (Base τ) _⟩

private theorem smallRoot_pow (τ : Large a r) :
    smallRoot β τ ^ r = algebraMap (RawCM a) (Radical τ β) β := by
  let _ : IsScalarTower (RawCM a) (Radical τ β) (Ambient β r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  apply (algebraMap (Radical τ β) (Ambient β r)).injective
  rw [map_pow, ← IsScalarTower.algebraMap_apply]
  exact radicalRoot_pow β

private theorem small_gen (hr : r.Prime) (τ : Large a r) :
    (Base τ)⟮smallRoot β τ⟯ = ⊤ := by
  let E := Base τ
  let b := algebraMap (RawCM a) E β
  have hInt : IsIntegral E (radicalRoot β r) := by
    refine ⟨X^r - C b, monic_X_pow_sub_C _ hr.ne_zero, ?_⟩
    simp [b, radicalRoot_pow β, ← IsScalarTower.algebraMap_apply]
  exact IntermediateField.adjoin_eq_top_of_algebra E _
    (IntermediateField.adjoin.powerBasis hInt).adjoin_gen_eq_top

/-- The actual smaller radical field, with the same root as the ambient
field and the same base generator, is CM. -/
theorem radical_cm (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (hβ : β * star β = 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    IsCMField (Radical τ β) := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  apply isCM_of_realAdj_top (a := a) (Radical τ β)
  apply top_unique
  intro x _
  have hx := mem_of_simple_adjoin (realAdj (a := a) (Radical τ β)).toSubfield (small_gen β hr τ)
    (baseImage_mem (L := Radical τ β) hr hτ) (c := x)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx
  exact hx (inv_conj_mem_realAdj _ (conjugate_radical hβ hr.pos (smallRoot_pow β τ)))

/-- The canonical complex conjugation of the exact ambient field inverts
both the carried primitive root and the carried radical, simultaneously. -/
theorem ambient_conj_generators (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) (hβ : β * star β = 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    let _ : IsCMField (Ambient β r) := ambient_cm β hr hτ hβ
    let c := IsCMField.complexConj (Ambient β r)
    c (algebraMap (Large a r) (Ambient β r) τ) = (algebraMap (Large a r) (Ambient β r) τ)⁻¹ ∧
      c (radicalRoot β r) = (radicalRoot β r)⁻¹ := by
  let F := Ambient β r
  let _ : NumberField F := ambient_numberField β hr
  let _ : IsCMField F := ambient_cm β hr hτ hβ
  let φ : F →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  constructor
  · apply φ.injective
    rw [IsCMField.complexEmbedding_complexConj, map_inv₀]
    apply rootOfUnity_embedding_conj_inv (Nat.mul_pos hr.pos hr.pos) _ φ
    rw [← map_pow, hτ.pow_eq_one, map_one]
  · apply φ.injective
    rw [IsCMField.complexEmbedding_complexConj, map_inv₀]
    exact conjugate_radical hβ hr.pos (radicalRoot_pow β) φ

/-- All four actual fields in one receipt with no supplied CM or
absolute Galois assumption. -/
theorem tower_cm (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) (hβ : β * star β = 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    IsCMField (Base τ) ∧ IsCMField (Radical τ β) ∧
      IsCMField (Large a r) ∧ IsCMField (Ambient β r) :=
  ⟨base_cm hr hτ, radical_cm β hr hτ hβ, large_cm hr hτ, ambient_cm β hr hτ hβ⟩


/-- The CM property is attached to the same tower receipt and same primitive
root, without replacing the selected element by another representative. -/
theorem actual_tower_cm (hr : r.Prime) (hr2 : 2 < r) (hβ : β * star β = 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∃ (τ : Large a r), TowerReceipt β τ ∧
      IsCMField (Base τ) ∧ IsCMField (Radical τ β) ∧
      IsCMField (Large a r) ∧ IsCMField (Ambient β r) := by
  obtain ⟨τ,h⟩ := actual_tower β hr hr2
  exact ⟨τ,h,tower_cm β hr h.primitive hβ⟩

omit β in
/-- The actual reached homogeneous packet supplies both the irreducibility
and norm-one inputs of its own CM tower. -/
theorem reached_homogeneous_cm (ha : 3 < a) (d : ConductorScan.Data) [Fact d.r.Prime]
    (hr : 2 < d.r) (es : List Entry) (st : State a) (he : basisPackets a d.r = some (st,es))
    (bound : Nat) (s : CalState) (reach : Reachable a d es bound s) (v : Vector)
    (hv : nextVector es.length s = some v) :
    let β := globalBeta ha (packet es v)
    ∃ hi : Irreducible (radicalPolynomial β d.r),
      let _ : Fact (Irreducible (radicalPolynomial β d.r)) := ⟨hi⟩
      let _ : NumberField (Ambient β d.r) := ambient_numberField β (Fact.out : d.r.Prime)
      ∃ (τ : Large a d.r), TowerReceipt β τ ∧
        IsCMField (Base τ) ∧ IsCMField (Radical τ β) ∧
        IsCMField (Large a d.r) ∧ IsCMField (Ambient β d.r) := by
  let h := ConductorCyclotomicNonpower.reached_homogeneous ha d hr es st he bound s reach v hv
  refine ⟨h,?_⟩
  let _ : Fact (Irreducible (radicalPolynomial (globalBeta ha (packet es v)) d.r)) := ⟨h⟩
  exact actual_tower_cm _ (Fact.out : d.r.Prime) hr
    (ConductorHomogeneousNonpower.reached_nonpower ha d hr es st he bound s reach v hv).1

omit β in
/-- The actual protected affine solve supplies both inputs of its own CM
tower, on the same returned list of signed words. -/
theorem reached_affine_cm (ha : 3 < a) (d : ConductorScan.Data)
    [Fact d.p.Prime] [Fact d.r.Prime] (hr : 2 < d.r) (hD : d.D = discriminantSize a)
    (bound u : Nat) (hs : rootFlag a d.p u = true)
    (f : Form) (w : QuadraticConductorBatch.IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a (protectedData a bound (actualWords w es) d) es bound = some s)
    (sol : Solution) (hSol : solvePrepared a d.r es s f w = some sol) :
    let β := globalBeta ha sol.fixed
    ∃ hi : Irreducible (radicalPolynomial β d.r),
      let _ : Fact (Irreducible (radicalPolynomial β d.r)) := ⟨hi⟩
      let _ : NumberField (Ambient β d.r) := ambient_numberField β (Fact.out : d.r.Prime)
      ∃ (τ : Large a d.r), TowerReceipt β τ ∧
        IsCMField (Base τ) ∧ IsCMField (Radical τ β) ∧
        IsCMField (Large a d.r) ∧ IsCMField (Ambient β d.r) := by
  let h := ConductorCyclotomicNonpower.reached_affine ha d hr hD bound u hs f w st es
    hb he s hCal sol hSol
  refine ⟨h,?_⟩
  let _ : Fact (Irreducible (radicalPolynomial (globalBeta ha sol.fixed) d.r)) := ⟨h⟩
  exact actual_tower_cm _ (Fact.out : d.r.Prime) hr
    (ConductorAffineRadicand.reached_affine ha d (by omega) hD bound u hs f w st es
      hb he s hCal sol hSol).2.2.norm_one

end
end PrimeFieldFactorization.ConductorActualCM
