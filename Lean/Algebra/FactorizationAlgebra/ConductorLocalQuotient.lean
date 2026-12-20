import FactorizationAlgebra.ConductorFinalSeparator
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace PrimeFieldFactorization.ConductorLocalQuotient
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer ConductorInputSite ConductorObservations
  ConductorFinalSeparator ConductorReducedForm ConductorIdealTrace
  ConductorAdaptiveCalibration QuadraticConductorBatch
open scoped NumberField

variable {a q : Nat} [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)

/-- The literal integer ideal (q) in the actual full integer ring. -/
noncomputable def rationalIdeal (a q : Nat) [Fact a.Prime] : Ideal (𝓞 (RawCM a)) :=
  Ideal.span {(q : 𝓞 (RawCM a))}

abbrev ModOrder (a q : Nat) [Fact a.Prime] := 𝓞 (RawCM a) ⧸ rationalIdeal a q

noncomputable def reductions (s : Site q (wT a) (wN a)) :
    𝓞 (RawCM a) →+* ZMod q × ZMod q :=
  (reduceCMAt ha s).prod (reduceCMAt ha (opposite s))

private theorem decode_const (n : Int) : decode a ha (n,0) = (n : 𝓞 (RawCM a)) := by
  simp [decode,intImage]

/-- Joint reduction kernel is the literal ideal (q), as follows from
the two actual linear congruences in the integral quadratic basis. -/
theorem reductions_ker (s : Site q (wT a) (wN a)) :
    RingHom.ker (reductions ha s) = rationalIdeal a q := by
  apply le_antisymm
  · intro z hz
    obtain ⟨w,rfl⟩ := decode_surj a ha z
    have he := RingHom.mem_ker.mp hz
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change reduceCMAt ha s (decode a ha w) = 0 at hl
    change reduceCMAt ha (opposite s) (decode a ha w) = 0 at hr
    rw [reduceCMAt_decode] at hl hr
    change (w.1 : ZMod q) + w.2*s.right = 0 at hr
    have h2 : (w.2 : ZMod q) = 0 := by
      have hh : (w.2 : ZMod q)*(s.left-s.right)=0 := by linear_combination hl-hr
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr s.distinct)
    have h1 : (w.1 : ZMod q) = 0 := by simpa [h2] using hl
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w.1 q).mp h1
    obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w.2 q).mp h2
    change decode a ha w ∈ Ideal.span {(q : 𝓞 (RawCM a))}
    apply Ideal.mem_span_singleton.mpr
    refine ⟨decode a ha (m,n),?_⟩
    have HQ : decode a ha ((q : Int),0) = (q : 𝓞 (RawCM a)) := by simp [decode_const ha]
    rw [← HQ,← decode_mul]
    congr 1
    exact Prod.ext (by simpa [mulWord] using hm) (by simpa [mulWord] using hn)
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    apply RingHom.mem_ker.mpr
    rw [map_natCast]
    change ((q : ZMod q),(q : ZMod q)) = (0,0)
    simp

/-- Two scalar residues lift to an actual integral coordinate pair,
by the exact distinct-root determinant. -/
theorem reductions_surjective (s : Site q (wT a) (wN a)) : Function.Surjective (reductions ha s) := by
  rintro ⟨x,y⟩
  let v : ZMod q := (x-y)/(s.left-s.right)
  let u := x-v*s.left
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective u
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective v
  refine ⟨decode a ha (m,n),Prod.ext ?_ ?_⟩
  · change reduceCMAt ha s (decode a ha (m,n)) = x
    rw [reduceCMAt_decode]
    change (m : ZMod q)+(n : ZMod q)*s.left = x
    rw [hm,hn]
    simp [u]
  · change reduceCMAt ha (opposite s) (decode a ha (m,n)) = y
    rw [reduceCMAt_decode]
    change (m : ZMod q)+(n : ZMod q)*s.right = y
    rw [hm,hn]
    have he : v*(s.left-s.right) = x-y :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr s.distinct)
    dsimp [u]
    linear_combination -he

/-- CRT over the actual ring of integers modulo the rational conductor,
with the stored left root used in the first factor. -/
noncomputable def residueCRT (s : Site q (wT a) (wN a)) :
    ModOrder a q ≃+* ZMod q × ZMod q :=
  (Ideal.quotEquivOfEq (reductions_ker ha s).symm).trans
    ((reductions ha s).quotientKerEquivOfSurjective (reductions_surjective ha s))

theorem residueCRT_mk (s : Site q (wT a) (wN a)) (z : 𝓞 (RawCM a)) :
    residueCRT ha s (Ideal.Quotient.mk (rationalIdeal a q) z) =
      (reduceCMAt ha s z,reduceCMAt ha (opposite s) z) := by
  simp only [residueCRT,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Conjugation of the real CM integer swaps the two CRT components. -/
theorem reductions_conjugate (s : Site q (wT a) (wN a)) (z : 𝓞 (RawCM a)) :
    reductions ha s (conjIntegers a z) = (reductions ha s z).swap := by
  obtain ⟨w,rfl⟩ := decode_surj a ha z
  rw [conjIntegers_decode ha]
  change (reduceCMAt ha s (decode a ha (conjugateWord (wT a) w)),
    reduceCMAt ha (opposite s) (decode a ha (conjugateWord (wT a) w))) =
    (reduceCMAt ha (opposite s) (decode a ha w),reduceCMAt ha s (decode a ha w))
  simp only [reduceCMAt_decode,opposite,conjugateWord,Int.cast_add,Int.cast_mul,
    Int.cast_neg,Int.cast_natCast]
  rw [← s.trace_eq]
  exact Prod.ext (by ring) (by ring)

/-- Transport actual units of the conductor residue ring, not only
field elements possibly equal to zero. -/
noncomputable def unitCRT (s : Site q (wT a) (wN a)) :
    (ModOrder a q)ˣ ≃* (ZMod q)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (residueCRT ha s).toMulEquiv).trans MulEquiv.prodUnits

theorem unitCRT_coe (s : Site q (wT a) (wN a)) (b : (ModOrder a q)ˣ) :
    (((unitCRT ha s b).1 : ZMod q),((unitCRT ha s b).2 : ZMod q)) =
      residueCRT ha s (b : ModOrder a q) := rfl

/-- Scalar lift into the units of the actual rational-conductor
quotient. Its CRT coordinates are literally diagonal. -/
noncomputable def scalarLift (s : Site q (wT a) (wN a)) :
    (ZMod q)ˣ →* (ModOrder a q)ˣ where
  toFun z := (unitCRT ha s).symm (z,z)
  map_one' := map_one (unitCRT ha s).symm
  map_mul' x y := map_mul (unitCRT ha s).symm (x,x) (y,y)

theorem scalarLift_literal (s : Site q (wT a) (wN a)) (z : (ZMod q)ˣ) (n : Int)
    (hn : (n : ZMod q) = z) :
    ↑(scalarLift ha s z) = Ideal.Quotient.mk (rationalIdeal a q) (n : 𝓞 (RawCM a)) := by
  apply (residueCRT ha s).injective
  rw [← unitCRT_coe,residueCRT_mk,map_intCast,map_intCast,hn]
  change (((unitCRT ha s ((unitCRT ha s).symm (z,z))).1 : ZMod q),
    ((unitCRT ha s ((unitCRT ha s).symm (z,z))).2 : ZMod q)) = (↑z,↑z)
  rw [MulEquiv.apply_symm_apply]

noncomputable def orientedRatio (s : Site q (wT a) (wN a)) :
    (ModOrder a q)ˣ →* (ZMod q)ˣ where
  toFun b := (unitCRT ha s b).1/(unitCRT ha s b).2
  map_one' := by simp
  map_mul' x y := by simp [mul_div_mul_comm]

noncomputable def diagonalScalars (s : Site q (wT a) (wN a)) :
    Subgroup (ModOrder a q)ˣ := (scalarLift ha s).range

theorem ratio_ker (s : Site q (wT a) (wN a)) :
    (orientedRatio ha s).ker = diagonalScalars ha s := by
  ext b
  rw [MonoidHom.mem_ker]
  change (unitCRT ha s b).1/(unitCRT ha s b).2=1 ↔ ∃ z, scalarLift ha s z=b
  rw [div_eq_one]
  constructor
  · intro he
    refine ⟨(unitCRT ha s b).1,?_⟩
    apply (unitCRT ha s).injective
    change unitCRT ha s ((unitCRT ha s).symm ((unitCRT ha s b).1,(unitCRT ha s b).1)) = _
    rw [MulEquiv.apply_symm_apply]
    exact Prod.ext rfl he
  · rintro ⟨z,rfl⟩
    simp [scalarLift]

private theorem ratio_rightInverse (s : Site q (wT a) (wN a)) :
    Function.RightInverse (fun z => (unitCRT ha s).symm (z,1)) (orientedRatio ha s) := by
  intro z
  simp [orientedRatio]

/-- The actual local scalar quotient in the ring-class obstruction.
The quotient map is first-component divided by second, not a discrete
logarithm or a choice of primitive generator. -/
noncomputable def localCharacter (s : Site q (wT a) (wN a)) :
    (ModOrder a q)ˣ ⧸ diagonalScalars ha s ≃* (ZMod q)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ratio_ker ha s).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (orientedRatio ha s) _ (ratio_rightInverse ha s))

theorem localCharacter_mk (s : Site q (wT a) (wN a)) (b : (ModOrder a q)ˣ) :
    localCharacter ha s (QuotientGroup.mk b) = orientedRatio ha s b := by
  rw [localCharacter,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

omit ha [Fact a.Prime] in
/-- In a prime residue field the Euler power is exactly the existing
cyclic-group rth-power criterion, for every positive divisor r of q−1. -/
theorem field_unit_power_iff (r : Nat) (hr : 0 < r) (hd : r ∣ q-1) (b : (ZMod q)ˣ) :
    b^((q-1)/r)=1 ↔ ∃ x : (ZMod q)ˣ, x^r=b := by
  constructor
  · intro hb
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    obtain ⟨m,hm⟩ : b ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg b
    change g^m=b at hm
    have ho : orderOf g=q-1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
    have hq : 0 < q-1 := by have hp := (Fact.out : Nat.Prime q).one_lt; omega
    have hk : 0 < (q-1)/r := Nat.div_pos (Nat.le_of_dvd hq hd) hr
    rw [← hm,← pow_mul] at hb
    have hdiv : r*((q-1)/r) ∣ m*((q-1)/r) := by
      rw [mul_comm r,Nat.div_mul_cancel hd]
      simpa only [ho] using orderOf_dvd_of_pow_eq_one hb
    obtain ⟨n,hn⟩ := Nat.dvd_of_mul_dvd_mul_right hk hdiv
    exact ⟨g^n,by rw [← pow_mul,mul_comm n,← hn,hm]⟩
  · rintro ⟨x,rfl⟩
    rw [← pow_mul,mul_comm r,Nat.div_mul_cancel hd]
    exact ZMod.units_pow_card_sub_one_eq_one _ _

/-- The elementary local lift condition: a unit is an rth power
modulo scalar units iff its literal oriented ratio passes the power
test. No global Picard-group exact sequence is used. -/
theorem local_power_iff (s : Site q (wT a) (wN a)) (r : Nat) (hr : 0 < r)
    (hd : r ∣ q-1) (b : (ModOrder a q)ˣ) :
    (∃ x : (ModOrder a q)ˣ ⧸ diagonalScalars ha s, x^r=QuotientGroup.mk b) ↔
      (orientedRatio ha s b)^((q-1)/r)=1 := by
  rw [field_unit_power_iff r hr hd]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨localCharacter ha s x,by rw [← map_pow,hx,localCharacter_mk ha s]⟩
  · rintro ⟨x,hx⟩
    refine ⟨(localCharacter ha s).symm x,(localCharacter ha s).injective ?_⟩
    rw [map_pow,MulEquiv.apply_symm_apply,hx,localCharacter_mk ha s]


/-- The same criterion expressed by an actual scalar adjustment of an
rth power in the local residue units. This is the local part of the
ring-class condition, without an unproved assertion about global
invertible-ideal classes. -/
theorem power_up_to_scalar_iff (s : Site q (wT a) (wN a)) (r : Nat) (hr : 0 < r)
    (hd : r ∣ q-1) (b : (ModOrder a q)ˣ) :
    (∃ (x : (ModOrder a q)ˣ) (z : (ZMod q)ˣ), x^r * scalarLift ha s z = b) ↔
      (orientedRatio ha s b)^((q-1)/r)=1 := by
  rw [field_unit_power_iff r hr hd]
  constructor
  · rintro ⟨x,z,rfl⟩
    have hz : orientedRatio ha s (scalarLift ha s z)=1 := by
      apply MonoidHom.mem_ker.mp
      rw [ratio_ker ha s]
      exact ⟨z,rfl⟩
    exact ⟨orientedRatio ha s x,by rw [map_mul,map_pow,hz,mul_one]⟩
  · rintro ⟨w,hw⟩
    let x := (unitCRT ha s).symm (w,1)
    have hx : orientedRatio ha s x=w := ratio_rightInverse ha s w
    have hRatio : orientedRatio ha s ((x^r)⁻¹*b)=1 := by
      rw [map_mul,map_inv,map_pow,hx,hw,inv_mul_cancel]
    have hScalar := MonoidHom.mem_ker.mpr hRatio
    rw [ratio_ker ha s] at hScalar
    obtain ⟨z,hz⟩ := hScalar
    exact ⟨x,z,by rw [hz,mul_inv_cancel_left]⟩

noncomputable def conjugateUnit (s : Site q (wT a) (wN a)) (b : (ModOrder a q)ˣ) :
    (ModOrder a q)ˣ := (unitCRT ha s).symm (unitCRT ha s b).swap

theorem conjugateUnit_literal (s : Site q (wT a) (wN a)) (b : (ModOrder a q)ˣ)
    (x : 𝓞 (RawCM a)) (hx : (b : ModOrder a q) = Ideal.Quotient.mk (rationalIdeal a q) x) :
    (conjugateUnit ha s b : ModOrder a q) =
      Ideal.Quotient.mk (rationalIdeal a q) (conjIntegers a x) := by
  apply (residueCRT ha s).injective
  rw [← unitCRT_coe,residueCRT_mk]
  change (((unitCRT ha s ((unitCRT ha s).symm (unitCRT ha s b).swap)).1 : ZMod q),
    ((unitCRT ha s ((unitCRT ha s).symm (unitCRT ha s b).swap)).2 : ZMod q)) =
    reductions ha s (conjIntegers a x)
  rw [MulEquiv.apply_symm_apply,reductions_conjugate ha s]
  have he := congrArg (residueCRT ha s) hx
  rw [← unitCRT_coe,residueCRT_mk] at he
  exact congrArg Prod.swap he

/-- The ratio coordinate really is the first coordinate of the
norm-one representative b/conj(b); the other is its inverse. -/
theorem normOne_coordinates (s : Site q (wT a) (wN a)) (b : (ModOrder a q)ˣ) :
    unitCRT ha s (b/conjugateUnit ha s b) = (orientedRatio ha s b,(orientedRatio ha s b)⁻¹) := by
  rw [map_div]
  unfold conjugateUnit
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · change (unitCRT ha s b).2/(unitCRT ha s b).1 =
      ((unitCRT ha s b).1/(unitCRT ha s b).2)⁻¹
    rw [inv_div]

private theorem word_nonzero (s : Site q (wT a) (wN a)) (w : IntPair)
    (hw : ¬ (q : Int) ∣ normZ (wT a) (wN a) w) :
    reduceCMAt ha s (decode a ha w) ≠ 0 ∧ reduceCMAt ha (opposite s) (decode a ha w) ≠ 0 := by
  have he : reduceCMAt ha s (decode a ha w) * reduceCMAt ha (opposite s) (decode a ha w) =
      (normZ (wT a) (wN a) w : ZMod q) := by
    simp only [reduceCMAt_decode,opposite,normZ,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [← s.trace_eq,← s.norm_eq]
    ring
  apply mul_ne_zero_iff.mp
  rw [he]
  intro hz
  exact hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

noncomputable def wordUnit (s : Site q (wT a) (wN a)) (w : IntPair)
    (hw : ¬ (q : Int) ∣ normZ (wT a) (wN a) w) : (ModOrder a q)ˣ :=
  (unitCRT ha s).symm (Units.mk0 _ (word_nonzero ha s w hw).1,
    Units.mk0 _ (word_nonzero ha s w hw).2)

theorem wordUnit_literal (s : Site q (wT a) (wN a)) (w : IntPair)
    (hw : ¬ (q : Int) ∣ normZ (wT a) (wN a) w) :
    (wordUnit ha s w hw : ModOrder a q) = Ideal.Quotient.mk (rationalIdeal a q) (decode a ha w) := by
  apply (residueCRT ha s).injective
  rw [← unitCRT_coe,residueCRT_mk]
  unfold wordUnit
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem wordUnit_ratio (s : Site q (wT a) (wN a)) (w : IntPair)
    (hw : ¬ (q : Int) ∣ normZ (wT a) (wN a) w) :
    (orientedRatio ha s (wordUnit ha s w hw) : ZMod q) =
      evalWord q s.left w / evalWord q s.right w := by
  change (((unitCRT ha s (wordUnit ha s w hw)).1/
    (unitCRT ha s (wordUnit ha s w hw)).2 : (ZMod q)ˣ) : ZMod q) = _
  unfold wordUnit
  rw [MulEquiv.apply_symm_apply]
  simp only [Units.val_div_eq_div_val,Units.val_mk0,reduceCMAt_decode,opposite,evalWord]

/-- The actual unit in O_K/(q) associated with all signed words of the
fixed packet. Negative entries use inverse units in this proof model;
the executable packed scan still uses its existing swap convention. -/
noncomputable def packetUnit (s : Site q (wT a) (wN a)) :
    (xs : Fixed) → OffSupports (wT a) (wN a) xs q → (ModOrder a q)ˣ
  | [],_ => 1
  | (w,n)::xs,h =>
      wordUnit ha s w (h (w,n) (by simp)) ^ n *
        packetUnit s xs (fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [Fact a.Prime] in
private theorem eval_conj_word (s : Site q (wT a) (wN a)) (w : IntPair) :
    evalWord q s.left (conjugateWord (wT a) w)=evalWord q s.right w := by
  simp only [evalWord,conjugateWord,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
  rw [← s.trace_eq]
  ring

private theorem factor_ratio {F : Type*} [Field F] (x y : F) (z : Int) :
    (if z<0 then y else x)^z.natAbs/(if z<0 then x else y)^z.natAbs=(x/y)^z := by
  by_cases h : z<0
  · obtain ⟨n,he⟩ := Int.exists_eq_neg_ofNat h.le
    simp only [ite_eq_left h,← div_pow]
    rw [he,Int.natAbs_neg,Int.natAbs_natCast,zpow_neg,zpow_natCast,← inv_pow,inv_div]
  · obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
    simp only [ite_eq_right h,← div_pow]
    rw [he,Int.natAbs_natCast,zpow_natCast]

omit [Fact a.Prime] in
private theorem fixed_ratio_cons (s : Site q (wT a) (wN a)) (w : IntPair) (z : Int) (xs : Fixed) :
    evalFixed q (wT a) s.left ((w,z)::xs)/evalFixed q (wT a) s.right ((w,z)::xs) =
      (evalWord q s.left w/evalWord q s.right w)^z *
        (evalFixed q (wT a) s.left xs/evalFixed q (wT a) s.right xs) := by
  have hl : evalWord q s.left (factorWords (wT a) (w,z)).1 =
      if z < 0 then evalWord q s.right w else evalWord q s.left w := by
    by_cases h : z < 0 <;> simp [factorWords,h,eval_conj_word s]
  have hr : evalWord q s.right (factorWords (wT a) (w,z)).1 =
      if z < 0 then evalWord q s.left w else evalWord q s.right w := by
    have hh := eval_conj_word (opposite s) w
    change evalWord q s.right (conjugateWord (wT a) w) = evalWord q s.left w at hh
    by_cases h : z < 0 <;> simp [factorWords,h,hh]
  change (evalWord q s.left (factorWords (wT a) (w,z)).1 ^ z.natAbs *
      evalFixed q (wT a) s.left xs) /
    (evalWord q s.right (factorWords (wT a) (w,z)).1 ^ z.natAbs *
      evalFixed q (wT a) s.right xs) = _
  rw [← div_mul_div_comm,hl,hr,factor_ratio]

theorem packetUnit_ratio (s : Site q (wT a) (wN a)) (xs : Fixed)
    (hS : OffSupports (wT a) (wN a) xs q) :
    (orientedRatio ha s (packetUnit ha s xs hS) : ZMod q) =
      evalFixed q (wT a) s.left xs/evalFixed q (wT a) s.right xs := by
  induction xs with
  | nil => simp [packetUnit,evalFixed]
  | cons x xs ih =>
    obtain ⟨w,z⟩ := x
    have hw := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
    simp only [packetUnit,map_mul,map_zpow,Units.val_mul,Units.val_zpow_eq_zpow_val,wordUnit_ratio]
    rw [hw,fixed_ratio_cons]

noncomputable def packetClass (s : Site q (wT a) (wN a)) (xs : Fixed)
    (hS : OffSupports (wT a) (wN a) xs q) : (ModOrder a q)ˣ ⧸ diagonalScalars ha s :=
  QuotientGroup.mk (packetUnit ha s xs hS)

/-- The literal fixed scan symbol is exactly the local scalar-quotient
power obstruction, using the same two chosen sites and signed words. -/
theorem packetClass_power_iff (s : Site q (wT a) (wN a)) (xs : Fixed)
    (hS : OffSupports (wT a) (wN a) xs q) (r : Nat) (hr : 0 < r) (hd : r ∣ q-1) :
    (∃ c : (ModOrder a q)ˣ ⧸ diagonalScalars ha s, c^r=packetClass ha s xs hS) ↔
      literalSymbol s r xs=1 := by
  rw [packetClass,local_power_iff ha s r hr hd]
  constructor
  · intro h
    have hh := congrArg (fun z : (ZMod q)ˣ => (z : ZMod q)) h
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,packetUnit_ratio ha s xs hS,literalSymbol] using hh
  · intro h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,packetUnit_ratio ha s xs hS,literalSymbol] using h

/-- A genuine final record detects a non-rth-power class in the local
unit quotient at its stored least root. This is independent of the
global class-lift sequence or a Frobenius/analytic identification. -/
theorem final_class_nonpower (d : ConductorScan.Data) (cal : CalState) (xs : Fixed) (bound : Nat)
    (out : FinalHit) (h : HitSpec a d cal xs bound out) (hr : 0 < d.r) :
    let _ : Fact out.prime.Prime := ⟨h.site.prime⟩
    let s := orientedSite h.site.root
    (∀ j < out.root, rootFlag a out.prime j = false) ∧
      ¬ ∃ c : (ModOrder a out.prime)ˣ ⧸ diagonalScalars ha s,
        c^d.r = packetClass ha s xs h.eligible.2.1 := by
  let _ : Fact out.prime.Prime := ⟨h.site.prime⟩
  let s := orientedSite h.site.root
  refine ⟨h.leastRoot,?_⟩
  intro hc
  have he := (packetClass_power_iff ha s xs h.eligible.2.1 d.r hr h.valuationOne.1).mp hc
  exact h.value.2.2.1 (h.value.2.1.trans he)

end PrimeFieldFactorization.ConductorLocalQuotient
