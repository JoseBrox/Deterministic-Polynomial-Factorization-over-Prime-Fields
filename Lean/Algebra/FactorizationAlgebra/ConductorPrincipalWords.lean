import FactorizationAlgebra.ConductorCMOrder
import FactorizationAlgebra.ConductorResidueIdeal

namespace PrimeFieldFactorization.ConductorPrincipalWords

open ConductorCMOrder ConductorResidueIdeal ConductorSplitSite ConductorFixedAssembly
  ConductorWitnessTransfer QuadraticConductorBatch
open scoped NumberField

/-- Convert the actual rational coordinates u+v√(-a) to the prepared
integral basis. Taking the rational numerator is safe on ring-of-integers
inputs: the proof below shows the two transformed denominators are one. -/
def encode (a : Nat) (z : RawCM a) : IntPair :=
  if a%4=3 then ((z.re-z.im).num, (2*z.im).num)
  else (z.re.num,z.im.num)

abbrev wT := traceParam
abbrev wN := normParam

noncomputable def decode (a : Nat) [Fact a.Prime] (ha : 3 < a) (x : IntPair) :
    𝓞 (RawCM a) :=
  cmOrderEquiv a ha (intImage (wT a) (wN a) x)

private theorem decode_val (a : Nat) [Fact a.Prime] (ha : 3 < a) (x : IntPair) :
    (decode a ha x : RawCM a) =
      (x.1 : RawCM a) + x.2 *
        (if a%4=3 then (1/2 : ℚ) • (1 + (QuadraticAlgebra.omega : RawCM a))
          else QuadraticAlgebra.omega) := by
  let f := (algebraMap (𝓞 (RawCM a)) (RawCM a)).comp (cmOrderEquiv a ha).toRingHom
  change f (intImage _ _ x) = _
  rw [intImage, map_add, map_mul, map_intCast, map_intCast]
  change _ + _ * (cmOrderEquiv a ha (AdjoinRoot.root (intPoly (wT a) (wN a))) : RawCM a) = _
  rw [cmOrderEquiv_root]
  split
  · rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
    ring
  · rfl

theorem encode_decode (a : Nat) [Fact a.Prime] (ha : 3 < a) (x : IntPair) :
    encode a (decode a ha x : RawCM a) = x := by
  rw [decode_val]
  by_cases h : a%4=3
  · simp only [encode, h, ite_true, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, zero_mul, mul_zero, zero_add, add_zero, smul_eq_mul, mul_one]
    rw [show (x.1 : ℚ) + (x.2 : ℚ)*(1/2) - (x.2 : ℚ)*(1/2) = x.1 by ring,
      show (2 : ℚ)*((x.2 : ℚ)*(1/2)) = x.2 by ring]
    simp
  · simp [encode, h]

theorem decode_surj (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    Function.Surjective (decode a ha) := by
  intro z
  let w := (cmQuadraticEquiv a ha).symm z
  refine ⟨(w.re,w.im), ?_⟩
  apply (cmQuadraticEquiv a ha).symm.injective
  change polyEquiv (wT a) (wN a) ((cmOrderEquiv a ha).symm
    (cmOrderEquiv a ha (intImage _ _ (w.re,w.im)))) = w
  rw [RingEquiv.symm_apply_apply, polyEquiv_intImage]


theorem decode_encode (a : Nat) [Fact a.Prime] (ha : 3 < a) (z : 𝓞 (RawCM a)) :
    decode a ha (encode a z) = z := by
  obtain ⟨x,rfl⟩ := decode_surj a ha z
  rw [encode_decode]

/-- At the actual CM embedding, the encoded conjugate is ordinary complex
conjugation on this quadratic field. This fixes the meaning of the ratio
α/ᾱ used by the power symbol for each principal generator. -/
theorem decode_conjugate (a : Nat) [Fact a.Prime] (ha : 3 < a) (x : IntPair) :
    (decode a ha (conjugateWord (wT a) x) : RawCM a) =
      star (decode a ha x : RawCM a) := by
  rw [decode_val, decode_val]
  by_cases h : a%4=3
  all_goals
    simp only [h, ite_true, ite_false, conjugateWord, wT, traceParam, Nat.cast_one,
      Nat.cast_zero, one_mul, zero_mul, add_zero, Int.cast_add, Int.cast_neg]
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, neg_zero,
        zero_mul, mul_zero, zero_add, add_zero, smul_eq_mul, mul_one] <;> ring

variable {a q : Nat}

noncomputable def reduceCMAt [Fact a.Prime] (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    𝓞 (RawCM a) →+* ZMod q :=
  (reduceAt s).comp (cmOrderEquiv a ha).symm.toRingHom

/-- Transport the explicit ideal (q,ω−u) to the full CM integer ring. -/
noncomputable def cmSiteIdeal [Fact a.Prime] (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    Ideal (𝓞 (RawCM a)) :=
  (residueIdeal s).comap (cmOrderEquiv a ha).symm.toRingHom

theorem cmSiteIdeal_eq_kernel [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) :
    cmSiteIdeal ha s = RingHom.ker (reduceCMAt ha s) := by
  rw [cmSiteIdeal, residueIdeal_eq_kernel, RingHom.comap_ker]
  rfl

theorem cmSiteIdeal_isPrime [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) : (cmSiteIdeal ha s).IsPrime := by
  rw [cmSiteIdeal_eq_kernel]
  exact RingHom.ker_isPrime _

theorem reduceCMAt_decode [Fact a.Prime] (ha : 3 < a) (s : Site q (wT a) (wN a))
    (x : IntPair) :
    reduceCMAt ha s (decode a ha x) = (x.1 : ZMod q) + x.2*s.left := by
  simp only [reduceCMAt, decode, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, reduceAt_intImage]

/-- A fixed ideal factorization receipt. The base affine generator uses
the raised conjugate ideal and the input prime; a basis generator uses a
single raised reduced ideal. Zero exponents carry no ideal support. -/
def idealProduct {R : Type*} [CommRing R] : List (Ideal R × Nat) → Ideal R
  | [] => 1
  | x :: xs => x.1 ^ x.2 * idealProduct xs

structure PrincipalWord (a : Nat) [Fact a.Prime] where
  generator : 𝓞 (RawCM a)
  idealFactors : List (Ideal (𝓞 (RawCM a)) × Nat)
  principal : Ideal.span {generator} = idealProduct idealFactors
  exponent : Int

def prepare (a : Nat) [Fact a.Prime] (rows : List (PrincipalWord a)) : Fixed :=
  rows.map fun row => (encode a row.generator, row.exponent)

def Away {R : Type*} [CommRing R] (P : Ideal R) (xs : List (Ideal R × Nat)) : Prop :=
  ∀ x ∈ xs, x.2 ≠ 0 → ¬ x.1 ≤ P

theorem idealProduct_not_le {R : Type*} [CommRing R] (P : Ideal R) (hp : P.IsPrime)
    (xs : List (Ideal R × Nat)) (hs : Away P xs) : ¬ idealProduct xs ≤ P := by
  let _ : P.IsPrime := hp
  induction xs with
  | nil =>
    intro h
    exact hp.ne_top (top_unique (by simpa [idealProduct, Ideal.one_eq_top] using h))
  | cons x xs ih =>
    have ht := ih (fun y hy => hs y (by simp [hy]))
    by_cases hz : x.2 = 0
    · simpa [idealProduct, hz] using ht
    · intro h
      rcases (hp.mul_le.mp h) with hpw | hpw
      · exact hs x (by simp) hz ((Ideal.IsPrime.pow_le_iff hz).mp hpw)
      · exact ht hpw

theorem generator_not_in_site [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) (w : PrincipalWord a)
    (hs : Away (cmSiteIdeal ha s) w.idealFactors) :
    reduceCMAt ha s w.generator ≠ 0 := by
  intro h
  apply idealProduct_not_le _ (cmSiteIdeal_isPrime ha s) _ hs
  rw [← w.principal, Ideal.span_singleton_le_iff_mem, cmSiteIdeal_eq_kernel]
  exact RingHom.mem_ker.mpr h

/-- Independent global ideal receipts and avoidance of each of the two
chosen actual primes imply the executable scan's coefficient-norm
exclusion. The caller does not assume the opaque OffSupports predicate. -/
theorem prepare_offSupports [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) (rows : List (PrincipalWord a))
    (hs : ∀ row ∈ rows,
      Away (cmSiteIdeal ha s) row.idealFactors ∧
        Away (cmSiteIdeal ha (opposite s)) row.idealFactors) :
    OffSupports (wT a) (wN a) (prepare a rows) q := by
  intro x hx he
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hleft,hright⟩ := hs w hw
  have hn := mul_ne_zero (generator_not_in_site ha s w hleft)
    (generator_not_in_site ha (opposite s) w hright)
  apply hn
  let u := encode a w.generator
  change (q : Int) ∣ normZ (wT a) (wN a) u at he
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  calc
    reduceCMAt ha s w.generator * reduceCMAt ha (opposite s) w.generator =
        (normZ (wT a) (wN a) u : ZMod q) := by
      conv_lhs =>
        rw [← decode_encode a ha w.generator, reduceCMAt_decode, reduceCMAt_decode]
      change ((u.1 : ZMod q) + u.2*s.left)*((u.1 : ZMod q) + u.2*s.right) = _
      simp only [normZ, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [← s.trace_eq, ← s.norm_eq]
      ring
    _ = 0 := hz

/-- The basis case uses the principal power of a fixed reduced ideal;
the affine offset uses the input prime times a power of its chosen
conjugate class representative. The principal receipts are assertions
about actual ideals, not facts about encoded arithmetic words. -/
def basisWord [Fact a.Prime] (I : Ideal (𝓞 (RawCM a))) (r : Nat)
    (alpha : 𝓞 (RawCM a)) (h : Ideal.span {alpha} = I^r) (z : Int) :
    PrincipalWord a where
  generator := alpha
  idealFactors := [(I,r)]
  principal := by simpa [idealProduct] using h
  exponent := z

def affineWord [Fact a.Prime] (P barA : Ideal (𝓞 (RawCM a))) (r : Nat)
    (alpha : 𝓞 (RawCM a)) (h : Ideal.span {alpha} = P*barA^r) :
    PrincipalWord a where
  generator := alpha
  idealFactors := [(P,1),(barA,r)]
  principal := by simpa [idealProduct] using h
  exponent := 1

/-- At a selected prime, evaluate the actual integral generators in the
two residue sites, then take the product of their signed ratios. -/
noncomputable def actualRatio [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) (rows : List (PrincipalWord a)) : ZMod q :=
  (rows.map fun w =>
    (reduceCMAt ha s w.generator / reduceCMAt ha (opposite s) w.generator)^w.exponent).prod

private theorem conjugate_eval (s : Site q (wT a) (wN a)) (u : IntPair) :
    ((conjugateWord (wT a) u).1 : ZMod q) + (conjugateWord (wT a) u).2*s.left =
      (u.1 : ZMod q) + u.2*s.right := by
  simp only [conjugateWord, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
  rw [← s.trace_eq]
  ring

private theorem signed_ratio {F : Type*} [Field F] (u v : F) (e : Int) :
    (if e<0 then v else u)^e.natAbs / (if e<0 then u else v)^e.natAbs = (u/v)^e := by
  by_cases h : e < 0
  · obtain ⟨n,he⟩ := Int.exists_eq_neg_ofNat h.le
    simp only [ite_eq_left h, ← div_pow]
    rw [he, Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  · obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
    simp only [ite_eq_right h, ← div_pow]
    rw [he, Int.natAbs_natCast, zpow_natCast]

/-- Selection-side quotient of the prepared words is exactly the product
of mathematical signed ratios. This proves transfer for the whole fixed
vector without composing separately assumed per-coordinate flags. -/
theorem actualRatio_eq_prepared [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) (rows : List (PrincipalWord a)) :
    evalFixed q (wT a) s.left (prepare a rows) /
      evalFixed q (wT a) s.right (prepare a rows) = actualRatio ha s rows := by
  induction rows with
  | nil => simp [prepare, evalFixed, actualRatio]
  | cons w rows ih =>
    let z := encode a w.generator
    let x := reduceCMAt ha s w.generator
    let y := reduceCMAt ha (opposite s) w.generator
    have hl : (z.1 : ZMod q) + z.2*s.left = x := by
      change _ = reduceCMAt ha s w.generator
      rw [← decode_encode a ha w.generator, reduceCMAt_decode]
    have hr : (z.1 : ZMod q) + z.2*s.right = y := by
      change _ = reduceCMAt ha (opposite s) w.generator
      rw [← decode_encode a ha w.generator, reduceCMAt_decode]
      rfl
    have hL : ((factorWords (wT a) (z,w.exponent)).1.1 : ZMod q) +
        (factorWords (wT a) (z,w.exponent)).1.2*s.left = if w.exponent<0 then y else x := by
      by_cases h : w.exponent < 0
      · simpa only [factorWords, ite_eq_left h, conjugate_eval] using hr
      · simpa only [factorWords, ite_eq_right h] using hl
    have hR : ((factorWords (wT a) (z,w.exponent)).1.1 : ZMod q) +
        (factorWords (wT a) (z,w.exponent)).1.2*s.right = if w.exponent<0 then x else y := by
      by_cases h : w.exponent < 0
      · have hv := conjugate_eval (opposite s) z
        change ((conjugateWord (wT a) z).1 : ZMod q) +
          (conjugateWord (wT a) z).2*s.right = (z.1 : ZMod q) + z.2*s.left at hv
        simpa only [factorWords, ite_eq_left h, hv] using hl
      · simpa only [factorWords, ite_eq_right h] using hr
    change
      ((((factorWords (wT a) (z,w.exponent)).1.1 : ZMod q) +
        (factorWords (wT a) (z,w.exponent)).1.2*s.left)^w.exponent.natAbs *
        evalFixed q (wT a) s.left (prepare a rows)) /
      ((((factorWords (wT a) (z,w.exponent)).1.1 : ZMod q) +
        (factorWords (wT a) (z,w.exponent)).1.2*s.right)^w.exponent.natAbs *
        evalFixed q (wT a) s.right (prepare a rows)) =
        (x/y)^w.exponent * actualRatio ha s rows
    rw [← div_mul_div_comm, hL, hR, signed_ratio, ih]

/-- The analytic caller can now provide the genuine element-ratio test
on fixed principal ideal generators. The scan's literal word encoding,
support exclusions, and scalar ratio are derived. -/
theorem cmWitness_of_principal [Fact a.Prime] (ha : 3 < a)
    (phase : Phase) (C : Nat) (d : ConductorScan.Data) (rows : List (PrincipalWord a))
    (q : Nat) (hp : q.Prime) (hb : q ≤ cutoff phase C d.r d.D d.p)
    (hv : d.r ∣ q-1) (hv2 : ¬ d.r*d.r ∣ q-1) (haq : q ∉ d.avoid)
    (hin : InputCondition phase d q) (s : Site q (wT a) (wN a))
    (hs : ∀ row ∈ rows,
      Away (cmSiteIdeal ha s) row.idealFactors ∧
        Away (cmSiteIdeal ha (opposite s)) row.idealFactors)
    (h : let _ : Fact q.Prime := ⟨hp⟩; (actualRatio ha s rows)^((q-1)/d.r) ≠ 1) :
    CMWitness phase C d (wT a) (wN a) (prepare a rows) q := by
  let _ : Fact q.Prime := ⟨hp⟩
  refine ⟨hp,hb,hv,hv2,haq,hin,prepare_offSupports ha s rows hs,s,?_⟩
  unfold RatioNontrivial
  rwa [actualRatio_eq_prepared ha s rows]

-- Literal round-trip coordinates in the two discriminant conventions.
example : encode 7 (⟨7/2,-3/2⟩ : RawCM 7) = (5,-3) := by
  change (((7/2 : ℚ)-(-3/2)).num, (2*(-3/2 : ℚ)).num) = _
  rw [show (7/2 : ℚ)-(-3/2) = 5 by norm_num, show (2*(-3/2) : ℚ) = -3 by norm_num]
  rfl
example : encode 5 (⟨-4,7⟩ : RawCM 5) = (-4,7) := by decide

end PrimeFieldFactorization.ConductorPrincipalWords
