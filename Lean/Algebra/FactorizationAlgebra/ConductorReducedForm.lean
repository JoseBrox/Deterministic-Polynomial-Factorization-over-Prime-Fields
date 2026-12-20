import FactorizationAlgebra.ConductorIdealPower
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace PrimeFieldFactorization.ConductorReducedForm

open Polynomial ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace
  ConductorSplitSite QuadraticConductorBatch QuadraticConductorSymbol
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- Positive-definite primitive binary quadratic forms, with signed middle
coefficient and the conventional tie sign on the reduced region. -/
structure Form where
  A : Nat
  B : Int
  C : Nat

def Reduced (D : Nat) (f : Form) : Prop :=
  0 < f.A ∧ f.B.natAbs ≤ f.A ∧ f.A ≤ f.C ∧
  ((f.B.natAbs = f.A ∨ f.A = f.C) → 0 ≤ f.B) ∧
  Nat.gcd f.A (Nat.gcd f.B.natAbs f.C) = 1 ∧
  f.B^2+(D : Int) = 4*(f.A : Int)*(f.C : Int)

instance (D : Nat) (f : Form) : Decidable (Reduced D f) := by
  unfold Reduced
  infer_instance

/-- sqrt(−D) = 2ω−T, so the second word is exactly (−B+sqrt(−D))/2. -/
def shiftWord (T : Nat) (f : Form) : Int := (f.B+(T : Int))/2

def formWords (T : Nat) (f : Form) : Two :=
  (((f.A : Int),0),(-shiftWord T f,1))

def authenticate (a : Nat) (f : Form) : Option Two :=
  if Reduced (discriminantSize a) f then some (formWords (wT a) f) else none

theorem authenticate_iff (a : Nat) (f : Form) (b : Two) :
    authenticate a f = some b ↔ Reduced (discriminantSize a) f ∧ b = formWords (wT a) f := by
  by_cases h : Reduced (discriminantSize a) f <;> simp [authenticate,h,eq_comm]

/-- The expected norm bound for the reduced region, stated exactly without
approximating the square root. -/
theorem reduced_norm_bound (D : Nat) (f : Form) (h : Reduced D f) :
    3*f.A*f.A ≤ D := by
  obtain ⟨_,hB,hC,_,_,hd⟩ := h
  have ha : ((f.B.natAbs : ℤ))^2 = f.B^2 := by
    simpa only [pow_two] using (Int.natAbs_mul_self' (a := f.B))
  have hb : (f.B.natAbs : ℤ)^2 ≤ (f.A : ℤ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left hB 2
  have hc : (f.A : ℤ) ≤ f.C := by exact_mod_cast hC
  have hp : (f.A : ℤ)*(f.A : ℤ) ≤ (f.A : ℤ)*f.C := by
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have he : 3*(f.A : ℤ)*f.A ≤ (D : ℤ) := by nlinarith
  exact_mod_cast he

theorem shiftWord_exact (a : Nat) (f : Form) (h : Reduced (discriminantSize a) f) :
    2*shiftWord (wT a) f = f.B+(wT a : Int) := by
  have ht := parity_parameters a
  have ht' : (wT a : ℤ)^2 + (discriminantSize a : ℤ) = 4*(wN a : ℤ) := by
    exact_mod_cast ht
  have hD := h.2.2.2.2.2
  have hh : f.B^2 + (wN a : ℤ)*4 = (wT a : ℤ)^2 + ((f.A : ℤ)*(f.C : ℤ))*4 := by
    linear_combination hD-ht'
  have hm := congrArg (fun z : ℤ => z%4) hh
  simp only [Int.add_mul_emod_self_right, Int.sq_emod_four] at hm
  have hr : (f.B+(wT a : ℤ))%2 = 0 := by omega
  unfold shiftWord
  omega

/-- The literal integer root test for the HNF residue evaluation. -/
theorem form_root_identity (a : Nat) (f : Form) (h : Reduced (discriminantSize a) f) :
    let k := shiftWord (wT a) f
    k^2-(wT a : ℤ)*k+(wN a : ℤ) = (f.A : ℤ)*f.C := by
  let k := shiftWord (wT a) f
  change k^2-(wT a : ℤ)*k+(wN a : ℤ) = _
  have hk := shiftWord_exact a f h
  change 2*k = f.B+(wT a : ℤ) at hk
  have hk' : (2*k-(wT a : ℤ))^2 = f.B^2 := by
    rw [hk, add_sub_cancel_right]
  have ht := parity_parameters a
  have ht' : (wT a : ℤ)^2+(discriminantSize a : ℤ) = 4*(wN a : ℤ) := by
    exact_mod_cast ht
  nlinarith [h.2.2.2.2.2,hk',ht']

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

/-- Reduce actual CM integers at the root k modulo A. Unlike a selected
prime site, A can be composite. No inversion or primality test is used. -/
noncomputable def formReduction (f : Form) (h : Reduced (discriminantSize a) f) :
    𝓞 (RawCM a) →+* ZMod f.A :=
  let u := (shiftWord (wT a) f : ZMod f.A)
  let hu : (poly f.A (wT a) (wN a)).IsRoot u := by
    have hh := congrArg (fun z : ℤ => (z : ZMod f.A)) (form_root_identity a f h)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] at hh
    simp only [IsRoot, poly, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    change u^2 + (-(wT a : ZMod f.A)*u + (wN a : ZMod f.A)) = 0
    linear_combination hh
  (Site.atRoot u hu).comp (specializeCM a ha f.A)

theorem formReduction_decode (f : Form) (h : Reduced (discriminantSize a) f) (w : IntPair) :
    formReduction ha f h (decode a ha w) =
      (w.1 : ZMod f.A) + (w.2 : ZMod f.A)*(shiftWord (wT a) f : ZMod f.A) := by
  simp only [formReduction, RingHom.comp_apply, decode, specializeCM,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hroot :
      specialize f.A (wT a) (wN a) (AdjoinRoot.root (intPoly (wT a) (wN a))) =
        AdjoinRoot.root (poly f.A (wT a) (wN a)) := AdjoinRoot.lift_root _
  simp only [intImage, map_add, map_mul, map_intCast, hroot,
    Site.atRoot, AdjoinRoot.lift_root]

private theorem decoded_lattice (f : Form) (m n : Int) :
    decode a ha ((f.A : Int)*m-shiftWord (wT a) f*n,n) =
      (m : 𝓞 (RawCM a))*decode a ha (formWords (wT a) f).1 +
        (n : 𝓞 (RawCM a))*decode a ha (formWords (wT a) f).2 := by
  rw [← decode_scale, ← decode_scale, ← decode_add]
  congr 1
  apply Prod.ext
  · simp [formWords, addWord, scaleWord]
    ring
  · simp [formWords, addWord, scaleWord]

/-- The two-word lattice is its own actual ideal: it is exactly the kernel
of the literal evaluation at k. This eliminates an ideal-stability premise
for the initial bases sent to the multiplication verifier. -/
theorem formIdeal_eq_kernel (f : Form) (h : Reduced (discriminantSize a) f) :
    genIdeal ha (words (formWords (wT a) f)) = RingHom.ker (formReduction ha f h) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [formReduction_decode]
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp [formWords]
    · simp [formWords]
  · intro z hz
    obtain ⟨w,rfl⟩ := decode_surj a ha z
    have hzero := RingHom.mem_ker.mp hz
    rw [formReduction_decode] at hzero
    have hdiv : (f.A : ℤ) ∣ w.1+w.2*shiftWord (wT a) f := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hzero)
    obtain ⟨m,hm⟩ := hdiv
    have he : w = ((f.A : ℤ)*m-shiftWord (wT a) f*w.2,w.2) := by
      apply Prod.ext
      · rw [mul_comm (shiftWord (wT a) f) w.2]
        omega
      · rfl
    rw [he, decoded_lattice ha]
    let I := genIdeal ha (words (formWords (wT a) f))
    have hi : decode a ha (formWords (wT a) f).1 ∈ I :=
      Ideal.subset_span ⟨_,by simp [words],rfl⟩
    have hj : decode a ha (formWords (wT a) f).2 ∈ I :=
      Ideal.subset_span ⟨_,by simp [words],rfl⟩
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hj)

theorem formIdeal_membership (f : Form) (h : Reduced (discriminantSize a) f) (w : IntPair) :
    decode a ha w ∈ genIdeal ha (words (formWords (wT a) f)) ↔
      (f.A : Int) ∣ w.1+w.2*shiftWord (wT a) f := by
  rw [formIdeal_eq_kernel ha f h, RingHom.mem_ker, formReduction_decode]
  simpa only [Int.cast_add, Int.cast_mul] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (w.1+w.2*shiftWord (wT a) f) f.A)

/-- Both coefficients in the literal lattice basis are unique. -/
theorem formLattice_injective (f : Form) (hA : 0 < f.A) :
    Function.Injective (fun mn : IntPair =>
      decode a ha ((f.A : ℤ)*mn.1-shiftWord (wT a) f*mn.2,mn.2)) := by
  intro x y he
  have hh := congrArg (fun z : 𝓞 (RawCM a) => encode a z) he
  simp only [encode_decode] at hh
  have h2 := congrArg Prod.snd hh
  have h1 := congrArg Prod.fst hh
  change x.2 = y.2 at h2
  change (f.A : ℤ)*x.1-shiftWord (wT a) f*x.2 =
    (f.A : ℤ)*y.1-shiftWord (wT a) f*y.2 at h1
  rw [h2, sub_left_inj] at h1
  have hA' : (f.A : ℤ) ≠ 0 := by exact_mod_cast hA.ne'
  exact Prod.ext (mul_left_cancel₀ hA' h1) h2

theorem formIdeal_lattice (f : Form) (h : Reduced (discriminantSize a) f)
    (z : 𝓞 (RawCM a)) :
    z ∈ genIdeal ha (words (formWords (wT a) f)) ↔ ∃! mn : IntPair,
      decode a ha ((f.A : ℤ)*mn.1-shiftWord (wT a) f*mn.2,mn.2) = z := by
  obtain ⟨w,rfl⟩ := decode_surj a ha z
  rw [formIdeal_membership ha f h]
  constructor
  · rintro ⟨m,hm⟩
    have he : ((f.A : ℤ)*m-shiftWord (wT a) f*w.2,w.2) = w := by
      apply Prod.ext
      · rw [mul_comm (shiftWord (wT a) f) w.2]
        omega
      · rfl
    have hd := congrArg (decode a ha) he
    exact ⟨(m,w.2),hd,fun mn hm => formLattice_injective ha f h.1 (hm.trans hd.symm)⟩
  · rintro ⟨⟨m,n⟩,he,_⟩
    have hh := congrArg (fun z : 𝓞 (RawCM a) => encode a z) he
    simp only [encode_decode] at hh
    rw [← hh]
    exact ⟨m,by ring⟩

noncomputable def formResidueEquiv (f : Form) (h : Reduced (discriminantSize a) f) :
    (𝓞 (RawCM a) ⧸ genIdeal ha (words (formWords (wT a) f))) ≃+* ZMod f.A :=
  (Ideal.quotEquivOfEq (formIdeal_eq_kernel ha f h)).trans
    (RingHom.quotientKerEquivOfSurjective (f := formReduction ha f h) (by
      intro x
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨(z : 𝓞 (RawCM a)),map_intCast _ _⟩))

/-- The norm is the exact finite index in the full CM integer ring. -/
theorem formIdeal_norm (f : Form) (h : Reduced (discriminantSize a) f) :
    Nat.card (𝓞 (RawCM a) ⧸ genIdeal ha (words (formWords (wT a) f))) = f.A := by
  let _ : NeZero f.A := ⟨h.1.ne'⟩
  rw [Nat.card_congr (formResidueEquiv ha f h).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem formIdeal_absNorm (f : Form) (h : Reduced (discriminantSize a) f) :
    Ideal.absNorm (genIdeal ha (words (formWords (wT a) f))) = f.A := by
  let _ : Infinite (𝓞 (RawCM a)) := Infinite.of_injective
    (fun n : Nat => (n : 𝓞 (RawCM a))) Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard, formIdeal_norm ha f h]

theorem formIdeal_ne_bot (f : Form) (h : Reduced (discriminantSize a) f) :
    genIdeal ha (words (formWords (wT a) f)) ≠ ⊥ := by
  intro he
  have hh := formIdeal_absNorm ha f h
  rw [he, Ideal.absNorm_bot] at hh
  exact h.1.ne' hh.symm

/-- Reflection of the oriented middle coefficient. At ties this need not
satisfy the fixed canonical sign convention, so no such claim is made. -/
def reflected (f : Form) : Form := ⟨f.A,-f.B,f.C⟩

omit [Fact a.Prime] in
theorem shift_reflected (f : Form) (h : Reduced (discriminantSize a) f) :
    shiftWord (wT a) (reflected f) = (wT a : ℤ)-shiftWord (wT a) f := by
  have hh := shiftWord_exact a f h
  change (-f.B+(wT a : ℤ))/2 = (wT a : ℤ)-shiftWord (wT a) f
  omega

noncomputable def conjIntegers (a : Nat) [Fact a.Prime] :
    𝓞 (RawCM a) ≃+* 𝓞 (RawCM a) :=
  intClosureCongr (QuadraticAlgebra.starAlgEquiv (R := ℚ)
    (a := -(a : ℚ)) (b := 0)).toRingEquiv.toIntAlgEquiv

theorem conjIntegers_decode (w : IntPair) :
    conjIntegers a (decode a ha w) = decode a ha (ConductorFixedAssembly.conjugateWord (wT a) w) := by
  apply NumberField.RingOfIntegers.coe_injective
  change star (decode a ha w : RawCM a) = (decode a ha _ : RawCM a)
  exact (decode_conjugate a ha w).symm

private theorem genIdeal_pair (x : Two) :
    genIdeal ha (words x) = Ideal.span {decode a ha x.1,decode a ha x.2} := by
  unfold genIdeal
  congr 1
  ext z
  simp [genSet, words, eq_comm]

/-- Reflection gives the actual conjugate ideal, including the half-integral
basis convention. This is the conjugate sent into the affine verifier. -/
theorem formIdeal_conjugate (f : Form) (h : Reduced (discriminantSize a) f) :
    (genIdeal ha (words (formWords (wT a) f))).map (conjIntegers a).toRingHom =
      genIdeal ha (words (formWords (wT a) (reflected f))) := by
  have h1 : ConductorFixedAssembly.conjugateWord (wT a) (formWords (wT a) f).1 =
      (formWords (wT a) (reflected f)).1 := by
    simp [ConductorFixedAssembly.conjugateWord, formWords, reflected]
  have h2 : ConductorFixedAssembly.conjugateWord (wT a) (formWords (wT a) f).2 =
      scaleWord (-1) (formWords (wT a) (reflected f)).2 := by
    apply Prod.ext
    · simp [ConductorFixedAssembly.conjugateWord, formWords, scaleWord, shift_reflected f h]
      ring
    · rfl
  rw [genIdeal_pair ha, genIdeal_pair ha, Ideal.map_span, Set.image_pair]
  simp only [RingEquiv.coe_toRingHom, conjIntegers_decode ha, h1, h2, decode_scale,
    Int.cast_neg, Int.cast_one, neg_one_mul, Ideal.span_pair_neg]

/-- One complete authenticating entry point: success fixes the exact two
literal words and the actual ideal norm, derived from the form check. -/
theorem authenticate_norm (f : Form) (b : Two) (h : authenticate a f = some b) :
    Nat.card (𝓞 (RawCM a) ⧸ genIdeal ha (words b)) = f.A ∧ 3*f.A*f.A ≤ discriminantSize a := by
  obtain ⟨hr,rfl⟩ := (authenticate_iff a f b).mp h
  exact ⟨formIdeal_norm ha f hr,reduced_norm_bound _ _ hr⟩

/-- The caller supplies the original reduced form, not a purported
conjugate basis. The verifier constructs that basis and supplies it to the
nonduplicating binary affine replay. -/
def verifyAffineReduced (a : Nat) (P : Two) (f : Form) (r : Nat)
    (rs : List ConductorIdealPower.Receipt) (alpha : IntPair)
    (xy yx : List (List Int)) : Bool :=
  if (authenticate a f).isSome then
    ConductorIdealPower.verifyAffineBinary (wT a) (wN a) P
      (formWords (wT a) (reflected f)) r rs alpha xy yx
  else false

theorem verifyAffineReduced_sound (P : Two) (f : Form) (r : Nat)
    (rs : List ConductorIdealPower.Receipt) (alpha : IntPair) (xy yx : List (List Int))
    (h : verifyAffineReduced a P f r rs alpha xy yx = true) :
    Reduced (discriminantSize a) f ∧
      Ideal.span {decode a ha alpha} = genIdeal ha (words P) *
        ((genIdeal ha (words (formWords (wT a) f))).map (conjIntegers a).toRingHom)^r ∧
      rs.length ≤ 2*r.log2+1 := by
  cases h0 : authenticate a f with
  | none => simp [verifyAffineReduced,h0] at h
  | some b =>
    have hr := ((authenticate_iff a f b).mp h0).1
    have hh : ConductorIdealPower.verifyAffineBinary (wT a) (wN a) P
        (formWords (wT a) (reflected f)) r rs alpha xy yx = true := by
      simpa [verifyAffineReduced,h0] using h
    obtain ⟨he,hc⟩ := ConductorIdealPower.verifyAffineBinary_sound ha _ _ _ _ _ _ _ hh
    exact ⟨hr,by rwa [formIdeal_conjugate ha f hr],hc⟩

example : authenticate 23 ⟨2,1,3⟩ = some ((2,0),(-1,1)) := by decide
example : authenticate 23 ⟨2,-1,3⟩ = some ((2,0),(0,1)) := by decide
example : authenticate 5 ⟨2,2,3⟩ = some ((2,0),(-1,1)) := by decide
example : authenticate 5 ⟨2,-2,3⟩ = none := by decide
example : authenticate 23 ⟨2,1,4⟩ = none := by decide

end PrimeFieldFactorization.ConductorReducedForm
