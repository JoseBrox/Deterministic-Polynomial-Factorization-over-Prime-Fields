import FactorizationAlgebra.ConductorGaussReduce
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Int.Basic

namespace PrimeFieldFactorization.ConductorIdealClass

open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

private theorem decode_const (n : Int) : decode a ha (n,0) = (n : 𝓞 (RawCM a)) := by
  simp [decode,intImage]

private theorem decode_pair (w : IntPair) :
    decode a ha w = cmQuadraticEquiv a ha ⟨w.1,w.2⟩ := by
  change cmOrderEquiv a ha (intImage _ _ w) =
    cmOrderEquiv a ha ((polyEquiv _ _).symm ⟨w.1,w.2⟩)
  apply congrArg (cmOrderEquiv a ha)
  apply (polyEquiv _ _).injective
  rw [AlgEquiv.apply_symm_apply,polyEquiv_intImage]

private def qaImag (T N : Nat) : QA T N →ₗ[ℤ] ℤ where
  toFun := QuadraticAlgebra.im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def imagCoord : 𝓞 (RawCM a) →ₗ[ℤ] ℤ :=
  (qaImag (wT a) (wN a)).comp (cmQuadraticEquiv a ha).symm.toIntAlgEquiv.toLinearMap

theorem imagCoord_decode (w : IntPair) : imagCoord ha (decode a ha w) = w.2 := by
  rw [decode_pair ha]
  change ((cmQuadraticEquiv a ha).symm (cmQuadraticEquiv a ha ⟨w.1,w.2⟩)).im = _
  rw [RingEquiv.symm_apply_apply]

private theorem positive_generator (J : Ideal ℤ) (h : J ≠ ⊥) :
    ∃ n : Nat, 0 < n ∧ Ideal.span {(n : Int)} = J := by
  let z := Submodule.IsPrincipal.generator J
  have hz : z ≠ 0 := fun he => h ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero J).mpr he)
  have hn : 0 < z.natAbs := Nat.pos_of_ne_zero (fun hh => hz (Int.natAbs_eq_zero.mp hh))
  exact ⟨z.natAbs,hn,(Int.span_natAbs z).trans (Ideal.span_singleton_generator J)⟩

/-- Two principal coordinate ideals give an actual triangular lattice.
The second word is a lift of the positive generator of the projection. -/
structure Triangular (I : Ideal (𝓞 (RawCM a))) where
  s : Nat
  t : Nat
  b : Int
  s_pos : 0 < s
  t_pos : 0 < t
  axis : ∀ u : Int, decode a ha (u,0) ∈ I ↔ (s : Int) ∣ u
  row_mem : decode a ha (b,t) ∈ I
  project : ∀ w : IntPair, decode a ha w ∈ I → (t : Int) ∣ w.2

theorem triangular_exists (I : Ideal (𝓞 (RawCM a))) (hI : I ≠ ⊥) :
    Nonempty (Triangular ha I) := by
  obtain ⟨s,hs0,hs⟩ := positive_generator (I.under ℤ) (Ideal.IsIntegral.under_ne_bot ℤ hI)
  have hAxis (u : Int) : decode a ha (u,0) ∈ I ↔ (s : Int) ∣ u := by
    rw [decode_const ha]
    change u ∈ I.under ℤ ↔ _
    rw [← hs, Ideal.mem_span_singleton]
  let J : Ideal ℤ := (I.restrictScalars ℤ).map (imagCoord ha)
  have hz : decode a ha (0,s) ∈ I := by
    have hl := I.mul_mem_left (decode a ha (0,1)) ((hAxis _).mpr dvd_rfl)
    rw [← decode_mul] at hl
    simpa [mulWord] using hl
  have hJ : J ≠ ⊥ := by
    intro he
    have hm : (s : Int) ∈ J := Submodule.mem_map.mpr ⟨decode a ha (0,s),hz,imagCoord_decode ha _⟩
    rw [he,Ideal.mem_bot] at hm
    exact hs0.ne' (by exact_mod_cast hm)
  obtain ⟨t,ht0,ht⟩ := positive_generator J hJ
  have htm : (t : Int) ∈ J := by
    rw [← ht]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨z,hzm,hzt⟩ := Submodule.mem_map.mp htm
  obtain ⟨w,rfl⟩ := decode_surj a ha z
  rw [imagCoord_decode ha] at hzt
  refine ⟨⟨s,t,w.1,hs0,ht0,hAxis,?_,?_⟩⟩
  · have he : ((w.1,(t : Int)) : IntPair) = w := Prod.ext rfl hzt.symm
    rw [he]
    exact hzm
  · intro y hym
    have hm : y.2 ∈ J := Submodule.mem_map.mpr ⟨decode a ha y,hym,imagCoord_decode ha _⟩
    rwa [← ht,Ideal.mem_span_singleton] at hm

private theorem decode_sub_multiple (x y : IntPair) (n : Int) :
    decode a ha (x.1-n*y.1,x.2-n*y.2) =
      decode a ha x-(n : 𝓞 (RawCM a))*decode a ha y := by
  apply eq_sub_of_add_eq
  rw [← decode_scale,← decode_add]
  congr 1
  apply Prod.ext <;> simp [addWord,scaleWord]

/-- Every lattice vector is represented by the two triangular words. -/
theorem triangular_coordinates {I : Ideal (𝓞 (RawCM a))} (H : Triangular ha I)
    (w : IntPair) :
    decode a ha w ∈ I ↔ ∃ m n : Int, w = ((H.s : Int)*m+H.b*n,(H.t : Int)*n) := by
  constructor
  · intro hm
    obtain ⟨n,hn⟩ := H.project w hm
    have he := I.sub_mem hm (I.mul_mem_left (n : 𝓞 (RawCM a)) H.row_mem)
    rw [← decode_sub_multiple ha] at he
    have h0 : w.2-n*(H.t : Int) = 0 := by rw [hn,mul_comm (H.t : Int) n,sub_self]
    rw [h0] at he
    obtain ⟨m,hh⟩ := (H.axis _).mp he
    change w.1-n*H.b = (H.s : Int)*m at hh
    refine ⟨m,n,Prod.ext ?_ hn⟩
    change w.1 = (H.s : Int)*m+H.b*n
    rw [mul_comm H.b n]
    omega
  · rintro ⟨m,n,rfl⟩
    have h1 := I.mul_mem_left (m : 𝓞 (RawCM a)) ((H.axis _).mpr dvd_rfl)
    have h2 := I.mul_mem_left (n : 𝓞 (RawCM a)) H.row_mem
    have hm := I.add_mem h1 h2
    rw [← decode_scale,← decode_scale,← decode_add] at hm
    convert hm using 2
    apply Prod.ext <;> simp [addWord,scaleWord] <;> ring

private theorem genIdeal_two (b : Two) :
    genIdeal ha (words b) = Ideal.span {decode a ha b.1,decode a ha b.2} := by
  unfold genIdeal
  congr 1
  ext z
  simp [genSet,words,eq_comm]

theorem triangular_generates {I : Ideal (𝓞 (RawCM a))} (H : Triangular ha I) :
    I = genIdeal ha (words (((H.s : Int),0),(H.b,H.t))) := by
  let J := genIdeal ha (words (((H.s : Int),0),(H.b,H.t)))
  have hs : decode a ha ((H.s : Int),0) ∈ J := Ideal.subset_span ⟨_,by simp [words],rfl⟩
  have ht : decode a ha (H.b,H.t) ∈ J := Ideal.subset_span ⟨_,by simp [words],rfl⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨w,rfl⟩ := decode_surj a ha z
    obtain ⟨m,n,rfl⟩ := (triangular_coordinates ha H w).mp hz
    have hm := J.add_mem (J.mul_mem_left (m : 𝓞 (RawCM a)) hs)
      (J.mul_mem_left (n : 𝓞 (RawCM a)) ht)
    rw [← decode_scale,← decode_scale,← decode_add] at hm
    convert hm using 2
    apply Prod.ext <;> simp [addWord,scaleWord] <;> ring
  · rw [genIdeal_two ha]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (H.axis _).mpr dvd_rfl
    · exact H.row_mem

/-- Stability under the actual integral generator forces the triangular
content to divide each first coordinate. -/
theorem triangular_scale_dvd {I : Ideal (𝓞 (RawCM a))} (H : Triangular ha I) :
    H.t ∣ H.s ∧ (H.t : Int) ∣ H.b := by
  have h1 := I.mul_mem_left (decode a ha (0,1)) ((H.axis _).mpr dvd_rfl)
  have h2 := I.mul_mem_left (decode a ha (0,1)) H.row_mem
  rw [← decode_mul] at h1 h2
  have hs := H.project _ h1
  have hb := H.project _ h2
  have hS : (H.t : Int) ∣ (H.s : Int) := by simpa [mulWord] using hs
  have hB : (H.t : Int) ∣ H.b+(wT a : Int)*(H.t : Int) := by simpa [mulWord] using hb
  have hd : (H.t : Int) ∣ (wT a : Int)*(H.t : Int) := dvd_mul_left _ _
  exact ⟨Int.natCast_dvd_natCast.mp hS,by simpa using dvd_sub hB hd⟩

/-- The normalized pair has the true root congruence, forced by
multiplication by ω in the original ideal before division by its scale. -/
theorem triangular_root_dvd {I : Ideal (𝓞 (RawCM a))} (H : Triangular ha I)
    (A : Nat) (u : Int) (hs : H.s = H.t*A) (hb : H.b = (H.t : Int)*u) :
    (A : Int) ∣ u^2+(wT a : Int)*u+(wN a : Int) := by
  let W := u^2+(wT a : Int)*u+(wN a : Int)
  have he := I.sub_mem (I.mul_mem_left (decode a ha (0,1)) H.row_mem)
    (I.mul_mem_left ((u+(wT a : Int) : Int) : 𝓞 (RawCM a)) H.row_mem)
  rw [← decode_mul,← decode_sub_multiple ha] at he
  have hw :
      (((mulWord (wT a) (wN a) (0,1) (H.b,H.t)).1-(u+(wT a : Int))*H.b,
        (mulWord (wT a) (wN a) (0,1) (H.b,H.t)).2-(u+(wT a : Int))*(H.t : Int)) : IntPair) =
      (-((H.t : Int)*W),0) := by
    apply Prod.ext <;> simp [mulWord,hb,W] <;> ring
  rw [hw] at he
  obtain ⟨k,hk⟩ := (H.axis _).mp he
  rw [hs,Nat.cast_mul] at hk
  have ht : (H.t : Int) ≠ 0 := by exact_mod_cast H.t_pos.ne'
  refine ⟨-k,mul_left_cancel₀ ht ?_⟩
  linear_combination -hk

/-- Removal of the integral content is literal principal scaling, not a
claim that the two ideals with different indices are equal. -/
theorem triangular_factor {I : Ideal (𝓞 (RawCM a))} (H : Triangular ha I)
    (A : Nat) (u : Int) (hs : H.s = H.t*A) (hb : H.b = (H.t : Int)*u) :
    I = Ideal.span {(H.t : 𝓞 (RawCM a))} * genIdeal ha (words (((A : Int),0),(u,1))) := by
  have hc : ((H.t : Int) : 𝓞 (RawCM a)) = (H.t : 𝓞 (RawCM a)) := Int.cast_natCast _
  have h1 : (H.t : 𝓞 (RawCM a))*decode a ha ((A : Int),0) = decode a ha ((H.s : Int),0) := by
    rw [← hc,← decode_scale]
    congr 1
    simp [scaleWord,hs]
  have h2 : (H.t : 𝓞 (RawCM a))*decode a ha (u,1) = decode a ha (H.b,H.t) := by
    rw [← hc,← decode_scale]
    congr 1
    simp [scaleWord,hb]
  calc
    I = genIdeal ha (words (((H.s : Int),0),(H.b,H.t))) := triangular_generates ha H
    _ = _ := by
      rw [genIdeal_two ha, genIdeal_two ha, Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup]
      simp only [Ideal.span_singleton_mul_span_singleton,h1,h2]

/-- Dividing out a nontrivial common factor would contradict the actual
fundamental discriminant of the CM field. -/
theorem fundamental_content (ha0 : 3 < a) (f : Form)
    (h : f.B^2+(discriminantSize a : Int) = 4*(f.A : Int)*(f.C : Int)) :
    content f = 1 := by
  let n := content f
  have hdA : n ∣ f.A := Nat.gcd_dvd_left _ _
  have hdB : n ∣ f.B.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hdC : n ∣ f.C := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hdB' : (n : Int) ∣ f.B := by
    exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hdB)
  obtain ⟨A,hA⟩ := Int.natCast_dvd_natCast.mpr hdA
  obtain ⟨B,hB⟩ := hdB'
  obtain ⟨C,hC⟩ := Int.natCast_dvd_natCast.mpr hdC
  have hf : Int.IsFundamentalDiscr (-(discriminantSize a : Int)) := by
    rw [← signed_discriminant]
    exact fundamental a ha0
  have he : -(discriminantSize a : Int) =
      (n : Int)^2 * QuadraticAlgebra.discr (-A*C) B := by
    rw [hA,hB,hC] at h
    rw [QuadraticAlgebra.discr_def]
    nlinarith
  exact hf.eq_one_of_eq_sq_mul he (QuadraticAlgebra.discr_emod_four_eq_zero_or_one _ _)

/-- Arithmetic conversion after extraction of the triangular generators.
The principal-axis and projection extraction is existential, not a paid
HNF algorithm on arbitrary abstract ideals. -/
def fromNormalized (T N A : Nat) (u : Int) : Form :=
  ⟨A,-2*u-(T : Int),((u^2+(T : Int)*u+(N : Int))/(A : Int)).toNat⟩

theorem fromNormalized_valid (ha0 : 3 < a) (A : Nat) (hA : 0 < A) (u : Int)
    (hu : (A : Int) ∣ u^2+(wT a : Int)*u+(wN a : Int)) :
    Valid (discriminantSize a) (fromNormalized (wT a) (wN a) A u) := by
  let Q : Int := u^2+(wT a : Int)*u+(wN a : Int)
  let c : Int := Q/(A : Int)
  have hD : 0 < discriminantSize a := by
    rcases SharedCMWitness.discriminantSize_choice a with he | he <;> omega
  have hd : (0 : Int) < discriminantSize a := by exact_mod_cast hD
  have ht : (wT a : Int)^2+(discriminantSize a : Int) = 4*(wN a : Int) := by
    exact_mod_cast parity_parameters a
  have hQ : 4*Q = (-2*u-(wT a : Int))^2+(discriminantSize a : Int) := by
    dsimp [Q]
    linear_combination -ht
  have hQpos : 0 < Q := by nlinarith [sq_nonneg (-2*u-(wT a : Int))]
  have haI : (0 : Int) < A := by exact_mod_cast hA
  have hprod : c*(A : Int) = Q := Int.ediv_mul_cancel hu
  have hc : 0 < c := by
    by_contra! hz
    have hnp := mul_nonpos_of_nonpos_of_nonneg hz haI.le
    omega
  have hcast : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc.le
  let f := fromNormalized (wT a) (wN a) A u
  have hEq : f.B^2+(discriminantSize a : Int) = 4*(f.A : Int)*(f.C : Int) := by
    change (-2*u-(wT a : Int))^2+(discriminantSize a : Int) = 4*(A : Int)*((c.toNat : Nat) : Int)
    rw [hcast,← hQ,← hprod]
    ring
  exact ⟨hA,by change 0<c.toNat; omega,fundamental_content ha0 f hEq,hEq⟩

omit [Fact a.Prime] in
theorem fromNormalized_words (A : Nat) (u : Int) :
    formWords (wT a) (fromNormalized (wT a) (wN a) A u) = (((A : Int),0),(u,1)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change -((-2*u-(wT a : Int)+(wT a : Int))/2) = u
      omega
    · rfl

/-- Every nonzero integral ideal produces a primitive positive form of
the actual signed discriminant, with exactly the same mathematical class. -/
theorem ideal_class_has_form (I : (Ideal (𝓞 (RawCM a)))⁰) :
    ∃ (f : Form) (h : Valid (discriminantSize a) f),
      ClassGroup.mk0 I = formClass ha f h.1 := by
  obtain ⟨H⟩ := triangular_exists ha I (by
    intro hh
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.property) (by simpa using hh))
  obtain ⟨hs,hb⟩ := triangular_scale_dvd ha H
  obtain ⟨A,hA⟩ := hs
  obtain ⟨u,hu⟩ := hb
  have hp : 0 < A := by
    by_contra! h
    have he : A = 0 := by omega
    rw [he,mul_zero] at hA
    exact H.s_pos.ne' hA
  let f := fromNormalized (wT a) (wN a) A u
  have hF : Valid (discriminantSize a) f :=
    fromNormalized_valid ha A hp u (triangular_root_dvd ha H A u hA hu)
  refine ⟨f,hF,?_⟩
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨1,(H.t : 𝓞 (RawCM a)),one_ne_zero,Nat.cast_ne_zero.mpr H.t_pos.ne',?_⟩
  change Ideal.span {1}*(I : Ideal _) = Ideal.span {(H.t : 𝓞 (RawCM a))}*formIdeal ha f
  rw [Ideal.span_singleton_one,← Ideal.one_eq_top,one_mul,formIdeal]
  change _ = _*genIdeal ha (words (formWords (wT a) (fromNormalized (wT a) (wN a) A u)))
  rw [fromNormalized_words]
  exact triangular_factor ha H A u hA hu

/-- The finite computed reduced list covers the actual CM class group.
Distinctness of ideal classes is not assumed or asserted. -/
theorem reduced_list_covers_classes (c : ClassGroup (𝓞 (RawCM a))) :
    ∃ (f : Form) (hA : 0 < f.A),
      f ∈ ConductorReducedEnum.enumerate (discriminantSize a) ∧ formClass ha f hA = c := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective c
  obtain ⟨f,hf,he⟩ := ideal_class_has_form ha I
  obtain ⟨g,_,hA,_,_,hm,he'⟩ := reduce_cm_class ha f hf
  exact ⟨g,hA,hm,he'.symm.trans (he.symm.trans hI)⟩

-- Normalized primitive forms in the two discriminant conventions.
example : let f := fromNormalized 1 6 2 (-1); (f.A,f.B,f.C) = (2,1,3) := by decide
example : let f := fromNormalized 0 5 2 (-1); (f.A,f.B,f.C) = (2,2,3) := by decide

end PrimeFieldFactorization.ConductorIdealClass
