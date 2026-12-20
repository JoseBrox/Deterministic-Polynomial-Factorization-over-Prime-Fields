import FactorizationAlgebra.ConductorAlphaProducer

namespace PrimeFieldFactorization.ConductorAdmissibleClass
open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce ConductorClassEquiv ConductorClassMultiply ConductorInputSite
  ConductorAlphaProducer ConductorFixedAssembly QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

private abbrev forms (a : Nat) := ConductorReducedEnum.enumerate (discriminantSize a)
private abbrev Ix (a : Nat) := Fin (forms a).length

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

private theorem decode_const (n : Int) : decode a ha (n,0) = (n : 𝓞 (RawCM a)) := by
  simp [decode,intImage]

private theorem formIdeal_pair (f : Form) :
    formIdeal ha f = Ideal.span {(f.A : 𝓞 (RawCM a)),
        decode a ha (-shiftWord (wT a) f,1)} := by
  unfold formIdeal genIdeal
  congr 1
  ext z
  simp [genSet,words,formWords,decode_const,eq_comm]

/-- The neutral class is genuinely available in the canonical list,
with the correct boundary sign in both integral bases. -/
def unitForm (a : Nat) : Form := ⟨1,wT a,wN a⟩

omit [Fact a.Prime] in
theorem unitForm_reduced (ha0 : 3 < a) : Reduced (discriminantSize a) (unitForm a) := by
  obtain ⟨ht,hn⟩ : wT a ≤ 1 ∧ 1 ≤ wN a := by
    by_cases h : a%4=3
    · simpa [wT,wN,traceParam,normParam,h] using (show 1 ≤ (a+1)/4 by omega)
    · simpa [wT,wN,traceParam,normParam,h] using (show 1 ≤ a by omega)
  have hh : (wT a : Int)^2+(discriminantSize a : Int)=4*(wN a : Int) := by
    exact_mod_cast parity_parameters a
  exact ⟨by change 0 < 1; decide,by simpa [unitForm] using ht,hn,
    fun _ => Int.natCast_nonneg _,by simp [unitForm],by simpa [unitForm] using hh⟩

theorem unitForm_class : formClass ha (unitForm a) (unitForm_reduced ha).1 = 1 := by
  unfold formClass
  have hI : formIdeal ha (unitForm a) = 1 := by
    rw [formIdeal_pair ha,Ideal.one_eq_top,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp [unitForm])
  have hn : formIdeal ha (unitForm a) ∈ (Ideal (𝓞 (RawCM a)))⁰ := by
    rw [hI]
    exact one_mem _
  have he : (⟨formIdeal ha (unitForm a),hn⟩ : (Ideal (𝓞 (RawCM a)))⁰) = 1 := Subtype.ext hI
  change ClassGroup.mk0 ⟨formIdeal ha (unitForm a),hn⟩ = _
  rw [he,map_one]

/-- Canonical lookup used by the zero-exponent branch of the powering routine. -/
def unitIndex (a : Nat) : Option Nat := (forms a).findIdx? (equalForm (unitForm a))

theorem unitIndex_sound :
    ∃ i : Ix a, unitIndex a = some i.val ∧ classAt ha i = 1 := by
  have hm : unitForm a ∈ forms a := (ConductorReducedEnum.mem_enumerate _ _).mpr (unitForm_reduced ha)
  have he : ∃ f, f ∈ forms a ∧ equalForm (unitForm a) f :=
    ⟨unitForm a,hm,(equalForm_correct _ _).mpr rfl⟩
  have hk := List.findIdx?_eq_some_of_exists he
  obtain ⟨hib,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  let i : Ix a := ⟨(forms a).findIdx (equalForm (unitForm a)),hib⟩
  have hi : unitForm a = (forms a).get i := (equalForm_correct _ _).mp hit
  refine ⟨i,hk,?_⟩
  have hc : classAt ha i = formClass ha (unitForm a) (unitForm_reduced ha).1 := by
    unfold classAt formClass
    apply congrArg ClassGroup.mk0
    exact Subtype.ext (congrArg (formIdeal ha) hi.symm)
  exact hc.trans (unitForm_class ha)

/-- Apply canonical multiplication along one shared binary power chain. -/
def powerIndex (a i : Nat) : Nat → Option Nat :=
  Nat.binaryRecFromOne (unitIndex a) (some i) (fun bit _ _ z => do
    let j ← z
    let k ← multiplyIndex a j j
    if bit then multiplyIndex a k i else some k)

theorem powerIndex_sound (i : Ix a) (r : Nat) :
    ∃ k : Ix a, powerIndex a i.val r = some k.val ∧ classAt ha k = classAt ha i ^ r := by
  induction r using Nat.binaryRecFromOne with
  | zero =>
    obtain ⟨k,hk,hv⟩ := unitIndex_sound ha
    exact ⟨k,by simpa only [powerIndex,Nat.binaryRecFromOne_zero] using hk,by simpa using hv⟩
  | one => exact ⟨i,by simp [powerIndex],by simp⟩
  | bit bit r hr ih =>
    obtain ⟨j,hj,hclass⟩ := ih
    obtain ⟨k,hk,hkclass⟩ := multiplyIndex_sound ha j j
    rw [powerIndex,Nat.binaryRecFromOne_eq _ _ hr]
    change ∃ k : Ix a,
      ((powerIndex a i.val r).bind fun j => (multiplyIndex a j j).bind fun k =>
          if bit then multiplyIndex a k i.val else some k) = some k.val ∧ _
    rw [hj,Option.bind_some,hk,Option.bind_some]
    cases bit
    · refine ⟨k,rfl,?_⟩
      rw [hkclass,hclass,Nat.bit_false_apply,two_mul,pow_add]
    · obtain ⟨l,hl,hlclass⟩ := multiplyIndex_sound ha k i
      refine ⟨l,hl,?_⟩
      rw [hlclass,hkclass,hclass,Nat.bit_true_apply,pow_succ,two_mul,pow_add]

/-- Search the actual finite class arithmetic, not polynomial residue witnesses. -/
def findRootIndex (a j r : Nat) : Option Nat :=
  (List.range (forms a).length).find? fun i => powerIndex a i r == some j

theorem findRootIndex_sound (j : Ix a) (r i : Nat)
    (h : findRootIndex a j.val r = some i) :
    ∃ hi : i < (forms a).length, classAt ha (⟨i,hi⟩ : Ix a)^r = classAt ha j := by
  have hi : i < (forms a).length := List.mem_range.mp (List.mem_of_find?_eq_some h)
  let k : Ix a := ⟨i,hi⟩
  obtain ⟨w,hw,hclass⟩ := powerIndex_sound ha k r
  have hfound : powerIndex a i r = some j.val := by
    have hb := List.find?_some (p := fun i : Nat => powerIndex a i r == some j.val) h
    exact beq_iff_eq.mp hb
  rw [hw] at hfound
  have he : w = j := Fin.ext (Option.some.inj hfound)
  exact ⟨hi,hclass.symm.trans (congrArg (classAt ha) he)⟩

theorem findRootIndex_isSome_iff (j : Ix a) (r : Nat) :
    (findRootIndex a j.val r).isSome = true ↔
      ∃ c : ClassGroup (𝓞 (RawCM a)), c^r = classAt ha j := by
  constructor
  · cases h : findRootIndex a j.val r with
    | none => simp
    | some i =>
      intro _
      obtain ⟨hi,hp⟩ := findRootIndex_sound ha j r i h
      exact ⟨classAt ha ⟨i,hi⟩,hp⟩
  · rintro ⟨c,hc⟩
    obtain ⟨i,hi⟩ := (classAt_bijective ha).2 c
    obtain ⟨w,hw,hpow⟩ := powerIndex_sound ha i r
    have hW : w = j := (classAt_bijective ha).1 (by rwa [hpow,hi])
    have hg : (powerIndex a i.val r == some j.val) = true := by simp [hw,hW]
    cases h : findRootIndex a j.val r with
    | none => exact ((List.find?_eq_none.mp h _ (List.mem_range.mpr i.isLt)) hg).elim
    | some _ => rfl

private theorem gcd_mem (I : Ideal (𝓞 (RawCM a))) (x y : Nat)
    (hx : (x : 𝓞 (RawCM a)) ∈ I) (hy : (y : 𝓞 (RawCM a)) ∈ I) :
    ((Nat.gcd x y : Nat) : 𝓞 (RawCM a)) ∈ I := by
  have h := congrArg (fun z : Int => (z : 𝓞 (RawCM a))) (Nat.gcd_eq_gcd_ab x y)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul] at h
  rw [h]
  exact I.add_mem (Ideal.mul_mem_right _ I hx) (Ideal.mul_mem_right _ I hy)

/-- The literal oriented ideal and its literal conjugate multiply to
(A), not just an unidentified principal ideal. The primitive content
forces the remaining ideal generated by A,C,ω−k,ω−(T−k) to be the unit ideal. -/
theorem ideal_mul_conjugate (f : Form) (hf : Reduced (discriminantSize a) f) :
    formIdeal ha f * (formIdeal ha f).map (conjIntegers a).toRingHom =
      Ideal.span {(f.A : 𝓞 (RawCM a))} := by
  let R := 𝓞 (RawCM a)
  let A : R := f.A
  let C : R := f.C
  let k := shiftWord (wT a) f
  let t : Int := wT a
  let x := decode a ha (-k,1)
  let y := decode a ha (-(t-k),1)
  let J : Ideal R := Ideal.span {A,C,x,y}
  have hx : formIdeal ha f = Ideal.span {A,x} := formIdeal_pair ha f
  have hy : (formIdeal ha f).map (conjIntegers a).toRingHom = Ideal.span {A,y} := by
    change (genIdeal ha (words (formWords (wT a) f))).map _ = _
    rw [formIdeal_conjugate ha f hf]
    change formIdeal ha (reflected f) = _
    rw [formIdeal_pair ha (reflected f),shift_reflected f hf]
    rfl
  have hxy : x*y = -(A*C) := by
    change decode a ha (-k,1)*decode a ha (-(t-k),1)=_
    rw [← decode_mul]
    have hn := form_root_identity a f hf
    change k^2-t*k+(wN a : Int)=(f.A : Int)*f.C at hn
    have hg : mulWord (wT a) (wN a) (-k,1) (-(t-k),1) = (-(f.A : Int)*f.C,0) := by
      apply Prod.ext
      · change (-k)*(-(t-k))-(wN a : Int)*1*1=-(f.A : Int)*f.C
        nlinarith
      · change (-k)*1+1*(-(t-k))+t*1*1=0
        ring
    rw [hg,decode_const ha]
    push_cast
    ring
  have hB : y = x + (f.B : R) := by
    change decode a ha (-(t-k),1) = decode a ha (-k,1) + (f.B : R)
    rw [← decode_const ha f.B, ← decode_add]
    have hk := shiftWord_exact a f hf
    change 2*k = f.B+t at hk
    congr 1
    apply Prod.ext
    · change -(t-k)= -k+f.B
      omega
    · rfl
  have hAJ : A ∈ J := Ideal.subset_span (by simp)
  have hCJ : C ∈ J := Ideal.subset_span (by simp)
  have hxJ : x ∈ J := Ideal.subset_span (by simp)
  have hyJ : y ∈ J := Ideal.subset_span (by simp)
  have hBJ : (f.B : R) ∈ J := by
    have h := J.sub_mem hyJ hxJ
    rwa [hB,add_sub_cancel_left] at h
  have habs : (f.B.natAbs : R) ∈ J := by
    rw [← show ((f.B.natAbs : Int) : R) = (f.B.natAbs : R) by exact Int.cast_natCast _]
    rcases Int.natAbs_eq f.B with h | h
    · rwa [← h]
    · rw [← neg_eq_iff_eq_neg.mpr h,Int.cast_neg]
      exact J.neg_mem hBJ
  have hJ : J = 1 := by
    rw [Ideal.one_eq_top,Ideal.eq_top_iff_one]
    have hm := gcd_mem J _ _ hAJ (gcd_mem J _ _ habs hCJ)
    rwa [hf.2.2.2.2.1,Nat.cast_one] at hm
  calc
    _ = Ideal.span {A} * J := by
      rw [hy,hx]
      unfold J
      simp only [Ideal.span_insert,Ideal.mul_sup,Ideal.sup_mul,
        Ideal.span_singleton_mul_span_singleton,hxy,Ideal.span_singleton_neg]
      rw [mul_comm x A]
      rw [sup_assoc (Ideal.span {A*A}) (Ideal.span {A*x}),
        sup_comm (Ideal.span {A*y}) (Ideal.span {A*C}),
        sup_left_comm (Ideal.span {A*x}) (Ideal.span {A*C})]
    _ = Ideal.span {A} := by rw [hJ,mul_one]

private theorem form_nz (f : Form) (hf : Reduced (discriminantSize a) f) :
    formIdeal ha f ∈ (Ideal (𝓞 (RawCM a)))⁰ :=
  mem_nonZeroDivisors_iff_ne_zero.mpr (formIdeal_ne_bot ha f hf)

private theorem conj_nz (f : Form) (hf : Reduced (discriminantSize a) f) :
    (formIdeal ha f).map (conjIntegers a).toRingHom ∈ (Ideal (𝓞 (RawCM a)))⁰ := by
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  change (formIdeal ha f).map (conjIntegers a).toRingHom ≠ ⊥
  rw [ne_eq,Ideal.map_eq_bot_iff_of_injective (conjIntegers a).injective]
  exact formIdeal_ne_bot ha f hf

theorem conjugate_class (f : Form) (hf : Reduced (discriminantSize a) f) :
    ClassGroup.mk0 ⟨(formIdeal ha f).map (conjIntegers a).toRingHom,conj_nz ha f hf⟩ =
      (formClass ha f hf.1)⁻¹ := by
  let x : (Ideal (𝓞 (RawCM a)))⁰ := ⟨formIdeal ha f,form_nz ha f hf⟩
  let y : (Ideal (𝓞 (RawCM a)))⁰ := ⟨(formIdeal ha f).map (conjIntegers a).toRingHom,conj_nz ha f hf⟩
  change ClassGroup.mk0 y = (ClassGroup.mk0 x)⁻¹
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm,← map_mul]
  apply (ClassGroup.mk0_eq_one_iff (x*y).property).mpr
  change (formIdeal ha f * (formIdeal ha f).map (conjIntegers a).toRingHom).IsPrincipal
  rw [ideal_mul_conjugate ha f hf]
  infer_instance


/-- The selected class must have r-th power equal to the class of this
exact oriented ideal. `p` and the root `u` are carried unchanged. -/
def chooseA (a p u r : Nat) : Option Form := do
  let j ← siteIndex a p u
  let i ← findRootIndex a j r
  (forms a)[i]?

theorem chooseA_sound {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (f : Form) (h : chooseA a p u r = some f) :
    ∃ (hf : Reduced (discriminantSize a) f)
      (hp : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰),
      (formClass ha f hf.1)^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hp⟩ := by
  obtain ⟨j,hp,hj,hclass⟩ := siteIndex_sound ha hs
  unfold chooseA at h
  simp only [hj, bind,Option.bind] at h
  cases hR : findRootIndex a j.val r with
  | none => simp [hR] at h
  | some i =>
    obtain ⟨hi,hpow⟩ := findRootIndex_sound ha j r i hR
    let k : Ix a := ⟨i,hi⟩
    have hg : (forms a)[i]? = some ((forms a).get k) := List.getElem?_eq_getElem hi
    have he : (forms a).get k = f := by simpa [hR,hg] using h
    have hred : Reduced (discriminantSize a) ((forms a).get k) :=
      (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
    have hred' : Reduced (discriminantSize a) f := he ▸ hred
    have hc : classAt ha k = formClass ha f hred'.1 := by
      unfold classAt formClass
      apply congrArg ClassGroup.mk0
      exact Subtype.ext (congrArg (formIdeal ha) he)
    exact ⟨hred',hp, (congrArg (fun c => c^r) hc).symm.trans (hpow.trans hclass)⟩

theorem chooseA_isSome_iff {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (hp : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰) :
    (chooseA a p u r).isSome = true ↔
      ∃ c : ClassGroup (𝓞 (RawCM a)),
        c^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hp⟩ := by
  constructor
  · cases h : chooseA a p u r with
    | none => simp
    | some f =>
      intro _
      obtain ⟨hf,_,hF⟩ := chooseA_sound ha hs r f h
      exact ⟨formClass ha f hf.1,hF⟩
  · intro hm
    obtain ⟨j,hp',hj,hclass⟩ := siteIndex_sound ha hs
    have he : (findRootIndex a j.val r).isSome = true :=
      (findRootIndex_isSome_iff ha j r).mpr (by rwa [hclass])
    cases hR : findRootIndex a j.val r with
    | none => simp [hR] at he
    | some i =>
      obtain ⟨hi,_⟩ := findRootIndex_sound ha j r i hR
      simp [chooseA,hj,hR,List.getElem?_eq_getElem hi]

/-- Passing the class test ensures the actual affine defect is
principal, with the original split site ideal still present. -/
theorem affine_principal_of_class {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (f : Form) (hf : Reduced (discriminantSize a) f)
    (hp : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰)
    (hclass : (formClass ha f hf.1)^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hp⟩) :
    ∃ z : 𝓞 (RawCM a), Ideal.span {z} =
      cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r := by
  let P : (Ideal (𝓞 (RawCM a)))⁰ := ⟨cmSiteIdeal ha (orientedSite hs),hp⟩
  let C : (Ideal (𝓞 (RawCM a)))⁰ := ⟨(formIdeal ha f).map (conjIntegers a).toRingHom,conj_nz ha f hf⟩
  have he : ClassGroup.mk0 (P*C^r) = 1 := by
    rw [map_mul,map_pow]
    rw [show ClassGroup.mk0 C = (formClass ha f hf.1)⁻¹ from conjugate_class ha f hf]
    change ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hp⟩ * ((formClass ha f hf.1)⁻¹)^r = 1
    rw [← hclass,inv_pow,mul_inv_cancel]
  let I := cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r
  have hI : I.IsPrincipal := (ClassGroup.mk0_eq_one_iff (P*C^r).property).mp he
  obtain ⟨⟨z,hz⟩⟩ := hI
  exact ⟨z,hz.symm⟩

/-- Produce one actual admissible A and its fixed beta₀ packet, or no
packet when the class equation has no solution. -/
def admissibleBeta (a p u r : Nat) : Option (Form × Fixed) := do
  let f ← chooseA a p u r
  let W ← affineBeta a p u f r
  pure (f,W)

theorem admissibleBeta_isSome_iff {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (hp : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰) :
    (admissibleBeta a p u r).isSome = true ↔
      ∃ c : ClassGroup (𝓞 (RawCM a)),
        c^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hp⟩ := by
  have he := chooseA_isSome_iff ha hs r hp
  cases hA : chooseA a p u r with
  | none => simpa [admissibleBeta,hA] using he
  | some f =>
    obtain ⟨hf,hp',hF⟩ := chooseA_sound ha hs r f hA
    have hB := (affineBeta_isSome_iff ha hs f hf r).mpr (affine_principal_of_class ha hs r f hf hp' hF)
    cases hW : affineBeta a p u f r with
    | none => simp [hW] at hB
    | some W => simpa [admissibleBeta,hA,hW] using he

theorem admissibleBeta_sound {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (f : Form) (W : Fixed) (h : admissibleBeta a p u r = some (f,W)) :
    ∃ (hf : Reduced (discriminantSize a) f)
      (hP : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰),
      (formClass ha f hf.1)^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hP⟩ ∧
        ∃ (w : IntPair) (hw : Ideal.span {decode a ha w} =
          cmSiteIdeal ha (orientedSite hs) *
            ((formIdeal ha f).map (conjIntegers a).toRingHom)^r),
          W = prepare a [affineWord (cmSiteIdeal ha (orientedSite hs))
            ((formIdeal ha f).map (conjIntegers a).toRingHom) r (decode a ha w) hw] := by
  cases hA : chooseA a p u r with
  | none => simp [admissibleBeta,hA] at h
  | some g =>
    cases hB : affineBeta a p u g r with
    | none => simp [admissibleBeta,hA,hB] at h
    | some V =>
      obtain ⟨rfl,rfl⟩ : g = f ∧ V = W := by simpa [admissibleBeta,hA,hB] using h
      obtain ⟨hf,hP,hF⟩ := chooseA_sound ha hs r g hA
      obtain ⟨_,w,hw,hW⟩ := affineBeta_sound ha g r V hB
      exact ⟨hf,hP,hF,w,hw,hW⟩

end PrimeFieldFactorization.ConductorAdmissibleClass
