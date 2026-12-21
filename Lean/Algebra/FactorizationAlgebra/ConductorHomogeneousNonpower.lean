import FactorizationAlgebra.ConductorAffineRadicand

namespace PrimeFieldFactorization.ConductorHomogeneousNonpower

open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorGaussReduce
  ConductorTorsionBasis ConductorTorsionPackets ConductorClassEquiv ConductorAdmissibleClass
  ConductorAdaptiveCalibration ConductorCalibrationDimension ConductorCalibrationWitness
  ConductorAffineRadicand
open SharedCMWitness (discriminantSize)
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors BigOperators

noncomputable section

variable {a : Nat} [Fact a.Prime]

/-- Class evaluation uses the exact ordered pairing of the decoded
basis indices with the controller's reduced coordinates. -/
def classProduct (ha : 3 < a) (bs : List (Index a)) (v : Vector) :
    ClassGroup (𝓞 (RawCM a)) :=
  (List.zipWith (fun i (j : Nat) => classAt ha i ^ j) bs v).prod

private theorem classProduct_snoc (ha : 3 < a) (bs : List (Index a)) (v : Vector)
    (hl : bs.length = v.length) (g : Index a) (n : Nat) :
    classProduct ha (bs ++ [g]) (v ++ [n]) = classProduct ha bs v * classAt ha g ^ n := by
  simp only [classProduct,List.zipWith_append hl,List.zipWith_cons_cons,List.zipWith_nil_left,
    List.prod_append,List.prod_cons,List.prod_nil,mul_one]

private theorem classProduct_zero (ha : 3 < a) (bs : List (Index a)) :
    classProduct ha bs (zeroVector bs.length) = 1 := by
  induction bs with
  | nil => rfl
  | cons g bs ih =>
    change classAt ha g^0 * classProduct ha bs (zeroVector bs.length) = 1
    rw [pow_zero,one_mul,ih]

private theorem products_covered (ha : 3 < a) (r : Nat) (u : Index a)
    (hu : classAt ha u = 1) (bs : List (Index a)) :
    ∀ i ∈ products a r u bs, ∃ v ∈ grid r bs.length, classProduct ha bs v = classAt ha i := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro i hi
    have e : i = u := by simpa [products] using hi
    subst i
    exact ⟨[],by simp [grid],by simpa [classProduct] using hu.symm⟩
  | append_singleton bs g ih =>
    intro i hi
    have hP : products a r u (bs ++ [g]) = expand a r g (products a r u bs) := by
      simp only [products,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hP,expand,List.mem_flatMap] at hi
    obtain ⟨n,_,hn⟩ := hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
    obtain ⟨v,hv,hClass⟩ := ih j hj
    obtain ⟨hl,hB⟩ := (mem_grid r bs.length v).mp hv
    refine ⟨v ++ [n.val], (mem_grid r (bs ++ [g]).length _).mpr ⟨by simp [hl],?_⟩,?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with h | h
      · exact hB k h
      · exact (List.mem_singleton.mp h).symm ▸ n.isLt
    · rw [classProduct_snoc ha bs v hl.symm,mulAt_class ha,
        powAt_class ha,hClass]

/-- No radix convention is assumed: every row of the old product table
is hit by a grid vector, and both finite sets have cardinal r^length.
Hence evaluation on the actual reduced grid has trivial collisions. -/
theorem products_grid_injective (ha : 3 < a) (r : Nat) (u : Index a)
    (hu : classAt ha u = 1) (bs : List (Index a)) (hN : (products a r u bs).Nodup)
    {v w : Vector} (hv : v ∈ grid r bs.length) (hw : w ∈ grid r bs.length)
    (h : classProduct ha bs v = classProduct ha bs w) : v = w := by
  classical
  let X := (grid r bs.length).toFinset
  let Y := (products a r u bs).toFinset.image (classAt ha)
  have hX : X.card = r^bs.length := by
    exact (List.toFinset_card_of_nodup (grid_nodup _ _)).trans (grid_length _ _)
  have hY : Y.card = r^bs.length := by
    exact (Finset.card_image_of_injective _ (classAt_bijective ha).1).trans
      ((List.toFinset_card_of_nodup hN).trans (products_length _ _ _ _))
  have hSub : Y ⊆ X.image (classProduct ha bs) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht,ht'⟩ := products_covered ha r u hu bs i (List.mem_toFinset.mp hi)
    exact Finset.mem_image.mpr ⟨t,List.mem_toFinset.mpr ht,ht'⟩
  have hCard : (X.image (classProduct ha bs)).card = X.card := by
    apply Nat.le_antisymm Finset.card_image_le
    exact (hX.trans hY.symm).le.trans (Finset.card_le_card hSub)
  exact (Finset.card_image_iff.mp hCard) (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw) h

private theorem classProduct_torsion (ha : 3 < a) (r : Nat) (bs : List (Index a))
    (hT : ∀ i ∈ bs, classAt ha i ^ r = 1) (v : Vector) :
    classProduct ha bs v ^ r = 1 := by
  induction bs generalizing v with
  | nil => simp [classProduct]
  | cons i bs ih =>
    cases v with
    | nil => simp [classProduct]
    | cons j v =>
      have hI : (classAt ha i ^ j)^r = 1 := by
        have hPow : (classAt ha i ^ j)^r = (classAt ha i ^ r)^j := by
          rw [← pow_mul,← pow_mul,Nat.mul_comm j r]
        rw [hPow,hT i (by simp),one_pow]
      change (classAt ha i ^ j * classProduct ha bs v)^r = 1
      rw [mul_pow,hI,ih (fun t ht => hT t (by simp [ht])) v,one_mul]

private theorem decoded_class (ha : 3 < a) (r : Nat) (e : Entry) (i : Index a)
    (hC : Certified ha r e) (hIndex : e.index = i.val) :
    ∃ hRed : Reduced (discriminantSize a) e.form, formClass ha e.form hRed.1 = classAt ha i := by
  obtain ⟨j,hj,hForm,_,_⟩ := hC
  have eI : j = i := Fin.ext (hj.trans hIndex)
  subst j
  have hRed : Reduced (discriminantSize a) e.form := by
    rw [← hForm]
    exact (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
  refine ⟨hRed,?_⟩
  unfold classAt formClass
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact congrArg (formIdeal ha) hForm.symm

private theorem correction_class (ha : 3 < a) (r : Nat) (es : List Entry)
    (bs : List (Index a)) (v : Vector) (hJ : correctionIdeal ha es v ≠ 0)
    (hMap : es.map Entry.index = bs.map Fin.val)
    (hC : ∀ e ∈ es, Certified ha r e) :
    ClassGroup.mk (RawCM a) (Units.mk0 (correctionIdeal ha es v) hJ) =
      classProduct ha bs v ^ 2 := by
  induction es generalizing bs v with
  | nil =>
    have hNil : bs = [] := by simpa using hMap.symm
    subst bs
    simp [correctionIdeal,classProduct]
  | cons e es ih =>
    cases bs with
    | nil => simp at hMap
    | cons i bs =>
      cases v with
      | nil => simp [correctionIdeal,classProduct]
      | cons j v =>
        simp only [List.map_cons,List.cons.injEq] at hMap
        obtain ⟨hIndex,hTail⟩ := hMap
        let I := formIdeal ha e.form
        obtain ⟨hRed,hDecoded⟩ := decoded_class ha r e i (hC e (by simp)) hIndex
        have hI : I ≠ ⊥ := formIdeal_ne_bot ha e.form hRed
        have hBar : barIdeal I ≠ ⊥ :=
          fun h => hI ((Ideal.map_eq_bot_iff_of_injective (conjIntegers a).injective).mp h)
        let I₁ : (Ideal (𝓞 (RawCM a)))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
        let I₂ : (Ideal (𝓞 (RawCM a)))⁰ := ⟨barIdeal I,mem_nonZeroDivisors_iff_ne_zero.mpr hBar⟩
        have hI₁ : ClassGroup.mk0 I₁ = classAt ha i := hDecoded
        have hI₂ : ClassGroup.mk0 I₂ = (classAt ha i)⁻¹ := by
          have hInv := conjugate_class ha e.form hRed
          rw [← hDecoded]
          exact hInv
        have hJ' : correctionIdeal ha es v ≠ 0 := by
          intro hZero
          apply hJ
          change (((I : FI a) / (barIdeal I : FI a))^j) * correctionIdeal ha es v = 0
          rw [hZero,mul_zero]
        have hUnits : Units.mk0 (correctionIdeal ha (e::es) (j::v)) hJ =
            (FractionalIdeal.mk0 (RawCM a) I₁ / FractionalIdeal.mk0 (RawCM a) I₂)^j *
              Units.mk0 (correctionIdeal ha es v) hJ' := by
          apply Units.ext
          simp only [Units.val_mk0,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,
            FractionalIdeal.coe_mk0,correctionIdeal,List.zipWith_cons_cons,List.prod_cons]
          rfl
        have hClass := ih bs v hJ' hTail (fun t ht => hC t (by simp [ht]))
        rw [hUnits,map_mul,map_pow,map_div,ClassGroup.mk_mk0,ClassGroup.mk_mk0,hI₁,hI₂,hClass]
        change (classAt ha i / (classAt ha i)⁻¹)^j * classProduct ha bs v^2 =
          (classAt ha i ^ j * classProduct ha bs v)^2
        simp only [div_inv_eq_mul,mul_pow,pow_two]
        ac_rfl

private theorem fractional_pow_cancel (r : Nat) (hr : 0 < r)
    (I J : FI a) (hI : I ≠ 0) (hJ : J ≠ 0) (h : I^r = J^r) : I = J := by
  have hc (v : HeightOneSpectrum (𝓞 (RawCM a))) :
      FractionalIdeal.count (RawCM a) v I = FractionalIdeal.count (RawCM a) v J := by
    have hq := congrArg (FractionalIdeal.count (RawCM a) v) h
    rw [FractionalIdeal.count_pow,FractionalIdeal.count_pow] at hq
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hr.ne') hq
  calc
    I = ∏ᶠ v : HeightOneSpectrum (𝓞 (RawCM a)),
        (v.asIdeal : FI a) ^ FractionalIdeal.count (RawCM a) v I :=
      (FractionalIdeal.finprod_heightOneSpectrum_factorization' (RawCM a) hI).symm
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 (RawCM a)),
        (v.asIdeal : FI a) ^ FractionalIdeal.count (RawCM a) v J := by
      apply finprod_congr
      intro v
      rw [hc v]
    _ = J := FractionalIdeal.finprod_heightOneSpectrum_factorization' (RawCM a) hJ

/-- Each actual nonzero reduced coordinate tuple chosen at a reachable
calibration state gives an exact norm-one global ratio which is *not*
an rth power. The argument compares the two fractional ideals'
height-one counts, not a local symbol at a supplied witness prime. -/
theorem reached_nonpower (ha : 3 < a) (d : ConductorScan.Data) [Fact d.r.Prime]
    (hr : 2 < d.r) (es : List Entry) (st : State a) (he : basisPackets a d.r = some (st,es))
    (bound : Nat) (s : CalState) (reach : Reachable a d es bound s) (v : Vector)
    (hv : nextVector es.length s = some v) :
    let β := globalBeta ha (packet es v)
    β * star β = 1 ∧ ∀ γ : RawCM a, β ≠ γ^d.r := by
  let r := d.r
  let β := globalBeta ha (packet es v)
  change β * star β = 1 ∧ ∀ γ : RawCM a, β ≠ γ^r
  have hr0 : 0 < r := by dsimp [r]; omega
  obtain ⟨hV,hNonzero,_⟩ := reachable_packet ha d es st he bound s reach v hv
  obtain ⟨st',u,es',he',hu,hGen,hTable,hN,_,hAlign,hC⟩ := basisPackets_spec ha r
  have e0 := Option.some.inj (he'.symm.trans he)
  have eS : st' = st := congrArg Prod.fst e0
  have eE : es' = es := congrArg Prod.snd e0
  subst st'
  subst es'
  have hLen : es.length = st.basis.length := by simpa using congrArg List.length hAlign
  have hvG : v ∈ grid r st.basis.length := by simpa [hLen,r] using hV
  have hzG : zeroVector st.basis.length ∈ grid r st.basis.length := by
    refine (mem_grid _ _ _).mpr ⟨by simp [zeroVector],?_⟩
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact hr0
  have hCNe : classProduct ha st.basis v ≠ 1 := by
    intro hOne
    have hEq : classProduct ha st.basis v = classProduct ha st.basis (zeroVector st.basis.length) :=
      hOne.trans (classProduct_zero ha st.basis).symm
    have hN' : (products a r u st.basis).Nodup := hTable ▸ hN
    exact hNonzero (by simpa [hLen] using products_grid_injective ha r u hu st.basis hN' hvG hzG hEq)
  have hCT : classProduct ha st.basis v ^ r = 1 := by
    apply classProduct_torsion
    intro i hi
    have hm := mem_generated ha st.basis i hi
    rw [hGen] at hm
    exact hm
  have hSquare : classProduct ha st.basis v ^ 2 ≠ 1 := by
    intro hTwo
    obtain ⟨k,hk⟩ := (Fact.out : Nat.Prime d.r).odd_of_ne_two (by omega)
    have hOdd : r = 2*k+1 := by dsimp [r]; omega
    rw [hOdd,pow_succ,pow_mul,hTwo,one_pow,one_mul] at hCT
    exact hCNe hCT
  let J := correctionIdeal ha es v
  obtain ⟨hβJ,hJ⟩ := actual_correction ha r st es he v
  have hβP : principal β = J^r := hβJ
  have hJ0 : J ≠ 0 := hJ
  have hβPNZ : principal β ≠ 0 := hβP.symm ▸ pow_ne_zero _ hJ0
  have hβNZ : β ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp hβPNZ
  refine ⟨?_,?_⟩
  · rw [show star β = β⁻¹ from beta_star ha (packet es v),mul_inv_cancel₀ hβNZ]
  · intro γ hRoot
    have hPow : (principal γ)^r = J^r := by
      calc
        (principal γ)^r = principal (γ^r) :=
          (map_pow (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) γ r).symm
        _ = principal β := by rw [← hRoot]
        _ = J^r := hβP
    have hγP : principal γ ≠ 0 := by
      intro hz
      rw [hz,zero_pow hr0.ne'] at hPow
      exact pow_ne_zero _ hJ0 hPow.symm
    have hEq := fractional_pow_cancel r hr0 (principal γ) J hγP hJ0 hPow
    have hcOne : ClassGroup.mk (RawCM a) (Units.mk0 J hJ0) = 1 := by
      apply ClassGroup.mk_eq_one_iff.mpr
      refine ⟨⟨γ,?_⟩⟩
      change (J : Submodule (𝓞 (RawCM a)) (RawCM a)) = Submodule.span (𝓞 (RawCM a)) {γ}
      rw [← hEq,FractionalIdeal.coeToSubmodule_spanSingleton]
    have hCJ := correction_class ha r es st.basis v hJ0 hAlign hC
    exact hSquare (hCJ.symm.trans hcOne)

end

end PrimeFieldFactorization.ConductorHomogeneousNonpower
