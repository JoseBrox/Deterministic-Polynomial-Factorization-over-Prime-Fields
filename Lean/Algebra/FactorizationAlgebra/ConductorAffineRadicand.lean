import FactorizationAlgebra.ConductorCalibrationWitness
import Mathlib.RingTheory.DedekindDomain.Factorization

namespace PrimeFieldFactorization.ConductorAffineRadicand

open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorGaussReduce
  ConductorResidueIdeal ConductorSplitSite ConductorLocalQuotient ConductorInputSite
  ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer ConductorAdmissibleClass
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations
  ConductorCalibrationDimension ConductorAffineOffsets QuadraticConductorBatch
open ConductorFixedAssembly (Fixed)
open SharedCMWitness (discriminantSize)
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors

noncomputable section

abbrev FI (a : Nat) [Fact a.Prime] := FractionalIdeal (𝓞 (RawCM a))⁰ (RawCM a)

variable {a : Nat} [Fact a.Prime]

def barIdeal (I : Ideal (𝓞 (RawCM a))) : Ideal (𝓞 (RawCM a)) :=
  I.map (conjIntegers a).toRingHom

abbrev principal (x : RawCM a) : FI a :=
  FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰ x

private theorem principal_mul (x y : RawCM a) :
    principal (x*y) = principal x * principal y :=
  map_mul (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) x y

private theorem principal_pow (x : RawCM a) (n : Nat) :
    principal (x^n) = principal x ^ n :=
  map_pow (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) x n

private theorem principal_div (x y : RawCM a) :
    principal (x/y) = principal x / principal y :=
  map_div₀ (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) x y

def wordRatio (ha : 3 < a) (w : IntPair) : RawCM a :=
  let α : RawCM a := decode a ha w
  α / star α

/-- The actual literal scan word, interpreted before reduction as a
product of signed ratios in the same quadratic field. -/
def globalBeta (ha : 3 < a) (xs : Fixed) : RawCM a :=
  (xs.map (fun x => wordRatio ha x.1 ^ x.2)).prod

/-- The fractional ideal root of the correction, in exactly the
basis-packet order and with the same reduced coordinates. -/
def correctionIdeal (ha : 3 < a) (es : List Entry) (v : Vector) : FI a :=
  (List.zipWith (fun e (j : Nat) =>
    (((formIdeal ha e.form : Ideal (𝓞 (RawCM a))) : FI a) /
      (barIdeal (formIdeal ha e.form) : FI a)) ^ j) es v).prod

private theorem bar_int_coe (x : 𝓞 (RawCM a)) :
    ((conjIntegers a x : 𝓞 (RawCM a)) : RawCM a) = star (x : RawCM a) := rfl

private theorem bar_int_bar (x : 𝓞 (RawCM a)) :
    conjIntegers a (conjIntegers a x) = x := by
  apply NumberField.RingOfIntegers.coe_injective
  change ((conjIntegers a (conjIntegers a x) : 𝓞 (RawCM a)) : RawCM a) = (x : RawCM a)
  rw [bar_int_coe,bar_int_coe,star_star]

private theorem bar_ideal_bar (I : Ideal (𝓞 (RawCM a))) : barIdeal (barIdeal I) = I := by
  unfold barIdeal
  rw [Ideal.map_map]
  have h : (conjIntegers a).toRingHom.comp (conjIntegers a).toRingHom = RingHom.id _ := by
    apply RingHom.ext
    intro x
    exact bar_int_bar x
  rw [h,Ideal.map_id]

private theorem principal_of_integral (x : 𝓞 (RawCM a)) :
    principal (x : RawCM a) = (Ideal.span {x} : Ideal (𝓞 (RawCM a))) := by
  exact (FractionalIdeal.coeIdeal_span_singleton x).symm

private theorem principal_of_ratio (ha : 3 < a) (w : IntPair) :
    principal (wordRatio ha w) =
      ((Ideal.span {decode a ha w} : Ideal (𝓞 (RawCM a))) : FI a) /
      (barIdeal (Ideal.span {decode a ha w}) : FI a) := by
  change principal ((decode a ha w : RawCM a) / star (decode a ha w : RawCM a)) = _
  rw [principal_div,principal_of_integral,← bar_int_coe,principal_of_integral,barIdeal,
    Ideal.map_span,Set.image_singleton]
  rfl

private theorem basis_data (ha : 3 < a) (r : Nat) (e : Entry) (h : Certified ha r e) :
    formIdeal ha e.form ≠ ⊥ ∧
      Ideal.span {decode a ha e.generator} = (formIdeal ha e.form)^r := by
  obtain ⟨i,_,hF,_,hW⟩ := h
  have hRed : Reduced (discriminantSize a) e.form := by
    rw [← hF]
    exact (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
  exact ⟨formIdeal_ne_bot ha e.form hRed,hW⟩

private theorem basis_properties (ha : 3 < a) (r : Nat) (es : List Entry) (v : Vector)
    (hC : ∀ e ∈ es, Certified ha r e) :
    principal (globalBeta ha (packet es v)) = correctionIdeal ha es v ^ r ∧
      correctionIdeal ha es v ≠ 0 := by
  induction es generalizing v with
  | nil => simp [packet,globalBeta,correctionIdeal]
  | cons e es ih =>
    cases v with
    | nil => simp [packet,globalBeta,correctionIdeal]
    | cons j v =>
      obtain ⟨hI,hSpan⟩ := basis_data ha r e (hC e (by simp))
      obtain ⟨hTail,hTailNZ⟩ := ih v (fun t ht => hC t (by simp [ht]))
      let I := formIdeal ha e.form
      have hINZ : (I : FI a) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI
      have hBarNZ : (barIdeal I : FI a) ≠ 0 := by
        apply FractionalIdeal.coeIdeal_ne_zero.mpr
        exact fun h => hI ((Ideal.map_eq_bot_iff_of_injective (conjIntegers a).injective).mp h)
      have hOne : principal (wordRatio ha e.generator) = ((I : FI a) / (barIdeal I : FI a))^r := by
        rw [principal_of_ratio, hSpan, FractionalIdeal.coeIdeal_pow]
        rw [barIdeal, Ideal.map_pow, FractionalIdeal.coeIdeal_pow, div_pow]
        rfl
      change
        principal ((wordRatio ha e.generator)^((j : Nat) : Int) *
          globalBeta ha (packet es v)) =
          (((I : FI a) / (barIdeal I : FI a))^j * correctionIdeal ha es v)^r ∧
        ((I : FI a) / (barIdeal I : FI a))^j * correctionIdeal ha es v ≠ 0
      refine ⟨?_,mul_ne_zero (pow_ne_zero _ (div_ne_zero hINZ hBarNZ)) hTailNZ⟩
      rw [zpow_natCast,principal_mul,principal_pow,hOne,hTail,mul_pow]
      congr 1
      rw [← pow_mul,← pow_mul,Nat.mul_comm r j]

private theorem actual_basis_certified (ha : 3 < a) (r : Nat) [Fact r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a r = some (st,es)) :
    ∀ e ∈ es, Certified ha r e := by
  obtain ⟨st',_,es',he',_,_,_,_,_,_,hC⟩ := basisPackets_spec ha r
  have eq : es' = es := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
  intro e hm
  exact hC e (eq.symm ▸ hm)

/-- On the real basis producer, the literal global correction word has
the advertised fractional-ideal root. No independence or existence of
witness primes is asserted here. -/
theorem actual_correction (ha : 3 < a) (r : Nat) [Fact r.Prime] (st : State a)
    (es : List Entry) (he : basisPackets a r = some (st,es)) (v : Vector) :
    principal (globalBeta ha (packet es v)) = correctionIdeal ha es v ^ r ∧
      correctionIdeal ha es v ≠ 0 :=
  basis_properties ha r es v (actual_basis_certified ha r st es he)

theorem beta_star (ha : 3 < a) (xs : Fixed) :
    star (globalBeta ha xs) = (globalBeta ha xs)⁻¹ := by
  induction xs with
  | nil => simp [globalBeta]
  | cons x xs ih =>
    have h : star (wordRatio ha x.1) = (wordRatio ha x.1)⁻¹ := by
      simp only [wordRatio,star_div₀,star_star,inv_div]
    change star ((wordRatio ha x.1)^x.2 * globalBeta ha xs) =
      ((wordRatio ha x.1)^x.2 * globalBeta ha xs)⁻¹
    rw [star_mul,ih,star_zpow₀,h,inv_zpow,mul_inv_rev]

variable {q : Nat} [Fact q.Prime]

/-- The other actual split site is literally the conjugate ideal, via
the same residue maps used by the quadratic scan. -/
theorem site_conjugate (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    barIdeal (cmSiteIdeal ha s) = cmSiteIdeal ha (opposite s) := by
  apply Ideal.ext
  intro z
  rw [barIdeal,Ideal.mem_map_iff_of_surjective _ (conjIntegers a).surjective]
  simp only [RingEquiv.coe_toRingHom]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [cmSiteIdeal_eq_kernel] at hx ⊢
    have hc := congrArg Prod.snd (reductions_conjugate ha s x)
    exact RingHom.mem_ker.mpr (hc.trans (RingHom.mem_ker.mp hx))
  · intro hz
    refine ⟨conjIntegers a z,?_,bar_int_bar z⟩
    rw [cmSiteIdeal_eq_kernel] at hz ⊢
    have hc := congrArg Prod.fst (reductions_conjugate ha s z)
    exact RingHom.mem_ker.mpr (hc.trans (RingHom.mem_ker.mp hz))

private theorem site_nonzero (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    cmSiteIdeal ha s ≠ ⊥ := by
  have h : (q : 𝓞 (RawCM a)) ∈ cmSiteIdeal ha s := by
    rw [cmSiteIdeal_eq_kernel]
    apply RingHom.mem_ker.mpr
    rw [map_natCast,ZMod.natCast_self]
  intro hz
  rw [hz,Ideal.mem_bot] at h
  exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero) h

/-- The oriented input prime as an actual point of the height-one spectrum. -/
def sitePrime (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    HeightOneSpectrum (𝓞 (RawCM a)) :=
  ⟨cmSiteIdeal ha s, cmSiteIdeal_isPrime ha s, site_nonzero ha s⟩

theorem sitePrime_distinct (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    sitePrime ha s ≠ sitePrime ha (opposite s) := by
  intro h
  have hI := congrArg HeightOneSpectrum.asIdeal h
  apply residueIdeals_distinct s
  apply Ideal.comap_injective_of_surjective (cmOrderEquiv a ha).symm.toRingHom (cmOrderEquiv a ha).symm.surjective
  exact hI

private theorem affine_offset_ideal (ha : 3 < a) (s : Site q (wT a) (wN a))
    (I : Ideal (𝓞 (RawCM a))) (r : Nat) (w : IntPair)
    (h : Ideal.span {decode a ha w} = cmSiteIdeal ha s * (barIdeal I)^r) :
    principal (wordRatio ha w) =
      ((cmSiteIdeal ha s : FI a) / (cmSiteIdeal ha (opposite s) : FI a)) *
        (((barIdeal I : FI a) / (I : FI a))^r) := by
  have hC : barIdeal (Ideal.span {decode a ha w}) =
      cmSiteIdeal ha (opposite s) * I^r := by
    rw [h,barIdeal,Ideal.map_mul,Ideal.map_pow]
    change barIdeal (cmSiteIdeal ha s) * (barIdeal (barIdeal I))^r = _
    rw [bar_ideal_bar,site_conjugate]
  rw [principal_of_ratio,hC,h,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_pow,FractionalIdeal.coeIdeal_pow,← div_mul_div_comm,← div_pow]

variable {p r : Nat} [Fact p.Prime]

/-- One complete global receipt for the affine radicand. The two
exceptional valuations are literal signed counts, plus the same
integer multiples of r furnished by the residual ideal. -/
structure AffineReceipt (ha : 3 < a) (s : Site p (wT a) (wN a)) (r : Nat)
    (β : RawCM a) (J : FI a) : Prop where
  norm_one : β * star β = 1
  principal_eq : principal β =
    ((cmSiteIdeal ha s : FI a) / (cmSiteIdeal ha (opposite s) : FI a)) * J^r
  input_count : FractionalIdeal.count (RawCM a) (sitePrime ha s) (principal β) =
    1 + (r : Int) * FractionalIdeal.count (RawCM a) (sitePrime ha s) J
  opposite_count : FractionalIdeal.count (RawCM a) (sitePrime ha (opposite s)) (principal β) =
    -1 + (r : Int) * FractionalIdeal.count (RawCM a) (sitePrime ha (opposite s)) J
  elsewhere_count : ∀ v : HeightOneSpectrum (𝓞 (RawCM a)),
    v ≠ sitePrime ha s → v ≠ sitePrime ha (opposite s) →
    FractionalIdeal.count (RawCM a) v (principal β) =
      (r : Int) * FractionalIdeal.count (RawCM a) v J
  not_power : ∀ γ : RawCM a, β ≠ γ^r

private theorem receipt_of_identity (ha : 3 < a) (s : Site p (wT a) (wN a)) (r : Nat)
    (hr : 2 ≤ r) (β : RawCM a) (J : FI a) (hJ : J ≠ 0)
    (hStar : star β = β⁻¹)
    (h : principal β =
      ((cmSiteIdeal ha s : FI a) / (cmSiteIdeal ha (opposite s) : FI a)) * J^r) :
    AffineReceipt ha s r β J := by
  let L := sitePrime ha s
  let R := sitePrime ha (opposite s)
  let A : FI a := L.asIdeal
  let B : FI a := R.asIdeal
  have hDiff : L ≠ R := sitePrime_distinct ha s
  have hA : A ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr L.ne_bot
  have hB : B ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr R.ne_bot
  have hAJ : (A/B)*J^r ≠ 0 := mul_ne_zero (div_ne_zero hA hB) (pow_ne_zero _ hJ)
  have hβNZ : principal β ≠ 0 := by
    rw [h]
    exact hAJ
  have hβ : β ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp hβNZ
  have hCount (v : HeightOneSpectrum (𝓞 (RawCM a))) :
      FractionalIdeal.count (RawCM a) v (principal β) =
        FractionalIdeal.count (RawCM a) v A - FractionalIdeal.count (RawCM a) v B +
          (r : Int) * FractionalIdeal.count (RawCM a) v J := by
    have hh : principal β = (A/B)*J^r := h
    rw [hh,FractionalIdeal.count_mul _ _ (div_ne_zero hA hB) (pow_ne_zero _ hJ),
      FractionalIdeal.count_pow,div_eq_mul_inv,
      FractionalIdeal.count_mul _ _ hA (inv_ne_zero hB),FractionalIdeal.count_inv,sub_eq_add_neg]
  have hL : FractionalIdeal.count (RawCM a) L (principal β) =
      1 + (r : Int) * FractionalIdeal.count (RawCM a) L J := by
    rw [hCount,FractionalIdeal.count_self,FractionalIdeal.count_maximal_coprime _ _ hDiff.symm,sub_zero]
  have hR : FractionalIdeal.count (RawCM a) R (principal β) =
      -1 + (r : Int) * FractionalIdeal.count (RawCM a) R J := by
    rw [hCount,FractionalIdeal.count_self,FractionalIdeal.count_maximal_coprime _ _ hDiff,zero_sub]
  have hNorm : β * star β = 1 := by rw [hStar,mul_inv_cancel₀ hβ]
  refine ⟨hNorm,h,hL,hR,?_,?_⟩
  · intro v hv₁ hv₂
    rw [hCount,FractionalIdeal.count_maximal_coprime _ _ hv₁.symm,
      FractionalIdeal.count_maximal_coprime _ _ hv₂.symm,sub_self,zero_add]
  · intro γ hg
    rw [hg,principal_pow,FractionalIdeal.count_pow] at hL
    have hd : (r : Int) ∣ 1 := by
      refine ⟨FractionalIdeal.count (RawCM a) L (principal γ) - FractionalIdeal.count (RawCM a) L J,?_⟩
      linear_combination -hL
    have hLe := Int.le_of_dvd (by decide : 0 < (1 : Int)) hd
    omega

/-- The *successful output* of the actual completed protected solve is
the affine radicand with the claimed fractional ideal and two signed
exceptional valuations. No fresh representative, kernel vector,
global class-field witness, or bit-cost statement is substituted. -/
theorem reached_affine (ha : 3 < a) (d : ConductorScan.Data)
    [Fact d.p.Prime] [Fact d.r.Prime] (hr : 2 ≤ d.r) (hD : d.D = discriminantSize a)
    (bound u : Nat) (hs : rootFlag a d.p u = true)
    (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a (protectedData a bound (actualWords w es) d) es bound = some s)
    (sol : Solution) (hSol : solvePrepared a d.r es s f w = some sol) :
    sol.coordinates ∈ grid d.r es.length ∧ sol.fixed = (w,1)::packet es sol.coordinates ∧
      AffineReceipt ha (orientedSite hs) d.r (globalBeta ha sol.fixed)
        (((barIdeal (formIdeal ha f) : FI a) / (formIdeal ha f : FI a)) *
          correctionIdeal ha es sol.coordinates) := by
  let dp := protectedData a bound (actualWords w es) d
  let _ : Fact dp.p.Prime := ‹Fact d.p.Prime›
  let _ : Fact dp.r.Prime := ‹Fact d.r.Prime›
  have hAway (t : Selected) (ht : t ∈ s.rows) : ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w :=
    calibration_protected_rows a bound (actualWords w es) d es hD hr s hCal t ht _ (by simp [actualWords])
  obtain ⟨ns,v,_,hf,hFixed,hGen,hGrid,_,_,_⟩ :=
    solveOnRows_complete ha dp bound u hD hr st es he s hCal hs f w hb hAway
  have hSame := (solvePrepared_eq a dp u es s f w hb).symm.trans hFixed
  have hE := Option.some.inj (hSol.symm.trans hSame)
  subst sol
  obtain ⟨hCorr,hCorrNZ⟩ := actual_correction ha d.r st es he v
  let I := formIdeal ha f
  have hI : I ≠ ⊥ := formIdeal_ne_bot ha f hf
  have hBar : barIdeal I ≠ ⊥ :=
    fun h => hI ((Ideal.map_eq_bot_iff_of_injective (conjIntegers a).injective).mp h)
  have hJ : ((barIdeal I : FI a)/(I : FI a))*correctionIdeal ha es v ≠ 0 :=
    mul_ne_zero (div_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hBar)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI)) hCorrNZ
  refine ⟨hGrid,rfl,receipt_of_identity ha (orientedSite hs) d.r hr _ _ hJ (beta_star ha _) ?_⟩
  change principal (wordRatio ha w ^ (1 : Int) * globalBeta ha (packet es v)) = _
  rw [zpow_one,principal_mul,hCorr,affine_offset_ideal ha (orientedSite hs) I d.r w hGen,
    mul_assoc,← mul_pow]

end

end PrimeFieldFactorization.ConductorAffineRadicand
