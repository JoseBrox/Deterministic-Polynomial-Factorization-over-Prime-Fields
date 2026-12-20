module

public import FactorizationAlgebra.AffineDownstairsSupport

/-! Finite S2 membership from integral ideal lattices, without computing
prime places or a corrected ideal. The tests use the given columns of D,
their actual deck images, and the original represented C/B fraction. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A₀" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local notation "j₀" => algebraMap R L
local notation "ord" => coverAffinePrincipalCoeff F q
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A₀ (RatFunc K) L
local instance : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

noncomputable section

omit [NeZero q]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem factorFree_mapBase_ne_zero (s : A₀) (hs : s ≠ 0) : algebraMap A₀ L s ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A₀ (RatFunc K) L]
  exact (_root_.map_ne_zero (algebraMap (RatFunc K) L)).mpr (RatFunc.algebraMap_ne_zero hs)

omit [NeZero q] in
private theorem factorFree_ord_mul (p : P) (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x*y) p = ord x p + ord y p := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,WithZero.log_mul ((_root_.map_ne_zero (p.valuation L)).mpr hx) ((_root_.map_ne_zero (p.valuation L)).mpr hy),neg_add]

omit [NeZero q] in
private theorem factorFree_ord_div (p : P) (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x/y) p = ord x p - ord y p := by
  have H := factorFree_ord_mul p (x/y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at H
  omega

omit [NeZero q] in
private theorem effectiveAffineIdeal_not_le_strict (e : P →₀ ℕ) (p : P) :
    ¬ effectiveAffineIdeal e ≤ p.asIdeal^(e p+1) := by
  classical
  intro H
  let J := ∏ r ∈ e.support.erase p, r.asIdeal ^ e r
  have hJ : ¬ p.asIdeal ∣ J := by
    intro HJ
    obtain ⟨r,hr,hdiv⟩ := (p.prime.dvd_finsetProd_iff _).mp HJ
    have H' := p.prime.dvd_of_dvd_pow hdiv
    have he : r.asIdeal = p.asIdeal := r.isMaximal.eq_of_le p.isPrime.ne_top' (Ideal.le_of_dvd H')
    exact (Finset.ne_of_mem_erase hr) (HeightOneSpectrum.ext he)
  have he : effectiveAffineIdeal e = p.asIdeal^e p * J := by
    unfold effectiveAffineIdeal
    by_cases hp : p ∈ e.support
    · exact (Finset.mul_prod_erase _ _ hp).symm
    · unfold J
      rw [Finset.erase_eq_of_notMem hp]
      rw [Finsupp.notMem_support_iff.mp hp,pow_zero,one_mul]
  apply hJ
  have hD := Ideal.dvd_iff_le.mpr H
  rw [he,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (show p.asIdeal ≠ 0 from p.ne_bot))] at hD
  exact hD

omit [NeZero q] in
/-- The order e(p) is attained in the genuine effective ideal at each
place. This is a proof witness only; no place or uniformizer is enumerated. -/
theorem effectiveAffineIdeal_attains_order (e : P →₀ ℕ) (p : P) :
    ∃ a : R, a ∈ effectiveAffineIdeal e ∧ a ≠ 0 ∧ ord (j₀ a) p = (e p : ℤ) := by
  classical
  obtain ⟨a,ha,hnot⟩ : ∃ a : R, a ∈ effectiveAffineIdeal e ∧ a ∉ p.asIdeal^(e p+1) := by
    by_contra! h
    exact effectiveAffineIdeal_not_le_strict e p h
  have ha0 : a ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
  have H := (effectiveAffineIdeal_mem_iff_orders e a).mp ha
  have H₁ := (H.resolve_left ha0) p
  have hval : ¬ p.valuation L (j₀ a) ≤ exp (-((e p+1 : ℕ) : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact hnot
  rw [← coverAffinePrincipalCoeff_value F q _ ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr ha0),
    exp_le_exp] at hval
  exact ⟨a,ha,ha0,by omega⟩

omit [NeZero q] in
/-- Multiplication by the given fraction maps I into J. The integral
coordinates in J are explicit existential witnesses. -/
def AffineLatticeMapsInto (I J : Ideal R) (h : L) : Prop :=
  ∀ x : R, x ∈ I → ∃ y : R, y ∈ J ∧ j₀ y = h * j₀ x

omit [NeZero q] in
/-- Generic order criterion for the quotient of an effective ideal and an
integral ideal with known valuation interpretation. -/
theorem affineLatticeMapsInto_iff (e : P →₀ ℕ) (J : Ideal R) (f : P → ℕ)
    (hJ : ∀ a : R, a ∈ J ↔ a = 0 ∨ ∀ p : P, (f p : ℤ) ≤ ord (j₀ a) p)
    (h : L) (hh : h ≠ 0) :
    AffineLatticeMapsInto (effectiveAffineIdeal e) J h ↔
      ∀ p : P, (f p : ℤ) ≤ (e p : ℤ) + ord h p := by
  constructor
  · intro H p
    obtain ⟨a,ha,ha0,hea⟩ := effectiveAffineIdeal_attains_order e p
    obtain ⟨y,hy,hy'⟩ := H a ha
    have haq : j₀ a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr ha0
    have hy0 : y ≠ 0 := by
      intro hy0
      rw [hy0,map_zero] at hy'
      exact mul_ne_zero hh haq hy'.symm
    have hyv := ((hJ y).mp hy).resolve_left hy0 p
    rw [hy',factorFree_ord_mul p _ _ hh haq,hea,add_comm] at hyv
    exact hyv
  · intro H a ha
    by_cases ha0 : a = 0
    · exact ⟨0,Submodule.zero_mem _,by simp [ha0]⟩
    have haq : j₀ a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr ha0
    have haV := ((effectiveAffineIdeal_mem_iff_orders e a).mp ha).resolve_left ha0
    have hV (p : P) : (f p : ℤ) ≤ ord (h * j₀ a) p := by
      rw [factorFree_ord_mul p _ _ hh haq]
      linarith [H p,haV p]
    have hint := (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero hh haq)).mpr
      (fun p => (Int.natCast_nonneg _).trans (hV p))
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := R)).mp hint
    refine ⟨y,(hJ y).mpr (Or.inr fun p => ?_),hy⟩
    rw [hy]
    exact hV p

omit [NeZero q]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- It is enough to check the original q columns of I. -/
theorem affineLatticeMapsInto_basis (I J : Ideal R)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I)) (h : L) :
    AffineLatticeMapsInto I J h ↔
      ∀ i, ∃ y : R, y ∈ J ∧ j₀ y = h*j₀ ((b i).val) := by
  classical
  constructor
  · intro H i
    exact H _ (b i).property
  · intro H x hx
    let x₀ : affineIdealModule I := ⟨x,hx⟩
    let u : Fin q → A₀ := b.equivFun x₀
    have hx' : (∑ i, u i • (b i).val) = x := by
      have E := congrArg Subtype.val (b.sum_repr x₀)
      simp only [Submodule.coe_sum,Submodule.coe_smul] at E
      exact E
    choose y hym hye using H
    let s : R := ∑ i, u i • y i
    refine ⟨s,?_ ,?_⟩
    · apply Ideal.sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact J.mul_mem_left _ (hym i)
    · have hJ (i : Fin q) (y : R) : j₀ (u i • y) = (algebraMap A₀ L (u i)) * j₀ y := by
        rw [Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply A₀ R L]
      have Hs := map_sum j₀ (fun i : Fin q => u i • y i) Finset.univ
      have Hx := map_sum j₀ (fun i : Fin q => u i • (b i).val) Finset.univ
      rw [show j₀ s = ∑ i, j₀ (u i • y i) from Hs,← hx',Hx,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hJ,hJ,hye]
      ring

variable (D : SplitKummerInfinityData F q d)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "liftσ" => galRestrict A₀ (RatFunc K) L R σ
local notation "pullσ" => coverGaloisPlacePullback (A := A₀) σ
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The deck image of the supplied lattice, not a reconstruction from a
factoring of its finite support. -/
def retainedDeckIdeal (I : Ideal R) : Ideal R := I.map (liftσ).toRingHom

omit [FiniteDimensional (RatFunc K) L] in
theorem retainedDeckIdeal_mem_iff (I : Ideal R) (a : R) :
    a ∈ retainedDeckIdeal D I ↔ ∃ x ∈ I, liftσ x = a :=
  Ideal.mem_map_iff_of_surjective _ (AlgEquiv.surjective liftσ)

omit [FiniteDimensional (RatFunc K) L] in
private theorem retainedDeck_map (x : R) : j₀ (liftσ x) = σ (j₀ x) :=
  algebraMap_galRestrict_apply A₀ σ x

private theorem retainedDeck_ord (x : R) (p : P) : ord (j₀ (liftσ x)) p = ord (j₀ x) (pullσ p) := by
  rw [retainedDeck_map D]
  unfold coverAffinePrincipalCoeff
  rw [coverGaloisPlacePullback_valuation (A := A₀)]

theorem retainedDeckIdeal_effective_orders (e : P →₀ ℕ) (a : R) :
    a ∈ retainedDeckIdeal D (effectiveAffineIdeal e) ↔
      a = 0 ∨ ∀ p : P, (e (pullσ p) : ℤ) ≤ ord (j₀ a) p := by
  have hbij : Function.Bijective pullσ :=
    (affinePlacePullbackEquiv (AlgEquiv.toRingEquiv liftσ)).bijective
  obtain ⟨x,rfl⟩ := (AlgEquiv.surjective liftσ) a
  rw [retainedDeckIdeal_mem_iff D,show (∃ x' ∈ effectiveAffineIdeal e, liftσ x' = liftσ x) ↔
    x ∈ effectiveAffineIdeal e from ⟨fun ⟨y,hy,hey⟩ => (AlgEquiv.injective liftσ hey) ▸ hy,
      fun h => ⟨x,h,rfl⟩⟩,effectiveAffineIdeal_mem_iff_orders]
  simp only [map_eq_zero_iff _ (AlgEquiv.injective liftσ),retainedDeck_ord D]
  apply or_congr Iff.rfl
  constructor
  · intro H p
    exact H (pullσ p)
  · intro H p
    obtain ⟨p,rfl⟩ := hbij.2 p
    exact H p

omit [FiniteDimensional (RatFunc K) L] in
private theorem retainedInfinityChain_finite_zero (N t : ℕ) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (p : P) :
    principalInfinityChain (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) N Wlast t (.inl p) = 0 := by
  unfold principalInfinityChain
  generalize N-1-t = k
  induction k generalizing p with
  | zero => exact hW p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (lam^[k] Wlast) (.inl p) - (coverPrincipalFinsuppDeck D (lam^[k] Wlast)) (.inl p) = 0
    rw [coverPrincipalFinsuppDeck_apply,ih p]
    change 0 - (lam^[k] Wlast) (.inl (pullσ p)) = 0
    rw [ih,sub_zero]

/-- The exact finite obligations at the actual S2 target are equivalent
 to q tests of multiplication into the actual deck lattice. -/
theorem retainedS2_finite_lattice_iff (N t : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (e : P →₀ ℕ)
    (hDiv : ∀ p : P, Div t (.inl p) = (e p : ℤ)) (C B : ℕ → Lˣ) (g : L) (hg : g ≠ 0) :
    (∀ p : P, preparedPrincipalFinite (preparedS2Target D
      (retainedPrincipalTarget D N Div Wlast) C B t) p ≤ ord g p) ↔
    AffineLatticeMapsInto (effectiveAffineIdeal e) (retainedDeckIdeal D (effectiveAffineIdeal e))
      (((B t : L)/(C t : L))*g) := by
  rw [affineLatticeMapsInto_iff e _ (fun p => e (pullσ p)) (retainedDeckIdeal_effective_orders D e) _
    (mul_ne_zero (div_ne_zero (B t).ne_zero (C t).ne_zero) hg)]
  apply forall_congr' fun p => ?_
  rw [factorFree_ord_mul p _ _ (div_ne_zero (B t).ne_zero (C t).ne_zero) hg,
    factorFree_ord_div p _ _ (B t).ne_zero (C t).ne_zero,preparedPrincipalFinite_apply]
  change (ord (C t : L) p - ord (B t : L) p) -
    ((Div t (.inl p) - (coverPrincipalFinsuppDeck D (Div t)) (.inl p)) -
      principalInfinityChain (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) N Wlast t (.inl p)) ≤ _ ↔ _
  rw [coverPrincipalFinsuppDeck_apply,retainedInfinityChain_finite_zero D N t Wlast hW p,hDiv p]
  change _ - ((e p : ℤ) - Div t (.inl (pullσ p)) - 0) ≤ _ ↔ _
  rw [hDiv]
  omega

variable (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF
local notation "basis" => affineMonomialBasis (F := F) D.zeta hz hq hF

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The downstairs determinant of the multiplication matrix is in the
original principal ideal, with full multiplicity (not just radical support). -/
theorem affineSupportPrincipalDet_mem {u v : ℕ}
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (a : Fin q → Fin u → K) :
    algebraMap A₀ R (denseCertificatePolynomial (affineSupportPrincipalDet f a).get) ∈
      Ideal.span {aval (denseAffineRawPolynomial a)} := by
  rw [affineSupportPrincipalDet,affineSupportDet_value]
  simpa only [mul_one] using affineSpanDet_mul_mem D.zeta hz hq hF _ _
    (affineSupportPrincipalMatrix_spans D hz hq hF f hf a) (1 : R)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- A scalar from the literal basis matrix lies in the actual basis ideal. -/
theorem affineIdealBasis_det_mem (I : Ideal R)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I)) :
    algebraMap A₀ R (affineIdealMatrix D.zeta hz hq hF b).det ∈ I := by
  simpa only [mul_one] using affineSpanDet_mul_mem D.zeta hz hq hF I _ (fun x => by
    constructor
    · intro hx
      obtain ⟨z,hz',_⟩ := (affineIdealMatrix_membership D.zeta hz hq hF b x).mp hx
      exact ⟨z,hz'⟩
    · rintro ⟨z,hz'⟩
      rw [affineIdealMatrix_mulVec D.zeta hz hq hF b] at hz'
      have H := (basis).equivFun.injective hz'
      exact H ▸ (b.equivFun.symm z).property) (1 : R)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem factorFree_packet_value (a : K[X][X]) : j₀ (aval a) = branchCoverMk F q a :=
  affineChartEquiv_value D.zeta hz hq hF _

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem factorFree_packet_fraction (a : AffineSupportFractionPacket K q) :
    correctionRowValue F q a.rows = j₀ (aval (denseAffineRawPolynomial a.num)) /
      j₀ (aval (denseAffineRawPolynomial a.den)) := by
  rw [AffineSupportFractionPacket.rows,correctionRowValue,factorFree_packet_value D hz hq hF,
    factorFree_packet_value D hz hq hF]

/-- The already-computed full support carrier actually clears every
function meeting the finite S2 orders. This stronger property uses the
basis determinant inside I and the principal multiplication determinants
inside their original principal ideals, not factoring the carrier. -/
theorem RetainedDownstairsInput.carrier_clearsFinite {v : ℕ} (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (e : P →₀ ℕ) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (a.finiteBasis i j)) =
      affineIdealMatrix D.zeta hz hq hF b)
    (N t : ℕ) (Div : ℕ → V) (Wlast : V) (hW : ∀ p : P, Wlast (.inl p) = 0)
    (hDiv : ∀ p : P, Div t (.inl p) = (e p : ℤ)) (C B : ℕ → Lˣ)
    (hC : (C t : L) = correctionRowValue F q a.infinityCorrection.rows)
    (hB : (B t : L) = correctionRowValue F q a.reductionCorrection.rows) (g : L) (hg : g ≠ 0)
    (hgfin : ∀ p : P, preparedPrincipalFinite (preparedS2Target D
      (retainedPrincipalTarget D N Div Wlast) C B t) p ≤ ord g p) :
    ∃ n : R, j₀ n = algebraMap A₀ L (a.carrier f).poly * g := by
  let cD := denseCertificatePolynomial (affineSupportDet a.basisWidth q a.finiteBasis).get
  let cCN := denseCertificatePolynomial (affineSupportPrincipalDet f a.infinityCorrection.num).get
  let cCD := denseCertificatePolynomial (affineSupportPrincipalDet f a.infinityCorrection.den).get
  let cBN := denseCertificatePolynomial (affineSupportPrincipalDet f a.reductionCorrection.num).get
  let cBD := denseCertificatePolynomial (affineSupportPrincipalDet f a.reductionCorrection.den).get
  let CN := aval (denseAffineRawPolynomial a.infinityCorrection.num)
  let CD := aval (denseAffineRawPolynomial a.infinityCorrection.den)
  let BN := aval (denseAffineRawPolynomial a.reductionCorrection.num)
  let BD := aval (denseAffineRawPolynomial a.reductionCorrection.den)
  have hC' : (C t : L) = j₀ CN / j₀ CD := hC.trans (factorFree_packet_fraction D hz hq hF _)
  have hB' : (B t : L) = j₀ BN / j₀ BD := hB.trans (factorFree_packet_fraction D hz hq hF _)
  have Hc : j₀ CN ≠ 0 := by intro H; exact (C t).ne_zero (by rw [hC',H,zero_div])
  have Hd : j₀ BD ≠ 0 := by intro H; exact (B t).ne_zero (by rw [hB',H,div_zero])
  have Hq : j₀ CD ≠ 0 := by intro H; exact (C t).ne_zero (by rw [hC',H,div_zero])
  have Hp : j₀ BN ≠ 0 := by intro H; exact (B t).ne_zero (by rw [hB',H,zero_div])
  have HCarr : (a.carrier f).poly = ((cCN*cCD)*(cBN*cBD))*cD := by
    rw [RetainedDownstairsInput.carrier,DownstairsScalarPacket.mul_value,DownstairsScalarPacket.mul_value,
      AffineSupportFractionPacket.downstairs,AffineSupportFractionPacket.downstairs,
      DownstairsScalarPacket.mul_value,DownstairsScalarPacket.mul_value]
    rfl
  have hI : algebraMap A₀ R cD ∈ effectiveAffineIdeal e := by
    rw [show cD = (affineIdealMatrix D.zeta hz hq hF b).det from
      (affineSupportDet_value q a.finiteBasis).trans (congrArg Matrix.det hM)]
    exact affineIdealBasis_det_mem D hz hq hF _ b
  obtain ⟨r,_,hr⟩ := (retainedS2_finite_lattice_iff D N t Div Wlast hW e hDiv C B g hg).mp hgfin _ hI
  have hCD : algebraMap A₀ R cCD ∈ Ideal.span {CD} := affineSupportPrincipalDet_mem D hz hq hF f hf _
  have hBN : algebraMap A₀ R cBN ∈ Ideal.span {BN} := affineSupportPrincipalDet_mem D hz hq hF f hf _
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hCD
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton'.mp hBN
  have Hu := congrArg j₀ hu
  have Hv := congrArg j₀ hv
  rw [map_mul,← IsScalarTower.algebraMap_apply] at Hu Hv
  rw [← IsScalarTower.algebraMap_apply,hC',hB'] at hr
  refine ⟨algebraMap A₀ R (cCN*cBD) * (u*v) * (CN*BD) * r,?_⟩
  rw [map_mul,map_mul,map_mul,map_mul,map_mul,← IsScalarTower.algebraMap_apply,hr,HCarr]
  simp only [map_mul,← IsScalarTower.algebraMap_apply A₀ R L]
  rw [← Hu,← Hv]
  field_simp [Hc,Hd,Hq,Hp]

omit [FiniteDimensional (RatFunc K) L] in
private theorem retainedDeckIdeal_basis (I : Ideal R) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I))
    (y : R) : y ∈ retainedDeckIdeal D I ↔ ∃ z : Fin q → A₀, y = ∑ i, z i • liftσ (b i).val := by
  rw [retainedDeckIdeal_mem_iff D]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(b.equivFun ⟨a,ha⟩),?_⟩
    have e : a = ∑ i, b.equivFun ⟨a,ha⟩ i • (b i).val :=
      by simpa only [Submodule.coe_sum,Submodule.coe_smul] using (congrArg Subtype.val (b.sum_equivFun ⟨a,ha⟩)).symm
    nth_rw 1 [e]
    rw [map_sum]
    simp only [map_smul]
  · rintro ⟨z,rfl⟩
    refine ⟨(b.equivFun.symm z).val,(b.equivFun.symm z).property,?_⟩
    have E : (b.equivFun.symm z).val = ∑ i, z i • (b i).val :=
      by simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.equivFun_symm_apply z)
    rw [E,map_sum]
    simp only [map_smul]

/-- The actual S2 equations for a polynomial numerator over a common scalar.
Only the original ideal basis and the forward-deck columns occur. C/B=a/b
with integral a and b. The equations contain no ideal factorization,
normal-form construction, supplied corrected ideal or root decision. -/
theorem retainedS2_finite_cross_iff (N t : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (e : P →₀ ℕ)
    (hDiv : ∀ p : P, Div t (.inl p) = (e p : ℤ)) (C B : ℕ → Lˣ)
    (basisI : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (a b : R) (hCratio : (C t : L)/(B t : L) = j₀ a / j₀ b)
    (s : A₀) (hs : s ≠ 0) (n : R) (hn : j₀ n ≠ 0) :
    (∀ p : P, preparedPrincipalFinite (preparedS2Target D
      (retainedPrincipalTarget D N Div Wlast) C B t) p ≤ ord (j₀ n / algebraMap A₀ L s) p) ↔
    ∀ j, ∃ z : Fin q → A₀, b*n*(basisI j).val =
      (algebraMap A₀ R s)*a*(∑ i, z i • liftσ (basisI i).val) := by
  have hratio : (B t : L)/(C t : L) = j₀ b / j₀ a := by
    have H := congrArg (fun x : L => x⁻¹) hCratio
    simpa only [inv_div] using H
  have hs₀ := factorFree_mapBase_ne_zero (F := F) (q := q) s hs
  have ha : j₀ a ≠ 0 := by
    intro H
    exact div_ne_zero (C t).ne_zero (B t).ne_zero (by rw [hCratio,H,zero_div])
  rw [retainedS2_finite_lattice_iff D N t Div Wlast hW e hDiv C B _ (div_ne_zero hn hs₀),
    hratio,affineLatticeMapsInto_basis _ _ basisI]
  constructor
  · intro H j
    obtain ⟨y,hJy,hy⟩ := H j
    obtain ⟨z,rfl⟩ := (retainedDeckIdeal_basis D _ basisI y).mp hJy
    refine ⟨z, (IsFractionRing.injective R L) ?_⟩
    rw [map_mul,map_mul,map_mul,map_mul,← IsScalarTower.algebraMap_apply,hy]
    field_simp [ha,hs₀]
  · intro H j
    obtain ⟨z,hz'⟩ := H j
    let y : R := ∑ i, z i • liftσ (basisI i).val
    refine ⟨y,(retainedDeckIdeal_basis D _ basisI y).mpr ⟨z,rfl⟩,?_⟩
    have H := congrArg j₀ hz'
    rw [map_mul,map_mul,map_mul,map_mul,← IsScalarTower.algebraMap_apply] at H
    change j₀ (∑ i, z i • liftσ (basisI i).val) = (j₀ b / j₀ a) * (j₀ n / algebraMap A₀ L s) * j₀ (basisI j).val
    field_simp [ha,hs₀]
    linear_combination -H

end

/-- The nonzero affine numerator of the cross-multiplied C/B packet. -/
def RetainedDownstairsInput.crossNumerator {v : ℕ} (a : RetainedDownstairsInput K q) (f : Fin v → K) :
    Fin q → Fin (a.infinityCorrection.numWidth + (a.reductionCorrection.denWidth+v)) → K :=
  denseAffinePacketMul f a.infinityCorrection.num a.reductionCorrection.den

/-- The nonzero affine denominator of the cross-multiplied C/B packet. -/
def RetainedDownstairsInput.crossDenominator {v : ℕ} (a : RetainedDownstairsInput K q) (f : Fin v → K) :
    Fin q → Fin (a.infinityCorrection.denWidth + (a.reductionCorrection.numWidth+v)) → K :=
  denseAffinePacketMul f a.infinityCorrection.den a.reductionCorrection.num


/-- Exact, input-computed X width of the dense packet for the left-hand
product b*n*I_j, before any trimming. -/
def retainedCrossLeftWidth (v n : ℕ) (a : RetainedDownstairsInput K q) : ℕ :=
  (a.infinityCorrection.denWidth + (a.reductionCorrection.numWidth+v)) + (n+v) + (a.basisWidth+v)

noncomputable section

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "liftσ" => galRestrict A₀ (RatFunc K) L R σ
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF
local notation "basis" => affineMonomialBasis (F := F) D.zeta hz hq hF

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The executable canonical packet products denote the literal fraction
C/B, not a rescaled fraction with an additional authentication premise. -/
theorem RetainedDownstairsInput.crossRatio {v : ℕ} (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (C B : Lˣ)
    (hC : (C : L) = correctionRowValue F q a.infinityCorrection.rows)
    (hB : (B : L) = correctionRowValue F q a.reductionCorrection.rows) :
    (C : L)/(B : L) = j₀ (aval (denseAffineRawPolynomial (a.crossNumerator f))) /
      j₀ (aval (denseAffineRawPolynomial (a.crossDenominator f))) := by
  rw [hC,hB,factorFree_packet_fraction D hz hq hF,factorFree_packet_fraction D hz hq hF,
    RetainedDownstairsInput.crossNumerator,RetainedDownstairsInput.crossDenominator,
    denseAffinePacketMul_value D.zeta hz hq hF f hf le_rfl,
    denseAffinePacketMul_value D.zeta hz hq hF f hf le_rfl,map_mul,map_mul]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem factorFree_numerator_read {n : ℕ} (x : Fin q → Fin n → K) (i : Fin q) :
    (basis).repr (aval (denseAffineRawPolynomial x)) i = denseCertificatePolynomial (x i) := by
  rw [denseAffineRawPolynomial_value,(basis).repr_sum_self]

/-- The actual retained degree-zero target has a witness iff the bounded
ambient numerator has the displayed finite lattice equations and the
original signed infinity inequalities. The denominator is computed, not
supplied from negative prime support. The finite equations use the input
basis and its deck image; the unknowns never encode a prime list. -/
theorem RetainedDownstairsInput.principal_iff_boundedLattice {v : ℕ} (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (e : P →₀ ℕ) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (a.finiteBasis i j)) =
      affineIdealMatrix D.zeta hz hq hF b)
    (N t : ℕ) (Div : ℕ → V) (Wlast : V) (hW : ∀ p : P, Wlast (.inl p) = 0)
    (hDiv : ∀ p : P, Div t (.inl p) = (e p : ℤ)) (C B : ℕ → Lˣ)
    (hC : (C t : L) = correctionRowValue F q a.infinityCorrection.rows)
    (hB : (B t : L) = correctionRowValue F q a.reductionCorrection.rows)
    (hdeg : splitCoverDivisorDegree (preparedS2Target D
      (retainedPrincipalTarget D N Div Wlast) C B t) = 0) :
    let T := preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t
    let s := (a.carrier f).poly
    let n := infinityUniformNumeratorCap s.natDegree (preparedPrincipalInfinity T) + 1
    let pA := aval (denseAffineRawPolynomial (a.crossNumerator f))
    let pB := aval (denseAffineRawPolynomial (a.crossDenominator f))
    (∃ g : Lˣ, coverPrincipalFinsupp D g = T) ↔
    ∃ x : Fin q → Fin n → K,
      let x₀ := aval (denseAffineRawPolynomial x)
      j₀ x₀ ≠ 0 ∧
      (∀ j, ∃ z : Fin q → A₀, pB*x₀*(b j).val = (algebraMap A₀ R s)*pA *
        (∑ i, z i • liftσ (b i).val)) ∧
      ∀ j, preparedPrincipalInfinity T j ≤ coverInfinityOrder D j (j₀ x₀ / algebraMap A₀ L s) := by
  dsimp only
  let T := preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t
  let s := (a.carrier f).poly
  let n := infinityUniformNumeratorCap s.natDegree (preparedPrincipalInfinity T) + 1
  let pA := aval (denseAffineRawPolynomial (a.crossNumerator f))
  let pB := aval (denseAffineRawPolynomial (a.crossDenominator f))
  have hs : s ≠ 0 := (RetainedDownstairsInput.carrier_exact a D hz hq hF f hf e b hM N t Div Wlast hW hDiv C B hC hB).1
  have hs₀ := factorFree_mapBase_ne_zero (F := F) (q := q) s hs
  have hRatio : (C t : L)/(B t : L) = j₀ pA / j₀ pB := a.crossRatio D hz hq hF f hf _ _ hC hB
  have Hx (y : R) (hy : j₀ y ≠ 0) :=
    retainedS2_finite_cross_iff D N t Div Wlast hW e hDiv C B b pA pB hRatio s hs y hy
  constructor
  · rintro ⟨g,hg⟩
    have hfin (p : P) : preparedPrincipalFinite T p ≤ ord (g : L) p := by
      rw [← (show coverPrincipalFinsupp D g = T from hg)]
      exact le_rfl
    have hinf (j : Fin q) : preparedPrincipalInfinity T j ≤ coverInfinityOrder D j (g : L) := by
      rw [← (show coverPrincipalFinsupp D g = T from hg)]
      exact le_rfl
    obtain ⟨y,hy⟩ := a.carrier_clearsFinite D hz hq hF f hf e b hM N t Div Wlast hW hDiv C B hC hB g g.ne_zero hfin
    let rows := fun i : Fin q => (basis).repr y i
    have hrep : coverPolynomial F q s * (g : L) = coverNumerator F q rows := by
      rw [affineMonomialRows_value D.zeta hz hq hF y,hy]
      rfl
    have hbound := coverInfinity_numerator_degree_le D g s hs rows hrep (preparedPrincipalInfinity T) hinf
    let x := fun i : Fin q => fun k : Fin n => (rows i).coeff k.val
    let x₀ := aval (denseAffineRawPolynomial x)
    have hxy : x₀ = y := by
      apply (basis).equivFun.injective
      funext i
      change (basis).repr x₀ i = _
      rw [factorFree_numerator_read D hz hq hF x i]
      exact congrFun (multipliers_coeff_inverse (fun _ : Fin q => n) rows
        (fun i k hk => coeff_eq_zero_of_natDegree_lt ((hbound i).trans_lt (by dsimp [n] at hk; omega)))) i
    have hxy₀ : j₀ x₀ ≠ 0 := by rw [hxy,hy]; exact mul_ne_zero hs₀ g.ne_zero
    have hv : j₀ x₀ / algebraMap A₀ L s = (g : L) := by
      rw [hxy,hy,mul_comm, mul_div_cancel_right₀ _ hs₀]
    exact ⟨x,hxy₀,(Hx x₀ hxy₀).mp (hv.symm ▸ hfin),hv.symm ▸ hinf⟩
  · rintro ⟨x,hx,hfin,hinf⟩
    let y := aval (denseAffineRawPolynomial x)
    let g : Lˣ := Units.mk0 (j₀ y / algebraMap A₀ L s) (div_ne_zero hx hs₀)
    refine ⟨g,principal_of_effective_difference D T hdeg _ ?_⟩
    rintro (p | j)
    · exact (Hx y hx).mpr hfin p
    · exact hinf j

/-- Polynomial coefficient matrix of the common right-hand lattice in
all q finite equations. Its columns are s a σ(b_i), not corrected-ideal
columns supplied by another routine. -/
def retainedCrossMatrix (I : Ideal R) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I))
    (s : A₀) (a : R) : Matrix (Fin q) (Fin q) A₀ :=
  Matrix.of fun i j => (basis).repr ((algebraMap A₀ R s)*a*liftσ (b j).val) i

omit [FiniteDimensional (RatFunc K) L] in
theorem retainedCrossMatrix_mulVec (I : Ideal R) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I))
    (s : A₀) (a : R) (z : Fin q → A₀) : retainedCrossMatrix D hz hq hF I b s a *ᵥ z =
      (basis).equivFun ((algebraMap A₀ R s)*a*(∑ i, z i • liftσ (b i).val)) := by
  let c := (algebraMap A₀ R s)*a
  have H : c * (∑ i, z i • liftσ (b i).val) = ∑ i, z i • (c*liftσ (b i).val) := by
    rw [Finset.mul_sum]
    simp only [mul_smul_comm]
  have HS := map_sum (basis).equivFun.toLinearMap (fun i => z i • (c*liftσ (b i).val)) Finset.univ
  change (basis).equivFun (∑ i, z i • (c*liftσ (b i).val)) = ∑ i, (basis).equivFun (z i • (c*liftσ (b i).val)) at HS
  funext i
  change (∑ j, (basis).repr (c*liftσ (b j).val) i * z j) =
    (basis).equivFun (c*(∑ j, z j • liftσ (b j).val)) i
  rw [H,HS,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact mul_comm _ _

omit [FiniteDimensional (RatFunc K) L] in
theorem retainedCrossMatrix_det_ne_zero (I : Ideal R) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I))
    (s : A₀) (hs : s ≠ 0) (a : R) (ha : a ≠ 0) :
    (retainedCrossMatrix D hz hq hF I b s a).det ≠ 0 := by
  intro H
  obtain ⟨z,hz',H⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr H
  rw [retainedCrossMatrix_mulVec D hz hq hF I b,← (basis).equivFun.map_zero] at H
  have H := (basis).equivFun.injective H
  have hsc : algebraMap A₀ R s ≠ 0 := by
    intro Hs
    apply factorFree_mapBase_ne_zero (F := F) (q := q) s hs
    rw [IsScalarTower.algebraMap_apply A₀ R L,Hs,map_zero]
  have H0 := (mul_eq_zero.mp H).resolve_left (mul_ne_zero hsc ha)
  have E : (b.equivFun.symm z).val = ∑ i, z i • (b i).val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.equivFun_symm_apply z)
  have Hz : liftσ (b.equivFun.symm z).val = 0 := by rw [E,map_sum]; simpa only [map_smul] using H0
  have Hzero : (b.equivFun.symm z).val = 0 := (map_eq_zero_iff _ (AlgEquiv.injective liftσ)).mp Hz
  exact hz' (b.equivFun.symm.injective ((Subtype.ext Hzero).trans b.equivFun.symm.map_zero.symm))

omit [FiniteDimensional (RatFunc K) L] in
/-- There is a uniform finite polynomial-coefficient box for each witness
block. `k` and `l` are any explicit upper bounds on the degrees of the
right matrix and the given left column, respectively. This bound does not
use a factoring or polynomial basis-normal-form algorithm. -/
theorem retainedCrossEquation_box (I : Ideal R) (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule I))
    (s : A₀) (hs : s ≠ 0) (a : R) (ha : a ≠ 0) (y : R) (k l : ℕ)
    (hM : ∀ i j, (retainedCrossMatrix D hz hq hF I b s a i j).natDegree ≤ k)
    (hy : ∀ i, ((basis).repr y i).natDegree ≤ l) :
    (∃ z : Fin q → A₀, y = (algebraMap A₀ R s)*a*(∑ i, z i • liftσ (b i).val)) ↔
    ∃ z : Fin q → Fin (l+(q-1)*k+1) → K,
      y = (algebraMap A₀ R s)*a*(∑ i, denseCertificatePolynomial (z i) • liftσ (b i).val) := by
  constructor
  · rintro ⟨z,hz'⟩
    have HM : retainedCrossMatrix D hz hq hF I b s a *ᵥ z = (basis).equivFun y := by
      rw [retainedCrossMatrix_mulVec D hz hq hF I b s a,← hz']
    let t := fun i : Fin q => fun j : Fin (l+(q-1)*k+1) => (z i).coeff j.val
    have H (i : Fin q) : denseCertificatePolynomial (t i) = z i := by
      apply congrFun (multipliers_coeff_inverse (fun _ : Fin q => l+(q-1)*k+1) z ?_)
      intro i j hj
      by_cases hi : z i = 0
      · simp [hi]
      · apply coeff_eq_zero_of_natDegree_lt
        have hs' := multiplier_uniform_natDegree_add_det_le _ k l hM
          (retainedCrossMatrix_det_ne_zero D hz hq hF I b s hs a ha) z _ HM hy i hi
        simp only [Fintype.card_fin] at hs'
        omega
    exact ⟨t,by simpa only [H] using hz'⟩
  · rintro ⟨z,h⟩
    exact ⟨fun i => denseCertificatePolynomial (z i),h⟩

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The basis packets are literal affine ring elements; this connects the
original represented ideal basis, rather than a new proposal, to products. -/
theorem retainedFactorFree_column_value (a : RetainedDownstairsInput K q) (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (a.finiteBasis i j)) =
      affineIdealMatrix D.zeta hz hq hF b) (j : Fin q) :
    aval (denseAffineRawPolynomial (fun i => a.finiteBasis i j)) = (b j).val := by
  apply (basis).equivFun.injective
  funext i
  change (basis).repr _ i = _
  rw [factorFree_numerator_read D hz hq hF,Module.Basis.equivFun_apply]
  simpa only [Matrix.of_apply,affineIdealMatrix,LinearMap.toMatrix_apply,Submodule.subtype_apply] using
    congrArg (fun M : Matrix (Fin q) (Fin q) A₀ => M i j) hM


omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedCrossLeft_natDegree_le {v n : ℕ} (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (a.finiteBasis i j)) =
      affineIdealMatrix D.zeta hz hq hF b) (x : Fin q → Fin n → K) (j i : Fin q) :
    ((basis).repr (aval (denseAffineRawPolynomial (a.crossDenominator f))*
      aval (denseAffineRawPolynomial x)*(b j).val) i).natDegree ≤ retainedCrossLeftWidth v n a := by
  let w := (a.infinityCorrection.denWidth + (a.reductionCorrection.numWidth+v))+(n+v)
  let U := denseAffinePacketMul (w := w) f (a.crossDenominator f) x
  let T := denseAffinePacketMul (w := w+(a.basisWidth+v)) f U (fun i => a.finiteBasis i j)
  have hU := denseAffinePacketMul_value D.zeta hz hq hF f hf (w := w) le_rfl (a.crossDenominator f) x
  have hT := denseAffinePacketMul_value D.zeta hz hq hF f hf (w := w+(a.basisWidth+v)) le_rfl U
    (fun i => a.finiteBasis i j)
  have H (r : Fin q) : (basis).repr (aval (denseAffineRawPolynomial T)) r =
      denseCertificatePolynomial (T r) := factorFree_numerator_read D hz hq hF T r
  change _ ≤ w+(a.basisWidth+v)
  change aval (denseAffineRawPolynomial T) = _ at hT
  rw [retainedFactorFree_column_value D hz hq hF a e b hM j,show aval (denseAffineRawPolynomial U) = _ from hU] at hT
  rw [← hT,H]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right (not_lt_of_ge hk.le)]

/-- A common degree bound for all entries of the one right-hand matrix. -/
def retainedCrossRightEntryDegree (M : Matrix (Fin q) (Fin q) A₀) : ℕ :=
  Finset.univ.sup fun ij : Fin q × Fin q => (M ij.1 ij.2).natDegree

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedCrossRightEntryDegree_le (M : Matrix (Fin q) (Fin q) A₀) (i j : Fin q) :
    (M i j).natDegree ≤ retainedCrossRightEntryDegree M :=
  Finset.le_sup (f := fun ij : Fin q × Fin q => (M ij.1 ij.2).natDegree) (Finset.mem_univ (i,j))

end
end PrimeFieldFactorization.RiemannRoch
