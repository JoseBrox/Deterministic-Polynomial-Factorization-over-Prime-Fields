module

public import FactorizationAlgebra.RetainedPrimeGeneration
public import FactorizationAlgebra.PrincipalBaseDegree

/-! Compute the corrected finite exponents from signed place coefficients
and the actual ramification indices. Complete input labels include every
place over an active downstairs denominator factor. This is not a
procedure for discovering or factoring omitted fibre places. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v : ℕ}

section Geometry

open scoped Classical

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

local instance correctedExponentDedekind : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance correctedExponentFraction : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem correctedBaseIrreducible (p : P) : Irreducible (affinePrimeBasePolynomial p) := by
  have H := affinePrimeBasePolynomial_monic p
  have hp : (Ideal.span {affinePrimeBasePolynomial p}).IsPrime := by
    rw [affinePrimeBasePolynomial_span]
    infer_instance
  exact ((Ideal.span_singleton_prime H.ne_zero).mp hp).irreducible

/-- The order of a pulled back monic downstairs prime is its actual
ramification index at every place in its fibre and zero elsewhere. -/
theorem affineCanonicalBase_order (p r : P) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (affinePrimeBasePolynomial p)) r =
      if affinePrimeBasePolynomial p = affinePrimeBasePolynomial r then
        (r.asIdeal.ramificationIdx K[X] : ℤ)
      else 0 := by
  classical
  let g := affinePrimeBasePolynomial p
  let : Fact (Irreducible g) := ⟨correctedBaseIrreducible p⟩
  have H : r.asIdeal.under K[X] = affineBaseIdeal g ↔
      affinePrimeBasePolynomial p = affinePrimeBasePolynomial r := by
    rw [← affinePrimeBasePolynomial_span r]
    constructor
    · intro h
      exact eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p)
        (affinePrimeBasePolynomial_monic r) (Ideal.span_singleton_eq_span_singleton.mp h.symm)
    · intro h
      change Ideal.span {affinePrimeBasePolynomial r} = Ideal.span {affinePrimeBasePolynomial p}
      rw [h]
  by_cases hr : affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
  · have hL : r.asIdeal.LiesOver (affineBaseIdeal g) := ⟨(H.mpr hr).symm⟩
    let r₀ : (affineBaseIdeal g).primesOver B := ⟨r.asIdeal, r.isPrime,hL⟩
    have H₀ := affineBase_order_eq_ramification (F := F) (q := q) g r₀
    rw [show affinePrimeOverBase g r₀ = r from HeightOneSpectrum.ext rfl] at H₀
    rw [ite_eq_left hr,IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    exact H₀
  · have H₀ := affineBase_order_eq_zero_of_notMem g r
      (fun h => hr (H.mp ((affineBase_mem_iff_under g r).mp h)))
    rw [ite_eq_right hr,IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    exact H₀

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineCorrectedBase_ne_zero {g : K[X]} (hg : g ≠ 0) :
    algebraMap K[X] L g ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr (RatFunc.algebraMap_ne_zero hg)

private theorem affineCorrectedBase_order_mul (r : P) {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (a*b)) r =
      coverAffinePrincipalCoeff F q (algebraMap K[X] L a) r +
        coverAffinePrincipalCoeff F q (algebraMap K[X] L b) r := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,map_mul,WithZero.log_mul
    ((map_ne_zero (r.valuation L)).mpr (affineCorrectedBase_ne_zero ha))
    ((map_ne_zero (r.valuation L)).mpr (affineCorrectedBase_ne_zero hb)),neg_add]

private theorem affineCorrectedBase_order_pow (r : P) (a : K[X]) (k : ℕ) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (a^k)) r =
      (k : ℤ) * coverAffinePrincipalCoeff F q (algebraMap K[X] L a) r := by
  unfold coverAffinePrincipalCoeff
  rw [map_pow,map_pow,WithZero.log_pow]
  simp

private theorem affineCorrectedBase_order_prod {I : Type*} (r : P) (s : Finset I)
    (f : I → K[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (∏ i ∈ s, f i)) r =
      ∑ i ∈ s, coverAffinePrincipalCoeff F q (algebraMap K[X] L (f i)) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverAffinePrincipalCoeff]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hs (j : I) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [affineCorrectedBase_order_mul r (hf i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hs),ih hs]

noncomputable def signedFiniteNegative (S : P →₀ ℤ) : P →₀ ℕ :=
  S.mapRange (fun z => (-z).toNat) (by simp)

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem signedFiniteNegative_apply (S : P →₀ ℤ) (p : P) :
    signedFiniteNegative S p = (-S p).toNat := by rw [signedFiniteNegative,Finsupp.mapRange_apply]

/-- Every place sees the same sum of negative denominator powers for
its monic downstairs polynomial, multiplied by its own ramification. -/
theorem correctedAffineExponent_grouped (S : P →₀ ℤ) (r : P) :
    let neg := signedFiniteNegative S
    correctedAffineExponent S r =
      (S r + (r.asIdeal.ramificationIdx K[X] : ℤ) *
        ∑ p ∈ neg.support, if affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
          then (neg p : ℤ) else 0).toNat := by
  classical
  let neg := signedFiniteNegative S
  have E : affineNegativeDenominator S = affineBaseDenominator neg := rfl
  have H := correctedAffineExponent_eq S r
  rw [E,affineBaseDenominator,
    affineCorrectedBase_order_prod r _ _ (fun p _ =>
      ((affinePrimeBasePolynomial_monic p).pow (neg p)).ne_zero)] at H
  simp_rw [affineCorrectedBase_order_pow,affineCanonicalBase_order] at H
  change correctedAffineExponent S r = _
  apply_fun Int.toNat at H
  rw [Int.toNat_natCast] at H
  rw [H]
  congr 1
  rw [add_comm,Finset.mul_sum]
  apply congrArg (fun z : ℤ => S r + z)
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact mul_comm _ _
  · simp

/-- A sufficient candidate list condition for the *entire* corrected
effective support, not just for original nonzero signed places. -/
theorem correctedAffineSupport_of_complete_fibres (S : P →₀ ℤ) (ps : List P)
    (hs : ∀ p ∈ S.support, p ∈ ps)
    (hf : ∀ p r, S p < 0 → affinePrimeBasePolynomial p = affinePrimeBasePolynomial r → r ∈ ps) :
    ∀ r ∈ (correctedAffineExponent S).support, r ∈ ps := by
  classical
  intro r hr
  by_contra hn
  have hz : S r = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (hs r h))
  have hs₀ : (∑ p ∈ (signedFiniteNegative S).support,
      if affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
      then (signedFiniteNegative S p : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    by_cases h : affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
    · have hp₀ := Finsupp.mem_support_iff.mp hp
      rw [signedFiniteNegative_apply] at hp₀
      have hp₁ : S p < 0 := by omega
      exact False.elim (hn (hf p r hp₁ h))
    · rw [ite_eq_right h]
  exact (Finsupp.mem_support_iff.mp hr) (by rw [correctedAffineExponent_grouped,hz,hs₀,mul_zero,add_zero]; rfl)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineCanonicalBase_eq_iff_under (p r : P) :
    affinePrimeBasePolynomial p = affinePrimeBasePolynomial r ↔
      p.asIdeal.under K[X] = r.asIdeal.under K[X] := by
  rw [← affinePrimeBasePolynomial_span p, ← affinePrimeBasePolynomial_span r]
  constructor
  · intro h
    rw [h]
  · intro h
    exact eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p)
      (affinePrimeBasePolynomial_monic r) (Ideal.span_singleton_eq_span_singleton.mp h)

/-- The extra fibre coverage is genuinely necessary for zero signed
entries: precisely those over an active denominator factor enter the
corrected support. -/
theorem correctedAffineSupport_zeroSigned_iff (S : P →₀ ℤ) (r : P) (hr : S r = 0) :
    r ∈ (correctedAffineExponent S).support ↔
      ∃ p, S p < 0 ∧ affinePrimeBasePolynomial p = affinePrimeBasePolynomial r := by
  let neg := signedFiniteNegative S
  have E : affineNegativeDenominator S = affineBaseDenominator neg := rfl
  have H := correctedAffineExponent_eq S r
  rw [hr,add_zero,E] at H
  have HN (p : P) : p ∈ neg.support ↔ S p < 0 := by
    change p ∈ (signedFiniteNegative S).support ↔ _
    rw [Finsupp.mem_support_iff,signedFiniteNegative_apply]
    omega
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hh
    have H0 := (affineBaseDenominator_order_eq_zero_iff neg r).mpr (fun p hp he =>
      hh ⟨p,(HN p).mp hp,(affineCanonicalBase_eq_iff_under p r).mpr he.symm⟩)
    exact h (by exact_mod_cast (H.trans H0))
  · rintro ⟨p,hp,he⟩ H0
    have HZ : coverAffinePrincipalCoeff F q (algebraMap K[X] L (affineBaseDenominator neg)) r = 0 := by
      rw [← H,H0,Nat.cast_zero]
    exact (affineBaseDenominator_order_eq_zero_iff neg r).mp HZ p ((HN p).mpr hp)
      ((affineCanonicalBase_eq_iff_under p r).mp he).symm

end Geometry

section Runtime

variable [DecidableEq K]

/-- Downstairs polynomial equality on bounded dense coefficient rows;
zero padding and unequal allocated widths do not affect grouping. -/
def retainedDownstairsSame {u v : ℕ} (a : Fin u → K) (b : Fin v → K) : Bool :=
  decide (∀ k : Fin (max u v), denseCertificateRead a k.val = denseCertificateRead b k.val)

theorem retainedDownstairsSame_exact {u v : ℕ} (a : Fin u → K) (b : Fin v → K) :
    retainedDownstairsSame a b = true ↔ denseCertificatePolynomial a = denseCertificatePolynomial b := by
  constructor
  · intro h
    have H := of_decide_eq_true h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
    by_cases hk : k < max u v
    · exact H ⟨k,hk⟩
    · have hu : ¬ k<u := by omega
      have hv : ¬ k<v := by omega
      simp [denseCertificateRead,hu,hv]
  · intro h
    apply decide_eq_true
    intro k
    have H := congrArg (fun p : K[X] => p.coeff k.val) h
    rwa [denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff] at H

/-- Runtime signed input: the corrected exponent is not a field. -/
structure RetainedSignedPrime (K : Type) (q : ℕ) where
  baseWidth : ℕ
  lowerWidth : ℕ
  degree : ℕ
  base : Fin baseWidth → K
  lower : Fin degree → Fin lowerWidth → K
  signed : ℤ
  ramification : ℕ

def RetainedSignedPrime.withExponent (p : RetainedSignedPrime K q) (e : ℕ) : RetainedPrimeFactor K q :=
  ⟨p.baseWidth,p.lowerWidth,p.degree,p.base,p.lower,p.signed,e⟩

def retainedSignedGroupNeg (xs : List (RetainedSignedPrime K q)) (p : RetainedSignedPrime K q) : ℕ :=
  (xs.map (fun x => if retainedDownstairsSame x.base p.base then (-x.signed).toNat else 0)).sum

def retainedSignedPrimeCompile (xs : List (RetainedSignedPrime K q)) (p : RetainedSignedPrime K q) :
    RetainedPrimeFactor K q :=
  p.withExponent (p.signed + ((p.ramification * retainedSignedGroupNeg xs p : ℕ) : ℤ)).toNat

structure RetainedSignedInput (K : Type) (q : ℕ) where
  places : List (RetainedSignedPrime K q)
  req : Fin q → ℤ

def RetainedSignedInput.compile (S : RetainedSignedInput K q) : RetainedGeneratedInput K q :=
  ⟨S.places.map (retainedSignedPrimeCompile S.places),S.req⟩

end Runtime

section Authenticated

open scoped Classical

variable [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- A signed input tag authenticates the originally represented prime
and its ramification index. No corrected exponent or aggregate ideal
packet is an authentication hypothesis. -/
structure RetainedSignedPrime.Authentic (a : RetainedSignedPrime K q)
    (p : P) (W : SplitCoverDivisor F q) : Prop where
  downstairs : denseCertificatePolynomial a.base = affinePrimeBasePolynomial p
  fibreIrreducible : Irreducible (a.withExponent 0).residueFactor
  fibreDvd : (a.withExponent 0).residueFactor ∣
    (equation F q).map (AdjoinRoot.mk (a.withExponent 0).scalar.value)
  centre :
    let _ : Fact (Irreducible (a.withExponent 0).scalar.value) :=
      ⟨by
        change Irreducible (denseCertificatePolynomial a.base)
        rw [downstairs]
        exact correctedBaseIrreducible p⟩
    RingHom.ker (affineFiberResidue D.zeta hz hq hF (AdjoinRoot.mk (a.withExponent 0).scalar.value)
      (a.withExponent 0).residueFactor fibreDvd) = p.asIdeal
  signed : a.signed = preparedPrincipalFinite W p
  ramification : a.ramification = p.asIdeal.ramificationIdx K[X]

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedNegSupport_in (S : P →₀ ℤ) (ps : List P)
    (hs : ∀ p ∈ S.support, p ∈ ps) :
    ∀ p ∈ (signedFiniteNegative S).support, p ∈ ps := by
  intro p hp
  apply hs p
  apply Finsupp.mem_support_iff.mpr
  intro h
  have E := Finsupp.mem_support_iff.mp hp
  rw [signedFiniteNegative_apply,h] at E
  exact E rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The arithmetic scan of the finite input list equals the geometric
finite sum over just the negative support, even with zero entries
and zero-padded representations of one downstairs polynomial. -/
theorem retainedSignedGroupNeg_exact (W : SplitCoverDivisor F q)
    (ps : List P) (hn : ps.Nodup) (hs : ∀ p ∈ (preparedPrincipalFinite W).support, p ∈ ps)
    (x : P → RetainedSignedPrime K q)
    (ha : ∀ p ∈ ps, RetainedSignedPrime.Authentic D hz hq hF (x p) p W)
    (r : P) (hr : r ∈ ps) :
    (retainedSignedGroupNeg (ps.map x) (x r) : ℤ) =
      ∑ p ∈ (signedFiniteNegative (preparedPrincipalFinite W)).support,
        if affinePrimeBasePolynomial p = affinePrimeBasePolynomial r then
          (signedFiniteNegative (preparedPrincipalFinite W) p : ℤ) else 0 := by
  classical
  let S := preparedPrincipalFinite W
  let neg := signedFiniteNegative S
  unfold retainedSignedGroupNeg
  rw [List.map_map, ← List.sum_toFinset _ hn,Nat.cast_sum]
  calc
    _ = ∑ p ∈ ps.toFinset, if affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
        then (neg p : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hb := ha p (List.mem_toFinset.mp hp)
      have hr₀ := ha r hr
      have E : retainedDownstairsSame (x p).base (x r).base = true ↔
          affinePrimeBasePolynomial p = affinePrimeBasePolynomial r := by
        rw [retainedDownstairsSame_exact,hb.downstairs,hr₀.downstairs]
      by_cases h : affinePrimeBasePolynomial p = affinePrimeBasePolynomial r
      · simp only [Function.comp_apply,E.mpr h,ite_true,h]
        rw [signedFiniteNegative_apply,hb.signed]
      · have hb₀ : ¬ retainedDownstairsSame (x p).base (x r).base = true := fun hh => h (E.mp hh)
        simp [hb₀,h]
    _ = _ := by
      symm
      apply Finset.sum_subset (fun p hp => List.mem_toFinset.mpr (retainedNegSupport_in S ps hs p hp))
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp]
      simp

/-- At each supplied place, compute the exact corrected effective
exponent instead of asking the caller to supply it. -/
theorem retainedSignedPrimeCompile_exact (W : SplitCoverDivisor F q)
    (ps : List P) (hn : ps.Nodup) (hs : ∀ p ∈ (preparedPrincipalFinite W).support, p ∈ ps)
    (x : P → RetainedSignedPrime K q)
    (ha : ∀ p ∈ ps, RetainedSignedPrime.Authentic D hz hq hF (x p) p W)
    (p : P) (hp : p ∈ ps) :
    (retainedSignedPrimeCompile (ps.map x) (x p)).effective =
      correctedAffineExponent (preparedPrincipalFinite W) p := by
  have auth := ha p hp
  change ((x p).signed + ((x p).ramification * retainedSignedGroupNeg (ps.map x) (x p) : ℕ)).toNat = _
  rw [Nat.cast_mul, auth.signed, auth.ramification, retainedSignedGroupNeg_exact D hz hq hF W ps hn hs x ha p hp,
    correctedAffineExponent_grouped]
  apply congrArg Int.toNat
  apply congrArg (fun z : ℤ => preparedPrincipalFinite W p +
    (p.asIdeal.ramificationIdx K[X] : ℤ) * z)
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : affinePrimeBasePolynomial r = affinePrimeBasePolynomial p <;> simp [h]

theorem retainedSignedPrimeCompile_authentic (W : SplitCoverDivisor F q)
    (ps : List P) (hn : ps.Nodup) (hs : ∀ p ∈ (preparedPrincipalFinite W).support, p ∈ ps)
    (x : P → RetainedSignedPrime K q)
    (ha : ∀ p ∈ ps, RetainedSignedPrime.Authentic D hz hq hF (x p) p W)
    (p : P) (hp : p ∈ ps) :
    RetainedPrimeFactor.Authentic D.zeta hz hq hF (retainedSignedPrimeCompile (ps.map x) (x p)) p W := by
  have h := ha p hp
  exact ⟨h.downstairs,h.fibreIrreducible,h.fibreDvd,h.centre,h.signed,
    retainedSignedPrimeCompile_exact D hz hq hF W ps hn hs x ha p hp⟩

/-- Complete actual signed input. The second support condition is needed
even when an extra place in the active fibre has original coefficient
zero. It cannot be replaced by only covering the signed support. -/
def RetainedSignedInput.Authentic (A : RetainedSignedInput K q) (W : SplitCoverDivisor F q) : Prop :=
  A.req = preparedPrincipalInfinity W ∧
  ∃ (ps : List P) (x : P → RetainedSignedPrime K q),
    A.places = ps.map x ∧ ps.Nodup ∧
    (∀ p ∈ (preparedPrincipalFinite W).support, p ∈ ps) ∧
    (∀ p r, preparedPrincipalFinite W p < 0 →
      affinePrimeBasePolynomial p = affinePrimeBasePolynomial r → r ∈ ps) ∧
    ∀ p ∈ ps, RetainedSignedPrime.Authentic D hz hq hF (x p) p W

/-- Both support obligations and every corrected exponent certificate
needed by the packet producer follow from the signed input evidence. -/
theorem RetainedSignedInput.Authentic.compile (A : RetainedSignedInput K q) (W : SplitCoverDivisor F q)
    (auth : RetainedSignedInput.Authentic D hz hq hF A W) :
    RetainedGeneratedInput.Authentic hq hF D hz A.compile W := by
  obtain ⟨hreq,ps,x,hx,hn,hs,hfib,ha⟩ := auth
  let x' := fun p => retainedSignedPrimeCompile (ps.map x) (x p)
  refine ⟨hreq,ps,x',?_,hn,correctedAffineSupport_of_complete_fibres _ ps hs hfib,?_,?_⟩
  · change A.places.map (retainedSignedPrimeCompile A.places) = ps.map x'
    rw [hx,List.map_map]
    rfl
  · exact retainedNegSupport_in _ ps hs
  · exact retainedSignedPrimeCompile_authentic D hz hq hF W ps hn hs x ha

/-- Runtime compiler and search for all supplied signed levels. -/
def runRetainedJointFromSignedPrimes (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedSignedInput K q) (N : ℕ) :
    Option (JointRetainedSelected (fun t => (A t).compile.level f)) :=
  runRetainedJointFromPrimes d ζ f (fun t => (A t).compile) N

/-- The signed-prime input is enough for the actual retained binary run:
computed exponents, generators, and both computed scalars are the
ones used by the same-vector normalized S2 witness. -/
theorem runRetainedJointFromSignedPrimes_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedSignedInput K q)
    (auth : ∀ t < N, RetainedSignedInput.Authentic D hz hq hF (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJointFromSignedPrimes d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      let r := retainedJointRows Crows Brows v
      let p := retainedCircuitRows F q r
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) :=
  runRetainedJointFromPrimes_exact hq hF D hz N divisors Wlast hW correction hD Cval Bval
    Crows Brows hC hB f hf (fun t => (A t).compile)
    (fun t ht => RetainedSignedInput.Authentic.compile D hz hq hF (A t) _ (auth t ht))

end Authenticated

end PrimeFieldFactorization.RiemannRoch
