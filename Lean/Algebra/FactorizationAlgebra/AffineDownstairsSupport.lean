module

public import FactorizationAlgebra.AffinePrimeProductStage
public import FactorizationAlgebra.RetainedResidueRoot
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Project compact represented affine support downstairs, without first
factoring the finite divisor. The determinant is a support carrier and not
itself a list of irreducibles, and the dense determinant here is a reference,
not the paper's fast determinant or polynomial-ideal tariff. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d w : ℕ}

section Semantic
noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R

local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A (RatFunc K) L
local instance : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
local instance : Module.Finite A R := IsIntegralClosure.finite A (RatFunc K) L R

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "basis" => affineMonomialBasis (F := F) ζ hz hq hF

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The determinant times every ambient element lies in the column ideal.
This only needs the exact column span, not a basis shape or a factoring of I. -/
theorem affineSpanDet_mul_mem (I : Ideal R) (M : Matrix (Fin q) (Fin q) A)
    (hM : ∀ a : R, a ∈ I ↔ ∃ z, M *ᵥ z = (basis).equivFun a) (a : R) :
    algebraMap A R M.det * a ∈ I := by
  apply (hM _).mpr
  refine ⟨M.cramer ((basis).equivFun a),?_⟩
  rw [Matrix.mulVec_cramer,← Algebra.smul_def,map_smul]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Literal divisibility downstairs is membership of the base scalar at the
actual place; the index is its monic generator, not an arbitrary associate. -/
theorem downstairs_dvd_iff_mem (p : P) (c : A) :
    affinePrimeBasePolynomial p ∣ c ↔ algebraMap A R c ∈ p.asIdeal := by
  rw [← Ideal.mem_span_singleton,affinePrimeBasePolynomial_span]
  rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Every place containing the authenticated column ideal lies above a
factor of its determinant. -/
theorem affineSpanDet_dvd_of_le (I : Ideal R) (M : Matrix (Fin q) (Fin q) A)
    (hM : ∀ a : R, a ∈ I ↔ ∃ z, M *ᵥ z = (basis).equivFun a) (p : P) (hIp : I ≤ p.asIdeal) :
    affinePrimeBasePolynomial p ∣ M.det := by
  apply (downstairs_dvd_iff_mem p M.det).mpr
  exact hIp (by simpa using affineSpanDet_mul_mem ζ hz hq hF I M hM (1 : R))

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- If the determinant vanishes modulo an irreducible π, the sum of the
column ideal and (π) is proper. Otherwise the reduced matrix has a right
inverse: lift each ambient basis column and discard its π-multiple. -/
private theorem affineSpanDet_sup_ne_top (I : Ideal R) (M : Matrix (Fin q) (Fin q) A)
    (hM : ∀ a : R, a ∈ I ↔ ∃ z, M *ᵥ z = (basis).equivFun a) (π : A)
    (hp : Irreducible π) (hdiv : π ∣ M.det) :
    I ⊔ Ideal.span {algebraMap A R π} ≠ ⊤ := by
  intro H
  let θ := AdjoinRoot.mk π
  let : Fact (Irreducible π) := ⟨hp⟩
  have he (j : Fin q) : ∃ a : R, a ∈ I ∧ ∃ c : R,
      a + algebraMap A R π * c = basis j := by
    have H' : basis j ∈ I ⊔ Ideal.span {algebraMap A R π} := by rw [H]; trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp H'
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hb
    exact ⟨a,ha,c,by rw [mul_comm (algebraMap A R π) c,hc]; exact hab⟩
  choose a ha c hc using he
  choose z hz' using fun j => (hM (a j)).mp (ha j)
  let U : Matrix (Fin q) (Fin q) A := fun i j => z j i
  have hentry (i j : Fin q) : (M*U) i j + π * (basis).equivFun (c j) i = (1 : Matrix (Fin q) (Fin q) A) i j := by
    have H' := congrArg (fun x : R => (basis).equivFun x i) (hc j)
    change ((basis).equivFun (a j + algebraMap A R π * c j)) i = (basis).equivFun (basis j) i at H'
    rw [← Algebra.smul_def,map_add,map_smul] at H'
    change (basis).equivFun (a j) i + π * (basis).equivFun (c j) i = _ at H'
    rw [← hz' j] at H'
    rw [Module.Basis.equivFun_self] at H'
    change (∑ x, M i x * U x j) + π * (basis).equivFun (c j) i = _
    simpa [U,Matrix.mulVec,dotProduct,Matrix.one_apply,eq_comm (a := i) (b := j)] using H'
  have hMU : θ.mapMatrix (M*U) = 1 := by
    ext i j
    have HH := congrArg θ (hentry i j)
    simpa [Matrix.one_apply,apply_ite,θ] using HH
  have hInv : θ.mapMatrix M * θ.mapMatrix U = 1 := by
    simpa using hMU
  have hh := congrArg Matrix.det hInv
  rw [Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,Matrix.det_one,
    AdjoinRoot.mk_eq_zero.mpr hdiv,zero_mul] at hh
  exact zero_ne_one hh

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- All and only irreducible factors of the determinant are downstairs
contractions of primes containing the authenticated ideal. -/
theorem affineSpanDet_factor_iff (I : Ideal R) (M : Matrix (Fin q) (Fin q) A)
    (hM : ∀ a : R, a ∈ I ↔ ∃ z, M *ᵥ z = (basis).equivFun a) (π : A)
    (hm : π.Monic) (hp : Irreducible π) :
    π ∣ M.det ↔ ∃ p : P, I ≤ p.asIdeal ∧ affinePrimeBasePolynomial p = π := by
  constructor
  · intro hd
    let J : Ideal R := Ideal.span {algebraMap A R π}
    obtain ⟨m,hm',hmJ⟩ := Ideal.exists_le_maximal (I ⊔ J)
      (affineSpanDet_sup_ne_top ζ hz hq hF I M hM π hp hd)
    have hpM : algebraMap A R π ∈ m := hmJ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hm0 : m ≠ ⊥ := by
      intro h
      rw [h,Ideal.mem_bot] at hpM
      have E := congrArg (algebraMap R L) hpM
      rw [map_zero,← IsScalarTower.algebraMap_apply] at E
      rw [IsScalarTower.algebraMap_apply A (RatFunc K) L] at E
      exact RatFunc.algebraMap_ne_zero (x := π) hp.ne_zero
        ((map_eq_zero_iff _ (algebraMap (RatFunc K) L).injective).mp E)
    let p : P := ⟨m,hm'.isPrime,hm0⟩
    have hπ : Ideal.span {π} ≤ p.asIdeal.under A := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hpM
    have hmm : (Ideal.span {π}).IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hm.ne_zero).mp hp
    have hEq : Ideal.span {π} = p.asIdeal.under A := by
      apply hmm.eq_of_le _ hπ
      let : p.asIdeal.IsPrime := p.isPrime
      exact (inferInstance : (p.asIdeal.under A).IsPrime).ne_top'
    have hEq' := (affinePrimeBasePolynomial_span p).trans hEq.symm
    exact ⟨p,le_sup_left.trans hmJ,Polynomial.eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p) hm
      (Ideal.span_singleton_eq_span_singleton.mp hEq')⟩
  · rintro ⟨p,hIp,rfl⟩
    exact affineSpanDet_dvd_of_le ζ hz hq hF I M hM p hIp

/-- Exact projected support of the *actual* effective divisor from the
determinant of any genuine ideal basis. In particular no spurious
irreducible downstairs factors are introduced by this determinant. -/
theorem effectiveAffineBasis_det_factor_iff (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule (effectiveAffineIdeal e)))
    (π : A) (hm : π.Monic) (hp : Irreducible π) :
    π ∣ (affineIdealMatrix ζ hz hq hF b).det ↔
      ∃ p ∈ e.support, affinePrimeBasePolynomial p = π := by
  rw [affineSpanDet_factor_iff ζ hz hq hF (effectiveAffineIdeal e) _ _ π hm hp]
  · simp_rw [← Ideal.dvd_iff_le,effectiveAffineIdeal_prime_dvd_iff]
  · intro a
    rw [affineIdealMatrix_membership ζ hz hq hF b]
    constructor
    · rintro ⟨u,hu,_⟩
      exact ⟨u,hu⟩
    · rintro ⟨u,hu⟩
      refine ⟨u,hu,?_⟩
      intro v hv
      rw [affineIdealMatrix_mulVec ζ hz hq hF b u] at hu
      rw [affineIdealMatrix_mulVec ζ hz hq hF b v] at hv
      exact b.equivFun.symm.injective (Subtype.ext ((basis).equivFun.injective (hv.trans hu.symm)))

end
end Semantic

section Dense

/-- Reference determinant by first-row expansion, with every minor
materialized as a bounded coefficient word before it is read back.
It is not a fast implementation. -/
def affineSupportDet (w : ℕ) : (n : ℕ) →
    (Fin n → Fin n → Fin w → K) → Vector K (n*w+1)
  | 0, _ => Vector.ofFn (fun _ => 1)
  | n+1, M =>
    let minors := Vector.ofFn (fun j : Fin (n+1) =>
      affineSupportDet w n (fun i a => M i.succ (j.succAbove a)))
    Vector.ofFn fun k => ∑ j : Fin (n+1),
      (-1 : K) ^ j.val * denseAffineConvolution (M 0 j) (minors.get j).get k.val

private theorem affineSupportDet_convolution (a : Fin w → K) {u v : ℕ} (b : Fin u → K)
    (h : w+u ≤ v) :
    denseCertificatePolynomial (fun k : Fin v => denseAffineConvolution a b k.val) =
      denseCertificatePolynomial a * denseCertificatePolynomial b := by
  ext k
  rw [denseCertificatePolynomial_coeff,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (fun k : Fin v => denseAffineConvolution a b k.val) k =
    denseAffineConvolution a b k
  by_cases hk : k < v
  · rw [denseCertificateRead,dite_eq_left hk]
  · rw [denseCertificateRead,dite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h' : ij.1 < w
    · simp [denseCertificateRead,show ¬ ij.2 < u by omega]
    · simp [denseCertificateRead,h']

private theorem affineSupportDet_scale {u : ℕ} (a : Fin u → K) (c : K) :
    denseCertificatePolynomial (fun k => c * a k) = C c * denseCertificatePolynomial a := by
  ext k
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hk : k < u <;> simp [denseCertificateRead,hk]

private theorem affineSupportDet_sum {n u : ℕ} (a : Fin n → Fin u → K) :
    denseCertificatePolynomial (fun k => ∑ j, a j k) = ∑ j, denseCertificatePolynomial (a j) := by
  unfold denseCertificatePolynomial
  calc
    _ = ∑ i : Fin u, ∑ j : Fin n, monomial i.val (a j i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact map_sum (monomial i.val) (fun j => a j i) Finset.univ
    _ = _ := Finset.sum_comm

theorem affineSupportDet_value (n : ℕ) (M : Fin n → Fin n → Fin w → K) :
    denseCertificatePolynomial (affineSupportDet w n M).get =
      (Matrix.of fun i j => denseCertificatePolynomial (M i j)).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty]
    have E : (affineSupportDet w 0 M).get = fun _ => 1 := by
      funext i
      change (affineSupportDet w 0 M)[i.val] = 1
      simp [affineSupportDet]
    rw [E]
    ext k
    rw [denseCertificatePolynomial_coeff,denseCertificateRead,coeff_one]
    have H : 0 * w + 1 = 1 := by omega
    by_cases hk : k = 0
    · subst k
      rw [dite_eq_left (by omega),ite_eq_left rfl]
    · rw [dite_eq_right (by omega),ite_eq_right hk]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    have E : (affineSupportDet w (n+1) M).get = fun k => ∑ j : Fin (n+1),
        (-1 : K)^j.val * denseAffineConvolution (M 0 j)
          (affineSupportDet w n (fun i a => M i.succ (j.succAbove a))).get k.val := by
      funext k
      change (affineSupportDet w (n+1) M)[k.val] = _
      simp only [affineSupportDet,Vector.getElem_ofFn]
      apply Finset.sum_congr rfl
      intro j _
      have H : (Vector.ofFn (fun j : Fin (n+1) =>
          affineSupportDet w n (fun i a => M i.succ (j.succAbove a)))).get j =
          affineSupportDet w n (fun i a => M i.succ (j.succAbove a)) := by
        change (Vector.ofFn (fun j : Fin (n+1) =>
          affineSupportDet w n (fun i a => M i.succ (j.succAbove a))))[j.val] = _
        simp
      rw [H]
    rw [E,affineSupportDet_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [affineSupportDet_scale,affineSupportDet_convolution _ _ (by rw [Nat.succ_mul]; omega), ih, map_pow, map_neg, map_one]
    simp only [Matrix.of_apply,mul_assoc]
    rfl

end Dense
section Actual
noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q

local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A (RatFunc K) L
local instance : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "basis" => affineMonomialBasis (F := F) ζ hz hq hF

/-- Read the computed determinant of actual basis columns. No factorization
of the effective divisor is needed to evaluate this support carrier. -/
theorem affineSupportDet_effective_exact (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule (effectiveAffineIdeal e)))
    (M : Fin q → Fin q → Fin w → K)
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (M i j)) = affineIdealMatrix ζ hz hq hF b) :
    let c := denseCertificatePolynomial (affineSupportDet w q M).get
    c ≠ 0 ∧ ∀ π : A, π.Monic → Irreducible π →
      (π ∣ c ↔ ∃ p ∈ e.support, affinePrimeBasePolynomial p = π) := by
  dsimp only
  rw [affineSupportDet_value,hM]
  exact ⟨affineIdealMatrix_det_ne_zero ζ hz hq hF b, fun π hm hp =>
    effectiveAffineBasis_det_factor_iff ζ hz hq hF e b π hm hp⟩

omit [NeZero q] in
/-- The downstairs polynomial covers every finite place with nonzero
coefficient. Multiple places over the same base factor are permitted. -/
def DownstairsCovers (c : A) (W : V) : Prop :=
  ∀ p : P, W (.inl p) ≠ 0 → affinePrimeBasePolynomial p ∣ c

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem downstairs_irred (p : P) : Irreducible (affinePrimeBasePolynomial p) := by
  let : p.asIdeal.IsPrime := p.isPrime
  have H : (Ideal.span {affinePrimeBasePolynomial p}).IsPrime := by
    rw [affinePrimeBasePolynomial_span]
    infer_instance
  exact ((Ideal.span_singleton_prime (affinePrimeBasePolynomial_monic p).ne_zero).mp H).irreducible

theorem affineSupportDet_effective_covers (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule (effectiveAffineIdeal e)))
    (M : Fin q → Fin q → Fin w → K)
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (M i j)) = affineIdealMatrix ζ hz hq hF b)
    (W : V) (hW : ∀ p : P, W (.inl p) = (e p : ℤ)) :
    DownstairsCovers (denseCertificatePolynomial (affineSupportDet w q M).get) W := by
  intro p hp
  apply ((affineSupportDet_effective_exact ζ hz hq hF e b M hM).2 _
    (affinePrimeBasePolynomial_monic p) (downstairs_irred p)).mpr
  refine ⟨p,Finsupp.mem_support_iff.mpr ?_,rfl⟩
  intro H
  exact hp (by simp [hW,H])

end
end Actual

section PackedPrincipal

/-- Dense matrix of multiplication by a canonical Y packet, using the
existing materialized monic folds. No finite places need to be listed. -/
def affineSupportPrincipalMatrix {u v : ℕ} (f : Fin v → K) (a : Fin q → Fin u → K) :
    Fin q → Fin q → Fin (u+v) → K := fun i j => denseAffineFoldColumn f a j i

/-- The determinant packet for a represented principal affine element. -/
def affineSupportPrincipalDet {u v : ℕ} (f : Fin v → K) (a : Fin q → Fin u → K) :
    Vector K (q*(u+v)+1) := affineSupportDet (u+v) q (affineSupportPrincipalMatrix f a)

noncomputable section
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "A" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A (RatFunc K) L
local instance : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "basis" => affineMonomialBasis (F := F) D.zeta hz hq hF
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineSupportPrincipalMatrix_mulVec {u v : ℕ}
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (a : Fin q → Fin u → K)
    (z : Fin q → A) :
    (Matrix.of fun i j => denseCertificatePolynomial (affineSupportPrincipalMatrix f a i j)) *ᵥ z =
      (basis).equivFun (aval (denseAffineRawPolynomial a) * (basis).equivFun.symm z) := by
  let g := aval (denseAffineRawPolynomial a)
  funext i
  change (∑ j, denseCertificatePolynomial (affineSupportPrincipalMatrix f a i j) * z j) = _
  have H := (basis).equivFun_symm_apply z
  have E : g * (basis).equivFun.symm z = ∑ j, z j • ((basis) j * g) := by
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm,mul_comm g ((basis) j)]
  have Hsum := map_sum (basis).equivFun.toLinearMap
    (fun j => z j • ((basis) j * g)) Finset.univ
  change (basis).equivFun (∑ j, z j • ((basis) j * g)) = ∑ j, (basis).equivFun (z j • ((basis) j * g)) at Hsum
  rw [E,Hsum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [affineSupportPrincipalMatrix,denseAffineFoldColumn_repr D.zeta hz hq hF f hf le_rfl,map_smul]
  change _ = z j * _
  rw [mul_comm]
  rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineSupportPrincipalMatrix_spans {u v : ℕ}
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (a : Fin q → Fin u → K)
    (x : R) :
    x ∈ Ideal.span {aval (denseAffineRawPolynomial a)} ↔
      ∃ z, (Matrix.of fun i j => denseCertificatePolynomial (affineSupportPrincipalMatrix f a i j)) *ᵥ z =
        (basis).equivFun x := by
  simp_rw [affineSupportPrincipalMatrix_mulVec D hz hq hF f hf a, (basis).equivFun.injective.eq_iff,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(basis).equivFun y,?_⟩
    rw [LinearEquiv.symm_apply_apply,mul_comm]
    exact hy
  · rintro ⟨z,hz'⟩
    exact ⟨(basis).equivFun.symm z,(mul_comm _ _).trans hz'⟩

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Candidate factors for a principal packet, with no spurious primes
beyond actual zeros of the element over that downstairs factor. -/
theorem affineSupportPrincipalDet_factor_iff {u v : ℕ}
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (a : Fin q → Fin u → K)
    (π : A) (hm : π.Monic) (hi : Irreducible π) :
    π ∣ denseCertificatePolynomial (affineSupportPrincipalDet f a).get ↔
      ∃ p : P, aval (denseAffineRawPolynomial a) ∈ p.asIdeal ∧ affinePrimeBasePolynomial p = π := by
  rw [affineSupportPrincipalDet,affineSupportDet_value,affineSpanDet_factor_iff D.zeta hz hq hF _ _
    (affineSupportPrincipalMatrix_spans D hz hq hF f hf a) π hm hi]
  simp only [Ideal.span_singleton_le_iff_mem]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineSupportPrincipalDet_ne_zero {u v : ℕ}
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (a : Fin q → Fin u → K)
    (ha : aval (denseAffineRawPolynomial a) ≠ 0) :
    denseCertificatePolynomial (affineSupportPrincipalDet f a).get ≠ 0 := by
  unfold affineSupportPrincipalDet
  rw [affineSupportDet_value]
  intro H
  obtain ⟨z,hz',H⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr H
  rw [affineSupportPrincipalMatrix_mulVec D hz hq hF f hf a,← (basis).equivFun.map_zero] at H
  have hz0 := (mul_eq_zero.mp ((basis).equivFun.injective H)).resolve_left ha
  exact hz' ((basis).equivFun.symm.injective (hz0.trans (basis).equivFun.symm.map_zero.symm))

include hz hq hF in
/-- Compute downstairs support from the *represented* principal fraction.
Taking determinants of the two affine elements separately prevents norm
cancellation across different places above the same base prime. Local
cancellation can still make this particular product an overestimate. -/
theorem affineSupportFraction_covers {u v s : ℕ}
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (num : Fin q → Fin u → K) (den : Fin q → Fin v → K) (g : Lˣ)
    (hg : (g : L) = correctionRowValue F q ⟨denseAffineRawPolynomial num,denseAffineRawPolynomial den⟩) :
    DownstairsCovers (denseCertificatePolynomial (affineSupportPrincipalDet f num).get *
      denseCertificatePolynomial (affineSupportPrincipalDet f den).get) (coverPrincipalFinsupp D g) := by
  let n := aval (denseAffineRawPolynomial num)
  let b := aval (denseAffineRawPolynomial den)
  have hval (a : K[X][X]) : algebraMap R L (aval a) = branchCoverMk F q a :=
    affineChartEquiv_value D.zeta hz hq hF _
  intro p hp
  by_contra hn
  have Hn : n ∉ p.asIdeal := by
    intro hm
    apply hn
    exact dvd_mul_of_dvd_left ((affineSupportPrincipalDet_factor_iff D hz hq hF f hf num _
      (affinePrimeBasePolynomial_monic p) (downstairs_irred p)).mpr ⟨p,hm,rfl⟩) _
  have Hb : b ∉ p.asIdeal := by
    intro hm
    apply hn
    exact dvd_mul_of_dvd_right ((affineSupportPrincipalDet_factor_iff D hz hq hF f hf den _
      (affinePrimeBasePolynomial_monic p) (downstairs_irred p)).mpr ⟨p,hm,rfl⟩) _
  have Vn := (p.valuation_eq_one_iff_notMem (K := L)).mpr Hn
  have Vb := (p.valuation_eq_one_iff_notMem (K := L)).mpr Hb
  apply hp
  change -WithZero.log (p.valuation L (g : L)) = 0
  rw [hg,correctionRowValue,← hval,← hval,map_div₀]
  change -WithZero.log (p.valuation L (algebraMap R L n) / p.valuation L (algebraMap R L b)) = 0
  simp only [Vn,Vb,div_one,WithZero.log_one,neg_zero]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
include hz hq hF in
theorem affineSupportFraction_nonzero {u v s : ℕ}
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (num : Fin q → Fin u → K) (den : Fin q → Fin v → K) (g : Lˣ)
    (hg : (g : L) = correctionRowValue F q ⟨denseAffineRawPolynomial num,denseAffineRawPolynomial den⟩) :
    denseCertificatePolynomial (affineSupportPrincipalDet f num).get *
      denseCertificatePolynomial (affineSupportPrincipalDet f den).get ≠ 0 := by
  have hval (a : K[X][X]) : algebraMap R L (aval a) = branchCoverMk F q a :=
    affineChartEquiv_value D.zeta hz hq hF _
  have H (a : K[X][X]) (h : aval a = 0) : branchCoverMk F q a = 0 := by rw [← hval,h,map_zero]
  refine mul_ne_zero (affineSupportPrincipalDet_ne_zero D hz hq hF f hf num ?_)
    (affineSupportPrincipalDet_ne_zero D hz hq hF f hf den ?_)
  · intro hn
    exact g.ne_zero (by rw [hg,correctionRowValue,H _ hn,zero_div])
  · intro hn
    exact g.ne_zero (by rw [hg,correctionRowValue,H _ hn,div_zero])

end
end PackedPrincipal

section RetainedSupport
noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "BasePoly" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem DownstairsCovers.enlarge {c e : BasePoly} {U : V} (h : DownstairsCovers c U) (hc : c ∣ e) :
    DownstairsCovers e U := fun p hp => (h p hp).trans hc

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem DownstairsCovers.subSame {c : BasePoly} {U W : V}
    (hU : DownstairsCovers c U) (hW : DownstairsCovers c W) : DownstairsCovers c (U-W) := by
  intro p hp
  by_contra hn
  have h₁ := not_not.mp (mt (hU p) hn)
  have h₂ := not_not.mp (mt (hW p) hn)
  apply hp
  change U (.inl p) - W (.inl p) = 0
  rw [h₁,h₂,sub_self]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem DownstairsCovers.sub {c e : BasePoly} {U W : V}
    (hU : DownstairsCovers c U) (hW : DownstairsCovers e W) : DownstairsCovers (c*e) (U-W) :=
  (hU.enlarge (dvd_mul_right c e)).subSame (hW.enlarge (dvd_mul_left e c))

variable (D : SplitKummerInfinityData F q d)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

omit [FiniteDimensional (RatFunc K) L] in
/-- The deck map moves upstairs places within the same downstairs fibre. -/
theorem affinePrimeBasePolynomial_deck (p : P) :
    affinePrimeBasePolynomial (coverGaloisPlacePullback (A := BasePoly)
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p) = affinePrimeBasePolynomial p := by
  let r := coverGaloisPlacePullback (A := BasePoly) (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p
  have e : r.asIdeal.under BasePoly = p.asIdeal.under BasePoly := coverGaloisPlacePullback_under _ _
  apply Polynomial.eq_of_monic_of_associated (affinePrimeBasePolynomial_monic r) (affinePrimeBasePolynomial_monic p)
  exact Ideal.span_singleton_eq_span_singleton.mp
    ((affinePrimeBasePolynomial_span r).trans (e.trans (affinePrimeBasePolynomial_span p).symm))

omit [FiniteDimensional (RatFunc K) L] in
theorem DownstairsCovers.deck {c : BasePoly} {U : V} (h : DownstairsCovers c U) :
    DownstairsCovers c (coverPrincipalFinsuppDeck D U) := by
  intro p hp
  let r := coverGaloisPlacePullback (A := BasePoly) (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p
  rw [coverPrincipalFinsuppDeck_apply] at hp
  change U (.inl r) ≠ 0 at hp
  rw [← affinePrimeBasePolynomial_deck D p]
  exact h r hp

omit [FiniteDimensional (RatFunc K) L] in
theorem DownstairsCovers.lambda {c : BasePoly} {U : V} (h : DownstairsCovers c U) :
    DownstairsCovers c (lam U) := h.subSame (h.deck D)

omit [FiniteDimensional (RatFunc K) L] in
theorem retainedInfinityChain_downstairs (N t : ℕ) (Wlast : V) (hW : ∀ p : P, Wlast (.inl p) = 0) :
    DownstairsCovers (1 : BasePoly) (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast t) := by
  unfold principalInfinityChain
  generalize N-1-t = k
  induction k with
  | zero =>
    intro p hp
    exact (hp (hW p)).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact DownstairsCovers.lambda D ih

/-- Support of the real signed target, with no division by a rational norm.
The carrier product can overcover because the target may cancel affine
coefficients, but it never misses a finite place. -/
theorem retainedS2Target_downstairs (N t : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (C B : ℕ → Lˣ) (cD cC cB : BasePoly)
    (hD : DownstairsCovers cD (Div t))
    (hC : DownstairsCovers cC (coverPrincipalFinsupp D (C t)))
    (hB : DownstairsCovers cB (coverPrincipalFinsupp D (B t))) :
    DownstairsCovers ((cC*cB)*cD)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t) := by
  have H := retainedInfinityChain_downstairs D N t Wlast hW
  exact (hC.sub hB).sub ((DownstairsCovers.lambda D hD).subSame (H.enlarge (one_dvd cD)))

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- If the candidate base slots are given with a certified factor product
of the computed support carrier, the old geometric coverage premise is
now a consequence. This theorem does not acquire or factor that product. -/
theorem RetainedResidueSuite.coverage_of_downstairs {c : BasePoly} (W : V) (hW : DownstairsCovers c W)
    (S : RetainedResidueSuite K q) (hS : ∀ i, (S.slots i).Valid)
    (exps : Fin S.count → ℕ) (η : K) (hη : η ≠ 0)
    (hfactor : c = C η * ∏ i : Fin S.count, (denseCertificatePolynomial (S.slots i).base) ^ exps i) :
    ∀ p ∈ (preparedPrincipalFinite W).support,
      ∃ i, affinePrimeBasePolynomial p = denseCertificatePolynomial (S.slots i).base := by
  intro p hp
  have hp' := Finsupp.mem_support_iff.mp hp
  rw [preparedPrincipalFinite_apply] at hp'
  let a := affinePrimeBasePolynomial p
  have hirr : Irreducible a := downstairs_irred p
  have H := hW p hp'
  change a ∣ c at H
  rw [hfactor] at H
  obtain h | h := hirr.prime.dvd_mul.mp H
  · exact (hirr.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hη)))).elim
  · obtain ⟨i,_,hi⟩ := (hirr.prime.dvd_finsetProd_iff _).mp h
    have H := hirr.prime.dvd_of_dvd_pow hi
    exact ⟨i, Polynomial.eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p) (hS i).monic
      (hirr.associated_of_dvd (hS i).irreducible H)⟩

end
end RetainedSupport

/-- A dense polynomial with its represented width. -/
structure DownstairsScalarPacket (K : Type) where
  width : ℕ
  coeffs : Vector K width

def DownstairsScalarPacket.mul (a b : DownstairsScalarPacket K) : DownstairsScalarPacket K :=
  ⟨a.width+b.width,Vector.ofFn fun i => denseAffineConvolution a.coeffs.get b.coeffs.get i.val⟩

noncomputable def DownstairsScalarPacket.poly (a : DownstairsScalarPacket K) : K[X] :=
  denseCertificatePolynomial a.coeffs.get

theorem DownstairsScalarPacket.mul_value (a b : DownstairsScalarPacket K) :
    (a.mul b).poly = a.poly * b.poly := by
  have E : (a.mul b).coeffs.get = fun i => denseAffineConvolution a.coeffs.get b.coeffs.get i.val := by
    funext i
    change (a.mul b).coeffs[i.val] = _
    simp [DownstairsScalarPacket.mul]
  unfold DownstairsScalarPacket.poly
  rw [E]
  exact affineSupportDet_convolution (v := a.width+b.width) a.coeffs.get b.coeffs.get le_rfl

/-- The two represented rows of one correction fraction. -/
structure AffineSupportFractionPacket (K : Type) (q : ℕ) where
  numWidth : ℕ
  denWidth : ℕ
  num : Fin q → Fin numWidth → K
  den : Fin q → Fin denWidth → K

def AffineSupportFractionPacket.downstairs {v : ℕ} (a : AffineSupportFractionPacket K q)
    (f : Fin v → K) : DownstairsScalarPacket K :=
  (⟨_,affineSupportPrincipalDet f a.num⟩ : DownstairsScalarPacket K).mul
    ⟨_,affineSupportPrincipalDet f a.den⟩

noncomputable def AffineSupportFractionPacket.rows (a : AffineSupportFractionPacket K q) : CorrectionRows K :=
  ⟨denseAffineRawPolynomial a.num,denseAffineRawPolynomial a.den⟩

/-- Dense geometric inputs for one true retained target: the finite effective
part of D and the two represented fraction corrections. -/
structure RetainedDownstairsInput (K : Type) (q : ℕ) where
  basisWidth : ℕ
  finiteBasis : Fin q → Fin q → Fin basisWidth → K
  infinityCorrection : AffineSupportFractionPacket K q
  reductionCorrection : AffineSupportFractionPacket K q

def RetainedDownstairsInput.carrier {v : ℕ} (a : RetainedDownstairsInput K q)
    (f : Fin v → K) : DownstairsScalarPacket K :=
  ((a.infinityCorrection.downstairs f).mul (a.reductionCorrection.downstairs f)).mul
    ⟨_,affineSupportDet a.basisWidth q a.finiteBasis⟩

section ActualCarrier
noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "V" => SplitCoverDivisor F q

/-- Compile a nonzero downstairs support carrier from the verified affine
basis of the real effective finite part of D and the actual C/B rows.
The output covers the finite signed S2 target after deck action and both
corrections, without a list of upstairs or downstairs places as input. -/
theorem RetainedDownstairsInput.carrier_exact {v : ℕ} (a : RetainedDownstairsInput K q)
    (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (e : P →₀ ℕ) (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : (Matrix.of fun i j => denseCertificatePolynomial (a.finiteBasis i j)) =
      affineIdealMatrix D.zeta hz hq hF b)
    (N t : ℕ) (Div : ℕ → V) (Wlast : V) (hW : ∀ p : P, Wlast (.inl p) = 0)
    (hDiv : ∀ p : P, Div t (.inl p) = (e p : ℤ)) (C B : ℕ → Lˣ)
    (hC : (C t : L) = correctionRowValue F q a.infinityCorrection.rows)
    (hB : (B t : L) = correctionRowValue F q a.reductionCorrection.rows) :
    (a.carrier f).poly ≠ 0 ∧ DownstairsCovers (a.carrier f).poly
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t) := by
  simp only [RetainedDownstairsInput.carrier,AffineSupportFractionPacket.downstairs,DownstairsScalarPacket.mul_value]
  exact ⟨mul_ne_zero (mul_ne_zero
      (affineSupportFraction_nonzero D hz hq hF f hf _ _ _ hC)
      (affineSupportFraction_nonzero D hz hq hF f hf _ _ _ hB))
      (affineSupportDet_effective_exact D.zeta hz hq hF e b a.finiteBasis hM).1,
    retainedS2Target_downstairs D N t Div Wlast hW C B _ _ _
      (affineSupportDet_effective_covers D.zeta hz hq hF e b a.finiteBasis hM (Div t) hDiv)
      (affineSupportFraction_covers D hz hq hF f hf _ _ _ hC)
      (affineSupportFraction_covers D hz hq hF f hf _ _ _ hB)⟩

end
end ActualCarrier

end PrimeFieldFactorization.RiemannRoch
