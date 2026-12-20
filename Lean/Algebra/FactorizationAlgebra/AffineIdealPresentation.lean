module

public import FactorizationAlgebra.AffineIdealMatrix

/-! A concrete polynomial row presentation for a finite
list of represented ideal generators. The algorithm is monic remainder
in Y followed by coefficient readout. A square basis proposal is
checked by a dense coefficient algorithm for explicit polynomial
matrix identities, not an HNF shape test. No compact acquisition or fast normalization claim is made. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q m : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q

/-- Polynomial presentation: for every represented ideal generator and every
ambient power of Y, reduce the product and read its actual coefficients. -/
def affinePresentationMatrix (F : K[X]) (q : ℕ) (g : Fin m → K[X][X]) :
    Matrix (Fin q) (Fin m × Fin q) K[X] :=
  fun i j => ((X ^ j.2.val * g j.1) %ₘ equation F q).coeff i.val

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- Interpretation of a represented raw polynomial in the same normalization
as the actual finite place ideals. This is specification, not runtime input. -/
def affinePresentationValue (p : K[X][X]) : B :=
  affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) p)

theorem affinePresentationValue_repr (p : K[X][X]) (i : Fin q) :
    (affineMonomialBasis ζ hz hq hF).repr (affinePresentationValue ζ hz hq hF p) i =
      (p %ₘ equation F q).coeff i.val := by
  unfold affineMonomialBasis affinePresentationValue
  rw [Module.Basis.map_repr]
  let hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (equation F q).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e).repr
    ((affineChartEquiv ζ hz hq hF).symm
      (affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) p))) i = _
  rw [AlgEquiv.symm_apply_apply]
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis.repr (AdjoinRoot.mk (equation F q) p) (e.symm i) :=
      Module.Basis.repr_reindex_apply _ _ _ _
    _ = _ := rfl

theorem affinePresentationMatrix_apply (g : Fin m → K[X][X]) (i : Fin q) (j : Fin m × Fin q) :
    affinePresentationMatrix F q g i j =
      (affineMonomialBasis ζ hz hq hF).repr
        (affineMonomialBasis ζ hz hq hF j.2 * affinePresentationValue ζ hz hq hF (g j.1)) i := by
  unfold affinePresentationMatrix
  rw [← affinePresentationValue_repr ζ hz hq hF]
  congr 2
  unfold affineMonomialBasis affinePresentationValue
  rw [Module.Basis.map_apply, chartMonomialBasis_pow, map_mul, map_pow, AdjoinRoot.mk_X]
  change affineChartEquiv ζ hz hq hF (yCoord F q ^ j.2.val *
    AdjoinRoot.mk (equation F q) (g j.1)) = _
  rw [map_mul]
  rfl

private theorem affineGeneratorProducts_mem (g : Fin m → K[X][X]) (I : Ideal B)
    (hI : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) = I) (a : B) :
    a ∈ I ↔ ∃ u : Fin m × Fin q → K[X],
      a = ∑ j, u j • (affineMonomialBasis ζ hz hq hF j.2 *
        affinePresentationValue ζ hz hq hF (g j.1)) := by
  let b := affineMonomialBasis ζ hz hq hF
  let f := fun j => affinePresentationValue ζ hz hq hF (g j)
  constructor
  · intro ha
    rw [← hI] at ha
    obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
    refine ⟨fun j => b.repr (v j.1) j.2, ?_⟩
    rw [Fintype.sum_prod_type, ← hv]
    apply Finset.sum_congr rfl
    intro j _
    change v j * f j = ∑ i, b.repr (v j) i • (b i * f j)
    calc
      _ = (∑ i, b.repr (v j) i • b i) * f j := by rw [b.sum_repr]
      _ = _ := by simp only [Finset.sum_mul, smul_mul_assoc]
  · rintro ⟨u,rfl⟩
    apply Ideal.sum_mem
    intro j _
    have hj : f j.1 ∈ I := hI ▸ Ideal.subset_span (Set.mem_range_self j.1)
    rw [Algebra.smul_def, ← mul_assoc]
    exact I.mul_mem_left _ hj

/-- The actual ring generators acquire their full polynomial row span
by taking all monomial multiples in the degree-q cover basis. Both
directions are proved; no row acquisition oracle is used. -/
theorem affinePresentationMatrix_membership (g : Fin m → K[X][X]) (I : Ideal B)
    (hI : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) = I) (a : B) :
    a ∈ I ↔ ∃ u : Fin m × Fin q → K[X],
      affinePresentationMatrix F q g *ᵥ u =
        ((affineMonomialBasis ζ hz hq hF).repr a : Fin q → K[X]) := by
  let b := affineMonomialBasis ζ hz hq hF
  let G := fun j : Fin m × Fin q => b j.2 * affinePresentationValue ζ hz hq hF (g j.1)
  have E (u : Fin m × Fin q → K[X]) :
      affinePresentationMatrix F q g *ᵥ u = b.equivFun (∑ j, u j • G j) := by
    funext i
    unfold Matrix.mulVec dotProduct
    have H := map_sum b.equivFun.toLinearMap (fun j => u j • G j) Finset.univ
    change b.equivFun (∑ j, u j • G j) = ∑ j, b.equivFun (u j • G j) at H
    rw [H, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change affinePresentationMatrix F q g i j * u j = b.equivFun (u j • G j) i
    rw [affinePresentationMatrix_apply ζ hz hq hF]
    change b.repr (G j) i * u j = b.equivFun (u j • G j) i
    rw [LinearEquiv.map_smul]
    exact mul_comm _ _
  rw [affineGeneratorProducts_mem ζ hz hq hF g I hI a]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u, (E u).trans ?_⟩
    exact congrArg b.equivFun hu.symm
  · rintro ⟨u,hu⟩
    exact ⟨u, b.equivFun.injective (hu.symm.trans (E u))⟩

/-- Sparse specification check for both polynomial spans. No normal-form shape or
determinant computation is part of these arithmetic identities. -/
def affineBasisCheck [DecidableEq K] (G : Matrix (Fin q) (Fin m × Fin q) K[X])
    (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q) (Fin m × Fin q) K[X])
    (V : Matrix (Fin m × Fin q) (Fin q) K[X]) : Bool :=
  decide (G = M * U ∧ M = G * V)

omit [NeZero q] in
theorem affineBasisCheck_range_iff [DecidableEq K]
    (G : Matrix (Fin q) (Fin m × Fin q) K[X]) (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q) (Fin m × Fin q) K[X])
    (V : Matrix (Fin m × Fin q) (Fin q) K[X])
    (ok : affineBasisCheck G M U V = true) (n : Fin q → K[X]) :
    (∃ u, G *ᵥ u = n) ↔ ∃ v, M *ᵥ v = n := by
  obtain ⟨hU,hV⟩ := of_decide_eq_true ok
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨U *ᵥ u, (Matrix.mulVec_mulVec _ _ _).trans (hU.symm ▸ hu)⟩
  · rintro ⟨v,hv⟩
    exact ⟨V *ᵥ v, (Matrix.mulVec_mulVec _ _ _).trans (hV.symm ▸ hv)⟩

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- True membership in the exact corrected ideal, with the supplied
represented generator family authenticated as ring generators.
The Boolean certifies both directions of the polynomial row-span change. -/
theorem affineBasisCheck_corrected_membership [DecidableEq K]
    (D : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ) (g : Fin m → K[X][X])
    (hG : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) =
      correctedAffineIdeal D)
    (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q) (Fin m × Fin q) K[X])
    (V : Matrix (Fin m × Fin q) (Fin q) K[X])
    (ok : affineBasisCheck (affinePresentationMatrix F q g) M U V = true) (a : B) :
    a ∈ correctedAffineIdeal D ↔ ∃ p : Fin q → K[X],
      M *ᵥ p = (affineMonomialBasis ζ hz hq hF).equivFun a :=
  (affinePresentationMatrix_membership ζ hz hq hF g _ hG a).trans
    (affineBasisCheck_range_iff _ _ _ _ ok _)

/-- A certified square matrix is automatically nonsingular. The actual
corrected ideal contains a nonzero scalar times all monomial rows, so
a left-kernel vector would annihilate every scalar unit column. -/
theorem affineBasisCheck_corrected_det [DecidableEq K]
    (D : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ) (g : Fin m → K[X][X])
    (hG : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) =
      correctedAffineIdeal D)
    (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q) (Fin m × Fin q) K[X])
    (V : Matrix (Fin m × Fin q) (Fin q) K[X])
    (ok : affineBasisCheck (affinePresentationMatrix F q g) M U V = true) :
    M.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let c := affineBaseDenominator (correctedAffineExponent D)
  let b := affineMonomialBasis ζ hz hq hF
  have hc : c ≠ 0 := (affineBaseDenominator_monic _).ne_zero
  have H (i : Fin q) : v i = 0 := by
    let a := c • b i
    have ha : a ∈ correctedAffineIdeal D := by
      change c • b i ∈ correctedAffineIdeal D
      rw [Algebra.smul_def]
      exact effectiveAffineIdeal_scalar_mul_mem (correctedAffineExponent D) (b i)
    obtain ⟨p,hp⟩ := (affineBasisCheck_corrected_membership ζ hz hq hF D g hG M U V ok a).mp ha
    have hb : b.equivFun a = Pi.single i c := by
      change b.equivFun (c • b i) = _
      rw [LinearEquiv.map_smul]
      funext j
      change c * b.repr (b i) j = _
      simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
    have hz₀ : v ⬝ᵥ (M *ᵥ p) = 0 := by
      rw [Matrix.dotProduct_mulVec,hvM,zero_dotProduct]
    rw [hp, hb, dotProduct_single] at hz₀
    exact (mul_eq_zero.mp hz₀).resolve_right hc
  exact hv (funext H)

/-- The resulting true polynomial basis has the supplied matrix literally,
so it can be used in the existing prepared solver without changing its
coefficient vectors. Basis construction here only certifies the proposed
matrix; it is not an efficient producer of proposals or witness matrices. -/
theorem affineBasisCheck_corrected_basis [DecidableEq K]
    (D : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ) (g : Fin m → K[X][X])
    (hG : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) =
      correctedAffineIdeal D)
    (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q) (Fin m × Fin q) K[X])
    (V : Matrix (Fin m × Fin q) (Fin q) K[X])
    (ok : affineBasisCheck (affinePresentationMatrix F q g) M U V = true) :
    ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (correctedAffineIdeal D)),
      affineIdealMatrix ζ hz hq hF b = M := by
  let b₀ := affineMonomialBasis ζ hz hq hF
  let J := affineIdealModule (correctedAffineIdeal D)
  let f₀ : (Fin q → K[X]) →ₗ[K[X]] B :=
    b₀.equivFun.symm.toLinearMap.comp M.mulVecLin
  have hf₀ (p : Fin q → K[X]) : b₀.equivFun (f₀ p) = M *ᵥ p :=
    b₀.equivFun.apply_symm_apply _
  let f : (Fin q → K[X]) →ₗ[K[X]] J := f₀.codRestrict J (fun p =>
    (affineBasisCheck_corrected_membership ζ hz hq hF D g hG M U V ok (f₀ p)).mpr
      ⟨p, (hf₀ p).symm⟩)
  have f_inj : Function.Injective f := by
    intro x y he
    have hm : M *ᵥ x = M *ᵥ y := (hf₀ x).symm.trans
      ((congrArg (fun z : J => b₀.equivFun z.val) he).trans (hf₀ y))
    apply sub_eq_zero.mp
    by_contra hn
    have hz₀ : M *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,hm,sub_self]
    exact (affineBasisCheck_corrected_det ζ hz hq hF D g hG M U V ok)
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x-y,hn,hz₀⟩)
  have f_surj : Function.Surjective f := by
    intro a
    obtain ⟨u,hu⟩ := (affineBasisCheck_corrected_membership ζ hz hq hF D g hG M U V ok a.val).mp a.property
    exact ⟨u, Subtype.ext (b₀.equivFun.injective ((hf₀ u).trans hu))⟩
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨f_inj,f_surj⟩).symm
  refine ⟨b, ?_⟩
  have h (u : Fin q → K[X]) : affineIdealMatrix ζ hz hq hF b *ᵥ u = M *ᵥ u := by
    rw [affineIdealMatrix_mulVec]
    change b₀.equivFun (f₀ u) = _
    exact hf₀ u
  apply Matrix.ext
  intro i j
  have H := h (Pi.single j 1)
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at H
  exact congrFun H i

/-- Pairwise multiplication and monic Y-reduction of explicit generator
lists. The size of the list may grow rapidly: this is not fast HNF. -/
def rawIdealProductGenerators (F : K[X]) (q : ℕ)
    (s t : List K[X][X]) : List K[X][X] :=
  s.flatMap fun p => t.map fun r => (p*r) %ₘ equation F q

def rawIdealPowerGenerators (F : K[X]) (q : ℕ) (s : List K[X][X]) :
    ℕ → List K[X][X]
  | 0 => [1]
  | e+1 => rawIdealProductGenerators F q s (rawIdealPowerGenerators F q s e)

/-- Operates on an explicit list of represented support labels, without
requiring an executable equality test on geometric prime ideals. -/
def rawEffectiveIdealGenerators (F : K[X]) (q : ℕ) {ι : Type*}
    (exp : ι → ℕ) (g : ι → List K[X][X]) : List ι → List K[X][X]
  | [] => [1]
  | p :: ps => rawIdealProductGenerators F q (rawIdealPowerGenerators F q (g p) (exp p))
      (rawEffectiveIdealGenerators F q exp g ps)

/-- Ring ideal generated by the interpreted finite raw generator list. -/
def rawIdealSpan (s : List K[X][X]) : Ideal B :=
  Ideal.span (affinePresentationValue ζ hz hq hF '' {p | p ∈ s})

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rawProductValue (p r : K[X][X]) :
    affinePresentationValue ζ hz hq hF ((p*r) %ₘ equation F q) =
      affinePresentationValue ζ hz hq hF p * affinePresentationValue ζ hz hq hF r := by
  let hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  have he := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk (equation F q) (p*r))
  rw [AdjoinRoot.modByMonicHom_mk] at he
  unfold affinePresentationValue
  rw [he,map_mul,map_mul]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
open scoped Pointwise in
theorem rawIdealProductGenerators_span (s t : List K[X][X]) :
    rawIdealSpan ζ hz hq hF (rawIdealProductGenerators F q s t) =
      rawIdealSpan ζ hz hq hF s * rawIdealSpan ζ hz hq hF t := by
  unfold rawIdealSpan
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz',rfl⟩
    change z ∈ rawIdealProductGenerators F q s t at hz'
    unfold rawIdealProductGenerators at hz'
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hz'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    rw [rawProductValue]
    exact Set.mul_mem_mul ⟨p,hp,rfl⟩ ⟨r,hr,rfl⟩
  · intro hx
    obtain ⟨_,⟨p,hp,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    refine ⟨(p*r) %ₘ equation F q, ?_, rawProductValue ζ hz hq hF p r⟩
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rawIdealSpan_unit :
    rawIdealSpan (F := F) ζ hz hq hF [1] = 1 := by
  unfold rawIdealSpan
  have E : affinePresentationValue (F := F) ζ hz hq hF (1 : K[X][X]) = 1 := by
    unfold affinePresentationValue
    rw [map_one,map_one]
  simpa only [List.mem_singleton, Set.ofPred_eq_eq_singleton, Set.image_singleton, E,
    Ideal.one_eq_top] using (Ideal.span_singleton_one : Ideal.span {(1 : B)} = ⊤)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem rawIdealPowerGenerators_span (s : List K[X][X]) (e : ℕ) :
    rawIdealSpan ζ hz hq hF (rawIdealPowerGenerators F q s e) =
      (rawIdealSpan ζ hz hq hF s) ^ e := by
  induction e with
  | zero => rw [rawIdealPowerGenerators,pow_zero,rawIdealSpan_unit]
  | succ e ih =>
    rw [rawIdealPowerGenerators,rawIdealProductGenerators_span,ih,pow_succ']

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- If the supplied polynomial lists generate the actual supported prime
ideals, the literal pairwise-products algorithm presents the actual
prime-power product. The proof uses the same labelled primes and
the true exponent vector, not a resultant-only membership guess. -/
theorem rawEffectiveIdealGenerators_span [DecidableEq (HeightOneSpectrum (CoverAffineIntegral F q))]
    (e : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℕ)
    (ps : List (HeightOneSpectrum (CoverAffineIntegral F q))) (hn : ps.Nodup)
    (hp : ps.toFinset = e.support) (g : HeightOneSpectrum (CoverAffineIntegral F q) → List K[X][X])
    (hg : ∀ p ∈ e.support, rawIdealSpan ζ hz hq hF (g p) = p.asIdeal) :
    rawIdealSpan ζ hz hq hF (rawEffectiveIdealGenerators F q e g ps) =
      effectiveAffineIdeal e := by
  let f := fun p : HeightOneSpectrum (CoverAffineIntegral F q) => p.asIdeal ^ e p
  have H (l : List (HeightOneSpectrum (CoverAffineIntegral F q)))
      (hl : ∀ p ∈ l, p ∈ e.support) :
      rawIdealSpan ζ hz hq hF (rawEffectiveIdealGenerators F q e g l) = (l.map f).prod := by
    induction l with
    | nil => exact rawIdealSpan_unit ζ hz hq hF
    | cons p l ih =>
      rw [rawEffectiveIdealGenerators,rawIdealProductGenerators_span,rawIdealPowerGenerators_span,
        hg p (hl p (List.mem_cons_self)), ih (fun p h => hl p (List.mem_cons_of_mem _ h)),
        List.map_cons,List.prod_cons]
  rw [H ps (fun p h => hp ▸ List.mem_toFinset.mpr h), ← List.prod_toFinset f hn, hp]
  rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem rawIdealSpan_eq_indexed (s : List K[X][X]) :
    rawIdealSpan ζ hz hq hF s =
      Ideal.span (Set.range (fun j : Fin s.length => affinePresentationValue ζ hz hq hF (s.get j))) := by
  unfold rawIdealSpan
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact Set.mem_range_self j
  · rintro ⟨j,rfl⟩
    exact ⟨s.get j,List.get_mem _ _,rfl⟩

/-- The factor list, monic-remainder row matrix, and Boolean certificate
compose. Genuine generators for the represented input primes are still
needed; there is no support-factoring or fast polynomial-basis algorithm. -/
theorem affineBasisCheck_from_prime_generators [DecidableEq K]
    [DecidableEq (HeightOneSpectrum (CoverAffineIntegral F q))]
    (D : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ)
    (ps : List (HeightOneSpectrum (CoverAffineIntegral F q))) (hn : ps.Nodup)
    (hp : ps.toFinset = (correctedAffineExponent D).support)
    (g : HeightOneSpectrum (CoverAffineIntegral F q) → List K[X][X])
    (hg : ∀ p ∈ (correctedAffineExponent D).support,
      rawIdealSpan ζ hz hq hF (g p) = p.asIdeal)
    (M : Matrix (Fin q) (Fin q) K[X])
    (U : Matrix (Fin q)
      (Fin (rawEffectiveIdealGenerators F q (correctedAffineExponent D) g ps).length × Fin q) K[X])
    (V : Matrix (Fin (rawEffectiveIdealGenerators F q (correctedAffineExponent D) g ps).length × Fin q)
      (Fin q) K[X])
    (ok : let s := rawEffectiveIdealGenerators F q (correctedAffineExponent D) g ps;
      affineBasisCheck (affinePresentationMatrix F q (fun i => s.get i)) M U V = true) :
    ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (correctedAffineIdeal D)),
      affineIdealMatrix ζ hz hq hF b = M := by
  let s := rawEffectiveIdealGenerators F q (correctedAffineExponent D) g ps
  have h : rawIdealSpan ζ hz hq hF s = correctedAffineIdeal D :=
    rawEffectiveIdealGenerators_span ζ hz hq hF _ ps hn hp g hg
  rw [rawIdealSpan_eq_indexed] at h
  exact affineBasisCheck_corrected_basis ζ hz hq hF D (fun i => s.get i) h M U V ok

section DenseCertificate

variable {ι κ η : Type*} [Fintype κ] {w : ℕ}

/-- A dense coefficient lookup with exact zero extension. -/
def denseCertificateRead (a : Fin w → K) (i : ℕ) : K :=
  if h : i < w then a ⟨i,h⟩ else 0

def denseCertificatePolynomial (a : Fin w → K) : K[X] :=
  ∑ i : Fin w, monomial i.val (a i)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem denseCertificatePolynomial_coeff (a : Fin w → K) (k : ℕ) :
    (denseCertificatePolynomial a).coeff k = denseCertificateRead a k := by
  classical
  unfold denseCertificatePolynomial denseCertificateRead
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin w)]
    · simp [coeff_monomial]
    · intro j _ hj
      have hj' : j.val ≠ k := fun he => hj (Fin.ext he)
      simp [coeff_monomial,hj']
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ k := by have := j.isLt; omega
    simp [coeff_monomial,hj]

def denseCertificateMatrix {ι η : Type*} (a : ι → η → Fin w → K) :
    Matrix ι η K[X] := fun i j => denseCertificatePolynomial (a i j)

/-- Actual finite convolution of two bounded coefficient tables. -/
def denseCertificateMulCoeff (a : ι → κ → Fin w → K)
    (b : κ → η → Fin w → K) (i : ι) (j : η) (k : ℕ) : K :=
  ∑ l : κ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
    denseCertificateRead (a i l) ij.1 * denseCertificateRead (b l j) ij.2

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem denseCertificateMulCoeff_eq (a : ι → κ → Fin w → K)
    (b : κ → η → Fin w → K) (i : ι) (j : η) (k : ℕ) :
    ((denseCertificateMatrix a * denseCertificateMatrix b) i j).coeff k =
      denseCertificateMulCoeff a b i j k := by
  simp only [Matrix.mul_apply,finsetSum_coeff,coeff_mul,denseCertificateMatrix,
    denseCertificatePolynomial_coeff,denseCertificateMulCoeff]

/-- Executable polynomial matrix product check on coefficients. The
test range covers the full product support, including width zero. -/
def denseCertificateProductCheck [DecidableEq K] [Fintype ι] [Fintype η]
    (out : ι → η → Fin w → K) (a : ι → κ → Fin w → K)
    (b : κ → η → Fin w → K) : Bool :=
  decide (∀ (i : ι) (j : η) (k : Fin (2*w+1)),
    denseCertificateRead (out i j) k.val = denseCertificateMulCoeff a b i j k.val)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem denseCertificateProductCheck_exact [DecidableEq K] [Fintype ι] [Fintype η]
    (out : ι → η → Fin w → K) (a : ι → κ → Fin w → K)
    (b : κ → η → Fin w → K) :
    denseCertificateProductCheck out a b = true ↔
      denseCertificateMatrix out = denseCertificateMatrix a * denseCertificateMatrix b := by
  constructor
  · intro h
    have H := of_decide_eq_true h
    apply Matrix.ext
    intro i j
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [denseCertificateMulCoeff_eq]
    change (denseCertificatePolynomial (out i j)).coeff k = _
    rw [denseCertificatePolynomial_coeff]
    by_cases hk : k < 2*w+1
    · exact H i j ⟨k,hk⟩
    · rw [show denseCertificateRead (out i j) k = 0 by
        unfold denseCertificateRead
        rw [dite_eq_right (by omega)]]
      symm
      unfold denseCertificateMulCoeff
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro ij hij
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hi : ij.1 < w
      · have hj : ¬ ij.2 < w := by omega
        simp [denseCertificateRead,hj]
      · simp [denseCertificateRead,hi]
  · intro h
    apply decide_eq_true
    intro i j k
    have H := congrArg (fun M : Matrix ι η K[X] => (M i j).coeff k.val) h
    rw [denseCertificateMulCoeff_eq] at H
    exact (denseCertificatePolynomial_coeff (out i j) k).symm.trans H

/-- Executable Boolean core for matrix identities G=M U and M=G V on
dense coefficient tables of any common width. -/
def denseAffineBasisCheck [DecidableEq K]
    (G : Fin q → (Fin m × Fin q) → Fin w → K)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin m × Fin q) → Fin w → K)
    (V : (Fin m × Fin q) → Fin q → Fin w → K) : Bool :=
  denseCertificateProductCheck G M U && denseCertificateProductCheck M G V

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem denseAffineBasisCheck_exact [DecidableEq K]
    (G : Fin q → (Fin m × Fin q) → Fin w → K)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin m × Fin q) → Fin w → K)
    (V : (Fin m × Fin q) → Fin q → Fin w → K) :
    denseAffineBasisCheck G M U V = true ↔
      affineBasisCheck (denseCertificateMatrix G) (denseCertificateMatrix M)
        (denseCertificateMatrix U) (denseCertificateMatrix V) = true := by
  simp only [denseAffineBasisCheck,Bool.and_eq_true,denseCertificateProductCheck_exact,
    affineBasisCheck,decide_eq_true_eq]

/-- A passed dense certificate gives the exact proposed basis matrix of
the true corrected ideal. The supplied dense rows must encode the
authenticated generator presentation, as is proved by the preceding
represented-prime list construction. -/
theorem denseAffineBasisCheck_corrected_basis [DecidableEq K]
    (D : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ) (g : Fin m → K[X][X])
    (hG : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (g j))) =
      correctedAffineIdeal D)
    (G : Fin q → (Fin m × Fin q) → Fin w → K)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin m × Fin q) → Fin w → K)
    (V : (Fin m × Fin q) → Fin q → Fin w → K)
    (hGrows : denseCertificateMatrix G = affinePresentationMatrix F q g)
    (ok : denseAffineBasisCheck G M U V = true) :
    ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (correctedAffineIdeal D)),
      affineIdealMatrix ζ hz hq hF b = denseCertificateMatrix M := by
  have H := (denseAffineBasisCheck_exact G M U V).mp ok
  rw [hGrows] at H
  exact affineBasisCheck_corrected_basis ζ hz hq hF D g hG _ _ _ H

end DenseCertificate

end
end PrimeFieldFactorization.RiemannRoch
