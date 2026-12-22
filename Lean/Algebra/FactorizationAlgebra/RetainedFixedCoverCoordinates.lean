module

public import FactorizationAlgebra.RetainedMarkedNormOrbit

/-! Descend the literal reduced coordinates of the relatively fixed
cover function. Canonical monic denominators stay fixed, so the proof
needs no product of conjugate denominators or extension search. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FixedCoverCoordinates

noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Algebra K E]
local notation "φ" => algebraMap K E
local notation "fr" => FiniteField.frobeniusAlgHom K E
local notation "frR" => AlgHom.toRingHom (FiniteField.frobeniusAlgHom K E)
local notation "ψ" => CoefficientFrobenius.coefficients frR

/-- All roots of X^|K|−X already belong to K. No Galois instance
or fixed-field identification is an input. -/
theorem scalar_fixed (z : E) (h : fr z = z) : ∃ c : K, φ c = z := by
  let p := (X ^ Fintype.card K - X : K[X])
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hp : p ≠ 0 := X_pow_sub_X_ne_zero hcard
  have hs : p.Splits := by
    unfold p
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,natDegree_X_pow_sub_X hcard]
    simp
  have hz : (p.map φ).IsRoot z := by
    change z ^ Fintype.card K = z at h
    simpa [p,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,IsRoot,sub_eq_zero] using h
  exact hs.mem_range_of_isRoot hp hz

theorem polynomial_fixed {A B : Type} [Field A] [Field B]
    (e : A →+* B) (T : B[X]) (h : ∀ i, ∃ a : A, e a = T.coeff i) :
    ∃ p : A[X], p.map e = T := by
  classical
  choose c hc using h
  refine ⟨∑ i ∈ T.support, monomial i (c i),?_⟩
  change (Polynomial.mapRingHom e) (∑ i ∈ T.support, monomial i (c i)) = T
  rw [map_sum]
  change (∑ i ∈ T.support, (monomial i (c i)).map e) = T
  simp_rw [Polynomial.map_monomial,hc]
  exact sum_monomial_eq T

private theorem fixed_poly (p : E[X]) (h : p.map frR = p) :
    ∃ r : K[X], r.map φ = p := by
  apply polynomial_fixed φ p
  intro i
  exact scalar_fixed (p.coeff i) (by
    calc
      fr (p.coeff i) = (p.map frR).coeff i := (coeff_map frR i).symm
      _ = _ := congrArg (fun q : E[X] => q.coeff i) h)

omit [Fintype K] [Algebra K E] in
theorem ratMap_nonzero (e : K →+* E) :
    nonZeroDivisors K[X] ≤ Submonoid.comap (Polynomial.mapRingHom e) (nonZeroDivisors E[X]) := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hx)
    ((Polynomial.map_injective e e.injective) (hz.trans (Polynomial.map_zero e).symm))

/-- The actual map of rational coefficients for the scalar embedding,
preserving X. -/
def ratMap (e : K →+* E) : RatFunc K →+* RatFunc E :=
  RatFunc.mapRingHom (Polynomial.mapRingHom e) (ratMap_nonzero e)

omit [Fintype K] [Algebra K E] in
theorem ratMap_fraction (e : K →+* E) (p l : K[X]) :
    ratMap e (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) l) =
      algebraMap E[X] (RatFunc E) (p.map e) / algebraMap E[X] (RatFunc E) (l.map e) :=
  RatFunc.map_apply_div (Polynomial.mapRingHom e) (ratMap_nonzero e) p l

omit [Fintype K] [Algebra K E] in
theorem ratMap_polynomial (e : K →+* E) (p : K[X]) :
    ratMap e (algebraMap K[X] (RatFunc K) p) = algebraMap E[X] (RatFunc E) (p.map e) := by
  simpa only [map_one,div_one,Polynomial.map_one] using ratMap_fraction e p 1

/-- Descent is from the actual monic reduced denominator. The
fixed row and its coefficient-transformed fraction coincide, so
the first denominator divides the monic one of equal degree. -/
theorem rational_fixed (x : RatFunc E) (h : ψ x = x) :
    ∃ p l : K[X], l.Monic ∧ p.map φ = x.num ∧ l.map φ = x.denom ∧
      ratMap φ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) l) = x := by
  have H : x = algebraMap E[X] (RatFunc E) (x.num.map frR) /
      algebraMap E[X] (RatFunc E) (x.denom.map frR) := by
    calc
      x = ψ x := h.symm
      _ = ψ (algebraMap E[X] (RatFunc E) x.num / algebraMap E[X] (RatFunc E) x.denom) :=
        congrArg ψ x.num_div_denom.symm
      _ = _ := RatFunc.map_apply_div (Polynomial.mapRingHom frR)
        (CoefficientFrobenius.coefficients_nonzero frR) x.num x.denom
  have hdvd : x.denom ∣ x.denom.map frR := by
    conv_lhs => rw [H]
    exact RatFunc.denom_div_dvd _ _
  have hD : x.denom.map frR = x.denom := by
    symm
    apply eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd
    · rw [natDegree_map_eq_of_injective (fr).injective]
    · rw [x.monic_denom.leadingCoeff,(x.monic_denom.map frR).leadingCoeff]
  have hN : x.num.map frR = x.num := by
    rw [hD] at H
    exact (mul_right_cancel₀ x.denom_ne_zero
      ((RatFunc.num_mul_eq_mul_denom_iff x.denom_ne_zero).mpr H)).symm
  obtain ⟨p,hp⟩ := fixed_poly (K := K) x.num hN
  obtain ⟨l,hl⟩ := fixed_poly (K := K) x.denom hD
  have hm : l.Monic := Polynomial.monic_map_iff.mp (hl.symm ▸ x.monic_denom)
  exact ⟨p,l,hm,hp,hl,by rw [ratMap_fraction,hp,hl,RatFunc.num_div_denom]⟩

variable (F : K[X]) (q : ℕ)
local notation "g" => coverKummerPolynomial F q
local notation "g₀" => coverKummerPolynomial (F.map φ) q
local notation "L" => CoverFunctionField F q
local notation "L₀" => CoverFunctionField (F.map φ) q

omit [Fintype K] in
theorem coverEquation_map : Polynomial.map (ratMap φ) g = g₀ := by
  change (X^q-C (algebraMap K[X] (RatFunc K) F) : (RatFunc K)[X]).map (ratMap φ) =
    (X^q-C (algebraMap E[X] (RatFunc E) (F.map φ)) : (RatFunc E)[X])
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,ratMap_polynomial]

/-- Embedding the same binomial equation with Y left unchanged. -/
def coverMap : L →+* L₀ :=
  AdjoinRoot.map (ratMap φ) g g₀ (by rw [coverEquation_map (E := E) F q])

private theorem map_mk {A B : Type*} [CommRing A] [CommRing B]
    (e : A →+* B) (gg : A[X]) (dd : B[X]) (h : dd ∣ gg.map e) (p : A[X]) :
    AdjoinRoot.map e gg dd h (AdjoinRoot.mk gg p) = AdjoinRoot.mk dd (p.map e) := by
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,← eval₂_map,← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

omit [Fintype K] in
theorem coverMap_mk (p : (RatFunc K)[X]) :
    coverMap (E := E) F q (AdjoinRoot.mk g p) = AdjoinRoot.mk g₀ (p.map (ratMap φ)) :=
  map_mk _ _ _ _ _

omit [Fintype K] in
theorem coverMap_of (p : RatFunc K) :
    coverMap (E := E) F q (AdjoinRoot.of g p) = AdjoinRoot.of g₀ (ratMap φ p) :=
  AdjoinRoot.map_of _ _ _ _ _

omit [Fintype K] in
theorem coverMap_y :
    coverMap (E := E) F q (AdjoinRoot.root g) = AdjoinRoot.root g₀ :=
  AdjoinRoot.map_root _ _ _ _

variable [NeZero q]
local notation "monic₀" => (monic_X_pow_sub_C (coverRadicand (F.map φ)) (NeZero.ne q))
local notation "coeffs" => AdjoinRoot.modByMonicHom monic₀

/-- These are the literal unique reduced power-basis coordinates of
the same AdjoinRoot element; the action maps coefficients before
reducing by the same invariant monic equation. -/
theorem action_reduced (x : L₀) :
    coeffs (CoefficientFrobenius.scheduled E F q x) = (coeffs x).map ψ := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  change coeffs (CoefficientFrobenius.action E F q fr (AdjoinRoot.mk g₀ p)) = _
  unfold CoefficientFrobenius.action
  rw [map_mk,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,Polynomial.map_modByMonic ψ monic₀]
  congr 1
  symm
  change (X^q-C (algebraMap E[X] (RatFunc E) (F.map φ)) : (RatFunc E)[X]).map ψ =
    (X^q-C (algebraMap E[X] (RatFunc E) (F.map φ)) : (RatFunc E)[X])
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  have he (p : E[X]) : ψ (algebraMap E[X] (RatFunc E) p) =
      algebraMap E[X] (RatFunc E) (p.map frR) := by
    unfold CoefficientFrobenius.coefficients
    change RatFunc.map (Polynomial.mapRingHom frR) (CoefficientFrobenius.coefficients_nonzero frR) _ =
      algebraMap E[X] (RatFunc E) ((Polynomial.mapRingHom frR) p)
    simpa only [map_one,div_one,Polynomial.map_one] using
      (RatFunc.map_apply_div (Polynomial.mapRingHom frR)
        (CoefficientFrobenius.coefficients_nonzero frR) p 1)
  rw [he,Polynomial.map_map,show (frR).comp φ = φ from AlgHom.comp_algebraMap fr]

/-- Read the same reduced power-basis word, descending each of its
rational-function slots. Embedding the resulting base word gives
the original function, not another witness of equivalent norm. -/
theorem cover_descent (x : L₀) (hx : CoefficientFrobenius.scheduled E F q x = x) :
    ∃ (p : (RatFunc K)[X]), p.map (ratMap φ) = coeffs x ∧
      coverMap (E := E) F q (AdjoinRoot.mk g p) = x := by
  have H := action_reduced F q x
  rw [hx] at H
  have h (i : ℕ) : ψ ((coeffs x).coeff i) = (coeffs x).coeff i := by
    exact (coeff_map ψ i).symm.trans (congrArg (fun p : (RatFunc E)[X] => p.coeff i) H.symm)
  have hh (i : ℕ) : ∃ r : RatFunc K, ratMap φ r = (coeffs x).coeff i := by
    obtain ⟨p,l,_,_,_,hp⟩ := rational_fixed _ (h i)
    exact ⟨_,hp⟩
  obtain ⟨p,hp⟩ := polynomial_fixed (ratMap φ) (coeffs x) hh
  exact ⟨p,hp,by rw [coverMap_mk,hp,AdjoinRoot.mk_leftInverse monic₀ x]⟩


local notation "monicK" => (monic_X_pow_sub_C (coverRadicand F) (NeZero.ne q))

omit [Fintype K] in
theorem coverMap_reduced (x : L) :
    coeffs (coverMap (E := E) F q x) = (AdjoinRoot.modByMonicHom monicK x).map (ratMap φ) := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [coverMap_mk,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    Polynomial.map_modByMonic _ monicK,coverEquation_map]

private def coverBasis {A : Type} [Field A] (T : A[X]) (k : ℕ) [NeZero k] :
    Module.Basis (Fin k) (RatFunc A) (CoverFunctionField T k) :=
  (AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C (coverRadicand T) (NeZero.ne k))).reindex
    (finCongr (natDegree_X_pow_sub_C (n := k) (coverRadicand T)))

private theorem coverBasis_coeff {A : Type} [Field A] (T : A[X]) (k : ℕ) [NeZero k]
    (x : CoverFunctionField T k) (i : Fin k) :
    (coverBasis T k).repr x i =
      (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (coverRadicand T) (NeZero.ne k)) x).coeff i.val := by
  rw [coverBasis,Module.Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rfl

omit [Fintype K] in
/-- Left multiplication in the two matching power bases has
coefficient-embedded matrices, hence exactly embedded norms.
No separability or Galois instance is needed for base change. -/
theorem norm_map (x : L) :
    Algebra.norm (RatFunc E) (coverMap (E := E) F q x) =
      ratMap φ (Algebra.norm (RatFunc K) x) := by
  let b := coverBasis F q
  let b₀ := coverBasis (F.map φ) q
  have hCoeff (z : L) (i : Fin q) :
      b₀.repr (coverMap (E := E) F q z) i = ratMap φ (b.repr z i) := by
    rw [coverBasis_coeff,coverBasis_coeff,coverMap_reduced,coeff_map]
  have hBasis (i : Fin q) : coverMap (E := E) F q (b i) = b₀ i := by
    apply b₀.repr.injective
    ext j
    rw [hCoeff,Module.Basis.repr_self,Module.Basis.repr_self]
    by_cases h : i = j <;> simp [h]
  rw [Algebra.norm_eq_matrix_det b₀,Algebra.norm_eq_matrix_det b,RingHom.map_det]
  congr 1
  ext i j
  change (Algebra.leftMulMatrix b₀ (coverMap (E := E) F q x)) i j =
    ratMap φ ((Algebra.leftMulMatrix b x) i j)
  rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
    ← hBasis j,← map_mul,hCoeff]

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]

/-- Consume the exact fixed correction receipt of
`MarkedNormOrbit.correct_of_normalized` (or `correct_from_marked`).
The base unit embeds to that same corrected expression and its
base norm embeds to the original norm, without a new correction. -/
theorem descend_corrected (ζ : E) (hζ : ζ^q = 1) (a v : L₀ˣ)
    (hFixed : let a' := (a : L₀)*(v : L₀) /
      coverKummerGenerator (F.map φ) q ζ hζ (v : L₀)
      a' ≠ 0 ∧ CoefficientFrobenius.scheduled E F q a' = a' ∧
        Algebra.norm (RatFunc E) a' = Algebra.norm (RatFunc E) (a : L₀)) :
    ∃ b : Lˣ, coverMap (E := E) F q (b : L) =
      (a : L₀)*(v : L₀) / coverKummerGenerator (F.map φ) q ζ hζ (v : L₀) ∧
    ratMap φ (Algebra.norm (RatFunc K) (b : L)) = Algebra.norm (RatFunc E) (a : L₀) := by
  let a' : L₀ := (a : L₀)*(v : L₀) / coverKummerGenerator (F.map φ) q ζ hζ (v : L₀)
  obtain ⟨p,_,hp⟩ := cover_descent F q a' hFixed.2.1
  have hn : (AdjoinRoot.mk g p : L) ≠ 0 := by
    intro hz
    exact hFixed.1 (hp.symm.trans (by rw [hz,map_zero]))
  let b := Units.mk0 (AdjoinRoot.mk g p : L) hn
  refine ⟨b,hp,?_⟩
  rw [← norm_map F q (b : L),show coverMap (E := E) F q (b : L) = a' from hp]
  exact hFixed.2.2

end
end PrimeFieldFactorization.RiemannRoch.FixedCoverCoordinates
