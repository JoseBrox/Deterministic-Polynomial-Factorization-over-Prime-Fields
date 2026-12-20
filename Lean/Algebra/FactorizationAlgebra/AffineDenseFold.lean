module

public import FactorizationAlgebra.AffineIdealPresentation

/-! Executable single-wrap folding for canonical affine chart rows.

Dense rows already have Y-degree below q. Multiplication by Y^r with r < q
has one preimage index per output row and crosses Y^q = F at most once.
The generated dense presentation matrix feeds the existing checked basis
certificate without making its caller supply a matrix-equality proof.
-/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q m u v w : ℕ}

/-- Dense product coefficient, with exact zero extension on both inputs. -/
def denseAffineConvolution (a : Fin u → K) (f : Fin v → K) (k : ℕ) : K :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
    denseCertificateRead a ij.1 * denseCertificateRead f ij.2

private theorem denseAffinePad_polynomial (a : Fin u → K) (huw : u ≤ w) :
    denseCertificatePolynomial (fun k : Fin w => denseCertificateRead a k.val) =
      denseCertificatePolynomial a := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [denseCertificatePolynomial_coeff, denseCertificatePolynomial_coeff]
  by_cases hk : k < w
  · simp [denseCertificateRead, hk]
  · have hu : ¬ k < u := by omega
    simp [denseCertificateRead, hk, hu]

private theorem denseAffineConvolution_polynomial (a : Fin u → K) (f : Fin v → K)
    (huv : u+v ≤ w) :
    denseCertificatePolynomial (fun k : Fin w => denseAffineConvolution a f k.val) =
      denseCertificatePolynomial a * denseCertificatePolynomial f := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [denseCertificatePolynomial_coeff, coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (fun k : Fin w => denseAffineConvolution a f k.val) k =
    denseAffineConvolution a f k
  by_cases hk : k < w
  · simp [denseCertificateRead, hk]
  · simp only [denseCertificateRead, hk, dite_false]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 < u
    · have hj : ¬ ij.2 < v := by omega
      simp [denseCertificateRead,hj]
    · simp [denseCertificateRead,hi]

/-- Row i after multiplication by Y^r, where 0 ≤ i,r < q. Both the
unwrapped read and the wrapped convolution work on dense field entries. -/
def denseAffineFoldColumn (f : Fin v → K) (a : Fin q → Fin u → K)
    (r i : Fin q) (k : Fin w) : K :=
  if h : r.val ≤ i.val then
    denseCertificateRead (a ⟨i.val-r.val, by have := i.isLt; omega⟩) k.val
  else
    denseAffineConvolution (a ⟨q+i.val-r.val, by omega⟩) f k.val

/-- All Y-multiples of all explicit canonical generators, ready for the
existing dense row-span checker. The output width is chosen by the caller. -/
def denseAffineFoldPresentation (f : Fin v → K) (g : Fin m → Fin q → Fin u → K) :
    Fin q → (Fin m × Fin q) → Fin w → K :=
  fun i j k => denseAffineFoldColumn f (g j.1) j.2 i k

/-- Executable composition of presentation generation and the existing
two-sided dense span-certificate check. -/
def denseAffineFoldBasisCheck [DecidableEq K]
    (f : Fin v → K) (g : Fin m → Fin q → Fin u → K)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin m × Fin q) → Fin w → K)
    (V : (Fin m × Fin q) → Fin q → Fin w → K) : Bool :=
  denseAffineBasisCheck (denseAffineFoldPresentation f g) M U V

noncomputable section

/-- Proof-only embedding of canonical dense rows as a bivariate polynomial. -/
def denseAffineRawPolynomial (a : Fin q → Fin u → K) : K[X][X] :=
  ∑ j : Fin q, C (denseCertificatePolynomial (a j)) * X ^ j.val

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

local notation "b" => affineMonomialBasis (F := F) ζ hz hq hF
local notation "B" => CoverAffineIntegral F q

private theorem affineMonomialBasis_pow' (i : Fin q) :
    b i = (affineChartEquiv (F := F) ζ hz hq hF (yCoord F q)) ^ i.val := by
  unfold affineMonomialBasis
  rw [Module.Basis.map_apply]
  change affineChartEquiv ζ hz hq hF (chartMonomialBasis i) = _
  rw [chartMonomialBasis_pow, map_pow]

private theorem affineChart_y_pow :
    (affineChartEquiv ζ hz hq hF (yCoord F q)) ^ q = algebraMap K[X] B F := by
  have E : yCoord F q ^ q = AdjoinRoot.of (equation F q) F :=
    sub_eq_zero.mp (by simpa [equation, yCoord] using AdjoinRoot.eval₂_root (equation F q))
  rw [← map_pow, E]
  exact (affineChartEquiv ζ hz hq hF).commutes F

theorem denseAffineRawPolynomial_value (a : Fin q → Fin u → K) :
    affinePresentationValue (F := F) ζ hz hq hF (denseAffineRawPolynomial a) =
      ∑ j : Fin q, denseCertificatePolynomial (a j) • b j := by
  unfold affinePresentationValue denseAffineRawPolynomial
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,map_pow,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
    affineMonomialBasis_pow',Algebra.smul_def]
  rw [show (AdjoinRoot.of (equation F q)) (denseCertificatePolynomial (a j)) =
      algebraMap K[X] (Chart F q) (denseCertificatePolynomial (a j)) by rfl]
  rw [(affineChartEquiv ζ hz hq hF).commutes]
  rfl

private theorem affineMonomialBasis_mul_of_lt (r j : Fin q) (h : r.val+j.val < q) :
    b r * b j = b ⟨r.val+j.val,h⟩ := by
  rw [affineMonomialBasis_pow',affineMonomialBasis_pow',affineMonomialBasis_pow',← pow_add]

private theorem affineMonomialBasis_mul_of_ge (r j : Fin q) (h : q ≤ r.val+j.val) :
    b r * b j =
      F • b ⟨r.val+j.val-q, by have := r.isLt; have := j.isLt; omega⟩ := by
  rw [affineMonomialBasis_pow',affineMonomialBasis_pow',affineMonomialBasis_pow',← pow_add]
  let y := affineChartEquiv ζ hz hq hF (yCoord F q)
  have E : y ^ (r.val+j.val) = y ^ q * y ^ (r.val+j.val-q) := by
    rw [← pow_add]
    congr 1
    omega
  change y ^ (r.val+j.val) = F • y ^ (r.val+j.val-q)
  rw [E, show y ^ q = algebraMap K[X] B F from affineChart_y_pow ζ hz hq hF,
    Algebra.smul_def]

private theorem affineMonomialBasis_mul_repr (r j i : Fin q) :
    (b).repr (b r * b j) i =
      if r.val+j.val = i.val then 1 else if r.val+j.val = q+i.val then F else 0 := by
  by_cases h : r.val+j.val < q
  · rw [affineMonomialBasis_mul_of_lt ζ hz hq hF r j h, Module.Basis.repr_self]
    have hn : r.val+j.val ≠ q+i.val := by omega
    rw [ite_eq_right hn]
    simp [Finsupp.single_apply, Fin.ext_iff, eq_comm]
  · rw [affineMonomialBasis_mul_of_ge ζ hz hq hF r j (by omega), map_smul,
      Module.Basis.repr_self]
    have hn : r.val+j.val ≠ i.val := by have := i.isLt; omega
    have he : i.val = r.val+j.val-q ↔ r.val+j.val = q+i.val := by omega
    simp [Finsupp.single_apply, Fin.ext_iff, hn, he]

/-- Dense folding is exactly multiplication by the original monomial
basis element in the normalized affine ring. It never uses sparse remainder
on its runtime path. -/
theorem denseAffineFoldColumn_repr (f : Fin v → K) (hFrows : denseCertificatePolynomial f = F)
    (hwidth : u+v ≤ w) (a : Fin q → Fin u → K) (r i : Fin q) :
    denseCertificatePolynomial (denseAffineFoldColumn (w := w) f a r i) =
      (b).repr (b r * affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial a)) i := by
  rw [denseAffineRawPolynomial_value, Finset.mul_sum]
  let term := fun j : Fin q => b r * (denseCertificatePolynomial (a j) • b j)
  have E : (b).repr (∑ j, term j) = ∑ j, (b).repr (term j) :=
    map_sum (b).repr.toLinearMap term Finset.univ
  rw [E, sum_apply]
  simp only [term, mul_smul_comm, LinearEquiv.map_smul, smul_apply, smul_eq_mul,
    affineMonomialBasis_mul_repr]
  unfold denseAffineFoldColumn
  by_cases hr : r.val ≤ i.val
  · let j : Fin q := ⟨i.val-r.val, by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single j]
    · change denseCertificatePolynomial (fun k : Fin w =>
        if h : r.val ≤ i.val then denseCertificateRead (a ⟨i.val-r.val, by have := i.isLt; omega⟩) k.val
        else denseAffineConvolution (a ⟨q+i.val-r.val, by omega⟩) f k.val) = _
      have hj : r.val+j.val = i.val := by dsimp [j]; omega
      simp only [hr, dite_true, hj, ite_true, mul_one]
      exact denseAffinePad_polynomial (a j) (by omega)
    · intro l _ hl
      have hl' : l.val ≠ i.val-r.val := fun H => hl (Fin.ext H)
      have h₁ : r.val+l.val ≠ i.val := by omega
      have h₂ : r.val+l.val ≠ q+i.val := by have := l.isLt; omega
      simp [h₁,h₂]
    · simp
  · let j : Fin q := ⟨q+i.val-r.val, by omega⟩
    rw [Finset.sum_eq_single j]
    · have h₁ : q+i.val ≠ i.val := by have := NeZero.ne q; omega
      have h₂ : r.val+j.val = q+i.val := by dsimp [j]; have := r.isLt; omega
      simp only [hr, dite_false, h₂, h₁, ite_false, ite_true]
      rw [denseAffineConvolution_polynomial (a j) f hwidth, hFrows]
    · intro l _ hl
      have hl' : l.val ≠ q+i.val-r.val := fun H => hl (Fin.ext H)
      have h₁ : r.val+l.val ≠ i.val := by omega
      have h₂ : r.val+l.val ≠ q+i.val := by omega
      simp [h₁,h₂]
    · simp

include ζ hz hq hF in
theorem denseAffineFoldPresentation_eq (f : Fin v → K)
    (hFrows : denseCertificatePolynomial f = F) (hwidth : u+v ≤ w)
    (g : Fin m → Fin q → Fin u → K) :
    denseCertificateMatrix (denseAffineFoldPresentation (w := w) f g) =
      affinePresentationMatrix F q (fun j => denseAffineRawPolynomial (g j)) := by
  apply Matrix.ext
  intro i j
  change denseCertificatePolynomial (denseAffineFoldColumn f (g j.1) j.2 i) = _
  rw [denseAffineFoldColumn_repr ζ hz hq hF f hFrows hwidth,
    affinePresentationMatrix_apply ζ hz hq hF]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Use the generated table, not a supplied presentation or unproved
agreement between dense rows and monic remainder. Only the ideal
authentication and both span-certificate matrices are supplied. -/
theorem denseAffineFoldCheck_corrected_basis [DecidableEq K]
    (D : HeightOneSpectrum B →₀ ℤ) (f : Fin v → K) (hFrows : denseCertificatePolynomial f = F)
    (hwidth : u+v ≤ w) (g : Fin m → Fin q → Fin u → K)
    (hg : Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF
      (denseAffineRawPolynomial (g j)))) = correctedAffineIdeal D)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin m × Fin q) → Fin w → K)
    (V : (Fin m × Fin q) → Fin q → Fin w → K)
    (ok : denseAffineFoldBasisCheck f g M U V = true) :
    ∃ basis : Module.Basis (Fin q) K[X] ↥(affineIdealModule (correctedAffineIdeal D)),
      affineIdealMatrix ζ hz hq hF basis = denseCertificateMatrix M := by
  exact denseAffineBasisCheck_corrected_basis ζ hz hq hF D _ hg _ M U V
    (denseAffineFoldPresentation_eq ζ hz hq hF f hFrows hwidth g) ok

end
end PrimeFieldFactorization.RiemannRoch
