module

public import FactorizationAlgebra.AffineDenseFold

/-! Multiply two canonical dense affine packets and certify one prime
multiplication stage. A passed stage retains only q columns as input to the
next stage. It does not construct the basis proposal or span witnesses. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix Pointwise
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q m u v s w z : ℕ}

/-- Dense product of two canonical Y packets. In a field entry, compute the
sum of X-convolutions against the folded shifts of the second packet. -/
def denseAffinePacketMul (f : Fin s → K) (a : Fin q → Fin u → K)
    (b : Fin q → Fin v → K) : Fin q → Fin w → K :=
  fun i k => ∑ j : Fin q, denseAffineConvolution (a j)
    (denseAffineFoldColumn (w := v+s) f b j i) k.val

/-- Literal pairwise products for one stage, between q retained columns
and m supplied columns of the prime factor. -/
def denseAffinePrimeStageGenerators (f : Fin s → K) (a : Fin q → Fin q → Fin u → K)
    (g : Fin m → Fin q → Fin v → K) : Fin (q*m) → Fin q → Fin w → K :=
  fun j => let ij := finProdFinEquiv.symm j
           denseAffinePacketMul f (a ij.1) (g ij.2)

/-- Initial q dense columns 1,Y,...,Y^(q-1), in X-width one. -/
def denseAffineUnitPackets : Fin q → Fin q → Fin 1 → K :=
  fun j i _ => if j = i then 1 else 0

/-- The finite check for this stage. Only M's q columns need be retained;
the witnesses certify both directions of span equality at the stage. -/
def denseAffinePrimeStageCheck [DecidableEq K]
    (f : Fin s → K) (a : Fin q → Fin q → Fin u → K) (g : Fin m → Fin q → Fin v → K)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin (q*m) × Fin q) → Fin w → K)
    (V : (Fin (q*m) × Fin q) → Fin q → Fin w → K) : Bool :=
  denseAffineFoldBasisCheck f (denseAffinePrimeStageGenerators (w := u+(v+s)) f a g) M U V

private theorem denseAffinePacketConvolution_polynomial (a : Fin u → K) (b : Fin v → K)
    (hwidth : u+v ≤ w) :
    denseCertificatePolynomial (fun k : Fin w => denseAffineConvolution a b k.val) =
      denseCertificatePolynomial a * denseCertificatePolynomial b := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [denseCertificatePolynomial_coeff, coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (fun k : Fin w => denseAffineConvolution a b k.val) k =
    denseAffineConvolution a b k
  by_cases hk : k < w
  · rw [denseCertificateRead, dite_eq_left hk]
  · rw [denseCertificateRead, dite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 < u
    · have hj : ¬ ij.2 < v := by omega
      simp [denseCertificateRead,hj]
    · simp [denseCertificateRead,hi]

private theorem denseAffinePacketPolynomial_sum {ι : Type*} [Fintype ι]
    (a : ι → Fin w → K) :
    denseCertificatePolynomial (fun k => ∑ j, a j k) =
      ∑ j, denseCertificatePolynomial (a j) := by
  unfold denseCertificatePolynomial
  calc
    _ = ∑ i : Fin w, ∑ j : ι, monomial i.val (a j i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact map_sum (monomial i.val) (fun j => a j i) Finset.univ
    _ = _ := Finset.sum_comm

noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "c" => affineMonomialBasis (F := F) ζ hz hq hF

/-- The arithmetic output represents a literal product in the actual chart. -/
theorem denseAffinePacketMul_value (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (hwidth : u+(v+s) ≤ w) (a : Fin q → Fin u → K) (b : Fin q → Fin v → K) :
    affinePresentationValue (F := F) ζ hz hq hF
      (denseAffineRawPolynomial (denseAffinePacketMul (w := w) f a b)) =
    affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial a) *
      affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial b) := by
  let val := fun {n : ℕ} (a : Fin q → Fin n → K) =>
    affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial a)
  have E {n : ℕ} (a : Fin q → Fin n → K) (i : Fin q) :
      (c).repr (val a) i = denseCertificatePolynomial (a i) := by
    change (c).repr (affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial a)) i = _
    rw [denseAffineRawPolynomial_value, (c).repr_sum_self]
  apply (c).equivFun.injective
  funext i
  change (c).repr (val (denseAffinePacketMul (w := w) f a b)) i =
    (c).repr (val a * val b) i
  rw [E]
  unfold denseAffinePacketMul
  rw [denseAffinePacketPolynomial_sum]
  simp_rw [denseAffinePacketConvolution_polynomial _ _ hwidth,
    denseAffineFoldColumn_repr ζ hz hq hF f hf le_rfl]
  rw [show val a = ∑ j, denseCertificatePolynomial (a j) • c j from
    denseAffineRawPolynomial_value ζ hz hq hF a, Finset.sum_mul]
  let term := fun j : Fin q => (denseCertificatePolynomial (a j) • c j) * val b
  have H : (c).repr (∑ j, term j) = ∑ j, (c).repr (term j) :=
    map_sum (c).repr.toLinearMap term Finset.univ
  rw [H, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [term, smul_apply, smul_eq_mul, val]

/-- The normalized-ring ideal spanned by the literal represented packets. -/
def denseAffinePacketSpan {n : ℕ} (a : Fin n → Fin q → Fin u → K) : Ideal B :=
  Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial (a j))))

theorem denseAffineUnitPackets_span :
    denseAffinePacketSpan (F := F) ζ hz hq hF denseAffineUnitPackets = effectiveAffineIdeal 0 := by
  let t : Fin q := ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩
  have E : denseAffineRawPolynomial (denseAffineUnitPackets (K := K) t) = 1 := by
    unfold denseAffineRawPolynomial
    rw [Finset.sum_eq_single t]
    · simp [denseAffineUnitPackets,denseCertificatePolynomial,t]
    · intro j _ hj
      simp [denseAffineUnitPackets, denseCertificatePolynomial, Ne.symm hj]
    · simp
  rw [show effectiveAffineIdeal (F := F) (q := q) 0 = ⊤ by simp [effectiveAffineIdeal]]
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨t, ?_⟩
  change affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial (denseAffineUnitPackets t)) = 1
  rw [E]
  unfold affinePresentationValue
  rw [map_one,map_one]

theorem denseAffinePrimeStageGenerators_span (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (hwidth : u+(v+s) ≤ w) (a : Fin q → Fin q → Fin u → K) (g : Fin m → Fin q → Fin v → K) :
    denseAffinePacketSpan ζ hz hq hF (denseAffinePrimeStageGenerators (w := w) f a g) =
      denseAffinePacketSpan ζ hz hq hF a * denseAffinePacketSpan ζ hz hq hF g := by
  unfold denseAffinePacketSpan
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    change affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial
      (denseAffinePacketMul (w := w) f (a (finProdFinEquiv.symm j).1) (g (finProdFinEquiv.symm j).2))) ∈ _
    rw [denseAffinePacketMul_value ζ hz hq hF f hf hwidth]
    exact Set.mul_mem_mul (Set.mem_range_self _) (Set.mem_range_self _)
  · intro hx
    obtain ⟨x, ⟨i,rfl⟩, y, ⟨j,rfl⟩, rfl⟩ := Set.mem_mul.mp hx
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    change affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial
      (denseAffinePacketMul (w := w) f (a (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
        (g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2))) = _
    rw [Equiv.symm_apply_apply, denseAffinePacketMul_value ζ hz hq hF f hf hwidth]

omit [NeZero q] in
theorem effectiveAffineIdeal_add_exponents (e e' : P →₀ ℕ) :
    effectiveAffineIdeal (e+e') = effectiveAffineIdeal e * effectiveAffineIdeal e' := by
  exact Finsupp.prod_add_index' (h := fun (p : P) (n : ℕ) => p.asIdeal ^ n)
    (fun p => pow_zero p.asIdeal) (fun p a b => pow_add p.asIdeal a b)

omit [NeZero q] in
theorem effectiveAffineIdeal_single_exponent (p : P) (e : ℕ) :
    effectiveAffineIdeal (Finsupp.single p e) = p.asIdeal ^ e :=
  Finsupp.prod_single_index (by simp)

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

private def affineEffectiveSign (e : P →₀ ℕ) : P →₀ ℤ :=
  e.mapRange Int.ofNat rfl

omit [NeZero q] in
private theorem correctedAffineExponent_of_effective (e : P →₀ ℕ) :
    correctedAffineExponent (F := F) (q := q) (affineEffectiveSign e) = e := by
  have h : affineNegativeDenominator (affineEffectiveSign e) = 1 := by
    have hz₀ : (affineEffectiveSign e).mapRange (fun z => (-z).toNat) (by simp) = 0 := by
      ext p
      simp [affineEffectiveSign]
    simp [affineNegativeDenominator, hz₀, affineBaseDenominator]
  ext p
  have H := correctedAffineExponent_eq (F := F) (q := q) (affineEffectiveSign e) p
  rw [h,map_one] at H
  simp [coverAffinePrincipalCoeff, affineEffectiveSign] at H
  exact_mod_cast H

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem denseAffinePacketSpan_of_basis {I : Ideal B}
    (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I))
    (M : Fin q → Fin q → Fin w → K)
    (hb : affineIdealMatrix ζ hz hq hF b = denseCertificateMatrix M) :
    denseAffinePacketSpan ζ hz hq hF (fun j i => M i j) = I := by
  have E (j : Fin q) : affinePresentationValue ζ hz hq hF
      (denseAffineRawPolynomial (fun i => M i j)) = (b j).val := by
    rw [denseAffineRawPolynomial_value]
    have H (i : Fin q) : denseCertificatePolynomial (M i j) = (c).repr (b j).val i := by
      have hj : b.equivFun.symm (Pi.single j 1) = b j := by
        apply b.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        funext k
        simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
      have hh := affineIdealMatrix_mulVec ζ hz hq hF b (Pi.single j 1)
      rw [hb,hj] at hh
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hh
      exact congrFun hh i
    simp_rw [H]
    exact (c).sum_repr _
  unfold denseAffinePacketSpan
  simp_rw [E]
  apply le_antisymm
  · exact Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact (b j).property)
  · intro x hx
    have H := b.sum_repr (⟨x,hx⟩ : ↥(affineIdealModule I))
    have HH := congrArg (fun y : ↥(affineIdealModule I) => y.val) H
    change (affineIdealModule I).subtype (∑ i, b.repr ⟨x,hx⟩ i • b i) = x at HH
    rw [map_sum] at HH
    rw [← HH]
    apply Ideal.sum_mem
    intro i _
    rw [map_smul, Algebra.smul_def]
    exact (Ideal.span (Set.range fun j => (b j).val)).mul_mem_left _
      (Ideal.subset_span (Set.mem_range_self i))

/-- Given authenticated q columns for the current exponent and generators of
one actual geometric prime, a passed dense stage both certifies a square
basis of the incremented divisor ideal and authenticates the literal same
q output columns as the next stage's generator packets. -/
theorem denseAffinePrimeStageCheck_exact [DecidableEq K]
    (e : P →₀ ℕ) (p : P)
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (hwidth : u+(v+s)+s ≤ w)
    (a : Fin q → Fin q → Fin u → K) (g : Fin m → Fin q → Fin v → K)
    (ha : denseAffinePacketSpan ζ hz hq hF a = effectiveAffineIdeal e)
    (hg : denseAffinePacketSpan ζ hz hq hF g = p.asIdeal)
    (M : Fin q → Fin q → Fin w → K)
    (U : Fin q → (Fin (q*m) × Fin q) → Fin w → K)
    (V : (Fin (q*m) × Fin q) → Fin q → Fin w → K)
    (ok : denseAffinePrimeStageCheck f a g M U V = true) :
    let I := effectiveAffineIdeal (e+Finsupp.single p 1)
    denseAffinePacketSpan ζ hz hq hF (fun j i => M i j) = I ∧
      ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I),
        affineIdealMatrix ζ hz hq hF b = denseCertificateMatrix M := by
  let e' := e + Finsupp.single p 1
  let D := affineEffectiveSign e'
  have hD : correctedAffineIdeal (F := F) (q := q) D = effectiveAffineIdeal e' := by
    rw [correctedAffineIdeal, correctedAffineExponent_of_effective]
  let g' := denseAffinePrimeStageGenerators (w := u+(v+s)) f a g
  have H : denseAffinePacketSpan ζ hz hq hF g' = correctedAffineIdeal (F := F) (q := q) D := by
    rw [denseAffinePrimeStageGenerators_span ζ hz hq hF f hf le_rfl, ha, hg, hD,
      effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_single_exponent, pow_one]
  obtain ⟨b,hb⟩ := denseAffineFoldCheck_corrected_basis ζ hz hq hF D f hf hwidth g' H M U V ok
  have h := denseAffinePacketSpan_of_basis ζ hz hq hF b M hb
  rw [hD] at h
  exact ⟨h, hD ▸ ⟨b,hb⟩⟩

end
end PrimeFieldFactorization.RiemannRoch
