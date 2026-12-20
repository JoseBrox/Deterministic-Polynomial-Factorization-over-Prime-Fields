module

public import FactorizationAlgebra.RetainedCompleteFibre
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.KummerPolynomial

/-! Prime-degree binomial fibre factor tags. The only possible tags are
zero radicand, a supplied nonzero root, or certified absence of a root.
The dense block is generated and authenticated from the tag. A root
decision and an algorithm for finding one remain outside this module. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q u v : ℕ}

/-- An arithmetic outcome, not a purported root-search procedure. -/
inductive PrimeBinomialFibreTag (K : Type)
  | zero
  | root (width : ℕ) (lift : Fin width → K)
  | noRoot

abbrev PrimeBinomialFibreTag.count (q : ℕ) : PrimeBinomialFibreTag K → ℕ
  | .zero => 1
  | .root _ _ => q
  | .noRoot => 1

abbrev PrimeBinomialFibreTag.factorDegree (q : ℕ) (tag : PrimeBinomialFibreTag K) :
    Fin (tag.count q) → ℕ :=
  match tag with
  | .zero => fun _ => 1
  | .root _ _ => fun _ => 1
  | .noRoot => fun _ => q

abbrev PrimeBinomialFibreTag.lowerWidth (v : ℕ) : PrimeBinomialFibreTag K → ℕ
  | .zero => 0
  | .root w _ => w
  | .noRoot => v

abbrev PrimeBinomialFibreTag.power (q : ℕ) (tag : PrimeBinomialFibreTag K) :
    Fin (tag.count q) → ℕ :=
  match tag with
  | .zero => fun _ => q
  | .root _ _ => fun _ => 1
  | .noRoot => fun _ => 1

abbrev PrimeBinomialFibreTag.lower (q : ℕ) (ζ : K) (f : Fin v → K) (tag : PrimeBinomialFibreTag K) :
    (i : Fin (tag.count q)) → Fin (tag.factorDegree q i) → Fin (tag.lowerWidth v) → K :=
  match tag with
  | .zero => fun _ _ => Fin.elim0
  | .root _ rootLift => fun i _ k => -(ζ^i.val * rootLift k)
  | .noRoot => fun _ j k => if j.val=0 then -f k else 0

/-- All base, residue-factor, and multiplicity packets consumed by the
existing complete-fibre caller. In the split case one coefficient table
is sufficient for all q roots, because ζ comes from K. -/
abbrev PrimeBinomialFibreTag.block (q : ℕ) (ζ : K) (base : Fin u → K) (f : Fin v → K)
    (tag : PrimeBinomialFibreTag K) (sign : Fin (tag.count q) → ℤ) : RetainedFibreBlock K :=
  ⟨u,base,tag.count q,tag.factorDegree q,tag.lowerWidth v,tag.lower q ζ f,tag.power q,sign⟩

/-- Only geometric correctness of the selected root outcome is required. -/
def PrimeBinomialFibreTag.Accepts (q : ℕ) (π F : K[X])
    (tag : PrimeBinomialFibreTag K) : Prop :=
  let θ := AdjoinRoot.mk π
  match tag with
  | .zero => θ F = 0
  | .root _ lift => θ F ≠ 0 ∧ (θ (denseCertificatePolynomial lift)) ^ q = θ F
  | .noRoot => ∀ y : AdjoinRoot π, y ^ q ≠ θ F

/-- The arithmetic alternatives are exhaustive as a proposition.
The use of classical choice here deliberately does not implement a
root finder or a no-root decision. -/
theorem existsPrimeBinomialFibreTag (q : ℕ) (π F : K[X]) :
    ∃ tag : PrimeBinomialFibreTag K, tag.Accepts q π F := by
  classical
  let θ := AdjoinRoot.mk π
  by_cases hz : θ F = 0
  · exact ⟨.zero,hz⟩
  · by_cases hr : ∃ r : AdjoinRoot π, r^q = θ F
    · obtain ⟨r,hr⟩ := hr
      obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective r
      let a := fun i : Fin (p.natDegree+1) => p.coeff i.val
      have ha : denseCertificatePolynomial a = p := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro k
        rw [denseCertificatePolynomial_coeff,denseCertificateRead]
        by_cases H : k < p.natDegree+1
        · rw [dite_eq_left H]
        · rw [dite_eq_right H, coeff_eq_zero_of_natDegree_lt (by omega)]
      refine ⟨.root _ a,hz,?_⟩
      change (θ (denseCertificatePolynomial a))^q = _
      rw [ha,hp]
      exact hr
    · exact ⟨.noRoot,fun r h => hr ⟨r,h⟩⟩

private theorem primeBinomial_dense_mul {w : ℕ} (a : Fin w → K) (r : K) :
    denseCertificatePolynomial (fun i => r * a i) =
      Polynomial.C r * denseCertificatePolynomial a := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hk : k < w <;> simp [denseCertificateRead,hk]

private theorem primeBinomial_dense_zero {w : ℕ} :
    denseCertificatePolynomial (fun _ : Fin w => (0 : K)) = 0 := by
  simp [denseCertificatePolynomial]

private theorem primeBinomial_monicLinear {w : ℕ} (a : Fin w → K) :
    affinePrimeMonicLift (fun (_ : Fin 1) => a) =
      X + Polynomial.C (denseCertificatePolynomial a) := by
  simp [affinePrimeMonicLift,affineRowsPolynomial]

private theorem primeBinomial_monicNoRoot (f : Fin v → K) (hpos : 0 < q) :
    affinePrimeMonicLift (fun j : Fin q => fun k => if j.val=0 then -f k else 0) =
      X^q - Polynomial.C (denseCertificatePolynomial f) := by
  unfold affinePrimeMonicLift affineRowsPolynomial
  rw [Finset.sum_eq_single (⟨0,hpos⟩ : Fin q)]
  · have H : (fun k : Fin v => -f k) = fun k => (-1:K)*f k := by funext k; simp
    simp only [ite_true,monomial_zero_left]
    rw [H,primeBinomial_dense_mul,map_neg,map_one,neg_one_mul,map_neg,sub_eq_add_neg]
  · intro j _ hj
    have H : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [H,primeBinomial_dense_zero]
  · simp

theorem primeBinomial_zero_factor (ζ : K) (base : Fin u → K) (f : Fin v → K)
    (sgn : Fin 1 → ℤ) (i : Fin 1) :
    ((PrimeBinomialFibreTag.zero : PrimeBinomialFibreTag K).block q ζ base f sgn).factor i = X := by
  change (affinePrimeMonicLift (fun (_ : Fin 1) => Fin.elim0 : Fin 1 → Fin 0 → K)).map
    (AdjoinRoot.mk (denseCertificatePolynomial base)) = X
  rw [primeBinomial_monicLinear]
  have H : (Fin.elim0 : Fin 0 → K) = fun _ => 0 := funext (fun k => Fin.elim0 k)
  rw [H,primeBinomial_dense_zero,C_0,add_zero,Polynomial.map_X]

theorem primeBinomial_root_factor (ζ : K) (base : Fin u → K) (f : Fin v → K)
    {w : ℕ} (root : Fin w → K) (sgn : Fin q → ℤ) (i : Fin q) :
    ((PrimeBinomialFibreTag.root w root).block q ζ base f sgn).factor i =
      X - Polynomial.C (((AdjoinRoot.of (denseCertificatePolynomial base)) ζ)^i.val *
        (AdjoinRoot.mk (denseCertificatePolynomial base)) (denseCertificatePolynomial root)) := by
  let π := denseCertificatePolynomial base
  let θ := AdjoinRoot.mk π
  change (affinePrimeMonicLift (fun (_ : Fin 1) k => -(ζ^i.val * root k))).map θ = _
  rw [primeBinomial_monicLinear]
  have H : (fun k : Fin w => -(ζ^i.val * root k)) = fun k => -(ζ^i.val) * root k := by
    funext k
    rw [neg_mul]
  rw [H,primeBinomial_dense_mul,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have E : θ (Polynomial.C (-(ζ^i.val))) = -((AdjoinRoot.of π) ζ)^i.val := by
    change (AdjoinRoot.of π) (-(ζ^i.val)) = _
    rw [map_neg,map_pow]
  rw [θ.map_mul,E,neg_mul,map_neg]
  change X + -Polynomial.C (((AdjoinRoot.of π) ζ)^i.val * θ (denseCertificatePolynomial root)) =
    (X : (AdjoinRoot π)[X]) - Polynomial.C (((AdjoinRoot.of π) ζ)^i.val * θ (denseCertificatePolynomial root))
  exact (sub_eq_add_neg _ _).symm

theorem primeBinomial_noRoot_factor (ζ : K) (base : Fin u → K) (f : Fin v → K)
    (sgn : Fin 1 → ℤ) (i : Fin 1) (hpos : 0 < q) :
    ((PrimeBinomialFibreTag.noRoot : PrimeBinomialFibreTag K).block q ζ base f sgn).factor i =
      X^q - Polynomial.C ((AdjoinRoot.mk (denseCertificatePolynomial base)) (denseCertificatePolynomial f)) := by
  change (affinePrimeMonicLift (fun j : Fin q => fun k => if j.val=0 then -f k else 0)).map
    (AdjoinRoot.mk (denseCertificatePolynomial base)) = _
  rw [primeBinomial_monicNoRoot f hpos,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  rfl

/-- Every arithmetic outcome yields the actual complete certified fibre
block. For a no-root outcome the pinned prime-degree Kummer theorem is
the irreducibility proof. -/
theorem primeBinomialFibreBlock_certified (hp : Nat.Prime q) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (base : Fin u → K) (hm : (denseCertificatePolynomial base).Monic)
    (hπ : Irreducible (denseCertificatePolynomial base))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (tag : PrimeBinomialFibreTag K)
    (h : tag.Accepts q (denseCertificatePolynomial base) F)
    (sgn : Fin (tag.count q) → ℤ) :
    (tag.block q ζ base f sgn).Certified F q := by
  let π := denseCertificatePolynomial base
  let θ := AdjoinRoot.mk π
  let : Fact (Irreducible π) := ⟨hπ⟩
  let : Fact (Irreducible (denseCertificatePolynomial base)) := ⟨hπ⟩
  have E : (equation F q).map θ = (X ^ q - Polynomial.C (θ F) : (AdjoinRoot π)[X]) := by
    simp [equation]
  cases tag with
  | zero =>
    change θ F = 0 at h
    refine ⟨hm,hπ,?_,?_,?_,?_⟩
    · intro i
      rw [primeBinomial_zero_factor]
      change Irreducible (X : (AdjoinRoot π)[X])
      exact irreducible_X
    · intro i j _
      exact Subsingleton.elim _ _
    · intro i
      exact hp.pos
    · rw [Fin.prod_univ_one,primeBinomial_zero_factor]
      change (X : (AdjoinRoot π)[X])^q = (equation F q).map θ
      rw [E,h,Polynomial.C_0,sub_zero]
  | root w rootLift =>
    let α := θ (denseCertificatePolynomial rootLift)
    let ζ₀ := AdjoinRoot.of π ζ
    change θ F ≠ 0 ∧ α^q = θ F at h
    have hz₀ : IsPrimitiveRoot ζ₀ q := hζ.map_of_injective (AdjoinRoot.of π).injective
    have ha : α ≠ 0 := by
      intro H
      apply h.1
      rw [← h.2,H,zero_pow hp.ne_zero]
    refine ⟨hm,hπ,?_,?_,?_,?_⟩
    · intro i
      rw [primeBinomial_root_factor]
      exact irreducible_X_sub_C _
    · intro i j H
      rw [primeBinomial_root_factor,primeBinomial_root_factor] at H
      have E₀ : ζ₀^i.val * α = ζ₀^j.val * α := by
        have E' := congrArg (fun p : (AdjoinRoot π)[X] => p.coeff 0) H
        change (X - Polynomial.C (ζ₀^i.val * α)).coeff 0 =
          (X - Polynomial.C (ζ₀^j.val * α)).coeff 0 at E'
        simpa only [coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,neg_inj] using E'
      exact Fin.ext (hz₀.pow_inj i.isLt j.isLt (mul_right_cancel₀ ha E₀))
    · intro i
      exact Nat.one_pos
    · have hp' := X_pow_sub_C_eq_prod hz₀ hp.pos h.2
      rw [← Fin.prod_univ_eq_prod_range (fun n => (X : (AdjoinRoot π)[X]) - Polynomial.C (ζ₀^n*α))] at hp'
      change (∏ i : Fin q, ((PrimeBinomialFibreTag.root w rootLift).block q ζ base f sgn).factor i ^ (1:ℕ)) =
        (equation F q).map θ
      calc
        _ = ∏ i : Fin q, (X - Polynomial.C (ζ₀^i.val*α) : (AdjoinRoot π)[X]) := by
          apply Finset.prod_congr rfl
          intro i _
          exact (pow_one _).trans (primeBinomial_root_factor ζ base f rootLift sgn i)
        _ = _ := hp'.symm.trans E.symm
  | noRoot =>
    change ∀ y : AdjoinRoot π, y^q ≠ θ F at h
    refine ⟨hm,hπ,?_,?_,?_,?_⟩
    · intro i
      rw [primeBinomial_noRoot_factor ζ base f sgn i hp.pos,hf]
      exact irreducible_X_pow_sub_C_of_prime hp h
    · intro i j _
      exact Subsingleton.elim _ _
    · intro i
      exact Nat.one_pos
    · rw [Fin.prod_univ_one,primeBinomial_noRoot_factor ζ base f sgn 0 hp.pos,hf]
      change ((X ^ q - Polynomial.C (θ F) : (AdjoinRoot π)[X])) ^ (1:ℕ) = (equation F q).map θ
      rw [pow_one,E]

/-- A downstairs prime and the single arithmetic outcome plus the
actual signed entries in its resulting labelled factor order. -/
structure RetainedPrimeBinomialInput (K : Type) (q : ℕ) where
  baseWidth : ℕ
  base : Fin baseWidth → K
  tag : PrimeBinomialFibreTag K
  signed : Fin (tag.count q) → ℤ

abbrev RetainedPrimeBinomialInput.block (A : RetainedPrimeBinomialInput K q) (ζ : K) (f : Fin v → K) :
    RetainedFibreBlock K :=
  A.tag.block q ζ A.base f A.signed

structure RetainedPrimeBinomialInput.Valid (A : RetainedPrimeBinomialInput K q) (F : K[X]) : Prop where
  monic : (denseCertificatePolynomial A.base).Monic
  irreducible : Irreducible (denseCertificatePolynomial A.base)
  outcome : A.tag.Accepts q (denseCertificatePolynomial A.base) F

theorem RetainedPrimeBinomialInput.Valid.certified (A : RetainedPrimeBinomialInput K q)
    (hA : A.Valid F) (hp : Nat.Prime q) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) :
    (A.block ζ f).Certified F q :=
  primeBinomialFibreBlock_certified hp ζ hζ A.base hA.monic hA.irreducible f hf A.tag hA.outcome A.signed

structure RetainedPrimeBinomialSuite (K : Type) (q : ℕ) where
  count : ℕ
  slots : Fin count → RetainedPrimeBinomialInput K q
  req : Fin q → ℤ

abbrev RetainedPrimeBinomialSuite.fibres (A : RetainedPrimeBinomialSuite K q) (ζ : K) (f : Fin v → K) :
    RetainedFibreSuite K q :=
  ⟨A.count,fun i => (A.slots i).block ζ f,A.req⟩

section Actual

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable {d : ℕ} (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (hp : Nat.Prime q) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)

/-- Only the factorization certificate is replaced. Original signed label
values and coverage by distinct downstairs polynomials are still input. -/
def RetainedPrimeBinomialSuite.Authentic (A : RetainedPrimeBinomialSuite K q)
    (W : SplitCoverDivisor F q) : Prop :=
  ∃ htags : ∀ i, (A.slots i).Valid F,
    Function.Injective (fun i => denseCertificatePolynomial (A.slots i).base) ∧
    (∀ p ∈ (preparedPrincipalFinite W).support,
      ∃ i, affinePrimeBasePolynomial p = denseCertificatePolynomial (A.slots i).base) ∧
    A.req = preparedPrincipalInfinity W ∧
    ∀ i j, (A.slots i).signed j = preparedPrincipalFinite W
      ((RetainedPrimeBinomialInput.Valid.certified (A.slots i) (htags i) hp D.zeta hz f hf).place D hz hq hF j)

theorem RetainedPrimeBinomialSuite.Authentic.toFibre (A : RetainedPrimeBinomialSuite K q)
    (W : SplitCoverDivisor F q) (auth : RetainedPrimeBinomialSuite.Authentic D hz hq hF hp f hf A W) :
    RetainedFibreSuite.Authentic D hz hq hF (A.fibres D.zeta f) W := by
  obtain ⟨ht,hd,hc,hr,hs⟩ := auth
  exact ⟨fun i => RetainedPrimeBinomialInput.Valid.certified (A.slots i) (ht i) hp D.zeta hz f hf,
    hd,hc,hr,hs⟩

variable [DecidableEq K]

/-- The arithmetic tag compiler runs in the existing genuine complete-
fibre and joint retained binary caller. No root search is performed. -/
def runRetainedJointFromBinomialTags (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedPrimeBinomialSuite K q) (N : ℕ) :
    Option (JointRetainedSelected (fun t => ((A t).fibres ζ f).signedInput.compile.level f)) :=
  runRetainedJointFromFibreBlocks d ζ f (fun t => (A t).fibres ζ f) N

/-- All legal levels feed the real signed retained tester from the
three binomial outcome tags. The same chosen vector is normalized by
the existing correction circuit. -/
theorem runRetainedJointFromBinomialTags_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (A : ℕ → RetainedPrimeBinomialSuite K q)
    (auth : ∀ t < N, RetainedPrimeBinomialSuite.Authentic D hz hq hF hp f hf (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJointFromBinomialTags d D.zeta f A N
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
  runRetainedJointFromFibreBlocks_exact D hz hq hF N divisors Wlast hW correction hD Cval Bval
    Crows Brows hC hB f hf (fun t => (A t).fibres D.zeta f)
    (fun t ht => RetainedPrimeBinomialSuite.Authentic.toFibre D hz hq hF hp f hf (A t) _ (auth t ht))

end Actual

end PrimeFieldFactorization.RiemannRoch
