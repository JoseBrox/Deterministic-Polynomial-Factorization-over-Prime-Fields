module

public import FactorizationAlgebra.RetainedNormRankOneLeading
public import FactorizationAlgebra.RetainedNormCRTConverse
public import FactorizationAlgebra.RetainedNormCRTLocal

/-! Literal consistency of the public bounded system, using the
actual normalized roots, actual degree-controlled coefficients,
and one geometric rank-one witness. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K
local notation "κ" => algebraMap Kb L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]

/-- The selected polynomial coefficient columns of the caller are
exactly its genuine finite fractions, in (cyclic index, column) order. -/
def normCRT_reducedCols (E : V) (hs : F.Separable)
    (basis : ∀ b : J, Module.Basis J Ap
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val)))) (i : J × J) : L :=
  affineIdealFractionBasis (basis i.1) (affineNegativeDenominator (normFiniteRequirement D E hs i.1.val)) i.2

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normCRT_head_reconstruct (cols : J × J → L) (u : J × J → Ap) (b : J) :
    (∑ i : J × J, coverPolynomial F (n+1) (u i) * normCommonPackedCols Prod.fst cols i b) =
      hermiteEval (infinityCoverX F (n+1)) (fun j : J => cols (b,j)) (fun j : J => u (b,j)) := by
  classical
  have he (p : Ap) : aeval (infinityCoverX F (n+1)) p = coverPolynomial F (n+1) p := by
    change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
    rw [← coverPolynomial_eq_eval₂]
  rw [hermiteEval,Fintype.sum_prod_type]
  simp only [he,normCommonPackedCols,Pi.single_apply,mul_ite,mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [DecidableEq K] in
private theorem normCRT_genuine_col_finite (E : V) (hs : F.Separable)
    (basis : ∀ b : J, Module.Basis J Ap
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val)))) (i : J × J) :
    normCRT_reducedCols D E hs basis i = 0 ∨ ∀ p : P,
      normFiniteRequirement D E hs i.1.val p ≤ ord (normCRT_reducedCols D E hs basis i) p :=
  (correctedAffineIdeal_fraction_iff (normFiniteRequirement D E hs i.1.val) _).mpr
    ⟨(basis i.1 i.2).val,(basis i.1 i.2).property,rfl⟩

/-- At the chosen point, the literal finite frame built by CRT has
the same vanishing forbidden evaluation as the actual normalized
complete local operator. The reconstruction uses the original t. -/
theorem normCRT_actual_wrap_read (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (tp : Marks → K)
    (source : ∀ t, MarkedBranchSource F (n+1) G (tp t))
    (hprod : F = ∏ t, (X-C (tp t))) (t : Marks)
    (cols : J × J → J → L) (u : J × J → Ap)
    (hc : ∀ i b, cols i b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (cols i b) p)
    (hlocal : letI : Fact (Irreducible (branchLocalEquation F (n+1) (tp t))) :=
      ⟨branchLocal_irreducible F hp (tp t) hs (source t).isRoot⟩
      ∀ j : J, 0 ≤ (Algebra.norm T
        (n4SplitAct (branchLocalDeck F (n+1) (tp t) D.zeta D.zeta_pow_eq_one)
          (branchSourceScale hp hs (source t))
          (fun b => branchCoverMap F (n+1) (tp t) (∑ i, coverPolynomial F (n+1) (u i) * cols i b))
          (branchLocalPowerBasis F (n+1) (tp t) j))).order)
    (s j : J) (hjs : j.val < s.val) :
    ∑ b : J, D.zeta^(j.val*b.val) *
      (n2FramedWeights (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one cols) u s b).eval (tp t) = 0 := by
  let _ : Fact (Irreducible (branchLocalEquation F (n+1) (tp t))) :=
    ⟨branchLocal_irreducible F hp (tp t) hs (source t).isRoot⟩
  let r := branchSourceScale hp hs (source t)
  let c (b : J) : L := ∑ i, coverPolynomial F (n+1) (u i) * cols i b
  have H := normCRT_local_wrap_necessary D (tp t) r c hs (source t).isRoot hlocal s j hjs
  have hscalar (x : K) (v : T) : (infinityConst x * v).coeff 0 = x * v.coeff 0 := by
    change (infinityPS (PowerSeries.C x) * v).coeff 0 = _
    rw [HahnSeries.ofPowerSeries_C]
    exact HahnSeries.coeff_single_zero_mul
  have hreg (b : J) (i : J × J) :
      ∃ V₀ : PowerSeries K, branchNormalizedCoeff F (n+1) (tp t) D.zeta D.zeta_pow_eq_one
        r (cols i) s b = infinityPS V₀ := by
    obtain ⟨V₀,hV⟩ := branchNorm_sourceColumn_regular D E E₀ a hN0 G hG hp ho hq hs (tp t)
      (source t) (cols i) (hc i) s b
    exact ⟨V₀,hV.symm⟩
  unfold branchNorm_weightColumn at H
  rw [HahnSeries.coeff_sum] at H
  simp_rw [hscalar] at H
  unfold c at H
  simp_rw [fun b => branchNormalizedResidue_assembled F (n+1) (tp t) D.zeta D.zeta_pow_eq_one
    r cols u s b (hreg b)] at H
  have hf (b : J) (i : J × J) :
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one cols (s,b) i).eval (tp t) =
        branchNormalizedResidueCols F (n+1) (tp t) D.zeta D.zeta_pow_eq_one r cols (s,b) i :=
    branchSourceCRTFrame_eval tp source hp hs D.zeta D.zeta_pow_eq_one cols hprod t (s,b) i
  simp only [n2FramedWeights,eval_finsetSum,eval_mul,hf]
  simpa only [mul_comm ((u _).eval (tp t))] using H

/-- The real finite and infinity system is consistent, using exactly
one retained bounded vector. The freely chosen image vector may
be the all-sheet vector, or e₀ for the unchanged existing N4 caller. -/
theorem normCRT_geometric_bounded_success (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (hsplit : F.Splits) (tp : Marks → K)
    (source : ∀ t, MarkedBranchSource F (n+1) G (tp t))
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (basis : ∀ b : J, Module.Basis J Ap
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (δ : J × J → ℕ)
    (hli : ∀ b : J, LinearIndependent K (fun i : J =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r))
        (normCRT_reducedCols D E hs basis (b,i))))
    (hδ : ∀ i : J × J, normInfinityHeight D (fun r : J => postNormPrefix D E i.1.val (.inr r))
      (normCRT_reducedCols D E hs basis i) = -(δ i : ℤ))
    (v : J → K) (hv0 : v 0 = 1) :
    let cols := normCRT_reducedCols D E hs basis
    let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols Prod.fst cols)
    let Lframe := (normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G Prod.fst cols δ)
    ∃ ty, solveBoundedNormRelation δ F Cframe (n2KernelCols D.zeta)
      (normLeadingEntries Lframe) normLeadingTarget = some ty := by
  classical
  have hv : v ≠ 0 := fun h => one_ne_zero (hv0.symm.trans (congrFun h 0))
  have hn : 0 < n := by have := hp.two_le; omega
  let ht (t : Marks) := (source t).isRoot
  let localFacts (t : Marks) : Fact (Irreducible (branchLocalEquation F (n+1) (tp t))) :=
    ⟨branchLocal_irreducible F hp (tp t) hs (ht t)⟩
  let r (t : Marks) := branchSourceScale hp hs (source t)
  have Hconj (t : Marks) :
      letI : Fact (Irreducible (branchLocalEquation F (n+1) (tp t))) := localFacts t
      ∃ z : (BranchLocalField F (n+1) (tp t))ˣ, ∀ (c : J → L) (x : L),
        branchCoverMap F (n+1) (tp t) (n4SplitAct σ (a : L) c x) =
          (z : BranchLocalField F (n+1) (tp t)) *
          n4SplitAct (branchLocalDeck F (n+1) (tp t) D.zeta D.zeta_pow_eq_one) (r t)
            (fun b => branchCoverMap F (n+1) (tp t) (c b))
            (branchCoverMap F (n+1) (tp t) x / (z : BranchLocalField F (n+1) (tp t))) := by
    let _ := localFacts t
    apply markedGluing_localConjugate F n (tp t) D.zeta (splitInfinity_primitive D) (a : L) (r t)
    · rw [hG]
      exact branchSourceScale_norm hp hs ho hq D.zeta D.zeta_pow_eq_one (source t)
    · exact a.ne_zero
  choose z hz using Hconj
  let μ (t : Marks) := (Algebra.norm T (z t : BranchLocalField F (n+1) (tp t))).order
  let E₁ := markedGluing_adjust hs tp ht E₀ μ
  have hN1 : E = divisor a + (E₁ - deck E₁) :=
    markedGluing_adjust_N0 D hs tp ht E E₀ a hN0 μ
  obtain ⟨m,s,t,htr,hsf,htf,htraff,hi,hfix⟩ :=
    normRankOne_gauge_section_withTrace D E E₁ a hN1 hs hsplit hq hn v hv
  obtain ⟨hA,hB,_,_⟩ := normRankOne_divisors D E₁ hs hsplit hq m s t hsf htf
    (fun j => ⟨(hi j).1,(hi j).2.1⟩)
  let ĉ := normRankOneCyclicCoeffs D a s t
  let cols := normCRT_reducedCols D E hs basis
  have hco (b : J) := normRankOne_coeff_orders D E E₁ a s t hN1 hs m hA hB b
  have Hp (b : J) := normRankOne_coefficient_polynomials D E hs b (basis b) (fun i => δ (b,i))
    (hli b) (fun i => hδ (b,i)) (ĉ b) (hco b).1 (hco b).2.1 (hco b).2.2
  choose u hu hdeg using Hp
  let U (i : J × J) := u i.1 i.2
  let pack := normCommonPackedCols Prod.fst cols
  have hcoeff (b : J) : (∑ i : J × J, coverPolynomial F (n+1) (U i) * pack i b) = ĉ b := by
    rw [normCRT_head_reconstruct,hu b]
    rfl
  have hpack (i : J × J) (b : J) : pack i b = 0 ∨ ∀ p : P,
      normFiniteRequirement D E hs b.val p ≤ ord (pack i b) p := by
    by_cases h : b = i.1
    · subst b
      simpa [pack,normCommonPackedCols] using normCRT_genuine_col_finite D E hs basis i
    · exact Or.inl (by simp [pack,normCommonPackedCols,Pi.single_eq_of_ne h])
  let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack
  have hvan (i : Marks) (p j : J) (hj : j.val < p.val) :
      ∑ b : J, D.zeta^(j.val*b.val) * (n2FramedWeights Cframe U p b).eval (tp i) = 0 := by
    apply normCRT_actual_wrap_read D E E₁ a G hN1 hG hp ho hq hs tp source hprod i pack U hpack _ p j hj
    let _ := localFacts i
    intro k
    simp_rw [hcoeff]
    have hm : -E₁ (.inl (markedAffineCenter hs (tp i) (ht i))) = μ i := by
      change -(markedGluing_adjust hs tp ht E₀ μ (.inl (markedAffineCenter hs (tp i) (ht i)))) = μ i
      rw [markedGluing_adjust_at hs tp ht E₀ μ hinj i,neg_neg]
    exact normCRT_local_basis_of_affine D (tp i) E₁ a ĉ (r i) (z i)
      hs (ht i) hq hm (hz i ĉ) (normRankOne_affine_stable D E₁ a s t hsf htraff) k
  obtain ⟨Y,hY,hfinite⟩ := n2CRT_coupled_complete D.zeta (splitInfinity_primitive D) F D.monic tp hprod hinj Cframe U hvan
  let Lframe := (normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G Prod.fst cols δ)
  let S (j : J) := normInfinityScaled D (fun l => E₁ (.inr l)) (s : L) m j
  let W (j : J) := normInfinityScaled D (fun l => -E₁ (.inr l)) (t : L) (-m) j
  let g := normGaugeDiagonal D E E₁ a
  let φ (j : J) := ((g j)⁻¹ * W j).coeff 0
  have hG0 : G ≠ 0 := hG ▸ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hlead : normGaugeFiniteLeadingFrame D E G Prod.fst cols δ
      (fun i => (U i).coeff (δ i)) = Matrix.vecMulVec v φ := by
    apply Matrix.ext
    intro j k
    rw [normRankOne_literal_leading D E G hG0 (normGaugeWrap_order D E E₁ a G hN1 hG)
      cols δ U (fun i => (hδ i).le) (fun i => hdeg i.1 i.2) ĉ hu,
      normRankOne_cyclic_gauge_matrix D E E₁ a s t G m hN1 hG]
    change ((g j * S j) * ((g k)⁻¹ * W k)).coeff 0 = v j * φ k
    have hj : g j * S j ∈ branchNormRegular :=
      Subring.mul_mem _ (normRankOne_gauge_order D E E₁ a hN1 j).2.2.1 (hi j).1
    rw [normRankOne_coeff _ _ hj (hi k).2.2.2]
    exact congrArg (fun w => w * φ k) (hi j).2.2.1
  apply solveBoundedNormRelation_complete δ F Cframe (n2KernelCols D.zeta)
    (normLeadingEntries Lframe) normLeadingTarget D.monic U Y
  refine ⟨fun i k hk => coeff_eq_zero_of_natDegree_lt ((hdeg i.1 i.2).trans_lt hk),hY,hfinite,?_⟩
  intro o
  rw [normLeadingEntries_auth,LinearMap.comp_apply,hlead]
  exact normBoundaryChange_observe v φ hv0 hfix o

/-- The scalar N4 caller as it actually exists already returns a
nonzero norm solution when presented with the original e₀ boundary.
The stronger all-sheet boundary uses the separate constant change. -/
theorem normCRT_geometric_n4 (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (hsplit : F.Splits) (tp : Marks → K)
    (source : ∀ t, MarkedBranchSource F (n+1) G (tp t))
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (basis : ∀ b : J, Module.Basis J Ap
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (δ : J × J → ℕ)
    (hli : ∀ b : J, LinearIndependent K (fun i : J =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r))
        (normCRT_reducedCols D E hs basis (b,i))))
    (hδ : ∀ i : J × J, normInfinityHeight D (fun r : J => postNormPrefix D E i.1.val (.inr r))
      (normCRT_reducedCols D E hs basis i) = -(δ i : ℤ)) :
    let cols := normCRT_reducedCols D E hs basis
    let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols Prod.fst cols)
    let Lframe := normGaugeFiniteLeadingFrame D E G Prod.fst cols δ
    ∃ h : Lˣ, solveBoundedNormN4Power D δ Cframe (n2KernelCols D.zeta) Lframe
      G (normCommonPackedCols Prod.fst cols) = some h ∧ Algebra.norm Kb (h : L) = G := by
  classical
  let v : J → K := Pi.single 0 1
  have hv : v 0 = 1 := by simp [v]
  obtain ⟨⟨u,y⟩,hsolve⟩ := normCRT_geometric_bounded_success D E E₀ a G hN0 hG hp ho hq hs hsplit
    tp source hprod hinj basis δ hli hδ v hv
  have H : normBoundaryChange v = LinearMap.id := by
    apply LinearMap.ext
    intro M
    have hz : normBoundaryShift v = 0 := by simp [normBoundaryShift,v]
    change (1-normBoundaryShift v)*M*(1+normBoundaryShift v) = M
    rw [hz,sub_zero,add_zero,one_mul,mul_one]
  rw [H,LinearMap.id_comp] at hsolve
  exact normGauge_CRT_returned_n4 D E E₀ a hN0 G hG hp ho hq hs tp source hprod hinj
    Prod.fst (normCRT_reducedCols D E hs basis) δ (normCRT_genuine_col_finite D E hs basis)
    (fun i => (hδ i).le) u y hsolve

end
end PrimeFieldFactorization.RiemannRoch
