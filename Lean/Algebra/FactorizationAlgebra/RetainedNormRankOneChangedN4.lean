module

public import FactorizationAlgebra.RetainedNormRankOneCaller

/-! The changed all-sheet infinity boundary uses the same successful
CRT vector for N4. The constant change preserves characteristic
polynomials, so no second bounded solve is required. -/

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
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {Marks I : Type} [Fintype Marks] [DecidableEq Marks] [Fintype I] [DecidableEq I]

omit [DecidableEq K] in
theorem normBoundaryChange_charpoly (v : J → K) (hv : v 0 = 1) (M : Matrix J J K) :
    (normBoundaryChange v M).charpoly = M.charpoly := by
  change (((1-normBoundaryShift v)*M)*(1+normBoundaryShift v)).charpoly = _
  rw [Matrix.charpoly_mul_comm,← mul_assoc,(normBoundaryChange_inverse v hv).1,one_mul]

/-- Comparison for the actual returned, changed-frame column.
The finite matrix and the genuine infinity chart are authenticated
using the same u. The change preserves the very characteristic
polynomial used by the already verified retained N4 read-back. -/
theorem normGauge_changed_CRT_returned_n4 (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (tp : Marks → K)
    (source : ∀ t, MarkedBranchSource F (n+1) G (tp t))
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (b : I → J) (cols : I → L) (δ : I → ℕ)
    (hc : ∀ i, cols i = 0 ∨ ∀ p : P, normFiniteRequirement D E hs (b i).val p ≤ ord (cols i) p)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (cols i) ≤ -(δ i : ℤ))
    (v : J → K) (hv : v 0 = 1)
    (u : I → Ap) (y : N2KernelIndex (n+1) → Ap)
    (hrow : solveBoundedNormRelation δ F
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b cols))
      (n2KernelCols D.zeta)
      (normLeadingEntries ((normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G b cols δ)))
      normLeadingTarget = some (u,y)) :
    ∃ h : Lˣ, solveBoundedNormN4Power D δ
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b cols))
      (n2KernelCols D.zeta) ((normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G b cols δ))
      G (normCommonPackedCols b cols) = some h ∧ Algebra.norm Kb (h : L) = G := by
  let pack := normCommonPackedCols b cols
  let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack
  let Lframe := normGaugeFiniteLeadingFrame D E G b cols δ
  let Lchange := (normBoundaryChange v).comp Lframe
  have H (i : I) (j : J) : pack i j = 0 ∨
      ∀ p : P, normFiniteRequirement D E hs j.val p ≤ ord (pack i j) p := by
    by_cases hj : j = b i
    · subst j
      simpa [pack,normCommonPackedCols] using hc i
    · exact Or.inl (by simp [pack,normCommonPackedCols,Pi.single_eq_of_ne hj])
  obtain ⟨E₁,hN1,_,M,hM⟩ := branchNorm_returned_polynomialMatrix D E E₀ a hN0 G hG hp ho hq hs
    tp source hprod hinj pack H δ u y (normLeadingEntries Lchange) normLeadingTarget hrow
  let basis := normFiniteMatchedBasis D E₁ hs hq
  let A := LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (n4ChosenBaseCoefficients pack u))
  let U := normGaugeMatchedUnit D E E₁ a basis
  have hord := normGaugeWrap_order D E E₁ a G hN1 hG
  have hr := (branchNormRegular_iff _).mpr hord.symm.le
  let localCols := normGaugePreparedColumns D E G b cols δ hr hδ
  have hdeg (i : I) : (u i).natDegree ≤ δ i :=
    natDegree_le_iff_coeff_eq_zero.mpr ((solveBoundedNormRelation_sound δ F Cframe
      (n2KernelCols D.zeta) (normLeadingEntries Lchange) normLeadingTarget D.monic u y hrow).1.1 i)
  have hcol (i : I) :
      U.val * (LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (pack i))).map infinityRatFuncMap * U.val⁻¹ =
        (infinityMonomial (δ i : ℤ) : T) • (localCols i).map infinityPS := by
    dsimp only [U,pack,normCommonPackedCols,localCols,normGaugePreparedColumns]
    rw [normGaugePowerColumn_map]
    simpa only [neg_neg] using normGauge_localColumn_conj D E E₁ a G hG (b i) (cols i) (-(δ i : ℤ)) basis
  have hinf : U.val * A.map (infinityRatFuncMap (K := K)) * U.val⁻¹ =
      (n4LeadingSection δ u localCols).map infinityPS := by
    dsimp only [A]
    rw [n4ChosenBase_action_matrix D]
    exact n4LeadingSection_matrix δ u _ localCols U hdeg hcol
  have hchar := n4GlobalLeading_charpoly A M U (n4LeadingSection δ u localCols) hM hinf
  have hG0 : G ≠ 0 := hG ▸ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hz : Lframe = n4NormalizedLeadingFrame localCols := by
    unfold Lframe localCols
    rw [normGaugeFiniteLeadingFrame_eq D E G hG0 hord b cols δ hδ,normGaugeLeadingFrame_eq D E G b cols δ hr hδ]
  have hC : (n4SplitAct σ (a : L) (n4ChosenBaseCoefficients pack u)).charpoly =
      ((Lchange (fun i => (u i).coeff (δ i))).charpoly).map coverConstant := by
    change (LinearMap.toMatrix basis basis
      (n4SplitAct σ (a : L) (n4ChosenBaseCoefficients pack u))).charpoly = _ at hchar
    rw [LinearMap.charpoly_toMatrix,n4NormalizedLeadingFrame_eq,← hz] at hchar
    rw [show Lchange = (normBoundaryChange v).comp Lframe from rfl,LinearMap.comp_apply,
      normBoundaryChange_charpoly v hv]
    exact hchar
  obtain ⟨h,hh,_,hn⟩ := solveBoundedNormN4Power_of_returned D δ Cframe (n2KernelCols D.zeta)
    Lchange G D.monic pack u y hrow ⟨a,hG,hC⟩
  exact ⟨h,hh,hn⟩

/-- Real successful N4 on the all-sheet boundary of the public
caller. The only preparation inputs are the authentic marked root
records and actual reduced basis/width data. The affine consistency
proof and the norm read-back use one and the same bounded call. -/
theorem normCRT_geometric_n4_allSheets (E E₀ : V) (a : Lˣ) (G : Kb)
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
    let Lframe := (normBoundaryChange (fun _ : J => 1)).comp (normGaugeFiniteLeadingFrame D E G Prod.fst cols δ)
    ∃ h : Lˣ, solveBoundedNormN4Power D δ Cframe (n2KernelCols D.zeta) Lframe
      G (normCommonPackedCols Prod.fst cols) = some h ∧ Algebra.norm Kb (h : L) = G := by
  obtain ⟨⟨u,y⟩,hsolve⟩ := normCRT_geometric_bounded_success D E E₀ a G hN0 hG hp ho hq hs hsplit
    tp source hprod hinj basis δ hli hδ (fun _ : J => 1) rfl
  have hc (i : J × J) : normCRT_reducedCols D E hs basis i = 0 ∨ ∀ p : P,
      normFiniteRequirement D E hs i.1.val p ≤ ord (normCRT_reducedCols D E hs basis i) p :=
    (correctedAffineIdeal_fraction_iff (normFiniteRequirement D E hs i.1.val) _).mpr
      ⟨(basis i.1 i.2).val,(basis i.1 i.2).property,rfl⟩
  exact normGauge_changed_CRT_returned_n4 D E E₀ a G hN0 hG hp ho hq hs tp source hprod hinj
    Prod.fst (normCRT_reducedCols D E hs basis) δ hc (fun i => (hδ i).le) (fun _ : J => 1) rfl u y hsolve


end
end PrimeFieldFactorization.RiemannRoch
