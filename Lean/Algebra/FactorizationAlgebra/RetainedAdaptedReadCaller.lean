module

public import FactorizationAlgebra.RetainedAdaptedReadFinite
public import FactorizationAlgebra.RetainedAdaptedReadInfinity

/-! The finite-effective adapted divisor belongs to the exact unit
read from the retained all-sheet bounded output. No second solve or
independently existing adapted unit is substituted. -/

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
local notation "deg" => splitCoverDivisorDegree
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {Marks I : Type} [Fintype Marks] [DecidableEq Marks] [Fintype I] [DecidableEq I]

theorem normGauge_changed_CRT_returned_adapted (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (hsplit : F.Splits) (tp : Marks → K)
    (source : ∀ t, MarkedBranchSource F (n+1) G (tp t))
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (b : I → J) (cols : I → L) (δ : I → ℕ)
    (hc : ∀ i, cols i = 0 ∨ ∀ p : P, normFiniteRequirement D E hs (b i).val p ≤ ord (cols i) p)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (cols i) ≤ -(δ i : ℤ))
    (v : J → K) (hv : v 0 = 1) (hvAll : ∀ j, v j ≠ 0)
    (u : I → Ap) (y : N2KernelIndex (n+1) → Ap)
    (hrow : solveBoundedNormRelation δ F
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b cols))
      (n2KernelCols D.zeta)
      (normLeadingEntries ((normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G b cols δ)))
      normLeadingTarget = some (u,y)) :
    ∃ (h : Lˣ) (A₀ : V), solveBoundedNormN4Power D δ
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b cols))
      (n2KernelCols D.zeta) ((normBoundaryChange v).comp (normGaugeFiniteLeadingFrame D E G b cols δ))
      G (normCommonPackedCols b cols) = some h ∧ Algebra.norm Kb (h : L) = G ∧
      (h : L) = n4WrapRead σ G (n4CoeffPositivePower σ G
        (n4ChosenBaseCoefficients (normCommonPackedCols b cols) u) n) ∧
      divisor h = E - (A₀ - deck A₀) ∧ 0 ≤ A₀ ∧ deg A₀ ≤ (n : ℤ)*F.natDegree ∧
      ∀ j : J, A₀ (.inr j) = 0 := by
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
  obtain ⟨h,hh,hread,hn⟩ := solveBoundedNormN4Power_of_returned D δ Cframe (n2KernelCols D.zeta)
    Lchange G D.monic pack u y hrow ⟨a,hG,hC⟩
  let Bop := n4SplitAct σ (a : L) (n4ChosenBaseCoefficients pack u)
  let W := n4LeadingSection δ u localCols
  have hobs (o : NormLeadingRow n) :
      normLeadingObserve o (Lchange (fun i => (u i).coeff (δ i))) = normLeadingTarget o := by
    rw [← normLeadingEntries_auth]
    exact (solveBoundedNormRelation_sound δ F Cframe (n2KernelCols D.zeta) (normLeadingEntries Lchange)
       normLeadingTarget D.monic u y hrow).1.2.2.2 o
  have hpoly : Bop.charpoly = X^n*(X-1) := by
    change Bop.charpoly = _ at hC
    rw [hC,n4Boundary_charpoly _ hobs]
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_one]
  obtain ⟨s,t,_,htrace,hsCoeff,htr⟩ := normRead_affine_extract basis Bop M hM hpoly
  have hsf : ∀ p : P, -E₁ (.inl p) ≤ ord (s : L) p :=
    ((normRead_affine_expansion D E₁ hs hq _).mpr hsCoeff).resolve_left s.ne_zero
  have htraf (x : L) (hx : x = 0 ∨ ∀ p : P, -E₁ (.inl p) ≤ ord x p) :
      ∃ f : Ap, algebraMap Ap Kb f = Algebra.trace Kb L ((t : L)*x) := by
    obtain ⟨w,rfl⟩ := (normRead_affine_expansion D E₁ hs hq _).mp hx
    exact htr w
  have htf := normRead_traceDual_orders D E₁ hs hsplit hq t htraf
  have hW : W.map PowerSeries.constantCoeff = Lframe (fun i => (u i).coeff (δ i)) := by
    change (n4LeadingSection δ u localCols).map PowerSeries.constantCoeff = _
    rw [n4NormalizedLeadingFrame_eq,hz]
  have hbo (o : NormLeadingRow n) :
      normLeadingObserve o (normBoundaryChange v (W.map PowerSeries.constantCoeff)) = normLeadingTarget o := by
    rw [hW]
    exact hobs o
  obtain ⟨m,hm⟩ := normRead_infinity_orders D E E₁ a s t G hN1 hG basis Bop W htrace hinf v hv hvAll hbo
  obtain ⟨hA,hB,hdeg,hfin⟩ := normRankOne_divisors D E₁ hs hsplit hq m s t hsf htf
    (fun j => ⟨(hm j).1,(hm j).2.2⟩)
  let A₀ := divisor s + E₁ + infinityDivisorOfSheets (fun _ : J => m)
  let qword := n4CoeffPositivePower σ G (n4ChosenBaseCoefficients pack u) n
  have he : n4SplitAct σ (a : L) qword = Bop^(n+1) :=
    n4CoeffPositivePower_action σ G (n4Cover_order D) (n4Cover_card D)
      (a : L) hG (n4ChosenBaseCoefficients pack u) n
  have hor : (h : L) = (a : L)*σ (s : L)/(s : L) :=
    hread.trans (n4WrapRead_trace_ratio σ (n4Cover_order D) (n4Cover_card D)
      G a s t hG qword (fun x => by rw [he,htrace x]))
  have hunit : h = a * coverPrincipalDeckUnits D s * s⁻¹ := by
    apply Units.ext
    have Hs : ((coverPrincipalDeckUnits D s : Lˣ) : L) = σ (s : L) := rfl
    simpa only [Units.val_mul,Units.val_inv_eq_inv_val,Hs,div_eq_mul_inv] using hor
  refine ⟨h,A₀,hh,hn,hread,?_,hA,?_,fun j => hfin j (hm j).2.1⟩
  · rw [hunit,normRankOne_div_mul D,normRankOne_div_mul D,normRankOne_div_inv D,coverPrincipalFinsupp_deck,hN1]
    simp only [A₀,map_add,normRankOne_allInfinity_fixed]
    abel
  · let B₀ := divisor t - E₁ + n • actualBranchDivisor (q := (n+1)) D.monic hs +
      infinityDivisorOfSheets (fun _ : J => -m)
    have hnd : 0 ≤ deg B₀ := by
      change 0 ≤ B₀.sum (fun p c => coverPlaceDegree p * c)
      exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (hB p)
    change deg A₀ + deg B₀ = _ at hdeg
    linarith

/-- The actual public all-sheet caller returns an adapted unit,
retaining the equality to its own selected cyclic wrap word. -/
theorem normCRT_geometric_n4_allSheets_adapted (E E₀ : V) (a : Lˣ) (G : Kb)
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
    let pack := normCommonPackedCols Prod.fst cols
    ∃ (u : J × J → Ap) (y : N2KernelIndex (n+1) → Ap) (h : Lˣ) (A₀ : V),
      solveBoundedNormRelation δ F Cframe (n2KernelCols D.zeta)
        (normLeadingEntries Lframe) normLeadingTarget = some (u,y) ∧
      solveBoundedNormN4Power D δ Cframe (n2KernelCols D.zeta) Lframe
        G pack = some h ∧ Algebra.norm Kb (h : L) = G ∧
      (h : L) = n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients pack u) n) ∧
      divisor h = E - (A₀ - deck A₀) ∧ 0 ≤ A₀ ∧ deg A₀ ≤ (n : ℤ)*F.natDegree ∧
      ∀ j : J, A₀ (.inr j) = 0 := by
  obtain ⟨⟨u,y⟩,hsolve⟩ := normCRT_geometric_bounded_success D E E₀ a G hN0 hG hp ho hq hs hsplit
    tp source hprod hinj basis δ hli hδ (fun _ : J => 1) rfl
  have hc (i : J × J) : normCRT_reducedCols D E hs basis i = 0 ∨ ∀ p : P,
      normFiniteRequirement D E hs i.1.val p ≤ ord (normCRT_reducedCols D E hs basis i) p :=
    (correctedAffineIdeal_fraction_iff (normFiniteRequirement D E hs i.1.val) _).mpr
      ⟨(basis i.1 i.2).val,(basis i.1 i.2).property,rfl⟩
  obtain ⟨h,A₀,hh,hn,hr,hdiv,he,hd,hfin⟩ :=
    normGauge_changed_CRT_returned_adapted D E E₀ a G hN0 hG hp ho hq hs hsplit tp source hprod hinj
      Prod.fst (normCRT_reducedCols D E hs basis) δ hc (fun i => (hδ i).le) (fun _ : J => 1) rfl
      (fun _ => one_ne_zero) u y hsolve
  exact ⟨u,y,h,A₀,hsolve,hh,hn,hr,hdiv,he,hd,hfin⟩


end
end PrimeFieldFactorization.RiemannRoch
