module

public import FactorizationAlgebra.RetainedFirstMarkInfinity
public import FactorizationAlgebra.RetainedAdaptedReadCaller

/-! Feed the literal first-mark reduced columns to the existing all-sheet
norm solve, not some other basis of the same ideal. The basis introduced
here is only proof metadata for the canonical clearing denominator. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem firstMarkEval_algebraMap (p : A) :
    aeval (infinityCoverX F (n+1)) p = algebraMap A L p := by
  change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
  rw [← coverPolynomial_eq_eval₂,IsScalarTower.algebraMap_apply A Kb L]
  rfl

/-- Exact fractional coordinates, in their given order, become a basis
of the canonical corrected numerator ideal. Dividing by the same
nonzero denominator gives back those very columns pointwise. -/
theorem firstMark_basis_of_fraction_coordinates (req : P →₀ ℤ) (cols : J → L)
    (hzero : ∀ u : J → A, hermiteEval (infinityCoverX F (n+1)) cols u = 0 → u = 0)
    (hspan : ∀ x : L, (x = 0 ∨ ∀ p : P, req p ≤ ord x p) ↔
      ∃ u : J → A, x = hermiteEval (infinityCoverX F (n+1)) cols u) :
    ∃ basis : Module.Basis J A ↥(affineIdealModule (correctedAffineIdeal req)),
      ∀ i, affineIdealFractionBasis basis (affineNegativeDenominator req) i = cols i := by
  classical
  let I := affineIdealModule (correctedAffineIdeal req)
  let φ : ↥I →ₗ[A] L := normInfinityFractionLinear req
  have he (u : J → A) : Fintype.linearCombination A cols u =
      hermiteEval (infinityCoverX F (n+1)) cols u := by
    simp only [Fintype.linearCombination_apply,Algebra.smul_def,hermiteEval,firstMarkEval_algebraMap]
  have hsingle (i : J) :
      hermiteEval (infinityCoverX F (n+1)) cols (Pi.single i (1 : A)) = cols i := by
    rw [← he]
    simp
  have hinj : Function.Injective φ := by
    intro x y h
    change normInfinityFractionLinear req x = normInfinityFractionLinear req y at h
    rw [normInfinityFractionLinear_apply,normInfinityFractionLinear_apply] at h
    exact Subtype.ext ((IsIntegralClosure.algebraMap_injective B A L)
      ((div_left_inj₀ (affineClearingValue_ne_zero req)).mp h))
  have hlift (i : J) : ∃ a : ↥I, φ a = cols i := by
    have hc := (hspan (cols i)).mpr ⟨Pi.single i 1,(hsingle i).symm⟩
    obtain ⟨a,ha,hr⟩ := (correctedAffineIdeal_fraction_iff req (cols i)).mp hc
    exact ⟨⟨a,ha⟩,(normInfinityFractionLinear_apply req ⟨a,ha⟩).trans hr.symm⟩
  choose v hv using hlift
  let f : (J → A) →ₗ[A] ↥I := Fintype.linearCombination A v
  have hread (u : J → A) : φ (f u) = hermiteEval (infinityCoverX F (n+1)) cols u := by
    rw [← he]
    simp only [f,Fintype.linearCombination_apply,map_sum,map_smul,hv]
  have hf_inj : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    rw [← hread,map_sub,h,sub_self,map_zero]
  have hf_surj : Function.Surjective f := by
    intro x
    have H := (correctedAffineIdeal_fraction_iff req (φ x)).mpr
      ⟨x.val,x.property,normInfinityFractionLinear_apply req x⟩
    obtain ⟨u,hu⟩ := (hspan (φ x)).mp H
    exact ⟨u,hinj ((hread u).trans hu.symm)⟩
  let e := LinearEquiv.ofBijective f ⟨hf_inj,hf_surj⟩
  let basis := Module.Basis.ofEquivFun e.symm
  refine ⟨basis,fun i => ?_⟩
  have hb : (basis : J → ↥I) = fun j => e (Pi.single j 1) :=
    Module.Basis.coe_ofEquivFun e.symm
  rw [affineIdealFractionBasis, ← normInfinityFractionLinear_apply req (basis i)]
  change φ (basis i) = _
  rw [congrFun hb i]
  exact (hread (Pi.single i 1)).trans (hsingle i)

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "E" => firstRamificationLift (q := (n+1)) hs t ht
local notation "req" => normFiniteRequirement D E hs
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

/-- The basis argument of the general CRT solver refers to precisely the
checked first-edge output columns, not just another basis of the ideal. -/
theorem firstMarkN4_basis_exact (hq : ((n+1 : ℕ) : K) ≠ 0) (hsplit : F.Splits) (b : J) :
    ∃ basis : Module.Basis J A ↥(affineIdealModule (correctedAffineIdeal (req b.val))),
      ∀ i, affineIdealFractionBasis basis (affineNegativeDenominator (req b.val)) i =
        firstMarkInfinityReducedValue D t b i := by
  obtain ⟨hzero,hspan⟩ :=
    firstMarkInfinityReduced_finite_exact D hs t ht (splitInfinity_primitive D) hq hsplit b
  exact firstMark_basis_of_fraction_coordinates (req b.val) _ hzero hspan

/-- The target of the first marked edge is read from the actual original
linear polynomial with derivative scalar, not a separately supplied G. -/
def firstMarkN4Target (t : K) : Kb :=
  algebraMap A Kb (C (F.derivative.eval t) * (X-C t))

theorem firstMarkN4Target_dense {m : ℕ} (f : DenseMaskRow K m)
    (hf : denseCertificatePolynomial f = F) :
    algebraMap A Kb (denseCertificatePolynomial (firstMarkNormTargetRow f t)) =
      firstMarkN4Target (F := F) t := by
  rw [firstMarkNormTargetRow_exact f hf,firstMarkN4Target]

variable [DecidableEq K] {Marks : Type} [Fintype Marks] [DecidableEq Marks]

set_option maxHeartbeats 850000 in
/-- The genuine first-edge reduced columns and literal heights feed the
unchanged all-sheet CRT/N4 call. Its actual returned vector reaches the
wrap read and its adapted divisor. The norm verifier and complete marked
local sources are still the authentic assumptions of that call. -/
theorem firstMarkN4_allSheets_adapted (hd : 1 ≤ d) (E₀ : V) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hsplit : F.Splits) (tp : Marks → K)
    (source : ∀ j, MarkedBranchSource F (n+1) (firstMarkN4Target (F := F) t) (tp j))
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp) :
    let G := firstMarkN4Target (F := F) t
    let cols := fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2
    let δ := fun i : J × J => firstMarkInfinityWidth d i.1 i.2
    let pack := normCommonPackedCols Prod.fst cols
    let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack
    let Lframe := (normBoundaryChange (fun _ : J => 1)).comp
      (normGaugeFiniteLeadingFrame D E G Prod.fst cols δ)
    ∃ (u : J × J → A) (y : N2KernelIndex (n+1) → A) (h : Lˣ) (A₀ : V),
      solveBoundedNormRelation δ F Cframe (n2KernelCols D.zeta)
        (normLeadingEntries Lframe) normLeadingTarget = some (u,y) ∧
      solveBoundedNormN4Power D δ Cframe (n2KernelCols D.zeta) Lframe G pack = some h ∧
      Algebra.norm Kb (h : L) = G ∧
      (h : L) = n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients pack u) n) ∧
      divisor h = E - (A₀ - deck A₀) ∧ 0 ≤ A₀ ∧ splitCoverDivisorDegree A₀ ≤ (n : ℤ)*F.natDegree ∧
      ∀ j : J, A₀ (.inr j) = 0 := by
  classical
  let G := firstMarkN4Target (F := F) t
  let cols := fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2
  let δ := fun i : J × J => firstMarkInfinityWidth d i.1 i.2
  choose basis hb using firstMarkN4_basis_exact D hs t ht hq hsplit
  have hcols : normCRT_reducedCols D E hs basis = cols := by
    funext i
    exact hb i.1 i.2
  have hw (b : J) :
      (fun r : J => postNormPrefix D E b.val (.inr r)) = firstMarkInfinityWeight b := by
    funext j
    exact firstMarkInfinityPrefix D hs t ht b.val (Nat.le_of_lt_succ b.isLt) j
  have hli (b : J) : LinearIndependent K (fun i : J =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r))
        (normCRT_reducedCols D E hs basis (b,i))) := by
    rw [hcols,hw]
    exact firstMarkInfinityLeading_independent D t hd b
  have hδ (i : J × J) :
      normInfinityHeight D (fun r : J => postNormPrefix D E i.1.val (.inr r))
        (normCRT_reducedCols D E hs basis i) = -(δ i : ℤ) := by
    rw [hcols,hw]
    exact firstMarkInfinityHeight_exact D t hd i.1 i.2
  have H := normCRT_geometric_n4_allSheets_adapted D E E₀ a G hN0 hG hp ho hq hs hsplit
    tp source hprod hinj basis δ hli hδ
  dsimp only at H ⊢
  rw [hcols] at H
  exact H

end
end PrimeFieldFactorization.RiemannRoch
