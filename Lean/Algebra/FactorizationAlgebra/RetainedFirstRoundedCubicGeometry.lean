module

public import FactorizationAlgebra.RetainedCubicGradeZero
public import FactorizationAlgebra.RetainedFirstRoundedCubicGradeTwo
public import FactorizationAlgebra.RetainedFirstMarkN4

/-! Join the three genuine cubic coefficient grades for the same
issued first reduction. Grade zero is ambient, while grades one and
two share the actual selected reduced columns and the same rounded
pole. Each grade delivers its true finite coordinates, width and
independent leading frame. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "J" => Fin (2+1)
local notation "ord" => coverAffinePrincipalCoeff F (2+1)
local instance instIssuedCubicGeometryDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instIssuedCubicGeometryFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable)

structure CubicNormGradeGeometry (W : V) (b : J) where
  column : J → L
  width : J → ℕ
  leading : J → J → K
  column_finite : ∀ i : J, column i = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord (column i) p
  finite_exact : ∀ x : L, (x = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord x p) ↔
    ∃! c : J → A, x = ∑ i : J, (algebraMap A Kb (c i)) • column i
  height_exact : ∀ i : J,
    normInfinityHeight D (fun j => postNormPrefix D W b.val (.inr j)) (column i) = -(width i : ℤ)
  leading_exact : ∀ i j : J,
    normInfinityLead D (fun j => postNormPrefix D W b.val (.inr j)) (column i) j = leading i j
  leading_independent : LinearIndependent K leading

variable (hq : ((2+1 : ℕ) : K) ≠ 0)

def cubicNormGradeZeroGeometry (W : V) (hsplit : F.Splits) : CubicNormGradeGeometry D hs W 0 where
  column := cubicGradeZeroColumn (F := F)
  width i := i.val*d
  leading i j := (D.alpha j^i.val)⁻¹ / ((2+1 : ℕ) : K)
  column_finite i := by
    apply (cubicGradeZero_finite_integral D hs hq hsplit W _).mpr
    apply (issuedDifferent_integral_iff D hq hs.squarefree _).mpr
    intro j
    rw [← n2CoverPowerBasis_apply]
    let pb := coverRatPowerBasis (F := F) (q := (2+1))
    change ∃ a : A, algebraMap A Kb a = Algebra.trace Kb L (pb.traceDual i * pb j)
    rw [Module.Basis.trace_traceDual_mul]
    by_cases h : i = j
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simp [Ne.symm h]⟩
  finite_exact := cubicGradeZero_finite_exact D hs hq hsplit W
  height_exact i := by
    have H : (fun j : J => postNormPrefix D W (0 : J).val (.inr j)) = fun _ => 0 := by
      funext j
      simp [postNormPrefix]
    rw [H]
    exact (cubicGradeZeroLaurent_exact D hq i).1
  leading_exact i j := by
    have H : (fun j : J => postNormPrefix D W (0 : J).val (.inr j)) = fun _ => 0 := by
      funext j
      simp [postNormPrefix]
    rw [H]
    exact (cubicGradeZeroLaurent_exact D hq i).2 j
  leading_independent := cubicGradeZeroLeading_independent D hq

/-- The grade-one normalized Laurent leading columns are read by
the inverse transpose of the actual primal leading matrix. -/
def cubicGradeOneLeading (v : J → J → K) (i j : J) : K :=
  let M : Matrix J J K := fun r i => v i r
  ((Mᵀ)⁻¹) j i

theorem cubicGradeOneLeading_transport (v w : J → J → K)
    (hp : ∀ i j : J, (∑ r : J, v i r * w j r) = if i = j then 1 else 0) :
    w = cubicGradeOneLeading v := by
  let M : Matrix J J K := fun r i => v i r
  let N : Matrix J J K := fun r i => w i r
  have H : Mᵀ * N = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ r : J, v i r * w j r) = _
    exact hp i j
  have H' : (Mᵀ)⁻¹ = N := Matrix.inv_eq_right_inv H
  funext i j
  exact (congrArg (fun X : Matrix J J K => X j i) H').symm

theorem cubicGradeLeading_pair_independent (v w : J → J → K)
    (hp : ∀ i j : J, (∑ r : J, v i r * w j r) = if i = j then 1 else 0) :
    LinearIndependent K w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have H (r : J) : (∑ i : J, c i * w i r) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc r
  calc
    c i₀ = ∑ i : J, c i * (if i₀ = i then 1 else 0) := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = ∑ i : J, ∑ r : J, (c i * w i r) * v i₀ r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hp,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ r : J, ∑ i : J, (c i * w i r) * v i₀ r := Finset.sum_comm
    _ = 0 := by simp only [← Finset.sum_mul,H,zero_mul,Finset.sum_const_zero]

def cubicNormJoinGrades (W : V) (p₀ : CubicNormGradeGeometry D hs W 0)
    (p₁ : CubicNormGradeGeometry D hs W 1) (p₂ : CubicNormGradeGeometry D hs W 2) :
    ∀ b : J, CubicNormGradeGeometry D hs W b :=
  Fin.cases p₀ (Fin.cases p₁ (Fin.cases p₂ (fun i => Fin.elim0 i)))

theorem cubicNormGradeGeometry_canonical_values [DecidableEq K] (W : V) (b : J)
    (p : CubicNormGradeGeometry D hs W b) :
    ∃ basis : Module.Basis J A
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D W hs b.val))),
      ∀ i, affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D W hs b.val)) i = p.column i := by
  have he (c : J → A) : hermiteEval (infinityCoverX F (2+1)) p.column c =
      ∑ i : J, (algebraMap A Kb (c i)) • p.column i := by
    unfold hermiteEval
    apply Finset.sum_congr rfl
    intro i _
    have H : aeval (infinityCoverX F (2+1)) (c i) = coverPolynomial F (2+1) (c i) := by
      change (c i).eval₂ (infinityCoverConst F (2+1)) (infinityCoverX F (2+1)) = _
      rw [← coverPolynomial_eq_eval₂]
    rw [H,Algebra.smul_def]
    rfl
  apply firstMark_basis_of_fraction_coordinates _ p.column ?_ ?_
  · intro c hc
    obtain ⟨u,_,hu⟩ := (p.finite_exact 0).mp (Or.inl rfl)
    rw [he] at hc
    have H := hu c hc.symm
    have H0 := hu 0 (by simp)
    exact H.trans H0.symm
  · intro x
    simp_rw [he]
    constructor
    · intro hx
      obtain ⟨c,hc,_⟩ := (p.finite_exact x).mp hx
      exact ⟨c,hc⟩
    · rintro ⟨c,hc⟩
      -- Ambient polynomial linear combinations have literal finite order bounds.
      have h₀ (i : J) : p.column i = 0 ∨
          ∀ q : P, normFiniteRequirement D W hs b.val q ≤ ord (p.column i) q := by
        exact p.column_finite i
      rw [hc]
      let req := normFiniteRequirement D W hs b.val
      let S := correctedAffineIdeal req
      have Ha : ∀ i : J, ∃ a : B, a ∈ S ∧
          p.column i = algebraMap B L a / affineClearingValue req :=
        fun i => (correctedAffineIdeal_fraction_iff req (p.column i)).mp (h₀ i)
      classical
      choose a ha ha' using Ha
      let y : S.restrictScalars A := ∑ i : J, c i • (⟨a i,ha i⟩ : S.restrictScalars A)
      apply (correctedAffineIdeal_fraction_iff req _).mpr
      refine ⟨y.val,y.property,?_⟩
      let e := IsScalarTower.toAlgHom A B L
      have H : e y.val = ∑ i : J, (algebraMap A L (c i)) * e (a i) := by
        simp only [y,Submodule.coe_sum,Submodule.coe_smul,map_sum,Algebra.smul_def]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,AlgHom.commutes]
      simp_rw [ha',Algebra.smul_def,← IsScalarTower.algebraMap_apply A Kb L,← mul_div_assoc]
      rw [← Finset.sum_div]
      exact congrArg (fun z : L => z/affineClearingValue req) H.symm

section Issued

variable [DecidableEq K]
variable (t : K) (ht : F.IsRoot t) (h : (CoverFunctionField F (2+1))ˣ)
local notation "U" => firstRamificationLift hs t ht
local notation "W" => postNormLift D hq (splitInfinity_primitive D) hs t ht U h
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

set_option maxHeartbeats 650000 in
/-- The actual nine columns and nine complementary widths from one
issued first reduction. The packet contains all finite and leading
authentication, not a numerically guessed denominator or a later
norm-system solution. -/
theorem firstRoundedIssued_cubicAllGrades
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (2+1)) D hs hq t h = some out)
    (hfinite : ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0)
    (hsplit : F.Splits) (E : V) (had : U-coverPrincipalFinsupp D h = lam E) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let m := firstRoundedPivotPole (2+1) out.pivots
    let S := {i // G i ≠ 0}
    ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ k : J, CubicNormGradeGeometry D hs W k),
      let g := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
      let w₁ := fun i : J => firstRoundedWidthFromPivot (d := d) m (G (e i).val)
      let v := fun i j : J => (infinityLeading d (G (e i).val)).eval (D.alpha j)
      (∀ i : J, (b i).val = (β).equivFun.symm (G (e i).val)) ∧
      (∀ i : J,
        (p 0).column i = cubicGradeZeroColumn (F := F) i ∧
        (p 1).column i = issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b i ∧
        (p 2).column i = cubicGradeTwoColumn D g (b i).val ∧
        (p 0).width i = i.val*d ∧ (p 1).width i = w₁ i ∧ (p 2).width i = 2*d-w₁ i) ∧
      ∀ i j : J,
        (p 0).leading i j = (D.alpha j^i.val)⁻¹ / ((2+1 : ℕ) : K) ∧
        (p 1).leading i j = cubicGradeOneLeading v i j ∧
        (p 2).leading i j = v i (j-2) / (((2+1 : ℕ) : K)*(D.alpha j)^2) := by
  obtain ⟨e,b,hb,hg,hDeg,Hw₂,hLI₂,hFin₂,hBasis₂,Hw₁,hPair,hBasis₁,hFin₁,hInf⟩ :=
    firstRoundedIssued_cubicPositiveGrades D hs hq t ht h out ok hfinite hsplit E had
  let G := firstRoundedShiftedRows D hs hq t h out
  let m := firstRoundedPivotPole (2+1) out.pivots
  let g := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
  let w₁ := fun i : J => firstRoundedWidthFromPivot (d := d) m (G (e i).val)
  let v := fun i j : J => (infinityLeading d (G (e i).val)).eval (D.alpha j)
  let z₁ := issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b
  let z₂ := fun i : J => cubicGradeTwoColumn D g (b i).val
  let lead₁ := fun i => normInfinityLead D (fun _ => -m) (z₁ i)
  have he₁ : lead₁ = cubicGradeOneLeading v := cubicGradeOneLeading_transport v lead₁ hPair
  have H (k : J) : (fun j : J => postNormPrefix D W k.val (.inr j)) = fun _ => -(k.val : ℤ)*m := by
    funext j
    exact cubicGradeTwo_prefix_uniform D W m hInf k.val j
  have H₁ : (fun j : J => postNormPrefix D W (1 : J).val (.inr j)) = fun _ => -m := by
    rw [H]
    funext _
    change -(1 : ℤ)*m = -m
    ring
  have H₂ : (fun j : J => postNormPrefix D W (2 : J).val (.inr j)) = fun _ => -2*m := H 2
  let lead₂ := fun i j : J => v i (j-2) / (((2+1 : ℕ) : K)*(D.alpha j)^2)
  have he₂ : (fun i => normInfinityLead D (fun _ => -2*m) (z₂ i)) = lead₂ := by
    funext i j
    exact (Hw₂ i).2.2 j
  let p₀ := cubicNormGradeZeroGeometry D hs hq W hsplit
  let p₁ : CubicNormGradeGeometry D hs W 1 :=
    { column := z₁
      width := w₁
      leading := cubicGradeOneLeading v
      column_finite := fun i => Or.inr (hFin₁ i)
      finite_exact := hBasis₁
      height_exact := fun i => by rw [H₁]; exact Hw₁ i
      leading_exact := fun i j => by
        rw [H₁]
        exact congrFun (congrFun he₁ i) j
      leading_independent := by
        rw [← he₁]
        exact cubicGradeLeading_pair_independent v lead₁ hPair }
  let p₂ : CubicNormGradeGeometry D hs W 2 :=
    { column := z₂
      width := fun i => 2*d-w₁ i
      leading := lead₂
      column_finite := fun i => Or.inr (hFin₂ i)
      finite_exact := hBasis₂
      height_exact := fun i => by rw [H₂]; exact (Hw₂ i).2.1
      leading_exact := fun i j => by rw [H₂]; exact (Hw₂ i).2.2 j
      leading_independent := he₂ ▸ hLI₂ }
  refine ⟨e,b,cubicNormJoinGrades D hs W p₀ p₁ p₂,hb,?_,?_⟩
  · intro i
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i j
    exact ⟨rfl,rfl,rfl⟩

end Issued

end
end PrimeFieldFactorization.RiemannRoch
