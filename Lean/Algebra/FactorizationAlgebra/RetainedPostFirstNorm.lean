module

public import FactorizationAlgebra.RetainedAdaptedReadCaller

/-! The exact consumer of the retained N4 unit is the uniform
post-norm division, at each regular level after the explicit first
lift. The later S2 principality unit is deliberately not identified
with this unit. -/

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
local notation "deg" => splitCoverDivisorDegree
local notation "Δ" => ((n : ℤ) * (F.natDegree : ℤ))
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "ρ" => splitInfinity_primitive D
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)

/-- The real uniform representative contract for the next prepared
regular lift and scalar aggregate. The degree is residue-weighted. -/
def PostFirstUniform (U : V) : Prop :=
  ∃ pole : ℤ, 0 ≤ pole ∧ deg U = 0 ∧
    (∀ p : P, 0 ≤ U (.inl p)) ∧ (∀ j : J, U (.inr j) = -pole) ∧
    ((n+1 : ℕ) : ℤ) * pole ≤ Δ

/-- This packet consists of already prepared coefficient data and
the original N0 verifier promise on the actual dividend. Neither
a norm-solution unit nor a successful solver output is an input. -/
structure PostFirstNormRows (U : V) where
  target : Kb
  source : ∀ t : Marks, MarkedBranchSource F (n+1) target (tp t)
  basis : ∀ b : J, Module.Basis J Ap
    ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D U hs b.val)))
  width : J × J → ℕ
  reduced : ∀ b : J, LinearIndependent K (fun i : J =>
    normInfinityLead D (fun r : J => postNormPrefix D U b.val (.inr r))
      (normCRT_reducedCols D U hs basis (b,i)))
  exactWidth : ∀ i : J × J, normInfinityHeight D (fun r : J => postNormPrefix D U i.1.val (.inr r))
    (normCRT_reducedCols D U hs basis i) = -(width i : ℤ)
  normPromise : ∃ (E₀ : V) (a : Lˣ),
    U = divisor a + (E₀ - deck E₀) ∧ Algebra.norm Kb (a : L) = target

variable (hp : (n+1).Prime)

/-- The unchanged all-sheet N4 call. The divisor in which these
columns were prepared is a dependent index, not an unrelated input. -/
def runPostFirstNormUnit {U : V} (row : PostFirstNormRows D hs tp U) : Option Lˣ :=
  let cols := normCRT_reducedCols D U hs row.basis
  let pack := normCommonPackedCols Prod.fst cols
  let Cframe := branchSourceCRTFrame tp row.source hp hs D.zeta D.zeta_pow_eq_one pack
  let Lframe := (normBoundaryChange (fun _ : J => 1)).comp
    (normGaugeFiniteLeadingFrame D U row.target Prod.fst cols row.width)
  solveBoundedNormN4Power D row.width Cframe (n2KernelCols D.zeta) Lframe row.target pack


/-- Observation of the actual bounded vector and literal wrap word
behind an N4 unit. This is a proof of the same single call, not a
second evaluation required by the post-norm map. -/
def PostFirstN4Observation {U : V} (row : PostFirstNormRows D hs tp U) (h : Lˣ) : Prop :=
  let cols := normCRT_reducedCols D U hs row.basis
  let pack := normCommonPackedCols Prod.fst cols
  let Cframe := branchSourceCRTFrame tp row.source hp hs D.zeta D.zeta_pow_eq_one pack
  let Lframe := (normBoundaryChange (fun _ : J => 1)).comp
    (normGaugeFiniteLeadingFrame D U row.target Prod.fst cols row.width)
  ∃ (u : J × J → Ap) (y : N2KernelIndex (n+1) → Ap),
    solveBoundedNormRelation row.width F Cframe (n2KernelCols D.zeta)
      (normLeadingEntries Lframe) normLeadingTarget = some (u,y) ∧
    (h : L) = n4WrapRead σ row.target (n4CoeffPositivePower σ row.target (n4ChosenBaseCoefficients pack u) n)

/-- The selected N4 unit is used literally, with the original
ramification mark and divisor, in finite orbit maximum and rounding. -/
def runPostFirstNormStep (i : Rts) {U : V}
    (row : PostFirstNormRows D hs tp U) : Option (V × Lˣ) :=
  (runPostFirstNormUnit D hs tp hp row).map fun h =>
    (postNormLift D hq ρ hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) U h, h)

omit [DecidableEq Marks] in
private theorem postFirst_branch_cover (hm : F.Monic)
    (hprod : F = ∏ t, (X-C (tp t))) (i : Rts) :
    ∃ t : Marks, tp t = i.val := by
  have hi := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  change F.eval i.val = 0 at hi
  have hEval := (congrArg (fun p : Ap => p.eval i.val) hprod).symm.trans hi
  change (∏ t, (X-C (tp t) : Ap)).eval i.val = 0 at hEval
  rw [eval_prod] at hEval
  obtain ⟨t,_,ht⟩ := Finset.prod_eq_zero_iff.mp hEval
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at ht
  exact ⟨t,ht.symm⟩

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem postFirst_ceiling (hD : F.natDegree = (n+1)*d) :
    Δ = ((n+1 : ℕ) : ℤ) * ((n : ℤ)*d) := by
  rw [hD,Nat.cast_mul]
  ring

/-- From the literal retained result we obtain the actual next
representative, effective finite part within the unchanged ceiling,
signed principal correction, and its original branch label. -/
theorem runPostFirstNormStep_exact (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (i : Rts) {U : V} (row : PostFirstNormRows D hs tp U) :
    ∃ (W : V) (h : Lˣ),
      runPostFirstNormUnit D hs tp hp row = some h ∧
      runPostFirstNormStep D hs hq tp hp i row = some (W,h) ∧
      PostFirstN4Observation D hs tp hp row h ∧
      (∃ t : Marks, tp t = i.val) ∧
      Algebra.norm Kb (h : L) = row.target ∧
      (∃ A : V, 0 ≤ A ∧ deg A ≤ Δ ∧ (∀ j : J, A (.inr j) = 0) ∧ divisor h = U - lam A) ∧
      U = lam W + divisor h ∧ PostFirstUniform W ∧
      (let Z := postNormOrbitMaximum D (U-divisor h)
       let pole := postNormLiftPole (deg Z) (n+1)
       W + pole • baseInfinityPullback D hq ρ =
         Z + ((((n+1 : ℕ) : ℤ)*pole-deg Z) • postNormMark hs i.val
           ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property))) ∧
       deg (W + pole • baseInfinityPullback D hq ρ) = ((n+1 : ℕ) : ℤ)*pole) := by
  obtain ⟨E₀,a,hN0,hG⟩ := row.normPromise
  obtain ⟨u,y,h,A,hrow,hret,hn,hread,had,hA,hdeg,hfin⟩ :=
    normCRT_geometric_n4_allSheets_adapted D U E₀ a row.target hN0 hG hp ho hq hs hsp tp row.source
      hprod hinj row.basis row.width row.reduced row.exactWidth
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  let W := postNormLift D hq ρ hs i.val ht U h
  have hret' : runPostFirstNormUnit D hs tp hp row = some h := hret
  have hel : U-divisor h = lam A := by
    change U-divisor h = A-deck A
    rw [had]
    abel
  have hbound : deg A ≤ ((n+1 : ℕ) : ℤ)*((n : ℤ)*d) := hdeg.trans_eq (postFirst_ceiling D.degree_eq)
  obtain ⟨he,hWd,hWf,hWi,hZ,hceil⟩ := postNormLift_of_adapted D hq ρ hs i.val ht U h
    ((n : ℤ)*d) ⟨A,hA,hfin,hbound,hel⟩
  let Z := postNormOrbitMaximum D (U-divisor h)
  let pole := postNormLiftPole (deg Z) (n+1)
  have hnon : 0 ≤ deg Z := by
    change 0 ≤ Z.sum (fun p c => coverPlaceDegree p * c)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le
      (postNormOrbitMaximum_nonnegative D _ p)
  have hpole : 0 ≤ pole := by
    unfold pole postNormLiftPole
    have hqZ : 0 < ((n+1 : ℕ) : ℤ) := by positivity
    have H : 0 ≤ deg Z + ((n+1 : ℕ) : ℤ) - 1 := by omega
    exact Int.ediv_nonneg H hqZ.le
  have hW : PostFirstUniform W := ⟨pole,hpole,hWd,hWf,hWi,hceil.trans_eq (postFirst_ceiling D.degree_eq).symm⟩
  have hstep : runPostFirstNormStep D hs hq tp hp i row = some (W,h) := by
    simp [runPostFirstNormStep,hret',W]
  obtain ⟨hB,hBdeg⟩ := postNormLift_finite_part D hq ρ hs i.val ht U h
  have hObs : PostFirstN4Observation D hs tp hp row h := ⟨u,y,hrow,hread⟩
  refine ⟨W,h,hret',hstep,hObs,postFirst_branch_cover tp D.monic hprod i,hn,
    ⟨A,hA,hdeg,hfin,had⟩,he,hW,hB,?_⟩
  rw [hB]
  exact hBdeg

end
end PrimeFieldFactorization.RiemannRoch
