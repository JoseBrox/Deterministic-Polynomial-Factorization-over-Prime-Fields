module

public import FactorizationAlgebra.RetainedPostFirstNormDriver
public import FactorizationAlgebra.RetainedTerminalMerge

/-! A regular fixed-cover post-first tower now constructs the literal
scalar terminal aggregate and its genuine merge chart. The distinct
retained RR function stays the selected section of that later call. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [Fact (Nat.Prime (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F (n+1))
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "ρ" => splitInfinity_primitive D
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)

local notation "cap" => (1+((n+1)-1)*Nat.factorization (Polynomial.natDegree F) (n+1))
local notation "Wt" => terminalInfinityDivisor (F := F) (q := (n+1)) (Polynomial.natDegree F)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [Fact (Nat.Prime (n+1))] in
include D hs in
theorem postFirstNorm_rootFactorization (hsp : F.Splits) :
    F = ∏ i : Rts, (X - C i.val) := by
  rw [Finset.prod_coe_sort F.roots.toFinset (fun t => X-C t)]
  change F = (F.roots.toFinset.val.map (fun t => X-C t)).prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hs)]
  exact hsp.eq_prod_roots_of_monic D.monic

/-- The terminal finite part is read from the exact observed lift.
The zero-based index cap−1 is not one step past the last N4 return. -/
def postFirstNorm_terminalFamily (out : Rts → PostFirstNormTraceRows F n) (i : Rts) : V :=
  markedLiftLevels D hs (fun j t => (out j).level t) i (cap-1)

omit [Fact (Nat.Prime (n+1))] in
theorem postFirstNorm_terminalFamily_uniform
    (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp) (hcap : 2 ≤ cap)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : Rts → V) (hstart : ∀ i, PostFirstUniform (start i))
    (out : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hs hq tp hp i (prepare i) (start i) (cap-2) = some (out i)) :
    ∀ i : Rts, PostFirstUniform (postFirstNorm_terminalFamily D hs out i) := by
  intro i
  have H := runPostFirstNormTower_exact D hs hq tp hp ho hsp hprod hinj i (prepare i)
    (start i) (hstart i) (cap-2) (out i) (hRun i)
  have he : cap-1 = (cap-2)+1 := by omega
  change PostFirstUniform (markedLiftLevels D hs (fun j t => (out j).level t) i (cap-1))
  rw [he]
  exact H.2.1 _ le_rfl

/-- Run the signed terminal merge on the exact reached towers. The
finite target comes from the corrected ideal of the actual resultant;
named infinity coefficients are simply summed, and the same acquired
basis is fed to the existing one-call merge followed by the RR scan.
No prepared aggregate, terminal basis, or second selected function is
an input. Nonuniform phase outcome, compact acquisition and bit bounds
are separate from this regular exact statement. -/
theorem postFirstNorm_resultant_prepared_last
    (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp) (hcap : 2 ≤ cap)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : Rts → V) (first : Rts → Lˣ)
    (hstart : ∀ i, PostFirstUniform (start i))
    (hfirst : ∀ i : Rts, firstRamificationLift hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (out : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hs hq tp hp i (prepare i) (start i) (cap-2) = some (out i))
    (outerBasis : PreparedOuterBases D) (C B : ℕ → Lˣ)
    (testBasis : (outer : PreparedOuterRows F (n+1)) → PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap outer.Div Wt) C B)) :
    let W := postFirstNorm_terminalFamily D hs out
    let hU := postFirstNorm_terminalFamily_uniform D hs hq tp hp ho hsp hprod hinj hcap prepare start hstart out hRun
    let b := terminalResultantMergeBasis D ρ hq hs.squarefree Subtype.val Subtype.val_injective W
      (postFirstNorm_rootFactorization D hs hsp) (fun i => (hU i).choose_spec.2.2.1)
    ∃ (outer : PreparedOuterRows F (n+1)) (merge : Lˣ),
      runPreparedMergedOuter D ρ hq hs.squarefree outerBasis (cap-1) (∑ i, W i) b =
        some (outer,merge) ∧
      splitCoverDivisorDegree (outer.Div (cap-1)) = 0 ∧
      let Z := retainedPrincipalTarget D cap outer.Div Wt
      let T := preparedS2Target D Z C B
      let hsq := hs.squarefree
      (∃ u, meetTest (preparedPrincipalWidth D ρ hq hsq T (testBasis outer))
        (preparedPrincipalOrder D ρ hq hsq T (testBasis outer))
        (preparedPrincipalJets D ρ hq hsq T (testBasis outer)) 0 = some u) ∧
      ∃ v, runPreparedPrincipalFamily D ρ hq hsq T (testBasis outer) cap = some v ∧ v.1 < cap ∧
        (∃ g : Lˣ, (g : L) = preparedPrincipalSection D ρ hq hsq T (testBasis outer) v.1 v.2 ∧
          divisor g = T v.1) ∧
        ∀ t, v.1 < t → t < cap → ¬ ∃ g : Lˣ, divisor g = Z t := by
  dsimp only
  let W := postFirstNorm_terminalFamily D hs out
  have hU := postFirstNorm_terminalFamily_uniform D hs hq tp hp ho hsp hprod hinj hcap prepare start hstart out hRun
  let b := terminalResultantMergeBasis D ρ hq hs.squarefree Subtype.val Subtype.val_injective W
    (postFirstNorm_rootFactorization D hs hsp) (fun i => (hU i).choose_spec.2.2.1)
  obtain ⟨outer,g,hout,hdeg,hrest⟩ :=
    postFirstNorm_prepared_initial_and_last D hs hq tp hp ho hsp hprod hinj prepare start first hstart hfirst
      out hRun outerBasis C B b testBasis
  refine ⟨outer,g,hout,hdeg.trans ?_,hrest⟩
  apply Finset.sum_eq_zero
  intro i _
  exact (hU i).choose_spec.2.1

end
end PrimeFieldFactorization.RiemannRoch
