module

public import FactorizationAlgebra.RetainedPostFirstNormTower
public import FactorizationAlgebra.RetainedPreparedOuter

/-! Join the actual post-first norm sequence to the existing signed
marked input of the retained separation procedure. The first
explicit lift is a different port, and the final RR test produces
its own maximal selected vector and its own function. -/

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
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "ρ" => splitInfinity_primitive D
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)

/-- The original index-zero edge is the explicit first lift; only
edges one and later are the actual post-first N4 returns. -/
def postFirstNormCorrections (first : Rts → Lˣ)
    (out : Rts → PostFirstNormTraceRows F n) (i : Rts) : ℕ → Lˣ
  | 0 => first i
  | j+1 => (out i).correction j

/-- Literal observed post-first towers produce the signed marked
edge identities required by the retained initial test. The first
explicit signed lift remains a separate input on the original mark. -/
theorem postFirstNorm_signed_inputs (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp) (N : ℕ)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : Rts → V) (first : Rts → Lˣ)
    (hstart : ∀ i, PostFirstUniform (start i))
    (hfirst : ∀ i : Rts, firstRamificationLift hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (out : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hs hq tp hp i (prepare i) (start i) (N-2) = some (out i)) :
    let higher := fun i j => (out i).level j
    let liftReduce := postFirstNormCorrections first out
    (∀ i t, t+1 < N →
      markedLiftLevels D hs higher i t =
        lam (markedLiftLevels D hs higher i (t+1)) + divisor (liftReduce i t)) ∧
    ∀ i t, 0 < t → t < N → PostFirstUniform (markedLiftLevels D hs higher i t) := by
  dsimp only
  have H (i : Rts) := runPostFirstNormTower_exact D hs hq tp hp ho hsp hprod hinj i (prepare i)
    (start i) (hstart i) (N-2) (out i) (hRun i)
  refine ⟨?_,?_⟩
  · intro i t ht
    cases t with
    | zero =>
      simpa [markedLiftLevels,postFirstNormCorrections,(H i).1] using hfirst i
    | succ t =>
      exact (H i).2.2.2 t (by omega)
  · intro i t h0 ht
    cases t with
    | zero => omega
    | succ t => exact (H i).2.1 t (by omega)

section Separation

variable [Fact (Nat.Prime (n+1))]

local notation "cap" => (1+((n+1)-1)*Nat.factorization (Polynomial.natDegree F) (n+1))
local notation "Wt" => terminalInfinityDivisor (F := F) (q := (n+1)) (Polynomial.natDegree F)

/-- Regular post-first N4 tower observations now feed the actual
terminal merge, outer reductions and initial/last prepared scan.
The retained vector is that scan's own output. No N4 function is
substituted at S2, and no new chart, root routine, or finite-basis
acquisition is assumed to be computed by this proof-only join. -/
theorem postFirstNorm_prepared_initial_and_last
    (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : Rts → V) (first : Rts → Lˣ)
    (hstart : ∀ i, PostFirstUniform (start i))
    (hfirst : ∀ i : Rts, firstRamificationLift hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (out : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hs hq tp hp i (prepare i) (start i) (cap-2) = some (out i))
    (outerBasis : PreparedOuterBases D) (C B : ℕ → Lˣ)
    (terminalBasis : PreparedMergeBasis
      (∑ i : Rts, markedLiftLevels D hs (fun i j => (out i).level j) i (cap-1)))
    (testBasis : (outer : PreparedOuterRows F (n+1)) → PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap outer.Div Wt) C B)) :
    let agg := ∑ i : Rts, markedLiftLevels D hs (fun i j => (out i).level j) i (cap-1)
    ∃ (outer : PreparedOuterRows F (n+1)) (merge : Lˣ),
      runPreparedMergedOuter D ρ hq hs.squarefree outerBasis (cap-1) agg terminalBasis =
        some (outer,merge) ∧
      splitCoverDivisorDegree (outer.Div (cap-1)) =
        ∑ i : Rts, splitCoverDivisorDegree (markedLiftLevels D hs (fun i j => (out i).level j) i (cap-1)) ∧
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
  have H := postFirstNorm_signed_inputs D hs hq tp hp ho hsp hprod hinj cap
    prepare start first hstart hfirst out hRun
  exact runPreparedMergedOuter_initial_and_last D ρ hq hs hsp _ (postFirstNormCorrections first out) H.1
    outerBasis _ rfl terminalBasis C B testBasis

end Separation
end
end PrimeFieldFactorization.RiemannRoch
