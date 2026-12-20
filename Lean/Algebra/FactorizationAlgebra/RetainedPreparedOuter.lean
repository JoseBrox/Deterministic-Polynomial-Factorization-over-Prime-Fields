module

public import FactorizationAlgebra.RetainedPreparedMerge

/-! The descending outer reduction from the actual terminal
representative. Every edge outputs the actual selected section of a
prepared finite/infinity test. This is semantic divisor reduction:
compact normal forms, basis acquisition, and bit bounds are separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q

variable (D : SplitKummerInfinityData F q d)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- Only indices 0 through the terminal index are used; correction t
belongs to the edge from level t+1 down to t. -/
structure PreparedOuterRows (F : K[X]) (q : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F q))] where
  Div : ℕ → SplitCoverDivisor F q
  reduce : ℕ → (CoverFunctionField F q)ˣ

/-- The basis provider is applied to the observed next representative
at each step, and must produce a basis for its exact λ target. -/
abbrev PreparedOuterBases := (t : ℕ) → (next : V) → PreparedMergeBasis (lam next)

variable [DecidableEq K]
variable (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- Start at R at the terminal index m. Test the actual λ of the
current divisor and feed the returned representative directly into
the remaining recursion. Never use a precomputed reduction unit. -/
def runPreparedOuterChain (basis : PreparedOuterBases D) :
    ℕ → V → Option (PreparedOuterRows F q)
  | 0, R => some ⟨fun _ => R, fun _ => 1⟩
  | m+1, R => do
    let (prev,c) ← runPreparedMerge D hz hq hF (lam R) (basis m R)
    let out ← runPreparedOuterChain basis m prev
    pure ⟨fun t => if t ≤ m then out.Div t else R,
      fun t => if t = m then c else out.reduce t⟩

/-- These conditions record the exact input and output of every
executed edge, not just class-equivalent abstract representatives. -/
structure PreparedOuterTrace (basis : PreparedOuterBases D) (m : ℕ) (R : V)
    (out : PreparedOuterRows F q) : Prop where
  terminal : out.Div m = R
  step : ∀ t, t < m → out.Div t = lam (out.Div (t+1)) + divisor (out.reduce t)
  readout : ∀ t, t < m → runPreparedMerge D hz hq hF
    (lam (out.Div (t+1))) (basis t (out.Div (t+1))) =
      some (out.Div t,out.reduce t)
  predecessorDegree : ∀ t, t < m → splitCoverDivisorDegree (out.Div t) = 0

/-- The actual workflow succeeds with the supplied bases. Every
predecessor has degree zero even if the terminal input was not
normalized to degree zero. -/
theorem runPreparedOuterChain_exact (basis : PreparedOuterBases D) (m : ℕ) (R : V) :
    ∃ out, runPreparedOuterChain D hz hq hF basis m R = some out ∧
      PreparedOuterTrace D hz hq hF basis m R out := by
  induction m generalizing R with
  | zero =>
    exact ⟨_,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨prev,c,hmerge,hrep,_,_,_,hdeg⟩ :=
      runPreparedMerge_exact D hz hq hF (lam R) (basis m R)
    obtain ⟨out,hout,trace⟩ := ih prev
    let longer : PreparedOuterRows F q :=
      ⟨fun t => if t ≤ m then out.Div t else R, fun t => if t = m then c else out.reduce t⟩
    refine ⟨longer,?_,?_,?_,?_,?_⟩
    · rw [runPreparedOuterChain,hmerge]
      change (runPreparedOuterChain D hz hq hF basis m prev).bind _ = some longer
      rw [hout]
      rfl
    · simp [longer]
    · intro t htm
      by_cases he : t = m
      · subst t
        simpa [longer,trace.terminal] using hrep
      · have ht : t < m := by omega
        have h₁ : t ≤ m := by omega
        have h₂ : t+1 ≤ m := by omega
        simpa [longer,h₁,h₂,he] using trace.step t ht
    · intro t htm
      by_cases he : t = m
      · subst t
        have hn : longer.Div (m+1) = R := by simp [longer]
        rw [hn]
        simpa [longer,trace.terminal] using hmerge
      · have ht : t < m := by omega
        have h₁ : t ≤ m := by omega
        have h₂ : t+1 ≤ m := by omega
        have hn : longer.Div (t+1) = out.Div (t+1) := by
          simp [longer,h₂]
        rw [hn]
        simpa [longer,h₁,he] using trace.readout t ht
    · intro t htm
      by_cases he : t = m
      · subst t
        rw [splitCoverDegree_lambda D R] at hdeg
        simpa [longer,trace.terminal] using hdeg
      · have ht : t < m := by omega
        have h₁ : t ≤ m := by omega
        simpa [longer,h₁] using trace.predecessorDegree t ht

/-- The terminal merge and outer chain consume the actual aggregate
and its computed representative without a second terminal test. -/
def runPreparedMergedOuter (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) : Option (PreparedOuterRows F q × Lˣ) := do
  let (R,merge) ← runPreparedMerge D hz hq hF A b
  let out ← runPreparedOuterChain D hz hq hF basis m R
  pure (out,merge)

/-- An authenticated scalar aggregate gives the exact terminal
representative and all signed edges of the initial test. The weighted
degree of the terminal representative is the degree of the aggregate. -/
theorem runPreparedMergedOuter_exact (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) :
    ∃ (out : PreparedOuterRows F q) (merge : Lˣ),
      runPreparedMergedOuter D hz hq hF basis m A b = some (out,merge) ∧
      runPreparedMerge D hz hq hF A b = some (out.Div m,merge) ∧
      PreparedOuterTrace D hz hq hF basis m (out.Div m) out ∧
      out.Div m = A + divisor merge ∧
      splitCoverDivisorDegree (out.Div m) = splitCoverDivisorDegree A := by
  obtain ⟨R,g,hout,hrep,_,_,_,hdeg⟩ := runPreparedMerge_exact D hz hq hF A b
  obtain ⟨out,hchain,trace⟩ := runPreparedOuterChain_exact D hz hq hF basis m R
  refine ⟨out,g,?_,?_,?_,?_,?_⟩
  · simp [runPreparedMergedOuter,hout,hchain]
  · simpa [trace.terminal] using hout
  · rw [trace.terminal]
    exact trace
  · rw [trace.terminal,hrep]
  · rw [trace.terminal,hdeg]

section InitialAndLast

variable [Fact (Nat.Prime q)]

local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "Wt" => terminalInfinityDivisor (F := F) (q := q) (Polynomial.natDegree F)

set_option maxHeartbeats 300000 in
/-- Feed the observed terminal merge and every observed outer edge
to the existing exact initial/last test. Its own selected coefficient
vector is kept. The remaining lift identities describe genuine
divisions of the marked classes; the outer reduction does not supply
those divisions or construct the input scalar aggregate. -/
theorem runPreparedMergedOuter_initial_and_last
    (hsep : F.Separable) (hs : F.Splits)
    (higher : F.roots.toFinset → ℕ → V)
    (liftReduce : F.roots.toFinset → ℕ → Lˣ)
    (hlift : ∀ i t, t+1 < cap →
      markedLiftLevels D hsep higher i t =
        lam (markedLiftLevels D hsep higher i (t+1)) + divisor (liftReduce i t))
    (outerBasis : PreparedOuterBases D) (A : V)
    (hA : A = ∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i (cap-1))
    (terminalBasis : PreparedMergeBasis A) (C B : ℕ → Lˣ)
    (testBasis : (out : PreparedOuterRows F q) → PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap out.Div Wt) C B)) :
    ∃ (out : PreparedOuterRows F q) (merge : Lˣ),
      runPreparedMergedOuter D hz hq hsep.squarefree outerBasis (cap-1) A terminalBasis =
        some (out,merge) ∧
      splitCoverDivisorDegree (out.Div (cap-1)) =
        ∑ i : F.roots.toFinset,
          splitCoverDivisorDegree (markedLiftLevels D hsep higher i (cap-1)) ∧
      let Z := retainedPrincipalTarget D cap out.Div Wt
      let T := preparedS2Target D Z C B
      let hsq := hsep.squarefree
      (∃ u, meetTest (preparedPrincipalWidth D hz hq hsq T (testBasis out))
        (preparedPrincipalOrder D hz hq hsq T (testBasis out))
        (preparedPrincipalJets D hz hq hsq T (testBasis out)) 0 = some u) ∧
      ∃ v, runPreparedPrincipalFamily D hz hq hsq T (testBasis out) cap = some v ∧ v.1 < cap ∧
        (∃ g : Lˣ, (g : L) = preparedPrincipalSection D hz hq hsq T (testBasis out) v.1 v.2 ∧
          divisor g = T v.1) ∧
        ∀ t, v.1 < t → t < cap → ¬ ∃ g : Lˣ, divisor g = Z t := by
  obtain ⟨out,g,hout,_,trace,hrep,hdeg⟩ :=
    runPreparedMergedOuter_exact D hz hq hsep.squarefree outerBasis (cap-1) A terminalBasis
  refine ⟨out,g,hout,?_,?_⟩
  · rw [hdeg,hA,map_sum]
  have hstep : ∀ t, t+1 < cap → out.Div t = lam (out.Div (t+1)) + divisor (out.reduce t) :=
    fun t ht => trace.step t (by omega)
  have hmerge : out.Div (cap-1) =
      (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i (cap-1)) + divisor g :=
    hrep.trans (congrArg (· + divisor g) hA)
  exact runPreparedReducedS2_initial_and_last D hsep hz hq hs higher liftReduce hlift
    out.Div out.reduce hstep g hmerge C B (testBasis out)

end InitialAndLast
end
end PrimeFieldFactorization.RiemannRoch
