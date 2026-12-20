module

public import FactorizationAlgebra.PrincipalNormDegree

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

/-- An effective degree-zero difference is zero if all place weights are
strictly positive. This is the ordered-divisor argument used to turn
the Hermite inequalities into equality, not a basis construction. -/
theorem finsupp_eq_of_weighted_degree {P : Type*} (w : P → ℤ)
    (hw : ∀ p, 0 < w p) (a b : P →₀ ℤ) (hle : ∀ p, b p ≤ a p)
    (hdeg : (a-b).sum (fun p c => w p * c) = 0) : a = b := by
  classical
  by_contra hne
  have hn : a-b ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨p,hp⟩ := Finsupp.support_nonempty_iff.mpr hn
  change ∑ i ∈ (a-b).support, w i * (a-b) i = 0 at hdeg
  have hnon (i : P) : 0 ≤ (a-b) i := by
    change 0 ≤ a i - b i
    exact sub_nonneg.mpr (hle i)
  have hstrict : 0 < w p * (a-b) p :=
    mul_pos (hw p) (lt_of_le_of_ne (hnon p) (Finsupp.mem_support_iff.mp hp).symm)
  have hz : w p * (a-b) p ≤ ∑ i ∈ (a-b).support, w i * (a-b) i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hw i).le (hnon i)) hp
  omega

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q

local notation "B" => CoverAffineIntegral F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

omit [NeZero q] in
/-- Affine place weights are positive: the actual residue ring is a
nontrivial finite module over a finite base polynomial residue ring. -/
theorem coverPlaceDegree_pos (P : CoverPrincipalPlace F q) : 0 < coverPlaceDegree P := by
  cases P with
  | inr j => exact Int.zero_lt_one
  | inl v =>
    let J := v.asIdeal
    let I := J.under K[X]
    have hn : I ≠ ⊥ := Ideal.under_ne_bot K[X] v.ne_bot
    let g : K[X] := Submodule.IsPrincipal.generator I
    have hg : Ideal.span {g} = I := Ideal.span_singleton_generator I
    have hg0 : g ≠ 0 := by
      intro h
      rw [h,Ideal.span_singleton_zero] at hg
      exact hn hg.symm
    let A := K[X] ⧸ I
    let R := B ⧸ J
    let : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) L B
    let : J.LiesOver I := ⟨rfl⟩
    let : Module.Finite K A := by
      change Module.Finite K (K[X] ⧸ I)
      rw [← hg]
      exact (AdjoinRoot.powerBasis hg0).finite
    let : Module.Finite A R := Module.Finite.of_restrictScalars_finite K[X] A R
    let : Module.Finite K R := Module.Finite.trans A R
    let : J.IsPrime := v.isPrime
    let : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top'
    change 0 < (Module.finrank K R : ℤ)
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank K R)

omit [FiniteDimensional (RatFunc K) L] in
theorem splitCoverDegree_infinityChain (D : SplitKummerInfinityData F q d)
    (N : ℕ) (W : SplitCoverDivisor F q) (hW : splitCoverDivisorDegree W = 0) (t : ℕ) :
    splitCoverDivisorDegree
      (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N W t) = 0 := by
  unfold principalInfinityChain
  generalize N-1-t = k
  cases k with
  | zero => exact hW
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact splitCoverDegree_lambda D _

/-- This discharges the equality direction using only the actual norm theorem
and a degree-zero target. There is no uniqueness requirement on the function
reconstructed from the Hermite vector. -/
theorem principal_of_effective_difference (D : SplitKummerInfinityData F q d)
    (W : SplitCoverDivisor F q) (hW : splitCoverDivisorDegree W = 0)
    (u : Lˣ) (hu : ∀ p, W p ≤ coverPrincipalFinsupp D u p) :
    coverPrincipalFinsupp D u = W := by
  apply finsupp_eq_of_weighted_degree coverPlaceDegree coverPlaceDegree_pos _ _ hu
  change splitCoverDivisorDegree (coverPrincipalFinsupp D u - W) = 0
  rw [map_sub,splitCoverDegree_principal,hW,sub_zero]

variable [DecidableEq K] {m n : ℕ}
variable (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

/-- Use the actual returned vector in the forward direction. The reverse
direction needs a bounded Hermite expansion of *some* section, not
identity with the particular numeric vector chosen by Gaussian elimination. -/
theorem meet_none_iff_principal (D : SplitKummerInfinityData F q d)
    (targets : ℕ → SplitCoverDivisor F q)
    (hdeg : ∀ t, splitCoverDivisorDegree (targets t) = 0)
    (readout : ∀ t, (CoeffIndex (width t) → K) → Option Lˣ)
    (hr : ∀ t u, meetTest width order jets t = some u →
      ∃ g, readout t u = some g ∧ ∀ p, targets t p ≤ coverPrincipalFinsupp D g p)
    (encodeSection : ∀ t g, coverPrincipalFinsupp D g = targets t →
      ∃ u : CoeffIndex (width t) → K, u ≠ 0 ∧
        ∀ r, jetMatrix (width t) (order t) (jets t) u r = 0) (t : ℕ) :
    (meetTest width order jets t = none ↔
      ¬ ∃ g, coverPrincipalFinsupp D g = targets t) ∧
    (∀ u, meetTest width order jets t = some u →
      ∃ g, readout t u = some g ∧ coverPrincipalFinsupp D g = targets t) := by
  have good u (hu : meetTest width order jets t = some u) :
      ∃ g, readout t u = some g ∧ coverPrincipalFinsupp D g = targets t := by
    obtain ⟨g,hg,h⟩ := hr t u hu
    exact ⟨g,hg,principal_of_effective_difference D _ (hdeg t) _ h⟩
  refine ⟨⟨?_,?_⟩,good⟩
  · intro hn h
    obtain ⟨g,hg⟩ := h
    obtain ⟨u,hu,hjet⟩ := encodeSection t g hg
    obtain ⟨v,hv⟩ := solveHermiteMeet_complete (width t) (order t) (jets t) u hu hjet
    change solveHermiteMeet (width t) (order t) (jets t) = none at hn
    rw [hn] at hv
    contradiction
  · intro hn
    cases h : meetTest width order jets t with
    | none => rfl
    | some u =>
      obtain ⟨g,_,hg⟩ := good u h
      exact (hn ⟨g,hg⟩).elim

def retainedPrincipalTarget (D : SplitKummerInfinityData F q d) (N : ℕ)
    (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q) (t : ℕ) :
    SplitCoverDivisor F q :=
  principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors t) -
    principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast t

omit [FiniteDimensional (RatFunc K) L] [DecidableEq K] in
theorem retainedPrincipalTarget_degree_zero (D : SplitKummerInfinityData F q d) (N : ℕ)
    (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0) (t : ℕ) :
    splitCoverDivisorDegree (retainedPrincipalTarget D N divisors Wlast t) = 0 := by
  rw [retainedPrincipalTarget,map_sub,splitCoverDegree_lambda,
    splitCoverDegree_infinityChain D N Wlast hW,sub_zero]

/-- The selected vector from the executable binary search has the recovered
principal function, and every larger legal index lacks a principal witness.
Only sound reconstruction of the actual vector and completeness of the
bounded expansion are used. Geometric realization is still an input. -/
theorem binaryMeet_recoveredPrincipal (D : SplitKummerInfinityData F q d) (N : ℕ)
    (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (readout : ∀ t, (CoeffIndex (width t) → K) → Option Lˣ)
    (hr : ∀ t u, meetTest width order jets t = some u →
      ∃ g, readout t u = some g ∧
        ∀ p, retainedPrincipalTarget D N divisors Wlast t p ≤ coverPrincipalFinsupp D g p)
    (encodeSection : ∀ t g, coverPrincipalFinsupp D g = retainedPrincipalTarget D N divisors Wlast t →
      ∃ u : CoeffIndex (width t) → K, u ≠ 0 ∧
        ∀ r, jetMatrix (width t) (order t) (jets t) u r = 0)
    (v : SelectedMeet (K := K) width)
    (hv : runBinaryRetainedMeet width order jets N = some v) :
    v.1 < N ∧
      (∃ g, readout v.1 v.2 = some g ∧
        coverPrincipalFinsupp D g = retainedPrincipalTarget D N divisors Wlast v.1) ∧
      ∀ t, v.1 < t → t < N → ¬ ∃ g,
        coverPrincipalFinsupp D g = retainedPrincipalTarget D N divisors Wlast t := by
  have H := meet_none_iff_principal width order jets D
    (retainedPrincipalTarget D N divisors Wlast)
    (retainedPrincipalTarget_degree_zero D N divisors Wlast hW) readout hr encodeSection
  have hUp := meetFailures_up_of_principalChain width order jets N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
    (coverPrincipalFinsuppDeck D).toAddMonoidHom
    (coverPrincipalFinsupp_deck D) divisors Wlast correction hD
    (fun t _ => (H t).1)
  rw [runBinaryRetainedMeet_eq_scan width order jets N hUp] at hv
  obtain ⟨hi,hs,hm⟩ := scanRetainedMeet_some width order jets N v hv
  exact ⟨hi,(H v.1).2 v.2 hs,fun t h₁ h₂ => (H t).1.mp (hm t h₁ h₂)⟩

end
end PrimeFieldFactorization.RiemannRoch
