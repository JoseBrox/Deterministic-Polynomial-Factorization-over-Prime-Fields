module

public import FactorizationAlgebra.RetainedMeetScan
public import Mathlib.Data.Nat.Log

@[expose] public section

open scoped Polynomial
open Polynomial
open PrimeFieldFactorization

namespace PrimeFieldFactorization.RiemannRoch

section ActualDivisorStep
variable {G A : Type*} [CommGroup G] [AddCommGroup A]

/-- λ=1−σ, with σ acting on divisor coefficients in the manuscript orientation. -/
def principalLambda (σ : A →+ A) : A →+ A := AddMonoidHom.id A - σ

/-- Zero-based version of the manuscript's W_t=λ^(m−t) W_m.
The terminal coefficient vector can be the integral (N/q^r)U^r e. -/
def principalInfinityChain (σ : A →+ A) (N : ℕ) (Wlast : A) (t : ℕ) : A :=
  (principalLambda σ)^[N-1-t] Wlast

theorem principalInfinityChain_step (σ : A →+ A) (N : ℕ) (Wlast : A) (t : ℕ)
    (ht : t+1 < N) :
    principalInfinityChain σ N Wlast t =
      principalLambda σ (principalInfinityChain σ N Wlast (t+1)) := by
  unfold principalInfinityChain
  rw [show N-1-t = (N-1-(t+1))+1 by omega, Function.iterate_succ_apply']

/-- Witness-level predecessor law, not monotonicity as an assumed Boolean.
The earlier reduced D differs from λDnext by div(C). If h witnesses
the later test, (h/σh)(C/σC) witnesses the earlier test. -/
theorem retainedPrincipal_predecessor
    (div : G →* Multiplicative A) (σg : G →* G) (σd : A →+ A)
    (deck : ∀ g, Multiplicative.toAdd (div (σg g)) = σd (Multiplicative.toAdd (div g)))
    (D : ℕ → A) (W : ℕ → A) (t : ℕ) (C h : G)
    (hD : D t = principalLambda σd (D (t+1)) + Multiplicative.toAdd (div C))
    (hW : W t = principalLambda σd (W (t+1)))
    (hh : Multiplicative.toAdd (div h) = principalLambda σd (D (t+1)) - W (t+1)) :
    Multiplicative.toAdd (div ((h / σg h) * (C / σg C))) =
      principalLambda σd (D t) - W t := by
  rw [map_mul, _root_.map_div, _root_.map_div]
  change Multiplicative.toAdd (div h) - Multiplicative.toAdd (div (σg h)) +
    (Multiplicative.toAdd (div C) - Multiplicative.toAdd (div (σg C))) = _
  rw [deck, deck, hD, hW]
  change principalLambda σd (Multiplicative.toAdd (div h)) +
    principalLambda σd (Multiplicative.toAdd (div C)) =
    principalLambda σd (principalLambda σd (D (t+1)) + Multiplicative.toAdd (div C)) -
      principalLambda σd (W (t+1))
  rw [hh, map_sub, map_add]
  abel

end ActualDivisorStep

section Search
variable {K : Type} [Field K] [DecidableEq K]
variable {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

abbrev meetTest (t : ℕ) := solveHermiteMeet (width t) (order t) (jets t)

/-- Binary on [lo,hi). The vector at a successful midpoint is kept, and
is reused if the upper recursive branch returns none. No final re-solve. -/
def binaryRetainedMeet : ℕ → ℕ → ℕ → Option (SelectedMeet (K := K) width)
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match meetTest width order jets mid with
      | none => binaryRetainedMeet fuel lo mid
      | some u =>
        match binaryRetainedMeet fuel (mid+1) hi with
        | none => some ⟨mid,u⟩
        | some v => some v
    else none

/-- Exact interval specification, with a checked negative result. -/
def BinaryMeetSpec (lo hi : ℕ) : Option (SelectedMeet (K := K) width) → Prop
  | none => ∀ t, lo ≤ t → t < hi → meetTest width order jets t = none
  | some v => lo ≤ v.1 ∧ v.1 < hi ∧ meetTest width order jets v.1 = some v.2 ∧
      ∀ t, v.1 < t → t < hi → meetTest width order jets t = none

theorem binaryRetainedMeet_spec
    (N : ℕ)
    (up : ∀ a b, a ≤ b → b < N → meetTest width order jets a = none →
      meetTest width order jets b = none)
    (fuel lo hi : ℕ) (hhi : hi ≤ N) (hlen : hi-lo < 2 ^ fuel) :
    BinaryMeetSpec width order jets lo hi (binaryRetainedMeet width order jets fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    intro t ht hb
    omega
  | succ fuel ih =>
    rw [pow_succ] at hlen
    rw [binaryRetainedMeet]
    split
    · rename_i h
      let mid := (lo + hi) / 2
      have hl : lo ≤ mid := by dsimp [mid]; omega
      have hh : mid < hi := by dsimp [mid]; omega
      change BinaryMeetSpec width order jets lo hi (match meetTest width order jets mid with
        | none => binaryRetainedMeet width order jets fuel lo mid
        | some u => match binaryRetainedMeet width order jets fuel (mid+1) hi with
          | none => some ⟨mid,u⟩
          | some v => some v)
      cases he : meetTest width order jets mid with
      | none =>
        have hrec := ih lo mid (by omega) (by dsimp [mid]; omega)
        cases hr : binaryRetainedMeet width order jets fuel lo mid with
        | none =>
          rw [hr] at hrec
          intro t ht hb
          by_cases hlt : t < mid
          · exact hrec t ht hlt
          · exact up mid t (by omega) (by omega) he
        | some v =>
          rw [hr] at hrec
          obtain ⟨hlo,hmid,hv,hmax⟩ := hrec
          refine ⟨hlo,by omega,hv,?_⟩
          intro t ht hb
          by_cases hlt : t < mid
          · exact hmax t ht hlt
          · exact up mid t (by omega) (by omega) he
      | some u =>
        have hrec := ih (mid+1) hi hhi (by dsimp [mid]; omega)
        cases hr : binaryRetainedMeet width order jets fuel (mid+1) hi with
        | none =>
          rw [hr] at hrec
          refine ⟨hl,hh,he,?_⟩
          intro t ht hb
          exact hrec t (by change mid < t at ht; omega) hb
        | some v =>
          rw [hr] at hrec
          obtain ⟨hlo,hhi',hv,hmax⟩ := hrec
          exact ⟨by omega,hhi',hv,hmax⟩
    · intro t ht hb
      omega


/-- The actual per-level RR bridge identifies each negative solver reply
with absence of a *principal witness*. Authentic reduction corrections
and deck transport then imply the needed initial-segment law. -/
theorem meetFailures_up_of_principalChain
    {G A : Type*} [CommGroup G] [AddCommGroup A]
    (N : ℕ) (div : G →* Multiplicative A) (σg : G →* G) (σd : A →+ A)
    (deck : ∀ g, Multiplicative.toAdd (div (σg g)) = σd (Multiplicative.toAdd (div g)))
    (D : ℕ → A) (Wlast : A) (C : ℕ → G)
    (hD : ∀ t, t+1 < N →
      D t = principalLambda σd (D (t+1)) + Multiplicative.toAdd (div (C t)))
    (auth : ∀ t < N, meetTest width order jets t = none ↔
      ¬ ∃ g, Multiplicative.toAdd (div g) =
        principalLambda σd (D t) - principalInfinityChain σd N Wlast t) :
    ∀ a b, a ≤ b → b < N → meetTest width order jets a = none →
      meetTest width order jets b = none := by
  intro a b hab hb ha
  induction b generalizing a with
  | zero =>
    have e : a = 0 := by omega
    subst a
    exact ha
  | succ b ih =>
    by_cases e : a = b+1
    · subst a
      exact ha
    · have hbn := ih a (by omega) (by omega) ha
      apply (auth (b+1) hb).mpr
      rintro ⟨g,hg⟩
      exact (auth b (by omega)).mp hbn
        ⟨(g / σg g) * (C b / σg (C b)),
          retainedPrincipal_predecessor div σg σd deck D
            (principalInfinityChain σd N Wlast) b (C b) g (hD b hb)
            (principalInfinityChain_step σd N Wlast b hb) hg⟩

/-- At most log₂(N)+1 live calls, each querying an existing meet once.
This is a depth bound, not a tariff for any geometric oracle or matrix. -/
def runBinaryRetainedMeet (N : ℕ) : Option (SelectedMeet (K := K) width) :=
  binaryRetainedMeet width order jets ((Nat.log 2 N).succ) 0 N

/-- Same level AND same dependent vector as the checked exhaustive scan.
In particular the existing same-vector S2 equalities can be reused. -/
theorem runBinaryRetainedMeet_eq_scan
    (N : ℕ) (up : ∀ a b, a ≤ b → b < N → meetTest width order jets a = none →
      meetTest width order jets b = none) :
    runBinaryRetainedMeet width order jets N = scanRetainedMeet width order jets N := by
  have H := binaryRetainedMeet_spec width order jets N up ((Nat.log 2 N).succ) 0 N
    le_rfl (by simpa only [Nat.sub_zero] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  change BinaryMeetSpec width order jets 0 N (runBinaryRetainedMeet width order jets N) at H
  cases hb : runBinaryRetainedMeet width order jets N with
  | none =>
    rw [hb] at H
    exact ((scanRetainedMeet_none width order jets N).mpr (fun t ht => H t (Nat.zero_le _) ht)).symm
  | some v =>
    rw [hb] at H
    obtain ⟨_,hvN,hv,hvMax⟩ := H
    cases hs : scanRetainedMeet width order jets N with
    | none =>
      have hn := (scanRetainedMeet_none width order jets N).mp hs _ hvN
      simp only [meetTest] at hv; rw [hv] at hn
      contradiction
    | some w =>
      obtain ⟨hwN,hw,hwMax⟩ := scanRetainedMeet_some width order jets N w hs
      have e : v.1 = w.1 := by
        apply le_antisymm
        · by_contra! h
          have hn := hwMax _ h hvN
          simp only [meetTest] at hv; rw [hv] at hn
          contradiction
        · by_contra! h
          have hn := hvMax _ h hwN
          simp only [meetTest] at hn; rw [hw] at hn
          contradiction
      cases v with
      | mk i u =>
        cases w with
        | mk j z =>
          change i = j at e
          subst j
          have eu : u = z := Option.some.inj (hv.symm.trans hw)
          rw [eu]


section Controls
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem binaryRetainedMeet_zero_control :
    runBinaryRetainedMeet (fun _ (_ : Fin 1) => 1) (fun _ (_ : Fin 1) => 1)
      (fun _ _ _ => (0 : ZMod 5)) 0 = none := rfl

/-- On a singleton range, the output is precisely the one native reply,
zero or nonzero. No additional call is used to get a witness. -/
theorem binaryRetainedMeet_singleton_control
    (jet : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K) :
    runBinaryRetainedMeet width order jet 1 =
      (meetTest width order jet 0).map (fun u => ⟨0,u⟩) := by
  have e : (Nat.log 2 1).succ = 1 := by decide
  unfold runBinaryRetainedMeet
  rw [e,binaryRetainedMeet, ite_eq_left (by decide : 0 < 1)]
  have hm : (0 + 1) / 2 = 0 := by decide
  simp only [hm]
  cases h : meetTest width order jet 0 <;> rfl

end Controls

end Search
end PrimeFieldFactorization.RiemannRoch


namespace FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
noncomputable section

section ActualFiniteDeck
open IsDedekindDomain
variable {k : Type} [Field k]
variable (P : k[X]) (r : ℕ) [NeZero r]
variable [Fact (Irreducible (coverKummerPolynomial P r))]
variable [FiniteDimensional (RatFunc k) (CoverFunctionField P r)]
variable [IsGalois (RatFunc k) (CoverFunctionField P r)]

/-- On genuine finite places the deck equivariance required by the
chain is already proved by the canonical integral closure transport. -/
theorem finitePrincipalCoeff_deck (ζ : k) (hζ : ζ ^ r = 1)
    (g : CoverFunctionField P r) (p : HeightOneSpectrum (CoverAffineIntegral P r)) :
    coverAffinePrincipalCoeff P r (coverKummerGenerator P r ζ hζ g) p =
      coverAffinePrincipalCoeff P r g
        (coverGaloisPlacePullback (A := k[X]) (coverKummerGenerator P r ζ hζ) p) := by
  have H := (coverKummerPrimeDeck_valuation P r ζ hζ p g).1
  exact congrArg (fun x => -WithZero.log x) H
end ActualFiniteDeck

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)
variable (F : K[X]) (q : ℕ) [NeZero q]

def callBinaryMeetS2 (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (masks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    Option (ℕ × Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F))) :=
  (runBinaryRetainedMeet width order jets N).map fun v =>
    (v.1, callRetainedCircuitS2 F q ζ (gamma v) (masks v.1)
      (some (selectedMeetRows width C B den columns v)))

/-- The exact readout including the distinction between absent selection
and a retained level with refused readout is unchanged. The hypothesis
is the signed divisor chain, not an asserted monotone test. -/
theorem callBinaryMeetS2_eq_scanned_of_principalChain
    {G A : Type*} [CommGroup G] [AddCommGroup A]
    (N : ℕ) (div : G →* Multiplicative A) (σg : G →* G) (σd : A →+ A)
    (deck : ∀ g, Multiplicative.toAdd (div (σg g)) = σd (Multiplicative.toAdd (div g)))
    (D : ℕ → A) (Wlast : A) (correction : ℕ → G)
    (hD : ∀ t, t+1 < N →
      D t = principalLambda σd (D (t+1)) + Multiplicative.toAdd (div (correction t)))
    (auth : ∀ t < N, meetTest width order jets t = none ↔
      ¬ ∃ g, Multiplicative.toAdd (div g) =
        principalLambda σd (D t) - principalInfinityChain σd N Wlast t)
    (ζ : K) (gamma : SelectedMeet (K := K) width → K)
    (masks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    callBinaryMeetS2 width order jets F q N ζ gamma masks C B den columns =
      callScannedMeetS2 width order jets F q N ζ gamma masks C B den columns := by
  unfold callBinaryMeetS2 callScannedMeetS2
  rw [runBinaryRetainedMeet_eq_scan width order jets N
    (meetFailures_up_of_principalChain width order jets N div σg σd deck D Wlast correction hD auth)]

end
end FactorizationAlgebra.CyclicCoverMarks
