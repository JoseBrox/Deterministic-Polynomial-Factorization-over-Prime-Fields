module

public import FactorizationAlgebra.RetainedMountedTerminalJoin

/-! The terminal weighted certificate follows the actual stored
outer corrections back to the original initial S2 test. No marked
history, independent solution or search is used. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOuterInitial

noncomputable section

open MountedOwnerLive (Live LiveAt live_edge)
open MountedOwnerSeal (shift)
open SignedOuterDescent (Seed Trace AuthenticTrace)
open SignedOuterNative (TerminalRead)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "Kb" => RatFunc K
local notation "φ" => denseCertificatePolynomial
local notation "m₀" => (((n+1)-1)*Nat.factorization F.natDegree (n+1))
local notation "Wt" => terminalInfinityDivisor (F := F) (q := (n+1)) F.natDegree

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

omit [DecidableEq K] in
/-- Each backwards use of the same signed edge multiplies the
proof witness by the appropriately iterated, sign-correct unit. -/
theorem rewind (I₀ : V) (m : ℕ) (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (edge : ∀ t < m, Div t = λ₀ (Div (t+1)) + divisor (reduce t))
    (top : LiveAt D I₀ m (Div m)) : LiveAt D I₀ 0 (Div 0) := by
  induction m with
  | zero => exact top
  | succ m ih =>
    apply ih (fun t ht => edge t (Nat.lt_trans ht (Nat.lt_succ_self m)))
    exact (live_edge D I₀ (Div m) (Div (m+1)) m (reduce m) (edge m (Nat.lt_succ_self m))).mpr top

/-- Descend from the exact terminal section/seed receipt. All
signed edges come from the returned outer trace, not from caller
data or an additional evaluation of the selected functions. -/
theorem descend_at (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (A R I₀ : V) (seed : Seed K Q) (g : Lˣ)
    (terminal : TerminalRead D hs hq f A R seed g)
    (hAuth : SignedOuterAdvance.Authentic D hs hq R seed.packet)
    (m : ℕ) (hLive : LiveAt D I₀ m R) :
    ∃ (x : Trace K Q m) (Div : ℕ → V) (reduce : ℕ → Lˣ),
      SignedOuterDescent.descend f d D.zeta (shift n d) m seed = some x ∧
      AuthenticTrace D hs hq f (shift n d) m seed R x Div reduce ∧
      TerminalRead D hs hq f A R seed g ∧ LiveAt D I₀ 0 (Div 0) := by
  obtain ⟨x,Div,reduce,hr,hx⟩ :=
    SignedOuterDescent.descend_exact D hs hq prime hsp f hf (shift n d) m seed R hAuth
  have top : LiveAt D I₀ m (Div m) := hx.terminalDiv.symm ▸ hLive
  exact ⟨x,Div,reduce,hr,hx,terminal,rewind D I₀ m Div reduce hx.signed top⟩

omit [DecidableEq K] in
/-- The zero-weight certificate is exactly the original first S2
target, in the same orientation as the positive principal readback. -/
theorem initial_target (Div : ℕ → V) :
    Live D 0 (Div 0) ↔ ∃ g : Lˣ, divisor g = retainedPrincipalTarget D (m₀+1) Div Wt 0 := by
  change (∃ g : Lˣ, divisor g = λ₀ (Div 0) - retainedInfinityAt D F.natDegree 0) ↔ _
  unfold retainedInfinityAt retainedPrincipalTarget
  rw [Nat.add_comm m₀ 1]

/-- At the manuscript outer length m₀=cap−1, the actual terminal
certificate makes the actual level-zero test principal. The
binary S2 search and scalar/native readback are not run here. -/
theorem descend_initial [Fact (Nat.Prime (n+1))] (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (A R : V) (seed : Seed K Q) (g : Lˣ)
    (terminal : TerminalRead D hs hq f A R seed g)
    (hAuth : SignedOuterAdvance.Authentic D hs hq R seed.packet)
    (hDeg : splitCoverDivisorDegree R = 0) (hLive : Live D m₀ R) :
    ∃ (x : Trace K Q m₀) (Div : ℕ → V) (reduce : ℕ → Lˣ),
      SignedOuterDescent.descend f d D.zeta (shift n d) m₀ seed = some x ∧
      AuthenticTrace D hs hq f (shift n d) m₀ seed R x Div reduce ∧
      TerminalRead D hs hq f A R seed g ∧ splitCoverDivisorDegree (Div m₀) = 0 ∧
      Live D 0 (Div 0) ∧ ∃ u : Lˣ, divisor u = retainedPrincipalTarget D (m₀+1) Div Wt 0 := by
  obtain ⟨x,Div,reduce,hRun,hx,hT,h0⟩ :=
    descend_at D hs hq Fact.out hsp f hf A R (retainedInfinityAt D F.natDegree 0) seed g
      terminal hAuth m₀ hLive
  exact ⟨x,Div,reduce,hRun,hx,hT,hx.terminalDiv.symm ▸ hDeg,h0,(initial_target D Div).mp h0⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedOuterInitial
