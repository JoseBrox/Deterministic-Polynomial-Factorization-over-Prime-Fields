module

public import FactorizationAlgebra.RetainedMountedOuterInitial
public import FactorizationAlgebra.RetainedSignedOuterNativeJoin

/-! Initial principality on the actual outer trace prevents a
failed S2 search. The native continuation uses the returned
maximal packet directly, without selecting a new one. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedS2Join

noncomputable section

open MountedOwnerSeal (shift)
open MountedOwnerLive (Live)
open SignedOuterDescent (Seed Trace AuthenticTrace)
open SignedOuterNative (Selected search search_exact descendNative runNative OnChart)

section Search

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "φ" => denseCertificatePolynomial
local notation "Wt" => terminalInfinityDivisor (F := F) (q := (n+1)) F.natDegree

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

/-- Observations concern the literal S2 search from the descended
seed. Its top pivots are read from the same terminal receipt. -/
theorem observed_search (prime : Nat.Prime (n+1)) (f : DenseMaskRow K s) (hf : φ f = F)
    (R : V) (seed : Seed K Q)
    (top : ∀ j, ShiftPivot (shift n d) (DensePivotIdeal.bankColumn seed.packet.bank j) j)
    (x : Trace K Q m) (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f (shift n d) m seed R x Div reduce) :
    (search f d D.zeta x = none ↔
      ∀ t < m+1, ¬ ∃ u : Lˣ, coverPrincipalFinsupp D u = retainedPrincipalTarget D (m+1) Div Wt t) ∧
    ∀ t a, search f d D.zeta x = some (t,a) → Selected D f x Div t a :=
  search_exact D hs hq f hf (shift n d) seed R x Div reduce hx prime top

/-- Only the true initial principal function is needed to rule out
the genuine none branch. Maximality describes the actual packet. -/
theorem search_of_initial (prime : Nat.Prime (n+1)) (f : DenseMaskRow K s) (hf : φ f = F)
    (R : V) (seed : Seed K Q)
    (top : ∀ j, ShiftPivot (shift n d) (DensePivotIdeal.bankColumn seed.packet.bank j) j)
    (x : Trace K Q m) (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f (shift n d) m seed R x Div reduce)
    (initial : ∃ u : Lˣ, coverPrincipalFinsupp D u = retainedPrincipalTarget D (m+1) Div Wt 0) :
    ∃ t a, search f d D.zeta x = some (t,a) ∧ Selected D f x Div t a := by
  obtain ⟨hNone,hSome⟩ := observed_search D hs hq prime f hf R seed top x Div reduce hx
  have H : search f d D.zeta x ≠ none := fun h => hNone.mp h 0 (Nat.succ_pos m) initial
  obtain ⟨⟨t,a⟩,h⟩ := Option.ne_none_iff_exists'.mp H
  exact ⟨t,a,h,hSome t a h⟩

end Search

section Native

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n d s : ℕ}
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor HF Q
local notation "L" => CoverFunctionField HF Q
local notation "m₀" => (((n+1)-1)*Nat.factorization (Polynomial.natDegree HF) (n+1))

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [Fact (Nat.Prime (n+1))]
variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) K)) (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)

set_option maxHeartbeats 2300000 in
/-- The issued terminal seed uses the existing one-pass descent and
native continuation. Its real initial witness, derived from Live,
feeds the single retained search; that exact packet supplies the
native pair on the original unpadded chart. -/
theorem native_from_terminal
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1)
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = HF)
    (R : V) (seed : Seed K Q)
    (top : ∀ j, ShiftPivot (shift n d) (DensePivotIdeal.bankColumn seed.packet.bank j) j)
    (hAuth : SignedOuterAdvance.Authentic D (hs.map (f := φ)) hq R seed.packet)
    (hDeg : splitCoverDivisorDegree R = 0) (hLive : Live D m₀ R)
    (port : RetainedScalarRootPort K Q) (reader : PrimeFieldScalarReader (K := K) p) :
    ∃ (x : Trace K Q m₀) (Div : ℕ → V) (reduce : ℕ → Lˣ)
      (t : ℕ) (a : AffineSupportFractionPacket K Q) (reply : PreparedPrimeFieldReply K p Q),
      SignedOuterDescent.descend f d D.zeta (shift n d) m₀ seed = some x ∧
      AuthenticTrace D (hs.map (f := φ)) hq f (shift n d) m₀ seed R x Div reduce ∧
      search f d D.zeta x = some (t,a) ∧ Selected D f x Div t a ∧
      runNative p h hm f d D.zeta x port reader = some (t,a,reply) ∧
      descendNative p h m₀ hm f d D.zeta (shift n d) seed port reader = some (t,a,reply) ∧
      markedNativeReplyProper p h reply ∧ OnChart p h hm f D.zeta x port (t,a,reply) := by
  have hsep : (h.map (algebraMap (ZMod p) K)).Separable := hs.map (f := φ)
  obtain ⟨x,Div,reduce,hr,hx,hd,_,hInit⟩ :=
    MountedOuterInitial.descend_initial D hsep hq (hsp.map φ) f hf R seed hAuth hDeg hLive
  obtain ⟨t,a,hS,hSelected⟩ := search_of_initial D hsep hq Fact.out f hf R seed top x Div reduce hx hInit
  obtain ⟨reply,hNative,hProper,hChart⟩ :=
    SignedOuterNative.native_selected p h D hq hm hsp hs hne f hf (shift n d) seed R x Div reduce hx
      top hd port reader t a hS hSelected
  have hAll : descendNative p h m₀ hm f d D.zeta (shift n d) seed port reader = some (t,a,reply) := by
    rw [descendNative,SignedOuterNative.descendNativeAtCard,hr,Option.bind_some]
    exact hNative
  exact ⟨x,Div,reduce,t,a,reply,hr,hx,hS,hSelected,hNative,hAll,hProper,hChart⟩

end Native
end
end PrimeFieldFactorization.RiemannRoch.MountedS2Join
