module

public import FactorizationAlgebra.RetainedSignedOuterNative

/-! Consume the exact S2 packet read from the bounded signed descent.
The early marked rank/homogenizer tag is independent of the early S2
tag: the former bypasses this whole continuation. No failure is a split. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterNative
open SignedOuterDescent (Seed Trace AuthenticTrace)
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n s d : ℕ}
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "J" => Fin (n+1)

abbrev NativeOut (K : Type) [Field K] (p q : ℕ) [Fact (Nat.Prime p)] :=
  ℕ × AffineSupportFractionPacket K q × PreparedPrimeFieldReply K p q

/-- The selected packet uses its scheduled numeric cardinality. -/
def runNativeAtCard (cardK : ℕ) {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (x : Trace K (n+1) m) (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p) :
    Option (NativeOut K p (n+1)) :=
  (search f d ζ x).bind fun (t,a) =>
    (consumeFactorFreeQuotientNativeAtCards p h cardK cardK ζ (hm.map φ) port R
      (levels x (denseMaskDegree f) t) a).map fun reply => (t,a,reply)

def runNative {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (x : Trace K (n+1) m) (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p) :
    Option (NativeOut K p (n+1)) :=
  runNativeAtCard p h (Fintype.card K) hm f d ζ x port R

/-- Descend once and use the scheduled cardinality at the selected packet. -/
def descendNativeAtCard (cardK m : ℕ) (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (shift : J → ℕ) (seed : Seed K (n+1)) (port : RetainedScalarRootPort K (n+1))
    (R : PrimeFieldScalarReader (K := K) p) : Option (NativeOut K p (n+1)) :=
  (SignedOuterDescent.descend f d ζ shift m seed).bind fun x =>
    runNativeAtCard p h cardK hm f d ζ x port R

def descendNative (m : ℕ) (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (shift : J → ℕ) (seed : Seed K (n+1)) (port : RetainedScalarRootPort K (n+1))
    (R : PrimeFieldScalarReader (K := K) p) : Option (NativeOut K p (n+1)) :=
  descendNativeAtCard p h (Fintype.card K) m hm f d ζ shift seed port R

/-- At the already observed dispatch boundary, preserve marked early
rank/homogenizer outright. A failed stage remains `none`. -/
def route {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p)
    (seen : Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ Trace K (n+1) m)) :
    Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeOut K p (n+1)) :=
  seen.bind fun
  | .inl early => some (.inl early)
  | .inr x => (runNative p h hm f d ζ x port R).map Sum.inr

omit [CharP K p] in
theorem route_early {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p)
    (e : ℕ × NativeMarkedTowerEarly K p) :
    route (m := m) p h hm f d ζ port R (some (.inl e)) = some (.inl e) := rfl

omit [CharP K p] in
theorem route_empty {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p) :
    route (m := m) p h hm f d ζ port R none = none := rfl

/-- This describes the actual native reply, and its own original-chart
scalar tag or first passing gcd mask. -/
def OnChart {m : ℕ} (hm : h.Monic) (f : DenseMaskRow K s) (ζ : K)
    (x : Trace K (n+1) m) (port : RetainedScalarRootPort K (n+1)) (out : NativeOut K p (n+1)) : Prop :=
  let (t,a,reply) := out
  let scalar := consumeFactorFreeQuotientScalar (Fintype.card K) ζ (hm.map φ) port
    (levels x (denseMaskDegree f) t) a
  match reply with
  | .inl (g,c) => scalar = some (.inl (g.map φ,c.map φ))
  | .inr (γ,j,g,c) => ∃ M : J → MarkAlgebra HF,
      scalar = some (.inr (γ,M)) ∧ selectPreparedMaskGcd HF (hm.map φ) M = some (j,g.map φ) ∧
        c.map φ = HF /ₘ (g.map φ)

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [Fact (Nat.Prime (n+1))]
variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) K)) (n+1) d) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "L" => CoverFunctionField HF (n+1)
local notation "V" => SplitCoverDivisor HF (n+1)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "m₀" => (((n+1)-1)*Nat.factorization (Polynomial.natDegree HF) (n+1))
local notation "cap" => (1+m₀)
local notation "depth" => (cap-2)
local notation "Rts" => Multiset.toFinset (Polynomial.roots HF)
local notation "Marked" => NativeMarkedTowerTrace Rts V Lˣ

set_option maxHeartbeats 2600000 in
/-- The selected native tag is proper; the terminal argument proves
mixedness when needed, with no supplied mixed-mask assertion. -/
theorem native_selected
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1)
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = HF)
    (shift : J → ℕ) (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m₀)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D (hs.map (f := φ)) hq f shift m₀ seed W x Div reduce)
    (top : ∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn seed.packet.bank j) j)
    (hdeg : splitCoverDivisorDegree (Div m₀) = 0)
    (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p)
    (t : ℕ) (a : AffineSupportFractionPacket K (n+1)) (hout : search f d D.zeta x = some (t,a))
    (seen : Selected D f x Div t a) :
    ∃ reply, runNative p h hm f d D.zeta x port R = some (t,a,reply) ∧
      markedNativeReplyProper p h reply ∧ OnChart p h hm f D.zeta x port (t,a,reply) := by
  let levels₀ := levels x (denseMaskDegree f)
  have hc : m₀+1 = cap := Nat.add_comm _ _
  have hout' : runFactorFreeRetainedCorrection d D.zeta f levels₀ cap = some (t,a) := by
    rw [← hc]
    exact hout
  have ha := levels_auth D (hs.map (f := φ)) hq f hf shift seed W x Div reduce hx Fact.out top
    t seen.legal
  rw [hc] at ha
  have hw : RetainedCorrectionWitness D cap Div
      (terminalInfinityDivisor (F := HF) (Polynomial.natDegree HF)) t a := by
    rw [← hc]
    obtain ⟨b,hval,hdiv,_⟩ := seen.original
    exact ⟨seen.legal,⟨b,hval,hdiv⟩,seen.maximal⟩
  have H := callFactorFreeQuotientNative_terminal_proper p h D ρ (Fintype.card K) rfl hq hm hsp hs hne
    f levels₀ port R Div reduce (fun j hj => hx.signed j (by omega))
    (by simpa only [show cap-1 = m₀ by omega] using hdeg) hout' hw ha
  dsimp only at H
  rw [consumeFactorFreeQuotientScalar_eq_reference (Fintype.card K) d D.zeta f levels₀ cap
      (hm.map φ) port hout',
    consumeFactorFreeQuotientNative_eq_reference p h (Fintype.card K) d D.zeta f levels₀ cap
      hm port R hout'] at H
  have hRun (reply : PreparedPrimeFieldReply K p (n+1))
      (hn : consumeFactorFreeQuotientNative p h (Fintype.card K) D.zeta (hm.map φ) port R
        (levels₀ t) a = some reply) :
      runNative p h hm f d D.zeta x port R = some (t,a,reply) := by
    rw [runNative,runNativeAtCard,hout,Option.bind_some]
    change Option.map (fun rr => (t,a,rr))
      (consumeFactorFreeQuotientNative p h (Fintype.card K) D.zeta (hm.map φ) port R (levels₀ t) a) = _
    rw [hn]
    rfl
  rcases H with ⟨g,c,hS,hN,hProper⟩ | ⟨γ,M,j,g,hS,hJ,hC,hN,hProper⟩
  · have hn := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hN)).2).2
    exact ⟨.inl (g,c),hRun _ hn,hProper,
      (Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2⟩
  · have hn := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hN)).2).2
    exact ⟨.inr (γ,j,g,h /ₘ g),hRun _ hn,hProper,
      ⟨M,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2,hJ,hC⟩⟩

set_option maxHeartbeats 2600000 in
/-- Join the actual marked edge certificates, issued terminal section,
and stored outer trace to the one native call. No semantic outer basis
provider, additional local test, or supplied native mask is used. -/
theorem native_marked
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1)
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = HF)
    (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m₀)
    (hr : SignedOuterDescent.descend f d D.zeta (fun i : J => i.val*d) m₀ seed = some x)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D (hs.map (f := φ)) hq f (fun i : J => i.val*d) m₀ seed W x Div reduce)
    (hcap : 2 ≤ cap) (tr : Marked) (first : Rts → Lˣ)
    (hfirst : ∀ i : Rts, firstRamificationLift (hs.map (f := φ)) i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (tr.level 0 i) + divisor (first i))
    (hEdge : ∀ k < depth, ∀ i, tr.level k i =
      lam (tr.level (k+1) i) + divisor (tr.correction k i))
    (hU : ∀ i, PostFirstUniform (tr.level depth i))
    (g : Lˣ)
    (terminal : TerminalRead D (hs.map (f := φ)) hq f (∑ i : Rts, tr.level depth i) W seed g)
    (port : RetainedScalarRootPort K (n+1)) (R : PrimeFieldScalarReader (K := K) p) :
    ∃ t a reply, search f d D.zeta x = some (t,a) ∧ Selected D f x Div t a ∧
      runNative p h hm f d D.zeta x port R = some (t,a,reply) ∧
      descendNative p h m₀ hm f d D.zeta (fun i : J => i.val*d) seed port R = some (t,a,reply) ∧
      route p h hm f d D.zeta port R (some (.inr x)) = some (.inr (t,a,reply)) ∧
      markedNativeReplyProper p h reply ∧ OnChart p h hm f D.zeta x port (t,a,reply) := by
  obtain ⟨t,a,hout,hSel⟩ := search_marked D (hs.map (f := φ)) hq f hf seed W x Div reduce hx
    (hsp.map φ) hcap tr first hfirst hEdge g terminal
  obtain ⟨b,sel,hi⟩ := terminal.issued
  have hMerge := (runPreparedMergeIssued_read D ρ hq (hs.map (f := φ)).squarefree _ b hi).2.1
  have hDeg : splitCoverDivisorDegree (Div m₀) = 0 := by
    rw [hx.terminalDiv,hMerge,map_add,splitCoverDegree_principal,add_zero,map_sum]
    exact Finset.sum_eq_zero fun i _ => (hU i).choose_spec.2.1
  obtain ⟨reply,hNative,hProper,hChart⟩ := native_selected p h D hq hm hsp hs hne
    f hf _ seed W x Div reduce hx terminal.pivot hDeg port R t a hout hSel
  exact ⟨t,a,reply,hout,hSel,hNative,by
    rw [descendNative,descendNativeAtCard,hr,Option.bind_some]
    exact hNative,
    by simp [route,hNative],hProper,hChart⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterNative
