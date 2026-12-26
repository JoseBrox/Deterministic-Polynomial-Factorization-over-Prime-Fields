module

public import FactorizationAlgebra.RetainedIssuedOuterS2Initial
public import FactorizationAlgebra.RetainedQuotientNativeSplit

/-! Continuations for a returned factor-free packet. The old quotient
callers occur in the proofs as a reference only; neither continuation
starts a search. Both take the actual selected original dense basis. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {F : K[X]} {q d v : ℕ} [NeZero q]

/-- The order mask and the normalization may be compared independently
in reference proofs. The scheduled driver supplies the same exact number
to both. -/
def consumeFactorFreeQuotientScalarAtCards (orderCard phaseCard : ℕ) (ζ : K) (hm : F.Monic)
    (port : RetainedScalarRootPort K q) (level : RetainedFactorFreeLevel K q)
    (a : AffineSupportFractionPacket K q) : Option (PreparedScalarS2Reply F q) :=
  callFactorFreeCorrectionAtCard phaseCard hm port ζ (quotientOrderMask F orderCard level.affine.finiteBasis) a

/-- The selected divisor's original columns determine the quotient
buckets; the same packet goes directly to weighted regularization
and the existing scalar port, without a second last-success call. -/
def consumeFactorFreeQuotientScalar (cardK : ℕ) (ζ : K) (hm : F.Monic)
    (port : RetainedScalarRootPort K q) (level : RetainedFactorFreeLevel K q)
    (a : AffineSupportFractionPacket K q) : Option (PreparedScalarS2Reply F q) :=
  consumeFactorFreeQuotientScalarAtCards cardK (Fintype.card K) ζ hm port level a

theorem consumeFactorFreeQuotientScalar_eq_reference (cardK d : ℕ) (ζ : K)
    (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ)
    (hm : F.Monic) (port : RetainedScalarRootPort K q) {s : ℕ}
    {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d ζ f A N = some (s,a)) :
    callFactorFreeQuotientScalar F cardK d ζ f A N hm port =
      some (s,a,consumeFactorFreeQuotientScalar cardK ζ hm port (A s) a) := by
  rw [callFactorFreeQuotientScalar,callFactorFreeRetainedScalar,hout,Option.map_some]
  rfl

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

def consumeFactorFreeQuotientNativeAtCards (orderCard phaseCard : ℕ) (ζ : K) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (level : RetainedFactorFreeLevel K q) (a : AffineSupportFractionPacket K q) :
    Option (PreparedPrimeFieldReply K p q) :=
  ((consumeFactorFreeQuotientScalarAtCards orderCard phaseCard ζ hmF port level a).bind
    (finishPreparedScalarS2 hmF)).map (readPreparedPrimeFieldReply p h R)

/-- Keep the existing early tag, or the existing first-passing gcd and
quotient, followed by the same coefficient reader. -/
def consumeFactorFreeQuotientNative (cardK : ℕ) (ζ : K) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (level : RetainedFactorFreeLevel K q) (a : AffineSupportFractionPacket K q) :
    Option (PreparedPrimeFieldReply K p q) :=
  consumeFactorFreeQuotientNativeAtCards p h cardK (Fintype.card K) ζ hmF port R level a

omit [CharP K p] in
theorem consumeFactorFreeQuotientNative_eq_reference (cardK d : ℕ) (ζ : K)
    (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ)
    (hm : h.Monic) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p) {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d ζ f A N = some (s,a)) :
    callFactorFreeQuotientNative p h cardK d ζ f A N hm port R =
      some (s,a,consumeFactorFreeQuotientNative p h cardK ζ (hm.map φ) port R (A s) a) := by
  rw [callFactorFreeQuotientNative,
    consumeFactorFreeQuotientScalar_eq_reference cardK d ζ f A N (hm.map φ) port hout,
    Option.map_some]
  rfl

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)

/-- Same-call reading of the exact native reply, with the original split
polynomial as the chart. The proposition concerns the consumer itself;
the old search expression is used only via its output equation. -/
theorem consumeFactorFreeQuotientNative_selected_labels
    (hmap : HF = F) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hmF : F.Monic) (hs : h.Splits) (hsep : h.Separable)
    (hne : h ≠ 1) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p)
    (Div : ℕ → V) (Wlast : V) (hW : ∀ a : P, Wlast (.inl a) = 0)
    (hdegW : splitCoverDivisorDegree Wlast = 0) (reduce : ℕ → Lˣ)
    (hchain : ∀ t, t+1 < N → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq
      (hmap ▸ (hsep.map (f := φ)).squarefree) (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) t))
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A N = some (s,a)) :
    let run := consumeFactorFreeQuotientNative p h cardK D.zeta hmF port R (A s) a
    let scalar := consumeFactorFreeQuotientScalar cardK D.zeta hmF port (A s) a
    (∃ g c : (ZMod p)[X],
      scalar = some (.inl (g.map φ,c.map φ)) ∧ run = some (.inl (g,c)) ∧ ProperSplit h g c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra F),
      scalar = some (.inr (γ,M)) ∧
      (∀ j, let a₀ := readPrimeFieldPolynomial p R (AdjoinRoot.modByMonicHom hmF (M j))
        a₀.map φ = AdjoinRoot.modByMonicHom hmF (M j) ∧
        ∀ x (_hx : h.IsRoot x) (hxF : F.IsRoot (φ x)),
          φ (a₀.eval x) = markSpecialization F (φ x) hxF (M j)) ∧
      (∀ j g, selectPreparedMaskGcd F hmF M = some (j,g) →
        let a₀ := readPrimeFieldPolynomial p R (AdjoinRoot.modByMonicHom hmF (M j))
        let g₀ := normalize (EuclideanDomain.gcd h (1-a₀))
        g₀.map φ = g ∧ (h /ₘ g₀).map φ = F /ₘ g ∧
        run = some (.inr (γ,j,g₀,h /ₘ g₀)) ∧ ProperSplit h g₀ (h /ₘ g₀) ∧
        ∀ x (_hx : h.IsRoot x) (hxF : F.IsRoot (φ x)),
          g₀.IsRoot x ↔ markSpecialization F (φ x) hxF (M j) = 1)) := by
  subst F
  dsimp only
  have H := callFactorFreeQuotientNative_selected_labels p h D hz cardK hcard hq hm hs hsep
    hne f hf A N port R Div Wlast hW hdegW reduce hchain auth hout
  dsimp only at H
  rw [consumeFactorFreeQuotientScalar_eq_reference cardK d D.zeta f A N (hm.map φ) port hout,
    consumeFactorFreeQuotientNative_eq_reference p h cardK d D.zeta f A N hm port R hout] at H
  rcases H with ⟨g,c,hS,hN,hP⟩ | ⟨γ,M,hS,hLabels,hSelect⟩
  · exact .inl ⟨g,c,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2,
      (Prod.mk.inj (Prod.mk.inj (Option.some.inj hN)).2).2,hP⟩
  · refine .inr ⟨γ,M,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2,?_,?_⟩
    · intro j
      refine ⟨(hLabels j).1,?_⟩
      intro x hx _
      exact (hLabels j).2 x hx
    · intro j g hSel
      obtain ⟨hg,hc,hOut,hPro,hRoot⟩ := hSelect j g hSel
      refine ⟨hg,hc,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hOut)).2).2,hPro,?_⟩
      intro x hx _
      exact hRoot x hx

end
end PrimeFieldFactorization.RiemannRoch
