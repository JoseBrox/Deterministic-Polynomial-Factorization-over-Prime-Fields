module

public import FactorizationAlgebra.RetainedIssuedQuotientConsume

/-! A continuation of the actual regular issued outer-and-S2 result.
The selected packet and index are not obtained a second time. Under the
canonical terminal geometry the proper native split follows from the
existing forced-separation theorem on this same result. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "q" => (n+1)
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "J" => Fin q
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

omit [Fintype K] in
/-- The selected packet was actually returned by the one factor-free
call on the exact observed result, not a separately supplied witness. -/
theorem runPreparedMergedOuterS2_unpack (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runPreparedMergedOuterS2 D hq hF basis m A b f last = some (out,g,some (s,a))) :
    runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g) ∧
      runFactorFreeRetainedCorrection d D.zeta f (issuedOuterS2Levels out m last) (m+1) =
        some (s,a) := by
  unfold runPreparedMergedOuterS2 at hout
  obtain ⟨⟨out',g'⟩,hOuter,hStep⟩ := Option.map_eq_some_iff.mp hout
  obtain ⟨r,h⟩ := Prod.mk.inj hStep
  obtain ⟨u,hP⟩ := Prod.mk.inj h
  subst out' g'
  exact ⟨hOuter,hP⟩

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

/-- Actual outer continuation. Preserve outer failure, selected-correction
failure, and the original early/regular scalar-native tag. There is only
the one call to the existing factor-free search inside the issued route. -/
def runPreparedMergedOuterQuotientNative (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    Option (PreparedOuterFiniteRows F q × Lˣ × Option
      (ℕ × AffineSupportFractionPacket K q × Option (PreparedPrimeFieldReply K p q))) :=
  (runPreparedMergedOuterS2 D hq hF basis m A b f last).map fun (out,g,res) =>
    (out,g,res.map fun (s,a) => (s,a,consumeFactorFreeQuotientNative p h (Fintype.card K)
      D.zeta hmF port R (issuedOuterS2Levels out m last s) a))

omit [CharP K p] in
theorem runPreparedMergedOuterQuotientNative_read (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runPreparedMergedOuterS2 D hq hF basis m A b f last = some (out,g,some (s,a))) :
    runPreparedMergedOuterQuotientNative D hq hF p h basis m A b f last hmF port R =
      some (out,g,some (s,a,consumeFactorFreeQuotientNative p h (Fintype.card K)
        D.zeta hmF port R (issuedOuterS2Levels out m last s) a)) := by
  simp only [runPreparedMergedOuterQuotientNative,hout,Option.map_some]

section Terminal
variable [Fact (Nat.Prime (n+1))]

local notation "m" => ((q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "cap" => (1+m)
local notation "Wt" => (terminalInfinityDivisor (F := F) F.natDegree : V)
local notation "last" => Vector.get (RetainedTerminalSheetPacket.sheets (buildRetainedTerminalSheetPacket q F.natDegree))

set_option maxHeartbeats 1500000 in
/-- On the authentic degree-zero canonical terminal route, consume the
actual packet and obtain a proper native factor without assuming a
mixed mask, or running the old search again. The old theorem supplies
forced separation by proof correspondence at the same returned pair. -/
theorem runPreparedMergedOuterQuotientNative_terminal
    (hmap : HF = F) (hm : h.Monic) (hmF : F.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (basis : PreparedOuterBases D) (A : V) (b : PreparedMergeBasis A)
    (f : Fin v → K)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runPreparedMergedOuterS2 D hq (show Squarefree F from hmap ▸ (hsep.map (f := φ)).squarefree)
      basis m A b f last = some (out,g,some (s,a)))
    (hDegree : splitCoverDivisorDegree (out.rows.Div m) = 0)
    (seen : IssuedOuterS2Selected D f out m last s a) :
    let run := runPreparedMergedOuterQuotientNative D hq
      (show Squarefree F from hmap ▸ (hsep.map (f := φ)).squarefree) p h basis m A b f last hmF port R
    let scalar := consumeFactorFreeQuotientScalar (Fintype.card K) D.zeta hmF port
      (issuedOuterS2Levels out m last s) a
    (∃ gn c : (ZMod p)[X], scalar = some (.inl (gn.map φ,c.map φ)) ∧
      run = some (out,g,some (s,a,some (.inl (gn,c)))) ∧ ProperSplit h gn c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra F) (j : Fin q) (gn : (ZMod p)[X]),
      scalar = some (.inr (γ,M)) ∧ selectPreparedMaskGcd F hmF M = some (j,gn.map φ) ∧
      (h /ₘ gn).map φ = F /ₘ (gn.map φ) ∧
      run = some (out,g,some (s,a,some (.inr (γ,j,gn,h /ₘ gn)))) ∧ ProperSplit h gn (h /ₘ gn)) := by
  subst F
  dsimp only
  let hsq := (hsep.map (f := φ)).squarefree
  let mH := ((q-1)*Nat.factorization (Polynomial.natDegree HF) q)
  let capH := 1+mH
  let sheets := Vector.get (RetainedTerminalSheetPacket.sheets (buildRetainedTerminalSheetPacket q (Polynomial.natDegree HF)))
  let levels := issuedOuterS2Levels out mH sheets
  have hc : mH+1 = capH := Nat.add_comm _ _
  have hm' : capH-1 = mH := by dsimp [capH]; omega
  have hw : (infinityDivisorOfSheets (F := HF) sheets) = terminalInfinityDivisor (Polynomial.natDegree HF) :=
    retainedTerminalPacket_divisor _ Fact.out
  obtain ⟨hOuter,hS2⟩ := runPreparedMergedOuterS2_unpack D hq hsq basis mH A b f sheets hout
  have hs2 : runFactorFreeRetainedCorrection d D.zeta f levels capH = some (s,a) := hc ▸ hS2
  have hchain := (issuedOuterS2_signedChain D hq hsq basis mH A b hOuter).2
  have hwitness : RetainedCorrectionWitness D capH out.rows.Div
      (terminalInfinityDivisor (Polynomial.natDegree HF)) s a := by
    rw [← hc,← hw]
    obtain ⟨u,hu,hdiv,_⟩ := seen.original
    exact ⟨seen.legal,⟨u,hu,hdiv⟩,seen.maximal⟩
  have old := callFactorFreeQuotientNative_terminal_proper p h D (splitInfinity_primitive D) (Fintype.card K)
    rfl hq hm hs hsep hne f levels port R out.rows.Div out.rows.reduce
    (fun t ht => hchain t (hc.symm ▸ ht)) (hm'.symm ▸ hDegree) hs2 hwitness
    (by
      change RetainedFactorFreeLevel.Authentic D (splitInfinity_primitive D) hq hsq
        (levels s) (out.rows.Div s)
        (preparedS2Target D (retainedPrincipalTarget D capH out.rows.Div (terminalInfinityDivisor (Polynomial.natDegree HF)))
          (fun _ => factorFreePacketUnit (F := HF) (markedLevelOne (K := K)))
          (fun _ => factorFreePacketUnit (F := HF) (markedLevelOne (K := K))) s)
      rw [← hc,← hw]
      exact issuedOuterS2Levels_auth D hq hsq basis mH A b hOuter sheets s seen.legal)
  dsimp only at old
  rw [consumeFactorFreeQuotientScalar_eq_reference (Fintype.card K) d D.zeta f levels capH
      (hm.map φ) port hs2,
    consumeFactorFreeQuotientNative_eq_reference p h (Fintype.card K) d D.zeta f levels capH
      hm port R hs2] at old
  have hn := runPreparedMergedOuterQuotientNative_read D hq hsq p h basis mH A b f sheets hmF port R hout
  rcases old with ⟨gn,c,hS,hN,hPro⟩ | ⟨γ,M,j,gn,hS,hJ,hC,hN,hPro⟩
  · have hh := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hN)).2).2
    exact .inl ⟨gn,c,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2,
      hn.trans (congrArg (fun r => some (out,g,some (s,a,r))) hh),hPro⟩
  · have hh := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hN)).2).2
    exact .inr ⟨γ,M,j,gn,(Prod.mk.inj (Prod.mk.inj (Option.some.inj hS)).2).2,hJ,hC,
      hn.trans (congrArg (fun r => some (out,g,some (s,a,r))) hh),hPro⟩

section Resultant

variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
local notation "Rts" => F.roots.toFinset

set_option maxHeartbeats 1500000 in
/-- The actual acquired regular resultant path ends in a proper native
split on its original chart, with the same issued outer and selected
S2 records. Upstream mixed rank/homogenizer routes are not part of this
regular theorem; the S2 early tag itself is preserved. -/
theorem postFirstNorm_resultant_issued_native
    (hmap : HF = F) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (hsF : F.Separable) (ho : Odd q) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp) (hcap : 2 ≤ cap)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hsF tp U))
    (start : Rts → V) (first : Rts → Lˣ)
    (hstart : ∀ i, PostFirstUniform (start i))
    (hfirst : ∀ i : Rts, firstRamificationLift hsF i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + coverPrincipalFinsupp D (first i))
    (reached : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hsF hq tp Fact.out i (prepare i) (start i) (cap-2) =
      some (reached i))
    (outerBasis : PreparedOuterBases D) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    let W := postFirstNorm_terminalFamily D hsF reached
    let hU := postFirstNorm_terminalFamily_uniform D hsF hq tp Fact.out ho hsp hprod hinj hcap
      prepare start hstart reached hRun
    let b := terminalResultantMergeBasis D ρ hq hsF.squarefree
      Subtype.val Subtype.val_injective W
      (postFirstNorm_rootFactorization D hsF hsp) (fun i => (hU i).choose_spec.2.2.1)
    ∃ (out : PreparedOuterFiniteRows F q) (g : Lˣ) (s : ℕ) (a : AffineSupportFractionPacket K q)
      (reply : PreparedPrimeFieldReply K p q),
      runPreparedMergedOuterQuotientNative D hq hsF.squarefree p h outerBasis m
        (∑ i, W i) b f last D.monic port R = some (out,g,some (s,a,some reply)) ∧
      IssuedOuterS2Selected D f out m last s a ∧
      match reply with
      | .inl (gn,c) => ProperSplit h gn c
      | .inr (_,_,gn,c) => ProperSplit h gn c := by
  dsimp only
  let W := postFirstNorm_terminalFamily D hsF reached
  have hU := postFirstNorm_terminalFamily_uniform D hsF hq tp Fact.out ho hsp hprod hinj hcap
    prepare start hstart reached hRun
  let b := terminalResultantMergeBasis D ρ hq hsF.squarefree
    Subtype.val Subtype.val_injective W
    (postFirstNorm_rootFactorization D hsF hsp) (fun i => (hU i).choose_spec.2.2.1)
  obtain ⟨out,g,hOuter,hDeg,hInit,s,a,hS2,hSel⟩ :=
    postFirstNorm_resultant_issued_last D hq hsF tp ho hsp hprod hinj hcap
      prepare start first hstart hfirst reached hRun outerBasis f hf
  have H := runPreparedMergedOuterQuotientNative_terminal D hq p h hmap hm D.monic
    hs hsep hne outerBasis (∑ i, W i) b f port R hS2 hDeg hSel
  rcases H with ⟨gn,c,_,hN,hPro⟩ | ⟨γ,M,j,gn,_,_,_,hN,hPro⟩
  · exact ⟨out,g,s,a,.inl (gn,c),hN,hSel,hPro⟩
  · exact ⟨out,g,s,a,.inr (γ,j,gn,h /ₘ gn),hN,hSel,hPro⟩

end Resultant

end Terminal
end
end PrimeFieldFactorization.RiemannRoch
