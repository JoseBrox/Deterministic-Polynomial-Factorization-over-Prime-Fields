module

public import FactorizationAlgebra.RetainedTaggedNativeTrace

/-! The acquired-input tagged odd native driver. Each observed marked
tower reaches exactly one output: the unchanged native early rank or
homogenizer tag, or the actual regular trace's resultant and S2/native
continuation. No independent componentwise reference tower is called. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [Fact (Nat.Prime (n+1))]
local notation "q" => (n+1)
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "Rts" => F.roots.toFinset
local notation "Trace" => NativeMarkedTowerTrace Rts V Lˣ
local notation "m" => ((q-1)*Nat.factorization F.natDegree q)
local notation "cap" => (1+m)
local notation "depth" => (cap-2)
local notation "last" => Vector.get (RetainedTerminalSheetPacket.sheets (buildRetainedTerminalSheetPacket q F.natDegree))
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

variable (D : SplitKummerInfinityData F (n+1) d) (hq : ((n+1 : ℕ) : K) ≠ 0) (hsep : F.Separable)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- Only one marked tower is inspected. A mixed guard immediately
returns the original native tag. A regular trace is its own authenticated
input to the actual terminal continuation, not a basis/output proposal. -/
def runTaggedMarkedNative
    (hn : F ≠ 1) (ho : Odd q) (hs : F.Splits)
    (hprod : F = ∏ i, (X-C (tp i))) (hinj : Function.Injective tp) (i₀ : Rts)
    (hm : h.Monic) (hsN : h.Splits) (hmap : HF = F)
    (prepare : NativeMarkedPrepare D hsep tp hp) (start : Rts → V)
    (hStart : ∀ i, PostFirstUniform (start i)) (basis : PreparedOuterBases D)
    (f : Fin v → K) (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ TaggedMarkedNativeRegular F n p) :=
  let seen := runPostFirstMarkedNativeTower p D hsep hq tp hp R prepare start depth
  finishMarkedNativeTower seen fun tr hRun =>
    let hTrace := runPostFirstMarkedNativeTower_exact p D hsep hq tp hp R prepare start
      hn ho hs hprod hinj i₀ h hm hsN hmap hStart depth (.inr tr) hRun
    runMarkedTraceNative D hq hsep p h hs tr (hTrace.2.1 depth le_rfl) basis f port R

set_option maxHeartbeats 1500000 in
/-- The first genuinely mixed rank/homogenizer tag is returned unchanged
with the same observable guard and complementary labels on the original
roots. Otherwise the actual trace supplies the signed S2 chain and its
native result, without an untagged rerun or externally asserted mixing. -/
theorem runTaggedMarkedNative_exact
    (hn : F ≠ 1) (ho : Odd q) (hs : F.Splits)
    (hprod : F = ∏ i, (X-C (tp i))) (hinj : Function.Injective tp) (i₀ : Rts)
    (hm : h.Monic) (hsN : h.Splits) (hsepN : h.Separable) (hne : h ≠ 1) (hmap : HF = F)
    (prepare : NativeMarkedPrepare D hsep tp hp) (start : Rts → V) (first : Rts → Lˣ)
    (hStart : ∀ i, PostFirstUniform (start i)) (basis : PreparedOuterBases D)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (hcap : 2 ≤ cap)
    (hfirst : ∀ i : Rts, firstRamificationLift hsep i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    {seen : (ℕ × NativeMarkedTowerEarly K p) ⊕ Trace}
    (hSeen : runPostFirstMarkedNativeTower p D hsep hq tp hp R prepare start depth = some seen) :
    let run := runTaggedMarkedNative p h D hq hsep tp hp hn ho hs hprod hinj i₀ hm hsN hmap
      prepare start hStart basis f port R
    match seen with
    | .inl e =>
      run = some (.inl e) ∧ e.1 < depth ∧ NativeMarkedEarlyValid p h e.2 ∧
        ∃ tr : Trace, runPostFirstMarkedNativeTower p D hsep hq tp hp R prepare start e.1 =
            some (.inr tr) ∧
          ∃ fr, prepare e.1 (tr.level e.1) = some fr ∧
            runPostFirstMarkedNativeStage p D hsep hq tp hp R (tr.level e.1) fr = some (.inl e.2)
    | .inr tr =>
      ∃ out, run = some (.inr out) ∧ out.trace = tr ∧ markedNativeReplyProper p h out.reply ∧
        markedNativeReplyOnChart D p port out ∧ IssuedOuterS2Selected D f out.outer m last out.index out.packet := by
  dsimp only
  have E := runPostFirstMarkedNativeTower_exact p D hsep hq tp hp R prepare start
    hn ho hs hprod hinj i₀ h hm hsN hmap hStart depth seen hSeen
  cases seen with
  | inl e =>
    obtain ⟨k,e⟩ := e
    dsimp only at E ⊢
    refine ⟨?_,E⟩
    unfold runTaggedMarkedNative
    exact finishMarkedNativeTower_early _ _ hSeen
  | inr tr =>
    dsimp only at E ⊢
    have hEdge (k : ℕ) (hk : k < depth) (i : Rts) :
        tr.level k i = lam (tr.level (k+1) i) + divisor (tr.correction k i) := by
      obtain ⟨_,_,hi⟩ := E.2.2 k hk
      exact (hi i).2.2
    obtain ⟨out,hOut,hTrace,hProper,hBound,hSelected⟩ := runMarkedTraceNative_exact D hq hsep p h
      hmap hm hsN hsepN hne hs hcap start first tr E.1 hfirst hEdge (E.2.1 depth le_rfl)
      basis f hf port R
    refine ⟨out,?_,hTrace,hProper,hBound,hSelected⟩
    unfold runTaggedMarkedNative
    rw [finishMarkedNativeTower_regular _ _ hSeen]
    rw [hOut]
    rfl

end
end PrimeFieldFactorization.RiemannRoch
