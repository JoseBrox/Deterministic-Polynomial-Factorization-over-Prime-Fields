module

public import FactorizationAlgebra.RetainedMarkedNativeTowerTrace
public import FactorizationAlgebra.RetainedIssuedOuterNative

/-! Terminal preparation from the literal native-marked tower trace.
The only entry to the regular terminal stage is the returned trace;
the reference untagged componentwise tower is not run here. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

/-- A dependent continuation of a *single* observed tower result. Its
early branch copies the complete tag and does not invoke the regular
receiver; the latter receives the exact trace and readback equation. -/
def finishMarkedNativeTower {K I V L A : Type} [Semiring K] {p : ℕ} [Fact (Nat.Prime p)]
    (seen : Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace I V L))
    (regular : (tr : NativeMarkedTowerTrace I V L) → seen = some (.inr tr) → Option A) :
    Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ A) :=
  seen.pbind fun
    | .inl e, _ => some (.inl e)
    | .inr tr, h => (regular tr h).map Sum.inr

theorem finishMarkedNativeTower_early {K I V L A : Type} [Semiring K]
    {p : ℕ} [Fact (Nat.Prime p)]
    (seen : Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace I V L))
    (regular : (tr : NativeMarkedTowerTrace I V L) → seen = some (.inr tr) → Option A)
    {e : ℕ × NativeMarkedTowerEarly K p} (h : seen = some (.inl e)) :
    finishMarkedNativeTower seen regular = some (.inl e) := by
  unfold finishMarkedNativeTower
  rw [Option.pbind_some' h]

theorem finishMarkedNativeTower_regular {K I V L A : Type} [Semiring K]
    {p : ℕ} [Fact (Nat.Prime p)]
    (seen : Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace I V L))
    (regular : (tr : NativeMarkedTowerTrace I V L) → seen = some (.inr tr) → Option A)
    {tr : NativeMarkedTowerTrace I V L} (h : seen = some (.inr tr)) :
    finishMarkedNativeTower seen regular = (regular tr h).map Sum.inr := by
  unfold finishMarkedNativeTower
  rw [Option.pbind_some' h]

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
variable (D : SplitKummerInfinityData F (n+1) d) (hq : ((n+1 : ℕ) : K) ≠ 0) (hsep : F.Separable)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- The first signed edge uses the original first unit. The subsequent
edges read the exact correction at the preceding trace index. -/
def taggedMarkedCorrections (first : Rts → Lˣ) (tr : Trace) (i : Rts) : ℕ → Lˣ
  | 0 => first i
  | k+1 => tr.correction k i

omit [Fintype K] [Fact (Nat.Prime (n+1))] in
/-- Translate the literal tower positions to the original lifted indices.
This theorem needs only actual edge readout, not another solver run. -/
theorem taggedMarkedTrace_signed (start : Rts → V) (first : Rts → Lˣ)
    (tr : Trace) (hstart : tr.level 0 = start)
    (hfirst : ∀ i : Rts, firstRamificationLift hsep i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (hEdge : ∀ k < depth, ∀ i, tr.level k i =
      lam (tr.level (k+1) i) + divisor (tr.correction k i)) :
    ∀ i t, t+1 < cap →
      markedLiftLevels D hsep (fun j k => tr.level k j) i t =
        lam (markedLiftLevels D hsep (fun j k => tr.level k j) i (t+1)) +
          divisor (taggedMarkedCorrections first tr i t) := by
  intro i t ht
  cases t with
  | zero => simpa [markedLiftLevels,taggedMarkedCorrections,hstart] using hfirst i
  | succ k =>
    have hk : k < depth := by omega
    exact hEdge k hk i

/-- The original marks and the actual final divisors of this exact
regular trace determine the corrected basis for its single aggregate. -/
def markedTraceTerminalBasis (hs : F.Splits) (tr : Trace)
    (hU : ∀ i, PostFirstUniform (tr.level depth i)) :
    PreparedMergeBasis (∑ i : Rts, tr.level depth i) :=
  terminalResultantMergeBasis D ρ hq hsep.squarefree Subtype.val Subtype.val_injective
    (tr.level depth) (postFirstNorm_rootFactorization D hsep hs)
    (fun i => (hU i).choose_spec.2.2.1)

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

/-- All records kept on the regular terminal route. The trace and
selection stay available for the exact descent certificate. -/
structure TaggedMarkedNativeRegular (F : K[X]) (n p : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [Fact (Nat.Prime p)] where
  trace : NativeMarkedTowerTrace F.roots.toFinset (SplitCoverDivisor F (n+1))
    (CoverFunctionField F (n+1))ˣ
  outer : PreparedOuterFiniteRows F (n+1)
  merge : (CoverFunctionField F (n+1))ˣ
  index : ℕ
  packet : AffineSupportFractionPacket K (n+1)
  reply : PreparedPrimeFieldReply K p (n+1)

/-- Interpret either preserved S2 terminal tag as a native proper pair. -/
def markedNativeReplyProper (reply : PreparedPrimeFieldReply K p q) : Prop :=
  match reply with
  | .inl (g,c) => ProperSplit h g c
  | .inr (_,_,g,c) => ProperSplit h g c

/-- The selected original-chart scalar result is tied to the returned
native tag. For a regular tag it supplies the same first passing
mask gcd, its label and the exact complementary quotient. -/
def markedNativeReplyOnChart (port : RetainedScalarRootPort K q)
    (out : TaggedMarkedNativeRegular F n p) : Prop :=
  let scalar := consumeFactorFreeQuotientScalar (Fintype.card K) D.zeta D.monic port
    (issuedOuterS2Levels out.outer m last out.index) out.packet
  match out.reply with
  | .inl (g,c) => scalar = some (.inl (g.map φ,c.map φ))
  | .inr (γ,j,g,c) => ∃ M : Fin q → MarkAlgebra F,
      scalar = some (.inr (γ,M)) ∧ selectPreparedMaskGcd F D.monic M = some (j,g.map φ) ∧
        c.map φ = F /ₘ (g.map φ)

/-- One resultant, one issued outer run and one selected S2/native
continuation. No reference tower or alternative packet is an input. -/
def runMarkedTraceNative (hs : F.Splits) (tr : Trace)
    (hU : ∀ i, PostFirstUniform (tr.level depth i)) (basis : PreparedOuterBases D)
    (f : Fin v → K) (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    Option (TaggedMarkedNativeRegular F n p) := do
  let (out,g,r) ← runPreparedMergedOuterQuotientNative D hq hsep.squarefree p h
    basis m (∑ i : Rts, tr.level depth i) (markedTraceTerminalBasis D hq hsep hs tr hU)
    f last D.monic port R
  let (s,a,r) ← r
  let rr ← r
  pure ⟨tr,out,g,s,a,rr⟩

set_option maxHeartbeats 1500000 in
/-- Proper native factor from the actual regular trace, certified by
its original first edge, signed reached edges and terminal uniformity.
The direct earlier proved S2/native solver now accepts these exact
observed divisors without requiring a second reference observation. -/
theorem runMarkedTraceNative_exact
    (hmap : HF = F) (hm : h.Monic) (hsN : h.Splits) (hsepN : h.Separable) (hne : h ≠ 1)
    (hs : F.Splits) (hcap : 2 ≤ cap) (start : Rts → V) (first : Rts → Lˣ)
    (tr : Trace) (hstart : tr.level 0 = start)
    (hfirst : ∀ i : Rts, firstRamificationLift hsep i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (hEdge : ∀ k < depth, ∀ i, tr.level k i =
      lam (tr.level (k+1) i) + divisor (tr.correction k i))
    (hU : ∀ i, PostFirstUniform (tr.level depth i)) (basis : PreparedOuterBases D)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    ∃ out, runMarkedTraceNative D hq hsep p h hs tr hU basis f port R = some out ∧
      out.trace = tr ∧ markedNativeReplyProper p h out.reply ∧ markedNativeReplyOnChart D p port out ∧
      IssuedOuterS2Selected D f out.outer m last out.index out.packet := by
  let A := ∑ i : Rts, tr.level depth i
  let b := markedTraceTerminalBasis D hq hsep hs tr hU
  have hEdge' := taggedMarkedTrace_signed D hsep start first tr hstart hfirst hEdge
  have hA : A = ∑ i : Rts, markedLiftLevels D hsep (fun j k => tr.level k j) i m := by
    apply Finset.sum_congr rfl
    intro i _
    have hd : m = depth+1 := by omega
    exact (congrArg (markedLiftLevels D hsep (fun j k => tr.level k j) i) hd).symm
  obtain ⟨out,g,hOuter,hInit,s,a,hS2,hSel⟩ :=
    runPreparedMergedOuterS2_lifted D hq hsep hs _ _ hEdge' basis A b hA f hf
  have hDeg : splitCoverDivisorDegree (out.rows.Div m) = 0 := by
    rw [(issuedOuterS2_signedChain D hq hsep.squarefree basis m A b hOuter).1,
      map_add,splitCoverDegree_principal,add_zero]
    change splitCoverDivisorDegree (∑ i : Rts, tr.level depth i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (hU i).choose_spec.2.1
  have H := runPreparedMergedOuterQuotientNative_terminal D hq p h hmap hm D.monic
    hsN hsepN hne basis A b f port R hS2 hDeg hSel
  rcases H with ⟨gn,c,hS,hN,hPro⟩ | ⟨γ,M,j,gn,hS,hJ,hC,hN,hPro⟩
  · refine ⟨⟨tr,out,g,s,a,.inl (gn,c)⟩,?_,rfl,hPro,hS,hSel⟩
    rw [runMarkedTraceNative,hN]
    rfl
  · refine ⟨⟨tr,out,g,s,a,.inr (γ,j,gn,h /ₘ gn)⟩,?_,rfl,hPro,⟨M,hS,hJ,hC⟩,hSel⟩
    rw [runMarkedTraceNative,hN]
    rfl

end
end PrimeFieldFactorization.RiemannRoch
