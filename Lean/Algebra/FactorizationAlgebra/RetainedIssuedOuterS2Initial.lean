module

public import FactorizationAlgebra.RetainedIssuedOuterS2
public import FactorizationAlgebra.RetainedPostFirstNormAggregate

/-! The canonical depth and materialized terminal sheets. On the exact
issued aggregate and signed reduced chain, transport the old geometric
initial witness into the unchanged factor-free search. The proof does
not substitute its witness for the selected numerator. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [Fact (Nat.Prime (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "q" => (n+1)
local notation "m" => ((q-1)*Nat.factorization F.natDegree q)
local notation "cap" => (1+m)
local notation "last" => Vector.get (RetainedTerminalSheetPacket.sheets (buildRetainedTerminalSheetPacket q F.natDegree))
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hsep : F.Separable)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

set_option maxHeartbeats 1300000 in
/-- The issued terminal merge and every actual outer reduction supply
the signed identities for the original lifted proof. With the canonical
terminal sheets, level zero of the genuine factor-free test succeeds,
and the actual caller returns its own maximal selected correction.
No separately proposed corrected S2 basis/order rows or numerical C/B
are needed. The represented higher lifts and corrected input bases for
the outer merges remain explicit hypotheses. -/
theorem runPreparedMergedOuterS2_lifted (hs : F.Splits)
    (higher : F.roots.toFinset → ℕ → V)
    (liftReduce : F.roots.toFinset → ℕ → Lˣ)
    (hlift : ∀ i t, t+1 < cap →
      markedLiftLevels D hsep higher i t =
        lam (markedLiftLevels D hsep higher i (t+1)) + divisor (liftReduce i t))
    (basis : PreparedOuterBases D) (A : V) (b : PreparedMergeBasis A)
    (hA : A = ∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i m)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) :
    ∃ (out : PreparedOuterFiniteRows F q) (g : Lˣ),
      runPreparedMergedOuterFinite D hq hsep.squarefree basis m A b = some (out,g) ∧
      (let a₀ := issuedOuterS2Levels out m last 0
       ∃ x₀, solveRetainedFactorFree d D.zeta a₀.affine f a₀.req = some x₀) ∧
      ∃ s a, runPreparedMergedOuterS2 D hq hsep.squarefree basis m A b f last =
          some (out,g,some (s,a)) ∧ IssuedOuterS2Selected D f out m last s a := by
  obtain ⟨out,g,hOut,_,_⟩ :=
    runPreparedMergedOuterFinite_exact D hq hsep.squarefree basis m A b
  obtain ⟨hTerminal,hChain⟩ := issuedOuterS2_signedChain D hq hsep.squarefree basis m A b hOut
  have hc : m+1 = cap := Nat.add_comm _ _
  have hmt : cap-1 = m := by omega
  have hW : (infinityDivisorOfSheets (F := F) last) = terminalInfinityDivisor F.natDegree :=
    retainedTerminalPacket_divisor F.natDegree Fact.out
  have hDeg : splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) last) = 0 := by
    rw [hW,terminalInfinityDivisor_degree_zero]
  have h0 : ∃ u : Lˣ, divisor u = retainedPrincipalTarget D (m+1) out.rows.Div
      (infinityDivisorOfSheets last) 0 := by
    rw [hc,hW]
    have hChain' : ∀ t, t+1 < cap → out.rows.Div t =
        lam (out.rows.Div (t+1)) + divisor (out.rows.reduce t) := by
      simpa only [hc] using hChain
    have hm : out.rows.Div (cap-1) =
        (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i (cap-1)) + divisor g := by
      rw [hmt,← hA]
      exact hTerminal
    exact ⟨_,liftedInitialPrincipalWitness D hsep hs higher liftReduce hlift
      out.rows.Div out.rows.reduce hChain' g hm⟩
  have hLegal : 0 < m+1 := Nat.succ_pos _
  let a₀ := issuedOuterS2Levels out m last 0
  have hFirst : solveRetainedFactorFree d D.zeta a₀.affine f a₀.req ≠ none := fun h =>
    (issuedOuterS2_local_none_iff D hq hsep.squarefree basis m A b hOut f hf last hDeg 0
      hLegal).mp h h0
  obtain ⟨s,a,hs,hw,_⟩ := runPreparedMergedOuterS2_hit D hq hsep.squarefree
    basis m A b hOut f hf last hDeg 0 hLegal h0
  exact ⟨out,g,hOut,Option.ne_none_iff_exists'.mp hFirst,s,a,hs,hw⟩

section Resultant

variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
local notation "Rts" => F.roots.toFinset

set_option maxHeartbeats 1300000 in
/-- The actual regular resultant route no longer switches to a separate
prepared S2 test with supplied row bases. Read the terminal aggregate
and its corrected basis from the exact reached towers, then run one
observed outer merge chain and the original factor-free caller. The
first edge and the regular tower preparation retain their original
authentication inputs. -/
theorem postFirstNorm_resultant_issued_last
    (ho : Odd q) (hs : F.Splits) (hprod : F = ∏ t, (X-C (tp t)))
    (hinj : Function.Injective tp) (hcap : 2 ≤ cap)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hsep tp U))
    (start : Rts → V) (first : Rts → Lˣ)
    (hstart : ∀ i, PostFirstUniform (start i))
    (hfirst : ∀ i : Rts, firstRamificationLift hsep i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (start i) + divisor (first i))
    (reached : Rts → PostFirstNormTraceRows F n)
    (hRun : ∀ i, runPostFirstNormTower D hsep hq tp Fact.out i (prepare i) (start i) (cap-2) =
      some (reached i))
    (outerBasis : PreparedOuterBases D) (f : Fin v → K) (hf : denseCertificatePolynomial f = F) :
    let W := postFirstNorm_terminalFamily D hsep reached
    let hU := postFirstNorm_terminalFamily_uniform D hsep hq tp Fact.out ho hs hprod hinj hcap
      prepare start hstart reached hRun
    let b := terminalResultantMergeBasis D (splitInfinity_primitive D) hq hsep.squarefree
      Subtype.val Subtype.val_injective W
      (postFirstNorm_rootFactorization D hsep hs) (fun i => (hU i).choose_spec.2.2.1)
    ∃ (out : PreparedOuterFiniteRows F q) (g : Lˣ),
      runPreparedMergedOuterFinite D hq hsep.squarefree outerBasis m (∑ i, W i) b = some (out,g) ∧
      splitCoverDivisorDegree (out.rows.Div m) = 0 ∧
      (let a₀ := issuedOuterS2Levels out m last 0
       ∃ x₀, solveRetainedFactorFree d D.zeta a₀.affine f a₀.req = some x₀) ∧
      ∃ s a, runPreparedMergedOuterS2 D hq hsep.squarefree outerBasis m (∑ i, W i) b f last =
          some (out,g,some (s,a)) ∧ IssuedOuterS2Selected D f out m last s a := by
  dsimp only
  let W := postFirstNorm_terminalFamily D hsep reached
  have hU := postFirstNorm_terminalFamily_uniform D hsep hq tp Fact.out ho hs hprod hinj hcap
    prepare start hstart reached hRun
  let b := terminalResultantMergeBasis D (splitInfinity_primitive D) hq hsep.squarefree
    Subtype.val Subtype.val_injective W
    (postFirstNorm_rootFactorization D hsep hs) (fun i => (hU i).choose_spec.2.2.1)
  have H := postFirstNorm_signed_inputs D hsep hq tp Fact.out ho hs hprod hinj cap
    prepare start first hstart hfirst reached hRun
  have hW : (∑ i, W i) = ∑ i : Rts, markedLiftLevels D hsep
      (fun j t => (reached j).level t) i m := by
    apply Finset.sum_congr rfl
    intro i _
    change markedLiftLevels D hsep (fun j t => (reached j).level t) i (cap-1) = _
    rw [show cap-1 = m by omega]
  obtain ⟨out,g,hOut,h0,hs2⟩ := runPreparedMergedOuterS2_lifted D hq hsep hs
    (fun j t => (reached j).level t) (postFirstNormCorrections first reached) H.1
    outerBasis (∑ i, W i) b hW f hf
  have hd := (issuedOuterS2_signedChain D hq hsep.squarefree outerBasis m
    (∑ i, W i) b hOut).1
  refine ⟨out,g,hOut,?_,h0,hs2⟩
  rw [hd,map_add,splitCoverDegree_principal,add_zero,map_sum]
  exact Finset.sum_eq_zero fun i _ => (hU i).choose_spec.2.1

end Resultant

end
end PrimeFieldFactorization.RiemannRoch
