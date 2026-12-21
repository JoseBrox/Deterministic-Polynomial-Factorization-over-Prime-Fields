module

public import FactorizationAlgebra.RetainedIssuedOuterNative
public import FactorizationAlgebra.RetainedIssuedOuterS2F7

/-! The two actually issued F7 outer/S2 levels pass their selected index
1 and packet to the same original-chart consumer. The fixture is
kernel-only: it proves an accepted scalar trace, exact native mask
reading, and native factor correctness whenever this fixture's regular
first-passing selector returns. Properness without a mixedness input is
proved separately for the canonical terminal geometry. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.IssuedOuterNativeF7
open FirstMarkPositiveF7 IssuedMergeIdealF7 IssuedOuterF7 IssuedOuterS2F7
noncomputable section

local instance issuedNativeF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedNativeF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedNativeF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedNativeF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "φ" => (algebraMap k k)

def issuedNativeF7Read : PrimeFieldScalarReader (K := k) 7 := ⟨id,by simp⟩

private theorem issuedNativeF7_ne : F ≠ 1 := fun e => by
  have H := hd
  rw [e] at H
  simp at H

set_option maxHeartbeats 2000000 in
theorem actual_issued_original_chart_consumed :
    ∃ b : PreparedMergeBasis signedInput,
      (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X ∧
      ∃ (out : PreparedOuterFiniteRows F (2+1)) (g : Lfˣ) (a : AffineSupportFractionPacket k (2+1)),
        runPreparedMergedOuterS2 D h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b
          issuedS2F7Input issuedS2F7Last = some (out,g,some (1,a)) ∧
        let lev := issuedOuterS2Levels out 1 issuedS2F7Last 1
        let scalar := consumeFactorFreeQuotientScalar 7 D.zeta hm port lev a
        let native := runPreparedMergedOuterQuotientNative D h3 hsep.squarefree 7 F
          issuedOuterF7LowerBasis 1 signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read
        (∃ gn c : k[X], scalar = some (.inl (gn.map φ,c.map φ)) ∧
          native = some (out,g,some (1,a,some (.inl (gn,c)))) ∧ ProperSplit F gn c) ∨
        (∃ (γ : k) (M : Fin (2+1) → MarkAlgebra F),
          scalar = some (.inr (γ,M)) ∧
          (∀ j, let a₀ := readPrimeFieldPolynomial 7 issuedNativeF7Read (AdjoinRoot.modByMonicHom hm (M j))
            a₀.map φ = AdjoinRoot.modByMonicHom hm (M j) ∧
            ∀ x (_hx : F.IsRoot x) (hh : F.IsRoot (φ x)),
              φ (a₀.eval x) = markSpecialization F (φ x) hh (M j)) ∧
          (∀ j G, selectPreparedMaskGcd F hm M = some (j,G) →
            ∃ gn : k[X], gn.map φ = G ∧
              native = some (out,g,some (1,a,some (.inr (γ,j,gn,F /ₘ gn)))) ∧ ProperSplit F gn (F /ₘ gn))) := by
  obtain ⟨b,hdet,out,g,hOuter,_,a,hRun,_⟩ := actual_issued_two_level_last
  have hSel := (runPreparedMergedOuterS2_unpack D h3 hsep.squarefree issuedOuterF7LowerBasis
    1 signedInput b issuedS2F7Input issuedS2F7Last hRun).2
  have hChain := (issuedOuterS2_signedChain D h3 hsep.squarefree issuedOuterF7LowerBasis
    1 signedInput b hOuter).2
  let W := (infinityDivisorOfSheets issuedS2F7Last : V)
  have hW : splitCoverDivisorDegree W = 0 := by
    change splitCoverDivisorDegree (infinityDivisorOfSheets issuedS2F7Last : V) = 0
    rw [issuedS2F7Last_signed,splitCoverDegree_lambda]
  have hmap : F.map φ = F := by simp
  have H := consumeFactorFreeQuotientNative_selected_labels 7 F D fixturePrimitive hmap 7
    (ZMod.card 7).symm h3 hm hm hsplit hsep issuedNativeF7_ne issuedS2F7Input issuedS2F7Input_value
    (issuedOuterS2Levels out 1 issuedS2F7Last) 2 port issuedNativeF7Read
    out.rows.Div W (fun p => infinityDivisorOfSheets_affine issuedS2F7Last p) hW out.rows.reduce
    hChain (issuedOuterS2Levels_auth D h3 hsep.squarefree issuedOuterF7LowerBasis
      1 signedInput b hOuter issuedS2F7Last) hSel
  have Hout := runPreparedMergedOuterQuotientNative_read D h3 hsep.squarefree 7 F
    issuedOuterF7LowerBasis 1 signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read hRun
  rw [ZMod.card 7] at Hout
  refine ⟨b,hdet,out,g,a,hRun,?_⟩
  rcases H with ⟨gn,c,hS,hN,hPro⟩ | ⟨γ,M,hS,hLabels,hGcd⟩
  · exact .inl ⟨gn,c,hS,Hout.trans (congrArg (fun r => some (out,g,some (1,a,r))) hN),hPro⟩
  · refine .inr ⟨γ,M,hS,hLabels,?_⟩
    intro j G hG
    obtain ⟨hg,_,hN,hPro,_⟩ := hGcd j G hG
    exact ⟨_,hg,Hout.trans (congrArg (fun r => some (out,g,some (1,a,r))) hN),hPro⟩

end
end PrimeFieldFactorization.IssuedOuterNativeF7
