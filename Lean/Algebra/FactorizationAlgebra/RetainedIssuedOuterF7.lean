module

public import FactorizationAlgebra.RetainedIssuedOuterChain
public import FactorizationAlgebra.RetainedIssuedMergeIdealF7

/-! A genuine F7 terminal merge with determinant X followed by one
actual descending prepared merge. Both packets are the original
output-ideal columns from these same calls. This kernel fixture does
not execute a fast matrix routine or claim the full canonical tower. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.IssuedOuterF7
open FirstMarkPositiveF7 IssuedMergeIdealF7
noncomputable section

local instance issuedOuterF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedOuterF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedOuterF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedOuterF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance issuedOuterF7Dedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain k[X] Kb Lf

local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The lower signed merge has its usual corrected-basis input. Only
this input side uses an abstract ideal basis in the fixture. The two
output bases come exclusively from their actual returned numerators. -/
def issuedOuterF7LowerBasis : PreparedOuterBases D := fun _ R =>
  affineIdealBasis D.zeta fixturePrimitive h3 hsep.squarefree
    (correctedAffineIdeal (-preparedPrincipalFinite (lam R)))
    (effectiveAffineIdeal_ne_bot _)

set_option maxHeartbeats 1300000 in
theorem actual_outer_finite_handoff :
    ∃ b : PreparedMergeBasis signedInput,
      (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X ∧
      ∃ (out : PreparedOuterFiniteRows F (2+1)) (g : Lfˣ),
        runPreparedMergedOuterFinite D h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b =
          some (out,g) ∧
        runPreparedMergedOuter D fixturePrimitive h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b =
          some (out.rows,g) ∧
        runPreparedMergeFinite D h3 hsep.squarefree signedInput b =
          some (out.rows.Div 1,g,out.finite 1) ∧
        runPreparedMergeFinite D h3 hsep.squarefree (lam (out.rows.Div 1))
            (issuedOuterF7LowerBasis 0 (out.rows.Div 1)) =
          some (out.rows.Div 0,out.rows.reduce 0,out.finite 0) ∧
        let O := markedLevelOne (K := k) (q := 2+1)
        let Wlast : V := terminalInfinityDivisor F.natDegree
        let T := preparedS2Target D (retainedPrincipalTarget D 2 out.rows.Div Wlast)
          (fun _ => factorFreePacketUnit (F := F) O) (fun _ => factorFreePacketUnit (F := F) O)
        ∀ t ≤ 1, RetainedFactorFreeLevel.Authentic D fixturePrimitive h3 hsep.squarefree
          (issuedOuterS2Level (out.finite t) O O (preparedPrincipalInfinity (T t)))
          (out.rows.Div t) (T t) := by
  obtain ⟨b,hdet,_⟩ := actual_marked_merge_issued
  obtain ⟨out,g,hOut,hOld,hTr⟩ := runPreparedMergedOuterFinite_exact D h3 hsep.squarefree
    issuedOuterF7LowerBasis 1 signedInput b
  have terminal := (runPreparedMergedOuterFinite_trace D h3 hsep.squarefree
    issuedOuterF7LowerBasis 1 signedInput b hOut).1
  refine ⟨b,hdet,out,g,hOut,hOld,terminal,hTr.readout 0 (by decide),?_⟩
  dsimp only
  let O := markedLevelOne (K := k) (q := 2+1)
  have hO : correctionRowValue F (2+1) O.rows ≠ 0 :=
    (markedLevelOne_value (F := F) (q := 2+1)) ▸ one_ne_zero
  exact runPreparedMergedOuterFinite_levels D h3 hsep.squarefree issuedOuterF7LowerBasis
    1 signedInput b hOut (fun _ => O) (fun _ => O) _
    (terminalInfinityDivisor F.natDegree) (fun _ _ => hO) (fun _ _ => hO) (fun _ _ => rfl)

end
end PrimeFieldFactorization.IssuedOuterF7
