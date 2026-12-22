module

public import FactorizationAlgebra.RetainedIssuedSelectedNormal
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! A same-field genuine owner-zero regression on the earlier
issued cubic retained target. This does not claim that a cubic
field-changing or full original-owner run has succeeded. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedSelectedNormalF7

open FirstMarkPositiveF7 FirstAlternateF7 FinishedFieldHandoff

local instance issuedSelectedNormalF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedSelectedNormalF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedSelectedNormalF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedSelectedNormalF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1300000 in
theorem issued_cubic_zero_padding_unit :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (G : k[X]) (row : DenseMaskRow k (G.natDegree+1)),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (old,alternateRoundedSigned) ∧ old.roots = #v[1,6,1] ∧
      readRoundedHasseTarget (roundedHasseDense F) (roundedHasseDense G) 0 0 = some row ∧
      Algebra.norm Kb (alternateVectorUnit : Lf) =
        algebraMap k[X] Kb (denseCertificatePolynomial row) ∧
      stripMarkValuation F (2+1) hsep 0 ht (alternateVectorUnit : Lf) = 1 ∧
      ∃ (v : (BranchRing F (2+1) 0 (branchRootProof F (2+1) 0 ht))ˣ),
        (alternateVectorUnit : Lf) = branchFieldMap F (2+1) 0 (branchRootProof F (2+1) 0 ht) v ∧
        localResidue (branchEval F (2+1) 0 (branchRootProof F (2+1) 0 ht))
          (v : BranchRing F (2+1) 0 _) ^ (2+1) = 1 := by
  obtain ⟨old,_,hRun,hRoots,_,ker,_,_,_,e,b,_,row,hRead,hRow⟩ :=
    alternateFirstIssued_exactHasseTarget
  let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
  change readRoundedHasseTarget (roundedHasseDense F) (roundedHasseDense G) 0 0 = some row at hRead
  have he : G.eval 0 ≠ 0 := by
    intro hz
    unfold readRoundedHasseTarget at hRead
    simp only [denseMarkedHasse_exact,roundedHasseDense_exact,taylor_coeff_zero,hz,ite_true] at hRead
    cases hRead
  have hWord : denseCertificatePolynomial (roundedHasseDense G) =
      C 1*G*(X-C 0)^0 := by simp [roundedHasseDense_exact]
  have hN : Algebra.norm Kb (alternateVectorUnit : Lf) =
      algebraMap k[X] Kb (denseCertificatePolynomial row) := by
    rw [hRow]
    exact alternateVector_exact_norm
  have hReg := read_selected_unit (roundedHasseDense F) (roundedHasseDense G) row
    (roundedHasseDense_exact F) hsep 0 ht 0 1 G one_ne_zero he hWord hRead
  have hUnit := selected_norm_witness_unit D hsep hp (by decide : Odd (2+1)) 0 ht row 0 hReg
    alternateVectorUnit hN
  exact ⟨old,G,row,hRun,hRoots,hRead,hN,by simpa only [zpow_zero,div_one] using hUnit⟩

end PrimeFieldFactorization.RiemannRoch.IssuedSelectedNormalF7
