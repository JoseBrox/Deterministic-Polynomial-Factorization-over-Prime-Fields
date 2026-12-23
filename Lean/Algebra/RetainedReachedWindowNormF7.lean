module

public import FactorizationAlgebra.RetainedReachedWindowNorm
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedWindowNormF7
noncomputable section

open FirstMarkPositiveF7 (F hm hsep ht hd hz)
open ReachedWindowNorm

local instance reachedSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reachedThreePrime : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "Q" => (2+1)
local notation "φ" => denseCertificatePolynomial

/-- Controlled exact multiplicity-two read on the genuine original
F7 cover. The row is not asserted to be an issued owner's bank. -/
def coverRow : DenseMaskRow k 4 := ![0,-1,0,1]

def markedRow : DenseMaskRow k 3 := ![0,0,1]

theorem cover_row_exact : φ coverRow = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [coverRow,F,← C_mul_X_pow_eq_monomial]
  ring

theorem marked_row_exact : φ markedRow = X^2 := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_three]
  simp [markedRow,← C_mul_X_pow_eq_monomial]

theorem literal_shape : φ markedRow = C (1:k)*1*(X-C (0:k))^2 := by
  rw [marked_row_exact]
  simp

theorem literal_read : readRoundedHasseTarget coverRow markedRow 0 2 = some markedRow := by
  have hb : denseMarkedHasse markedRow (0:k) 2 = 1 := by
    simpa using (roundedHasseTarget_central markedRow (0:k) 1 1 2 literal_shape).1
  have ha := roundedHasseTarget_derivative coverRow F cover_row_exact 0
  have hscale : ((-1:k)^2/(1:k)) = 1 := by simp [pow_two]
  unfold readRoundedHasseTarget
  rw [ha,hb,FirstMarkPositiveF7.hder]
  simp only [one_ne_zero,ite_false,hscale,one_mul,denseMaskFreeze,Vector.getElem_ofFn]

/-- The selected exponent two is used in the actual auxiliary
witness. No scheduled admission or transported divisor is assumed
by this fixture. -/
theorem multiplicity_two_auxiliary :
    ∃ (E' : IntermediateField k (AlgebraicClosure k)), FiniteDimensional k E' ∧
      let e := algebraMap k E'
      let F' := F.map e
      ∃ (hI : Irreducible (coverKummerPolynomial F' Q)),
        let _ : Fact (Irreducible (coverKummerPolynomial F' Q)) := ⟨hI⟩
        ∃ (htE : F'.IsRoot (e 0))
          (a : (CoverFunctionField F' Q)ˣ)
          (v : (BranchRing F' Q (e 0) (branchRootProof F' Q (e 0) htE))ˣ),
          Algebra.norm (RatFunc E') (a : CoverFunctionField F' Q) =
              algebraMap E'[X] (RatFunc E') (X^2) ∧
          (a : CoverFunctionField F' Q) =
            branchFieldMap F' Q (e 0) (branchRootProof F' Q (e 0) htE) v *
              (coverBranchCoordinate (F := F') (q := Q))^(2 : ℤ) ∧
          localResidue (branchEval F' Q (e 0) (branchRootProof F' Q (e 0) htE))
            (v : BranchRing F' Q (e 0) _) ^ Q = 1 := by
  obtain ⟨E',hfin,hI,_,htE,_,a,v,hNorm,hWord,_,_,_,hRes⟩ :=
    exists_normalized_aux hm hsep hd (by decide : Odd Q) 2 hz 0 ht coverRow markedRow markedRow
      cover_row_exact 2 1 1 one_ne_zero (by simp) literal_shape literal_read
  rw [FinishedFieldHandoff.word_polynomial,marked_row_exact,Polynomial.map_pow,Polynomial.map_X] at hNorm
  exact ⟨E',hfin,hI,htE,a,v,hNorm,hWord,hRes⟩

end
end PrimeFieldFactorization.RiemannRoch.ReachedWindowNormF7
