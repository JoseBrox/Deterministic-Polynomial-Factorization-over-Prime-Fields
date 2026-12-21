module

public import FactorizationAlgebra.RetainedQuotientS2
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import FactorizationAlgebra.RetainedMarkedLevelPacket

/-! No-list F7 kernel fixtures: an actual balanced marked first level
selects and consumes its own correction; its quotient mask at weight
one is exactly the original mark t=0, without providing the roots. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.QuotientS2F7
open FirstMarkPositiveF7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "q" => (2+1)
local instance : Fact (Irreducible (coverKummerPolynomial F q)) := ⟨hI⟩
local instance : FiniteDimensional (RatFunc k) Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois (RatFunc k) Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def inf : Fin q → ℤ := ![-1,0,0]

def A (s : ℕ) : RetainedFactorFreeLevel k q :=
  markedLevelPacket 0 1 1 s inf (markedSheetLambda inf)

def f : Fin 4 → k := ![0,6,0,1]

private theorem hf : denseCertificatePolynomial f = F := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,f,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
  change monomial 1 (6 : k) + monomial 3 (1 : k) = X^3-X
  rw [show (6 : k) = -1 by decide, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp
  ring

set_option maxHeartbeats 1500000 in
/-- The nonuniform bucket at the actual finite basis of the selected
single level, as a statement on every root of F, not a table passed
to the constructor. -/
theorem actual_basis_bucket (t : k) (ht' : F.IsRoot t) :
    markSpecialization F t ht' (quotientOrderMask F 7 (A 0).affine.finiteBasis (1 : Fin q)) =
      if t = 0 then 1 else 0 := by
  rw [quotientOrderMask_exact F 7 (ZMod.card 7).symm]
  have H : ∀ t : k, denseMarkedOrder (A 0).affine.finiteBasis t = if t = 0 then 1 else 0 := by
    decide
  rw [H t]
  split <;> decide

set_option maxHeartbeats 3000000 in
/-- Actual selected-packet consumption on the balanced first lift.
The input includes neither a root list nor any valuation mask, and
does not prescribe the solver's section or the scalar result. -/
theorem actual_section_consumed :
    ∃ (a : AffineSupportFractionPacket k q) (out : PreparedScalarS2Reply F q),
      runFactorFreeRetainedCorrection 1 D.zeta f A 1 = some (0,a) ∧
      callFactorFreeQuotientScalar F 7 1 D.zeta f A 1 hm port = some (0,a,some out) := by
  let Div : ℕ → V := fun _ => markedLevelDivisor hsep 0 ht 1 inf
  let W : V := infinityDivisorOfSheets (markedSheetLambda inf)
  have hW : ∀ a, W (.inl a) = 0 := infinityDivisorOfSheets_affine _
  have hdeg : splitCoverDivisorDegree W = 0 := by
    unfold W
    rw [infinityDivisorOfSheets_degree]
    simp only [markedSheetLambda,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (finRotate q) _ _ (fun j => by simp)
  have auth : ∀ s < 1, RetainedFactorFreeLevel.Authentic D hz h3 hsep.squarefree (A s) (Div s)
      (preparedS2Target D (retainedPrincipalTarget D 1 Div W)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) s) :=
    fun s _ => markedLevelPacket_auth D hz h3 hsep 0 ht 1 1 s inf (markedSheetLambda inf) Div rfl
  obtain ⟨a,ha⟩ := markedSingletonRetained_some D hz h3 hsep 0 ht f hf 1 inf
  have hp' : 0 < F.natDegree := by rw [hd]; decide
  have H := callFactorFreeQuotientScalar_selected_labels F D hz 7 (ZMod.card 7).symm h3 hm hsplit hsep hp'
    f hf A 1 port Div W hW hdeg (fun _ => 1) (fun n h => by omega) auth ha
  rcases H with ⟨g,c,hOut,_⟩ | ⟨u,γ,M,hOut,_,_,_,_,_⟩
  · exact ⟨a,.inl (g,c),ha,hOut⟩
  · exact ⟨a,.inr (γ,M),ha,hOut⟩

end
end PrimeFieldFactorization.QuotientS2F7
