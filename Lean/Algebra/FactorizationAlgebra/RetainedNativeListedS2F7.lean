module

public import FactorizationAlgebra.RetainedNativeListedS2
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import FactorizationAlgebra.RetainedMarkedLevelPacket

/-! A genuinely authenticated one-level retained call and the precise
original-order valuation bucket of its original dense basis. The
fixture's native chart uses order (6,0,1), not field enumeration order. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.NativeListedS2F7
open FirstMarkPositiveF7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "q" => (2+1)
local notation "φ" => (algebraMap k k)
local notation "FM" => F.map (algebraMap k k)
local notation "LF" => CoverFunctionField (F.map (algebraMap k k)) q
local notation "V'" => SplitCoverDivisor (F.map (algebraMap k k)) q

def marks : Fin 3 → k := ![6,0,1]

theorem marks_prod : F = ∏ j, (X-C (marks j)) := by
  rw [Fin.prod_univ_three]
  change X^3-X = (X-C (6 : k)) * (X-C (0 : k)) * (X-C (1 : k))
  rw [show (6 : k) = -1 by decide,map_zero,map_neg,map_one]
  ring

def inf : Fin q → ℤ := ![-1,0,0]

def A (s : ℕ) : RetainedFactorFreeLevel k q :=
  markedLevelPacket 0 1 1 s inf (markedSheetLambda inf)

def f : Fin 4 → k := ![0,6,0,1]

private theorem hmap : FM = F := by simp

private theorem hf : denseCertificatePolynomial f = FM := by
  rw [hmap]
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ, f, Matrix.cons_val_zero, Matrix.cons_val_succ, map_zero, add_zero, zero_add]
  change monomial 1 (6 : k) + monomial 3 (1 : k) = X^3-X
  rw [show (6 : k) = -1 by decide, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp
  ring

local instance : Fact (Irreducible (coverKummerPolynomial FM q)) := ⟨by rw [hmap]; exact hI⟩
private theorem ht' : (FM).IsRoot 0 := by rw [hmap]; exact ht
private theorem hder'' : (FM).derivative.eval 0 ≠ 0 := by rw [hmap]; exact hder'
local instance : FiniteDimensional (RatFunc k) LF :=
  (coverKummer_hilbert90_hypotheses FM hp 0 ht' hder'' 2 hz).1
local instance : IsGalois (RatFunc k) LF :=
  (coverKummer_hilbert90_hypotheses FM hp 0 ht' hder'' 2 hz).2.1

def chart : SplitKummerInfinityData FM q 1 :=
  normalizedKummerInfinityData FM q 1 (hm.map φ) (by rw [hmap]; exact hd) h3 2 hz

set_option maxHeartbeats 1500000 in
/-- Kernel fixture for the actual reached finite basis at the
original indices (6,0,1), with a nontrivial middle valuation. -/
theorem selected_basis_mask :
    ∀ i : Fin 3, (nativeListedBasisMask 7 F marks (A 0).affine.finiteBasis (1 : Fin q)).eval
      (marks i) = (![0,1,0] : Fin 3 → k) i := by
  intro i
  have hi := nativeListedMarks_root 7 F marks marks_prod i
  have hInj := Polynomial.separable_prod_X_sub_C_iff.mp (marks_prod ▸ hsep)
  rw [nativeListedBasisMask,nativeListedValuationRow_eval 7 F marks hInj _ _ i hi]
  fin_cases i <;> decide

set_option maxHeartbeats 3500000 in
/-- The actual single geometric level selects and consumes its own
section using the listed masks. No witness for existence of the
section, valuation table or scalar return is supplied. This is a
kernel correctness fixture, not an interpreter/conductor test. -/
theorem chosen_section_consumed :
    ∃ (a : AffineSupportFractionPacket k q) (out : PreparedScalarS2Reply FM q),
      runFactorFreeRetainedCorrection 1 chart.zeta f A 1 = some (0,a) ∧
      callFactorFreeListedScalar 7 F 1 chart.zeta f A 1 hm port marks = some (0,a,some out) := by
  let hs' := hsep.map (f := φ)
  let Div : ℕ → V' := fun _ => markedLevelDivisor hs' 0 ht' 1 inf
  let W : V' := infinityDivisorOfSheets (markedSheetLambda inf)
  have hW : ∀ a, W (.inl a) = 0 := infinityDivisorOfSheets_affine _
  have hdeg : splitCoverDivisorDegree W = 0 := by
    unfold W
    rw [infinityDivisorOfSheets_degree]
    simp only [markedSheetLambda,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (finRotate q) _ _ (fun j => by simp)
  have auth : ∀ s < 1, RetainedFactorFreeLevel.Authentic chart hz h3 hs'.squarefree (A s) (Div s)
      (preparedS2Target chart (retainedPrincipalTarget chart 1 Div W)
        (fun i => factorFreePacketUnit (F := FM) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := FM) (A i).affine.reductionCorrection) s) :=
    fun s _ => markedLevelPacket_auth chart hz h3 hs' 0 ht' 1 1 s inf (markedSheetLambda inf) Div rfl
  obtain ⟨a,ha⟩ := markedSingletonRetained_some chart hz h3 hs' 0 ht' f hf 1 inf
  have hne : F ≠ 1 := fun e => by
    have H := hd
    rw [e] at H
    simp at H
  have H := callFactorFreeListedScalar_selected_labels 7 F chart hz h3 hm hsplit hsep hne
    marks marks_prod f hf A 1 port Div W hW hdeg (fun _ => 1) (fun n h => by omega) auth ha
  rcases H with ⟨g,c,hOut,_⟩ | ⟨u,γ,M,hOut,_,_,_,_,_⟩
  · exact ⟨a,.inl (g,c),ha,hOut⟩
  · exact ⟨a,.inr (γ,M),ha,hOut⟩

end
end PrimeFieldFactorization.NativeListedS2F7
