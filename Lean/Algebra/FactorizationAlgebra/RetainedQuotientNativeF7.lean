module

public import FactorizationAlgebra.RetainedQuotientNativeSplit
public import FactorizationAlgebra.RetainedQuotientS2F7

/-! No-list F7 fixture on the actual balanced retained branch.
The first-stage actual order-one mask has exactly the intended native
root; the same selected correction is handed over to the native
consumer. No untested claim that the final phase is numerically mixed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.QuotientNativeF7
open FirstMarkPositiveF7 QuotientS2F7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "q" => (2+1)
local notation "φ" => (algebraMap k k)
local notation "FM" => F.map (algebraMap k k)
local notation "LF" => CoverFunctionField (F.map (algebraMap k k)) q
local notation "V'" => SplitCoverDivisor (F.map (algebraMap k k)) q

private theorem hmap : FM = F := by simp

private theorem hf : denseCertificatePolynomial f = FM := by
  rw [hmap]
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,f,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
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

def reader : PrimeFieldScalarReader (K := k) 7 := ⟨id,by simp⟩

private theorem hne : F ≠ 1 := fun e => by
  have H := hd
  rw [e] at H
  simp at H

def orderOneMask : MarkAlgebra FM :=
  quotientOrderMask FM 7 (A 0).affine.finiteBasis (1 : Fin q)

set_option maxHeartbeats 1500000 in
/-- Native reading of this real, no-list, original-basis bucket leaves
exactly its original designated ramification point. -/
theorem actual_order_one_native (x : k) (hx : F.IsRoot x) :
    (readOriginalQuotientMask 7 F hm reader orderOneMask).eval x = if x = 0 then 1 else 0 := by
  have H := readOriginalQuotientMask_exact 7 F hm hsplit hsep hne reader orderOneMask (by
    intro t ht
    rw [orderOneMask,quotientOrderMask_exact FM 7 (ZMod.card 7).symm]
    split <;> simp)
  have he := H.2 x hx
  rw [orderOneMask,quotientOrderMask_exact FM 7 (ZMod.card 7).symm] at he
  have O : ∀ t : k, denseMarkedOrder (A 0).affine.finiteBasis t = if t = 0 then 1 else 0 := by decide
  rw [O] at he
  by_cases E : x = 0 <;> simpa [E,orderOneMask] using he

set_option maxHeartbeats 3000000 in
/-- The selected original correction is the one passed to the actual
native continuation. Its early pair descends, or its returned masks
are readable on the original chart, with the exact native pair if the
regular first-passing selector returns. No numeric phase or final tag
is passed in to this kernel fixture. -/
theorem actual_native_handoff :
    ∃ a : AffineSupportFractionPacket k q,
      runFactorFreeRetainedCorrection 1 chart.zeta f A 1 = some (0,a) ∧
      let run := callFactorFreeQuotientNative 7 F 7 1 chart.zeta f A 1 hm port reader
      (∃ g c, run = some (0,a,some (.inl (g,c))) ∧ ProperSplit F g c) ∨
      (∃ (γ : k) (M : Fin q → MarkAlgebra FM),
        callFactorFreeQuotientScalar FM 7 1 chart.zeta f A 1 (hm.map φ) port =
          some (0,a,some (.inr (γ,M))) ∧
        (∀ j, (readOriginalQuotientMask 7 F hm reader (M j)).map φ =
          AdjoinRoot.modByMonicHom (hm.map φ) (M j)) ∧
        ∀ j g, selectPreparedMaskGcd FM (hm.map φ) M = some (j,g) →
          ∃ gn : k[X], gn.map φ = g ∧
            run = some (0,a,some (.inr (γ,j,gn,F /ₘ gn))) ∧ ProperSplit F gn (F /ₘ gn)) := by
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
  have H := callFactorFreeQuotientNative_selected_labels 7 F chart hz 7 (ZMod.card 7).symm
    h3 hm hsplit hsep hne f hf A 1 port reader Div W hW hdeg (fun _ => 1)
    (fun n h => by omega) auth ha
  refine ⟨a,ha,?_⟩
  rcases H with ⟨g,c,_,hOut,hP⟩ | ⟨γ,M,hS,hmask,hselect⟩
  · exact .inl ⟨g,c,hOut,hP⟩
  · refine .inr ⟨γ,M,hS,fun j => (hmask j).1,?_⟩
    intro j g hSel
    obtain ⟨hg,_,ho,hP,_⟩ := hselect j g hSel
    exact ⟨_,hg,ho,hP⟩

end
end PrimeFieldFactorization.QuotientNativeF7
