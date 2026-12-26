module

public import FactorizationAlgebra.RetainedIssuedEarlyDenominator
public import FactorizationAlgebra.RetainedIssuedOuterNativeF7

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
open FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator
open PrimeFieldFactorization.RiemannRoch.RetainedEarlyDenominator

namespace PrimeFieldFactorization.IssuedEarlyDenominatorF7

open FirstMarkPositiveF7 IssuedMergeIdealF7 IssuedOuterF7 IssuedOuterS2F7 IssuedOuterNativeF7
open PrimeFieldFactorization.RiemannRoch.IssuedEarlyDenominator

noncomputable section

local instance issuedEarlyF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedEarlyF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedEarlyF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedEarlyF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "φ" => (algebraMap k k)

theorem same_chart : F.map φ = F := by simp

/-- Kernel replay of the actual selected two-level packet, not an
inserted early packet. The old fixture does not determine the tag, so
this states the exact outcome in each of its allowed branches. -/
theorem actual_issued_readout :
    ∃ b : PreparedMergeBasis signedInput,
      (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X ∧
      ∃ (out : PreparedOuterFiniteRows F (2+1)) (g : Lfˣ) (a : AffineSupportFractionPacket k (2+1))
        (r : Option (NativeReply k 7 (2+1))),
      runPreparedMergedOuterS2 D h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b
        issuedS2F7Input issuedS2F7Last = some (out,g,some (1,a)) ∧
      run D h3 hsep.squarefree 7 F same_chart issuedOuterF7LowerBasis 1
        signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read =
          some (out,g,some (1,a,r)) ∧
      runPreparedMergedOuterQuotientNative D h3 hsep.squarefree 7 F issuedOuterF7LowerBasis 1
        signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read =
          some (out,g,some (1,a,r.map eraseNative)) ∧
      let scalar := consumeFactorFreeQuotientScalar 7 D.zeta hm port
        (issuedOuterS2Levels out 1 issuedS2F7Last 1) a
      match r with
      | none => ∃ γ M, scalar = some (.inr (γ,M)) ∧ selectPreparedMaskGcd F hm M = none
      | some (.inl (s,B,gn,c)) =>
        Hit F (2+1) (branchRowWeight (2+1) a.rows.den) a.rows.num a.rows.den
          s B (gn.map φ) (c.map φ) ∧ ProperSplit F gn c ∧
        ∀ x, F.IsRoot x →
          (gn.IsRoot x ↔ (B.coeff 0).eval x = 0) ∧
          (c.IsRoot x ↔ (B.coeff 0).eval x ≠ 0)
      | some (.inr (γ,j,gn,c)) =>
        ProperSplit F gn c ∧ ∃ M, scalar = some (.inr (γ,M)) ∧
          selectPreparedMaskGcd F hm M = some (j,gn.map φ) ∧ c = F /ₘ gn := by
  obtain ⟨b,hdet,out,g,a,hOld,hLabels⟩ := actual_issued_original_chart_consumed
  let lev := issuedOuterS2Levels out 1 issuedS2F7Last 1
  let run' := run D h3 hsep.squarefree 7 F same_chart issuedOuterF7LowerBasis 1
    signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read
  let r := consumeQuotient F (Fintype.card k) D.zeta (same_chart.symm ▸ hm)
    port issuedNativeF7Read lev a
  have hr : run' = some (out,g,some (1,a,r)) :=
    (run_selected_iff D h3 hsep.squarefree 7 F same_chart issuedOuterF7LowerBasis 1
      signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read).mpr ⟨hOld,rfl⟩
  have hErased := run_erase D h3 hsep.squarefree 7 F same_chart issuedOuterF7LowerBasis 1
    signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read
  change run'.map _ = _ at hErased
  rw [hr] at hErased
  have hNat : runPreparedMergedOuterQuotientNative D h3 hsep.squarefree 7 F issuedOuterF7LowerBasis 1
      signedInput b issuedS2F7Input issuedS2F7Last hm port issuedNativeF7Read =
        some (out,g,some (1,a,r.map eraseNative)) := hErased.symm
  refine ⟨b,hdet,out,g,a,r,hOld,hr,hNat,?_⟩
  dsimp only at hLabels ⊢
  rcases hLabels with ⟨gn,c,_,hN,_⟩ | ⟨γ,M,hS,_,hG⟩
  · have H : r.map eraseNative = some (.inl (gn,c)) := by
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj
        (Option.some.inj (hNat.symm.trans hN) |> Prod.mk.inj |>.2 |> Prod.mk.inj |>.2))).2).2
    obtain ⟨r', hrr, he⟩ := Option.map_eq_some_iff.mp H
    cases r' with
    | inr _ => contradiction
    | inl v =>
      obtain ⟨s,B,gn',c'⟩ := v
      change Sum.inl (gn',c') = Sum.inl (gn,c) at he
      cases he
      rw [hrr] at hr ⊢
      obtain ⟨_,hHit,_,hP,hLabel⟩ := run_mixed_labels D h3 hsep.squarefree 7 F same_chart hm hsplit
        hsep issuedOuterF7LowerBasis 1 signedInput b issuedS2F7Input issuedS2F7Last hm port
        issuedNativeF7Read hr
      exact ⟨hHit,hP,by simpa using hLabel⟩
  · cases hSel : selectPreparedMaskGcd F hm M with
    | none =>
      have hN := runPreparedMergedOuterQuotientNative_read D h3 hsep.squarefree 7 F
        issuedOuterF7LowerBasis 1 signedInput b issuedS2F7Input issuedS2F7Last
        hm port issuedNativeF7Read hOld
      rw [ZMod.card 7] at hN
      unfold consumeFactorFreeQuotientNative consumeFactorFreeQuotientNativeAtCards at hN
      rw [← consumeFactorFreeQuotientScalar,hS] at hN
      simp only [Option.bind_some,finishPreparedScalarS2,hSel,Option.map_none] at hN
      have H : r.map eraseNative = none := by
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj
          (Option.some.inj (hNat.symm.trans hN) |> Prod.mk.inj |>.2 |> Prod.mk.inj |>.2))).2).2
      have he := Option.map_eq_none_iff.mp H
      rw [he]
      exact ⟨γ,M,hS,hSel⟩
    | some jG =>
      obtain ⟨j,G⟩ := jG
      obtain ⟨gn,hG,hN,hP⟩ := hG j G hSel
      have H : r.map eraseNative = some (.inr (γ,j,gn,F /ₘ gn)) := by
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj
          (Option.some.inj (hNat.symm.trans hN) |> Prod.mk.inj |>.2 |> Prod.mk.inj |>.2))).2).2
      obtain ⟨r',hrr,he⟩ := Option.map_eq_some_iff.mp H
      cases r' with
      | inl v => obtain ⟨_,_,_,_⟩ := v; contradiction
      | inr v =>
        change Sum.inr v = Sum.inr (γ,j,gn,F /ₘ gn) at he
        cases he
        rw [hrr]
        exact ⟨hP,M,hS,hSel.trans (by rw [hG]),rfl⟩

#check actual_issued_readout
end
end PrimeFieldFactorization.IssuedEarlyDenominatorF7
