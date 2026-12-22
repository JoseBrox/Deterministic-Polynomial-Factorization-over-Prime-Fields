module

public import FactorizationAlgebra.RetainedMountedOwnerSeal
public import FactorizationAlgebra.RetainedMountedFirstContinue
public import RetainedMountedFirstSolveF7

/-! A genuinely issued F7 owner, with its exact first raw wrap and
returned finite pivots. The same finished receipt is suitable for
the terminal packet, without asking for the next root. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerSealF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerSeal

local instance mountedOwnerSealF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOwnerSealF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOwnerSealF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOwnerSealF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "Sh" => Fin Q
local notation "φ" => denseCertificatePolynomial

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2300000 in
/-- The sealed packet is from the actual original [1,6,1] unit and
its own returned pre-bank. It has the real uniform −1 sheets, rather
than the nonuniform initial sheets or a fresh proposed basis. -/
theorem sourced_owner_seals :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (input : DenseReducedN4Leading.Input k Q 3 4)
      (x : MountedFirstSolve.Selected F input) (raw : DenseN4Wrap.Fraction k Q), ∃ k₀ pre spare,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some old ∧ old.roots = #v[1,6,1] ∧
      MountedFirstSolve.runWithPre F alternatePort (by decide : 1 < Q) fRows
        (2 : k) 1 D.alpha 0 tp (shift 2 1) = some ⟨⟨input,x,raw⟩,k₀,pre,spare⟩ ∧
      let w := MountedFirstSolve.width input
      let data : MountedOwnerWrap.Received k 2 4 2 F w (shift 2 1) := ⟨x,raw,k₀,pre,spare⟩
      ∃ cell, sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
        BankExact D hsep h3 fRows alternateMarkedRoot E alternateRoundedSigned old.unit w data cell ∧
        cell.2.inf = -1 := by
  obtain ⟨old,input,x,raw,hOld,hRun,_,hRows,_,_,hb,he,_⟩ :=
    MountedFirstSolve.run_exact D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide)
      0 ht tp F_prod hp (by decide : Odd Q) hsplit (by decide) E₀ a a_N0 a_norm
  obtain ⟨k₀,pre,spare,hPre,_,hpiv,hSpan,c,hc⟩ :=
    MountedFirstSolve.runPre_exact D hsep h3 (by decide) fRows fRows_exact alternateMarkedRoot hsplit
      (by decide) input hRows raw old.unit hb he (shift 2 1)
  have hc' := MountedFirstContinue.first_colength D hsep h3 (by decide) fRows fRows_exact alternateMarkedRoot
    input raw old.unit hb he (shift 2 1) k₀ pre spare hPre hpiv c hc
  have hFull : MountedFirstSolve.runWithPre F alternatePort (by decide : 1 < Q) fRows
      (2 : k) 1 D.alpha 0 tp (shift 2 1) = some ⟨⟨input,x,raw⟩,k₀,pre,spare⟩ := by
    have hPre₀ : MountedFirstSolve.runPre (by decide : 1 < Q) fRows D.zeta 0 input raw (shift 2 1) =
        some ⟨k₀,pre,spare⟩ := hPre
    change MountedFirstSolve.runWithPre F alternatePort (by decide : 1 < Q) fRows D.zeta 1
      D.alpha 0 tp (shift 2 1) = _
    rw [MountedFirstSolve.runWithPre,hRun,Option.bind_some]
    change (MountedFirstSolve.runPre (by decide : 1 < Q) fRows D.zeta 0 input raw (shift 2 1)).map _ = _
    rw [hPre₀]
    rfl
  have promise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨prior,W,E',hStep,hPrior,hW,_,⟨_,_,hE,hAdapt⟩,_,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot
      (by decide) (by decide : Odd Q) hsplit promise
  have hSame : prior = old := Option.some.inj (hPrior.symm.trans hOld)
  subst prior
  obtain ⟨actual,_,hActual,hRoots,_,_,_⟩ := alternateFirstIssued_exactRound
  have hIdentity := Option.some.inj (hStep.symm.trans hActual)
  have hW' : W = alternateRoundedSigned := congrArg Prod.snd hIdentity
  have hRoot' : old.roots = #v[1,6,1] :=
    (congrArg (fun o => o.1.roots) hIdentity).trans hRoots
  have had : firstMarkReferenceDividend D hsep alternateMarkedRoot - coverPrincipalFinsupp D old.unit =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) E' := by
    rw [hAdapt]
    exact sub_sub_cancel _ _
  let w := MountedFirstSolve.width input
  let data : MountedOwnerWrap.Received k 2 4 2 F w (shift 2 1) := ⟨x,raw,k₀,pre,spare⟩
  obtain ⟨cell,hCell,hExact⟩ := seal_of_adapted D hsep h3 (by decide) fRows fRows_exact alternateMarkedRoot
    E E' old.unit hE had w data hSpan hc'
  have H : BankExact D hsep h3 fRows alternateMarkedRoot E alternateRoundedSigned old.unit w data cell :=
    (hW.symm.trans hW') ▸ hExact
  have hInf : cell.2.inf = -1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hAg⟩ := H
    exact (hAg.sheets 0).trans (alternateRoundedSigned_infinity 0)
  exact ⟨old,input,x,raw,k₀,pre,spare,hOld,hRoot',hFull,cell,hCell,H,hInf⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerSealF7
