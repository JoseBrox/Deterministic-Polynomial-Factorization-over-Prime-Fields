module

public import FactorizationAlgebra.RetainedDenseOrbitRestart
public import RetainedDenseRefreshFinalF7
public import Mathlib.Algebra.Field.ZMod

/-! The true issued [1,1,6] case keeps its original physical bank
in a kernel replay. The controlled numerical probe is separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitRestartF7
open DenseOrbitRestart FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open DenseRefreshModF7 (encode)

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance orbitRestartF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance orbitRestartF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance orbitRestartF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance orbitRestartF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance orbitRestartF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2300000 in
/-- The issued next divisor, original marked coordinate and physical
ordered bank now initialize a checked seed grade with no supplied
orbit source polynomial. This is a kernel regression, not a numerical
execution of the whole preceding issued normal form. -/
theorem issued_restart :
    ∃ (frame : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some frame ∧
      frame.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords frame = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      let num := (encode o.numerator).num
      let den := (encode o.denominator).num
      ∃ native, DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k) num den frame.rows =
          some native ∧
        ∃ (pre : DensePivotRun.State k Q (DenseRefreshPivot.width native (fun i : J => i.val*1))) (fuel : ℕ),
        DenseRefreshPivot.run native (fun i : J => i.val*1) = .done pre fuel ∧
        ∃ p, restart fRows (2 : k) 1 alternateMarkedRoot.val pre = some p ∧ p.selected = alternateMarkedRoot.val ∧
        ∃ credit, DenseRefreshFinal.finish fRows alternateMarkedRoot.val pre (fun i : J => i.val*1) =
          some (p.seed,credit,p.inf) ∧
        ∃ hg : (φ p.g).Monic,
          postNormPrefix D o.next Q = divD (Units.mk0 (coverPolynomial F Q (φ p.g))
            (basePolynomial_map_ne_zero hg.ne_zero)) ∧
          (∀ j : J, o.next (.inr j) = p.inf) ∧
          (∀ i : J, let e := (seedGrade (by decide : 1 < Q) fRows (2 : k) 1 p)[i.val]
            φ e.1.den = C 3*(F*φ p.g) ∧
            normInfinityHeight D (fun j => postNormPrefix D o.next 2 (.inr j))
              (denseMarkedBranchValue (F := F) e.1) = -(e.2 : ℤ)) := by
  have hw : (fun i : J => i.val*1) = weights := by funext i; simp [weights]
  have H := DenseRefreshFinalF7.issued_final_basis
  rw [← hw] at H
  obtain ⟨frame,input,row,o,hframe,hroot,hinput,horun,_,native,hNative,pre,fuel,hPre,bank,cr,inf,hbank,_,hPivot,hSpan,_,hInf⟩ := H
  obtain ⟨p,hPrep,hSel,hpInf,hSeed,hg,hDiv,_⟩ := issued_ready D hsep h3 fRows fRows_exact hsplit tp row
    alternateMarkedRoot input o horun pre cr inf bank hbank hSpan hInf
  obtain ⟨hn,hD⟩ := issued_uniform D hsep h3 tp row alternateMarkedRoot input o horun
  have hi (j : J) : o.next (.inr j) = p.inf := (hInf j).trans hpInf.symm
  have hsc := seedGrade_exact D hsep h3 (by decide) fRows fRows_exact hsplit p o.next hn hD hi hg hDiv
    (by rw [hSeed]; exact hSpan) (by rw [hSeed]; exact hPivot)
  refine ⟨frame,input,row,o,hframe,hroot,hinput,horun,native,hNative,pre,fuel,hPre,p,hPrep,hSel,cr,?_,hg,hDiv,hi,?_⟩
  · rw [hSeed,hpInf]
    exact hbank
  · intro i
    exact ⟨(hsc.1 i).1,(hsc.1 i).2.2.1⟩

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitRestartF7
