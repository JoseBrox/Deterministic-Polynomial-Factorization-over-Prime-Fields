module

public import FactorizationAlgebra.RetainedDenseAllGradesRefresh
public import RetainedDenseOrbitAllGradesF7

/-! The genuine cubic [1,1,6] return reaches the new denominator theorem
on all nine actually mounted slots. The small independent quadratic
control checks the complete common denominator of its actual
one-pass mount, without interpreting a reference solve. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseAllGradesRefreshF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open DenseRefreshModF7 (encode)
open DenseOrbitAllGradesF7 (controlF controlSeed)

local instance allGradesRefreshF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance allGradesRefreshF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance allGradesRefreshF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance allGradesRefreshF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Ix" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1650000 in
/-- The issued next-geometry bank has its q F g literally in every
captured packet. The old grade builder is not used as a comparator. -/
theorem actual_captured_den :
    ∃ (frame : DenseReducedN4Frame.Output k (2+1) 3 4)
      (input : DenseReducedN4Leading.Input k (2+1) 3 4)
      (row : PostFirstNormRows D hsep tp alternateRoundedSigned)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some frame ∧ frame.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords frame = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      ∃ (native : DenseRefreshKernel.Output k 2 _) (pre : DensePivotRun.State k (2+1)
        (DenseRefreshPivot.width native (fun i : Ix => i.val*1))) (fuel : ℕ),
        DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k)
          (encode o.numerator).num (encode o.denominator).num frame.rows = some native ∧
        DenseRefreshPivot.run native (fun i : Ix => i.val*1) = .done pre fuel ∧
        ∃ out, DenseOrbitAllGrades.restart (by decide : 1 < 2+1) fRows (2 : k) 1
            alternateMarkedRoot.val pre = some out ∧
          out.stages = 2 ∧ DenseReducedGrades.Semantics D hsep o.next out.rows ∧
          ∀ i b : Ix, φ (out.rows i b).1.den = C (3 : k) * (F * φ out.ready.g) := by
  obtain ⟨frame,input,row,o,hframe,hroot,hinput,horun,native,hNative,pre,fuel,hPre,
    out,_,hRestart,hStages,_,_,hSem,_,_,_⟩ := DenseOrbitAllGradesF7.issued_all_grades
  refine ⟨frame,input,row,o,hframe,hroot,hinput,horun,native,pre,fuel,hNative,hPre,
    out,hRestart,hStages,hSem,?_⟩
  intro i b
  simpa only [fRows_exact,show (((2+1 : ℕ) : k)) = 3 by decide] using
    DenseOrbitAllGrades.restart_den (by decide) fRows (2 : k) 1 alternateMarkedRoot.val pre out hRestart i b

/-- The actual quadratic one-pass mount has the same denominator in
all four original slots, including the seed grade. -/
def observedMount : Option (ℕ × List k × Bool) := do
  let out ← DenseOrbitAllGrades.build (n := 1) (by decide) controlF (6 : k) 1 0 (-1) controlSeed
  let expect := DenseComplementaryPacket.commonDen controlF out.ready.g 2
  let word := (out.rows 0 0).1.den
  let get := fun j : Fin 5 => denseCertificateRead word j.val
  let ok := decide (∀ (i b : Fin 2) (j : Fin 13),
    (out.rows i b).1.dWidth = 13 ∧
      denseCertificateRead (out.rows i b).1.den j.val = denseCertificateRead expect j.val)
  pure (out.stages,List.ofFn get,ok)

end PrimeFieldFactorization.RiemannRoch.DenseAllGradesRefreshF7
