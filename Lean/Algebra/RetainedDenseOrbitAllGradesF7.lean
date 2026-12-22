module

public import FactorizationAlgebra.RetainedDenseOrbitAllGrades
public import RetainedDenseRefreshFinalF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseOrbitAllGrades
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The bounded numerical control uses a small quadratic F7 cover.
The genuine issued cubic [1,1,6] case keeps its original physical
bank and is checked in the kernel rather than interpreted. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGradesF7
open DenseOrbitAllGrades FirstMarkPositiveF7 FirstAlternateF7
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
local instance orbitAllGradesF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance orbitAllGradesF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance orbitAllGradesF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance orbitAllGradesF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance orbitAllGradesF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf


def controlF : Fin 3 → k := ![0,6,1]

def controlSeed : DensePivotRun.State k 2 3 :=
  DenseOrbitPrefix.seed fun i j e =>
    if i ≠ j then 0
    else if i = 0 then controlF e else if e = 0 then 1 else 0

def observed : Option (ℕ × List ℕ × List (List ℕ) × List (List (List ℕ))) := do
  let o ← build (n := 1) (by decide) controlF (6 : k) 1 0 (-1) controlSeed
  let g := List.ofFn fun e => (o.ready.g e).val
  let ws := List.ofFn fun b : Fin 2 => List.ofFn fun i : Fin 2 => (o.rows i b).2
  let ds := List.ofFn fun b : Fin 2 => List.ofFn fun i : Fin 2 =>
    let w := (o.rows i b).1
    List.ofFn fun e => (w.den e).val
  pure (o.stages,g,ws,ds)

#eval show IO Unit from do
  let g := [0,6,1]
  let den := [0,0,2,3,2]
  let widths := [[1,0],[0,1]]
  let pad (x : List ℕ) (w : ℕ) := List.ofFn fun e : Fin w => x[e.val]?.getD 0
  let expected := (1,pad g 10,widths,List.replicate 2 (List.replicate 2 (pad den 13)))
  if observed != some expected then
    throw (IO.userError ("wrong captured F7 grades: " ++ reprStr observed))
  IO.println (repr (1,g,widths,den))

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2000000 in
/-- The exact issued carried bank goes into one captured all-grade
restart. No separately produced bases enter the next grade packet. -/
theorem issued_all_grades :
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

        ∃ out credit, restart (by decide : 1 < Q) fRows (2 : k) 1 alternateMarkedRoot.val pre = some out ∧
          out.stages = 2 ∧ out.ready.selected = alternateMarkedRoot.val ∧
          DenseRefreshFinal.finish fRows alternateMarkedRoot.val pre (fun i : J => i.val*1) =
            some (out.ready.seed,credit,out.ready.inf) ∧
          DenseReducedGrades.Semantics D hsep o.next out.rows ∧
          (∀ i : J, out.rows i (Fin.last 2) =
            (DenseOrbitRestart.seedGrade (by decide : 1 < Q) fRows (2 : k) 1 out.ready)[i.val]) ∧
          ∃ hg : (φ out.ready.g).Monic,
            postNormPrefix D o.next Q = divD (Units.mk0 (coverPolynomial F Q (φ out.ready.g))
              (basePolynomial_map_ne_zero hg.ne_zero)) := by
  have hw : (fun i : J => i.val*1) = weights := by funext i; simp [weights]
  have H := DenseRefreshFinalF7.issued_final_basis
  rw [← hw] at H
  obtain ⟨frame,input,row,o,hframe,hroot,hinput,horun,_,native,hNative,pre,fuel,hPre,bank,cr,inf,hbank,_,hPivot,hSpan,_,hInf⟩ := H
  obtain ⟨out,hRestart,hStages,_,hSel,hInf',hSeed,hSlots,hSem,hg,hDiv⟩ :=
    issued_restart D hsep h3 (by decide) fRows fRows_exact hsplit tp row alternateMarkedRoot input o horun
      pre cr inf bank hbank hSpan hInf hPivot
  refine ⟨frame,input,row,o,hframe,hroot,hinput,horun,native,hNative,pre,fuel,hPre,
    out,cr,hRestart,hStages,hSel,?_,hSem,hSlots,hg,hDiv⟩
  rw [hSeed,hInf']
  exact hbank

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGradesF7
