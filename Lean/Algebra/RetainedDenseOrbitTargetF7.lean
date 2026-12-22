module

public import FactorizationAlgebra.RetainedDenseOrbitTarget
public import RetainedDenseOrbitRestartProbeF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseOrbitTarget
meta import RetainedDenseOrbitRestartProbeF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The controlled Hasse check uses already established compact
F7 orbit coefficients at t=1. The actual issued [1,1,6] call and
its next normalized target are separately checked in the kernel. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitTargetF7
open DenseOrbitTarget FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows monicRows_exact)
open DenseReducedGradesF7 (alphaWords)
open DensePivotIdealF7 (I)
open DenseRefreshModF7 (encode read_encode)

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance orbitTargetF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance orbitTargetF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance orbitTargetF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance orbitTargetF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance orbitTargetF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf



def controlledReady : DenseOrbitRestart.Ready k Q 3 4 :=
  ⟨1,-1,DenseOrbitRestartProbeF7.controlSeed,![0,1,5,1]⟩

def controlledPre (d : Fin 3) : DensePivotRun.State k Q 3 :=
  DenseOrbitPrefix.seed fun i j e =>
    if i = j ∧ e = (if i = 0 then d else 0) then 1 else 0

def observed (d : Fin 3) : Option (ℕ × List ℕ) :=
  (read fRows (controlledPre d) controlledReady).map fun (r,word) =>
    (r,List.ofFn fun e => (word e).val)

#eval show IO Unit from do
  let accepted := observed 1
  let rejected := observed 2
  if (accepted,rejected) != (some (2,[0,4,6,4]),none) then
    throw (IO.userError ("wrong marked Hasse normalization: " ++ reprStr (accepted,rejected)))
  IO.println (repr (accepted,rejected))

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

set_option maxHeartbeats 2300000 in
/-- The issued next target uses the same marked bank, exact adaptive
unit, and newly computed monic orbit polynomial. -/
theorem issued_normalized_target :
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
      ∃ bank, DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k) num den frame.rows = some bank ∧
        ∃ (out : DensePivotRun.State k Q (DenseRefreshPivot.width bank (fun i : J => i.val*1))) (credit : ℕ),
          DenseRefreshPivot.run bank (fun i : J => i.val*1) = .done out credit ∧

          ∃ p r target, run fRows (2 : k) 1 alternateMarkedRoot.val out = some (p,r,target) ∧
            p.selected = alternateMarkedRoot.val ∧ r = markedPower out ∧ r < Q ∧
            φ p.g = normalize (nextNormBasePolynomial D (postNormOrbitMaximum D (W-divD o.unit)) *
              (X-C alternateMarkedRoot.val)^r) ∧
            algebraMap k[X] Kb (φ target) = nextNormTargetFromReached D hsep h3 alternateMarkedRoot.val ht o.next := by
  obtain ⟨_,frame,input,row,_,_,hframe,hroot,_,_,hinput,hIn,hLead,hW,hSel,hM⟩ :=
    DenseReducedN4LeadingF7.issued_leading_mount
  have hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2 := hIn ▸ hW
  have hmatrix : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hsep tp hp row sb i :=
    hIn ▸ hM
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨next,h,_,hStep,⟨u,y,hsel,_⟩,_,_,_,_,_,_,_⟩ :=
    runPostFirstNormStep_exact D hsep h3 tp hp (by decide : Odd Q) hsplit F_prod hinj alternateMarkedRoot row
  change postFirstBoundedSelected D hsep tp hp row = some (u,y) at hsel
  have hzeta : D.zeta = (2 : k) := rfl
  have hSolve : DenseReducedN4Leading.solve F D.zeta input = some (u,y) := (hzeta ▸ hSel).trans hsel
  have hcyc := DenseReducedN4Leading.solveStep_on_return D hsep h3 W tp hp row input alternateMarkedRoot
    hwidth hmatrix hLead u y hSolve
  have hsv := (DenseN4Refresh.run_value D hsep h3 tp row alternateMarkedRoot input).trans (hcyc.trans hStep)
  obtain ⟨o,horun,_⟩ := Option.map_eq_some_iff.mp hsv
  obtain ⟨_,_,_,hb,hcross,_⟩ := DenseN4Refresh.run_parts D hsep h3 tp row alternateMarkedRoot input o horun
  obtain ⟨_,_,_,pkts,hpkts,hSem,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  have H := (DenseReducedN4Frame.run_read alternatePort (n := 2) (by decide)
    fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 pkts 2 hpkts).symm.trans hframe
  unfold DenseReducedN4Frame.fromPackets at H
  obtain ⟨xs,_,hxs⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨_,_,hEq⟩ := Option.map_eq_some_iff.mp hxs
  have hrows : frame.rows = pkts :=
    (congrArg (fun a : DenseReducedN4Frame.Output k Q 3 4 => a.rows) hEq).symm
  have hbld : DenseReducedGrades.build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 =
      some (frame.rows,2) := by rw [hrows]; exact hpkts
  have hSem' : DenseReducedGrades.Semantics D hsep W frame.rows := hrows.symm ▸ hSem
  let num := (encode o.numerator).num
  let den := (encode o.denominator).num
  obtain ⟨bank,hbank⟩ := DenseRefreshKernel.run_total (n := 2) (by decide)
    fRows monicRows (2 : k) num den frame.rows
  have hg : (φ monicRows).Monic := by
    rw [monicRows_exact]
    exact Polynomial.monic_normalize alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W Q = divD
      (Units.mk0 (coverPolynomial F Q (φ monicRows)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
    simpa only [monicRows_exact,uniformOrbit_normalize_divisor D _ alternateNextNormPolynomial_ne_zero]
      using alternateRounded_fullOrbit
  obtain ⟨out,credit,hout,_,_,hspan,hFin,hCol⟩ := DenseRefreshColength.returned_colength D hsep h3
    (by decide) fRows fRows_exact monicRows hg.ne_zero I W rfl wAffine hsplit hgd
    1 1 left 2 frame.rows 2 hbld hSem' num den o (read_encode _) (read_encode _) hb hcross bank hbank (fun i : J => i.val*1)

  obtain ⟨final,cr,inf,hFinal,_,_,_,hSpan,_,hInf⟩ := DenseRefreshFinal.issued_finish D hsep h3
    (by decide) fRows fRows_exact tp hp (by decide : Odd Q) hsplit F_prod hinj row alternateMarkedRoot
    input o horun hwidth hmatrix hLead out hspan ⟨hFin,hCol⟩ (fun i : J => i.val*1)
  obtain ⟨p,r,target,hRun,hSel,_,_,hR,hLt,_,hNorm,hTarget⟩ := issued_target D hsep h3 fRows fRows_exact
    tp hp (by decide : Odd Q) hsplit F_prod hinj row alternateMarkedRoot input o horun hwidth hmatrix hLead
    out cr inf final hFinal hSpan hInf ⟨hFin,hCol⟩
  exact ⟨frame,input,row,o,hframe,hroot,hinput,horun,bank,hbank,out,credit,hout,p,r,target,
    hRun,hSel,hR,hLt,hNorm,hTarget⟩

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitTargetF7
