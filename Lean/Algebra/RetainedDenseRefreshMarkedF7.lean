module

public import FactorizationAlgebra.RetainedDenseRefreshMarked
public import RetainedDenseRefreshColengthF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseRefreshMarked
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! A small executed F7 control starts from an ordered input with
degree sum one, so the actual rounding computation emits r=2 at t=1.
Both retained product blocks are checked coefficientwise. The true
issued case uses the exact original mark and returned unit and is
checked symbolically, not by interpreting its large solve. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshMarkedF7
open DenseRefreshMarked FirstMarkPositiveF7 FirstAlternateF7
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
local instance refreshMarkedF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance refreshMarkedF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance refreshMarkedF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance refreshMarkedF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance refreshMarkedF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

def controlInputs : List (DensePivotRun.Words k Q 4) :=
  List.ofFn fun i : J => DensePivotRun.pack fun j e =>
    if j = i ∧ e.val = (if i = 0 then 1 else 0) then 1 else 0

def observed : Option (ℕ × ℕ × List (List (List ℕ))) := do
  let .done out _ := DensePivotRun.run weights controlInputs | none
  let pkt ← build fRows (1 : k) out
  let cols := ([false,true].map fun b => List.ofFn fun i : J => List.ofFn fun j : J =>
    List.ofFn fun e => (pkt.columns (b,i) j e).val).flatten
  pure (DenseRefreshPivot.degreeSum out,pkt.power.val,cols)

#eval show IO Unit from do
  let short := [[[0,6,1],[],[]],[[],[6,1],[]],[[],[],[6,1]],
    [[],[],[0,1]],[[0,6,0,1],[],[]],[[],[0,6,0,1],[]]]
  let padded := short.map (·.map (fun r => List.ofFn fun i : Fin 8 => r[i.val]?.getD 0))
  let p := observed
  if p ≠ some (1,2,padded) then
    throw (IO.userError ("wrong controlled r=2 marked products: " ++ reprStr p))
  IO.println (repr (1,2,short))

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

theorem controlled_power_two :
    (markedAffineCenter (q := Q) hsep (1 : k) (by simp [F,Polynomial.IsRoot])).asIdeal^2 =
      Ideal.span {algebraMap k[X] B (X-C 1),
        (affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree (1 : J))^2} :=
  mark_power_pair D hsep h3 (by decide) 1 (by simp [F,Polynomial.IsRoot]) 2 (by decide)

set_option maxHeartbeats 2100000 in
/-- The issued [1,1,6] return reaches an actual marked product packet
on the same original affine mark. Its padding is authenticated, not
assumed or chosen, and all emitted words span the true next ideal. -/
theorem issued_marked_products :
    ∃ (frame : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some frame ∧
      frame.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords frame = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      (∀ j : J, postNormOrbitMaximum D (W-divD o.unit) (.inr j) = 0) ∧
      let num := (encode o.numerator).num
      let den := (encode o.denominator).num
      ∃ bank, DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k) num den frame.rows = some bank ∧
        ∃ (out : DensePivotRun.State k Q (DenseRefreshPivot.width bank weights)) (credit : ℕ),
          DenseRefreshPivot.run bank weights = .done out credit ∧
          ∃ pkt, build fRows alternateMarkedRoot.val out = some pkt ∧
            pkt.power.val = DenseN4Refresh.padding (postNormOrbitMaximum D (W-divD o.unit)) ∧
            Submodule.span k[X] (Set.range fun j => dec (pkt.columns j)) =
              (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars k[X] := by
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
  have hZ := same_issued_finite D hsep h3 tp hp (by decide : Odd Q) hsplit F_prod hinj
    row alternateMarkedRoot input o horun hwidth hmatrix hLead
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
    1 1 left 2 frame.rows 2 hbld hSem' num den o (read_encode _) (read_encode _) hb hcross bank hbank weights
  refine ⟨frame,input,row,o,hframe,hroot,hinput,horun,hZ,bank,hbank,out,credit,hout,?_⟩
  exact issued_marked_span D hsep h3 (by decide) fRows fRows_exact tp hp (by decide : Odd Q)
    hsplit F_prod hinj row alternateMarkedRoot input o horun hwidth hmatrix hLead out hspan ⟨hFin,hCol⟩

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshMarkedF7
