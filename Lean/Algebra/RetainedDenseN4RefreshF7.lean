module

public import FactorizationAlgebra.RetainedDenseN4Refresh
public import RetainedDenseReducedN4LeadingF7

/-! A kernel-checked refresh of the exact accepted second F7 word.
The selected vector and its cyclic power are the same ones passed
by the issued finite/leading matrices. This fixture does not attempt
to interpret the whole bounded solve or to compute a new ideal basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4RefreshF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open DensePivotIdealF7 (I)
open DenseN4Refresh

local instance refreshF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance refreshF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance refreshF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance refreshF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance refreshF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance refreshF7fraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "G" => algebraMap k[X] Kb alternateNextNormPolynomial
local notation "ι" => algebraMap B Lf

noncomputable section

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

set_option maxHeartbeats 1500000 in
theorem issued_refresh :
    ∃ (out : DenseReducedN4Frame.Output k (2+1) 3 4)
      (input : DenseReducedN4Leading.Input k (2+1) 3 4) (row : PostFirstNormRows D hsep tp W)
      (r : Output B Lf V) (selected : ((J × J) → k[X]) × (N2KernelIndex (2+1) → k[X])),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords out = some input ∧
      run D hsep h3 tp row alternateMarkedRoot input = some r ∧
      DenseReducedN4Leading.solve F (2 : k) input = some selected ∧
      (r.numerator,r.denominator) = wrapParts D hsep h3 row.target
        (n4CoeffPositivePower σ row.target
          (n4ChosenBaseCoefficients (postFirstN4Pack D hsep tp row) selected.1) 2) ∧
      Algebra.norm Kb (r.unit : Lf) = G ∧ r.denominator ≠ 0 ∧
      ι r.numerator = ι r.denominator * (r.unit : Lf) ∧
      let Z := postNormOrbitMaximum D (W-divD r.unit)
      (∀ x : B, x ∈ effectiveAffineIdeal (roundedOrbitExponents Z) ↔
        ∀ j : J, firstRoundedNumeratorPrefix D r.numerator j.val * x ∈
          (Ideal.span {firstRoundedNumeratorPrefix D r.denominator j.val}) * carriedNormPrefixIdeal D I j.val) ∧
      effectiveAffineIdeal (roundedOrbitExponents r.next) =
        effectiveAffineIdeal (roundedOrbitExponents Z) * (markedAffineCenter hsep 0 ht).asIdeal^(padding Z) := by
  obtain ⟨_,out,input,row,_,_,hrun,hRoots,hG,_,hReady,hIn,hLead,hW,hSel,hM⟩ :=
    DenseReducedN4LeadingF7.issued_leading_mount
  have hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2 := hIn ▸ hW
  have hmatrix : ∀ sb i : J × J, denseCertificatePolynomial (input.finite.finite sb i) =
      postFirstN4FiniteFrame D hsep tp hp row sb i := hIn ▸ hM
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨next,h,_,hStep,⟨u,y,hsel,_⟩,_,hnorm,_,_,_,_,_⟩ :=
    runPostFirstNormStep_exact D hsep h3 tp hp (by decide : Odd (2+1)) hsplit F_prod hinj alternateMarkedRoot row
  change postFirstBoundedSelected D hsep tp hp row = some (u,y) at hsel
  have hj : D.zeta = (2 : k) := rfl
  have hSolve : DenseReducedN4Leading.solve F D.zeta input = some (u,y) := (hj ▸ hSel).trans hsel
  have hcyc := DenseReducedN4Leading.solveStep_on_return D hsep h3 W tp hp row input alternateMarkedRoot
    hwidth hmatrix hLead u y hSolve
  have hsv := (run_value D hsep h3 tp row alternateMarkedRoot input).trans (hcyc.trans hStep)
  obtain ⟨r,hr,hEq⟩ := Option.map_eq_some_iff.mp hsv
  have hunit : r.unit = h := congrArg Prod.snd hEq
  obtain ⟨selected,hChosen,hParts,hDen,hCross,_⟩ := run_parts D hsep h3 tp row alternateMarkedRoot input r hr
  have hRefresh := returned_refresh D hsep h3 tp row alternateMarkedRoot input r hr wAffine I rfl
  have hNorm : Algebra.norm Kb (r.unit : Lf) = G := by
    rw [hunit]
    exact hnorm.trans hG
  exact ⟨out,input,row,r,selected,hrun,hRoots,hReady,hr,(by simpa only [hj] using hChosen),
    hParts,hNorm,hDen,hCross,hRefresh⟩

end
end PrimeFieldFactorization.RiemannRoch.DenseN4RefreshF7
