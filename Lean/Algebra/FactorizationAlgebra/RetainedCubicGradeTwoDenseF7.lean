module

public import FactorizationAlgebra.RetainedCubicGradeTwoDenseCaller
public import FactorizationAlgebra.RetainedFirstAlternateF7SecondN4

/-! The changed grade-two bank reads the survivors of the very same
alternate F7 issued run and the monic gcd of its very same columns.
All guarded slots, the admitted matrix, selection and returned
second unit remain those of the genuine unmodified trace. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance gradeTwoDenseF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance gradeTwoDenseF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance gradeTwoDenseF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance gradeTwoDenseF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial
local notation "W" => alternateRoundedSigned
local notation "frow" => roundedHasseDense F
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem gradeTwoDenseF7_sameGcd (b : PreparedMergeBasis (-W)) :
    roundedCubicOrbitGcd D hsep h3 (fun i : J => (b i).val) =
      normalize alternateNextNormPolynomial := by
  let I := correctedAffineIdeal (-preparedPrincipalFinite (-W))
  have hProd : I*retainedDeckIdeal D I*retainedDeckIdeal D (retainedDeckIdeal D I) =
      Ideal.span {algebraMap k[X] B alternateNextNormPolynomial} := by
    rw [show I = _ from roundedTraceInput_ideal W wAffine,roundedCubicOrbitIdeal D rfl W wAffine]
    exact roundedOrbit_principalIdeal D _ _ alternateNextNormPolynomial_ne_zero
      (roundedOrbitPrefix_finite_nonnegative D W wAffine _) alternateRounded_fullOrbit
  exact roundedCubicOrbitGcd_exact D hsep h3 _ I _ (cubicGradeTwo_integralBasis_span W b) hProd

set_option maxHeartbeats 1300000 in
/-- The selected second call is unchanged, with the new grade-two bank
constructed only from the actual first-stage survivor rows and that
run's monic gcd. Neither the matrix, selected vector, nor the wrapped
unit is replaced by another witness. -/
theorem alternateFirstIssued_actualSecondN4_gradeTwoDense :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some first ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 first.unit = some ker ∧
        let R := firstRoundedShiftedRows D hsep h3 0 first.unit ker
        let S := {i // R i ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ g : J, CubicNormGradeGeometry D hsep W g),
          let rows := fun i : J => R (e i).val
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          (∀ i : J, (b i).val = (β).equivFun.symm (rows i)) ∧ G.Monic ∧
          ∃ (target : DenseMaskRow k (G.natDegree+1)),
            readRoundedHasseTarget frow (roundedHasseDense G) 0 0 = some target ∧
            φ target = alternateNextNormPolynomial ∧
            ∃ (row : PostFirstNormRows (n := 2) D hsep tp W)
              (out : CubicReceivedNormResult F 3 (F.natDegree+1)),
              let old := cubicRootFreeBranchTable D hsep frow tp 0 0 p
              let new := cubicGradeTwoDenseTable D.zeta frow G rows
                (cubicRootFreeBranchFractions D hsep p) tp 0 0
              out.roots = #v[1,1,6] ∧ new = old ∧
              runRoundedBranchCRT alternatePort frow target 0 tp new = some (out.roots,out.finite) ∧
              (∀ sb i, φ (out.finite sb i) = postFirstN4FiniteFrame (n := 2) D hsep tp hp row sb i) ∧
              solveCubicReceivedRows D hsep tp row out.finite = some (out.u,out.y) ∧
              consumePostFirstReceivedStep (n := 2) D hsep h3 tp row alternateMarkedRoot out.u =
                some (out.next,out.unit) ∧
              runCubicRoundedReceivedN4 D hsep h3 tp row alternatePort frow target alternateMarkedRoot old =
                some out ∧
              runCubicRoundedReceivedN4 D hsep h3 tp row alternatePort frow target alternateMarkedRoot new =
                some out := by
  obtain ⟨first,hfirst,hRun,hRoots,_,ker,hker,_,e,b,p,hb,hpCols,target,hRead,hTarget,
    row,out,_,_,_,hRoots₂,hCRT,hMatrix,hSolve,hReceived,hRun₂,_,_,_,_,_⟩ :=
    alternateFirstIssued_actualSecondN4
  let R := firstRoundedShiftedRows D hsep h3 0 first.unit ker
  let rows := fun i : J => R (e i).val
  let G := roundedCubicOrbitGcd D hsep h3 (fun i : J => (b i).val)
  have hg : G.Monic := by
    unfold G
    rw [gradeTwoDenseF7_sameGcd b]
    exact monic_normalize alternateNextNormPolynomial_ne_zero
  have H := runCubicRoundedReceivedN4_gradeTwoDense_read D hsep h3 frow (roundedHasseDense_exact F)
    tp hp (cubicBranch_originalRoot tp F_prod) alternateMarkedRoot 0 p b G hg rows hb
    (fun i => (hpCols i).2.2) row alternatePort target out hCRT hSolve hReceived
  exact ⟨first,hfirst,hRun,hRoots,ker,hker,e,b,p,hb,hg,target,hRead,hTarget,row,out,
    hRoots₂,H.1,H.2.1,hMatrix,hSolve,hReceived,hRun₂,H.2.2⟩


end

local instance gradeTwoDenseF7ControlPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

def gradeTwoDenseF7Control : DenseMarkedBranchColumn k 3 :=
  let f : DenseMaskRow k 4 := ![0,6,0,1]
  cubicGradeTwoDenseWithRows 2 f (cubicGradeTwoDenseDenRows f (![1] : DenseMaskRow k 1))
    (fun _ => 1) (fun i _ => (![0,0,1] : Fin 3 → k) i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 850000 in
/-- An independent numerical fold/guard test on the same cubic chart:
the selected Y² row folds to the scalar 3, while changing the signed
weight makes its indicated Laurent coefficient fail the pole guard.
This test is not a claim about a returned survivor's individual cells. -/
theorem gradeTwoDenseF7_foldGuard :
    (denseBranchColumnResidue gradeTwoDenseF7Control 0 0 2 1 6 0 2 = some 3) ∧
    (denseBranchColumnResidue gradeTwoDenseF7Control 0 (-2) 2 1 6 1 2 = none) := by
  have hi : (((2+1 : ℕ) : k)⁻¹) = 5 :=
    inv_eq_of_mul_eq_one_right (by decide : ((2+1 : ℕ) : k) * 5 = 1)
  have hc : (((2+1 : ℕ) : k)⁻¹)*(2 : k)^4 = 3 := by rw [hi]; decide
  have Hnum : gradeTwoDenseF7Control.num 0 = fun l =>
      (3 : k)*denseAffineConvolution (![0,6,0,1] : DenseMaskRow k 4) (![1] : DenseMaskRow k 1) l.val := by
    funext l
    simp only [gradeTwoDenseF7Control,cubicGradeTwoDenseWithRows,Matrix.cons_val_zero,hc]
    let ℓ : Fin (4+Finset.univ.sup (fun _ : Fin 3 => (1 : ℕ))) := l
    have H : (fun (_ : Fin 1) => (![0,0,1] : Fin 3 → k) 2) = (![1] : Fin 1 → k) := by
      funext j
      fin_cases j
      decide
    exact (denseMaskFreeze_apply (fun j => (3 : k)*denseAffineConvolution
      (![0,6,0,1] : DenseMaskRow k 4) (fun _ : Fin 1 => (![0,0,1] : Fin 3 → k) 2) j.val) ℓ).trans
      (by rw [H])
  have ha : denseBranchFirstHasse gradeTwoDenseF7Control.den 0 = some 1 := by decide
  have hb : denseBranchBelowZero (gradeTwoDenseF7Control.num 0) 0 1 = true := by rw [Hnum]; decide
  have hn : denseMarkedHasse (gradeTwoDenseF7Control.num 0) 0 1 = 4 := by rw [Hnum]; decide
  have hd : denseMarkedHasse gradeTwoDenseF7Control.den 0 1 = 6 := by decide
  constructor
  · have hExp : denseBranchRowExponent 0 (0 : Fin 3) 2 = (0,0) := by decide
    unfold denseBranchColumnResidue
    rw [hExp]
    change denseBranchResidue (gradeTwoDenseF7Control.num 0) gradeTwoDenseF7Control.den
      (0 : k) 0 ((2 : k)^(0 : ℤ)) 1 6 2 = some 3
    unfold denseBranchResidue
    change (denseBranchFirstHasse gradeTwoDenseF7Control.den 0).bind _ = _
    rw [ha,Option.bind_some,zpow_zero]
    change (if (1 : ℤ) < 0 then some 0 else
      if denseBranchBelowZero (gradeTwoDenseF7Control.num 0) 0 1 then
        some (1*(1 : k)^2*(6 : k)^(0 : ℤ)*denseMarkedHasse (gradeTwoDenseF7Control.num 0) 0 1 /
          denseMarkedHasse gradeTwoDenseF7Control.den 0 1) else none) = some 3
    rw [ite_eq_right (by decide : ¬ (1 : ℤ) < 0),ite_eq_left hb,hn,hd]
    apply congrArg some
    exact (div_eq_iff (by decide : (6 : k) ≠ 0)).mpr (by decide)
  · have hExp : denseBranchRowExponent (-2) (1 : Fin 3) 2 = (0,-1) := by decide
    unfold denseBranchColumnResidue
    rw [hExp]
    unfold denseBranchResidue
    change (denseBranchFirstHasse gradeTwoDenseF7Control.den 0).bind _ = _
    rw [ha,Option.bind_some]
    have hb' : ¬ denseBranchBelowZero (gradeTwoDenseF7Control.num 0) 0 2 = true := by rw [Hnum]; decide
    change (if (2 : ℤ) < 0 then some 0 else
      if denseBranchBelowZero (gradeTwoDenseF7Control.num 0) 0 2 = true then _ else none) = none
    rw [ite_eq_right (by decide : ¬ (2 : ℤ) < 0),ite_eq_right hb']

end PrimeFieldFactorization.FirstAlternateF7
