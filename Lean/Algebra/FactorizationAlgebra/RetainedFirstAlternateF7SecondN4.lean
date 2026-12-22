module

public import FactorizationAlgebra.RetainedFirstAlternateF7Target
public import FactorizationAlgebra.RetainedCubicReceivedN4

/-! A genuinely reached second N4 call in the same alternate F7 cubic
fixture. The normalized Hasse target, marked root table, dense finite
matrix, selected vector and received unit are bound to one execution. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateSecondN4Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateSecondN4Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateSecondN4Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateSecondN4Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial
local notation "W" => alternateRoundedSigned
local notation "T" => nextNormTargetFromReached D hsep h3 0 ht W
local notation "I∞" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "frow" => roundedHasseDense F
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

theorem alternateNextNormPolynomial_marks (j : Fin 3) :
    alternateNextNormPolynomial.eval (tp j) = (![1,1,6] : Fin 3 → k) j := by
  simp only [alternateNextNormPolynomial,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat]
  fin_cases j <;> decide

/-- This is the second target, not the first [1,6,1] root table.
It uses the same original [0,1,6] ordering and existing complete port. -/
theorem alternateSecondRootTable {w : ℕ} (target : DenseMaskRow k w)
    (htarget : φ target = alternateNextNormPolynomial) :
    runRoundedBranchRootTable alternatePort target 0 tp = some #v[1,1,6] := by
  apply (roundedBranchRootTable_some_iff _ _ _ _ _).mpr
  intro j
  unfold runRoundedBranchRoot
  rw [denseMarkedHasse_exact,htarget,taylor_coeff_zero,alternateNextNormPolynomial_marks j]
  fin_cases j <;> decide

theorem alternateSecondNormPromise :
    ∃ (E' : V) (b : Lfˣ),
      W = divD b + (E'-deckD E') ∧
        Algebra.norm Kb (b : Lf) = algebraMap k[X] Kb alternateNextNormPolynomial := by
  refine ⟨alternateNextInfinityFrame,alternateVectorUnit,?_,alternateVector_exact_norm⟩
  have H := alternateNextInfinityFrame_exact
  change alternateNextInfinityFrame-deckD alternateNextInfinityFrame = E₀ at H
  exact congrArg (fun v => divD alternateVectorUnit+v) H.symm

private theorem targetFiniteFrame
    (p : ∀ b : J, CubicNormGradeGeometry D hsep W b)
    {G : Kb} (source : ∀ j, MarkedBranchSource F (2+1) G (tp j))
    (row : PostFirstNormRows (n := 2) D hsep tp W)
    (hCols : ∀ i : J × J, normCRT_reducedCols (n := 2) D W hsep row.basis i = (p i.1).column i.2)
    (hG : row.target = G) (hSource : ∀ j, (hG ▸ row.source j) = source j) :
    postFirstN4FiniteFrame (n := 2) D hsep tp hp row =
      branchSourceCRTFrame tp source hp hsep D.zeta D.zeta_pow_eq_one (cubicRoundedCRTPack D hsep p) := by
  have hPack : postFirstN4Pack (n := 2) D hsep tp row = cubicRoundedCRTPack D hsep p := by
    unfold postFirstN4Pack cubicRoundedCRTPack
    rw [funext hCols]
  unfold postFirstN4FiniteFrame
  rw [hPack]
  cases hG
  have H : row.source = source := funext fun j => hSource j
  rw [H]

private theorem sourceTransportFields {G H : Kb} {t : k} (e : G = H)
    (source : MarkedBranchSource F (2+1) G t) :
    let transported : MarkedBranchSource F (2+1) H t := e ▸ source
    transported.w = source.w ∧ transported.residueRoot = source.residueRoot := by
  cases e
  exact ⟨rfl,rfl⟩

private theorem alternateIssued_padding (u : Lfˣ)
    (hu : (u : Lf) = (a : Lf)*σ alternateVector/alternateVector)
    (ker : _) (hker : runFirstRoundedIssuedKernel D hsep h3 0 u = some ker) :
    firstRoundedPivotPadding (2+1) ker.pivots = 0 := by
  let A := W+I∞
  have hfinite (j : J) : A (.inr j) = 0 := by
    change (W+I∞ : V) (.inr j) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    decide
  have hUfinite := roundedTarget_fromAdaptedFinite D hsep 0 ht u A hfinite
    (alternateRounded_lambda u hu)
  obtain ⟨_,hr,_,_,_,_,_⟩ := firstRoundedIssuedKernel_pivotPacket D hsep h3 0 ht u ker hker hUfinite
  obtain ⟨_,hpad,_⟩ := alternateRounded_exact u hu
  have H := hr.trans hpad
  exact_mod_cast H

set_option maxHeartbeats 1300000 in
/-- The issued finite matrix enters the reference polynomial solve
literally. Its selected vector goes straight to the N4 receiver (no
second solve). The resulting unit and next divisor are those of the
unchanged regular post-first step at the same original mark. -/
theorem alternateFirstIssued_actualSecondN4 :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some first ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      (first.unit : Lf) = (a : Lf)*σ alternateVector/alternateVector ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 first.unit = some ker ∧
        firstRoundedPivotPadding (2+1) ker.pivots = 0 ∧
        let S₀ := firstRoundedShiftedRows D hsep h3 0 first.unit ker
        let S := {i // S₀ i ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ g : J, CubicNormGradeGeometry D hsep W g),
          (∀ i : J, (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (S₀ (e i).val)) ∧
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          (∀ j : J, (p 0).column j = cubicGradeZeroColumn (F := F) j ∧
            (p 1).column j = issuedMergeTraceAdjColumn D h3 hsep.squarefree (-W) b j ∧
            (p 2).column j = cubicGradeTwoColumn D G (b j).val) ∧
          ∃ (s : DenseMaskRow k (G.natDegree+1)),
            readRoundedHasseTarget frow (roundedHasseDense G) 0 0 = some s ∧ φ s = alternateNextNormPolynomial ∧
            ∃ (row : PostFirstNormRows (n := 2) D hsep tp W) (out : CubicReceivedNormResult F 3 (F.natDegree+1)),
              (∀ j, (row.source j).w = 0 ∧ (row.source j).residueRoot = (#v[1,1,6] : Vector k 3)[j.val]) ∧
              (∀ i : J × J, normCRT_reducedCols (n := 2) D W hsep row.basis i = (p i.1).column i.2 ∧
                row.width i = (p i.1).width i.2) ∧
              row.target = algebraMap k[X] Kb alternateNextNormPolynomial ∧ out.roots = #v[1,1,6] ∧
              runRoundedBranchCRT alternatePort frow s 0 tp (cubicRootFreeBranchTable D hsep frow tp 0 0 p) =
                some (out.roots,out.finite) ∧
              (∀ sb i, φ (out.finite sb i) = postFirstN4FiniteFrame (n := 2) D hsep tp hp row sb i) ∧
              solveCubicReceivedRows D hsep tp row out.finite = some (out.u,out.y) ∧
              consumePostFirstReceivedStep (n := 2) D hsep h3 tp row alternateMarkedRoot out.u = some (out.next,out.unit) ∧
              runCubicRoundedReceivedN4 D hsep h3 tp row alternatePort frow s alternateMarkedRoot
                (cubicRootFreeBranchTable D hsep frow tp 0 0 p) = some out ∧
              runPostFirstNormStep (n := 2) D hsep h3 tp hp alternateMarkedRoot row = some (out.next,out.unit) ∧
              (out.unit : Lf) = n4WrapRead σ row.target
                (n4CoeffPositivePower σ row.target (n4ChosenBaseCoefficients (postFirstN4Pack (n := 2) D hsep tp row) out.u) 2) ∧
              Algebra.norm Kb (out.unit : Lf) = algebraMap k[X] Kb alternateNextNormPolynomial ∧
              W = λ₀ out.next + divD out.unit ∧ PostFirstUniform (n := 2) out.next := by
  obtain ⟨first,hfirst,hRun,hRoots,hu,_,_⟩ := alternateFirstIssued_exactRound
  have hPromise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  have hv : 1 < F.natDegree+1 := by rw [hd]; decide
  obtain ⟨ker,hker,e,b,p,hb,hpCols,s,hs,hTarget,contract⟩ :=
    runFirstMarkPostNorm_cubicRoundedCRT D hsep h3 alternatePort alternatePort tp F_prod hp
      alternateMarkedRoot frow (roundedHasseDense_exact F) hv (by decide : 1 ≤ 1) hsplit hPromise first W hRun
  let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
  let r := firstRoundedPivotPadding (2+1) ker.pivots
  have hpad : r = 0 := alternateIssued_padding first.unit hu ker hker
  change readRoundedHasseTarget frow (roundedHasseDense G) 0 r = some s at hs
  rw [hpad] at hs
  change algebraMap k[X] Kb (φ s) = T at hTarget
  have hT := alternateRounded_exactTarget first.unit hu
  have hsPoly : φ s = alternateNextNormPolynomial :=
    (FaithfulSMul.algebraMap_injective k[X] Kb) (hTarget.trans hT)
  have hc : CubicRoundedCRTContract D hsep frow s 0 tp 0 hp
      (cubicBranch_originalRoot tp F_prod) alternatePort W p T := by
    change CubicRoundedCRTContract D hsep frow s 0 tp r hp
      (cubicBranch_originalRoot tp F_prod) alternatePort W p T at contract
    rwa [hpad] at contract
  let roots : Vector k 3 := #v[1,1,6]
  have hAdmission := alternateSecondRootTable s hsPoly
  let src := roundedSourceOfReturnedTable T s 0 tp 0 (cubicBranch_originalRoot tp F_prod)
    alternatePort hc.scalars roots hAdmission
  obtain ⟨M,hCRT,hM,hEval⟩ := hc.accepts roots hAdmission
  have hPN : ∃ (E' : V) (b : Lfˣ),
      W = divD b + (E'-deckD E') ∧ Algebra.norm Kb (b : Lf) = T := by
    rw [hT]
    exact alternateSecondNormPromise
  obtain ⟨row,hCols,hWidths,hGt,hSource⟩ := cubicReceivedRows_exact D hsep tp p T src hPN
  have hF := targetFiniteFrame p src row hCols hGt hSource
  have hMatrix (sb i : J × J) : φ (M sb i) = postFirstN4FiniteFrame (n := 2) D hsep tp hp row sb i := by
    rw [hF]
    exact hM sb i
  have hInj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨W₂,h,hN4,hStep,⟨u,y,hSolve,hWrap⟩,_,hNorm,_,hSigned,hUniform,_,_⟩ :=
    runPostFirstNormStep_exact (n := 2) D hsep h3 tp hp (by decide : Odd (2+1)) hsplit F_prod hInj alternateMarkedRoot row
  have hRef : postFirstBoundedSelected (n := 2) D hsep tp hp row = some (u,y) := hSolve
  have hSolveDense := (solveCubicReceivedRows_eq D hsep tp hp row M hMatrix).trans hRef
  have hReceived := (consumePostFirstReceivedStep_eq (n := 2) D hsep h3 tp hp row alternateMarkedRoot u y hRef).trans hStep
  let out : CubicReceivedNormResult F 3 (F.natDegree+1) := ⟨roots,M,u,y,W₂,h⟩
  have hRootSource (j : Fin 3) :
      (row.source j).w = 0 ∧ (row.source j).residueRoot = roots[j.val] := by
    have H := hSource j
    have hw : (src j).w = 0 := by
      change roundedBranchWeight 0 (tp j) 0 = 0
      unfold roundedBranchWeight
      split <;> rfl
    have hr : (src j).residueRoot = roots[j.val] := rfl
    obtain ⟨eh,er⟩ := sourceTransportFields hGt (row.source j)
    exact ⟨eh.symm.trans ((congrArg (fun x => x.w) H).trans hw),
      er.symm.trans ((congrArg (fun x => x.residueRoot) H).trans hr)⟩
  have hWrap' : (h : Lf) = n4WrapRead σ row.target
      (n4CoeffPositivePower σ row.target (n4ChosenBaseCoefficients (postFirstN4Pack (n := 2) D hsep tp row) u) 2) := hWrap
  refine ⟨first,hfirst,hRun,hRoots,hu,ker,hker,hpad,e,b,p,hb,hpCols,s,hs,hsPoly,
    row,out,hRootSource,fun i => ⟨hCols i,hWidths i⟩,hGt.trans hT,rfl,hCRT,hMatrix,
    hSolveDense,hReceived,?_,hStep,hWrap',hNorm.trans (hGt.trans hT),hSigned,hUniform⟩
  exact runCubicRoundedReceivedN4_read D hsep h3 tp row alternatePort frow s alternateMarkedRoot
    (cubicRootFreeBranchTable D hsep frow tp 0 0 p) out hCRT hSolveDense hReceived

end
end PrimeFieldFactorization.FirstAlternateF7
