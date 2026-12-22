module

public import FactorizationAlgebra.RetainedSignedOuterReducedMerge
public import FactorizationAlgebra.RetainedSignedOuterDenominatorCursorF7
meta import FactorizationAlgebra.RetainedSignedOuterReducedMerge
meta import FactorizationAlgebra.RetainedSignedOuterDenominatorCursor
meta import FactorizationAlgebra.RetainedSignedOuterSeedF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! On the original doubled ramified mark the exact received NS is
X², but the canonical signed denominator d is 1. The actual
reduced JT bank must be divided by NS to reach the whole ring. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReducedMergeF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterReducedMerge
open SignedOuterSeedF7 (doubleRows)
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterReducedF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterReducedF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterReducedF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterReducedF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "A" => k[X]
local notation "W₂" => signedOuterMarkDoubleF7
local notation "M₀" => postNormMark hsep 0 ht
local notation "IA" => DensePivotIdealF7.I
local notation "φ" => denseCertificatePolynomial
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)
local notation "value" => signedOuterDenseColumn (β)

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

/-- The actual first alternate F7 returned W and raw columns enter
the revised finite preparer, with no replacement I or cached prefix. -/
theorem first_issued_prepared_basis :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,alternateRoundedSigned) ∧ out.roots = #v[1,6,1] ∧
      ∃ (m : Packet k (2+1) _ _), consume fRows ζ left weights
        (SignedOuterDenominatorCursor.cache fRows ζ left weights)
        (SignedOuterCursor.run fRows ζ left weights) = some m ∧
        (∀ i j, rem m i j = (fun _ => 0)) ∧
        ∃ b : PreparedMergeBasis (alternateRoundedSigned - deckD alternateRoundedSigned),
          ∀ i, (b i).val = value (quotient m) i := by
  obtain ⟨out,_,hc,hr,_,_,_⟩ := alternateFirstIssued_exactRound
  have hW (p : P) : 0 ≤ alternateRoundedSigned (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨_,_,_,_,_,_,m,_,_,_,hm,hzero,_,_,hb⟩ := consume_exact D hsep h3
    hp hsplit IA alternateRoundedSigned rfl hW left ha weights fRows fRows_exact
    (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
    (SignedOuterCursor.run fRows ζ left weights) rfl
  exact ⟨out,hc,hr,m,hm,hzero,hb⟩

private theorem double_nonnegative (p : P) : 0 ≤ W₂ (.inl p) := by
  classical
  unfold signedOuterMarkDoubleF7
  rw [smul_apply,postNormMark,Finsupp.single_apply,zsmul_eq_mul]
  split <;> positivity

private theorem double_ideal :
    effectiveAffineIdeal (roundedOrbitExponents W₂) = p₀.asIdeal^2 := by
  have H := roundedOrbitExponents_add_mark hsep 0 ht (0 : V) le_rfl 2
  have H₀ : roundedOrbitExponents (0 : V) = 0 := by ext p; rfl
  rw [zero_add,H₀,zero_add] at H
  change effectiveAffineIdeal (roundedOrbitExponents (((2 : ℕ) : ℤ) • M₀)) = _
  rw [H,effectiveAffineIdeal_single_exponent]
  rfl

private theorem double_span :
    Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = (p₀.asIdeal^2).restrictScalars A := by
  have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (doubleRows i)) =
      firstRoundedMarkedPowerColumn D hsep h3 0 2 i := by
    apply (β).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact (firstRoundedMarkedPowerColumn_dense D hsep h3 0 2 j i).symm
  rw [funext H]
  exact firstRoundedMarkedPowerColumns_span D hsep h3 0 ht 2

private theorem double_correctedIdeal :
    correctedAffineIdeal (signedOuterFiniteInput D W₂) = ⊤ := by
  have hfix : deckD W₂ = W₂ := by
    unfold signedOuterMarkDoubleF7
    rw [map_zsmul,postNormMark_deck]
  have HW : signedOuterFiniteInput D W₂ = 0 := by
    ext p
    rw [signedOuterFiniteInput_apply,hfix,sub_self,zero_apply]
  have hden : affineNegativeDenominator (F := F) (q := (2+1)) 0 = 1 := by
    simp [affineNegativeDenominator,affineBaseDenominator]
  have H : correctedAffineExponent (F := F) (q := (2+1)) 0 = 0 := by
    ext p
    have E := correctedAffineExponent_eq (F := F) (q := (2+1)) 0 p
    rw [hden,map_one,zero_apply,add_zero] at E
    have H₀ : coverAffinePrincipalCoeff F (2+1) (1 : Lf) p = 0 := by
      unfold coverAffinePrincipalCoeff
      simp
    rw [H₀] at E
    simpa only [zero_apply] using (show correctedAffineExponent (F := F) (q := (2+1)) 0 p = 0 by
      exact_mod_cast E)
  rw [HW]
  simp [correctedAffineIdeal,H,effectiveAffineIdeal]

private theorem span_Xsq_ne_top : pspan ((X : A)^2) ≠ ⊤ := by
  intro h
  have H : pspan ((X : A)^2) = pspan (1 : A) := by simpa only [map_one,Ideal.span_singleton_one] using h
  have E := congrArg (fun I : Ideal B =>
    Submodule.map (roundedCubicOrbitRowZero D hsep h3) (I.restrictScalars A)) H
  change Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap A B ((X : A)^2)}).restrictScalars A) =
    Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap A B (1 : A)}).restrictScalars A) at E
  rw [roundedCubicOrbitRowZero_map_principal,roundedCubicOrbitRowZero_map_principal,
    Ideal.span_singleton_one] at E
  exact (not_isUnit_of_degree_pos ((X : A)^2) (by simp))
    (Ideal.span_singleton_eq_top.mp (SetLike.coe_injective (congrArg (fun t : Submodule A A => (t : Set A)) E)))

set_option maxHeartbeats 1300000 in
/-- The same received doubled-mark replies show the correct quotient
basis in C=top. The raw JT is the proper ideal (X²), so using the
earlier signed denominator d=1 would leave the wrong ideal. -/
theorem double_mark_prepared_basis :
    let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
    ∃ out den,
      consume fRows ζ doubleRows weights (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights)
        (SignedOuterCursor.run fRows ζ doubleRows weights) = some out ∧
      SignedOuterDenominatorCursor.consume fRows ζ doubleRows
        (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights)
        (SignedOuterCursor.run fRows ζ doubleRows weights) = some den ∧
      φ den.denominator = 1 ∧
      retainedDeckIdeal D I₀ * retainedDeckIdeal D (carriedNormPrefixIdeal D I₀ 2) = pspan ((X : A)^2) ∧
      pspan ((X : A)^2) ≠ correctedAffineIdeal (signedOuterFiniteInput D W₂) ∧
      correctedAffineIdeal (signedOuterFiniteInput D W₂) = ⊤ ∧
      (∀ i j, rem out i j = (fun _ => 0)) ∧
      (∀ i, algebraMap A B ((X : A)^2) * value (quotient out) i =
        (β).equivFun.symm (DensePivotIdeal.bankColumn out.product i)) ∧
      (∀ i, ShiftPivot weights (DensePivotCancel.reveal (quotient out i)) i) ∧
      ∃ b : PreparedMergeBasis (W₂-deckD W₂), ∀ i, (b i).val = value (quotient out) i := by
  dsimp only
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  have ha : Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = I₀.restrictScalars A := by
    rw [show I₀ = p₀.asIdeal^2 from double_ideal]
    exact double_span
  obtain ⟨_,_,_,_,_,_,out,_,hcs,_,hout,hzero,hback,hpivot,hb⟩ := consume_exact D hsep h3
    hp hsplit I₀ W₂ rfl double_nonnegative doubleRows ha weights fRows fRows_exact
    (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights) rfl
    (SignedOuterCursor.run fRows ζ doubleRows weights) rfl
  obtain ⟨t,c,p,spare,den,hr,hden,_,hNS,hdone,_⟩ :=
    SignedOuterDenominatorCursorF7.double_mark_denominator
  have E := (SignedOuterCursor.Outcome.done.inj (hcs.symm.trans hr)).2.2.2.2
  obtain ⟨t',c',p',spare',_,_,_,hr',hm',hNS'⟩ :=
    SignedOuterCursor.run_exact D hsep h3 hp.two_le hsplit I₀ W₂ rfl double_nonnegative doubleRows
      ha weights fRows fRows_exact
  have E' := (SignedOuterCursor.Outcome.done.inj (hr'.symm.trans hr)).2.2.2.2
  rw [E',hNS] at hNS'
  have Hprod := signedOuter_cachedProduct_eq D hsep h3 hp hsplit I₀ W₂ rfl double_nonnegative
    ((X : A)^2) (monic_X.pow _) hNS'
  rw [double_correctedIdeal,Ideal.mul_top] at Hprod
  refine ⟨out,den,hout,hden,hdone,Hprod,
    by rw [double_correctedIdeal]; exact span_Xsq_ne_top,double_correctedIdeal,hzero,?_,hpivot,hb⟩
  intro i
  have H := hback i
  rw [E,hNS] at H
  exact H

end

/-- Bounded interpreter control on the actual cached marked and
subsequently reduced JT banks. It feeds the proven X² as a literal
word to the existing divider and contrasts the wrong d=1. The
kernel theorem above binds the actual earlier reply's word. -/
def observed : Option (Nat × List Nat × List Nat × List Nat) := do
  let .done p _ := SignedOuterDenominatorCursor.cache fRows (2 : k) doubleRows weights | none
  let .done t _ := runProduct fRows (2 : k) doubleRows p weights | none
  let row := SignedOuterSeed.rows t 0 0
  let coefficients := List.ofFn (fun j => (row j).val)
  if !(coefficients.drop 4).all (· == 0) then none else
  let r := SignedOuterDenominatorCursor.padRow row 4
  let yes := SignedOuterDenominatorCursor.divideIssued r (![0,0,1] : DenseMaskRow k 3)
  let no := SignedOuterDenominatorCursor.divideIssued r (![1] : DenseMaskRow k 1)
  pure (t.loaded,List.ofFn (fun j : Fin 4 => (denseCertificateRead yes.1 j.val).val),
    List.ofFn (fun j : Fin 4 => (denseCertificateRead yes.2 j.val).val),
    List.ofFn (fun j : Fin 4 => (denseCertificateRead no.1 j.val).val))

#eval show IO Unit from do
  let got := observed
  let ok := match got with
    | some (9, [a,0,0,0], [0,0,0,0], [0,0,b,0]) => a != 0 && a == b
    | _ => false
  if !ok then throw (IO.userError ("reduced JT divider smoke differs: " ++ reprStr got))
  IO.println (repr got)

end PrimeFieldFactorization.RiemannRoch.SignedOuterReducedMergeF7
