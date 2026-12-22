module

public import FactorizationAlgebra.RetainedSignedOuterDenominatorCursor
public import FactorizationAlgebra.RetainedSignedOuterCursorF7
public import FactorizationAlgebra.RetainedSignedOuterIdealF7
meta import FactorizationAlgebra.RetainedSignedOuterDenominatorCursor
meta import FactorizationAlgebra.RetainedSignedOuterSeedF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The doubled original ramified mark yields two nonconstant
monic words, both X², and an exact quotient one. The distinct real
alternate first return also feeds the same two-reply consumer. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenominatorCursorF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterDenominatorCursor
open SignedOuterSeedF7 (doubleRows)
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterDenominatorF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterDenominatorF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterDenominatorF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterDenominatorF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "A" => k[X]
local notation "W₂" => signedOuterMarkDoubleF7
local notation "M₀" => postNormMark hsep 0 ht
local notation "IA" => DensePivotIdealF7.I
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I
local notation "φ" => denseCertificatePolynomial
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem monic_of_sameIdeal (a b : A) (ha : a.Monic) (hb : b.Monic)
    (h : pspan a = pspan b) : a = b := by
  have H := congrArg (fun I : Ideal B =>
    Submodule.map (roundedCubicOrbitRowZero D hsep h3) (I.restrictScalars A)) h
  change Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap A B a}).restrictScalars A) =
    Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap A B b}).restrictScalars A) at H
  rw [roundedCubicOrbitRowZero_map_principal,roundedCubicOrbitRowZero_map_principal] at H
  exact eq_of_monic_of_associated ha hb (Ideal.span_singleton_eq_span_singleton.mp
    (SetLike.coe_injective (congrArg (fun t : Submodule A A => (t : Set A)) H)))

/-- The actual first alternate return supplies the same raw left
rows and exact NI of the real first rounded W, not chosen mock
orbit data. Its denominator is the canonical signed one. -/
theorem first_issued_denominator :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,alternateRoundedSigned) ∧ out.roots = #v[1,6,1] ∧
      ∃ (d : Packet k _ _), consume fRows ζ left (cache fRows ζ left weights)
        (SignedOuterCursor.run fRows ζ left weights) = some d ∧
        φ d.wordI = normalize alternateNextNormPolynomial ∧
        φ d.denominator = affineNegativeDenominator (signedOuterFiniteInput D alternateRoundedSigned) ∧
        d.remainder = (fun _ => 0) := by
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
  obtain ⟨p,c,t,f,r,sp,d,hci,hcs,hout,_,hm,hni,hd,hzero⟩ := consume_exact D hsep h3
    hp hsplit IA alternateRoundedSigned rfl hW left ha weights fRows fRows_exact
    (cache fRows ζ left weights) rfl (SignedOuterCursor.run fRows ζ left weights) rfl
  have hN := alternateNextNormPolynomial_ne_zero
  have hG := alternateRounded_fullOrbit
  have hNI : carriedNormPrefixIdeal D IA 3 = pspan (normalize alternateNextNormPolynomial) := by
    rw [carriedNormPrefixIdeal_exact D IA _ rfl hW,
      roundedOrbit_principalIdeal D _ _ hN (roundedOrbitPrefix_finite_nonnegative D _ hW 3) hG]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.map (algebraMap A B) (normalize_associated _).symm)
  exact ⟨out,hc,hr,d,hout,monic_of_sameIdeal _ _ hm (monic_normalize hN) (hni.symm.trans hNI),hd,hzero⟩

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

set_option maxHeartbeats 1000000 in
/-- Two genuinely executed nonunit orbit words, both X². The same
returned NI/NS has exact quotient one and every remainder cell zero.
This identifies ideal generators, not equality of bank bases. -/
theorem double_mark_denominator :
    ∃ t c p spare out,
      SignedOuterCursor.run fRows ζ doubleRows weights =
        .done t c p spare (SignedOuterSeed.word fRows ζ t p) ∧
      consume fRows ζ doubleRows (cache fRows ζ doubleRows weights)
        (SignedOuterCursor.run fRows ζ doubleRows weights) = some out ∧
      φ out.wordI = (X : A)^2 ∧ φ (SignedOuterSeed.word fRows ζ t p) = (X : A)^2 ∧
      φ out.denominator = 1 ∧ out.remainder = (fun _ => 0) := by
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  have ha : Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = I₀.restrictScalars A := by
    rw [show I₀ = p₀.asIdeal^2 from double_ideal]
    exact double_span
  obtain ⟨_,_,_,_,_,_,out,_,hcs,hout,_,hm,hNI,hd,hzero⟩ := consume_exact D hsep h3
    hp hsplit I₀ W₂ rfl double_nonnegative doubleRows ha weights fRows fRows_exact
    (cache fRows ζ doubleRows weights) rfl (SignedOuterCursor.run fRows ζ doubleRows weights) rfl
  obtain ⟨t,c,p,spare,_,_,hSrun,hNS⟩ := SignedOuterCursorF7.double_mark_cursor_exact
  have hfix : deckD W₂ = W₂ := by
    unfold signedOuterMarkDoubleF7
    rw [map_zsmul,postNormMark_deck]
  have hS : S I₀ = I₀ := by
    have H := signedOuter_carriedSumIdeal D I₀ W₂ rfl
    change S I₀ = effectiveAffineIdeal (roundedOrbitExponents (W₂ ⊓ deckD W₂)) at H
    rw [hfix,inf_idem] at H
    exact H
  have hD₀ : affineNegativeDenominator (signedOuterFiniteInput D W₂) = 1 := by
    have HW : signedOuterFiniteInput D W₂ = 0 := by
      ext p
      rw [signedOuterFiniteInput_apply,hfix,sub_self,zero_apply]
    rw [HW]
    simp [affineNegativeDenominator,affineBaseDenominator]
  obtain ⟨t',c',p',spare',_,_,_,hr',hm',hNS'⟩ :=
    SignedOuterCursor.run_exact D hsep h3 hp.two_le hsplit I₀ W₂ rfl double_nonnegative doubleRows
      ha weights fRows fRows_exact
  have E := (SignedOuterCursor.Outcome.done.inj (hr'.symm.trans hSrun)).2.2.2.2
  rw [E,hNS,hS] at hNS'
  have hword := monic_of_sameIdeal _ _ hm (monic_X.pow _) (hNI.symm.trans hNS')
  exact ⟨t,c,p,spare,out,hSrun,hout,hword,hNS,hd.trans hD₀,hzero⟩

end

/-- Execute the actual cached marked bank and a separate unequal-width
numeric division control with nonconstant quotient. The full actual
orbit words and actual quotient are proved in the theorem above. -/
def observed : Option (Nat × List Nat × List Nat) := do
  let .done t _ := cache fRows (2 : k) doubleRows weights | none
  let d := divideIssued (![0,3,0,1] : DenseMaskRow k 4) (![0,1] : DenseMaskRow k 2)
  pure (t.loaded,List.ofFn (fun j => (d.1 j).val),List.ofFn (fun j => (d.2 j).val))

#eval show IO Unit from do
  let got := observed
  if got ≠ some (9, [3,0,1,0], [0,0,0,0]) then
    throw (IO.userError ("cached denominator smoke differs: " ++ reprStr got))
  IO.println (repr got)

end PrimeFieldFactorization.RiemannRoch.SignedOuterDenominatorCursorF7
