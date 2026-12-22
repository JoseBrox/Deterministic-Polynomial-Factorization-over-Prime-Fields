module

public import FactorizationAlgebra.RetainedSignedOuterCursor
public import FactorizationAlgebra.RetainedSignedOuterSeedF7
meta import FactorizationAlgebra.RetainedSignedOuterCursor
meta import FactorizationAlgebra.RetainedSignedOuterSeedF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The same original alternate first returned F7 ideal supplies the
genuine complete cursor run. The separate doubled-mark case proves
the actual returned word is X², not the pre-orbit X. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterCursorF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterCursor
open SignedOuterSeedF7 (doubleRows)
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterCursorF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterCursorF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterCursorF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterCursorF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "A" => k[X]
local notation "gWord" => SignedOuterSeed.word
local notation "W₂" => signedOuterMarkDoubleF7
local notation "M₀" => postNormMark hsep 0 ht
local notation "IA" => DensePivotIdealF7.I
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I
local notation "φ" => denseCertificatePolynomial
local notation "κ" => coverPolynomial F (2+1)
local notation "I∞" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

/-- This authentic issued path uses no new choice of W, input
columns, prefinal basis, or returned scalar. -/
theorem first_issued_cursor :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,alternateRoundedSigned) ∧ out.roots = #v[1,6,1] ∧
      ∃ t credit p spare,
        SignedOuterSeed.run ζ left weights = .done t credit ∧
        prefinal fRows ζ weights t = .done p spare ∧
        run fRows ζ left weights = .done t credit p spare (gWord fRows ζ t p) ∧
        let g := φ (gWord fRows ζ t p)
        g.Monic ∧ carriedNormPrefixIdeal D (S IA) 3 = pspan g := by
  obtain ⟨out,_,hc,hr,_,_,_⟩ := alternateFirstIssued_exactRound
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  have hW (p : P) : 0 ≤ alternateRoundedSigned (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  obtain ⟨t,c,p,spare,ht,hpref,_,hout,hword⟩ := run_exact D hsep h3 (by decide)
    hsplit IA alternateRoundedSigned rfl hW left ha weights fRows fRows_exact
  exact ⟨out,hc,hr,t,c,p,spare,ht,hpref,hout,hword⟩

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

private theorem double_fixed : deckD W₂ = W₂ := by
  unfold signedOuterMarkDoubleF7
  rw [map_zsmul,postNormMark_deck]

/-- Independently identify the whole ideal: the original marked
linear polynomial has finite divisor 3P; doubling gives 6P. -/
private theorem double_orbit_ideal :
    let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
    carriedNormPrefixIdeal D (S I₀) 3 = pspan ((X : A)^2) := by
  dsimp only
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  have hS : S I₀ = I₀ := by
    have H := signedOuter_carriedSumIdeal D I₀ W₂ rfl
    change S I₀ = effectiveAffineIdeal (roundedOrbitExponents (W₂ ⊓ deckD W₂)) at H
    rw [double_fixed,inf_idem] at H
    exact H
  let f : A := X-C 0
  let z : Lfˣ := Units.mk0 (κ f) (basePolynomial_map_ne_zero (X_sub_C_ne_zero 0))
  let z₂ : Lfˣ := Units.mk0 (κ (f^2)) (basePolynomial_map_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 0)))
  have hz : z₂ = z*z := by
    apply Units.ext
    change κ (f^2) = κ f * κ f
    simp [pow_two,coverPolynomial,map_mul]
  have hdiv := postNormMark_linear_divisor D h3 (splitInfinity_primitive D) hsep 0 ht
  change divD z = (3 : ℕ) • M₀ - I∞ at hdiv
  have hx : divD z₂ = divD z+divD z := by
    rw [hz]
    exact congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) z z)
  have hc (p : P) : (divD z₂) (.inl p) = (postNormPrefix D W₂ 3) (.inl p) := by
    rw [hx,hdiv,nextNorm_prefix_fixed D W₂ double_fixed,add_apply,sub_apply,smul_apply,smul_apply,
      baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,sub_zero]
    unfold signedOuterMarkDoubleF7
    simp only [smul_apply,nsmul_eq_mul,zsmul_eq_mul,Nat.cast_ofNat]
    ring
  have H : roundedOrbitExponents (postNormPrefix D W₂ 3) = roundedOrbitExponents (divD z₂) := by
    ext p
    change _ = ((divD z₂) (.inl p)).toNat
    rw [hc]
    rfl
  have hv : ∀ p : P, 0 ≤ (divD z₂) (.inl p) := by
    intro p
    rw [hc,nextNorm_prefix_fixed D W₂ double_fixed,smul_apply,nsmul_eq_mul]
    exact mul_nonneg (by decide) (double_nonnegative p)
  change carriedNormPrefixIdeal D (S I₀) 3 = pspan ((X : A)^2)
  rw [hS,carriedNormPrefixIdeal_exact D I₀ W₂ rfl double_nonnegative,H]
  have E := roundedOrbit_principalIdeal D _ (f^2) (pow_ne_zero _ (X_sub_C_ne_zero 0)) hv rfl
  simpa only [f,map_zero,sub_zero] using E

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

/-- The nonunit control computes the exact prefinal bank from the
original raw I packet. The literal word returned by this one cursor
run decodes to X². The fixture does not mount a previous J₂ bank. -/
theorem double_mark_cursor_exact :
    ∃ t credit p spare, SignedOuterSeed.run ζ doubleRows weights = .done t credit ∧
      prefinal fRows ζ weights t = .done p spare ∧
      run fRows ζ doubleRows weights = .done t credit p spare (gWord fRows ζ t p) ∧
      φ (gWord fRows ζ t p) = (X : A)^2 := by
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  have ha : Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = I₀.restrictScalars A := by
    rw [show I₀ = p₀.asIdeal^2 from double_ideal]
    exact double_span
  obtain ⟨t,c,p,spare,ht,hp,_,hr,hm,hNS⟩ := run_exact D hsep h3 (by decide)
    hsplit I₀ W₂ rfl double_nonnegative doubleRows ha weights fRows fRows_exact
  exact ⟨t,c,p,spare,ht,hp,hr,monic_of_sameIdeal _ _ hm (monic_X.pow _) (hNS.symm.trans double_orbit_ideal)⟩

end

/-- Bounded interpreter check of the actual cursor's prefinal state
and first final-pair row. Complete lazy gcd correctness and the
numeric X² readback are the kernel theorem above. -/
def observed : Option (Nat × Nat × List Nat) := do
  let .done t _ := SignedOuterSeed.run (2 : k) doubleRows weights | none
  let .done p _ := prefinal fRows (2 : k) weights t | none
  let g := signedOuterFinalPairRowZero (w := 28) fRows (SignedOuterSeed.rows t)
    (fun j => DenseOrbitStage.deckRows (2 : k) (SignedOuterSeed.rows p j)) 0
  pure (t.loaded, p.loaded, List.ofFn (fun j : Fin 4 => (denseCertificateRead g j.val).val))

#eval show IO Unit from do
  let got := observed
  let expected := some (6,9,[0,0,0,1])
  if got ≠ expected then
    throw (IO.userError ("on-demand neighbour orbit differs: " ++ reprStr got))
  IO.println (repr got)

end PrimeFieldFactorization.RiemannRoch.SignedOuterCursorF7
