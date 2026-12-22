module

public import FactorizationAlgebra.RetainedSignedOuterRowZero
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import FactorizationAlgebra.RetainedRoundedHasseTarget

/-! A nonunit control on the original F7 chart. Take the genuine
double marked divisor at zero. Its neighbour sum is the same ideal
by ramification, but reading the pre-orbit row zero gives X rather
than the correct monic full-orbit scalar X². -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstMarkPositiveF7
open RiemannRoch
noncomputable section

local instance signedOuterRowZeroF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterRowZeroF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterRowZeroF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterRowZeroF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "ζ" => D.zeta
local notation "hz'" => splitInfinity_primitive D
local notation "M₀" => postNormMark hsep 0 ht
local notation "I∞" => baseInfinityPullback D h3 hz'
local notation "κ" => coverPolynomial F (2+1)
local notation "pspan" => fun g : k[X] => (Ideal.span {algebraMap k[X] B g} : Ideal B)

def signedOuterMarkDoubleF7 : V := (2 : ℤ) • M₀

private theorem signedOuterMark_nonnegative (r : ℕ) (p : P) :
    0 ≤ ((r : ℤ) • M₀ : V) (.inl p) := by
  classical
  rw [smul_apply,postNormMark,Finsupp.single_apply,zsmul_eq_mul]
  split <;> positivity

private theorem signedOuterMark_ideal (r : ℕ) :
    effectiveAffineIdeal (roundedOrbitExponents ((r : ℤ) • M₀)) = p₀.asIdeal^r := by
  have H := roundedOrbitExponents_add_mark hsep 0 ht (0 : V) le_rfl r
  have H₀ : roundedOrbitExponents (0 : V) = 0 := by ext p; rfl
  rw [zero_add,H₀,zero_add] at H
  rw [H,effectiveAffineIdeal_single_exponent]
  rfl

private theorem signedOuterMark_fixed (r : ℕ) :
    deckD ((r : ℤ) • M₀) = (r : ℤ) • M₀ := by
  rw [map_zsmul,postNormMark_deck]

private theorem signedOuterMark_prefix (j : ℕ) :
    postNormPrefix D signedOuterMarkDoubleF7 j = ((j*2 : ℕ) : ℤ) • M₀ := by
  have H : deckD signedOuterMarkDoubleF7 = signedOuterMarkDoubleF7 := signedOuterMark_fixed 2
  rw [nextNorm_prefix_fixed D signedOuterMarkDoubleF7 H]
  unfold signedOuterMarkDoubleF7
  ext p
  simp only [smul_apply,nsmul_eq_mul,zsmul_eq_mul,Nat.cast_mul,Int.cast_id]
  ring

/-- Literal marked-power coefficient banks at the initial and
penultimate S-prefix exponents. The mark is deck fixed. -/
def signedOuterMarkBankF7 (r : ℕ) (i j : J) : DenseMaskRow k (r+2) :=
  denseMarkedLevelBasis 0 r j i

private theorem signedOuterMarkBank_span (r : ℕ) :
    Submodule.span k[X] (Set.range (fun i => affinePresentationValue ζ hz' h3 hsep.squarefree
      (denseAffineRawPolynomial (signedOuterMarkBankF7 r i)))) =
      (p₀.asIdeal^r).restrictScalars k[X] := by
  have H (i : J) : affinePresentationValue ζ hz' h3 hsep.squarefree
      (denseAffineRawPolynomial (signedOuterMarkBankF7 r i)) =
      firstRoundedMarkedPowerColumn D hsep h3 0 r i := by
    apply (β).equivFun.injective
    funext j
    change (β).repr (affinePresentationValue ζ hz' h3 hsep.squarefree
      (denseAffineRawPolynomial (signedOuterMarkBankF7 r i))) j = _
    rw [denseAffineRawPolynomial_value,Module.Basis.repr_sum_self]
    change φ (signedOuterMarkBankF7 r i j) =
      (β).repr (firstRoundedMarkedPowerColumn D hsep h3 0 r i) j
    exact (firstRoundedMarkedPowerColumn_dense D hsep h3 0 r j i).symm
  rw [funext H]
  exact firstRoundedMarkedPowerColumns_span D hsep h3 0 ht r

private theorem signedOuterMark_fullWord
    (I : Ideal B) (hI₀ : I = effectiveAffineIdeal (roundedOrbitExponents signedOuterMarkDoubleF7)) :
    carriedNormPrefixIdeal D I 3 = pspan ((X : k[X])^2) := by
  let g : k[X] := X-C 0
  let z : Lfˣ := Units.mk0 (κ g) (basePolynomial_map_ne_zero (X_sub_C_ne_zero 0))
  let z₂ : Lfˣ := Units.mk0 (κ (g^2)) (basePolynomial_map_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 0)))
  have hz : z₂ = z*z := by
    apply Units.ext
    change κ (g^2) = κ g * κ g
    simp [pow_two,coverPolynomial,map_mul]
  have hdiv := postNormMark_linear_divisor D h3 hz' hsep 0 ht
  change divD z = (3 : ℕ) • M₀ - I∞ at hdiv
  have hx : divD z₂ = divD z+divD z := by
    rw [hz]
    exact congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) z z)
  have hc (p : P) : (divD z₂) (.inl p) = (postNormPrefix D signedOuterMarkDoubleF7 3) (.inl p) := by
    rw [hx,hdiv,signedOuterMark_prefix,add_apply,sub_apply,smul_apply,smul_apply,
      baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,sub_zero]
    change (3 : ℤ)*M₀ (.inl p) + (3 : ℤ)*M₀ (.inl p) = (6 : ℤ)*M₀ (.inl p)
    ring
  have H : roundedOrbitExponents (postNormPrefix D signedOuterMarkDoubleF7 3) =
      roundedOrbitExponents (divD z₂) := by
    ext p
    change _ = ((divD z₂) (.inl p)).toNat
    rw [hc]
    rfl
  have hv : ∀ p : P, 0 ≤ (divD z₂) (.inl p) := by
    intro p
    rw [hc,signedOuterMark_prefix]
    exact signedOuterMark_nonnegative 6 p
  rw [carriedNormPrefixIdeal_exact D I _ hI₀ (signedOuterMark_nonnegative 2),H]
  have E := roundedOrbit_principalIdeal D _ (g^2) (pow_ne_zero _ (X_sub_C_ne_zero 0)) hv rfl
  simpa only [g,map_zero,sub_zero] using E

private theorem signedOuterMark_monicSpan_unique (a b : k[X]) (ha : a.Monic) (hb : b.Monic)
    (h : pspan a = pspan b) : a = b := by
  have H := congrArg (fun I : Ideal B =>
    Submodule.map (roundedCubicOrbitRowZero D hsep h3) (I.restrictScalars k[X])) h
  change Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap k[X] B a}).restrictScalars k[X]) =
    Submodule.map (roundedCubicOrbitRowZero D hsep h3)
      ((Ideal.span {algebraMap k[X] B b}).restrictScalars k[X]) at H
  rw [roundedCubicOrbitRowZero_map_principal,roundedCubicOrbitRowZero_map_principal] at H
  exact eq_of_monic_of_associated ha hb (Ideal.span_singleton_eq_span_singleton.mp
    (SetLike.coe_injective (congrArg (fun t : Submodule k[X] k[X] => (t : Set k[X])) H)))

set_option maxHeartbeats 1300000 in
/-- Concrete nonunit separating control: the correct row-zero-only
final-pair scan emits X². A scan on the pre-orbit S bank emits X.
The double marked divisor is authentic, not another solver output. -/
theorem signedOuterMarkF7_rowZeroWord :
    let a := signedOuterMarkBankF7 2
    let b := signedOuterMarkBankF7 4
    φ (signedOuterDenseOrbitWord (w := 14) (roundedHasseDense F) a b) = (X : k[X])^2 ∧
      φ (signedOuterDenseRowGcd (fun i => a i 0)) = (X : k[X]) := by
  dsimp only
  let I := effectiveAffineIdeal (roundedOrbitExponents signedOuterMarkDoubleF7)
  let a := signedOuterMarkBankF7 2
  let b := signedOuterMarkBankF7 4
  let S := I ⊔ retainedDeckIdeal D I
  have hS : S = I := by
    have H := signedOuter_carriedSumIdeal D I signedOuterMarkDoubleF7 rfl
    change S = effectiveAffineIdeal (roundedOrbitExponents (signedOuterMarkDoubleF7 ⊓ deckD signedOuterMarkDoubleF7)) at H
    have hdW : deckD signedOuterMarkDoubleF7 = signedOuterMarkDoubleF7 := signedOuterMark_fixed 2
    rw [hdW,inf_idem] at H
    exact H
  have ht₂ : retainedDeckIdeal D (carriedNormPrefixIdeal D S 2) = p₀.asIdeal^4 := by
    rw [hS,carriedNormPrefixIdeal_exact D I _ rfl (signedOuterMark_nonnegative 2),
      roundedOrbitExp_deck D,signedOuterMark_prefix,signedOuterMark_fixed 4]
    exact signedOuterMark_ideal 4
  have ha := (signedOuterMarkBank_span 2).trans
    ((signedOuterMark_ideal 2).symm.trans hS.symm |> congrArg (fun H : Ideal B => H.restrictScalars k[X]))
  have hb := (signedOuterMarkBank_span 4).trans
    (congrArg (fun H : Ideal B => H.restrictScalars k[X]) ht₂.symm)
  have Hw : 4+(6+(F.natDegree+1)) ≤ 14 := by rw [hd]
  obtain ⟨hm,hNS⟩ := signedOuterDenseOrbitWord_exact D hsep h3 hsplit I signedOuterMarkDoubleF7 rfl
    (signedOuterMark_nonnegative 2) (roundedHasseDense F) (roundedHasseDense_exact F) Hw a b ha hb
  have Hfull : carriedNormPrefixIdeal D S 3 = pspan ((X : k[X])^2) := by
    rw [hS]
    exact signedOuterMark_fullWord I rfl
  refine ⟨signedOuterMark_monicSpan_unique _ _ hm (monic_X.pow _) (hNS.symm.trans Hfull),?_⟩
  have H₀ (i : J) : φ (a i 0) = if i=0 then (X : k[X]) else 0 := by
    change φ (denseMarkedLevelBasis 0 2 (0 : J) i) = _
    rw [denseMarkedLevelBasis_exact]
    fin_cases i <;> simp [markedLevelExponent]
  rw [signedOuterDenseRowGcd_exact,funext H₀,Finset.gcd_eq_gcd_filter_ne_zero]
  have hfil : (Finset.univ.filter (fun i : J => (if i=0 then (X : k[X]) else 0) ≠ 0)) = {0} := by
    ext i
    fin_cases i <;> simp [X_ne_zero]
  rw [hfil,Finset.gcd_singleton,ite_eq_left rfl,monic_X.normalize_eq_self]

end
end PrimeFieldFactorization.FirstMarkPositiveF7
