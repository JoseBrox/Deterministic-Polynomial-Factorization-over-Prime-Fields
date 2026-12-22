module

public import FactorizationAlgebra.RetainedSignedOuterSeed
public import FactorizationAlgebra.RetainedSignedOuterRowZeroF7
public import RetainedDenseOrbitStageF7
meta import FactorizationAlgebra.RetainedSignedOuterSeed
meta import FactorizationAlgebra.RetainedDenseOrbitStage
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! One original [1,6,1] issued F7 ideal supplies the exact neighbour
seed. A separate nonunit geometric control uses the original doubled
ramified mark, computes both banks from the same raw input, and reads
the final row zero without a third reduction. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterSeedF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterSeed
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterSeedF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterSeedF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterSeedF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterSeedF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "ζ" => D.zeta
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "W" => alternateRoundedSigned
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I
local notation "φ" => denseCertificatePolynomial

/-- Literal coefficient inputs of the double marked ideal, with no
reference prefinal basis in the controller. -/
def doubleRows (i j : J) : DenseMaskRow k 4 := denseMarkedLevelBasis 0 2 j i

noncomputable section

/-- A coupled kernel regression over the actual first alternate F7
return, not a second choice of either W or its raw dense columns. -/
theorem first_issued_neighbour_seed :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ t f, run ζ left weights = .done t f ∧ t.loaded = 6 ∧
        (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn t j) j) ∧
        ∃ c : Module.Basis J A ↥(affineIdealModule (S IA)),
          ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j) := by
  obtain ⟨out,_,hc,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have hs (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext hs]
    exact DensePivotIdealF7.original_span
  obtain ⟨t,f,hr,hload,_,hpiv,c,hc'⟩ := run_basis D hsep h3 IA (effectiveAffineIdeal_ne_bot _) left ha weights
  exact ⟨out,hc,hroot,t,f,hr,hload,hpiv,c,hc'⟩

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

local notation "W₂" => signedOuterMarkDoubleF7
local notation "M₀" => postNormMark hsep 0 ht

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

/-- The nonunit control computes the preceding S-prefix from the
same actual seed bank. Its final reader has the full orbit ideal,
with no passed-in second bank or candidate NS. -/
theorem double_mark_issued_word :
    let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
    ∃ t x p y, run ζ doubleRows weights = .done t x ∧ t.loaded = 6 ∧
      DenseOrbitStage.run fRows ζ (rows t) t weights 2 = .done p y ∧
      let g := φ (word fRows ζ t p)
      g.Monic ∧ carriedNormPrefixIdeal D (S I₀) 3 = Ideal.span {algebraMap A B g} ∧ g ≠ 1 := by
  dsimp only
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  let S₀ := S I₀
  have ha : Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = I₀.restrictScalars A := by
    rw [show I₀ = p₀.asIdeal^2 from double_ideal]
    exact double_span
  have hI₀ : I₀ ≠ ⊥ := effectiveAffineIdeal_ne_bot _
  obtain ⟨t,x,ht',hload,_,_,b,hb⟩ := run_basis D hsep h3 I₀ hI₀ doubleRows ha weights
  have hspan := completed_span D hsep h3 I₀ hI₀ doubleRows ha weights t x ht'
  have hJ : S₀ * retainedDeckIdeal D S₀ = carriedNormPrefixIdeal D S₀ 2 := by
    change S₀ * retainedDeckIdeal D S₀ = S₀ * retainedDeckIdeal D (S₀ * retainedDeckIdeal D ⊤)
    have E : retainedDeckIdeal D (⊤ : Ideal B) = ⊤ := by
      unfold retainedDeckIdeal
      exact Ideal.map_top _
    rw [E,Ideal.mul_top]
  have hfix : deckD W₂ = W₂ := by
    unfold signedOuterMarkDoubleF7
    rw [map_zsmul,postNormMark_deck]
  have hS : S₀ = I₀ := by
    have H := signedOuter_carriedSumIdeal D I₀ W₂ rfl
    change S₀ = effectiveAffineIdeal (roundedOrbitExponents (W₂ ⊓ deckD W₂)) at H
    rw [hfix,inf_idem] at H
    exact H
  have hn : S₀ * retainedDeckIdeal D S₀ ≠ ⊥ := by
    rw [hJ,hS,carriedNormPrefixIdeal_exact D I₀ W₂ rfl double_nonnegative]
    exact effectiveAffineIdeal_ne_bot _
  have H := DenseOrbitStage.stage_basis D hsep h3 fRows fRows_exact (rows t) t weights 2
    (fun j => Nat.le_of_lt_succ j.isLt) S₀ S₀ hn hspan b hb
  rw [hJ] at H
  obtain ⟨p,y,hr,_,_,c,hc⟩ := H
  have hword := word_exact D hsep h3 hsplit I₀ W₂ rfl double_nonnegative doubleRows ha
    weights t x ht' p c hc fRows fRows_exact
  obtain ⟨hm,hfull⟩ := hword
  refine ⟨t,x,p,y,ht',hload,hr,hm,hfull,?_⟩
  let g := φ (word fRows ζ t p)
  change g ≠ 1
  intro hg
  change carriedNormPrefixIdeal D S₀ 3 = Ideal.span {algebraMap A B g} at hfull
  rw [hg,map_one,Ideal.span_singleton_one] at hfull
  let mark : P := markedAffineCenter (q := (2+1)) hsep 0 ht
  have H : mark.asIdeal ∣ carriedNormPrefixIdeal D S₀ 3 := by
    rw [hS,carriedNormPrefixIdeal_exact D I₀ W₂ rfl double_nonnegative,
      effectiveAffineIdeal_prime_dvd_iff,Finsupp.mem_support_iff,nextNorm_prefix_fixed D W₂ hfix]
    change ((3 • W₂) (.inl (markedAffineCenter hsep 0 ht))).toNat ≠ 0
    rw [smul_apply,signedOuterMarkDoubleF7,smul_apply,postNormMark,Finsupp.single_eq_same]
    decide
  rw [hfull] at H
  exact mark.isPrime.ne_top' (le_antisymm le_top (Ideal.le_of_dvd H))

end

/-- Direct executable smoke: six seed inputs, nine next-stage pairs,
and the first actual final-pair row-zero polynomial. The entire
word in the kernel theorem uses the same bank, without evaluating
the full lazy row-gcd in this smoke. -/
def observed : Option (Nat × Nat × List Nat) := do
  let .done t _ := run (2 : k) doubleRows weights | none
  let .done p _ := DenseOrbitStage.run fRows (2 : k) (rows t) t weights 2 | none
  let g := signedOuterFinalPairRowZero (w := 28) fRows (rows t)
    (fun j => DenseOrbitStage.deckRows (2 : k) (rows p j)) 0
  pure (t.loaded, p.loaded, List.ofFn (fun j : Fin 4 => (denseCertificateRead g j.val).val))

#eval show IO Unit from do
  let got := observed
  let expected := some (6,9, [0,0,0,1])
  if got ≠ expected then
    throw (IO.userError ("same-seed nonunit orbit differs: " ++ reprStr got))
  IO.println (repr got)

end PrimeFieldFactorization.RiemannRoch.SignedOuterSeedF7
