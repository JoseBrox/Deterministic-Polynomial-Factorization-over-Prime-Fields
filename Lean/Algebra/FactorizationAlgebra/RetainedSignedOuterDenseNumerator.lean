module

public import FactorizationAlgebra.RetainedSignedOuterDenseHermite

/-! Exact common numerator from the one selected dense Hermite
multiplier. Each output row is a finite sum of heterogeneous-width
convolutions. Emit the already issued denominator unchanged. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenseNumerator

variable {K : Type} [Field K] {m q n w s u v : ℕ}
local notation "φ" => denseCertificatePolynomial

def width (n : ℕ) (box : Fin m → ℕ) : ℕ := n + Finset.univ.sup box

/-- Literal coefficient convolution of the exact selected multipliers
with the actual column-major power-basis rows. -/
def coeff (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (i : Fin q) (k : ℕ) : K :=
  ∑ j : Fin m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k,
    denseCertificateRead (fun e => sel ⟨j,e⟩) kl.1 * denseCertificateRead (a j i) kl.2

theorem coeff_exact (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (i : Fin q) (k : ℕ) :
    coeff a box sel i k = (∑ j, multipliers box sel j * φ (a j i)).coeff k := by
  change coeff a box sel i k = (∑ j, φ (fun e => sel ⟨j,e⟩) * φ (a j i)).coeff k
  simp only [coeff,finsetSum_coeff,coeff_mul,denseCertificatePolynomial_coeff]

/-- This covers the zero-width cases as well: there is no nonzero
pair once the exponent reaches the emitted structural width. -/
theorem coeff_outside (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (i : Fin q) (k : ℕ) (hk : width n box ≤ k) :
    coeff a box sel i k = 0 := by
  unfold coeff
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro kl hkl
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  have hb : box j ≤ Finset.univ.sup box := Finset.le_sup (Finset.mem_univ j)
  unfold width at hk
  by_cases h : kl.1 < box j
  · have H : ¬ kl.2 < n := by omega
    have H' : denseCertificateRead (a j i) kl.2 = 0 := by
      unfold denseCertificateRead
      rw [dite_eq_right H]
    rw [H',mul_zero]
  · have H : denseCertificateRead (fun e => sel ⟨j,e⟩) kl.1 = 0 := by
      unfold denseCertificateRead
      rw [dite_eq_right h]
    rw [H,zero_mul]

def numerator (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (i : Fin q) : DenseMaskRow K (width n box) :=
  denseMaskFreeze (fun k => coeff a box sel i k.val)

theorem numerator_exact (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (i : Fin q) :
    φ (numerator a box sel i) = ∑ j, multipliers box sel j * φ (a j i) := by
  ext k
  rw [denseCertificatePolynomial_coeff,← coeff_exact]
  by_cases hk : k < width n box
  · simp [denseCertificateRead,hk,numerator]
  · rw [denseCertificateRead,dite_eq_right hk,coeff_outside a box sel i k (Nat.le_of_not_gt hk)]

structure Packet (K : Type) (q nw dw : ℕ) where
  rows : Fin q → DenseMaskRow K nw
  denominator : DenseMaskRow K dw

/-- Multiplication and addition, followed only by retaining the input
denominator. No scalar inversion or field-section construction here. -/
def emit (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (den : DenseMaskRow K w) : Packet K q (width n box) w :=
  ⟨numerator a box sel,den⟩

theorem denominator_eq (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (den : DenseMaskRow K w) :
    (emit a box sel den).denominator = den := rfl

variable (F : K[X]) [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Decode only in the proof/interface; the data packet is independent
of a function-field division operation. -/
noncomputable def value (p : Packet K q n w) : CoverFunctionField F q :=
  coverNumerator F q (fun i => φ (p.rows i)) / coverPolynomial F q (φ p.denominator)

theorem emit_value (a : Fin m → Fin q → DenseMaskRow K n) (box : Fin m → ℕ)
    (sel : CoeffIndex box → K) (den : DenseMaskRow K w) :
    value F (emit a box sel den) = hermiteCommonSection (F := F) (fun j i => φ (a j i)) (φ den) box sel := by
  rw [hermiteCommonSection_eq_sectionValue]
  unfold value emit sectionValue hermiteEval coverNumerator
  let f : K[X] →+* CoverFunctionField F q :=
    (AdjoinRoot.of (coverKummerPolynomial F q)).comp (algebraMap K[X] (RatFunc K))
  have hf : (aeval (coverPolynomial F q X)).toRingHom = f := by
    apply Polynomial.ringHom_ext
    · intro k
      change (aeval (coverPolynomial F q X)) (C k) = f (C k)
      exact aeval_C _ _
    · change (aeval (coverPolynomial F q X)) X = f X
      exact aeval_X _
  have E (p : K[X]) : (aeval (coverPolynomial F q X)) p = f p := DFunLike.congr_fun hf p
  let Y := AdjoinRoot.root (coverKummerPolynomial F q)
  change (∑ i : Fin q, f (φ (numerator a box sel i)) * Y ^ i.val) / f (φ den) =
    ∑ j : Fin m, (aeval (coverPolynomial F q X)) (multipliers box sel j) *
      ((∑ i : Fin q, f (φ (a j i)) * Y ^ i.val) / f (φ den))
  simp only [E,numerator_exact,map_sum,map_mul,Finset.sum_mul,← mul_div_assoc,← Finset.sum_div,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

variable [DecidableEq K]

/-- After one original bounded solve, emit its common numerator and
issued denominator. No new solve and no new input at the section step. -/
def run (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : Fin q → ℤ)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    Option (Packet K q (width (max u v) (SignedOuterInfinityMerge.width p den old)) w) :=
  let box := SignedOuterInfinityMerge.width p den old
  (SignedOuterDenseHermite.select f d ζ old p den).map fun sel =>
    emit (SignedOuterReducedMerge.quotient p) box sel den

theorem run_of_selected (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : Fin q → ℤ)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (sel : CoeffIndex (SignedOuterInfinityMerge.width p den old) → K)
    (hs : SignedOuterDenseHermite.select f d ζ old p den = some sel) :
    run f d ζ old p den =
      some (emit (SignedOuterReducedMerge.quotient p) (SignedOuterInfinityMerge.width p den old) sel den) := by
  simp only [run,hs,Option.map_some]

/-- Mapping the emitted packet back is exactly the original section
caller, with the actual signed sheets and selected multiplier box. -/
theorem run_value_eq (f : DenseMaskRow K s) (hf : φ f = F) (d : ℕ) (ζ : K)
    (W : SplitCoverDivisor F q) (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    (run f d ζ (SignedOuterInfinityMerge.sheets W) p den).map (value F) =
      SignedOuterInfinityMerge.run d ζ W p den := by
  unfold run
  rw [Option.map_map]
  have E : value F ∘ (fun sel => emit (SignedOuterReducedMerge.quotient p)
      (SignedOuterInfinityMerge.width p den (SignedOuterInfinityMerge.sheets W)) sel den) =
      hermiteCommonSection (F := F) (SignedOuterHermite.columns p) (φ den)
        (SignedOuterInfinityMerge.width p den (SignedOuterInfinityMerge.sheets W)) :=
    funext (fun sel => emit_value F _ _ sel den)
  rw [E]
  exact SignedOuterDenseHermite.read_eq f hf d ζ W p den

end PrimeFieldFactorization.RiemannRoch.SignedOuterDenseNumerator
