module

public import FactorizationAlgebra.RetainedSignedOuterSeed
public import FactorizationAlgebra.RetainedDenseOrbitCursor

/-! The neighbour-sum orbit takes its fixed seed from the actual
ordered S bank. Its prefinal stage uses the existing on-demand
cursor; the last stage reads only row zero of its pair products.
No prefinal basis or prospective scalar is an input to the run. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterCursor

variable {K : Type} [Field K] [DecidableEq K] {q u s : ℕ} [NeZero q]

abbrev seedWidth (u : ℕ) (w : Fin q → ℕ) := u + SignedOuterSeed.shiftBound w

/-- Cursor argument k counts stages after J₁: for J_(q−1), k=q−2. -/
abbrev prefinalWidth (u s : ℕ) (w : Fin q → ℕ) :=
  DenseOrbitPrefix.width (seedWidth u w) s (SignedOuterSeed.shiftBound w) (q-2)

omit [NeZero q] in
theorem prefinalWidth_exact (u s : ℕ) (w : Fin q → ℕ) :
    prefinalWidth u s w = seedWidth u w + (q-2)*(seedWidth u w+s+SignedOuterSeed.shiftBound w) :=
  DenseOrbitPrefix.width_exact _ _ _ _

def prefinal (f : DenseMaskRow K s) (ζ : K) (w : Fin q → ℕ)
    (t : DensePivotRun.State K q (seedWidth u w)) :
    DenseOrbitPrefix.Result K q (prefinalWidth u s w) :=
  DenseOrbitCursor.runPrefix f ζ (SignedOuterSeed.rows t) w (SignedOuterSeed.shiftBound w) (q-2)

inductive Outcome (K : Type) (q m n s : ℕ) where
  | seedGuard (t : DensePivotRun.State K q m) (pivot : Fin q)
  | seedFuel (t : DensePivotRun.State K q m)
  | prefixHalted (failure : DenseOrbitPrefix.Failure q)
  | done (t : DensePivotRun.State K q m) (seedCredit : ℕ)
      (p : DensePivotRun.State K q n) (prefixCredit : Option ℕ)
      (word : DenseMaskRow K (m+(n+s)))

/-- The issued seed stays the left bank through the final read, and
the true cursor state supplies the right bank. Failure passes through
with its original guard/fuel tag and stage where applicable. -/
def run (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) : Outcome K q (seedWidth u w) (prefinalWidth u s w) s :=
  match SignedOuterSeed.run ζ a w with
  | .guard t j => .seedGuard t j
  | .fuel t => .seedFuel t
  | .done t credit =>
    match prefinal f ζ w t with
    | .halted h => .prefixHalted h
    | .done p spare => .done t credit p spare (SignedOuterSeed.word f ζ t p)

theorem run_seedGuard (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (t : DensePivotRun.State K q (seedWidth u w)) (j : Fin q)
    (h : SignedOuterSeed.run ζ a w = .guard t j) : run f ζ a w = .seedGuard t j := by
  simp only [run,h]

theorem run_seedFuel (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (t : DensePivotRun.State K q (seedWidth u w))
    (h : SignedOuterSeed.run ζ a w = .fuel t) : run f ζ a w = .seedFuel t := by
  simp only [run,h]

theorem run_prefixHalted (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (t : DensePivotRun.State K q (seedWidth u w)) (credit : ℕ)
    (h : SignedOuterSeed.run ζ a w = .done t credit) (fail : DenseOrbitPrefix.Failure q)
    (hfail : prefinal f ζ w t = .halted fail) : run f ζ a w = .prefixHalted fail := by
  simp only [run,h,hfail]

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I

/-- No supplied S or prefinal span. The genuine only input bank is
that of I. Its actual cursor reaches J_(q−1), and the unchanged
row-zero word is monic and generates J_q of the same S. This also
covers q=2, with no stages between the S seed and the last read. -/
theorem run_exact (hq₂ : 2 ≤ q) (hsp : F.Splits) (I : Ideal B) (W : SplitCoverDivisor F q)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : IsDedekindDomain.HeightOneSpectrum B, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = F) :
    ∃ t credit p spare, SignedOuterSeed.run D.zeta a w = .done t credit ∧
      prefinal f D.zeta w t = .done p spare ∧
      DenseOrbitPrefix.bankSpan D hs hq p =
        (carriedNormPrefixIdeal D (S I) (q-1)).restrictScalars A ∧
      run f D.zeta a w = .done t credit p spare (SignedOuterSeed.word f D.zeta t p) ∧
      let g := denseCertificatePolynomial (SignedOuterSeed.word f D.zeta t p)
      g.Monic ∧ carriedNormPrefixIdeal D (S I) q = Ideal.span {algebraMap A B g} := by
  obtain ⟨t,credit,ht,_,_,_,_,_⟩ := SignedOuterSeed.run_basis D hs hq I
    (hI ▸ effectiveAffineIdeal_ne_bot _) a ha w
  have hseed := SignedOuterSeed.completed_span D hs hq I (hI ▸ effectiveAffineIdeal_ne_bot _) a ha w t credit ht
  let V := W ⊓ coverPrincipalFinsuppDeck D W
  have hV : ∀ p : IsDedekindDomain.HeightOneSpectrum B, 0 ≤ V (.inl p) :=
    fun p => le_min (hW p) (carriedNormPrefixDeck_nonnegative D W hW 1 p)
  have hS : S I = effectiveAffineIdeal (roundedOrbitExponents V) :=
    signedOuter_carriedSumIdeal D I W hI
  obtain ⟨p,spare,hp,hspan,_⟩ := DenseOrbitPrefix.run_exact D hs hq f hf (SignedOuterSeed.rows t)
    w (SignedOuterSeed.shiftBound w) (SignedOuterSeed.le_shiftBound w) (S I) V hS hV hseed (q-2)
  have hpre : prefinal f D.zeta w t = .done p spare :=
    (DenseOrbitCursor.prefix_exact (NeZero.pos q) f D.zeta (SignedOuterSeed.rows t) w
      (SignedOuterSeed.shiftBound w) (q-2)).trans hp
  have hk : q-2+1 = q-1 := by omega
  rw [hk] at hspan
  have hdeck := signedOuter_deckColumns_span D (carriedNormPrefixIdeal D (S I) (q-1))
    (fun j => (β).equivFun.symm (DensePivotIdeal.bankColumn p j)) hspan
  simp_rw [← SignedOuterSeed.rows_read p,← DenseOrbitStage.deck_value D hs hq] at hdeck
  have hword := signedOuterDenseOrbitWord_exact D hs hq hsp I W hI hW f hf le_rfl (SignedOuterSeed.rows t)
    (fun j => DenseOrbitStage.deckRows D.zeta (SignedOuterSeed.rows p j))
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using hseed)
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using hdeck)
  exact ⟨t,credit,p,spare,ht,hpre,hspan,by simp only [run,ht,hpre],hword⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterCursor
