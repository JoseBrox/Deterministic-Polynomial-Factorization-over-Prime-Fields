module

public import FactorizationAlgebra.RetainedSignedOuterCursor
public import FactorizationAlgebra.RetainedDenseOrbitSlot

/-! The cached original I prefix and the already issued S scalar
supply the signed denominator. Reuse the cached bank, read only the
final I-product row zero, then use the existing monic dense divider.
No second I traversal, polynomial factorization, or proposed basis. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenominatorCursor

variable {K : Type} [Field K] [DecidableEq K] {q m n u v s w : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

def padRow (a : DenseMaskRow K u) (w : ℕ) : DenseMaskRow K w :=
  fun i => denseCertificateRead a i.val

omit [DecidableEq K] [NeZero q] in
theorem padRow_exact (a : DenseMaskRow K u) (hw : u ≤ w) :
    φ (padRow a w) = φ a := by
  ext j
  simp only [denseCertificatePolynomial_coeff]
  by_cases hj : j < w
  · simp [padRow,denseCertificateRead,hj]
  · have hu : ¬ j < u := by omega
    simp [denseCertificateRead,hj,hu]

def divideIssued (ni : DenseMaskRow K u) (ns : DenseMaskRow K v) :
    DenseMaskRow K (max u v) × DenseMaskRow K (max u v) :=
  denseMaskDiv (padRow ni _) (padRow ns _)

omit [NeZero q] in
theorem divideIssued_exact (ni : DenseMaskRow K u) (ns : DenseMaskRow K v)
    (hmonic : (φ ns).Monic) (d : K[X]) (h : φ ni = d * φ ns) :
    φ (divideIssued ni ns).1 = d ∧ (divideIssued ni ns).2 = (fun _ => 0) := by
  have ha := padRow_exact ni (Nat.le_max_left u v)
  have hb := padRow_exact ns (Nat.le_max_right u v)
  have hdvd : φ (padRow ns (max u v)) ∣ φ (padRow ni (max u v)) := by
    rw [hb,ha,h,mul_comm]
    exact dvd_mul_right _ _
  have H := signedOuterDenseDivCell_exact (padRow ni (max u v)) (padRow ns (max u v))
    (hb ▸ hmonic) hdvd
  refine ⟨mul_left_cancel₀ hmonic.ne_zero ?_,H.1⟩
  change φ ns * φ (denseMaskDiv (padRow ni (max u v)) (padRow ns (max u v))).1 = _
  rw [← hb,H.2,ha,hb,h,mul_comm]

/-- At stage k=q−2 the original fixed-seed slot cursor has reached
J_(q−1), including the exact zero-stage boundary when q=2. -/
abbrev cachedWidth (u s : ℕ) (w : Fin q → ℕ) :=
  DenseOrbitPrefix.width u s (SignedOuterSeed.shiftBound w) (q-2)

def cache (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) : DenseOrbitPrefix.Result K q (cachedWidth u s w) :=
  DenseOrbitSlot.runPrefix f ζ a w (SignedOuterSeed.shiftBound w) (q-2)

/-- The original rows are the left bank; the cached rows are the
right bank after the literal deck action. No prefix construction. -/
def cachedWord (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (p : DensePivotRun.State K q v) : DenseMaskRow K (u+(v+s)) :=
  signedOuterDenseOrbitWord f a (fun j => DenseOrbitStage.deckRows ζ (SignedOuterSeed.rows p j))

structure Packet (K : Type) (n m : ℕ) where
  wordI : DenseMaskRow K n
  denominator : DenseMaskRow K (max n m)
  remainder : DenseMaskRow K (max n m)

/-- This continuation takes the two already returned replies.
It executes neither an I-prefix scan nor a second S computation. -/
def consume (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (ci : DenseOrbitPrefix.Result K q v) (cs : SignedOuterCursor.Outcome K q m n s) :
    Option (Packet K (u+(v+s)) (m+(n+s))) :=
  match ci,cs with
  | .done p _,.done _ _ _ _ ns =>
    let ni := cachedWord f ζ a p
    let div := divideIssued ni ns
    some ⟨ni,div.1,div.2⟩
  | _,_ => none

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)
local notation "aval" => affinePresentationValue D.zeta (splitInfinity_primitive D) hq hs.squarefree

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Generic form of the signed-outer row-zero argument: any two
authenticated banks whose product ideal is principal give its
exact monic generator through the unchanged final-pair reader. -/
theorem productWord_exact (I J : Ideal B) (g : A) (hm : g.Monic) (hg : I*J = pspan g)
    (f : DenseMaskRow K s) (hf : φ f = F) (hw : u+(v+s) ≤ w)
    (a : Fin m → Fin q → DenseMaskRow K u) (b : Fin n → Fin q → DenseMaskRow K v)
    (ha : Submodule.span A (Set.range (fun i => aval (denseAffineRawPolynomial (a i)))) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range (fun j => aval (denseAffineRawPolynomial (b j)))) = J.restrictScalars A) :
    φ (signedOuterDenseOrbitWord (w := w) f a b) = g := by
  let c := fun ij : Fin m × Fin n =>
    aval (denseAffineRawPolynomial (a ij.1)) * aval (denseAffineRawPolynomial (b ij.2))
  let cf := c ∘ (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm
  have hcols : Set.range cf = Set.range c :=
    (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm.surjective.range_comp c
  have hspan : Submodule.span A (Set.range cf) = (pspan g).restrictScalars A := by
    rw [hcols]
    exact (signedOuter_productColumns_span I J _ _ ha hb).trans
      (congrArg (fun I : Ideal B => I.restrictScalars A) hg)
  have read := principalColumnRowZeroGcd_exact D hs hq cf g hspan
  have hr (i : Fin (m*n)) : φ (signedOuterFinalPairRowZero (w := w) f a b i) = (β).coord 0 (cf i) :=
    signedOuterFinalPairRowZero_exact D hs hq f hf hw a b i
  unfold signedOuterDenseOrbitWord
  rw [signedOuterDenseRowGcd_exact,funext hr,read,hm.normalize_eq_self]

/-- Authenticate the existing cache read path from the same
original inputs; its completion is not an extra traversal. -/
theorem cache_exact (hq₂ : 2 ≤ q) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) (f : DenseMaskRow K s) (hf : φ f = F) :
    ∃ p spare, cache f D.zeta a w = .done p spare ∧ DenseOrbitPrefix.bankSpan D hs hq p =
      (carriedNormPrefixIdeal D I (q-1)).restrictScalars A := by
  let bound := SignedOuterSeed.shiftBound w
  obtain ⟨p,spare,hr,hspan,_⟩ := DenseOrbitPrefix.run_exact D hs hq f hf a w bound
    (SignedOuterSeed.le_shiftBound w) I W hI hW ha (q-2)
  have hk : q-2+1 = q-1 := by omega
  rw [hk] at hspan
  exact ⟨p,spare,(DenseOrbitSlot.prefix_exact f D.zeta a w bound (q-2)).trans
    ((DenseOrbitCursor.prefix_exact (NeZero.pos q) f D.zeta a w bound (q-2)).trans hr),hspan⟩

/-- An authentic cached span is enough: compute the monic I generator
without needing an assumed product bank or canonical full basis. -/
theorem cachedWord_exact (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (p : DensePivotRun.State K q v)
    (hp : DenseOrbitPrefix.bankSpan D hs hq p = (carriedNormPrefixIdeal D I (q-1)).restrictScalars A)
    (f : DenseMaskRow K s) (hf : φ f = F) :
    let ni := φ (cachedWord f D.zeta a p)
    ni.Monic ∧ carriedNormPrefixIdeal D I q = pspan ni := by
  dsimp only
  let J := carriedNormPrefixIdeal D I (q-1)
  have hdeck := signedOuter_deckColumns_span D J
    (fun j => (β).equivFun.symm (DensePivotIdeal.bankColumn p j)) hp
  simp_rw [← SignedOuterSeed.rows_read p,← DenseOrbitStage.deck_value D hs hq] at hdeck
  obtain ⟨g,hm,hg⟩ := signedOuter_carriedPrincipal D hq hsp hs I W hI hW
  have hmul : I*retainedDeckIdeal D J = carriedNormPrefixIdeal D I q := by
    have he : q-1+1 = q := Nat.sub_add_cancel (NeZero.pos q)
    exact (show I*retainedDeckIdeal D J = carriedNormPrefixIdeal D I (q-1+1) from rfl).trans
      (congrArg (carriedNormPrefixIdeal D I) he)
  have E := productWord_exact D hs hq I (retainedDeckIdeal D J) g hm (hmul.trans hg) f hf
    (w := u+(v+s)) le_rfl a (fun j => DenseOrbitStage.deckRows D.zeta (SignedOuterSeed.rows p j))
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using ha)
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using hdeck)
  change φ (cachedWord f D.zeta a p) = g at E
  rw [E]
  exact ⟨hm,hg⟩

/-- Exact received-cache and received-S consumer. The actual scalar
denominator is NI/NS, including zero in every remainder slot.
Both prior outcomes are tied to the same original I inputs. -/
theorem consume_exact (prime : q.Prime) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K q (cachedWidth u s w))
    (hi : cache f D.zeta a w = ci)
    (cs : SignedOuterCursor.Outcome K q (SignedOuterCursor.seedWidth u w)
      (SignedOuterCursor.prefinalWidth u s w) s)
    (hh : SignedOuterCursor.run f D.zeta a w = cs) :
    ∃ p iCredit t seedCredit r sCredit out,
      ci = .done p iCredit ∧ cs = .done t seedCredit r sCredit (SignedOuterSeed.word f D.zeta t r) ∧
      consume f D.zeta a ci cs = some out ∧ out.wordI = cachedWord f D.zeta a p ∧
      (φ out.wordI).Monic ∧ carriedNormPrefixIdeal D I q = pspan (φ out.wordI) ∧
      φ out.denominator = affineNegativeDenominator (signedOuterFiniteInput D W) ∧
      out.remainder = (fun _ => 0) := by
  obtain ⟨p,iCredit,hc,hspan⟩ := cache_exact D hs hq prime.two_le I W hI hW a ha w f hf
  obtain ⟨t,seedCredit,r,sCredit,_,_,_,hr,hmS,hS⟩ :=
    SignedOuterCursor.run_exact D hs hq prime.two_le hsp I W hI hW a ha w f hf
  let ni := cachedWord f D.zeta a p
  let ns := SignedOuterSeed.word f D.zeta t r
  let out : Packet K _ _ := ⟨ni,(divideIssued ni ns).1,(divideIssued ni ns).2⟩
  have hci := hi.symm.trans hc
  have hcs := hh.symm.trans hr
  obtain ⟨hmI,hNI⟩ := cachedWord_exact D hs hq hsp I W hI hW a ha p hspan f hf
  have H := (signedOuter_carriedIdentities D prime hq hsp hs I W hI hW
    (φ ni) (φ ns) hmI hmS hNI hS).1
  obtain ⟨hd,hzero⟩ := divideIssued_exact ni ns hmS _ H
  exact ⟨p,iCredit,t,seedCredit,r,sCredit,out,hci,hcs,by rw [hci,hcs]; rfl,rfl,hmI,hNI,hd,hzero⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterDenominatorCursor
