module

public import FactorizationAlgebra.RetainedSignedOuterDenseMerge

/-! Read the monic full-orbit scalar of the neighbour sum from only
row zero of the final literal pair products. This does not reduce a
final matrix or compute its other rows. Prefix bank provenance and
its width are authenticated separately from the executable gcd. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {q m n u v s w : ℕ}
local notation "φ" => denseCertificatePolynomial

/-- Streaming the row-zero words through the existing dense monic
gcd, beginning at the literal zero row (also for empty input). -/
def signedOuterDenseRowGcd : {n : ℕ} → (Fin n → DenseMaskRow K w) → DenseMaskRow K w
  | 0, _ => fun _ => 0
  | n+1, a => denseMaskGcd (signedOuterDenseRowGcd (fun j : Fin n => a j.castSucc)) (a (Fin.last n))

private theorem signedOuterDenseRowGcd_dvd_iff (p : K[X]) :
    ∀ {n : ℕ} (a : Fin n → DenseMaskRow K w),
      p ∣ φ (signedOuterDenseRowGcd a) ↔ ∀ i, p ∣ φ (a i) := by
  intro n
  induction n with
  | zero =>
    intro a
    have H : φ (fun _ : Fin w => (0 : K)) = 0 := by simp [denseCertificatePolynomial]
    rw [signedOuterDenseRowGcd,H]
    exact ⟨fun _ i => i.elim0,fun _ => dvd_zero _⟩
  | succ n ih =>
    intro a
    rw [signedOuterDenseRowGcd,denseMaskGcd_exact,dvd_normalize_iff]
    constructor
    · intro h
      have h₀ := (ih _).mp (h.trans (EuclideanDomain.gcd_dvd_left _ _))
      have h₁ := h.trans (EuclideanDomain.gcd_dvd_right _ _)
      intro i
      exact Fin.lastCases h₁ h₀ i
    · intro h
      exact EuclideanDomain.dvd_gcd ((ih _).mpr (fun i => h i.castSucc)) (h (Fin.last n))

theorem signedOuterDenseRowGcd_exact (a : Fin n → DenseMaskRow K w) :
    φ (signedOuterDenseRowGcd a) = Finset.univ.gcd (fun i => φ (a i)) := by
  apply dvd_antisymm_of_normalize_eq
  · cases n with
    | zero => simp [signedOuterDenseRowGcd,denseCertificatePolynomial]
    | succ n => rw [signedOuterDenseRowGcd,denseMaskGcd_exact,normalize_idem]
  · exact Finset.normalize_gcd
  · exact Finset.dvd_gcd (fun i _ => (signedOuterDenseRowGcd_dvd_iff _ a).mp dvd_rfl i)
  · exact (signedOuterDenseRowGcd_dvd_iff _ a).mpr (fun i => Finset.gcd_dvd (Finset.mem_univ i))

variable [NeZero q]

/-- Row zero alone. The indexed convolution does not allocate or
compute the other power rows of any final product column. -/
def signedOuterFinalPairRowZero (f : DenseMaskRow K s)
    (a : Fin m → Fin q → DenseMaskRow K u) (b : Fin n → Fin q → DenseMaskRow K v) :
    Fin (m*n) → DenseMaskRow K w :=
  fun i =>
    let ij := finProdFinEquiv.symm i
    denseAffinePacketMul f (a ij.1) (b ij.2) (0 : Fin q)

/-- Scan all final pair indices in their fixed product order. -/
def signedOuterDenseOrbitWord (f : DenseMaskRow K s)
    (a : Fin m → Fin q → DenseMaskRow K u) (b : Fin n → Fin q → DenseMaskRow K v) :
    DenseMaskRow K w :=
  signedOuterDenseRowGcd (signedOuterFinalPairRowZero f a b)

/-- The unreduced neighbour-sum input is the literal concatenation
of the I-bank and its already emitted deck-bank. -/
def signedOuterJoinBanks (a : Fin m → Fin q → DenseMaskRow K u)
    (b : Fin n → Fin q → DenseMaskRow K u) : Fin (m+n) → Fin q → DenseMaskRow K u :=
  Fin.addCases a b

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B

variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "ζ" => D.zeta
local notation "hz" => splitInfinity_primitive D
local notation "β" => affineMonomialBasis ζ hz hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- Concatenation spans the exact sum ideal with no reduction. This
only uses the two actually represented banks; in particular, it
does not compute a normalization or a componentwise divisor minimum. -/
theorem signedOuterJoinBanks_span (I J : Ideal B)
    (a : Fin m → Fin q → DenseMaskRow K u) (b : Fin n → Fin q → DenseMaskRow K u)
    (ha : Submodule.span A (Set.range (fun i => affinePresentationValue ζ hz hq hs.squarefree
      (denseAffineRawPolynomial (a i)))) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range (fun j => affinePresentationValue ζ hz hq hs.squarefree
      (denseAffineRawPolynomial (b j)))) = J.restrictScalars A) :
    Submodule.span A (Set.range (fun i => affinePresentationValue ζ hz hq hs.squarefree
      (denseAffineRawPolynomial (signedOuterJoinBanks a b i)))) = (I ⊔ J).restrictScalars A := by
  let val := fun r : Fin q → DenseMaskRow K u =>
    affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial r)
  have hl (j : Fin m) : signedOuterJoinBanks a b (Fin.castAdd n j) = a j := by
    unfold signedOuterJoinBanks
    exact Fin.addCases_left j
  have hr (j : Fin n) : signedOuterJoinBanks a b (Fin.natAdd m j) = b j := by
    unfold signedOuterJoinBanks
    exact Fin.addCases_right j
  have H : Set.range (fun i => val (signedOuterJoinBanks a b i)) =
      Set.range (fun i => val (a i)) ∪ Set.range (fun j => val (b j)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro j
        exact Or.inl ⟨j,(congrArg val (hl j)).symm⟩
      · intro j
        exact Or.inr ⟨j,(congrArg val (hr j)).symm⟩
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Fin.castAdd n j,congrArg val (hl j)⟩
      · exact ⟨Fin.natAdd m j,congrArg val (hr j)⟩
  change Submodule.span A (Set.range (fun i => val (signedOuterJoinBanks a b i))) = _
  rw [H,Submodule.span_union]
  have H' : (I.restrictScalars A ⊔ J.restrictScalars A) = (I ⊔ J).restrictScalars A :=
    (Submodule.restrictScalars_sup A (I : Submodule B B) (J : Submodule B B)).symm
  exact (congrArg₂ (· ⊔ ·) ha hb).trans H'

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem signedOuterAffinePacket_read {u : ℕ} (a : Fin q → DenseMaskRow K u) (i : Fin q) :
    (β).repr (affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial a)) i = φ (a i) := by
  rw [denseAffineRawPolynomial_value,Module.Basis.repr_sum_self]

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- Each numerical row-zero word is the coordinate of the very same
pair product in the actual chart. -/
theorem signedOuterFinalPairRowZero_exact (f : DenseMaskRow K s) (hf : φ f = F)
    (hw : u+(v+s) ≤ w) (a : Fin m → Fin q → DenseMaskRow K u)
    (b : Fin n → Fin q → DenseMaskRow K v) (i : Fin (m*n)) :
    φ (signedOuterFinalPairRowZero (w := w) f a b i) =
      let ij := finProdFinEquiv.symm i
      let aval := affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial (a ij.1))
      let bval := affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial (b ij.2))
      (β).coord 0 (aval*bval) := by
  dsimp only
  rw [Module.Basis.coord_apply,← denseAffinePacketMul_value ζ hz hq hs.squarefree f hf hw,
    signedOuterAffinePacket_read D hs hq]
  rfl

/-- A span-authenticated S-bank and its decked prefinal prefix are
enough. The emitted word is nonzero monic and generates the full
S-orbit ideal. No candidate orbit polynomial, full final basis,
valuation oracle or principal ideal witness is passed to the reader. -/
theorem signedOuterDenseOrbitWord_exact (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hfW : ∀ p : P, 0 ≤ W (.inl p))
    (f : DenseMaskRow K s) (hf : φ f = F) (hw : u+(v+s) ≤ w)
    (a : Fin m → Fin q → DenseMaskRow K u) (b : Fin n → Fin q → DenseMaskRow K v)
    (ha : Submodule.span A (Set.range (fun i => affinePresentationValue ζ hz hq hs.squarefree
      (denseAffineRawPolynomial (a i)))) = (I ⊔ retainedDeckIdeal D I).restrictScalars A)
    (hb : Submodule.span A (Set.range (fun j => affinePresentationValue ζ hz hq hs.squarefree
      (denseAffineRawPolynomial (b j)))) =
      (retainedDeckIdeal D (carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) (q-1))).restrictScalars A) :
    let NS := φ (signedOuterDenseOrbitWord (w := w) f a b)
    NS.Monic ∧ carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) q = pspan NS := by
  dsimp only
  let S := I ⊔ retainedDeckIdeal D I
  let T := retainedDeckIdeal D (carriedNormPrefixIdeal D S (q-1))
  let WI := W ⊓ deck W
  have hWI (p : P) : 0 ≤ WI (.inl p) :=
    le_min (hfW p) (carriedNormPrefixDeck_nonnegative D W hfW 1 p)
  obtain ⟨g,hm,hg⟩ := signedOuter_carriedPrincipal D hq hsp hs S WI
    (signedOuter_carriedSumIdeal D I W hI) hWI
  have hST : S*T = carriedNormPrefixIdeal D S q := by
    have he : q-1+1 = q := Nat.sub_add_cancel (NeZero.pos q)
    exact (show S*T = carriedNormPrefixIdeal D S (q-1+1) from rfl).trans
      (congrArg (carriedNormPrefixIdeal D S) he)
  let c := fun ij : Fin m × Fin n =>
    affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial (a ij.1)) *
      affinePresentationValue ζ hz hq hs.squarefree (denseAffineRawPolynomial (b ij.2))
  let cf := c ∘ (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm
  have hcols : Set.range cf = Set.range c :=
    (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm.surjective.range_comp c
  have hspan : Submodule.span A (Set.range cf) = (pspan g).restrictScalars A := by
    rw [hcols]
    exact (signedOuter_productColumns_span S T _ _ ha hb).trans
      (congrArg (fun I : Ideal B => I.restrictScalars A) (hST.trans hg))
  have read := principalColumnRowZeroGcd_exact D hs hq cf g hspan
  have hr (i : Fin (m*n)) :
      φ (signedOuterFinalPairRowZero (w := w) f a b i) = (β).coord 0 (cf i) :=
    signedOuterFinalPairRowZero_exact D hs hq f hf hw a b i
  have H : φ (signedOuterDenseOrbitWord (w := w) f a b) = g := by
    unfold signedOuterDenseOrbitWord
    rw [signedOuterDenseRowGcd_exact,funext hr,read,hm.normalize_eq_self]
  rw [H]
  exact ⟨hm,hg⟩

end
end PrimeFieldFactorization.RiemannRoch
