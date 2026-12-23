module

public import FactorizationAlgebra.RetainedSignedOuterReturnIdeal

/-! Literal cleared return bank from the original affine columns,
the parked complement cache, and the same emitted numerator. The
quotient bank is a generating family, not yet a pivot-ordered basis. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnBank

variable {K : Type} [Field K] {q s a b r e w : ℕ}
local notation "φ" => denseCertificatePolynomial

def clearing (den : DenseMaskRow K e) (ni : DenseMaskRow K w) : DenseMaskRow K (e+w) :=
  denseMaskFreeze (fun k => denseAffineConvolution den ni k.val)

theorem clearing_exact (den : DenseMaskRow K e) (ni : DenseMaskRow K w) :
    φ (clearing den ni) = φ den * φ ni := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (clearing den ni) j = denseAffineConvolution den ni j
  by_cases hj : j < e+w
  · simp [denseCertificateRead,hj,clearing]
  · rw [denseCertificateRead,dite_eq_right hj]
    symm
    unfold denseAffineConvolution
    apply Finset.sum_eq_zero
    intro kl hkl
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases h : kl.1 < e
    · have h' : ¬ kl.2 < w := by omega
      simp [denseCertificateRead,h']
    · simp [denseCertificateRead,h]

/-- First multiply each original column by the same issued
numerator. This does not rescale or reread the parked cache. -/
def scaledRows (f : DenseMaskRow K s) (num : DensePivotCancel.Rows K q r)
    (left : Fin q → DensePivotCancel.Rows K q a) :
    Fin q → DensePivotCancel.Rows K q (r+(a+s)) :=
  fun i => denseAffinePacketMul f num (left i)

def parkedRows (ζ : K) (cache : Fin q → DensePivotCancel.Rows K q b) :
    Fin q → DensePivotCancel.Rows K q b :=
  fun j => DenseOrbitStage.deckRows ζ (DenseOrbitStage.deckRows ζ (cache j))

abbrev rawWidth (r a b s : ℕ) := (r+(a+s))+(b+s)
abbrev commonWidth (r a b s e w : ℕ) := max (rawWidth r a b s) (e+w)

/-- Keep original pair order, including zero product columns. -/
def products (f : DenseMaskRow K s) (ζ : K) (num : DensePivotCancel.Rows K q r)
    (left : Fin q → DensePivotCancel.Rows K q a) (cache : Fin q → DensePivotCancel.Rows K q b) :
    Fin q × Fin q → DensePivotCancel.Rows K q (rawWidth r a b s) :=
  let l := Vector.ofFn (scaledRows f num left)
  let t := Vector.ofFn (parkedRows ζ cache)
  fun ij => denseAffinePacketMul f l[ij.1.val] t[ij.2.val]

theorem products_read (f : DenseMaskRow K s) (ζ : K) (num : DensePivotCancel.Rows K q r)
    (left : Fin q → DensePivotCancel.Rows K q a) (cache : Fin q → DensePivotCancel.Rows K q b)
    (ij : Fin q × Fin q) :
    products f ζ num left cache ij = denseAffinePacketMul f (scaledRows f num left ij.1)
      (parkedRows ζ cache ij.2) := by
  simp [products]

def divisor (den : DenseMaskRow K e) (ni : DenseMaskRow K w) (width : ℕ) : DenseMaskRow K width :=
  SignedOuterDenominatorCursor.padRow (clearing den ni) width

variable [DecidableEq K]

/-- One homogeneous padded divider; never substitutes NS or d for
the actual monic clearing scalar d·NI. -/
def divide (f : DenseMaskRow K s) (ζ : K) (pkt : SignedOuterDenseNumerator.Packet K q r e)
    (ni : DenseMaskRow K w) (left : Fin q → DensePivotCancel.Rows K q a)
    (cache : Fin q → DensePivotCancel.Rows K q b) :
    Fin q × Fin q → Fin q →
      DenseMaskRow K (commonWidth r a b s e w) × DenseMaskRow K (commonWidth r a b s e w) :=
  signedOuterDenseDivCells (divisor pkt.denominator ni _)
    (fun ij => DenseOrbitStage.pad (products f ζ pkt.rows left cache ij) _)

def consume (f : DenseMaskRow K s) (ζ : K) (pkt : SignedOuterDenseNumerator.Packet K q r e)
    (ni : DenseMaskRow K w) (left : Fin q → DensePivotCancel.Rows K q a)
    (cache : DensePivotRun.State K q b) :
    Fin q × Fin q → Fin q →
      DenseMaskRow K (commonWidth r a b s e w) × DenseMaskRow K (commonWidth r a b s e w) :=
  divide f ζ pkt ni left (SignedOuterSeed.rows cache)

noncomputable section

variable {F : K[X]} {d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "σ" => retainedDeckIdeal D
local notation "deck" => coverPrincipalFinsuppDeck D
def readColumn {k : ℕ} (rows : DensePivotCancel.Rows K q k) : B :=
  (β).equivFun.symm (DensePivotCancel.reveal rows)
local notation "val" => readColumn D hs hq
local notation "pSpan" => fun (t : A) => (Ideal.span {algebraMap A B t} : Ideal B)
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [DecidableEq K] in
theorem mul_value (f : DenseMaskRow K s) (hf : φ f = F)
    (l : DensePivotCancel.Rows K q a) (t : DensePivotCancel.Rows K q b) :
    val (denseAffinePacketMul (w := a+(b+s)) f l t) = val l * val t := by
  simp_rw [readColumn,DenseOrbitStage.read_value D hs hq]
  exact denseAffinePacketMul_value D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl l t

omit [DecidableEq K] in
private theorem scalar_family_span {ι O : Type} [CommRing O] [Algebra A O]
    (x : O) (I : Ideal O) (b : ι → O)
    (h : Submodule.span A (Set.range b) = I.restrictScalars A) :
    Submodule.span A (Set.range fun i => x*b i) = ((Ideal.span {x})*I).restrictScalars A := by
  let f : O →ₗ[A] O := LinearMap.mulLeft A x
  change Submodule.span A (Set.range (f ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,h]
  ext y
  rw [Submodule.mem_map]
  change (∃ z, z ∈ I ∧ x*z = y) ↔ y ∈ Ideal.span {x} * I
  exact Ideal.mem_span_singleton_mul.symm

omit [FiniteDimensional (RatFunc K) L] [DecidableEq K] in
set_option maxHeartbeats 1300000 in
theorem product_span (f : DenseMaskRow K s) (hf : φ f = F)
    (num : DensePivotCancel.Rows K q r) (I T : Ideal B)
    (left : Fin q → DensePivotCancel.Rows K q a)
    (cache : Fin q → DensePivotCancel.Rows K q b)
    (ha : Submodule.span A (Set.range fun i => val (left i)) = I.restrictScalars A)
    (ht : Submodule.span A (Set.range fun j => val (cache j)) = T.restrictScalars A) :
    Submodule.span A (Set.range fun ij => val (products f D.zeta num left cache ij)) =
      (Ideal.span {val num} * I * σ (σ T)).restrictScalars A := by
  have HL : Submodule.span A (Set.range fun i => val (scaledRows f num left i)) =
      (Ideal.span {val num} * I).restrictScalars A := by
    simp_rw [scaledRows,mul_value D hs hq f hf]
    exact scalar_family_span (val num) I _ ha
  have H1 := signedOuter_deckColumns_span D T (fun j => val (cache j)) ht
  simp only [readColumn,← DenseOrbitStage.deck_value D hs hq] at H1
  have H2 := signedOuter_deckColumns_span D (σ T) (fun j =>
    val (DenseOrbitStage.deckRows D.zeta (cache j))) H1
  simp only [readColumn,← DenseOrbitStage.deck_value D hs hq] at H2
  simp_rw [products_read,mul_value D hs hq f hf]
  exact signedOuter_productColumns_span _ _ _ _ HL H2

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem base_injective : Function.Injective (algebraMap A B) := by
  intro x y he
  apply sub_eq_zero.mp
  by_contra hn
  apply (basePolynomial_map_ne_zero (F := F) (q := q) hn)
  change algebraMap A L (x-y) = 0
  rw [IsScalarTower.algebraMap_apply A B L,map_sub,he,sub_self,map_zero]

omit [FiniteDimensional (RatFunc K) L] in
theorem divide_exact (f : DenseMaskRow K s) (hf : φ f = F)
    (pkt : SignedOuterDenseNumerator.Packet K q r e) (ni : DenseMaskRow K w)
    (I T C : Ideal B) (left : Fin q → DensePivotCancel.Rows K q a)
    (cache : Fin q → DensePivotCancel.Rows K q b)
    (ha : Submodule.span A (Set.range fun i => val (left i)) = I.restrictScalars A)
    (ht : Submodule.span A (Set.range fun j => val (cache j)) = T.restrictScalars A)
    (hden : (φ pkt.denominator).Monic) (hni : (φ ni).Monic)
    (hC : pSpan (φ pkt.denominator * φ ni) * C = Ideal.span {val pkt.rows} * I * σ (σ T)) :
    let Q := divide f D.zeta pkt ni left cache
    (∀ i j, (Q i j).2 = (fun _ => 0)) ∧
    (∀ i, algebraMap A B (φ pkt.denominator * φ ni) * val (fun j => (Q i j).1) =
      val (products f D.zeta pkt.rows left cache i)) ∧
    Submodule.span A (Set.range fun i => val (fun j => (Q i j).1)) = C.restrictScalars A := by
  dsimp only
  let width := commonWidth r a b s e w
  let scalar := divisor pkt.denominator ni width
  let G := fun ij => DenseOrbitStage.pad (products f D.zeta pkt.rows left cache ij) width
  have hscalar : φ scalar = φ pkt.denominator * φ ni := by
    change φ (SignedOuterDenominatorCursor.padRow (clearing pkt.denominator ni) width) = _
    rw [SignedOuterDenominatorCursor.padRow_exact _ (le_max_right _ _),clearing_exact]
  have hG : Submodule.span A (Set.range (signedOuterDenseColumn (β) G)) =
      (pSpan (φ scalar) * C).restrictScalars A := by
    have HE : signedOuterDenseColumn (β) G = fun ij => val (products f D.zeta pkt.rows left cache ij) := by
      funext ij
      exact congrArg (β).equivFun.symm (DenseOrbitStage.pad_exact _ (le_max_left _ _))
    rw [hscalar,hC,HE]
    exact product_span D hs hq f hf pkt.rows I T left cache ha ht
  obtain ⟨hr,hrecover,hQ⟩ := signedOuterDenseDivide_span (β) scalar
    (hscalar.symm ▸ hden.mul hni) (base_injective (F := F) (q := q)) G C hG
  refine ⟨hr,?_,hQ⟩
  intro i
  have H := hrecover i
  rw [hscalar] at H
  exact H.trans (congrArg (β).equivFun.symm (DenseOrbitStage.pad_exact _ (le_max_left _ _)))

end
noncomputable section

variable {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)

set_option maxHeartbeats 2000000 in
/-- The actual selected output and the original parked .done cache
determine a literal q²-column bank spanning the returned affine ideal.
No extra solver, divisor support, or proposed output basis is an input. -/
theorem received_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (left : Fin (n+1) → DensePivotCancel.Rows K (n+1) a)
    (ha : Submodule.span A (Set.range fun i => readColumn D hs hq (left i)) = I.restrictScalars A)
    (shift : Fin (n+1) → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta left shift = ci)
    (cs : SignedOuterCursor.Outcome K (n+1) (SignedOuterCursor.seedWidth a shift)
      (SignedOuterCursor.prefinalWidth a s shift) s)
    (hh : SignedOuterCursor.run f D.zeta left shift = cs) :
    ∃ (cache : DensePivotRun.State K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
      (cr : Option ℕ) (prep : SignedOuterReducedMerge.Packet K (n+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (bas : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ)
      (pkt : SignedOuterDenseNumerator.Packet K (n+1) _ _),
      ci = .done cache cr ∧
      SignedOuterReducedMerge.consume f D.zeta left shift ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta left ci cs = some den ∧
      SignedOuterDenseNumerator.run f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator = some pkt ∧
      pkt.denominator = den.denominator ∧
      (φ den.wordI).Monic ∧ (φ pkt.denominator).Monic ∧
      SignedOuterDenseNumerator.value F pkt = (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) bas = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧ (∀ p : P, 0 ≤ R (.inl p)) ∧
      (∀ i j, (consume f D.zeta pkt den.wordI left cache i j).2 = (fun _ => 0)) ∧
      Submodule.span A (Set.range fun i =>
        readColumn D hs hq (fun j => (consume f D.zeta pkt den.wordI left cache i j).1)) =
        (IOf R).restrictScalars A := by
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,hc,hcache,hprep,hden,hpkt,hpd,hmI,hmD,hv,hR,hr,hfin,hIdeal⟩ :=
    SignedOuterReturnIdeal.run_received D hs hq prime hsp I W hI hW left ha shift f hf ci hi cs hh
  have Hcache : Submodule.span A (Set.range fun j => readColumn D hs hq (SignedOuterSeed.rows cache j)) =
      (carriedNormPrefixIdeal D I n).restrictScalars A := by
    simpa only [readColumn,SignedOuterSeed.rows_read,DenseOrbitPrefix.bankSpan] using hcache
  have H := divide_exact D hs hq f hf pkt den.wordI I (carriedNormPrefixIdeal D I n) (IOf R)
    left (SignedOuterSeed.rows cache) ha Hcache hmD hmI hIdeal
  exact ⟨cache,cr,prep,den,bas,R,g,pkt,hc,hprep,hden,hpkt,hpd,hmI,hmD,hv,hR,hr,hfin,H.1,H.2.2⟩

end

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnBank
