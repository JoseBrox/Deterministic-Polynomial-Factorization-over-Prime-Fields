module

public import FactorizationAlgebra.RetainedDenseRefreshMod

/-! The finite coefficient space of the same returned-wrap congruences.
Normalize the literal modulus, retain only degrees below it, and obtain
each matrix entry by evaluating the existing residual on a coordinate
unit. This uses no second solve or chosen affine basis. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshMatrix
open DenseRefreshMod

variable {K : Type} [Field K] [DecidableEq K] {n s u v z w l e h : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- Literal coefficient normalization of the existing modulus, not
monic division by an unchecked nonmonic word. -/
def normalizeWord (M : Fin w → K) : Fin w → K :=
  denseMaskFreeze fun i => (denseNormLead M)⁻¹ * M i

theorem normalizeWord_exact (M : Fin w → K) (hM : φ M ≠ 0) :
    φ (normalizeWord M) = normalize (φ M) := by
  rw [normalize_apply,coe_normUnit_of_ne_zero hM,mul_comm]
  ext j
  simp only [coeff_C_mul,denseCertificatePolynomial_coeff,normalizeWord,
    denseMaskFreeze_apply,denseNormLead_exact,denseCertificateRead]
  by_cases hj : j < w <;> simp [hj]

theorem normalizeWord_degree (M : Fin w → K) (hM : φ M ≠ 0) :
    denseMaskDegree (normalizeWord M) = (φ M).natDegree := by
  rw [denseMaskDegree_exact,normalizeWord_exact M hM,natDegree_normalize]

/-- Divide once, and retain exactly the degrees below the monic modulus. -/
def remainder (M : Fin w → K) (a : Fin u → K) : Fin (denseMaskDegree M) → K :=
  let v := max w u
  let r := (denseMaskDiv (padWord a v) (padWord M v)).2
  denseMaskFreeze fun i => denseCertificateRead r i.val

theorem remainder_coeff (M : Fin w → K) (a : Fin u → K) (hM : (φ M).Monic)
    (i : Fin (denseMaskDegree M)) :
    remainder M a i = (φ a %ₘ φ M).coeff i.val := by
  unfold remainder
  rw [denseMaskFreeze_apply,← denseCertificatePolynomial_coeff]
  have h₀ : (φ (padWord M (max w u))).Monic := by
    rwa [padWord_exact _ _ (le_max_left _ _)]
  rw [(denseMaskDiv_exact _ _ h₀).2,padWord_exact _ _ (le_max_left _ _),padWord_exact _ _ (le_max_right _ _)]

theorem remainder_exact (M : Fin w → K) (a : Fin u → K) (hM : (φ M).Monic) :
    φ (remainder M a) = φ a %ₘ φ M := by
  unfold denseCertificatePolynomial
  simp_rw [remainder_coeff M a hM]
  rw [denseMaskDegree_exact]
  exact sum_modByMonic_coeff hM degree_le_natDegree

theorem remainder_zero (M : Fin w → K) (a : Fin u → K) (hM : (φ M).Monic) :
    (∀ i, remainder M a i = 0) ↔ φ M ∣ φ a := by
  rw [← modByMonic_eq_zero_iff_dvd hM,← remainder_exact M a hM]
  constructor
  · intro H
    simp [denseCertificatePolynomial,H]
  · intro H i
    have H' := congrArg (fun p : K[X] => p.coeff i.val) H
    simpa [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt] using H'

theorem remainder_sub_dvd (M : Fin w → K) (a : Fin u → K) (hM : (φ M).Monic) :
    φ M ∣ φ (remainder M a) - φ a := by
  rw [remainder_exact M a hM]
  exact dvd_modByMonic_sub _ _

omit [DecidableEq K] in
private theorem read_add (a b : Fin w → K) (i : ℕ) :
    denseCertificateRead (a+b) i = denseCertificateRead a i + denseCertificateRead b i := by
  by_cases hi : i < w <;> simp [denseCertificateRead,hi]

omit [DecidableEq K] in
private theorem read_smul (c : K) (a : Fin w → K) (i : ℕ) :
    denseCertificateRead (c • a) i = c * denseCertificateRead a i := by
  by_cases hi : i < w <;> simp [denseCertificateRead,hi,smul_eq_mul]

omit [DecidableEq K] in
private theorem conv_add_left (a b : Fin u → K) (f : Fin v → K) (i : ℕ) :
    denseAffineConvolution (a+b) f i = denseAffineConvolution a f i + denseAffineConvolution b f i := by
  simp only [denseAffineConvolution,read_add,add_mul,Finset.sum_add_distrib]

omit [DecidableEq K] in
private theorem conv_add_right (a : Fin u → K) (f g : Fin v → K) (i : ℕ) :
    denseAffineConvolution a (f+g) i = denseAffineConvolution a f i + denseAffineConvolution a g i := by
  simp only [denseAffineConvolution,read_add,mul_add,Finset.sum_add_distrib]

omit [DecidableEq K] in
private theorem conv_smul_left (c : K) (a : Fin u → K) (f : Fin v → K) (i : ℕ) :
    denseAffineConvolution (c • a) f i = c * denseAffineConvolution a f i := by
  simp only [denseAffineConvolution,read_smul,mul_assoc,Finset.mul_sum]

omit [DecidableEq K] in
private theorem conv_smul_right (c : K) (a : Fin u → K) (f : Fin v → K) (i : ℕ) :
    denseAffineConvolution a (c • f) i = c * denseAffineConvolution a f i := by
  simp only [denseAffineConvolution,read_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

omit [DecidableEq K] in
private theorem fold_add (f : Fin s → K) (a b : DensePivotCancel.Rows K Q u)
    (j : J) : denseAffineFoldColumn (w := w) f (a+b) j =
      denseAffineFoldColumn f a j + denseAffineFoldColumn f b j := by
  funext i k
  unfold denseAffineFoldColumn
  by_cases H : j.val ≤ i.val <;> simp only [H,dite_true,dite_false,Pi.add_apply,read_add,conv_add_left]

omit [DecidableEq K] in
private theorem fold_smul (f : Fin s → K) (c : K) (a : DensePivotCancel.Rows K Q u)
    (j : J) : denseAffineFoldColumn (w := w) f (c • a) j =
      c • denseAffineFoldColumn f a j := by
  funext i k
  unfold denseAffineFoldColumn
  by_cases H : j.val ≤ i.val <;> simp only [H,dite_true,dite_false,Pi.smul_apply,read_smul,
    conv_smul_left,smul_eq_mul]

omit [DecidableEq K] in
private theorem product_add (f : Fin s → K) (a : DensePivotCancel.Rows K Q u)
    (x y : DensePivotCancel.Rows K Q z) :
    productRows f a (x+y) = productRows f a x + productRows f a y := by
  funext i k
  simp only [productRows,denseAffinePacketMul,fold_add,Pi.add_apply,conv_add_right,Finset.sum_add_distrib]

omit [DecidableEq K] in
private theorem product_smul (f : Fin s → K) (a : DensePivotCancel.Rows K Q u)
    (c : K) (x : DensePivotCancel.Rows K Q z) :
    productRows f a (c • x) = c • productRows f a x := by
  funext i k
  simp only [productRows,denseAffinePacketMul,fold_smul,Pi.smul_apply,conv_smul_right,
    smul_eq_mul,Finset.mul_sum]

omit [DecidableEq K] in
private theorem deck_add (ζ : K) (a b : DensePivotCancel.Rows K Q u) :
    DenseOrbitStage.deckRows ζ (a+b) = DenseOrbitStage.deckRows ζ a + DenseOrbitStage.deckRows ζ b := by
  funext i k
  simp only [DenseOrbitStage.deckRows,Pi.add_apply,mul_add]

omit [DecidableEq K] in
private theorem deck_smul (ζ c : K) (a : DensePivotCancel.Rows K Q u) :
    DenseOrbitStage.deckRows ζ (c • a) = c • DenseOrbitStage.deckRows ζ a := by
  funext i k
  simp only [DenseOrbitStage.deckRows,Pi.smul_apply,smul_eq_mul,mul_left_comm]

omit [DecidableEq K] in
private theorem lhs_add (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (x y : DensePivotCancel.Rows K Q z) :
    lhsRows hn f ζ b a (x+y) = lhsRows hn f ζ b a x + lhsRows hn f ζ b a y := by
  unfold lhsRows
  rw [product_add,deck_add,fold_add]

omit [DecidableEq K] in
private theorem lhs_smul (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (c : K) (x : DensePivotCancel.Rows K Q z) :
    lhsRows hn f ζ b a (c • x) = c • lhsRows hn f ζ b a x := by
  unfold lhsRows
  rw [product_smul,deck_smul,fold_smul]

omit [DecidableEq K] in
theorem residual_add (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (p : J → DenseMarkedBranchColumn K Q) (x y : DensePivotCancel.Rows K Q z)
    (v₁ v₂ : J → Fin e → K) :
    residualRows hn f ζ b a br (x+y) p (v₁+v₂) =
      residualRows hn f ζ b a br x p v₁ + residualRows hn f ζ b a br y p v₂ := by
  funext i k
  simp only [residualRows,lhs_add,Pi.add_apply,read_add,conv_add_left,Finset.sum_add_distrib]
  ring

omit [DecidableEq K] in
theorem residual_smul (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (p : J → DenseMarkedBranchColumn K Q) (c : K) (x : DensePivotCancel.Rows K Q z)
    (v₁ : J → Fin e → K) :
    residualRows hn f ζ b a br (c • x) p (c • v₁) =
      c • residualRows hn f ζ b a br x p v₁ := by
  funext i k
  simp only [residualRows,lhs_smul,Pi.smul_apply,read_smul,conv_smul_left,
    smul_eq_mul,← Finset.mul_sum,mul_sub]

omit [DecidableEq K] in
private theorem polynomial_add (a b : Fin w → K) : φ (a+b) = φ a + φ b := by
  ext j
  simp only [denseCertificatePolynomial_coeff,coeff_add,read_add]

omit [DecidableEq K] in
private theorem polynomial_smul (c : K) (a : Fin w → K) : φ (c • a) = c • φ a := by
  ext j
  simp only [denseCertificatePolynomial_coeff,Polynomial.smul_eq_C_mul,coeff_C_mul,read_smul]

theorem remainder_add (M : Fin w → K) (hM : (φ M).Monic) (a b : Fin u → K) :
    remainder M (a+b) = remainder M a + remainder M b := by
  funext i
  simp only [Pi.add_apply,remainder_coeff M _ hM,polynomial_add,add_modByMonic,coeff_add]

theorem remainder_smul (M : Fin w → K) (hM : (φ M).Monic) (c : K) (a : Fin u → K) :
    remainder M (c • a) = c • remainder M a := by
  funext i
  simp only [Pi.smul_apply,remainder_coeff M _ hM,polynomial_smul]
  rw [smul_modByMonic,Polynomial.smul_eq_C_mul,coeff_C_mul,smul_eq_mul]

/-- Replacing every multiplier by its actual dense remainder changes
no row's divisibility, even if the original proposed widths differ. -/
theorem trimWitness_iff (M : Fin w → K) (hM : (φ M).Monic) (hn : 1 < Q)
    (f : Fin s → K) (ζ : K) (b : J) (a : DensePivotCancel.Rows K Q u)
    (br : DensePivotCancel.Rows K Q v) (p : J → DenseMarkedBranchColumn K Q)
    (x : DensePivotCancel.Rows K Q z) (v₁ : J → Fin e → K) (k : J) :
    (φ M ∣ φ (residualRows hn f ζ b a br x p (fun i => remainder M (v₁ i)) k)) ↔
      (φ M ∣ φ (residualRows hn f ζ b a br x p v₁ k)) := by
  apply dvd_iff_dvd_of_dvd_sub
  rw [residualRows_exact,residualRows_exact]
  let T (i : J) := φ (productRows f (DenseOrbitStage.deckRows (ζ^b.val) br) (p i).num k)
  have he : (φ (lhsRows hn f ζ b a x k) - ∑ i : J, φ (remainder M (v₁ i)) * T i) -
      (φ (lhsRows hn f ζ b a x k) - ∑ i : J, φ (v₁ i) * T i) =
      -(∑ i : J, (φ (remainder M (v₁ i)) - φ (v₁ i)) * T i) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  change φ M ∣ (φ (lhsRows hn f ζ b a x k) - ∑ i : J, φ (remainder M (v₁ i)) * T i) -
    (φ (lhsRows hn f ζ b a x k) - ∑ i : J, φ (v₁ i) * T i)
  rw [he,dvd_neg]
  exact Finset.dvd_sum fun i _ => (remainder_sub_dvd M (v₁ i) hM).mul_right _

/-- Each grade uses the row of its own multiplier variables. There
are no columns for the tautological prefix of length zero. -/
abbrev Vars (n t : ℕ) := (Fin (n+1) × Fin t) ⊕ (Fin n × Fin (n+1) × Fin t)
abbrev Eqns (n t : ℕ) := Fin n × Fin (n+1) × Fin t

def xWord {t : ℕ} (a : Vars n t → K) : J → Fin t → K := fun i j => a (.inl (i,j))
def wWord {t : ℕ} (a : Vars n t → K) (b : Fin n) : J → Fin t → K := fun i j => a (.inr (b,i,j))

def joinWords {t : ℕ} (a : J → Fin t → K) (mu : Fin n → J → Fin t → K) : Vars n t → K
  | .inl (i,j) => a i j
  | .inr (b,i,j) => mu b i j

omit [Field K] [DecidableEq K] in
@[simp] theorem xWord_join {t : ℕ} (a : J → Fin t → K) (mu : Fin n → J → Fin t → K) :
    xWord (joinWords a mu) = a := rfl
omit [Field K] [DecidableEq K] in
@[simp] theorem wWord_join {t : ℕ} (a : J → Fin t → K) (mu : Fin n → J → Fin t → K) (b : Fin n) :
    wWord (joinWords a mu) b = mu b := rfl

/-- The nonzero complementary grades are exactly `Fin.succ b`.
Each equation is one actual dense remainder coefficient. -/
def probe (M : Fin w → K) (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (r : Eqns n (denseMaskDegree M)) (z : Vars n (denseMaskDegree M) → K) : K :=
  let b := r.1.succ
  let R := residualRows hn f ζ b (orbitRows f ζ a (Q-b.val)) (orbitRows f ζ br (Q-b.val))
    (xWord z) (fun i => (rows i b).1) (wWord z r.1)
  remainder M (R r.2.1) r.2.2

private def probe_linear (M : Fin w → K) (hM : (φ M).Monic) (hn : 1 < Q)
    (f : Fin s → K) (ζ : K) (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (r : Eqns n (denseMaskDegree M)) : (Vars n (denseMaskDegree M) → K) →ₗ[K] K where
  toFun := probe M hn f ζ a br rows r
  map_add' x y := by
    have X : xWord (x+y) = xWord x + xWord y := rfl
    have W : wWord (x+y) r.1 = wWord x r.1 + wWord y r.1 := rfl
    simp only [probe,X,W,residual_add,Pi.add_apply,remainder_add _ hM]
  map_smul' c x := by
    have X : xWord (c • x) = c • xWord x := rfl
    have W : wWord (c • x) r.1 = c • wWord x r.1 := rfl
    simp only [probe,X,W,residual_smul,Pi.smul_apply,remainder_smul _ hM,RingHom.id_apply]

/-- All columns physically use coefficient-unit probes of the literal
residual, not supplied matrix entries. The carrier is rectangular. -/
def matrix (M : Fin w → K) (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) :
    Matrix (Eqns n (denseMaskDegree M)) (Vars n (denseMaskDegree M)) K :=
  fun i j => probe M hn f ζ a br rows i (Pi.single j 1)

theorem matrix_apply (M : Fin w → K) (hM : (φ M).Monic) (hn : 1 < Q)
    (f : Fin s → K) (ζ : K) (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) (i : Eqns n (denseMaskDegree M))
    (z : Vars n (denseMaskDegree M) → K) :
    (matrix M hn f ζ a br rows).mulVec z i = probe M hn f ζ a br rows i z := by
  let P := probe_linear M hM hn f ζ a br rows i
  have E : ∑ j : Vars n (denseMaskDegree M), z j • Pi.single j (1 : K) = z := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  change ∑ j, P (Pi.single j 1) * z j = P z
  conv_rhs => rw [← E]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem matrix_kernel (M : Fin w → K) (hM : (φ M).Monic) (hn : 1 < Q)
    (f : Fin s → K) (ζ : K) (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) (z : Vars n (denseMaskDegree M) → K) :
    (matrix M hn f ζ a br rows).mulVec z = 0 ↔
      ∀ (c : Fin n) (k : J), φ M ∣ φ (residualRows hn f ζ c.succ
        (orbitRows f ζ a (Q-c.succ.val)) (orbitRows f ζ br (Q-c.succ.val)) (xWord z)
        (fun i => (rows i c.succ).1) (wWord z c) k) := by
  constructor
  · intro h c k
    apply (remainder_zero _ _ hM).mp
    intro j
    have hz := congrFun h (c,k,j)
    rw [matrix_apply M hM] at hz
    exact hz
  · intro h
    funext i
    obtain ⟨c,k,j⟩ := i
    rw [matrix_apply M hM]
    exact (remainder_zero _ _ hM).mpr (h c k) j

def literalModulus (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (br : DensePivotCancel.Rows K Q v) : Fin (s+(l+orbitWidth v s Q)) → K :=
  normalizeWord (convolution f (modulusRows f g ζ br))

theorem literalModulus_exact (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (br : DensePivotCancel.Rows K Q v) (hf : φ f ≠ 0) (hH : modulus f g ζ br ≠ 0) :
    φ (literalModulus f g ζ br) = normalize (φ f * modulus f g ζ br) := by
  have E : φ (convolution f (modulusRows f g ζ br)) = φ f * modulus f g ζ br := convolution_exact ..
  rw [literalModulus,normalizeWord_exact _ (E.symm ▸ mul_ne_zero hf hH),E]

/-- Projection of the literal rectangular matrix kernel onto the
canonical x-coordinates is exactly the older checked congruence with
unbounded existential multipliers. Each witness is now bounded by
the actual normalized modulus degree. -/
theorem project_iff (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hf : φ f ≠ 0) (hH : modulus f g ζ br ≠ 0)
    (x : J → Fin (denseMaskDegree (literalModulus f g ζ br)) → K) :
    (∃ z, xWord z = x ∧ (matrix (literalModulus f g ζ br) hn f ζ a br rows).mulVec z = 0) ↔
      ∀ (b : J), b ≠ 0 → ∃ (e : ℕ) (mu : J → Fin e → K),
        checkRefreshAt hn f g ζ b a br x rows mu = true := by
  let M := literalModulus f g ζ br
  have he := literalModulus_exact f g ζ br hf hH
  have hM : (φ M).Monic := by
    change (φ (literalModulus f g ζ br)).Monic
    rw [he]
    exact monic_normalize (mul_ne_zero hf hH)
  have chk {e : ℕ} (c : Fin n) (mu : J → Fin e → K) :
      checkRefreshAt hn f g ζ c.succ a br x rows mu = true ↔
      ∀ k : J, φ M ∣ φ (residualRows hn f ζ c.succ
        (orbitRows f ζ a (Q-c.succ.val)) (orbitRows f ζ br (Q-c.succ.val)) x
        (fun i => (rows i c.succ).1) mu k) := by
    unfold checkRefreshAt
    rw [checkPrefix_exact _ _ _ _ _ _ _ _ _ _ _ hf hH]
    simp only [M,he,normalize_dvd_iff]
  change (∃ z, xWord z = x ∧ (matrix M hn f ζ a br rows).mulVec z = 0) ↔ _
  constructor
  · rintro ⟨z,hx,hz⟩ _ hb
    obtain ⟨c,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb
    have H := (matrix_kernel M hM hn f ζ a br rows z).mp hz
    exact ⟨denseMaskDegree M,wWord z c,(chk c _).mpr (hx ▸ H c)⟩
  · intro h
    have H (c : Fin n) := h c.succ c.succ_ne_zero
    choose e mu hmu using H
    let W (c : Fin n) (i : J) := remainder M (mu c i)
    refine ⟨joinWords x W,rfl,(matrix_kernel M hM hn f ζ a br rows _).mpr ?_⟩
    intro c k
    simp only [xWord_join,wWord_join]
    exact (trimWitness_iff M hM hn f ζ c.succ _ _ _ x (mu c) k).mpr ((chk c _).mp (hmu c) k)

noncomputable section

variable {F : K[X]} {d r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "base" => algebraMap A B
local notation "dec" => DenseRefreshMod.read D hs hq
local instance refreshMatrixDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- Canonical projection is the exact finite-side ideal of the same
issued wrap, before its unchanged marked padding translate. -/
theorem returned_projection_iff (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : J → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (rows,stages))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : J → Fin (denseMaskDegree (literalModulus f g D.zeta br)) → K)
    (o : DenseN4Refresh.Output B L V)
    (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    dec x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∃ z, xWord z = x ∧
        (matrix (literalModulus f g D.zeta br) hn f D.zeta a br rows).mulVec z = 0 := by
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br (hb.symm ▸ hbr) W hW I hI hgDiv
  exact (returnedPreimage_iff D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    d₀ m seed maxShift rows stages hbuild hRows a br x o ha hb hbr hcross).trans
      (project_iff hn f g D.zeta a br rows (hf.symm ▸ D.monic.ne_zero) hH x).symm

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_coord {w : ℕ} (a : DensePivotCancel.Rows K Q w) (i : J) :
    (β).equivFun (dec a) i = φ (a i) := by
  rw [DenseRefreshMod.read,LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The actual trimmed residue differs from the original affine
element by a scalar-modulus multiple. -/
theorem read_remainder_dvd (M : Fin w → K) (hM : (φ M).Monic)
    (x : DensePivotCancel.Rows K Q z) :
    base (φ M) ∣ dec (fun i => remainder M (x i)) - dec x := by
  choose t ht using fun i : J => remainder_sub_dvd M (x i) hM
  refine ⟨(β).equivFun.symm t,?_⟩
  rw [← Algebra.smul_def]
  let E := (β).equivFun
  apply E.injective
  change E.toLinearMap (_ - _) = E.toLinearMap (φ M • E.symm t)
  rw [LinearMap.map_sub,LinearMap.map_smul]
  change E (dec _) - E (dec x) = φ M • E (E.symm t)
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp only [E,Pi.sub_apply,Pi.smul_apply,read_coord D hs hq,smul_eq_mul]
  exact ht i

/-- A scalar multiple of the normalized literal modulus belongs to
the same preimage ideal. This is the kernel-lift complement, not a
claim that the projected finite columns have been reduced to a basis. -/
theorem returned_contains_modulus (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (o : DenseN4Refresh.Output B L V)
    (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    base (φ (literalModulus f g D.zeta br)) ∈ effectiveAffineIdeal
      (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) := by
  let H := modulus f g D.zeta br
  obtain ⟨hH,hm⟩ := modulus_mem D hs hq f hf g hg br (hb.symm ▸ hbr) W hW I hI hgDiv
  rw [← ha,← hb] at hcross
  rw [DenseN4Refresh.idealTest_exact D W hW I hI (dec a) (dec br) _ (hb.symm ▸ hbr) o.unit hcross]
  intro j
  have H0 := hm j.val j.isLt.le
  let E := Ideal.span {firstRoundedNumeratorPrefix D (dec br) j.val} * carriedNormPrefixIdeal D I j.val
  change base H ∈ E at H0
  have E' : base (φ (literalModulus f g D.zeta br)) ∈ E := by
    rw [literalModulus_exact f g D.zeta br (hf.symm ▸ D.monic.ne_zero) hH,normalize_apply,map_mul,map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ H0)
  exact Ideal.mul_mem_left _ _ E'

/-- For any supplied dense x word (not necessarily canonical), its
preimage membership is precisely projection of the literal matrix at
the coefficientwise normalized residue of that same x. -/
theorem returned_reduced_projection_iff (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : J → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (rows,stages))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z)
    (o : DenseN4Refresh.Output B L V)
    (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    dec x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∃ z, xWord z = (fun i => remainder (literalModulus f g D.zeta br) (x i)) ∧
        (matrix (literalModulus f g D.zeta br) hn f D.zeta a br rows).mulVec z = 0 := by
  let M := literalModulus f g D.zeta br
  let rx := fun i => remainder M (x i)
  let E := effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
  have hb' : dec br ≠ 0 := hb.symm ▸ hbr
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br hb' W hW I hI hgDiv
  have hM : (φ M).Monic := by
    unfold M
    rw [literalModulus_exact f g D.zeta br (hf.symm ▸ D.monic.ne_zero) hH]
    exact monic_normalize (mul_ne_zero (hf.symm ▸ D.monic.ne_zero) hH)
  have hc : base (φ M) ∈ E :=
    returned_contains_modulus D hs hq f hf g hg I W hI hW hgDiv a br o ha hb hbr hcross
  obtain ⟨y,hy⟩ := read_remainder_dvd D hs hq M hM x
  have hd : dec rx-dec x ∈ E := by
    change dec (fun i => remainder M (x i))-dec x ∈ E
    rw [hy]
    exact Ideal.mul_mem_right _ _ hc
  change dec x ∈ E ↔ _
  have E' : dec x ∈ E ↔ dec rx ∈ E := by
    constructor
    · intro hx
      exact sub_add_cancel (dec rx) (dec x) ▸ E.add_mem hd hx
    · intro hx
      exact sub_sub_cancel (dec rx) (dec x) ▸ E.sub_mem hx hd
  exact E'.trans (returned_projection_iff D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    d₀ m seed maxShift rows stages hbuild hRows a br rx o ha hb hbr hcross)

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshMatrix
