module

public import FactorizationAlgebra.RetainedDenseN4Refresh

/-! Compile a denominator norm by literal dense orbit products.
For prefix b, test the original retained Y·σᵇ columns modulo FH,
without inverting Y, rebuilding a basis, or factoring a denominator. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshMod

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u v z : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

abbrev orbitWidth (u s : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => u+(orbitWidth u s r+s)

def freezeRows {q w : ℕ} (a : Fin q → Fin w → K) : Fin q → Fin w → K :=
  let v := Vector.ofFn fun i => denseMaskFreeze (a i)
  fun i => v[i.val]

omit [Field K] [DecidableEq K] in
@[simp] theorem freezeRows_exact {q w : ℕ} (a : Fin q → Fin w → K) :
    freezeRows a = a := by
  funext i j
  simp [freezeRows]


def orbitRows (f : Fin s → K) (ζ : K) (b : DensePivotCancel.Rows K Q u) :
    (r : ℕ) → DensePivotCancel.Rows K Q (orbitWidth u s r)
  | 0 => fun i _ => if i = 0 then 1 else 0
  | r+1 => freezeRows (denseAffinePacketMul f b (DenseOrbitStage.deckRows ζ (orbitRows f ζ b r)))

def convolution (a : Fin u → K) (b : Fin v → K) : Fin (u+v) → K :=
  fun i => denseAffineConvolution a b i.val

omit [DecidableEq K] in
theorem convolution_exact (a : Fin u → K) (b : Fin v → K) : φ (convolution a b) = φ a * φ b := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (convolution a b) j = denseAffineConvolution a b j
  by_cases hj : j < u+v
  · rw [denseCertificateRead,dite_eq_left hj]
    rfl
  · rw [denseCertificateRead,dite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h : ij.1 < u
    · have h' : ¬ ij.2 < v := by omega
      simp [denseCertificateRead,h']
    · simp [denseCertificateRead,h]

/-- Row zero of the full dense orbit product, multiplied by the
actual monic orbit polynomial g, gives the shared modulus H. -/
def modulusRows (f : Fin s → K) (g : Fin v → K) (ζ : K) (b : DensePivotCancel.Rows K Q u) :
    Fin (v+orbitWidth u s Q) → K :=
  convolution g (orbitRows f ζ b Q 0)

noncomputable def modulus (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (b : DensePivotCancel.Rows K Q u) : K[X] := φ (modulusRows f g ζ b)

omit [DecidableEq K] in
theorem modulus_exact (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (b : DensePivotCancel.Rows K Q u) :
    modulus f g ζ b = φ g * φ (orbitRows f ζ b Q 0) := convolution_exact ..

/-- Bounded, purely coefficient-level remainder test against an
already normalized nonzero dense modulus. -/
def remainderCheck {w : ℕ} (a : J → Fin w → K) (H : Fin w → K) : Bool :=
  decide (∀ i : J, ∀ k : Fin w, (denseMaskDiv (a i) H).2 k = 0)

omit [DecidableEq K] in
private theorem zero_word_iff {w : ℕ} (a : Fin w → K) :
    (∀ i, a i = 0) ↔ φ a = 0 := by
  constructor
  · intro h
    simp [denseCertificatePolynomial,h]
  · intro h i
    have hc := congrArg (fun p : K[X] => p.coeff i.val) h
    simpa [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt] using hc

theorem remainderCheck_exact {w : ℕ} (a : J → Fin w → K) (H : Fin w → K)
    (hH : (φ H).Monic) :
    remainderCheck a H = true ↔ ∀ i, φ H ∣ φ (a i) := by
  unfold remainderCheck
  rw [decide_eq_true_eq]
  apply forall_congr' fun i => ?_
  rw [zero_word_iff,(denseMaskDiv_exact _ _ hH).2,modByMonic_eq_zero_iff_dvd hH]

def productRows (f : Fin s → K) (a : DensePivotCancel.Rows K Q u)
    (b : DensePivotCancel.Rows K Q v) : DensePivotCancel.Rows K Q (u+(v+s)) :=
  denseAffinePacketMul f a b

def lhsRows (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (x : DensePivotCancel.Rows K Q z) :
    DensePivotCancel.Rows K Q ((u+(z+s))+s) :=
  denseAffineFoldColumn f (DenseOrbitStage.deckRows (ζ^b.val) (productRows f a x)) ⟨1,hn⟩

abbrev residualWidth (u v z s e : ℕ) (pack : J → DenseMarkedBranchColumn K Q) : ℕ :=
  max ((u+(z+s))+s) (Finset.univ.sup (fun i => e+(v+((pack i).nWidth+s))))

/-- Materialize the exact residual for one original prefix. Here w
is a bounded multiplier candidate in the original slot order. -/
def residualRows {e : ℕ} (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (pack : J → DenseMarkedBranchColumn K Q)
    (w : J → Fin e → K) : DensePivotCancel.Rows K Q (residualWidth u v z s e pack) :=
  fun k l =>
    denseCertificateRead (lhsRows hn f ζ b a x k) l.val -
      ∑ i : J, denseAffineConvolution (w i)
        (productRows f (DenseOrbitStage.deckRows (ζ^b.val) br) (pack i).num k) l.val

omit [DecidableEq K] in
theorem residualRows_exact {e : ℕ} (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (pack : J → DenseMarkedBranchColumn K Q)
    (w : J → Fin e → K) (k : J) :
    φ (residualRows hn f ζ b a br x pack w k) =
      φ (lhsRows hn f ζ b a x k) -
        ∑ i : J, φ (w i) * φ (productRows f (DenseOrbitStage.deckRows (ζ^b.val) br) (pack i).num k) := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_sub,finsetSum_coeff]
  simp only [coeff_mul,denseCertificatePolynomial_coeff]
  by_cases hj : j < residualWidth u v z s e pack
  · rw [denseCertificateRead,dite_eq_left hj]
    rfl
  · rw [denseCertificateRead,dite_eq_right hj]
    have ha : ¬ j < (u+(z+s))+s := not_lt.mpr ((le_max_left _ _).trans (not_lt.mp hj))
    rw [denseCertificateRead,dite_eq_right ha]
    have hb (i : J) : j ≥ e+(v+((pack i).nWidth+s)) := by
      exact (Finset.le_sup (f := fun i : J => e+(v+((pack i).nWidth+s))) (Finset.mem_univ _)).trans
        ((le_max_right _ _).trans (not_lt.mp hj))
    have hz : (∑ i : J, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
        denseCertificateRead (w i) ij.1 *
        denseCertificateRead (productRows f (DenseOrbitStage.deckRows (ζ^b.val) br) (pack i).num k) ij.2) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro ij hij
      have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hh := hb i
      by_cases hh' : ij.1 < e
      · have hb' : ¬ ij.2 < v+((pack i).nWidth+s) := by omega
        simp [denseCertificateRead,hb']
      · simp [denseCertificateRead,hh']
    rw [hz,sub_zero]

/-- Embed a dense word by zero extension, not by a second polynomial
encoding. -/
def padWord (a : Fin u → K) (w : ℕ) : Fin w → K := fun i => denseCertificateRead a i.val

omit [DecidableEq K] in
theorem padWord_exact (a : Fin u → K) (w : ℕ) (h : u ≤ w) : φ (padWord a w) = φ a := by
  ext j
  simp only [denseCertificatePolynomial_coeff,padWord,denseCertificateRead]
  by_cases hj : j < w
  · simp [hj]
  · have hj' : ¬ j < u := by omega
    simp [hj,hj']

omit [DecidableEq K] in
private theorem scaleWord_exact (z : K) (a : Fin u → K) :
    φ (fun i => z*a i) = C z * φ a := by
  ext j
  simp only [denseCertificatePolynomial_coeff,coeff_C_mul,denseCertificateRead]
  by_cases hj : j < u <;> simp [hj]

/-- Normalize the actual modulus and check all dense remainders.
The zero-word guard never pretends that division by zero succeeded. -/
def modCheck (a : DensePivotCancel.Rows K Q u) (M : Fin v → K) : Bool :=
  let w := max u v
  let M₀ := denseMaskFreeze M
  let c := denseNormLead M₀
  if c = 0 then false
  else remainderCheck (freezeRows fun i => padWord (a i) w)
    (denseMaskFreeze fun k => c⁻¹ * padWord M₀ w k)

theorem modCheck_exact (a : DensePivotCancel.Rows K Q u) (M : Fin v → K) (hM : φ M ≠ 0) :
    modCheck a M = true ↔ ∀ i, φ M ∣ φ (a i) := by
  unfold modCheck
  dsimp only
  have freeze_id (t : Fin v → K) : denseMaskFreeze t = t := funext (denseMaskFreeze_apply t)
  rw [freeze_id]
  rw [denseNormLead_exact,ite_eq_right (leadingCoeff_ne_zero.mpr hM)]
  rw [freezeRows_exact,show denseMaskFreeze _ = _ from funext (denseMaskFreeze_apply _)]
  have he : φ (fun k : Fin (max u v) => (φ M).leadingCoeff⁻¹ * padWord M (max u v) k) =
      normalize (φ M) := by
    rw [scaleWord_exact,padWord_exact _ _ (le_max_right _ _),normalize_apply,
      coe_normUnit_of_ne_zero hM,mul_comm]
  rw [remainderCheck_exact _ _ (he.symm ▸ monic_normalize hM),he]
  simp only [normalize_dvd_iff,padWord_exact _ _ (le_max_left _ _)]

/-- One complete executable prefix test, with original slot order and
literal multiplier words. Its modulus is the actual F·g·Norm(B). -/
def checkPrefix {e l r : ℕ} (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K) (b : J)
    (B₀ : DensePivotCancel.Rows K Q r) (a : DensePivotCancel.Rows K Q u)
    (br : DensePivotCancel.Rows K Q v) (x : DensePivotCancel.Rows K Q z)
    (pack : J → DenseMarkedBranchColumn K Q) (w : J → Fin e → K) : Bool :=
  modCheck (residualRows hn f ζ b a br x pack w) (convolution f (modulusRows f g ζ B₀))

theorem checkPrefix_exact {e l r : ℕ} (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K) (b : J)
    (B₀ : DensePivotCancel.Rows K Q r) (a : DensePivotCancel.Rows K Q u)
    (br : DensePivotCancel.Rows K Q v) (x : DensePivotCancel.Rows K Q z)
    (pack : J → DenseMarkedBranchColumn K Q) (w : J → Fin e → K)
    (hf : φ f ≠ 0) (hH : modulus f g ζ B₀ ≠ 0) :
    checkPrefix hn f g ζ b B₀ a br x pack w = true ↔
      ∀ k : J, φ f * modulus f g ζ B₀ ∣ φ (residualRows hn f ζ b a br x pack w k) := by
  unfold checkPrefix
  have he : φ (convolution f (modulusRows f g ζ B₀)) = φ f * modulus f g ζ B₀ :=
    convolution_exact ..
  rw [modCheck_exact _ _ (he.symm ▸ mul_ne_zero hf hH),he]


/-- Execute the test at a complementary grade using only the two
original affine wrap words and the collected grade packets. -/
def checkRefreshAt {e l : ℕ} (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (rows : J → J → DenseReducedGrades.Entry K Q)
    (w : J → Fin e → K) : Bool :=
  checkPrefix hn f g ζ b br (orbitRows f ζ a (Q-b.val)) (orbitRows f ζ br (Q-b.val))
    x (fun i => (rows i b).1) w


/-- Every stored entry of the actual grade collector has its original
shared denominator, including the final separately reduced seed. -/
theorem gradeDen {l : ℕ} (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (h : DenseReducedGrades.build hn f g ζ d m a maxShift = some (rows,stages)) (i b : J) :
    φ (rows i b).1.den = C (Q : K) * (φ f * φ g) := by
  let den := DenseComplementaryPacket.commonDen f g Q
  unfold DenseReducedGrades.build at h
  dsimp only at h
  split at h
  · rename_i bank credit table k hcap
    split at h
    · rename_i seed spare hseed
      obtain ⟨received,hcols,hh⟩ := Option.map_eq_some_iff.mp h
      have hr : received = rows := congrArg Prod.fst hh
      subst received
      unfold DenseReducedGrades.collect at hcols
      split at hcols
      · rename_i hsome
        have hfun := Option.some.inj hcols
        rw [← hfun]
        let G := fun (e : DenseReducedGrades.Entries K Q) =>
          φ (e[i.val]).1.den = C (Q : K) * (φ f * φ g)
        have hG {r : ℕ} (b : J) (t : DensePivotRun.State K Q r) :
            G (DenseReducedGrades.entries hn f ζ den d m b t) := by
          unfold G DenseReducedGrades.entries
          rw [Vector.getElem_ofFn]
          change φ den = _
          simpa only [Nat.cast_succ] using DenseComplementaryPacket.commonDen_exact f g Q
        let tab := table.set (Fin.last n)
          (some (DenseReducedGrades.entries hn f ζ den d m (Fin.last n) seed))
        change G ((tab[b.val]).get (hsome b))
        have hwrite (e : DenseReducedGrades.Entries K Q) (ht : tab[b.val] = some e) (he : G e) :
            G ((tab[b.val]).get (hsome b)) := by
          exact (Option.get_of_eq_some (hsome b) ht).symm ▸ he
        by_cases hb : b = Fin.last n
        · subst b
          exact hwrite _ (Vector.getElem_set_self ..) (hG _ seed)
        · have hb' : (Fin.last n).val ≠ b.val := fun H => hb (Fin.ext H.symm)
          have hhcap := DenseReducedGrades.capture_exact hn f ζ den d m a maxShift n (Nat.le_refl n)
          rw [hcap] at hhcap
          have ht : tab[b.val] = DenseReducedGrades.positiveRef hn f ζ den d m a maxShift b := by
            dsimp only [tab]
            rw [Vector.getElem_set_ne _ _ hb',hhcap.2.2 b]
            apply ite_eq_left
            change 0 < n-b.val ∧ n-b.val ≤ n
            simp only [Fin.val_last] at hb'
            omega
          cases hP : DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift
              (DenseComplementaryPacket.grade b) with
          | done t spare =>
            exact hwrite _ (ht.trans (DenseReducedGrades.positiveRef_of_done _ _ _ _ _ _ _ _ _ _ rfl _ _ hP))
              (hG _ t)
          | halted fail =>
            rw [DenseReducedGrades.positiveRef,hP] at ht
            have hz := hsome b
            change (tab[b.val]).isSome = true at hz
            rw [ht] at hz
            cases hz
      · cases hcols
    · cases h
  · cases h


noncomputable section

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
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ
local notation "ι" => algebraMap B L
local notation "base" => algebraMap A B
local instance modDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

def read {r : ℕ} (a : DensePivotCancel.Rows K Q r) : B :=
  (β).equivFun.symm (DensePivotCancel.reveal a)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem mul_read (f : Fin s → K) (hf : φ f = F) (a : DensePivotCancel.Rows K Q u)
    (b : DensePivotCancel.Rows K Q v) :
    read D hs hq (productRows f a b) = read D hs hq a * read D hs hq b := by
  unfold read productRows
  rw [DenseOrbitStage.read_value D hs hq,
    denseAffinePacketMul_value D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,
    ← DenseOrbitStage.read_value D hs hq,← DenseOrbitStage.read_value D hs hq]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem orbit_read (f : Fin s → K) (hf : φ f = F) (b : DensePivotCancel.Rows K Q u) (r : ℕ) :
    read D hs hq (orbitRows f D.zeta b r) = firstRoundedNumeratorPrefix D (read D hs hq b) r := by
  induction r with
  | zero =>
    simp only [orbitRows,firstRoundedNumeratorPrefix,read]
    apply (β).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have Hv : (β) (0 : J) = 1 := by
      apply IsIntegralClosure.algebraMap_injective B A L
      rw [affineMonomialBasis_value,map_one]
      rfl
    rw [← Hv]
    funext j
    rw [Module.Basis.equivFun_apply,Module.Basis.repr_self,Finsupp.single_apply]
    by_cases hj : j = 0 <;> simp [DensePivotCancel.reveal,denseCertificatePolynomial,hj]
  | succ r ih =>
    rw [orbitRows,freezeRows_exact,firstRoundedNumeratorPrefix]
    change read D hs hq (productRows f b _) = _
    rw [mul_read D hs hq f hf]
    unfold read at ih ⊢
    rw [DenseOrbitStage.deck_value D hs hq,ih]

omit [DecidableEq K] in
private theorem fullOrbit_norm (b : B) :
    ι (firstRoundedNumeratorPrefix D b Q) = algebraMap (RatFunc K) L (Algebra.norm (RatFunc K) (ι b)) := by
  classical
  have he (j : ℕ) (x : B) : ι ((τ^j) x) = (σ^j) (ι x) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,algebraMap_galRestrict_apply A,ih]
  have hi : Function.Injective (fun j : J => σ ^ j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : J => σ ^ j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  rw [firstRoundedNumeratorPrefix_product,map_prod,← Fin.prod_univ_eq_prod_range,Algebra.norm_eq_prod_automorphisms]
  simp_rw [he]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

omit [DecidableEq K] in
theorem orbit_rowZero (f : Fin s → K) (hf : φ f = F) (b : DensePivotCancel.Rows K Q u) :
    firstRoundedNumeratorPrefix D (read D hs hq b) Q = base (φ (orbitRows f D.zeta b Q 0)) := by
  let y := read D hs hq b
  let x := firstRoundedNumeratorPrefix D y Q
  have hv : IsIntegral A (ι y) := (IsIntegralClosure.isIntegral_iff («A» := B)).mpr ⟨y,rfl⟩
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm (RatFunc K) hv)
  have he : x = base r := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [show ι x = _ from fullOrbit_norm D y,← hr,← IsScalarTower.algebraMap_apply A (RatFunc K) L,
      IsScalarTower.algebraMap_apply A B L]
  have h0 : (β) (0 : J) = 1 := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [affineMonomialBasis_value,map_one]
    rfl
  have hcoord : (β).equivFun x 0 = r := by
    have hh : base r = r • (β) (0 : J) := by rw [h0,Algebra.smul_def,mul_one]
    rw [he,hh,LinearEquiv.map_smul]
    change r * (β).repr ((β) (0 : J)) 0 = _
    rw [Module.Basis.repr_self,Finsupp.single_eq_same,mul_one]
  change x = _
  rw [he]
  congr 1
  have hX : x = read D hs hq (orbitRows f D.zeta b Q) := (orbit_read D hs hq f hf b Q).symm
  rw [← hcoord,hX]
  simp only [read,LinearEquiv.apply_symm_apply,DensePivotCancel.reveal]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem carry_antitone (I : Ideal B) : Antitone (carriedNormPrefixIdeal D I) := by
  apply antitone_nat_of_succ_le
  intro j
  induction j with
  | zero => exact le_top
  | succ j ih =>
    change I * retainedDeckIdeal D (carriedNormPrefixIdeal D I (j+1)) ≤
      I * retainedDeckIdeal D (carriedNormPrefixIdeal D I j)
    exact Ideal.mul_mono_right (Ideal.map_mono ih)

omit [DecidableEq K] in
theorem modulus_mem (f : Fin s → K) (hf : φ f = F) (g : Fin v → K) (hg : φ g ≠ 0)
    (b : DensePivotCancel.Rows K Q u) (hb : read D hs hq b ≠ 0)
    (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (I : Ideal B) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg))) :
    modulus f g D.zeta b ≠ 0 ∧
    ∀ j ≤ Q, base (modulus f g D.zeta b) ∈
      (Ideal.span {firstRoundedNumeratorPrefix D (read D hs hq b) j}) * carriedNormPrefixIdeal D I j := by
  let y := read D hs hq b
  have hp : firstRoundedNumeratorPrefix D y Q ≠ 0 := by
    rw [firstRoundedNumeratorPrefix_product]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ H => hb ((τ^i).injective (by simpa only [map_zero] using H)))
  have hN := orbit_rowZero D hs hq f hf b
  have hNZ : φ (orbitRows f D.zeta b Q 0) ≠ 0 := by
    intro H
    exact hp (by rw [hN,H,map_zero])
  refine ⟨(by rw [modulus_exact]; exact mul_ne_zero hg hNZ),fun j hj => ?_⟩
  have hjDiv : firstRoundedNumeratorPrefix D y j ∣ firstRoundedNumeratorPrefix D y Q := by
    rw [firstRoundedNumeratorPrefix_product,firstRoundedNumeratorPrefix_product]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hj)
  have hgm : base (φ g) ∈ carriedNormPrefixIdeal D I j := by
    apply (carry_antitone D I hj)
    rw [carriedNormPrefixIdeal_exact D I W hI hW,roundedOrbit_principalIdeal D _ _ hg
      (roundedOrbitPrefix_finite_nonnegative D W hW Q) hgDiv]
    exact Ideal.subset_span (by simp)
  have hBm : base (φ (orbitRows f D.zeta b Q 0)) ∈
      Ideal.span {firstRoundedNumeratorPrefix D y j} := by
    rw [← hN,Ideal.mem_span_singleton]
    exact hjDiv
  rw [modulus_exact,map_mul,mul_comm (base (φ g))]
  exact Ideal.mul_mem_mul hBm hgm


omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem deck_read (a : DensePivotCancel.Rows K Q u) (b : ℕ) :
    read D hs hq (DenseOrbitStage.deckRows (D.zeta^b) a) = (τ^b) (read D hs hq a) := by
  induction b with
  | zero =>
    have H : DenseOrbitStage.deckRows (D.zeta^0) a = a := by
      funext i j
      simp [DenseOrbitStage.deckRows]
    rw [H,pow_zero,AlgEquiv.one_apply]
  | succ b ih =>
    have H : DenseOrbitStage.deckRows (D.zeta^(b+1)) a =
        DenseOrbitStage.deckRows D.zeta (DenseOrbitStage.deckRows (D.zeta^b) a) := by
      funext i j
      simp [DenseOrbitStage.deckRows,pow_succ',mul_pow,mul_assoc]
    rw [H]
    calc
      _ = τ (read D hs hq (DenseOrbitStage.deckRows (D.zeta^b) a)) := DenseOrbitStage.deck_value D hs hq _
      _ = _ := by rw [ih,pow_succ',AlgEquiv.mul_apply]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem fold_read (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (a : DensePivotCancel.Rows K Q u) :
    read D hs hq (denseAffineFoldColumn (w := u+s) f a ⟨1,hn⟩) =
      (β) (⟨1,hn⟩ : J) * read D hs hq a := by
  apply (β).equivFun.injective
  unfold read
  rw [LinearEquiv.apply_symm_apply]
  funext k
  change φ (denseAffineFoldColumn (w := u+s) f a ⟨1,hn⟩ k) = _
  rw [denseAffineFoldColumn_repr D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,
    ← DenseOrbitStage.read_value D hs hq]
  rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem residual_read {e : ℕ} (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (b : J)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (pack : J → DenseMarkedBranchColumn K Q)
    (w : J → Fin e → K) :
    read D hs hq (residualRows hn f D.zeta b a br x pack w) =
      (β) (⟨1,hn⟩ : J) * (τ^b.val) (read D hs hq a * read D hs hq x) -
      (τ^b.val) (read D hs hq br) * ∑ i : J, φ (w i) • read D hs hq (pack i).num := by
  rw [Finset.mul_sum]
  have h (i : J) : (τ^b.val) (read D hs hq br) * (φ (w i) • read D hs hq (pack i).num) =
      φ (w i) • read D hs hq (productRows f (DenseOrbitStage.deckRows (D.zeta^b.val) br) (pack i).num) := by
    rw [mul_smul_comm,mul_read D hs hq f hf,deck_read D hs hq]
  simp_rw [h]
  have hLeft : (β) (⟨1,hn⟩ : J) * (τ^b.val) (read D hs hq a * read D hs hq x) =
      read D hs hq (lhsRows hn f D.zeta b a x) := by
    unfold lhsRows
    rw [fold_read D hs hq hn f hf,deck_read D hs hq,mul_read D hs hq f hf]
  rw [hLeft]
  apply (β).equivFun.injective
  let e := (β).equivFun.toLinearMap
  change e (read D hs hq _) = e (read D hs hq _ - ∑ i : J, φ (w i) • read D hs hq _)
  rw [map_sub,map_sum]
  simp only [map_smul,e,LinearEquiv.coe_toLinearMap,read,LinearEquiv.apply_symm_apply]
  funext k
  simp only [DensePivotCancel.reveal,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact residualRows_exact ..

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem read_dvd {r : ℕ} (M : K[X]) (a : DensePivotCancel.Rows K Q r) :
    (∀ i : J, M ∣ φ (a i)) ↔ base M ∣ read D hs hq a := by
  constructor
  · intro h
    choose w hw using h
    refine ⟨(β).equivFun.symm w,?_⟩
    rw [← Algebra.smul_def]
    apply (β).equivFun.injective
    simp only [read,LinearEquiv.apply_symm_apply,map_smul]
    funext j
    exact hw j
  · rintro ⟨u,hu⟩ i
    refine ⟨(β).equivFun u i,?_⟩
    rw [← Algebra.smul_def] at hu
    have H := congrArg (fun z : B => (β).equivFun z i) hu
    simpa only [read,LinearEquiv.apply_symm_apply,DensePivotCancel.reveal,map_smul,Pi.smul_apply,smul_eq_mul] using H

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem Y_pow (hn : 1 < Q) : ((β) (⟨1,hn⟩ : J))^Q = base F := by
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [map_pow,affineMonomialBasis_value,← IsScalarTower.algebraMap_apply A B L]
  rw [pow_one]
  change (coverBranchCoordinate (F := F) (q := Q)) ^ Q = coverPolynomial F Q F
  exact coverBranchCoordinate_pow

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem shifted_mod_exact (hn : 1 < Q) (H : K[X]) (b : J)
    (J₀ : Ideal B) (a br x : B) (hH : base H ∈ Ideal.span {br} * J₀) :
    a*x ∈ Ideal.span {br} * J₀ ↔
      ∃ y ∈ J₀, base (F*H) ∣ (β) (⟨1,hn⟩ : J) * (τ^b.val) (a*x) -
        (τ^b.val) br * ((β) (⟨1,hn⟩ : J) * (τ^b.val) y) := by
  let Y := (β) (⟨1,hn⟩ : J)
  let t := τ^b.val
  have hnY : Y ≠ 0 := (β).ne_zero _
  have hF : Y^Q = base F := Y_pow D hs hq hn
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Ideal.mem_span_singleton_mul.mp h
    refine ⟨y,hy,?_⟩
    change base (F*H) ∣ Y*t (a*x) - t br * (Y*t y)
    rw [← he,map_mul t br y,show t br*(Y*t y) = Y*(t br*t y) by ring,sub_self]
    exact dvd_zero _
  · rintro ⟨y,hy,r,hr⟩
    change Y*t (a*x) - t br * (Y*t y) = base (F*H)*r at hr
    have hsub : t (a*x-br*y) = base H * (Y^n * r) := by
      apply mul_left_cancel₀ hnY
      rw [map_sub, map_mul t br y]
      calc
        _ = Y*t (a*x) - t br * (Y*t y) := by ring
        _ = base (F*H)*r := hr
        _ = _ := by rw [map_mul,← hF,pow_succ']; ring
    let r₀ := t.symm (Y^n*r)
    have hpre : a*x-br*y = base H*r₀ := by
      apply t.injective
      rw [hsub,map_mul,AlgEquiv.commutes,AlgEquiv.apply_symm_apply]
    have h1 : br*y ∈ Ideal.span {br} * J₀ := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    have h2 : a*x-br*y ∈ Ideal.span {br} * J₀ := by
      rw [hpre,mul_comm (base H) r₀]
      exact Ideal.mul_mem_left _ _ hH
    exact sub_add_cancel (a*x) (br*y) ▸ Ideal.add_mem _ h2 h1


omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem common_factor (hn : 1 < Q) (g : A) :
    coverPolynomial F Q (C (Q : K) * (F*g)) =
      ι ((β) (⟨1,hn⟩ : J)) * complementaryNormDen (F := F) (n := n) g := by
  let m : A →+* L := (AdjoinRoot.of (coverKummerPolynomial F Q)).comp (algebraMap A (RatFunc K))
  let y := coverBranchCoordinate (F := F) (q := Q)
  have hy : ι ((β) (⟨1,hn⟩ : J)) = y := by
    rw [affineMonomialBasis_value]
    simp
    rfl
  rw [hy,complementaryNormDen,issuedMergeDifferent]
  change m (C (Q : K)*(F*g)) = _
  rw [map_mul m,map_mul m,show m F = y^Q from (coverBranchCoordinate_pow (F := F) (q := Q)).symm]
  have hc : m (C (Q : K)) = algebraMap K L (Q : K) := by
    change algebraMap A L (C (Q : K)) = _
    exact (IsScalarTower.algebraMap_apply K A L (Q : K)).symm
  rw [hc,pow_succ,show m g = coverPolynomial F Q g from rfl]
  rw [Nat.cast_succ (R := K)]
  ring

omit [DecidableEq K] in
theorem packet_image (hn : 1 < Q) (hsplit : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W)) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q) (hRows : DenseReducedGrades.Semantics D hs W rows)
    (b : J) (hden : ∀ i, φ (rows i b).1.den = C (Q : K)*(F*g)) :
    Set.range (fun w : J → A => ∑ i : J, w i • read D hs hq (rows i b).1.num) =
      Set.range (fun y : ↥(carriedNormPrefixIdeal D I (Q-b.val)) => (β) (⟨1,hn⟩ : J) * (τ^b.val) y.val) := by
  let c := coverPolynomial F Q (C (Q : K)*(F*g))
  have hc : c ≠ 0 := basePolynomial_map_ne_zero (mul_ne_zero
    ((_root_.map_ne_zero C).mpr (by simpa only [Nat.cast_succ] using hq)) (mul_ne_zero D.monic.ne_zero hg))
  let vec (w : J → A) := ∑ i : J, (algebraMap A (RatFunc K) (w i)) • denseMarkedBranchValue (F := F) (rows i b).1
  let word (w : J → A) := ∑ i : J, w i • read D hs hq (rows i b).1.num
  let y₀ := (β) (⟨1,hn⟩ : J)
  have E (w : J → A) : ι (word w) = c*vec w := by
    unfold word vec
    rw [show ι (∑ i : J, w i • read D hs hq (rows i b).1.num) =
      ∑ i : J, ι (w i • read D hs hq (rows i b).1.num) from
        map_sum (g := ι) (f := fun i : J => w i • read D hs hq (rows i b).1.num) Finset.univ,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ι (read D hs hq (rows i b).1.num) =
        c * denseMarkedBranchValue (F := F) (rows i b).1 := by
      have ht : ι (read D hs hq (rows i b).1.num) =
          coverNumerator F Q (fun j => φ ((rows i b).1.num j)) := by
        rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree]
        exact congrArg (coverNumerator F Q) ((β).equivFun.apply_symm_apply _)
      rw [ht]
      change _ = c * (coverNumerator F Q _ / coverPolynomial F Q _)
      rw [hden]
      change _ = c * (_ / c)
      rw [mul_comm,div_mul_cancel₀ _ hc]
    simp only [Algebra.smul_def]
    rw [map_mul ι,hi,← IsScalarTower.algebraMap_apply A B L,← IsScalarTower.algebraMap_apply A (RatFunc K) L]
    ring
  have E' (y : B) : ι (y₀ * (τ^b.val) y) = c * complementaryNormColumn D g b y := by
    have hdeck (k : ℕ) (y : B) : ι ((τ^k) y) = (σ^k) (ι y) := by
      induction k generalizing y with
      | zero => simp
      | succ k ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,
          algebraMap_galRestrict_apply A,ih]
    rw [map_mul,hdeck,show c = ι y₀ * _ from common_factor D hs hq hn g]
    change _ = _ * (_ / complementaryNormDen (F := F) (n := n) g)
    rw [mul_assoc,mul_comm (complementaryNormDen (F := F) (n := n) g),
      div_mul_cancel₀ _ (complementaryNormDen_ne_zero D hq g hg)]
  change Set.range word = Set.range (fun y : ↥(carriedNormPrefixIdeal D I (Q-b.val)) => y₀ * (τ^b.val) y.val)
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    have hfin := (hRows.coord b (vec w)).mpr
      ⟨w,rfl,fun c' hc' => by
        obtain ⟨a,_,ha⟩ := (hRows.coord b 0).mp (Or.inl rfl)
        -- The zero coordinates are unique; subtract the two rows.
        have hzero : (∑ i : J, (algebraMap A (RatFunc K) ((c'-w) i)) •
            denseMarkedBranchValue (F := F) (rows i b).1) = 0 := by
          simp only [Pi.sub_apply,map_sub,sub_smul,Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hc'.symm
        exact sub_eq_zero.mp ((ha (c'-w) hzero.symm).trans (ha 0 (by simp)).symm)⟩
    obtain ⟨y,hy,he⟩ := (complementaryNormFinite_exact D hs hq hsplit I W hI hW g hg hgDiv b _).mp hfin
    refine ⟨⟨y,hy⟩,?_⟩
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [E',E,he]
  · rintro ⟨y,rfl⟩
    have hf := (complementaryNormFinite_exact D hs hq hsplit I W hI hW g hg hgDiv b _).mpr
      ⟨y.val,y.property,rfl⟩
    obtain ⟨w,hw,_⟩ := (hRows.coord b _).mp hf
    refine ⟨w,?_⟩
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [E,E']
    exact congrArg (c * ·) hw.symm


omit [DecidableEq K] in
/-- The actual retained columns give the modular preimage criterion.
The witnesses are finite dense words, with no claimed extraction
algorithm or tariff. The controller need not divide by Y. -/
theorem prefixCriterion (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (H : A) (b : J)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q) (hRows : DenseReducedGrades.Semantics D hs W rows)
    (hden : ∀ i, φ (rows i b).1.den = C (Q : K)*(F*g))
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z)
    (hH : base H ∈ Ideal.span {read D hs hq br} * carriedNormPrefixIdeal D I (Q-b.val)) :
    read D hs hq a * read D hs hq x ∈ Ideal.span {read D hs hq br} * carriedNormPrefixIdeal D I (Q-b.val) ↔
      ∃ (e : ℕ) (w : J → Fin e → K), ∀ k : J,
        F*H ∣ φ (residualRows hn f D.zeta b a br x (fun i => (rows i b).1) w k) := by
  let y₀ := (β) (⟨1,hn⟩ : J)
  let J₀ := carriedNormPrefixIdeal D I (Q-b.val)
  let word (w : J → A) := ∑ i : J, w i • read D hs hq (rows i b).1.num
  have E : Set.range word = Set.range (fun y : ↥J₀ => y₀ * (τ^b.val) y.val) :=
    packet_image D hs hq hn hsplit I W hI hW g hg hgDiv rows hRows b hden
  rw [shifted_mod_exact D hs hq hn H b J₀ _ _ _ hH]
  constructor
  · rintro ⟨y,hy,hd⟩
    have H0 : y₀ * (τ^b.val) y ∈ Set.range (fun y : ↥J₀ => y₀ * (τ^b.val) y.val) :=
      ⟨⟨y,hy⟩,rfl⟩
    rw [← E] at H0
    obtain ⟨w,hw⟩ := H0
    let p : DenseMarkedBranchColumn K Q := denseBranchFractionOfPolys w 1
    have hp : ∀ i, φ (p.num i) = w i := (denseBranchFractionOfPolys_exact w 1).1
    refine ⟨p.nWidth,p.num,?_⟩
    rw [read_dvd D hs hq,residual_read D hs hq hn f hf,show (∑ i : J, φ (p.num i) •
      read D hs hq (rows i b).1.num) = y₀ * (τ^b.val) y by simp_rw [hp]; exact hw]
    exact hd
  · rintro ⟨e,w,hw⟩
    have H0 : word (fun i => φ (w i)) ∈ Set.range word := ⟨_,rfl⟩
    rw [E] at H0
    obtain ⟨y,hy⟩ := H0
    refine ⟨y.val,y.property,?_⟩
    dsimp only [word] at hy
    rw [read_dvd D hs hq,residual_read D hs hq hn f hf,← hy] at hw
    exact hw

/-- Exact preimage criterion using the original dense orbit products,
one literal shared modulus, and the original actual grade table. -/
theorem checkRefreshAt_iff {l r : ℕ} (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0) (b : J)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : J → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (rows,stages))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (hbr : read D hs hq br ≠ 0) :
    firstRoundedNumeratorPrefix D (read D hs hq a) (Q-b.val) * read D hs hq x ∈
        Ideal.span {firstRoundedNumeratorPrefix D (read D hs hq br) (Q-b.val)} *
          carriedNormPrefixIdeal D I (Q-b.val) ↔
      ∃ (e : ℕ) (w : J → Fin e → K), checkRefreshAt hn f g D.zeta b a br x rows w = true := by
  let A₁ := orbitRows f D.zeta a (Q-b.val)
  let B₁ := orbitRows f D.zeta br (Q-b.val)
  let H := modulus f g D.zeta br
  obtain ⟨hH,hm⟩ := modulus_mem D hs hq f hf g hg br hbr W hW I hI hgDiv
  have hm' := hm (Q-b.val) (Nat.sub_le ..)
  rw [← orbit_read D hs hq f hf br] at hm'
  have hden (i : J) : φ (rows i b).1.den = C (Q : K) * (F * φ g) := by
    rw [gradeDen hn f g D.zeta d₀ m seed maxShift rows stages hbuild i b,hf]
  rw [← orbit_read D hs hq f hf a,← orbit_read D hs hq f hf br]
  rw [prefixCriterion D hs hq hn f hf H b I W hI hW hsplit (φ g) hg hgDiv rows hRows hden A₁ B₁ x hm']
  apply exists_congr fun e => exists_congr fun w => ?_
  unfold checkRefreshAt
  rw [checkPrefix_exact _ _ _ _ _ _ _ _ _ _ _ (hf.symm ▸ D.monic.ne_zero) hH,hf]

/-- The nonzero complementary grades cover precisely the nontrivial
prefixes in the unchanged finite-side criterion of the selected wrap.
The original returned wrap is identified by its decoded two words;
no new solve or choice of a second wrap is made. -/
theorem returnedPreimage_iff {l r : ℕ} (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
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
    (x : DensePivotCancel.Rows K Q z) (o : DenseN4Refresh.Output B L V)
    (ha : read D hs hq a = o.numerator) (hb : read D hs hq br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    read D hs hq x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∀ b : J, b ≠ 0 → ∃ (e : ℕ) (w : J → Fin e → K),
        checkRefreshAt hn f g D.zeta b a br x rows w = true := by
  rw [← ha,← hb] at hcross
  have hb' : read D hs hq br ≠ 0 := hb.symm ▸ hbr
  rw [DenseN4Refresh.idealTest_exact D W hW I hI _ _ _ hb' o.unit hcross]
  let Jp (b : J) := firstRoundedNumeratorPrefix D (read D hs hq a) (Q-b.val) * read D hs hq x ∈
        Ideal.span {firstRoundedNumeratorPrefix D (read D hs hq br) (Q-b.val)} *
          carriedNormPrefixIdeal D I (Q-b.val)
  have he (b : J) : Jp b ↔ ∃ (e : ℕ) (w : J → Fin e → K),
      checkRefreshAt hn f g D.zeta b a br x rows w = true :=
    checkRefreshAt_iff D hs hq hn f hf g hg b I W hI hW hsplit hgDiv
      d₀ m seed maxShift rows stages hbuild hRows a br x hb'
  simp_rw [← he]
  constructor
  · intro H b hb0
    have Hlt : Q-b.val < Q := by
      have ht : 0 < b.val := Nat.pos_of_ne_zero (fun he => hb0 (Fin.ext he))
      omega
    exact H ⟨Q-b.val,Hlt⟩
  · intro H j
    by_cases hj : j = 0
    · subst j
      simp [firstRoundedNumeratorPrefix,carriedNormPrefixIdeal]
    · have hJ : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
      let b : J := ⟨Q-j.val,by omega⟩
      have hb0 : b ≠ 0 := by
        intro he
        have hbad := congrArg Fin.val he
        change Q-j.val = 0 at hbad
        exact (Nat.not_le_of_lt j.isLt) (Nat.sub_eq_zero_iff_le.mp hbad)
      have hs' : Q-b.val = j.val := by dsimp [b]; omega
      simpa only [Jp,hs'] using H b hb0


end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshMod
