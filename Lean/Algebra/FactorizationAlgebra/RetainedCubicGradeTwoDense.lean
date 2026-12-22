module

public import FactorizationAlgebra.RetainedCubicReceivedN4
public import FactorizationAlgebra.RetainedComplementaryGradeFinite
public import FactorizationAlgebra.AffineDenseFold

/-! A representation of the existing cubic grade-two column directly
from its surviving integral power-basis rows. Use a single fold by Y
and a common Fg denominator, with no function-field fraction read. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K]
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

/-- The expected polynomial rows, used only in the proof. -/
noncomputable def cubicGradeTwoDenseNumerator (ζ : K) (F : K[X]) (v : J → K[X]) : J → K[X] :=
  ![C ((((2+1 : ℕ) : K)⁻¹)*ζ^4)*(F*v 2),
    C (((2+1 : ℕ) : K)⁻¹)*v 0, C ((((2+1 : ℕ) : K)⁻¹)*ζ^2)*v 1]

private theorem cubicGradeTwo_scaled_row {u w : ℕ} (a : K) (v : DenseMaskRow K u) (h : u ≤ w) :
    φ (denseMaskFreeze (fun j : Fin w => a*denseCertificateRead v j.val)) = C a*φ v := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C_mul,denseCertificatePolynomial_coeff]
  by_cases hj : j < w
  · simp [denseCertificateRead,hj]
  · have H : ¬ j < u := by omega
    simp [denseCertificateRead,hj,H]

private theorem cubicGradeTwo_scaled_product {u v w : ℕ} (a : K) (b : DenseMaskRow K u)
    (e : DenseMaskRow K v) (hw : u+v ≤ w) :
    φ (denseMaskFreeze (fun j : Fin w => a*denseAffineConvolution b e j.val)) = C a*(φ b*φ e) := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C_mul,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change denseCertificateRead (denseMaskFreeze (fun k : Fin w => a*denseAffineConvolution b e k.val)) j =
    a*denseAffineConvolution b e j
  by_cases hj : j < w
  · simp [denseCertificateRead,hj]
  · have H : denseAffineConvolution b e j = 0 := by
      unfold denseAffineConvolution
      apply Finset.sum_eq_zero
      intro ij hij
      have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h : ij.1 < u
      · have hk : ¬ ij.2 < v := by omega
        simp [denseCertificateRead,hk]
      · simp [denseCertificateRead,h]
    simp [denseCertificateRead,hj,H]

/-- The shared denominator from two dense rows. -/
def cubicGradeTwoDenseDenRows {u w : ℕ} (f : DenseMaskRow K u) (g : DenseMaskRow K w) :
    DenseMaskRow K (u+w) :=
  denseMaskFreeze fun l => denseAffineConvolution f g l.val

/-- The shared `Fg` row, computed as a single dense convolution. -/
def cubicGradeTwoDenseDen {u : ℕ} (f : DenseMaskRow K u) (g : K[X]) :
    DenseMaskRow K (u+(g.natDegree+1)) :=
  cubicGradeTwoDenseDenRows f (roundedHasseDense g)

/-- The coefficient operation itself takes dense rows. Use the shared
denominator without recomputing it for each column. -/
def cubicGradeTwoDenseWithRows {u n : ℕ} (ζ : K) (f : DenseMaskRow K u)
    (den : DenseMaskRow K n) (widths : J → ℕ) (rows : ∀ i : J, DenseMaskRow K (widths i)) :
    DenseMarkedBranchColumn K (2+1) :=
  let w := u+Finset.univ.sup widths
  let a := ((2+1 : ℕ) : K)⁻¹
  ⟨w,n,
    ![denseMaskFreeze fun l => (a*ζ^4)*denseAffineConvolution f (rows 2) l.val,
      denseMaskFreeze fun l => a*denseCertificateRead (rows 0) l.val,
      denseMaskFreeze fun l => (a*ζ^2)*denseCertificateRead (rows 1) l.val],
    den⟩

/-- Read the three actual survivor rows from the reference polynomial
representation, then scale and make one Y-fold in dense coefficients. -/
def cubicGradeTwoDenseWithDen {u n : ℕ} (ζ : K) (f : DenseMaskRow K u)
    (den : DenseMaskRow K n) (v : J → K[X]) : DenseMarkedBranchColumn K (2+1) :=
  cubicGradeTwoDenseWithRows ζ f den (fun i => (v i).natDegree+1) (fun i => roundedHasseDense (v i))

def cubicGradeTwoDensePacket {u : ℕ} (ζ : K) (f : DenseMaskRow K u)
    (g : K[X]) (v : J → K[X]) : DenseMarkedBranchColumn K (2+1) :=
  cubicGradeTwoDenseWithDen ζ f (cubicGradeTwoDenseDen f g) v

theorem cubicGradeTwoDensePacket_rows {u : ℕ} (ζ : K) (f : DenseMaskRow K u)
    (g : K[X]) (v : J → K[X]) :
    (∀ l : J, φ ((cubicGradeTwoDensePacket ζ f g v).num l) = cubicGradeTwoDenseNumerator ζ (φ f) v l) ∧
      φ (cubicGradeTwoDensePacket ζ f g v).den = φ f*g := by
  let w := u+Finset.univ.sup (fun j : J => (v j).natDegree+1)
  have hw (j : J) : u+((v j).natDegree+1) ≤ w :=
    Nat.add_le_add_left (Finset.le_sup (f := fun i : J => (v i).natDegree+1) (Finset.mem_univ j)) _
  let a := ((2+1 : ℕ) : K)⁻¹
  constructor
  · intro l
    fin_cases l
    · change φ (denseMaskFreeze (fun l : Fin w => (a*ζ^4)*denseAffineConvolution f
        (roundedHasseDense (v 2)) l.val)) = C (a*ζ^4)*(φ f*v 2)
      rw [cubicGradeTwo_scaled_product _ _ _ (hw 2),roundedHasseDense_exact]
    · change φ (denseMaskFreeze (fun l : Fin w => a*denseCertificateRead
        (roundedHasseDense (v 0)) l.val)) = C a*v 0
      rw [cubicGradeTwo_scaled_row _ _ ((Nat.le_add_left _ _).trans (hw 0)),roundedHasseDense_exact]
    · change φ (denseMaskFreeze (fun l : Fin w => (a*ζ^2)*denseCertificateRead
        (roundedHasseDense (v 1)) l.val)) = C (a*ζ^2)*v 1
      rw [cubicGradeTwo_scaled_row _ _ ((Nat.le_add_left _ _).trans (hw 1)),roundedHasseDense_exact]
  · change φ (denseMaskFreeze (fun l : Fin (u+(g.natDegree+1)) =>
      denseAffineConvolution f (roundedHasseDense g) l.val)) = φ f*g
    have H := cubicGradeTwo_scaled_product (1 : K) f (roundedHasseDense g)
      (w := u+(g.natDegree+1)) le_rfl
    simpa only [one_mul,map_one,roundedHasseDense_exact] using H

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "Y" => coverBranchCoordinate (F := F) (q := (2+1))
local notation "c" => algebraMap K L
local notation "κ" => coverPolynomial F (2+1)

variable (D : SplitKummerInfinityData F (2+1) d)
local notation "σ" => coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one

private theorem cubicGradeTwo_κ (a : A) : κ a = algebraMap A L a := by
  rw [IsScalarTower.algebraMap_apply A Kb L]
  rfl

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
include D in
private theorem cubicGradeTwo_deck_κ (a : A) : σ (κ a) = κ a := by
  exact AlgEquiv.commutes σ (algebraMap A Kb a)

include D in
private theorem cubicGradeTwo_deck_Y : σ Y = c D.zeta * Y := by
  have H := coverKummerGenerator_y F (2+1) D.zeta D.zeta_pow_eq_one
  rw [coverChartMap_y] at H
  rw [IsScalarTower.algebraMap_apply K Kb L]
  exact H

include D in
private theorem cubicGradeTwo_deck_c (a : K) : σ (c a) = c a := by
  rw [IsScalarTower.algebraMap_apply K Kb L]
  exact AlgEquiv.commutes σ (algebraMap K Kb a)

private theorem cubicGradeTwo_κ_C (a : K) : κ (C a) = c a := by
  rw [cubicGradeTwo_κ,IsScalarTower.algebraMap_apply K A L]
  rfl

private theorem cubicGradeTwo_κ_mul (a b : A) : κ (a*b) = κ a*κ b := by
  simp only [cubicGradeTwo_κ,map_mul]

variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]

/-- At retained cubic grade two the generic complementary column has
the same double-deck numerator and the very same different denominator. -/
theorem cubicGradeTwoColumn_complementary (g : A) (a : B) :
    cubicGradeTwoColumn D g a = complementaryNormColumn (n := 2) D g (2 : J) a := by
  rw [cubicGradeTwoColumn_read]
  change σ (σ (algebraMap B L a))/cubicGradeTwoDen (F := F) g =
    (σ^2) (algebraMap B L a)/complementaryNormDen (F := F) (n := 2) g
  rw [pow_two,AlgEquiv.mul_apply]
  rfl

omit [IsGalois Kb L] in
include D in
private theorem cubicGradeTwo_dense_numerator (v : J → A) :
    coverNumerator F (2+1) (cubicGradeTwoDenseNumerator D.zeta F v) =
      (c (((2+1 : ℕ) : K)⁻¹))*Y*σ (σ (coverNumerator F (2+1) v)) := by
  let z := D.zeta
  let n₀ := κ (v 0)
  let n₁ := κ (v 1)
  let n₂ := κ (v 2)
  let a := c (((2+1 : ℕ) : K)⁻¹)
  have he (v : J → A) : coverNumerator F (2+1) v = κ (v 0) + κ (v 1)*Y + κ (v 2)*Y^2 := by
    unfold coverNumerator
    rw [Fin.sum_univ_three]
    change κ (v 0)*Y^0+κ (v 1)*Y^1+κ (v 2)*Y^2 = _
    rw [pow_zero,mul_one,pow_one]
  rw [he,he]
  have hv : σ (σ (κ (v 0) + κ (v 1)*Y + κ (v 2)*Y^2)) =
      n₀+n₁*(c z)^2*Y+n₂*(c z)^4*Y^2 := by
    simp only [map_add,map_mul,map_pow,cubicGradeTwo_deck_κ D,cubicGradeTwo_deck_Y D,
      cubicGradeTwo_deck_c D]
    change n₀ + n₁*(c z*(c z*Y)) + n₂*(c z*(c z*Y))^2 = _
    ring
  rw [hv]
  change κ (C ((((2+1 : ℕ) : K)⁻¹)*z^4)*(F*v 2)) +
    κ (C (((2+1 : ℕ) : K)⁻¹)*v 0)*Y +
    κ (C ((((2+1 : ℕ) : K)⁻¹)*z^2)*v 1)*Y^2 = _
  simp only [cubicGradeTwo_κ_mul,cubicGradeTwo_κ_C,map_mul,← coverBranchCoordinate_pow]
  rw [map_pow c z 4,map_pow c z 2]
  change a*(c z)^4*(Y^3*n₂)+a*n₀*Y+a*(c z)^2*n₁*Y^2 = _
  ring

/-- The issued polynomial bank represents exactly the old grade-two
column, with its single literal `F*g` denominator, regardless of
possible cancellable factors in an individual numerator. -/
theorem cubicGradeTwoDensePacket_value {u : ℕ} (hq : ((2+1 : ℕ) : K) ≠ 0) (f : DenseMaskRow K u) (hf : φ f = F) (g : A) (hg : g ≠ 0)
    (a : B) (v : J → A) (ha : algebraMap B L a = coverNumerator F (2+1) v) :
    denseMarkedBranchValue (F := F) (cubicGradeTwoDensePacket D.zeta f g v) =
      cubicGradeTwoColumn D g a := by
  let h3 : K := (2+1 : ℕ)
  have h3' : c h3 ≠ 0 := (map_ne_zero c).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := (2+1)) D.monic
  have hG := basePolynomial_map_ne_zero (F := F) (q := (2+1)) hg
  have hn := cubicGradeTwoDensePacket_rows D.zeta f g v
  rw [hf] at hn
  unfold denseMarkedBranchValue
  rw [funext hn.1,hn.2,cubicGradeTwo_dense_numerator D,cubicGradeTwoColumn_read,ha,
    cubicGradeTwoDen,issuedMergeDifferent,cubicGradeTwo_κ_mul,← coverBranchCoordinate_pow,map_inv₀]
  change (c h3)⁻¹*Y*σ (σ (coverNumerator F (2+1) v))/(Y^3*κ g) =
    σ (σ (coverNumerator F (2+1) v))/(c h3*Y^2*κ g)
  field_simp [h3',hY,hG]

end
end PrimeFieldFactorization.RiemannRoch
