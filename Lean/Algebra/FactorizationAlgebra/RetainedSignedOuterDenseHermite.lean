module

public import FactorizationAlgebra.RetainedSignedOuterInfinityMerge

/-! The exact old boxed Hermite solver, from the dense radicand
and the actual received quotient rows. No sparse polynomial or
function-field computation is needed to obtain its selected vector. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenseHermite

variable {K : Type} [Field K] [DecidableEq K] {m q s u v w : ℕ}

local notation "φ" => denseCertificatePolynomial

/-- Preserve the existing reverse-index convention even past the
row's degree; the bounded coefficient reader supplies zero there. -/
def reverseRead (a : DenseMaskRow K w) (k : ℕ) : K :=
  denseCertificateRead a (Polynomial.revAtFun (denseMaskDegree a) k)

theorem reverseRead_eq (a : DenseMaskRow K w) (k : ℕ) :
    reverseRead a k = reverseCoeffRead (φ a) k := by
  rw [reverseRead,reverseCoeffRead,denseMaskDegree_exact,denseCertificatePolynomial_coeff]

theorem reverseRead_outside (a : DenseMaskRow K w) {k : ℕ} (h : denseMaskDegree a < k) :
    reverseRead a k = 0 := by
  rw [reverseRead_eq,reverseCoeffRead]
  rw [denseMaskDegree_exact] at h
  rw [show Polynomial.revAtFun (φ a).natDegree k = k by
    simp [Polynomial.revAtFun,not_le.mpr h]]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt h

theorem leadingRead_eq (a : DenseMaskRow K w) :
    denseCertificateRead a (denseMaskDegree a) = (φ a).leadingCoeff := by
  rw [denseMaskDegree_exact,← denseCertificatePolynomial_coeff,Polynomial.coeff_natDegree]

/-- Row weights alone cannot determine a column height: a zero row
must not contribute its artificial degree zero at a high Y-power. -/
def tables (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (a : Fin m → Fin q → DenseMaskRow K w) : HermiteJetTables K m q where
  radicand := reverseRead f
  colRev := fun i j => reverseRead (a i j)
  height := fun i =>
    (Finset.univ.filter fun j => denseCertificateRead (a i j) (denseMaskDegree (a i j)) ≠ 0).sup
      (fun j => denseMaskDegree (a i j) + j.val * d)
  weight := fun i j => denseMaskDegree (a i j) + j.val * d
  phase := fun j => ζ⁻¹ ^ j.val

/-- Literal equality of every table field, including beyond the
stored width, filtered heights, weights and original sheet phases. -/
theorem tables_eq (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (a : Fin m → Fin q → DenseMaskRow K w) :
    tables f d ζ a = buildHermiteJetTables (φ f) d ζ (fun i j => φ (a i j)) := by
  have hr {n : ℕ} (a : DenseMaskRow K n) : reverseRead a = reverseCoeffRead (φ a) :=
    funext (reverseRead_eq a)
  simp only [tables,buildHermiteJetTables,hr,leadingRead_eq]
  simp only [denseMaskDegree_exact]

/-- Run the unchanged first-selector on the dense table; it is not
a second solve, and the iterate and both index orders are unchanged. -/
def selectRows (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (a : Fin m → Fin q → DenseMaskRow K w) (cDegree : ℕ)
    (width : Fin m → ℕ) (req : Fin q → ℤ) : Option (CoeffIndex width → K) :=
  let T := tables f d ζ a
  let H := hermiteJetCap T width
  let order := hermiteCommonOrders req H cDegree
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  solveHermiteMeet width order (hermitePreparedJet T powers H width order)

theorem selectRows_eq (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (a : Fin m → Fin q → DenseMaskRow K w) (cDegree : ℕ)
    (width : Fin m → ℕ) (req : Fin q → ℤ) :
    selectRows f d ζ a cDegree width req =
      solveHermitePrepared (φ f) d ζ (fun i j => φ (a i j)) cDegree width req := by
  unfold selectRows solveHermitePrepared
  rw [tables_eq]


/-- No replacement quotient rows, width box or requirements. The
carried named-sheet coefficients are the only signed data of W read
by the dense selected-vector computation. -/
def select (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : Fin q → ℤ)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    Option (CoeffIndex (SignedOuterInfinityMerge.width p den old) → K) :=
  selectRows f d ζ (SignedOuterReducedMerge.quotient p) (denseMaskDegree den)
    (SignedOuterInfinityMerge.width p den old) (SignedOuterInfinityMerge.requirements den old)

theorem select_eq (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : Fin q → ℤ)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    select f d ζ old p den =
      solveHermitePrepared (φ f) d ζ (SignedOuterHermite.columns p) (denseMaskDegree den)
        (SignedOuterInfinityMerge.width p den old) (SignedOuterInfinityMerge.requirements den old) :=
  selectRows_eq f d ζ _ _ _ _

variable {F : K[X]} [Fact (Irreducible (coverKummerPolynomial F q))]

/-- The selected dense vector represents precisely the section of
the previous reference caller. Only this readback uses the cover field. -/
theorem read_eq (f : DenseMaskRow K s) (hf : φ f = F) (d : ℕ) (ζ : K) (W : SplitCoverDivisor F q)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    (select f d ζ (SignedOuterInfinityMerge.sheets W) p den).map
      (hermiteCommonSection (F := F) (SignedOuterHermite.columns p) (φ den)
        (SignedOuterInfinityMerge.width p den (SignedOuterInfinityMerge.sheets W))) =
      SignedOuterInfinityMerge.run d ζ W p den := by
  rw [select_eq,hf]
  rfl

end PrimeFieldFactorization.RiemannRoch.SignedOuterDenseHermite
