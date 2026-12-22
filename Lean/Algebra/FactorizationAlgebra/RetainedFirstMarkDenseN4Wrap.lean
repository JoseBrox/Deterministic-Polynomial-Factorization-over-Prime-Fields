module

public import FactorizationAlgebra.RetainedDenseN4Wrap
public import FactorizationAlgebra.RetainedFirstMarkN4

/-! The first marked norm columns already have a literal common
denominator `(X-t)Y^n`. Multiply their numerator and denominator by
Y to obtain the central polynomial `(X-t)F` for the dense cyclic unit.
The existing reduced-column scalar/shift program is kept unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Wrap

variable {K : Type} [Field K] {n s : ℕ}
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

def firstLinear (t : K) : Fin 2 → K :=
  fun i => if i.val = 0 then -t else 1

def firstCentralDen (f : Fin s → K) (t : K) : Fin (2+s) → K :=
  DenseRefreshMod.convolution (firstLinear t) f

def monomialRow (a : K) (e : ℕ) : Fin (e+1) → K :=
  fun i => if i.val = e then a else 0

def firstColumnRaw (t : K) (b i : Ix) : Block K (n+1) :=
  ⟨2,(firstMarkNormColumn t b i).num⟩

def firstColumnBeforeFold (d : ℕ) (ζ t : K) (b i : Ix) : Block K (n+1) :=
  sumBlocks fun j : Ix =>
    scale (monomialRow (firstMarkPhaseCoeff ζ b j i) (firstMarkInfinityShift d b j i))
      (firstColumnRaw t b j)

def oneY (hn : 1 < n+1) : Block K (n+1) :=
  ⟨1,fun j _ => if j = ⟨1,hn⟩ then 1 else 0⟩

/-- Entire first-mark column bank in the original power basis, with
central denominator. No reconstructed field value is read. -/
def firstFraction (hn : 1 < n+1) (f : Fin s → K) (d : ℕ) (ζ t : K)
    (b i : Ix) : DenseMarkedBranchColumn K (n+1) :=
  let p := product f (oneY hn) (firstColumnBeforeFold d ζ t b i)
  ⟨p.width,2+s,p.rows,firstCentralDen f t⟩

noncomputable section

theorem firstLinear_exact (t : K) : φ (firstLinear t) = X-C t := by
  simp [firstLinear,denseCertificatePolynomial,Fin.sum_univ_succ,← C_mul_X_pow_eq_monomial,
    sub_eq_add_neg,add_comm]

theorem firstCentralDen_exact (f : Fin s → K) (t : K) :
    φ (firstCentralDen f t) = (X-C t) * φ f := by
  rw [firstCentralDen,DenseRefreshMod.convolution_exact,firstLinear_exact]

theorem monomialRow_exact (a : K) (e : ℕ) : φ (monomialRow a e) = C a * X^e := by
  rw [C_mul_X_pow_eq_monomial,denseCertificatePolynomial,Finset.sum_eq_single
    (⟨e,Nat.lt_succ_self e⟩ : Fin (e+1))]
  · simp [monomialRow]
  · intro j _ hj
    have H : j.val ≠ e := fun h => hj (Fin.ext h)
    simp [monomialRow,H]
  · simp

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "L" => CoverFunctionField F (n+1)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))
local notation "P" => coverPolynomial F (n+1)

theorem oneY_read (hn : 1 < n+1) : read (F := F) (oneY hn) = (Y₀ : L) := by
  unfold read coverNumerator
  rw [Finset.sum_eq_single (⟨1,hn⟩ : Ix)]
  · have H : φ ((oneY hn : Block K (n+1)).rows ⟨1,hn⟩) = 1 := by
      change φ (fun _ : Fin 1 => (1 : K)) = 1
      rw [denseCertificatePolynomial,Fin.sum_univ_one]
      simp
    change P (φ ((oneY hn : Block K (n+1)).rows ⟨1,hn⟩)) * (Y₀ : L)^1 = _
    rw [H,pow_one,show P (1 : K[X]) = 1 by simp [coverPolynomial],one_mul]
  · intro j _ hj
    simp [oneY,hj,denseCertificatePolynomial,coverPolynomial]
  · simp

private theorem firstRaw_den (t : K) (b i : Ix) :
    read (F := F) ⟨2,(firstMarkNormColumn t b i).den⟩ = P (X-C t) * Y₀^n := by
  unfold read coverNumerator
  rw [Finset.sum_eq_single (Fin.last n)]
  · change P (φ (firstMarkNormAtom t true (Fin.last n) (Fin.last n))) * _ = _
    have H : firstMarkNormAtom t true (Fin.last n) (Fin.last n) = firstLinear t := by
      funext j
      simp [firstMarkNormAtom,firstLinear]
    rw [H,firstLinear_exact]
    rfl
  · intro j _ hj
    simp [firstMarkNormColumn,firstMarkNormAtom,hj,denseCertificatePolynomial,coverPolynomial]
  · simp

private theorem firstRaw_read (t : K) (b i : Ix) :
    firstMarkInfinityRawValue (F := F) t b i =
      read (F := F) (firstColumnRaw t b i) / (P (X-C t) * Y₀^n) := by
  let a := firstMarkNormColumn t b i
  have H (w : ℕ) (r : Ix → Fin w → K) :
      branchCoverMk F (n+1) (denseAffineRawPolynomial r) = read (F := F) ⟨w,r⟩ :=
    preparedRowPolynomial_value _
  change branchCoverMk F (n+1) (denseAffineRawPolynomial a.num) /
    branchCoverMk F (n+1) (denseAffineRawPolynomial a.den) = _
  rw [H,H]
  exact congrArg (read (F := F) (firstColumnRaw t b i) / ·) (firstRaw_den t b i)

theorem firstColumnBeforeFold_read (t : K) (b i : Ix) :
    read (F := F) (firstColumnBeforeFold d D.zeta t b i) /
      (P (X-C t) * Y₀^n) = firstMarkInfinityReducedValue D t b i := by
  rw [firstColumnBeforeFold,sum_read,Finset.sum_div,firstMarkInfinityReducedValue]
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_read,monomialRow_exact,firstMarkInfinityChange,firstRaw_read,mul_div_assoc]

include hs hq in
theorem firstFraction_read (hn : 1 < n+1) (f : Fin s → K) (hf : φ f = F)
    (t : K) (b i : Ix) :
    denseMarkedBranchValue (F := F) (firstFraction hn f d D.zeta t b i) =
      firstMarkInfinityReducedValue D t b i := by
  let a := firstColumnBeforeFold d D.zeta t b i
  have hY := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  change read (F := F) (product f (oneY hn) a) / P (φ (firstCentralDen f t)) = _
  rw [product_read D hs hq f hf,oneY_read,firstCentralDen_exact,hf]
  have hbase : P ((X-C t)*F) = Y₀ * (P (X-C t) * Y₀^n) := by
    let m : K[X] →+* L := (AdjoinRoot.of (coverKummerPolynomial F (n+1))).comp
      (algebraMap K[X] (RatFunc K))
    change m ((X-C t)*F) = _
    rw [map_mul m,show m F = Y₀^(n+1) from (coverBranchCoordinate_pow (F := F) (q := (n+1))).symm,
      pow_succ]
    change P (X-C t) * (Y₀^n * Y₀) = _
    ring
  rw [hbase,mul_div_mul_left _ _ hY]
  exact firstColumnBeforeFold_read D t b i

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Wrap
