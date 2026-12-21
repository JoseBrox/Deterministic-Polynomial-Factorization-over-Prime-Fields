module

public import FactorizationAlgebra.RetainedDenseBranchFractions

/-! Read the normalized leading Laurent coefficient from an actual
common fraction. Hensel data are computed only to the required jet;
lower coefficients are explicitly checked before giving a residue. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {q v a : ℕ}

local notation "φ" => denseCertificatePolynomial

def denseNormLead (p : DenseMaskRow K a) : K :=
  denseCertificateRead p (denseMaskDegree p)

def denseNormReverse (p : DenseMaskRow K a) (k : ℕ) : K :=
  denseCertificateRead p (Polynomial.revAt (denseMaskDegree p) k)

def denseNormJetWeight (d : ℕ) (p : DenseMarkedBranchColumn K q) (i : Fin q) : ℕ :=
  denseMaskDegree (p.num i) + i.val*d

def denseNormJetHeight (d : ℕ) (p : DenseMarkedBranchColumn K q) : ℕ :=
  (Finset.univ.filter fun i => denseNormLead (p.num i) ≠ 0).sup (denseNormJetWeight d p)

def denseNormNumeratorJet (f : DenseMaskRow K v) (d : ℕ) (p : DenseMarkedBranchColumn K q)
    (alpha : K) (k : ℕ) : K :=
  finiteInfinityJetRow (denseNormReverse f) (fun i => denseNormReverse (p.num i))
    (fun i => denseNormJetHeight d p - denseNormJetWeight d p i) alpha k

def denseNormJetIndex (d : ℕ) (p : DenseMarkedBranchColumn K q) (m w : ℤ) : ℤ :=
  (denseNormJetHeight d p : ℤ) - denseMaskDegree p.den - m - w

def denseNormJetResidue (f : DenseMaskRow K v) (d : ℕ) (p : DenseMarkedBranchColumn K q)
    (alpha : K) (m w : ℤ) : K :=
  let k := denseNormJetIndex d p m w
  if k < 0 then 0 else denseNormNumeratorJet f d p alpha k.toNat / denseNormLead p.den

/-- Refuse zero denominators or a nonvanishing coefficient strictly
before the requested one. If the requested index is negative, the
lower interval is empty and the legitimate read is zero. -/
def denseNormLeadingRead (f : DenseMaskRow K v) (d : ℕ) (p : DenseMarkedBranchColumn K q)
    (alpha : K) (m w : ℤ) : Option K :=
  if denseNormLead p.den = 0 then none
  else if ∀ k : Fin (denseNormJetIndex d p m w).toNat, denseNormNumeratorJet f d p alpha k = 0 then
    some (denseNormJetResidue f d p alpha m w)
  else none

theorem denseNormLead_exact (p : DenseMaskRow K a) :
    denseNormLead p = (φ p).leadingCoeff := by
  rw [denseNormLead,denseMaskDegree_exact,← denseCertificatePolynomial_coeff,coeff_natDegree]

theorem denseNormReverse_exact (p : DenseMaskRow K a) (k : ℕ) :
    denseNormReverse p k = (φ p).reverse.coeff k := by
  rw [denseNormReverse,denseMaskDegree_exact,coeff_reverse,denseCertificatePolynomial_coeff]

theorem denseNormJetHeight_exact (d : ℕ) (p : DenseMarkedBranchColumn K q) :
    denseNormJetHeight d p = infinityHeight d (fun i => φ (p.num i)) := by
  classical
  have E : (Finset.univ.filter fun i : Fin q => denseNormLead (p.num i) ≠ 0) =
      (Finset.univ.filter fun i : Fin q => φ (p.num i) ≠ 0) := by
    ext i
    simp [denseNormLead_exact,leadingCoeff_eq_zero]
  have hW : denseNormJetWeight d p = infinityWeight d (fun i => φ (p.num i)) := by
    funext i
    simp only [denseNormJetWeight,infinityWeight,denseMaskDegree_exact]
  unfold infinityHeight denseNormJetHeight
  rw [E,hW]
  congr 1
  ext i
  simp

variable {F : K[X]} {d : ℕ} (D : SplitKummerInfinityData F q d)

theorem denseNormNumeratorJet_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K q) (j : Fin q) (k : ℕ) :
    denseNormNumeratorJet f d p (D.alpha j) k =
      kummerNumeratorRow D (fun i => φ (p.num i)) j k := by
  have hF : denseNormReverse f = fun t => F.reverse.coeff t := funext fun t =>
    (denseNormReverse_exact f t).trans (congrArg (fun z : K[X] => z.reverse.coeff t) hf)
  have hP : (fun i => denseNormReverse (p.num i)) = fun i t => (φ (p.num i)).reverse.coeff t :=
    funext fun i => funext (denseNormReverse_exact (p.num i))
  unfold denseNormNumeratorJet kummerNumeratorRow
  simp only [hF,hP,denseNormJetHeight_exact,denseNormJetWeight,infinityWeight,denseMaskDegree_exact]

noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]

omit [DecidableEq K] [NeZero q] in
theorem denseNormFraction_mul (p : DenseMarkedBranchColumn K q) (hc : φ p.den ≠ 0) :
    coverPolynomial F q (φ p.den) * denseMarkedBranchValue (F := F) p =
      coverNumerator F q (fun i => φ (p.num i)) := by
  unfold denseMarkedBranchValue
  rw [← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (basePolynomial_map_ne_zero hc)]

omit [NeZero q] in
theorem denseNormLeadingRead_accept_iff (hq : (q : K) ≠ 0)
    (f : DenseMaskRow K v) (hf : φ f = F) (p : DenseMarkedBranchColumn K q)
    (hc : φ p.den ≠ 0) (hx : denseMarkedBranchValue (F := F) p ≠ 0)
    (m w : ℤ) (j : Fin q) :
    (denseNormLeadingRead f d p (D.alpha j) m w).isSome ↔
      -(m+w) ≤ coverInfinityOrder D j (denseMarkedBranchValue (F := F) p) := by
  have hL : denseNormLead p.den ≠ 0 := (denseNormLead_exact p.den).symm ▸ leadingCoeff_ne_zero.mpr hc
  unfold denseNormLeadingRead
  rw [ite_eq_right hL]
  have hk : (denseNormJetIndex d p m w).toNat =
      numeratorJetLength (-(m+w)) (infinityHeight d (fun i => φ (p.num i))) (φ p.den).natDegree := by
    unfold denseNormJetIndex numeratorJetLength
    rw [denseNormJetHeight_exact,denseMaskDegree_exact]
    congr 1
    omega
  have H := kummerNumeratorRows_vanish_iff_order D hq _ hx _ hc _ (denseNormFraction_mul (F := F) p hc)
    j (-(m+w))
  have HE : (∀ k : Fin (denseNormJetIndex d p m w).toNat, denseNormNumeratorJet f d p (D.alpha j) k = 0) ↔
      -(m+w) ≤ coverInfinityOrder D j (denseMarkedBranchValue (F := F) p) := by
    rw [← H,← hk]
    constructor
    · intro h k hk'
      rw [← denseNormNumeratorJet_exact D f hf]
      exact h ⟨k,hk'⟩
    · intro h k
      rw [denseNormNumeratorJet_exact D f hf]
      exact h k.val k.isLt
  split_ifs with h
  · exact ⟨fun _ => HE.mp h,fun _ => rfl⟩
  · exact ⟨fun hr => False.elim (Bool.noConfusion hr),fun hr => False.elim (h (HE.mpr hr))⟩

theorem denseNormLeadingRead_exact (hq : (q : K) ≠ 0)
    (f : DenseMaskRow K v) (hf : φ f = F) (p : DenseMarkedBranchColumn K q)
    (hc : φ p.den ≠ 0) (hx : denseMarkedBranchValue (F := F) p ≠ 0)
    (m : ℤ) (w : Fin q → ℤ)
    (hh : normInfinityHeight D w (denseMarkedBranchValue (F := F) p) ≤ m) (j : Fin q) :
    denseNormLeadingRead f d p (D.alpha j) m (w j) =
      some ((normInfinityScaled D w (denseMarkedBranchValue (F := F) p) m j).coeff 0) := by
  have hL : denseNormLead p.den ≠ 0 := (denseNormLead_exact p.den).symm ▸ leadingCoeff_ne_zero.mpr hc
  have H := hh
  simp only [normInfinityHeight,Finset.sup'_le_iff,Finset.mem_univ,true_implies] at H
  have horder : -(m+w j) ≤ coverInfinityOrder D j (denseMarkedBranchValue (F := F) p) := by
    have := H j
    omega
  have hpass := (denseNormLeadingRead_accept_iff D hq f hf p hc hx m (w j) j).2 horder
  unfold denseNormLeadingRead at hpass ⊢
  rw [ite_eq_right hL] at hpass ⊢
  split_ifs at hpass ⊢ with hguard
  · congr 1
    unfold denseNormJetResidue denseNormJetIndex
    simp only [denseNormJetHeight_exact,denseMaskDegree_exact,denseNormLead_exact,
      denseNormNumeratorJet_exact D f hf]
    exact (normInfinity_scaledCoeff_jet D w hq _ _ hc _ (denseNormFraction_mul (F := F) p hc) m hh j).symm
  · contradiction

end
end PrimeFieldFactorization.RiemannRoch
