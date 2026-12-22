module

public import FactorizationAlgebra.RetainedSignedOuterHermite

/-! The exact old Cramer box can read the determinant degree from
the issued pivot diagonal. This changes neither the reference
Hermite solver nor its selected coefficient vector. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterPivotBox

variable {K : Type} [Field K] [DecidableEq K] {q u v w : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

omit [NeZero q] in
/-- For an all-nonzero nonidentity term, compare its actual
indexed row keys with the pivots. A permutation preserves the
total row shifts and the total tie-break indices. -/
theorem perm_degree_lt (M : Matrix (Fin q) (Fin q) K[X]) (w : Fin q → ℕ)
    (hp : ∀ j, ShiftPivot w (fun i => M i j) j)
    (σ : Equiv.Perm (Fin q)) (hs : σ ≠ 1) (hn : ∀ j, M (σ j) j ≠ 0) :
    (∑ j, (M (σ j) j).natDegree) < ∑ j, (M j j).natDegree := by
  have hd (j : Fin q) : M j j ≠ 0 := (hp j).1
  have hle (j : Fin q) : shiftedRowKey w (fun i => M i j) (σ j) ≤
      shiftedRowKey w (fun i => M i j) j :=
    (shiftedRowKey_le w (fun i => M i j) (σ j)).trans_eq (hp j).2.symm
  obtain ⟨j,hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! h
    exact hs (Equiv.ext fun j => h j)
  have hlt : shiftedRowKey w (fun i => M i j) (σ j) < shiftedRowKey w (fun i => M i j) j := by
    apply lt_of_le_of_ne (hle j)
    intro he
    exact hj (shiftedPivot_unique w (fun i => M i j) ⟨hn j,he.trans (hp j).2⟩ (hp j))
  have hslt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
    ⟨j,Finset.mem_univ _,hlt⟩
  simp only [shiftedRowKey,hn,hd,ite_false,Nat.mul_add,Finset.sum_add_distrib,← Finset.mul_sum] at hslt
  rw [Equiv.sum_comp σ w,Equiv.sum_comp σ (fun i : Fin q => i.val)] at hslt
  have H : q * (∑ j, (M (σ j) j).natDegree) < q * (∑ j, (M j j).natDegree) := by omega
  exact lt_of_mul_lt_mul_left H (Nat.zero_le q)

omit [NeZero q] in
/-- Only the diagonal term survives at its total degree. Permutations
with a zero factor are discarded even when this degree is zero. -/
theorem det_natDegree_eq_pivot_sum (M : Matrix (Fin q) (Fin q) K[X]) (w : Fin q → ℕ)
    (hp : ∀ j, ShiftPivot w (fun i => M i j) j) :
    M.det.natDegree = ∑ j, (M j j).natDegree := by
  classical
  let D := ∑ j, (M j j).natDegree
  let prod (σ : Equiv.Perm (Fin q)) := ∏ j, M (σ j) j
  have hdiag : (prod 1).natDegree = D := by
    unfold prod D
    rw [Polynomial.natDegree_prod]
    · rfl
    · exact fun j _ => (hp j).1
  have hdiagN : prod 1 ≠ 0 := by
    unfold prod
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (hp j).1)
  have hother (σ : Equiv.Perm (Fin q)) (hs : σ ≠ 1) (k : ℕ) (hk : D ≤ k) :
      (Equiv.Perm.sign σ • prod σ).coeff k = 0 := by
    by_cases hz : ∃ j, M (σ j) j = 0
    · obtain ⟨j,hj⟩ := hz
      have H : prod σ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [H,smul_zero,coeff_zero]
    · push Not at hz
      have H : (prod σ).natDegree < k := by
        unfold prod
        rw [Polynomial.natDegree_prod _ _ (fun j _ => hz j)]
        exact (perm_degree_lt M w hp σ hs hz).trans_le hk
      rw [AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt H,smul_zero]
  have htop : M.det.coeff D = (prod 1).coeff D := by
    rw [Matrix.det_apply]
    change (∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ • prod σ).coeff D = _
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin q))]
    · simp
    · exact fun σ _ hσ => hother σ hσ D le_rfl
    · simp
  have htopN : M.det.coeff D ≠ 0 := by
    rw [htop,← hdiag,Polynomial.coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hdiagN
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_)
    (Polynomial.le_natDegree_of_ne_zero htopN)
  intro k hk
  rw [Matrix.det_apply]
  change (∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ • prod σ).coeff k = 0
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hs : σ = 1
  · subst σ
    simp only [map_one,one_smul]
    exact coeff_eq_zero_of_natDegree_lt (hdiag.trans_lt hk)
  · exact hother σ hs k hk.le

/-- Compute the determinant degree statistic directly from the
actual received diagonal coefficient rows. -/
def pivotDegree (p : SignedOuterReducedMerge.Packet K q u v) : ℕ :=
  ∑ j, denseMaskDegree (SignedOuterReducedMerge.quotient p j j)

def width (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (i : Fin q) : ℕ :=
  infinityUniformNumeratorCap (denseMaskDegree den) (SignedOuterHermite.requirements (q := q) den) +
    ∑ j ∈ Finset.univ.erase i, SignedOuterHermite.columnCaps p j
    + 1 - pivotDegree p

omit [NeZero q] in
theorem pivotDegree_exact (p : SignedOuterReducedMerge.Packet K q u v) (w : Fin q → ℕ)
    (hp : ∀ i, ShiftPivot w (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient p i)) i) :
    (Matrix.det (fun i j => SignedOuterHermite.columns p j i)).natDegree = pivotDegree p := by
  let M : Matrix (Fin q) (Fin q) K[X] := fun i j => SignedOuterHermite.columns p j i
  have H (j : Fin q) : ShiftPivot w (fun i => M i j) j := hp j
  change M.det.natDegree = _
  rw [det_natDegree_eq_pivot_sum M w H]
  unfold M pivotDegree SignedOuterHermite.columns
  simp only [denseMaskDegree_exact]

omit [NeZero q] in
theorem width_eq (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (w : Fin q → ℕ)
    (hp : ∀ i, ShiftPivot w (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient p i)) i) :
    width p den = SignedOuterHermite.width p den := by
  unfold width SignedOuterHermite.width hermiteMultiplierWidth
  rw [pivotDegree_exact p w hp]

variable {F : K[X]} [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Supply the same width via its diagonal formula at the reference
solver interface. This does not lower the solver into a bit model. -/
noncomputable def run (d : ℕ) (ζ : K) (p : SignedOuterReducedMerge.Packet K q u v)
    (den : DenseMaskRow K w) : Option (CoverFunctionField F q) :=
  SignedOuterHermite.solveAndRead F d ζ (SignedOuterHermite.columns p)
    (φ den) (denseMaskDegree den) (width p den) (SignedOuterHermite.requirements den)

omit [NeZero q] in
theorem run_eq (d : ℕ) (ζ : K) (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (w : Fin q → ℕ)
    (hp : ∀ i, ShiftPivot w (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient p i)) i) :
    run (F := F) d ζ p den = SignedOuterHermite.run (F := F) d ζ p den := by
  unfold run SignedOuterHermite.run
  rw [width_eq p den w hp]

noncomputable section

variable {d : ℕ} [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D

/-- The issued finite prep already certifies the pivot witness.
The actual same returned packet and denominator give precisely
the existing Cramer box and old selected reference merge section. -/
theorem run_received_exact (prime : q.Prime) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (m : ℤ) (hWu : ∀ j : Fin q, W (.inr j) = m)
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) {s : ℕ} (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K q (SignedOuterDenominatorCursor.cachedWidth u s w))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta a w = ci)
    (cs : SignedOuterCursor.Outcome K q (SignedOuterCursor.seedWidth u w)
      (SignedOuterCursor.prefinalWidth u s w) s)
    (hh : SignedOuterCursor.run f D.zeta a w = cs) :
    ∃ (prep : SignedOuterReducedMerge.Packet K q _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (b : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ),
      SignedOuterReducedMerge.consume f D.zeta a w ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta a ci cs = some den ∧
      width prep den.denominator = SignedOuterHermite.width prep den.denominator ∧
      run (F := F) d D.zeta prep den.denominator = some (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b = some (R,g) := by
  obtain ⟨prep,den,b,R,g,hprep,hden,_,_,hg,hR,_⟩ :=
    SignedOuterHermite.run_received_exact D hs hq prime hsp I W hI hW m hWu a ha w f hf ci hi cs hh
  obtain ⟨_,_,_,_,_,_,prep',_,_,_,hprep',_,_,hpiv,_⟩ :=
    SignedOuterReducedMerge.consume_exact D hs hq prime hsp I W hI hW a ha w f hf ci hi cs hh
  have E : prep' = prep := Option.some.inj (hprep'.symm.trans hprep)
  subst prep'
  exact ⟨prep,den,b,R,g,hprep,hden,width_eq prep den.denominator w hpiv,
    (run_eq d D.zeta prep den.denominator w hpiv).trans hg,hR⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterPivotBox
