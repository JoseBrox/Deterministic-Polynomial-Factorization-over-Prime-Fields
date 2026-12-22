module

public import FactorizationAlgebra.RetainedDensePivotIdeal
public import FactorizationAlgebra.RetainedSignedOuterDenseMerge

/-! The next orbit packet is made directly from the old dense bank:
multiply the original left packets with the literal deck image of each
retained right packet. A fixed width derived from input sizes suffices. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitStage

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d s u n : ℕ}

def deckRows (ζ : K) (a : DensePivotCancel.Rows K q n) : DensePivotCancel.Rows K q n :=
  fun i j => ζ^i.val * a i j

def pad (a : DensePivotCancel.Rows K q u) (n : ℕ) : DensePivotCancel.Rows K q n :=
  fun i j => denseCertificateRead (a i) j.val

def raw (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (i j : Fin q) : DensePivotCancel.Rows K q (u+(n+s)) :=
  denseAffinePacketMul f (a i) (deckRows ζ (DensePivotRun.unpack t.bank[j]))

def words (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (maxShift : ℕ) (i j : Fin q) :
    DensePivotRun.Words K q (u+(n+s)+maxShift) :=
  DensePivotRun.pack (pad (raw f ζ a t i j) _)

def run (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (w : Fin q → ℕ) (maxShift : ℕ) :
    DensePivotRun.Outcome K q (u+(n+s)+maxShift) :=
  DensePivotRun.run w (DensePivotIdeal.productWords (words f ζ a t maxShift))

omit [DecidableEq K] in
theorem pad_exact (a : DensePivotCancel.Rows K q u) (hn : u ≤ n) :
    DensePivotCancel.reveal (pad a n) = DensePivotCancel.reveal a := by
  funext i
  ext j
  simp only [DensePivotCancel.reveal,denseCertificatePolynomial_coeff]
  by_cases hj : j < n
  · simp [pad,denseCertificateRead,hj]
  · have hu : ¬ j < u := by omega
    simp [denseCertificateRead,hj,hu]

omit [DecidableEq K] in
private theorem raw_degree (r : Fin n → K) (hn : r ≠ fun _ => 0) :
    (denseCertificatePolynomial r).natDegree < n := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff r (denseCertificatePolynomial r).natDegree
  rw [coeff_natDegree] at H
  have H' : (denseCertificatePolynomial r).leadingCoeff = 0 := by
    simpa [denseCertificateRead,not_lt.mpr h] using H
  apply hn
  funext j
  have H0 := congrArg (fun p : K[X] => p.coeff j.val) (leadingCoeff_eq_zero.mp H')
  simpa [denseCertificatePolynomial_coeff,denseCertificateRead,j.isLt] using H0

omit [DecidableEq K] in
theorem words_read (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (maxShift : ℕ) (i j : Fin q) :
    DensePivotIdeal.packetColumn (words f ζ a t maxShift i j) =
      DensePivotCancel.reveal (raw f ζ a t i j) := by
  unfold DensePivotIdeal.packetColumn words
  rw [DensePivotRun.unpack_pack,pad_exact _ (Nat.le_add_right _ _)]

theorem words_key (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (w : Fin q → ℕ) (maxShift : ℕ)
    (hw : ∀ i, w i ≤ maxShift) (i j : Fin q) :
    shiftedColumnKey w (DensePivotIdeal.packetColumn (words f ζ a t maxShift i j)) ≤
      q*(u+(n+s)+maxShift) := by
  rw [words_read]
  apply StreamingPivotBank.rawWidth_bound w _ maxShift _ hw
  intro l hl
  apply raw_degree
  intro H
  apply hl
  change denseCertificatePolynomial (raw f ζ a t i j l) = 0
  rw [H]
  simp [denseCertificatePolynomial]

noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "aval" => affinePresentationValue D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "emb" => (algebraMap B L)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem read_value (a : DensePivotCancel.Rows K q n) :
    (β).equivFun.symm (DensePivotCancel.reveal a) = aval (denseAffineRawPolynomial a) := by
  apply (β).equivFun.injective
  rw [LinearEquiv.apply_symm_apply,denseAffineRawPolynomial_value]
  funext i
  change _ = (β).repr (∑ j, denseCertificatePolynomial (a j) • (β) j) i
  rw [(β).repr_sum_self]
  rfl

omit [DecidableEq K] in
private theorem scalePoly (a : Fin n → K) (r : K) :
    denseCertificatePolynomial (fun j => r*a j) = C r * denseCertificatePolynomial a := by
  ext j
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hj : j < n <;> simp [denseCertificateRead,hj]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_cover (a : DensePivotCancel.Rows K q n) :
    emb ((β).equivFun.symm (DensePivotCancel.reveal a)) =
      coverNumerator F q (DensePivotCancel.reveal a) := by
  rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree]
  exact congrArg (coverNumerator F q) ((β).equivFun.apply_symm_apply _)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem deck_value (a : DensePivotCancel.Rows K q n) :
    (β).equivFun.symm (DensePivotCancel.reveal (deckRows D.zeta a)) =
      τ ((β).equivFun.symm (DensePivotCancel.reveal a)) := by
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [algebraMap_galRestrict_apply A,read_cover D hs hq,read_cover D hs hq]
  unfold coverNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let Y : L := AdjoinRoot.root (coverKummerPolynomial F q)
  let c : L := algebraMap (RatFunc K) L ((coverConstant (k := K)) D.zeta)
  let P := denseCertificatePolynomial (a i)
  have hy : σ Y = c*Y := by
    have H := coverKummerGenerator_y F q D.zeta D.zeta_pow_eq_one
    rw [coverChartMap_y] at H
    exact H
  have hP : σ (coverPolynomial F q P) = coverPolynomial F q P :=
    AlgEquiv.commutes σ _
  have hc : coverPolynomial F q (C (D.zeta^i.val)) = c^i.val := by
    change (AdjoinRoot.of (coverKummerPolynomial F q)) (coverConstant (D.zeta^i.val)) = _
    rw [map_pow,map_pow]
    rfl
  change coverPolynomial F q (denseCertificatePolynomial fun j => D.zeta^i.val*a i j)*Y^i.val =
    σ (coverPolynomial F q P*Y^i.val)
  rw [scalePoly,map_mul σ,map_pow σ,hP,hy,mul_pow]
  let m : A →+* L := (AdjoinRoot.of (coverKummerPolynomial F q)).comp (algebraMap A (RatFunc K))
  change m (C (D.zeta^i.val)*P)*Y^i.val = m P*(c^i.val*Y^i.val)
  rw [map_mul m,show m (C (D.zeta^i.val)) = c^i.val from hc]
  ring

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem word_value (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (a : Fin q → DensePivotCancel.Rows K q u) (t : DensePivotRun.State K q n)
    (maxShift : ℕ) (i j : Fin q) :
    (β).equivFun.symm (DensePivotIdeal.packetColumn (words f D.zeta a t maxShift i j)) =
      (β).equivFun.symm (DensePivotCancel.reveal (a i)) *
        τ ((β).equivFun.symm (DensePivotIdeal.bankColumn t j)) := by
  rw [words_read,read_value D hs hq]
  unfold raw
  rw [denseAffinePacketMul_value D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl]
  rw [← read_value D hs hq,← read_value D hs hq,deck_value D hs hq]
  rfl

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem span_basis_values (J : Ideal B) (b : Module.Basis (Fin q) A ↥(affineIdealModule J)) :
    Submodule.span A (Set.range fun i => (b i).val) = J.restrictScalars A := by
  let f := (affineIdealModule J).subtype
  rw [show (fun i => (b i).val) = f ∘ b from rfl,Set.range_comp,← Submodule.map_span,b.span_eq]
  exact (Submodule.map_top f).trans (Submodule.range_subtype _)

omit [FiniteDimensional (RatFunc K) L] in
theorem stage_basis (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (a : Fin q → DensePivotCancel.Rows K q u) (t : DensePivotRun.State K q n)
    (w : Fin q → ℕ) (maxShift : ℕ) (hw : ∀ i, w i ≤ maxShift)
    (I J : Ideal B) (hn : I * retainedDeckIdeal D J ≠ ⊥)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule J))
    (hb : ∀ j, (b j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j)) :
    ∃ t' f', run f D.zeta a t w maxShift = .done t' f' ∧
      (DensePivotRun.reveal t').cols none = 0 ∧
      (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn t' j) j) ∧
      ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule (I * retainedDeckIdeal D J)),
        ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t' j) := by
  have HD := signedOuter_deckColumns_span D J (fun j => (b j).val) (span_basis_values J b)
  refine DensePivotIdeal.product_bank_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    I (retainedDeckIdeal D J) hn _ _ ha HD _ _ ?_ ?_
  · intro i j
    rw [word_value D hs hq f hf a t maxShift i j,← hb j]
  · intro col hc
    obtain ⟨i,j,rfl⟩ := (DensePivotIdeal.mem_columnsProduct _ _).mp hc
    exact words_key f D.zeta a t w maxShift hw i j

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitStage
