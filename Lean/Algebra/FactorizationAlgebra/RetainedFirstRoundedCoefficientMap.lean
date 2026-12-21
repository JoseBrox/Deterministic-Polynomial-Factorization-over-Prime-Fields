module

public import FactorizationAlgebra.RetainedFirstRoundedRowModuli
public import FactorizationAlgebra.AffineJointMeet

/-! Literal bounded coefficients for the first rounded orbit ideal.
The columns are the original unpadded power-basis monomials of
X-degree below the common modulus M. Every actual prefix/row contributes
all coefficients of its remainder (zero-extended to the degree of M). -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

abbrev FirstRoundedVars (q n : ℕ) := Fin q × Fin n
abbrev FirstRoundedRows (q n : ℕ) := Fin q × (Fin q × Fin n)
abbrev firstRoundedSize (q n : ℕ) := q*n+(q*(q*n)+1)

def firstRoundedColIndex (q n : ℕ) :
    FirstRoundedVars q n ⊕ Fin (q*(q*n)+1) ≃ Fin (firstRoundedSize q n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def firstRoundedRowIndex (q n : ℕ) :
    FirstRoundedRows q n ⊕ Fin (q*n+1) ≃ Fin (firstRoundedSize q n) :=
  ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by unfold firstRoundedSize; omega))

def firstRoundedPaddedMatrix {K : Type} [Field K] {q n : ℕ}
    (entry : FirstRoundedRows q n → FirstRoundedVars q n → K) :
    Matrix (Fin (firstRoundedSize q n)) (Fin (firstRoundedSize q n)) K :=
  fun i j =>
    match (firstRoundedRowIndex q n).symm i, (firstRoundedColIndex q n).symm j with
    | .inl r, .inl a => entry r a
    | _,_ => 0

def firstRoundedTake {K : Type} {q n : ℕ}
    (z : Fin (firstRoundedSize q n) → K) : FirstRoundedVars q n → K :=
  fun a => z (firstRoundedColIndex q n (.inl a))

def firstRoundedPad {K : Type} [Zero K] {q n : ℕ}
    (v : FirstRoundedVars q n → K) (j : Fin (firstRoundedSize q n)) : K :=
  match (firstRoundedColIndex q n).symm j with
  | .inl a => v a
  | .inr _ => 0

@[simp] theorem firstRoundedTake_pad {K : Type} [Zero K] {q n : ℕ}
    (v : FirstRoundedVars q n → K) : firstRoundedTake (firstRoundedPad v) = v := by
  funext a
  simp [firstRoundedTake,firstRoundedPad]

theorem firstRoundedPaddedMatrix_kernel {K : Type} [Field K] {q n : ℕ}
    (entry : FirstRoundedRows q n → FirstRoundedVars q n → K)
    (z : Fin (firstRoundedSize q n) → K) :
    (firstRoundedPaddedMatrix entry).mulVec z = 0 ↔
      ∀ r, ∑ a, entry r a * firstRoundedTake z a = 0 := by
  have E (i : FirstRoundedRows q n ⊕ Fin (q*n+1)) :
      (firstRoundedPaddedMatrix entry).mulVec z (firstRoundedRowIndex q n i) =
        match i with
        | .inl r => ∑ a, entry r a * firstRoundedTake z a
        | .inr _ => 0 := by
    unfold Matrix.mulVec dotProduct
    rw [← (firstRoundedColIndex q n).sum_comp,Fintype.sum_sum_type]
    cases i <;> simp [firstRoundedPaddedMatrix,firstRoundedTake]
  refine ⟨fun h r => (E (.inl r)).symm.trans (congrFun h _),?_⟩
  intro h
  funext j
  obtain ⟨i,rfl⟩ := (firstRoundedRowIndex q n).surjective j
  cases i with
  | inl r => exact (E (.inl r)).trans (h r)
  | inr r => exact E (.inr r)

noncomputable section

set_option maxHeartbeats 300000

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "A" => K[X]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (c : K[X])
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "M" => firstRoundedCommonModulus (q := q) c t
local notation "W" => (Polynomial.natDegree (firstRoundedCommonModulus (q := q) c t))

/-- Proof interpretation of the original finite coefficient vector. -/
def firstRoundedLift : (FirstRoundedVars q W → K) →ₗ[K] B where
  toFun v := ∑ a : FirstRoundedVars q W, v a • ((X^a.2.val : A) • b₀ a.1)
  map_add' x y := by
    change (∑ a : FirstRoundedVars q W, (x a+y a) • _) = _
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by
    change (∑ a : FirstRoundedVars q W, (r*x a) • _) = _
    simp only [RingHom.id_apply,Finset.smul_sum,smul_smul]

private theorem firstRoundedLift_rows (v : FirstRoundedVars q W → K) :
    firstRoundedLift D hs hq t c v =
      ∑ k : Fin q, (∑ e : Fin W, monomial e.val (v (k,e))) • b₀ k := by
  unfold firstRoundedLift
  rw [LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro e _
  rw [← smul_assoc,Polynomial.smul_eq_C_mul,C_mul_X_pow_eq_monomial]

def firstRoundedRemainderWord (x : B) : FirstRoundedVars q W → K :=
  fun a => ((b₀).repr x a.1 %ₘ M).coeff a.2.val

theorem firstRoundedLift_remainderWord (hc : c.Monic) (x : B) :
    firstRoundedLift D hs hq t c (firstRoundedRemainderWord D hs hq t c x) =
      firstRoundedRemainder D hs hq t c x := by
  have hM : (M).Monic := (hc.pow _).mul (monic_X_sub_C _)
  rw [firstRoundedLift_rows]
  apply (b₀).equivFun.injective
  funext k
  change (b₀).repr (∑ i, (∑ e : Fin W,
    monomial e.val (firstRoundedRemainderWord D hs hq t c x (i,e))) • b₀ i) k =
      (b₀).equivFun ((b₀).equivFun.symm _) k
  rw [LinearEquiv.apply_symm_apply]
  have H := congrFun ((b₀).repr_sum_self
    (fun i => ∑ e : Fin W, monomial e.val (firstRoundedRemainderWord D hs hq t c x (i,e)))) k
  refine H.trans ?_
  unfold firstRoundedRemainderWord
  exact sum_modByMonic_coeff (p := (b₀).repr x k) (n := W) hM degree_le_natDegree

variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Linear map giving the original single row's indicated remainder coefficient. -/
def firstRoundedProbe (g : B) (r : FirstRoundedRows q W) : B →ₗ[K] K :=
  let nr : CoverAffineIntegral F q := firstRoundedNumeratorPrefix (K := K) (F := F) (q := q) (d := d) D g r.1.val
  let row : B →ₗ[K[X]] K[X] :=
    (LinearMap.proj (R := K[X]) (φ := fun _ : Fin q => K[X]) r.2.1).comp
        ((b₀).equivFun.toLinearMap.comp (LinearMap.mulLeft K[X] nr))
  (lcoeff K r.2.2.val).comp ((modByMonicHom (firstRoundedRowModulus c t r.1.val r.2.1)).comp
    (row.restrictScalars K))

@[simp] theorem firstRoundedProbe_apply (g x : B) (r : FirstRoundedRows q W) :
    firstRoundedProbe D hs hq t c g r x =
      ((b₀).repr (firstRoundedNumeratorPrefix D g r.1.val * x) r.2.1 %ₘ
        firstRoundedRowModulus c t r.1.val r.2.1).coeff r.2.2.val := rfl

/-- A column entry uses exactly the congruence evaluated on X^eY^k. -/
def firstRoundedCoefficientEntry (g : B) (r : FirstRoundedRows q W) (a : FirstRoundedVars q W) : K :=
  firstRoundedProbe D hs hq t c g r ((X^a.2.val : A) • b₀ a.1)

def firstRoundedCoefficientMatrix (g : B) :
    Matrix (Fin (firstRoundedSize q W)) (Fin (firstRoundedSize q W)) K :=
  firstRoundedPaddedMatrix (firstRoundedCoefficientEntry D hs hq t c g)

theorem firstRoundedCoefficientMatrix_kernel (hc : c.Monic) (g : B)
    (z : Fin (firstRoundedSize q W) → K) :
    (firstRoundedCoefficientMatrix D hs hq t c g).mulVec z = 0 ↔
      ∀ j k : Fin q, firstRoundedRowModulus c t j.val k ∣
        (b₀).repr (firstRoundedNumeratorPrefix D g j.val *
          firstRoundedLift D hs hq t c (firstRoundedTake z)) k := by
  have E (r : FirstRoundedRows q W) :
      ∑ a, firstRoundedCoefficientEntry D hs hq t c g r a * firstRoundedTake z a =
        firstRoundedProbe D hs hq t c g r (firstRoundedLift D hs hq t c (firstRoundedTake z)) := by
    unfold firstRoundedLift
    simp [map_sum, map_smul, firstRoundedCoefficientEntry, mul_comm]
  unfold firstRoundedCoefficientMatrix
  rw [firstRoundedPaddedMatrix_kernel]
  simp only [E,firstRoundedProbe_apply]
  have hM : (M).Monic := (hc.pow _).mul (monic_X_sub_C _)
  constructor
  · intro H j k
    let m := firstRoundedRowModulus c t j.val k
    have hm : m.Monic := (hc.pow _).mul ((monic_X_sub_C _).pow _)
    have hdeg : m.degree ≤ (W : WithBot ℕ) :=
      degree_le_natDegree.trans (by exact_mod_cast (natDegree_le_of_dvd
        (firstRoundedRowModulus_dvd c t j k) hM.ne_zero))
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    rw [← sum_modByMonic_coeff hm hdeg]
    exact Finset.sum_eq_zero (fun e _ => by rw [H (j,k,e),monomial_zero_right])
  · rintro H ⟨j,k,e⟩
    have hm : (firstRoundedRowModulus c t j.val k).Monic :=
      (hc.pow _).mul ((monic_X_sub_C _).pow _)
    rw [(modByMonic_eq_zero_iff_dvd hm).mpr (H j k),coeff_zero]

variable [DecidableEq K] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]

theorem firstRoundedCoefficientMatrix_authentic (hc : c.Monic) (ht : F.IsRoot t)
    (g : B) (h : Lˣ) (hr : algebraMap B L g = algebraMap A L c * (h : L))
    (z : Fin (firstRoundedSize q W) → K) :
    (firstRoundedCoefficientMatrix D hs hq t c g).mulVec z = 0 ↔
      firstRoundedLift D hs hq t c (firstRoundedTake z) ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D
          (firstRamificationLift hs t ht-coverPrincipalFinsupp D h))) :=
  (firstRoundedCoefficientMatrix_kernel D hs hq t c hc g z).trans
    (firstRoundedOrbit_membership_rows D hs hq t ht g _ c hc.ne_zero h hr).symm

end
end PrimeFieldFactorization.RiemannRoch
