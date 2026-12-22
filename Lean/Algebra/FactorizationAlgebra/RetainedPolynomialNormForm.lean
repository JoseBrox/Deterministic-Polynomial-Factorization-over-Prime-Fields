module

public import FactorizationAlgebra.InfinityLaurentEmbedding
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The one-wrap multiplication determinant is the actual norm of
the represented polynomial rows. It is defined before any splitting
of the cover and commutes with specialization of coefficient variables. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PolynomialNormForm

section Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {q : ℕ}

/-- The i-th coordinate of multiplication by the supplied row vector
on Y^j. The order of the stored power basis is unchanged. -/
def wrapMatrix (F : R) (a : Fin q → R) : Matrix (Fin q) (Fin q) R :=
  fun i j => a (i-j) * (if j ≤ i then 1 else F)

theorem map_wrapMatrix (e : R →+* S) (F : R) (a : Fin q → R) :
    e.mapMatrix (wrapMatrix F a) = wrapMatrix (e F) (fun i => e (a i)) := by
  ext i j
  change e (a (i-j)*(if j ≤ i then 1 else F)) = _
  by_cases h : j ≤ i <;> simp [wrapMatrix,h]

end Matrix

noncomputable section

variable {K : Type*} [Field K] {q : ℕ}

/-- The polynomial determinant, prior to field localization. -/
def normPolynomial (F : K[X]) (a : Fin q → K[X]) : K[X] :=
  Matrix.det (wrapMatrix F a)

theorem entry_degree_le (F : K[X]) (a : Fin q → K[X]) (D : ℕ)
    (hD : ∀ i, (a i).natDegree ≤ D) (i j : Fin q) :
    (wrapMatrix F a i j).natDegree ≤ D+F.natDegree := by
  unfold wrapMatrix
  split_ifs
  · rw [mul_one]
    exact (hD _).trans (Nat.le_add_right _ _)
  · exact natDegree_mul_le.trans (Nat.add_le_add_right (hD _) _)

/-- The determinant degree bound needs no irreducibility, squarefreeness
or splitting assumption, and also holds when some rows vanish. -/
theorem norm_degree_le (F : K[X]) (a : Fin q → K[X]) (D : ℕ)
    (hD : ∀ i, (a i).natDegree ≤ D) :
    (normPolynomial F a).natDegree ≤ q*(D+F.natDegree) := by
  unfold normPolynomial
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin q, (D+F.natDegree) :=
      Finset.sum_le_sum (fun i _ => entry_degree_le F a D hD (σ i) i)
    _ = _ := by simp

section Basis

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [NeZero q]

/-- A power basis with one monic reduction uses the literal one-wrap
matrix. The column proof is in the represented algebra itself. -/
theorem wrapMatrix_of_basis (b : Module.Basis (Fin q) R A) (y : A) (c : R)
    (hy : y^q = algebraMap R A c) (hb : ∀ i, b i = y^i.val) (v : Fin q → R) :
    Algebra.leftMulMatrix b (b.equivFun.symm v) = wrapMatrix c v := by
  classical
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hCol : b.equivFun.symm v * b j =
      ∑ a : Fin q, (v a * (if q ≤ a.val+j.val then c else 1)) • b (a+j) := by
    rw [Module.Basis.equivFun_symm_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_mul_assoc,hb a,hb j,hb (a+j),← pow_add]
    by_cases h : q ≤ a.val+j.val
    · rw [ite_eq_left h,← smul_smul,Algebra.smul_def c,← hy,
        Fin.val_add_eq_ite,ite_eq_left h,← pow_add,Nat.add_sub_of_le h]
    · rw [ite_eq_right h,mul_one,Fin.val_add_eq_ite,ite_eq_right h]
  rw [hCol,map_sum,sum_apply]
  have hWrap : q ≤ (i-j).val+j.val ↔ ¬j ≤ i := by
    by_cases h : j ≤ i
    · simp [h,Fin.sub_val_of_le h,Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp h),
        not_le_of_gt i.isLt]
    · have hVal := Fin.intCast_val_sub_eq_sub_add_ite i j
      rw [ite_eq_right h] at hVal
      omega
  calc
    _ = ∑ a : Fin q, if a+j = i then v a*(if q ≤ a.val+j.val then c else 1) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,
        mul_one,mul_zero]
      by_cases h : a+j = i
      · simp [h]
      · simp [h,Ne.symm h]
    _ = _ := by
      rw [Finset.sum_eq_single (i-j)]
      · rw [sub_add_cancel,ite_eq_left rfl]
        by_cases h : j ≤ i <;> simp [h,hWrap,wrapMatrix]
      · intro a _ ha
        rw [ite_eq_right]
        intro h
        exact ha ((eq_sub_iff_add_eq).mpr h)
      · simp

end Basis

section AdjoinRoot

variable {R : Type*} [CommRing R] [Nontrivial R] [NeZero q] (c : R)
local notation "g" => (X^q-C c : R[X])
local notation "S" => AdjoinRoot g

private def binomialBasis : Module.Basis (Fin q) R S :=
  let hm : (g).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (g).natDegree = q from natDegree_X_pow_sub_C _)
  (AdjoinRoot.powerBasis' hm).basis.reindex e

private theorem binomialBasis_apply (i : Fin q) : binomialBasis c i = (AdjoinRoot.root g)^i.val := by
  let hm : (g).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (g).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) i = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm i) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm i).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

omit [NeZero q] [Nontrivial R] in
private theorem binomial_root_pow : (AdjoinRoot.root g)^q = algebraMap R S c := by
  have H := AdjoinRoot.eval₂_root g
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
  exact sub_eq_zero.mp H

/-- The binomial quotient requires no splitting and the same monic
power basis exists even before its irreducibility is invoked. -/
theorem norm_rows_adjoinRoot (v : Fin q → R) :
    Algebra.norm R (∑ i : Fin q, AdjoinRoot.of g (v i) * (AdjoinRoot.root g)^i.val) =
      Matrix.det (wrapMatrix c v) := by
  let b := binomialBasis (q := q) c
  have h : b.equivFun.symm v =
      ∑ i : Fin q, AdjoinRoot.of g (v i) * (AdjoinRoot.root g)^i.val := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,AdjoinRoot.algebraMap_eq,show b i = _ from binomialBasis_apply c i]
  rw [← h,Algebra.norm_eq_matrix_det b,
    wrapMatrix_of_basis b (AdjoinRoot.root g) c (binomial_root_pow c) (binomialBasis_apply c)]

end AdjoinRoot

section Actual

variable {F : K[X]} [NeZero q]
local notation "ψ" => algebraMap K[X] (RatFunc K)

/-- The localized determinant is the norm on the same Kummer
quotient, hence the ambient field norm whenever it is irreducible. -/
theorem normPolynomial_actual (a : Fin q → K[X]) :
    ψ (normPolynomial F a) = Algebra.norm (RatFunc K) (coverNumerator F q a) := by
  rw [normPolynomial,RingHom.map_det,map_wrapMatrix]
  exact (norm_rows_adjoinRoot (ψ F) (fun i => ψ (a i))).symm

end Actual

section Parametric

variable (q D : ℕ)
local notation "I" => Fin q × Fin (D+1)

/-- The actual coefficient slots, with no auxiliary variables. -/
def parameterRows (i : Fin q) : MvPolynomial I K[X] :=
  ∑ j : Fin (D+1), MvPolynomial.C (X^j.val) * MvPolynomial.X (i,j)

def rowsAt (x : I → K) (i : Fin q) : K[X] :=
  ∑ j : Fin (D+1), C (x (i,j)) * X^j.val

def normForm (F : K[X]) : MvPolynomial I K[X] :=
  Matrix.det (wrapMatrix (MvPolynomial.C F) (parameterRows q D))

theorem parameterRows_specialize (x : I → K) (i : Fin q) :
    MvPolynomial.aeval (R := K[X]) (fun j => C (x j)) (parameterRows (K := K) q D i) = rowsAt q D x i := by
  simp only [parameterRows,rowsAt,map_sum,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Algebra.algebraMap_self_apply,mul_comm]

/-- Every parameter specialization is the same one-wrap polynomial
determinant once the actual row coefficients are substituted. -/
theorem normForm_specialize (F : K[X]) (x : I → K) :
    MvPolynomial.aeval (R := K[X]) (fun j => C (x j)) (normForm q D F) =
      normPolynomial F (rowsAt q D x) := by
  let e := (MvPolynomial.aeval (R := K[X]) (fun j => C (x j))).toRingHom
  change e (normForm q D F) = _
  have hF : e (MvPolynomial.C F) = F := by
    change MvPolynomial.aeval (R := K[X]) (fun j => C (x j)) (MvPolynomial.C F) = F
    simp
  have hRows : (fun i => e (parameterRows q D i)) = rowsAt q D x := by
    funext i
    exact parameterRows_specialize q D x i
  rw [normForm,RingHom.map_det,map_wrapMatrix,normPolynomial,hF,hRows]

theorem rowsAt_degree_le (x : I → K) (i : Fin q) : (rowsAt q D x i).natDegree ≤ D := by
  unfold rowsAt
  apply natDegree_sum_le_of_forall_le
  intro j _
  calc
    _ ≤ (C (x (i,j))).natDegree + (X^j.val : K[X]).natDegree := natDegree_mul_le
    _ ≤ D := by simpa using Nat.le_of_lt_succ j.isLt

theorem normForm_specialization_exact {F : K[X]} [NeZero q] (x : I → K) :
    let N := MvPolynomial.aeval (R := K[X]) (fun j => C (x j)) (normForm q D F)
    algebraMap K[X] (RatFunc K) N = Algebra.norm (RatFunc K) (coverNumerator F q (rowsAt q D x)) ∧
      N.natDegree ≤ q*(D+F.natDegree) := by
  dsimp only
  rw [normForm_specialize]
  exact ⟨normPolynomial_actual _,norm_degree_le F _ D (rowsAt_degree_le q D x)⟩

end Parametric
end
end PrimeFieldFactorization.RiemannRoch.PolynomialNormForm
