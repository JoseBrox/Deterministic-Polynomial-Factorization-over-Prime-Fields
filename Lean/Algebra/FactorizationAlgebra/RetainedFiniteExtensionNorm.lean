module

public import FactorizationAlgebra.RetainedPolynomialNormForm
public import FactorizationAlgebra.RetainedOriginCommonZero
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Norm.Basic

/-! A proof-only norm witness over a finite extension of the coefficient
field. The coefficient equations are those of the actual one-wrap
determinant, with one additional polynomial denominator row. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FiniteExtensionNorm

noncomputable section

variable {k K : Type*} [Field k] [Field K]
variable {q D : ℕ}

abbrev Slots (q D : ℕ) := Fin ((q+1)*(D+1))

/-- The last row is the scalar denominator; the other rows stay in
the original power-basis order. -/
def row {S : Type*} [CommRing S] (x : Slots q D → S) (i : Fin (q+1)) : S[X] :=
  ∑ j : Fin (D+1), C (x (finProdFinEquiv (i,j))) * X^j.val

theorem row_coeff {S : Type*} [CommRing S] (x : Slots q D → S)
    (i : Fin (q+1)) (j : Fin (D+1)) :
    (row x i).coeff j.val = x (finProdFinEquiv (i,j)) := by
  classical
  rw [row,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    simp [Ne.symm h]
  · simp

theorem row_degree_le (x : Slots q D → K) (i : Fin (q+1)) :
    (row x i).natDegree ≤ D := by
  unfold row
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (by simpa using Nat.le_of_lt_succ j.isLt)

theorem map_row {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (x : Slots q D → S) (i : Fin (q+1)) :
    (row x i).map f = row (fun j => f (x j)) i := by
  simp [row,Polynomial.map_sum,Polynomial.map_mul]

abbrev numeratorRows {S : Type*} [CommRing S] (x : Slots q D → S) :=
  fun i : Fin q => row x i.castSucc

abbrev denominator {S : Type*} [CommRing S] (x : Slots q D → S) :=
  row x (Fin.last q)

/-- Extra degree beyond qD needed to clear the original two scalars. -/
def slack (q : ℕ) (F A B : k[X]) : ℕ :=
  max (B.natDegree + q*F.natDegree) A.natDegree

/-- This polynomial in the base variable has actual multivariate
coefficient equations; no evaluation-point interpolation is needed. -/
def relation (F A B : k[X]) (q D : ℕ) : (MvPolynomial (Slots q D) k)[X] :=
  let φ : k →+* MvPolynomial (Slots q D) k := MvPolynomial.C
  B.map φ * Matrix.det (PolynomialNormForm.wrapMatrix (F.map φ)
    (numeratorRows (fun i => MvPolynomial.X i))) -
    A.map φ * (denominator (fun i => MvPolynomial.X i))^q

theorem map_relation [Algebra k K] (F A B : k[X]) (x : Slots q D → K) :
    (relation F A B q D).map (MvPolynomial.aeval x).toRingHom =
      B.map (algebraMap k K) * PolynomialNormForm.normPolynomial
        (F.map (algebraMap k K)) (numeratorRows x) -
      A.map (algebraMap k K) * (denominator x)^q := by
  let e : MvPolynomial (Slots q D) k →+* K := (MvPolynomial.aeval x).toRingHom
  change (relation F A B q D).map e = _
  unfold relation PolynomialNormForm.normPolynomial
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow]
  have h : e.comp MvPolynomial.C = algebraMap k K := by
    ext z
    exact MvPolynomial.aeval_C x z
  have he (i : Slots q D) : e (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  have hd : (Matrix.det (PolynomialNormForm.wrapMatrix (F.map MvPolynomial.C)
      (numeratorRows (fun i : Slots q D => MvPolynomial.X i)))).map e =
      Matrix.det (PolynomialNormForm.wrapMatrix (F.map (algebraMap k K)) (numeratorRows x)) := by
    change Polynomial.mapRingHom e (Matrix.det _) = _
    rw [RingHom.map_det,PolynomialNormForm.map_wrapMatrix]
    change Matrix.det (PolynomialNormForm.wrapMatrix ((F.map MvPolynomial.C).map e)
      (fun i => (row (fun j : Slots q D => MvPolynomial.X j) i.castSucc).map e)) = _
    simp only [Polynomial.map_map,h,map_row,he]
  rw [hd]
  simp only [Polynomial.map_map,h,map_row,he]

theorem relation_degree_le [Algebra k K] (F A B : k[X]) (x : Slots q D → K) :
    ((relation F A B q D).map (MvPolynomial.aeval x).toRingHom).natDegree ≤ q*D+slack q F A B := by
  rw [map_relation]
  refine (natDegree_sub_le _ _).trans ?_
  apply max_le
  · have hn := PolynomialNormForm.norm_degree_le (F.map (algebraMap k K))
        (numeratorRows x) D (fun i => row_degree_le x i.castSucc)
    have hc : (F.map (algebraMap k K)).natDegree ≤ F.natDegree := natDegree_map_le
    have hm := Nat.mul_le_mul_left q (Nat.add_le_add_left hc D)
    have hB : (B.map (algebraMap k K)).natDegree ≤ B.natDegree := natDegree_map_le
    have hz := le_max_left (B.natDegree + q*F.natDegree) A.natDegree
    simp only [Nat.mul_add] at hn hm
    exact natDegree_mul_le.trans (by unfold slack; omega)
  · have hA : (A.map (algebraMap k K)).natDegree ≤ A.natDegree := natDegree_map_le
    have hz := le_max_right (B.natDegree + q*F.natDegree) A.natDegree
    have hp : ((denominator x)^q).natDegree ≤ q*D :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left q (row_degree_le x _))
    exact natDegree_mul_le.trans (by unfold slack; omega)

theorem relation_origin [Algebra k K] [NeZero q] (F A B : k[X]) :
    (relation F A B q D).map (MvPolynomial.aeval (0 : Slots q D → K)).toRingHom = 0 := by
  rw [map_relation]
  have h (i : Fin (q+1)) : row (0 : Slots q D → K) i = 0 := by simp [row]
  simp only [h,PolynomialNormForm.normPolynomial]
  have hmat : PolynomialNormForm.wrapMatrix (F.map (algebraMap k K))
      (numeratorRows (0 : Slots q D → K)) = 0 := by
    ext i j
    simp [PolynomialNormForm.wrapMatrix,h]
  rw [hmat,Matrix.det_zero,
    zero_pow (NeZero.ne q),mul_zero,mul_zero,sub_zero]

theorem relation_eq_zero_of_coefficients [Algebra k K] (F A B : k[X]) (x : Slots q D → K)
    (h : ∀ i : Fin (q*D+slack q F A B+1),
      MvPolynomial.aeval x ((relation F A B q D).coeff i.val) = 0) :
    (relation F A B q D).map (MvPolynomial.aeval x).toRingHom = 0 := by
  ext j
  rw [coeff_zero]
  by_cases hj : j ≤ q*D+slack q F A B
  · rw [coeff_map]
    exact h ⟨j,by omega⟩
  · exact coeff_eq_zero_of_natDegree_lt ((relation_degree_le F A B x).trans_lt (by omega))

theorem exists_coefficients (F A B : k[X]) (q : ℕ) [NeZero q] :
    let D := slack q F A B
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      ∃ x : Slots q D → E, x ≠ 0 ∧
        B.map (algebraMap k E) * PolynomialNormForm.normPolynomial
          (F.map (algebraMap k E)) (numeratorRows x) =
        A.map (algebraMap k E) * (denominator x)^q := by
  dsimp only
  let D := slack q F A B
  let n := q*D+D+1
  let f (i : Fin n) := (relation F A B q D).coeff i.val
  have hn : n < (q+1)*(D+1) := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    simp only [n,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  have h0 (i : Fin n) : MvPolynomial.aeval (0 : Slots q D → AlgebraicClosure k) (f i) = 0 := by
    have he := congrArg (fun p : (AlgebraicClosure k)[X] => p.coeff i.val)
      (relation_origin (K := AlgebraicClosure k) (q := q) (D := D) F A B)
    rw [coeff_map,coeff_zero] at he
    exact he
  obtain ⟨x,hx,hf⟩ := OriginCommonZero.exists_nonzero_aeval_zero hn f h0
  let E := IntermediateField.adjoin k (Set.range x)
  let : Finite (Set.range x) := (Set.finite_range x).to_subtype
  have hE : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    fun b _ => Algebra.IsIntegral.isIntegral b
  let y (i : Slots q D) : E :=
    ⟨x i,IntermediateField.subset_adjoin k (Set.range x) ⟨i,rfl⟩⟩
  have hy : y ≠ 0 := by
    intro hy
    apply hx
    funext i
    exact congrArg (fun v : Slots q D → E => E.val (v i)) hy
  have hfy (i : Fin n) : MvPolynomial.aeval y (f i) = 0 := by
    apply E.val.injective
    change E.val (MvPolynomial.aeval y (f i)) = E.val 0
    rw [map_zero,MvPolynomial.comp_aeval_apply]
    exact hf i
  have hz := relation_eq_zero_of_coefficients F A B y hfy
  rw [map_relation,sub_eq_zero] at hz
  exact ⟨E,hE,y,hy,hz⟩

/-- The nonzero polynomial rows retain nonzero representation
in the actual power-basis quotient, before invoking irreducibility. -/
theorem coverNumerator_eq_zero_iff [NeZero q] (F : K[X]) (a : Fin q → K[X]) :
    coverNumerator F q a = 0 ↔ a = 0 := by
  let ψ := algebraMap K[X] (RatFunc K)
  let G := coverKummerPolynomial F q
  let p : (RatFunc K)[X] := ∑ i : Fin q, C (ψ (a i)) * X^i.val
  have hp : AdjoinRoot.mk G p = coverNumerator F q a := by
    simp [p,coverNumerator,map_sum,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,ψ,G]
  have hc (i : Fin q) : p.coeff i.val = ψ (a i) := by
    rw [show p = _ from rfl,finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,Fin.val_inj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  constructor
  · intro hn
    have hz : G ∣ p := AdjoinRoot.mk_eq_zero.mp (hp.trans hn)
    have hdeg : p.natDegree ≤ q-1 := by
      unfold p
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact natDegree_mul_le.trans (by simpa using Nat.le_sub_one_of_lt i.isLt)
    have hg : G.natDegree = q := natDegree_X_pow_sub_C _
    have hq : q ≠ 0 := NeZero.ne q
    have pw : p = 0 := eq_zero_of_dvd_of_natDegree_lt hz (by omega)
    funext i
    apply RatFunc.algebraMap_injective K
    rw [← hc i,pw,coeff_zero,Pi.zero_apply,map_zero]
  · rintro rfl
    simp [coverNumerator,coverPolynomial]

/-- A simple base mark remains simple over every coefficient extension. -/
theorem map_irreducible [Algebra k K] (F : k[X]) (hq : q.Prime) (t : k)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    Irreducible (coverKummerPolynomial (F.map (algebraMap k K)) q) := by
  let φ := algebraMap k K
  apply cover_kummer_irreducible _ hq (φ t)
  · rw [eval_map_apply,ht,map_zero]
  · rw [derivative_map,eval_map_apply]
    exact fun hz => hs (φ.injective (hz.trans (map_zero φ).symm))

/-- Literal representation of the rational quotient with one scalar
denominator. All operations are already defined before irreducibility. -/
def quotient (F : K[X]) (a : Fin q → K[X]) (z : K[X]) : CoverFunctionField F q :=
  coverNumerator F q a *
    algebraMap (RatFunc K) (CoverFunctionField F q) ((algebraMap K[X] (RatFunc K) z)⁻¹)

theorem denominator_nonzero_and_norm [NeZero q] (F A B : K[X])
    (hB : B ≠ 0) (hI : Irreducible (coverKummerPolynomial F q)) (x : Slots q D → K)
    (hx : x ≠ 0) (he : B * PolynomialNormForm.normPolynomial F (numeratorRows x) =
      A * (denominator x)^q) :
    denominator x ≠ 0 ∧
      Algebra.norm (RatFunc K) (quotient F (numeratorRows x) (denominator x)) =
        algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B := by
  let ψ := algebraMap K[X] (RatFunc K)
  let G := coverKummerPolynomial F q
  let L := CoverFunctionField F q
  let : Fact (Irreducible G) := ⟨hI⟩
  let b := AdjoinRoot.powerBasis hI.ne_zero
  have hrank : Module.finrank (RatFunc K) L = q :=
    b.finrank.trans (natDegree_X_pow_sub_C _)
  let : Module.Finite (RatFunc K) L := b.finite
  have hEq := congrArg ψ he
  simp only [map_mul,map_pow] at hEq
  rw [show ψ (PolynomialNormForm.normPolynomial F (numeratorRows x)) = _ from
    PolynomialNormForm.normPolynomial_actual (F := F) (numeratorRows x)] at hEq
  have hψB : ψ B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hz : denominator x ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_pow (NeZero.ne q),mul_zero,mul_eq_zero] at hEq
    have hn : coverNumerator F q (numeratorRows x) = 0 := by
      exact Algebra.norm_eq_zero_iff.mp (hEq.resolve_left hψB)
    have ha := (coverNumerator_eq_zero_iff F _).mp hn
    apply hx
    funext ij
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective ij
    refine Fin.lastCases (motive := fun i =>
      x (finProdFinEquiv (i,j)) = (0 : Slots q D → K) (finProdFinEquiv (i,j))) ?_ ?_ i
    · rw [← row_coeff x (Fin.last q) j]
      exact congrArg (fun p : K[X] => p.coeff j.val) hz
    · intro i
      rw [← row_coeff x i.castSucc j]
      exact congrArg (fun a : Fin q → K[X] => (a i).coeff j.val) ha
  refine ⟨hz,?_⟩
  have hψz : ψ (denominator x) ≠ 0 := RatFunc.algebraMap_ne_zero hz
  have he' : ψ B * Algebra.norm (RatFunc K) (coverNumerator F q (numeratorRows x)) =
      ψ A * ψ (denominator x)^q := hEq
  rw [quotient,map_mul,Algebra.norm_algebraMap,hrank,inv_pow,← div_eq_mul_inv]
  apply (div_eq_div_iff (pow_ne_zero _ hψz) hψB).mpr
  rw [mul_comm _ (ψ B)]
  exact he'

/-- The denominator contributes D+1 further unknowns, so choosing
D equal to the exact slack yields strictly more variables than equations.
Adjoining the finitely many solved coefficients provides the field
before specializing the cover. No schedule of coefficient fields is
specified, nor is the finite extension or the witness computed. -/
theorem exists_actual_norm (F A B : k[X]) (hq : q.Prime) (t : k)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) (hB : B ≠ 0) :
    let D := slack q F A B
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      let F' := F.map (algebraMap k E)
      let ψ := algebraMap E[X] (RatFunc E)
      Irreducible (coverKummerPolynomial F' q) ∧
      ∃ (a : Fin q → E[X]) (z : E[X]), (∀ i, (a i).natDegree ≤ D) ∧
        z.natDegree ≤ D ∧ z ≠ 0 ∧
        Algebra.norm (RatFunc E) (quotient F' a z) =
          ψ (A.map (algebraMap k E)) / ψ (B.map (algebraMap k E)) := by
  dsimp only
  let : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨E,hE,x,hx,he⟩ := exists_coefficients F A B q
  have hI := map_irreducible (K := E) F hq t ht hs
  have hB' : B.map (algebraMap k E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k E).injective).mpr hB
  obtain ⟨hz,hn⟩ := denominator_nonzero_and_norm _ _ _ hB' hI x hx he
  exact ⟨E,hE,hI,numeratorRows x,denominator x,
    fun i => row_degree_le x i.castSucc,row_degree_le x _,hz,hn⟩

end
end PrimeFieldFactorization.RiemannRoch.FiniteExtensionNorm
