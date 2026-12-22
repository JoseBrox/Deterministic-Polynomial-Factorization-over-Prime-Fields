module

public import FactorizationAlgebra.RetainedTerminalInfinity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

open scoped Polynomial BigOperators Nat
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section AlgebraicIdentity

private def geomPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range n, X ^ j

private def cyclotomicProduct (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | k+1 => geomPoly R (k+1) * cyclotomicProduct R k

private theorem geomPoly_factor {R : Type*} [CommRing R] (n : ℕ) :
    geomPoly R n * (X-1) = X^n - 1 := geom_sum_mul _ _

private theorem geomPoly_neg_factor {R : Type*} [CommRing R] (n : ℕ) :
    (1-X) * geomPoly R n = 1-X^n := by
  calc
    _ = -(geomPoly R n * (X-1)) := by ring
    _ = _ := by rw [geomPoly_factor, neg_sub]

private theorem geomPoly_monic_degree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 0 < n) :
    (geomPoly R n).Monic ∧ (geomPoly R n).natDegree = n-1 := by
  have H := geomPoly_factor (R := R) n
  rw [← C_1] at H
  have hlin : (X - C (1:R)).Monic := monic_X_sub_C 1
  have hmon : (geomPoly R n).Monic :=
    hlin.of_mul_monic_right (H.symm ▸ monic_X_pow_sub_C 1 (Nat.ne_of_gt hn))
  have hd := congrArg natDegree H
  rw [hmon.natDegree_mul hlin,natDegree_X_sub_C,natDegree_X_pow_sub_C] at hd
  exact ⟨hmon, by omega⟩

private theorem cyclotomicProduct_factor {R : Type*} [CommRing R] (k : ℕ) :
    (1-X)^k * cyclotomicProduct R k =
      ∏ j ∈ Finset.range k, (1 - X^(j+1)) := by
  induction k with
  | zero => simp [cyclotomicProduct]
  | succ k ih =>
    rw [cyclotomicProduct, pow_succ, Finset.prod_range_succ, ← ih, ← geomPoly_neg_factor (R := R) (k+1)]
    ac_rfl

private theorem geomPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (geomPoly R n).map f = geomPoly S n := by
  simp only [geomPoly, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

private theorem cyclotomicProduct_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (cyclotomicProduct R n).map f = cyclotomicProduct S n := by
  induction n with
  | zero => simp [cyclotomicProduct]
  | succ n ih => rw [cyclotomicProduct,cyclotomicProduct,Polynomial.map_mul,geomPoly_map,ih]

variable {q : ℕ} [Fact (Nat.Prime q)]

private theorem eval_geomPoly_one {R : Type*} [CommRing R] (n : ℕ) :
    (geomPoly R n).eval 1 = (n : R) := by
  simp [geomPoly]

/-- At a primitive qth root, the q−1 factors evaluate to q.
The proof uses the q−1 distinct nonidentity powers as the complete
monic factorization of the geometric sum polynomial. -/
private theorem eval_primeFactors {E : Type*} [Field E] [NeZero q]
    (ζ : E) (hζ : IsPrimitiveRoot ζ q) :
    (∏ j ∈ Finset.range (q-1), (1-ζ^(j+1))) = (q : E) := by
  let G := geomPoly E q
  let B : E[X] := ∏ j ∈ Finset.range (q-1), (X - C (ζ^(j+1)))
  have qp : q.Prime := Fact.out
  obtain ⟨hG,hdG⟩ := geomPoly_monic_degree (R := E) q qp.pos
  have hB : B.Monic := monic_prod_X_sub_C _ _
  have hdB : B.natDegree = q-1 := by
    unfold B
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hDvd : B ∣ G := by
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      have ha' : a+1 < q := by have := Finset.mem_range.mp ha; omega
      have hb' : b+1 < q := by have := Finset.mem_range.mp hb; omega
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      apply sub_ne_zero.mpr
      intro he
      exact hab (Nat.succ.inj (hζ.pow_inj ha' hb' he))
    · intro j hj
      have hj' : j+1 < q := by have := Finset.mem_range.mp hj; omega
      have hne : ζ^(j+1) ≠ 1 := by
        intro he
        have h := hζ.pow_inj hj' qp.pos (he.trans (pow_zero _).symm)
        omega
      apply dvd_iff_isRoot.mpr
      have ev := congrArg (Polynomial.eval (ζ^(j+1))) (geomPoly_factor (R := E) q)
      rw [eval_mul,eval_sub,eval_X,eval_one,eval_sub,eval_one,eval_pow,eval_X,
        ← pow_mul,mul_comm (j+1) q,pow_mul,hζ.pow_eq_one,one_pow,sub_self] at ev
      exact (mul_eq_zero.mp ev).resolve_right (sub_ne_zero.mpr hne)
  have heq : G = B := eq_of_monic_of_dvd_of_natDegree_le hB hG hDvd (hdG.trans hdB.symm).le
  have H := congrArg (Polynomial.eval (1:E)) heq
  change (geomPoly E q).eval 1 = B.eval 1 at H
  rw [eval_geomPoly_one] at H
  simpa only [B,eval_prod,eval_sub,eval_X,eval_C] using H.symm

private theorem integral_prime_cyclotomic_congruence (q : ℕ) [Fact (Nat.Prime q)] :
    geomPoly ℤ q ∣ (1-X)^(q-1) * cyclotomicProduct ℤ (q-1) - C (q : ℤ) := by
  let E := AlgebraicClosure ℚ
  let f : ℤ →+* E := Int.castRingHom E
  let G := geomPoly E q
  let H : E[X] := (1-X)^(q-1) * cyclotomicProduct E (q-1) - C (q:E)
  have hp : q.Prime := Fact.out
  have hq : NeZero q := ⟨hp.ne_zero⟩
  have hG := (geomPoly_monic_degree (R := ℤ) q hp.pos).1
  have hG₀ : G ≠ 0 := (geomPoly_monic_degree (R := E) q hp.pos).1.ne_zero
  have hsep : G.Separable := by
    apply Separable.of_dvd (separable_X_pow_sub_C (1:E) (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero)
    exact ⟨X-1, by rw [geomPoly_factor,C_1]⟩
  have hGroot (z : E) (hz : z ∈ G.roots) : z ∈ H.roots ∨ H = 0 := by
    have hz0 : (geomPoly E q).eval z = 0 := (mem_roots hG₀).mp hz
    have hpow : z^q = 1 := by
      have he := congrArg (Polynomial.eval z) (geomPoly_factor (R := E) q)
      rw [eval_mul,hz0,zero_mul,eval_sub,eval_pow,eval_X,eval_one] at he
      exact sub_eq_zero.mp he.symm
    have hzne : z ≠ 1 := by
      intro h
      rw [h,eval_geomPoly_one] at hz0
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hz0
    have hzprim := isPrimitiveRoot_of_mem_nthRootsFinset hp ((mem_nthRootsFinset hp.pos (1:E)).mpr hpow) hzne
    by_cases h : H = 0
    · exact .inr h
    · apply Or.inl
      apply (mem_roots h).mpr
      change ((1-X)^(q-1) * cyclotomicProduct E (q-1) - C (q:E)).eval z = 0
      rw [eval_sub,eval_C,cyclotomicProduct_factor,eval_prod]
      simpa only [eval_sub,eval_one,eval_pow,eval_X,sub_eq_zero] using eval_primeFactors z hzprim
  apply (Polynomial.map_dvd_map f (show Function.Injective f from Int.cast_injective) hG).mp
  rw [geomPoly_map,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,cyclotomicProduct_map,Polynomial.map_C,
    map_natCast]
  change G ∣ H
  by_cases hh : H = 0
  · rw [hh]; exact dvd_zero _
  exact (IsAlgClosed.splits G).dvd_of_roots_le_roots hG₀
    ((Multiset.le_iff_subset (nodup_roots hsep)).mpr
      (fun z hz => (hGroot z hz).resolve_right hh))

/-- Evaluate the same integral cyclotomic congruence in an arbitrary
ring. The only required vanishing is the cyclic geometric sum. -/
theorem terminalCyclotomicScalar {A : Type*} [Ring A] (q : ℕ) [Fact (Nat.Prime q)]
    (a : A) (ha : (∑ j ∈ Finset.range q, a^j) = 0) :
    ∃ P : ℤ[X], (1-a)^(q-1) * P.eval₂ (Int.castRingHom A) a = (q : A) := by
  obtain ⟨H,hH⟩ := integral_prime_cyclotomic_congruence q
  have he := congrArg (fun P : ℤ[X] => aeval a P) hH
  have hg : aeval a (geomPoly ℤ q) = 0 := by
    simpa only [geomPoly,map_sum,aeval_X_pow] using ha
  rw [map_mul,hg,zero_mul, map_sub,map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C] at he
  refine ⟨cyclotomicProduct ℤ (q-1),?_⟩
  change (1-a)^(q-1) * aeval a (cyclotomicProduct ℤ (q-1)) = (q : A)
  simpa only [sub_eq_zero,map_natCast] using he

end AlgebraicIdentity

section IntegralAction

variable (q : ℕ) [NeZero q]
local notation "Sheets" => Fin q → ℤ

/-- Literal 1−σ on all named sheet coordinates. -/
def terminalSheetLambda (v : Sheets) : Sheets := v - terminalSheetShift q v

private def shiftEnd : Module.End ℤ Sheets where
  toFun := terminalSheetShift q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem geomPoly_succ (n : ℕ) :
    geomPoly ℤ (n+1) = 1 + X * geomPoly ℤ n := by
  simp only [geomPoly,Finset.sum_range_succ',pow_zero,Finset.mul_sum,pow_succ',add_comm]

omit [NeZero q] in
private theorem evalGeomPoly (k : ℕ) (v : Sheets) :
    aeval (shiftEnd q) (geomPoly ℤ k) v = terminalSheetPrefix q k v := by
  induction k with
  | zero => simp [geomPoly,terminalSheetPrefix]
  | succ k ih =>
    rw [geomPoly_succ,map_add,map_one,map_mul,aeval_X,terminalSheetPrefix]
    change v + terminalSheetShift q (aeval (shiftEnd q) (geomPoly ℤ k) v) = _
    rw [ih]

omit [NeZero q] in
private theorem evalCyclotomicProduct (k : ℕ) (v : Sheets) :
    aeval (shiftEnd q) (cyclotomicProduct ℤ k) v = terminalSheetCyclotomic q k v := by
  induction k with
  | zero => simp [cyclotomicProduct,terminalSheetCyclotomic]
  | succ k ih =>
    rw [cyclotomicProduct,map_mul,mul_apply_eq_comp,ih,evalGeomPoly]
    rfl

private theorem shiftEnd_pow_apply (v : Sheets) (k : ℕ) (i : Fin q) :
    ((shiftEnd q ^ k) v) i = v (i-Fin.ofNat q k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change ((shiftEnd q ^ k) v) ((finRotate q).symm i) = _
    rw [ih,finRotate_symm_apply,sub_sub]
    have he : (1 : Fin q) + Fin.ofNat q k = Fin.ofNat q (k+1) := by
      change Fin.ofNat q 1 + Fin.ofNat q k = _
      rw [Fin.ofNat_add,Nat.add_comm]
      apply Fin.ext
      change (k % q + 1) % q = (k+1) % q
      rw [Nat.mod_add_mod]
    rw [he]

private theorem evalGeomPoly_zero (v : Sheets) (hv : (∑ i : Fin q, v i) = 0) :
    aeval (shiftEnd q) (geomPoly ℤ q) v = 0 := by
  unfold geomPoly
  rw [map_sum]
  funext i
  simp only [LinearMap.sum_apply,aeval_X_pow,Pi.zero_apply]
  let ev : Sheets →+ ℤ := {toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl}
  change ev (∑ d ∈ Finset.range q, (shiftEnd q ^ d) v) = 0
  rw [map_sum]
  change (∑ j ∈ Finset.range q, ((shiftEnd q ^ j) v) i) = 0
  simp only [shiftEnd_pow_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun j => v (i-Fin.ofNat q j))]
  have he (j : Fin q) : Fin.ofNat q j.val = j := by simp
  simp only [he]
  change (∑ j : Fin q, v (Equiv.subLeft i j)) = 0
  rw [(Equiv.subLeft i).sum_comp v,hv]

omit [NeZero q] in
private theorem lambda_power_eval (k : ℕ) (v : Sheets) :
    aeval (shiftEnd q) (((1:ℤ[X])-X)^k) v = (terminalSheetLambda q)^[k] v := by
  rw [map_pow,map_sub,map_one,aeval_X,pow_apply_eq_iterate]
  rfl

/-- The integral cyclotomic inverse identity on the augmentation-zero
vectors of the named infinity places, in the actual deck orientation.
Its proof uses monic divisibility over Z, not division of the divisor
or equality only after tensoring. -/
theorem terminalSheetLambda_cyclotomic (v : Sheets) [Fact (Nat.Prime q)]
    (hv : (∑ i : Fin q, v i) = 0) :
    (terminalSheetLambda q)^[q-1] (terminalSheetCyclotomic q (q-1) v) = q • v := by
  obtain ⟨P,hP⟩ := integral_prime_cyclotomic_congruence q
  have he := congrArg (fun A : ℤ[X] => aeval (shiftEnd q) A v) hP
  rw [mul_comm (geomPoly ℤ q) P] at he
  rw [map_mul,mul_apply_eq_comp,evalGeomPoly_zero q v hv,map_zero] at he
  rw [map_sub,LinearMap.sub_apply,map_mul,mul_apply_eq_comp,
    evalCyclotomicProduct,lambda_power_eval,aeval_C] at he
  exact sub_eq_zero.mp he

/-- The actual terminal vector solves the paper's normalized equation
at the terminal index; no scalar division takes place in the divisor
module itself. -/
theorem terminalSheetVector_apply_lambda (n : ℕ) [Fact (Nat.Prime q)] :
    (terminalSheetLambda q)^[(q-1) * n.factorization q] (terminalSheetVector q n) =
      n • terminalCycleSeed q := by
  let A : Module.End ℤ Sheets := 1-shiftEnd q
  let M := A^(q-1)
  let U := aeval (shiftEnd q) (cyclotomicProduct ℤ (q-1))
  let e := terminalCycleSeed q
  have he : (∑ i : Fin q, e i) = 0 := by
    change (∑ i : Fin q, (originSheet q ((finRotate q).symm i) - originSheet q i)) = 0
    rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact (Fintype.sum_equiv (finRotate q) _ _ fun i => by simp).symm
  have hA (k : ℕ) (v : Sheets) :
      (A^k) v = (terminalSheetLambda q)^[k] v := by
    rw [pow_apply_eq_iterate]
    rfl
  have hU (r : ℕ) : (U^r) e = (terminalSheetCyclotomic q (q-1))^[r] e := by
    rw [pow_apply_eq_iterate]
    have h : (U : Sheets → Sheets) = terminalSheetCyclotomic q (q-1) :=
      funext (evalCyclotomicProduct q (q-1))
    rw [h]
  have hMU : (M*U) e = q • e := by
    rw [mul_apply_eq_comp]
    change (A^(q-1)) ((U^1) e) = _
    rw [hA, hU]
    exact terminalSheetLambda_cyclotomic q e he
  have hcomm : Commute M U := by
    have H : Commute (((1:ℤ[X])-X)^(q-1)) (cyclotomicProduct ℤ (q-1)) := mul_comm _ _
    have H' := H.map (aeval (shiftEnd q)).toRingHom
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_pow,map_sub,map_one,aeval_X]
      using H'
  have hpow (r : ℕ) : ((M*U)^r) e = q^r • e := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_nsmul,hMU,smul_smul,pow_succ]
  let r := n.factorization q
  change (terminalSheetLambda q)^[(q-1)*r] (terminalSheetVector q n) = n • e
  rw [← hA,pow_mul]
  change (M^r) ((n/q^r) • (terminalSheetCyclotomic q (q-1))^[r] e) = n • e
  rw [← hU,map_nsmul,← mul_apply_eq_comp,← hcomm.mul_pow,hpow,smul_smul,
    Nat.div_mul_cancel (Nat.ordProj_dvd n q)]

end IntegralAction

section Divisor

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- The actual divisor (σ−1)∞₀ in the split place type. -/
def terminalInfinitySeed (D : SplitKummerInfinityData F q d) : SplitCoverDivisor F q :=
  coverPrincipalFinsuppDeck D (Finsupp.single (Sum.inr 0) 1) - Finsupp.single (Sum.inr 0) 1

private def infinityCoordinates (v : SplitCoverDivisor F q) : Fin q → ℤ :=
  fun i => v (Sum.inr i)

private theorem infinityCoordinates_lambda (D : SplitKummerInfinityData F q d)
    (v : SplitCoverDivisor F q) :
    infinityCoordinates (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom v) =
      terminalSheetLambda q (infinityCoordinates v) := by
  funext i
  change (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom v) (Sum.inr i) =
    v (Sum.inr i) - v (Sum.inr ((finRotate q).symm i))
  rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
  change v (Sum.inr i) - coverPrincipalFinsuppDeck D v (Sum.inr i) = _
  rw [coverPrincipalFinsuppDeck_apply]
  rfl

private theorem infinityCoordinates_iterate (D : SplitKummerInfinityData F q d)
    (k : ℕ) (v : SplitCoverDivisor F q) :
    infinityCoordinates ((principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[k] v) =
      (terminalSheetLambda q)^[k] (infinityCoordinates v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',infinityCoordinates_lambda,ih,Function.iterate_succ_apply']

private theorem lambda_affine_remains_zero (D : SplitKummerInfinityData F q d)
    (v : SplitCoverDivisor F q) (hv : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), v (Sum.inl p) = 0)
    (k : ℕ) (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    ((principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[k] v) (Sum.inl p) = 0 := by
  induction k generalizing p with
  | zero => exact hv p
  | succ k ih =>
    rw [Function.iterate_succ_apply',principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
    let w := (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[k] v
    change w (Sum.inl p) - coverPrincipalFinsuppDeck D w (Sum.inl p) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change w (Sum.inl p) - w (Sum.inl _) = 0
    exact sub_eq_zero.mpr ((ih p).trans (ih _).symm)

/-- The literal terminal divisor is sent to n(σ−1)∞₀ by the requisite
power of the actual divisor operator—not just an abstract lattice isomorphism. -/
theorem terminalInfinityDivisor_apply_lambda
    (D : SplitKummerInfinityData F q d) (n : ℕ) [Fact (Nat.Prime q)] :
    (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[(q-1)*n.factorization q]
      (terminalInfinityDivisor (F := F) (q := q) n) = n • terminalInfinitySeed D := by
  classical
  have h0 : infinityCoordinates (terminalInfinityDivisor (F := F) (q := q) n) = terminalSheetVector q n := by
    funext i
    change (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inr i) = _
    rw [terminalInfinityDivisor,_root_.sum_apply]
    simp [Finsupp.single_apply]
  have hs : infinityCoordinates (terminalInfinitySeed D) = terminalCycleSeed q := by
    funext i
    change terminalInfinitySeed D (Sum.inr i) =
      originSheet q ((finRotate q).symm i) - originSheet q i
    rw [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
    change (Finsupp.single (Sum.inr (0 : Fin q)) (1:ℤ)) (Sum.inr ((finRotate q).symm i)) -
      (Finsupp.single (Sum.inr (0 : Fin q)) (1:ℤ) : SplitCoverDivisor F q) (Sum.inr i) = _
    simp [Finsupp.single_apply,originSheet]
  ext p
  cases p with
  | inl p =>
    rw [lambda_affine_remains_zero D _ (terminalInfinityDivisor_affine_zero n),smul_apply]
    have hz : terminalInfinitySeed D (Sum.inl p) = 0 := by
      rw [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
      change (Finsupp.single _ (1:ℤ) : SplitCoverDivisor F q) (Sum.inl _) -
        (Finsupp.single _ (1:ℤ) : SplitCoverDivisor F q) (Sum.inl p) = 0
      simp
    rw [hz,nsmul_zero]
  | inr i =>
    have H := infinityCoordinates_iterate D ((q-1)*n.factorization q)
      (terminalInfinityDivisor (F := F) (q := q) n)
    rw [h0,terminalSheetVector_apply_lambda] at H
    have H' := congrFun H i
    change _ = n • terminalCycleSeed q i at H'
    rw [smul_apply]
    have hi : terminalInfinitySeed D (Sum.inr i) = terminalCycleSeed q i := congrFun hs i
    rw [hi]
    exact H'

/-- Zero-based chain form: for cap=m=1+(q−1)r, the computed W_s
satisfies λ^s W_s = n(σ−1)∞₀. -/
theorem terminalInfinityChain_normalized
    (D : SplitKummerInfinityData F q d) (n s : ℕ) [Fact (Nat.Prime q)]
    (hs : s ≤ (q-1)*n.factorization q) :
    (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[s]
      (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom
        (1+(q-1)*n.factorization q) (terminalInfinityDivisor (F := F) (q := q) n) s) =
      n • terminalInfinitySeed D := by
  unfold principalInfinityChain
  rw [← Function.iterate_add_apply,
    show s + (1 + (q-1)*n.factorization q - 1 - s) = (q-1)*n.factorization q by omega]
  exact terminalInfinityDivisor_apply_lambda D n

end Divisor

end
end PrimeFieldFactorization.RiemannRoch
