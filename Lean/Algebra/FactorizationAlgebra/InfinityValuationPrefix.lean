module

public import FactorizationAlgebra.InfinityLaurentEmbedding
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsLocalRing FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type*} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

abbrev infinityCoverConst (F : K[X]) (q : ℕ) : K →+* CoverFunctionField F q :=
  (algebraMap (RatFunc K) (CoverFunctionField F q)).comp coverConstant

abbrev infinityCoverX (F : K[X]) (q : ℕ) := coverPolynomial F q X
abbrev infinityCoverZ (F : K[X]) (q : ℕ) [Fact (Irreducible (coverKummerPolynomial F q))] := (infinityCoverX F q)⁻¹
abbrev infinityCoverU (F : K[X]) (q d : ℕ) [Fact (Irreducible (coverKummerPolynomial F q))] :=
  infinityCoverZ F q ^ d * AdjoinRoot.root (coverKummerPolynomial F q)

omit [NeZero q] in
theorem coverPolynomial_eq_eval₂ (p : K[X]) :
    coverPolynomial F q p = p.eval₂ (infinityCoverConst F q) (infinityCoverX F q) := by
  let e := (algebraMap (RatFunc K) (CoverFunctionField F q)).comp (algebraMap K[X] (RatFunc K))
  have h : e = eval₂RingHom (infinityCoverConst F q) (infinityCoverX F q) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [coe_eval₂RingHom,eval₂_C]
      rfl
    · rw [coe_eval₂RingHom,eval₂_X]
      rfl
  exact RingHom.congr_fun h p

omit [NeZero q] in
theorem infinityCoverX_ne_zero : infinityCoverX F q ≠ 0 :=
  (map_ne_zero_iff _ (AdjoinRoot.of (coverKummerPolynomial F q)).injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr X_ne_zero)

omit [NeZero q] in
/-- The scaled *field element* U=z^dY satisfies the reversed equation
without a local chart or an already chosen place. -/
theorem infinityCoverU_pow (hdeg : F.natDegree = q*d) :
    infinityCoverU F q d ^ q = F.reverse.eval₂ (infinityCoverConst F q) (infinityCoverZ F q) := by
  let x := infinityCoverX F q
  let : Invertible x := invertibleOfNonzero infinityCoverX_ne_zero
  have H := eval₂_reverse_mul_pow (infinityCoverConst F q) x F
  rw [invOf_eq_inv, hdeg, ← coverPolynomial_eq_eval₂] at H
  have hy : AdjoinRoot.root (coverKummerPolynomial F q) ^ q = coverPolynomial F q F := by
    have H := AdjoinRoot.eval₂_root (coverKummerPolynomial F q)
    simpa [coverKummerPolynomial,coverRadicand,sub_eq_zero] using H
  change (x⁻¹ ^ d * AdjoinRoot.root _) ^ q = _
  rw [mul_pow, ← pow_mul, mul_comm d q, hy, ← H, mul_left_comm, ← mul_pow,
    inv_mul_cancel₀ infinityCoverX_ne_zero, one_pow, mul_one]

variable (v : Valuation (CoverFunctionField F q) ℤᵐ⁰)
variable (htriv : ∀ a : K, a ≠ 0 → v (infinityCoverConst F q a) = 1)
variable (hz : v (infinityCoverZ F q) < 1)

def infinityValuationConstants : K →+* v.valuationSubring :=
  (infinityCoverConst F q).codRestrict v.valuationSubring.toSubring
    (fun a => by
      change v (infinityCoverConst F q a) ≤ 1
      by_cases h : a = 0
      · simp [h]
      · exact le_of_eq (htriv a h))

def infinityValuationZ : v.valuationSubring := ⟨infinityCoverZ F q,hz.le⟩

def infinityValuationPoly (P : K[X]) : v.valuationSubring :=
  P.eval₂ (infinityValuationConstants v htriv) (infinityValuationZ v hz)

omit [NeZero q] in
theorem infinityValuationPoly_val (P : K[X]) :
    (infinityValuationPoly v htriv hz P : CoverFunctionField F q) =
      P.eval₂ (infinityCoverConst F q) (infinityCoverZ F q) := by
  change v.valuationSubring.subtype (P.eval₂ _ _) = _
  rw [hom_eval₂]
  rfl

omit [NeZero q] in
theorem infinityValuationPoly_residue (P : K[X]) :
    residue _ (infinityValuationPoly v htriv hz P) =
      residue _ (infinityValuationConstants v htriv (P.coeff 0)) := by
  have he : residue _ (infinityValuationZ v hz) = 0 :=
    (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hz)
  rw [infinityValuationPoly, hom_eval₂, he, eval₂_at_zero]
  rfl

def infinityValuationU (hdeg : F.natDegree = q*d) : v.valuationSubring :=
  ⟨infinityCoverU F q d, by
    have h := (infinityValuationPoly v htriv hz F.reverse).property
    change v ((infinityValuationPoly v htriv hz F.reverse : v.valuationSubring) :
      CoverFunctionField F q) ≤ 1 at h
    rw [infinityValuationPoly_val, ← infinityCoverU_pow hdeg, map_pow] at h
    change v (infinityCoverU F q d) ≤ 1
    by_contra! h'
    exact (not_lt_of_ge h) (one_lt_pow₀ h' (NeZero.ne q))⟩

theorem infinityValuationU_pow (hdeg : F.natDegree = q*d) :
    infinityValuationU v htriv hz hdeg ^ q = infinityValuationPoly v htriv hz F.reverse := by
  apply Subtype.ext
  change infinityCoverU F q d ^ q = (infinityValuationPoly v htriv hz F.reverse : CoverFunctionField F q)
  rw [infinityCoverU_pow hdeg, infinityValuationPoly_val]

/-- At every valuation with trivial constants and positive z-order the
actual residue of U selects a unique split sheet. The residue field
is the actual quotient of this valuation ring, and is not assumed to be K. -/
theorem infinityValuation_select (D : SplitKummerInfinityData F q d)
    (hζ : IsPrimitiveRoot D.zeta q) :
    ∃! j : Fin q, residue _ (infinityValuationU v htriv hz D.degree_eq) =
      residue _ (infinityValuationConstants v htriv (D.alpha j)) := by
  let f : K →+* ResidueField v.valuationSubring :=
    (residue _).comp (infinityValuationConstants v htriv)
  have H := congrArg (residue _) (infinityValuationU_pow v htriv hz D.degree_eq)
  rw [map_pow, infinityValuationPoly_residue, coeff_zero_reverse, D.monic, map_one, map_one] at H
  have hz' := hζ.inv.map_of_injective f.injective
  obtain ⟨j,hj,hj'⟩ := hz'.eq_pow_of_pow_eq_one H
  have hf (a : Fin q) : f (D.alpha a) = f D.zeta⁻¹ ^ a.val := by rw [D.sheet_eq,map_pow]
  refine ⟨⟨j,hj⟩, ?_, ?_⟩
  · exact hj'.symm.trans (hf ⟨j,hj⟩).symm
  · intro l hl
    apply Fin.ext
    apply hz'.pow_inj l.isLt hj
    exact (hf l).symm.trans (hl.symm.trans hj'.symm)


/-- The selected finite Hensel polynomial. For normalized input,
its coefficients below N are the checked finite Hensel prefix. -/
def infinityPrefix (D : SplitKummerInfinityData F q d) (j : Fin q) (N : ℕ) : K[X] :=
  C (D.alpha j) * PowerSeries.trunc N D.S

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem infinityPrefix_pow_dvd (D : SplitKummerInfinityData F q d) (j : Fin q) (N : ℕ) :
    X ^ N ∣ F.reverse - infinityPrefix D j N ^ q := by
  have ha : D.alpha j ^ q = 1 := by
    rw [D.sheet_eq, ← pow_mul, Nat.mul_comm, pow_mul, inv_pow,D.zeta_pow_eq_one,inv_one,one_pow]
  rw [infinityPrefix, mul_pow, ← map_pow, ha, C_1, one_mul, X_pow_dvd_iff]
  intro k hk
  have h := congrArg (fun p : K[X] => p.coeff k) (PowerSeries.trunc_trunc_pow D.S N q)
  rw [D.hensel_eq] at h
  simp only [PowerSeries.coeff_trunc, ite_eq_left hk, ← Polynomial.coe_pow, Polynomial.coeff_coe] at h
  exact sub_eq_zero.mpr h.symm

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem infinityPrefix_coeff_zero (D : SplitKummerInfinityData F q d) (j : Fin q)
    (N : ℕ) (hN : 0 < N) : (infinityPrefix D j N).coeff 0 = D.alpha j := by
  rw [infinityPrefix, coeff_C_mul, PowerSeries.coeff_trunc, ite_eq_left hN,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,D.constant_eq,mul_one]

/-- At the actual arbitrary valuation, the sheet selected by residue
agrees with the finite Hensel polynomial to precision at least N·ord(z).
The factor used in Hensel comparison is proved a unit from its residue. -/
theorem infinityValuation_prefix (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (j : Fin q)
    (hj : residue _ (infinityValuationU v htriv hz D.degree_eq) =
      residue _ (infinityValuationConstants v htriv (D.alpha j)))
    (N : ℕ) (hN : 0 < N) :
    v (infinityCoverU F q d -
      (infinityPrefix D j N).eval₂ (infinityCoverConst F q) (infinityCoverZ F q)) ≤
        v (infinityCoverZ F q) ^ N := by
  let R := v.valuationSubring
  let U := infinityValuationU v htriv hz D.degree_eq
  let B := infinityValuationPoly v htriv hz (infinityPrefix D j N)
  let α := (residue R) (infinityValuationConstants v htriv (D.alpha j))
  let Q : R := ∑ i ∈ Finset.range q, U ^ i * B ^ (q-1-i)
  have hB : residue R B = α := by
    change residue R (infinityValuationPoly v htriv hz (infinityPrefix D j N)) = α
    rw [infinityValuationPoly_residue, infinityPrefix_coeff_zero D j N hN]
  have hU : residue R U = α := hj
  have hQ : residue R Q = ((q : ℕ) : ResidueField R) * α ^ (q-1) := by
    unfold Q
    simp only [map_sum,map_mul,map_pow,hB,hU]
    have hsum : ∑ i ∈ Finset.range q, α ^ i * α ^ (q-1-i) =
        ∑ _ ∈ Finset.range q, α ^ (q-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_add, show i+(q-1-i)=q-1 by have := Finset.mem_range.mp hi; omega]
    rw [hsum, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  let f : K →+* ResidueField R := (residue R).comp (infinityValuationConstants v htriv)
  have hq' : ((q : ℕ) : ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero_iff f f.injective).mpr hq
  have hα : α ≠ 0 := by
    apply (map_ne_zero_iff f f.injective).mpr
    rw [D.sheet_eq]
    apply pow_ne_zero
    apply inv_ne_zero
    intro hz
    have H := D.zeta_pow_eq_one
    rw [hz, zero_pow (NeZero.ne q)] at H
    exact zero_ne_one H
  have hunit := (residue_ne_zero_iff_isUnit Q).mp (hQ.trans_ne (mul_ne_zero hq' (pow_ne_zero _ hα)))
  have hqv : v (Q : CoverFunctionField F q) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers v)).mp hunit
  obtain ⟨P,hP⟩ := infinityPrefix_pow_dvd D j N
  have he : U ^ q - B ^ q =
      infinityValuationZ v hz ^ N * infinityValuationPoly v htriv hz P := by
    let e := eval₂RingHom (infinityValuationConstants v htriv) (infinityValuationZ v hz)
    have H := congrArg e hP
    change U ^ q - e (infinityPrefix D j N) ^ q = _
    rw [show U ^ q = e F.reverse from infinityValuationU_pow v htriv hz D.degree_eq]
    have eX : e X = infinityValuationZ v hz := eval₂_X _ _
    have eP : e P = infinityValuationPoly v htriv hz P := by
      unfold e infinityValuationPoly
      rw [coe_eval₂RingHom]
    simpa only [map_sub,map_pow,map_mul,eX,eP] using H
  have H := geom_sum₂_mul U B q
  change Q * (U-B) = U ^ q - B ^ q at H
  rw [he] at H
  have hv := congrArg (fun a : R => v (a : CoverFunctionField F q)) H
  change v ((Q : CoverFunctionField F q) * ((U : CoverFunctionField F q) - B)) =
    v (infinityCoverZ F q ^ N * (infinityValuationPoly v htriv hz P : CoverFunctionField F q)) at hv
  rw [map_mul,hqv,one_mul,map_mul,map_pow] at hv
  rw [← infinityValuationPoly_val v htriv hz (infinityPrefix D j N)]
  change v ((U : CoverFunctionField F q) - B) ≤ _
  rw [hv]
  exact mul_le_of_le_one_right zero_le
    (infinityValuationPoly v htriv hz P).property


/-- The selected residue gives one and the same finite-prefix bound at
every positive N, rather than a different sheet at each precision. -/
theorem infinityValuation_existsUnique_prefix (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    ∃! j : Fin q,
      residue _ (infinityValuationU v htriv hz D.degree_eq) =
        residue _ (infinityValuationConstants v htriv (D.alpha j)) ∧
      ∀ N > 0, v (infinityCoverU F q d -
        (infinityPrefix D j N).eval₂ (infinityCoverConst F q) (infinityCoverZ F q)) ≤
          v (infinityCoverZ F q) ^ N := by
  obtain ⟨j,hj,huniq⟩ := infinityValuation_select v htriv hz D hζ
  exact ⟨j,⟨hj,fun N hN => infinityValuation_prefix v htriv hz D hq j hj N hN⟩,
    fun k hk => huniq k hk.1⟩

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem actualInfinityPrefix_coeff (F : K[X]) (q d : ℕ)
    (hF : F.Monic) (hdeg : F.natDegree = q*d) (hq : (q : K) ≠ 0)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) (j : Fin q) (N : ℕ) (k : Fin N) :
    (infinityPrefix (normalizedKummerInfinityData F q d hF hdeg hq ζ hζ) j N).coeff k.val =
      ζ⁻¹ ^ j.val * henselPrefix q (fun k => F.reverse.coeff k) N k.val := by
  rw [infinityPrefix,coeff_C_mul,PowerSeries.coeff_trunc,ite_eq_left k.isLt]
  exact congrArg (fun x => ζ⁻¹ ^ j.val * x) (normalizedHensel_prefix q _ N k)

end
end PrimeFieldFactorization.RiemannRoch
