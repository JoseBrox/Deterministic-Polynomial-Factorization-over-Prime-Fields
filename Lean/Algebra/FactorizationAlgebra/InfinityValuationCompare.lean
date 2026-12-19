module

public import FactorizationAlgebra.InfinityValuationPrefix

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial WithZero IsLocalRing FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

/-- A nonzero polynomial evaluated at any small nonzero parameter has
the exact valuation of its first nonzero term. -/
theorem valuation_small_eval₂ {K L : Type*} [Field K] [Field L]
    (v : Valuation L ℤᵐ⁰) (c : K →+* L)
    (hc : ∀ a : K, a ≠ 0 → v (c a) = 1)
    (z : L) (hz : v z < 1) (P : K[X]) (hp : P ≠ 0) :
    v (P.eval₂ c z) = v z ^ P.natTrailingDegree := by
  let k := P.natTrailingDegree
  obtain ⟨Q,hQ⟩ : X ^ k ∣ P :=
    X_pow_dvd_iff.mpr (fun _ hm => coeff_eq_zero_of_lt_natTrailingDegree hm)
  have he : Q.coeff 0 ≠ 0 := by
    have H := coeff_natTrailingDegree_ne_zero.mpr hp
    change P.coeff k ≠ 0 at H
    rw [hQ,mul_comm,coeff_mul_X_pow'] at H
    simpa using H
  let c₀ : K →+* v.valuationSubring :=
    c.codRestrict v.valuationSubring.toSubring (fun a => by
      change v (c a) ≤ 1
      by_cases h : a = 0
      · simp [h]
      · exact le_of_eq (hc a h))
  let z₀ : v.valuationSubring := ⟨z,hz.le⟩
  let y := Q.eval₂ c₀ z₀
  let r := residue v.valuationSubring
  have hr : r z₀ = 0 := (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hz)
  have hy : r y = (r.comp c₀) (Q.coeff 0) := by
    change r (Q.eval₂ c₀ z₀) = _
    rw [hom_eval₂,hr,eval₂_at_zero]
  have hunit := (residue_ne_zero_iff_isUnit y).mp
    (hy.trans_ne ((map_ne_zero_iff _ (r.comp c₀).injective).mpr he))
  have hy1 : v (y : L) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers v)).mp hunit
  have hyval : (y : L) = Q.eval₂ c z := by
    change v.valuationSubring.subtype (Q.eval₂ c₀ z₀) = _
    rw [hom_eval₂]
    rfl
  change v (P.eval₂ c z) = v z ^ k
  rw [hQ,eval₂_mul,eval₂_pow,eval₂_X,map_mul,map_pow, ← hyval,hy1,mul_one]

variable {K : Type*} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

def infinityNumeratorEval (d : ℕ) (H : K[X][X]) : CoverFunctionField F q :=
  H.eval₂ (eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q)) (infinityCoverU F q d)

def infinityNumeratorApprox (H : K[X][X]) (B : K[X]) : K[X] := H.eval B

omit [NeZero q] in
theorem infinityNumeratorApprox_eval₂ (H : K[X][X]) (B : K[X]) :
    (infinityNumeratorApprox H B).eval₂ (infinityCoverConst F q) (infinityCoverZ F q) =
      H.eval₂ (eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q))
        (B.eval₂ (infinityCoverConst F q) (infinityCoverZ F q)) := by
  unfold infinityNumeratorApprox
  rw [← eval₂_id]
  exact hom_eval₂ H (RingHom.id _) (eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q)) B

variable (v : Valuation (CoverFunctionField F q) ℤᵐ⁰)
variable (htriv : ∀ a : K, a ≠ 0 → v (infinityCoverConst F q a) = 1)
variable (hz : v (infinityCoverZ F q) < 1)

theorem infinityNumeratorEval_prefix (D : SplitKummerInfinityData F q d)
    (H : K[X][X]) (hq : (q : K) ≠ 0) (j : Fin q)
    (hj : residue _ (infinityValuationU v htriv hz D.degree_eq) =
      residue _ (infinityValuationConstants v htriv (D.alpha j)))
    (N : ℕ) (hN : 0 < N) :
    v (infinityNumeratorEval (F:=F) (q:=q) d H -
      (infinityNumeratorApprox H (infinityPrefix D j N)).eval₂
        (infinityCoverConst F q) (infinityCoverZ F q)) ≤ v (infinityCoverZ F q) ^ N := by
  let S := v.valuationSubring
  let φ := eval₂RingHom (infinityValuationConstants v htriv) (infinityValuationZ v hz)
  let A := infinityValuationU v htriv hz D.degree_eq
  let B := infinityValuationPoly v htriv hz (infinityPrefix D j N)
  have he : (A-B) ∣ (H.map φ).eval A - (H.map φ).eval B :=
    sub_dvd_eval_sub A B (H.map φ)
  obtain ⟨P,hP⟩ := he
  have hco (u : S) :
      (↑((H.map φ).eval u) : CoverFunctionField F q) =
        H.eval₂ (eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q))
          (u : CoverFunctionField F q) := by
    change S.subtype ((H.map φ).eval u) = _
    rw [← eval₂_id, hom_eval₂,eval₂_map]
    congr 1
    apply RingHom.ext
    intro P
    change (infinityValuationPoly v htriv hz P : CoverFunctionField F q) = _
    exact infinityValuationPoly_val v htriv hz P
  have h := congrArg (fun x : S => (x : CoverFunctionField F q)) hP
  change (↑((H.map φ).eval A) : CoverFunctionField F q) -
    (↑((H.map φ).eval B) : CoverFunctionField F q) =
      ((A : CoverFunctionField F q) - B) * (P : CoverFunctionField F q) at h
  rw [hco,hco, infinityValuationPoly_val v htriv hz (infinityPrefix D j N),
    ← infinityNumeratorApprox_eval₂] at h
  change infinityNumeratorEval (F:=F) (q:=q) d H - _ =
    (infinityCoverU F q d - _) * (P : CoverFunctionField F q) at h
  rw [h,map_mul]
  have hpre := infinityValuation_prefix v htriv hz D hq j hj N hN
  have hp : v (P : CoverFunctionField F q) ≤ 1 := P.property
  exact (mul_le_of_le_one_right zero_le hp).trans hpre


abbrev infLV (K : Type*) [Field K] : Valuation (LaurentSeries K) ℤᵐ⁰ := Valued.v

theorem infLV_of_order {f : LaurentSeries K} (hf : f ≠ 0) :
    infLV K f = exp (-f.order) := by
  apply le_antisymm
  · exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mpr
      (fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  · by_contra! h
    have hu := (_root_.map_ne_zero (infLV K)).mpr hf
    have hs : f.order < -log (infLV K f) := by
      have hh := (log_lt_log hu exp_ne_zero).mpr h
      rw [log_exp] at hh
      omega
    exact hf (HahnSeries.coeff_order_eq_zero.mp
      ((LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hu).mp le_rfl _ hs))

theorem infLV_infinityZ : infLV K (infinityZ : LaurentSeries K) = exp (-1) :=
  LaurentSeries.valuation_single_zpow K 1

theorem infLV_const (a : K) (ha : a ≠ 0) : infLV K (infinityConst a) = 1 := by
  rw [show infinityConst a = HahnSeries.single (0 : ℤ) a from HahnSeries.ofPowerSeries_C a,
    infLV_of_order (HahnSeries.single_ne_zero ha), HahnSeries.order_single ha, neg_zero, exp_zero]

omit [NeZero q] in
theorem coverInfinityMap_Z (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityMap D j (infinityCoverZ F q) = infinityZ := by
  unfold infinityCoverZ infinityCoverX coverPolynomial
  rw [map_inv₀, coverInfinityMap_x, inv_inv]

omit [NeZero q] in
theorem coverInfinityMap_U (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityMap D j (infinityCoverU F q d) = infinityPS (infinitySheet D.S D.alpha j) := by
  unfold infinityCoverU
  rw [map_mul,map_pow,coverInfinityMap_Z,coverInfinityMap_y,infinityY,infinityMonomial_pow,
    ← mul_assoc, infinityMonomial_mul]
  simp

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem coverInfinityMap_const (D : SplitKummerInfinityData F q d) (j : Fin q) (a : K) :
    coverInfinityMap D j (infinityCoverConst F q a) = infinityConst a := by
  change coverInfinityMap D j (AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) (C a))) = _
  rw [coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

omit [NeZero q] in
private theorem coverInfinityMap_poly_Z (D : SplitKummerInfinityData F q d) (j : Fin q) (P : K[X]) :
    coverInfinityMap D j (P.eval₂ (infinityCoverConst F q) (infinityCoverZ F q)) =
      infinityPS (P : PowerSeries K) := by
  rw [hom_eval₂,coverInfinityMap_Z, ← eval_at_infinityZ]
  congr 1
  apply RingHom.ext
  exact coverInfinityMap_const D j

omit [NeZero q] in
private theorem infinityNumeratorEval_Laurent (D : SplitKummerInfinityData F q d) (j : Fin q)
    (H : K[X][X]) :
    coverInfinityMap D j (infinityNumeratorEval (F:=F) (q:=q) d H) =
      infinityPS (H.eval₂ (algebraMap K[X] (PowerSeries K)) (infinitySheet D.S D.alpha j)) := by
  rw [infinityNumeratorEval,hom_eval₂,hom_eval₂,coverInfinityMap_U]
  congr 1
  apply RingHom.ext
  intro P
  exact coverInfinityMap_poly_Z D j P

omit [NeZero q] in
theorem infinityNumeratorEval_Laurent_prefix (D : SplitKummerInfinityData F q d) (j : Fin q)
    (H : K[X][X]) (N : ℕ) :
    infLV K (coverInfinityMap D j (infinityNumeratorEval (F:=F) (q:=q) d H) -
      infinityPS ((infinityNumeratorApprox H (infinityPrefix D j N) : K[X]) : PowerSeries K)) ≤
      exp (-(N : ℤ)) := by
  let A := infinitySheet D.S D.alpha j
  let B : PowerSeries K := (infinityPrefix D j N : K[X])
  let e := algebraMap K[X] (PowerSeries K)
  have he : PowerSeries.X ^ N ∣ A-B := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    simp only [A,B,infinityPrefix,infinitySheet,Polynomial.coe_mul,Polynomial.coe_C,
      map_sub,PowerSeries.coeff_C_mul,Polynomial.coeff_coe,PowerSeries.coeff_trunc,ite_eq_left hk,sub_self]
  have h := he.trans (sub_dvd_eval_sub A B (H.map e))
  rw [infinityNumeratorEval_Laurent, ← map_sub]
  apply (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K _).mpr
  apply PowerSeries.X_pow_dvd_iff.mp
  have HA : (H.map e).eval A = H.eval₂ e A := by rw [← eval₂_id, eval₂_map]; rfl
  have H0 : (infinityNumeratorApprox H (infinityPrefix D j N) : PowerSeries K) =
      (H.map e).eval B := by
    rw [eval_map, infinityNumeratorApprox, ← eval₂_id]
    change e (_ : K[X]) = _
    exact hom_eval₂ H (RingHom.id _) e _
  rw [← HA,H0]
  exact h


/-- For every actual nonzero H(z,U), the selected place has the same
integer order as its Laurent image, up to the single base scale v(z). -/
theorem infinityNumeratorEval_valuation (D : SplitKummerInfinityData F q d)
    (H : K[X][X]) (hn : infinityNumeratorEval (F:=F) (q:=q) d H ≠ 0)
    (hq : (q : K) ≠ 0) (j : Fin q)
    (hj : residue _ (infinityValuationU v htriv hz D.degree_eq) =
      residue _ (infinityValuationConstants v htriv (D.alpha j))) :
    v (infinityNumeratorEval (F:=F) (q:=q) d H) =
      v (infinityCoverZ F q) ^ (coverInfinityOrder D j (infinityNumeratorEval (F:=F) (q:=q) d H)) := by
  let g := infinityNumeratorEval (F:=F) (q:=q) d H
  let y := coverInfinityMap D j g
  let N := y.order.toNat + 1
  let P := infinityNumeratorApprox H (infinityPrefix D j N)
  have hy : y ≠ 0 := (_root_.map_ne_zero (coverInfinityMap D j)).mpr hn
  have hN : 0 < N := by dsimp [N]; omega
  have hbig : y.order < (N : ℤ) := by dsimp [N]; omega
  have hsmall := infinityNumeratorEval_Laurent_prefix D j H N
  change infLV K (y - infinityPS (P : PowerSeries K)) ≤ exp (-(N : ℤ)) at hsmall
  have hal : infLV K (infinityPS (P : PowerSeries K)) = infLV K y := by
    apply (infLV K).map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, infLV_of_order hy]
    exact hsmall.trans_lt (exp_lt_exp.mpr (by omega))
  have hp : P ≠ 0 := by
    intro he
    rw [he, Polynomial.coe_zero, map_zero, map_zero] at hal
    exact (_root_.map_ne_zero (infLV K)).mpr hy hal.symm
  have hk : (P.natTrailingDegree : ℤ) = y.order := by
    have H := valuation_small_eval₂ (infLV K) infinityConst infLV_const infinityZ
      (by rw [infLV_infinityZ, ← exp_zero]; exact exp_lt_exp.mpr (by decide)) P hp
    rw [eval_at_infinityZ,hal,infLV_of_order hy,infLV_infinityZ,← exp_nsmul] at H
    have ho := exp_inj.mp H
    simp only [nsmul_eq_mul, mul_neg, mul_one] at ho
    omega
  have HV := valuation_small_eval₂ v (infinityCoverConst F q) htriv (infinityCoverZ F q) hz P hp
  have hVsmall := infinityNumeratorEval_prefix v htriv hz D H hq j hj N hN
  have hz0 : 0 < v (infinityCoverZ F q) :=
    pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr (inv_ne_zero infinityCoverX_ne_zero))
  have he : v g = v (P.eval₂ (infinityCoverConst F q) (infinityCoverZ F q)) := by
    apply v.map_eq_of_sub_lt
    rw [HV]
    exact hVsmall.trans_lt (pow_lt_pow_right_of_lt_one₀ hz0 hz (by omega))
  change v g = v (infinityCoverZ F q) ^ y.order
  rw [he,HV,← hk,zpow_natCast]


private theorem subfield_eval₂_mem {A L : Type*} [CommSemiring A] [Field L]
    (T : Subfield L) (c : A →+* L) (hc : ∀ a, c a ∈ T) (x : L) (hx : x ∈ T) (p : A[X]) :
    p.eval₂ c x ∈ T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact T.add_mem hp hq
  | monomial n a => rw [eval₂_monomial]; exact T.mul_mem (hc a) (T.pow_mem hx n)

omit [NeZero q] in
private theorem coverChartMap_eval₂ (H : K[X][X]) :
    coverChartMap F q (AdjoinRoot.mk (equation F q) H) =
      H.eval₂ ((algebraMap (RatFunc K) (CoverFunctionField F q)).comp (algebraMap K[X] (RatFunc K)))
        (AdjoinRoot.root (coverKummerPolynomial F q)) := by
  let c := (algebraMap (RatFunc K) (CoverFunctionField F q)).comp (algebraMap K[X] (RatFunc K))
  have E : (coverChartMap F q).comp (AdjoinRoot.mk (equation F q)) =
      eval₂RingHom c (AdjoinRoot.root (coverKummerPolynomial F q)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change coverChartMap F q (AdjoinRoot.of (equation F q) a) = (C a).eval₂ _ _
      rw [coverChartMap_of,eval₂_C]
      rfl
    · change coverChartMap F q (yCoord F q) = X.eval₂ _ _
      rw [coverChartMap_y,eval₂_X]
  exact RingHom.congr_fun E H

omit [NeZero q] in
/-- All actual field elements are fractions of genuine polynomial
numerators in z and U. This is derived from the existing affine field
generation, since X=z⁻¹ and Y=U / z^d. -/
theorem infinityNumeratorEval_fraction (g : CoverFunctionField F q) :
    ∃ a b : K[X][X], infinityNumeratorEval (F:=F) (q:=q) d b ≠ 0 ∧
      g = infinityNumeratorEval (F:=F) (q:=q) d a / infinityNumeratorEval (F:=F) (q:=q) d b := by
  let L := CoverFunctionField F q
  let c := eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q)
  let e : K[X][X] →+* L := eval₂RingHom c (infinityCoverU F q d)
  let T := Subfield.closure (Set.range e)
  have he (H : K[X][X]) : e H ∈ T := Subfield.subset_closure ⟨H,rfl⟩
  have hc (a : K) : infinityCoverConst F q a ∈ T := by
    have H := he (C (C a))
    change eval₂ c _ (C (C a)) ∈ T at H
    rw [eval₂_C] at H
    change (C a).eval₂ _ _ ∈ T at H
    rwa [eval₂_C] at H
  have hz : infinityCoverZ F q ∈ T := by
    have H := he (C X)
    change eval₂ c _ (C X) ∈ T at H
    rw [eval₂_C] at H
    change (X : K[X]).eval₂ _ _ ∈ T at H
    rwa [eval₂_X] at H
  have hx : infinityCoverX F q ∈ T := by simpa only [infinityCoverZ,inv_inv] using T.inv_mem hz
  have hY : AdjoinRoot.root (coverKummerPolynomial F q) ∈ T := by
    have hu := he X
    change (X : K[X][X]).eval₂ c _ ∈ T at hu
    rw [eval₂_X] at hu
    have H := T.div_mem hu (T.pow_mem hz d)
    change (infinityCoverZ F q ^ d * AdjoinRoot.root _) / infinityCoverZ F q ^ d ∈ T at H
    rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (inv_ne_zero infinityCoverX_ne_zero))] at H
    exact H
  have hP (P : K[X]) : coverPolynomial F q P ∈ T := by
    rw [coverPolynomial_eq_eval₂]
    exact subfield_eval₂_mem T _ hc _ hx P
  have hchart (a : Chart F q) : coverChartMap F q a ∈ T := by
    obtain ⟨H,rfl⟩ := AdjoinRoot.mk_surjective a
    rw [coverChartMap_eval₂]
    exact subfield_eval₂_mem T _ hP _ hY H
  obtain ⟨a,b,_,hg⟩ := coverField_eq_chart_fraction F q g
  have ht : g ∈ T := hg ▸ T.div_mem (hchart a) (hchart b)
  obtain ⟨y,hy,z,hz',eq⟩ := Subfield.mem_closure_iff.mp ht
  have hle : Subring.closure (Set.range e) ≤ e.range := Subring.closure_le.mpr le_rfl
  obtain ⟨a,rfl⟩ := hle hy
  obtain ⟨b,rfl⟩ := hle hz'
  by_cases hb : e b = 0
  · have hg0 : g = 0 := by rw [← eq,hb,div_zero]
    exact ⟨0,1,by change e 1 ≠ 0; simp, by rw [hg0]; change _ = e 0 / e 1; simp⟩
  · exact ⟨a,b,hb,eq.symm⟩

theorem infinityValuation_scaled_order (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (j : Fin q)
    (hj : residue _ (infinityValuationU v htriv hz D.degree_eq) =
      residue _ (infinityValuationConstants v htriv (D.alpha j)))
    (g : CoverFunctionField F q) (hg : g ≠ 0) :
    v g = v (infinityCoverZ F q) ^ (coverInfinityOrder D j g) := by
  obtain ⟨a,b,hb,he⟩ := infinityNumeratorEval_fraction (d:=d) g
  have ha : infinityNumeratorEval (F:=F) (q:=q) d a ≠ 0 := by
    intro hz
    exact hg (he.trans (by rw [hz,zero_div]))
  have hA := infinityNumeratorEval_valuation v htriv hz D a ha hq j hj
  have hB := infinityNumeratorEval_valuation v htriv hz D b hb hq j hj
  have hZ : v (infinityCoverZ F q) ≠ 0 :=
    (_root_.map_ne_zero v).mpr (inv_ne_zero infinityCoverX_ne_zero)
  rw [he,map_div₀,hA,hB, ← zpow_sub₀ hZ]
  congr 1
  unfold coverInfinityOrder
  have hbL := (_root_.map_ne_zero (coverInfinityMap D j)).mpr hb
  have haL := (_root_.map_ne_zero (coverInfinityMap D j)).mpr ha
  have H := HahnSeries.order_mul hbL (inv_ne_zero hbL)
  rw [mul_inv_cancel₀ hbL,HahnSeries.order_one] at H
  rw [map_div₀, div_eq_mul_inv, HahnSeries.order_mul haL (inv_ne_zero hbL)]
  omega


/-- Normalization is used only here. Surjectivity onto the integer value
group forces the scale of z to be one; the valuation then agrees on every
element of the original field with the selected actual Laurent map. -/
theorem infinityValuation_exhaustion (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q)
    (hnorm : Function.Surjective v) :
    ∃! j : Fin q,
      residue _ (infinityValuationU v htriv hz D.degree_eq) =
        residue _ (infinityValuationConstants v htriv (D.alpha j)) ∧
      ∀ g : CoverFunctionField F q, v g = infLV K (coverInfinityMap D j g) := by
  obtain ⟨j,hj,huniq⟩ := infinityValuation_select v htriv hz D hζ
  let z := infinityCoverZ F q
  have hz0 : v z ≠ 0 := (_root_.map_ne_zero v).mpr (inv_ne_zero infinityCoverX_ne_zero)
  obtain ⟨g,hg⟩ := hnorm (exp (-1))
  have hg0 : g ≠ 0 := by
    intro he
    rw [he,map_zero] at hg
    exact exp_ne_zero hg.symm
  have H := infinityValuation_scaled_order v htriv hz D hq j hj g hg0
  change v g = v z ^ coverInfinityOrder D j g at H
  rw [hg, ← exp_log hz0, ← exp_zsmul] at H
  have H' := exp_inj.mp H
  change -1 = coverInfinityOrder D j g * log (v z) at H'
  have hneg : log (v z) < 0 := by
    simpa only [log_one] using (log_lt_log hz0 one_ne_zero).mpr hz
  have hlog : log (v z) = -1 := by
    rcases (Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp H'.symm) with h | h
    · exact h.2
    · omega
  have hscale : v z = exp (-1) := (exp_log hz0).symm.trans (congrArg exp hlog)
  refine ⟨j,⟨hj,?_⟩,fun i hi => huniq i hi.1⟩
  intro b
  by_cases hb : b = 0
  · rw [hb,map_zero,map_zero,map_zero]
  · have hbL := (_root_.map_ne_zero (coverInfinityMap D j)).mpr hb
    rw [infinityValuation_scaled_order v htriv hz D hq j hj b hb,
      infLV_of_order hbL, show v (infinityCoverZ F q) = exp (-1) from hscale, ← exp_zsmul]
    congr 1
    unfold coverInfinityOrder
    simp


def namedInfinityValuation (D : SplitKummerInfinityData F q d) (j : Fin q) :
    Valuation (CoverFunctionField F q) ℤᵐ⁰ :=
  (infLV K).comap (coverInfinityMap D j)

omit [NeZero q] in
theorem namedInfinityValuation_Z (D : SplitKummerInfinityData F q d) (j : Fin q) :
    namedInfinityValuation D j (infinityCoverZ F q) = exp (-1) := by
  change infLV K (coverInfinityMap D j (infinityCoverZ F q)) = _
  rw [coverInfinityMap_Z,infLV_infinityZ]

omit [NeZero q] in
theorem namedInfinityValuation_constants (D : SplitKummerInfinityData F q d) (j : Fin q)
    (a : K) (ha : a ≠ 0) : namedInfinityValuation D j (infinityCoverConst F q a) = 1 := by
  change infLV K (coverInfinityMap D j (infinityCoverConst F q a)) = 1
  rw [coverInfinityMap_const]
  exact infLV_const a ha

omit [NeZero q] in
theorem namedInfinityValuation_surjective (D : SplitKummerInfinityData F q d) (j : Fin q) :
    Function.Surjective (namedInfinityValuation D j) := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by rw [map_zero,ha]⟩
  · refine ⟨infinityCoverZ F q ^ (-log a),?_⟩
    rw [map_zpow₀,namedInfinityValuation_Z,← exp_zsmul]
    simpa [zsmul_eq_mul] using exp_log ha

omit [NeZero q] in
theorem namedInfinityValuation_distinct (D : SplitKummerInfinityData F q d) :
    Function.Injective (namedInfinityValuation D) := by
  intro i j h
  let g := infinityCoverU F q d - infinityCoverConst F q (D.alpha i)
  have he (k : Fin q) : coverInfinityMap D k g =
      infinityPS (infinitySheet D.S D.alpha k - PowerSeries.C (D.alpha i)) := by
    change coverInfinityMap D k (_ - _) = _
    rw [map_sub,coverInfinityMap_U,coverInfinityMap_const,map_sub]
    rfl
  have H (k : Fin q) : namedInfinityValuation D k g ≤ exp (-1) ↔ D.alpha k = D.alpha i := by
    change infLV K (coverInfinityMap D k g) ≤ exp (-1) ↔ _
    rw [he]
    have hval := LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 1)
      (infinitySheet D.S D.alpha k - PowerSeries.C (D.alpha i))
    refine hval.trans ?_
    constructor
    · intro h
      have hh := h 0 (by decide)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
      simpa [infinitySheet, D.constant_eq, sub_eq_zero] using hh
    · intro he n hn
      have hn0 : n = 0 := by omega
      subst n
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [infinitySheet, D.constant_eq, he]
  have hi := (H i).mpr rfl
  rw [h] at hi
  exact (D.sheets_distinct ((H j).mp hi)).symm

include htriv hz in
/-- Exhaustion stated directly as equality of valuations on the cover,
not merely on a chosen polynomial chart. -/
theorem infinityValuation_eq_unique_named (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q)
    (hnorm : Function.Surjective v) :
    ∃! j : Fin q, v = namedInfinityValuation D j := by
  obtain ⟨j,⟨_,hj⟩,_⟩ := infinityValuation_exhaustion v htriv hz D hq hζ hnorm
  have e : v = namedInfinityValuation D j := Valuation.ext hj
  exact ⟨j,e,fun k hk => namedInfinityValuation_distinct D (hk.symm.trans e)⟩

end
end PrimeFieldFactorization.RiemannRoch
