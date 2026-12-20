module

public import FactorizationAlgebra.RetainedBranchNormOrder

/-! Infinity reduction of the genuine finite coefficient lattice.
A polynomial basis minimizes the shifted height sum. Any dependence
of the leading Laurent rows gives a literal unimodular column
replacement at a pivot of greatest height, contradicting minimality.
No fast reduction algorithm or bound on its bit cost is claimed. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Reduce

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
variable (D : SplitKummerInfinityData F q d)
variable (w : Fin q → ℤ)

private instance : Nonempty (Fin q) := ⟨0⟩

/-- True signed height in the q named Laurent embeddings. -/
def normInfinityHeight (x : L) : ℤ :=
  (Finset.univ : Finset (Fin q)).sup' Finset.univ_nonempty
    (fun j => -coverInfinityOrder D j x - w j)

/-- Actual Laurent series in the normalized sheet at a given
height, not a row guessed from numerator coordinate degrees. -/
def normInfinityScaled (x : L) (m : ℤ) (j : Fin q) : LaurentSeries K :=
  infinityMonomial (m + w j) * coverInfinityMap D j x

/-- The leading vector at the true height of the column. -/
def normInfinityLead (x : L) : Fin q → K :=
  fun j => (normInfinityScaled D w x (normInfinityHeight D w x) j).coeff 0

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem normInfinityHeight_le (x : L) (m : ℤ) :
    normInfinityHeight D w x ≤ m ↔ ∀ j, -coverInfinityOrder D j x - w j ≤ m := by
  simp [normInfinityHeight,Finset.sup'_le_iff]

omit [NeZero q] in
private theorem normInfinityScaled_nonzero {x : L} (hx : x ≠ 0) (m : ℤ) (j : Fin q) :
    normInfinityScaled D w x m j ≠ 0 :=
  mul_ne_zero (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx)

omit [NeZero q] in
private theorem normInfinityScaled_order {x : L} (hx : x ≠ 0) (m : ℤ) (j : Fin q) :
    (normInfinityScaled D w x m j).order = m + w j + coverInfinityOrder D j x := by
  unfold normInfinityScaled coverInfinityOrder
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx),
    HahnSeries.order_single one_ne_zero]

/-- Every scaled column at or above its true height is regular at
every sheet; this yields the actual normalized power-series rows. -/
theorem normInfinityScaled_regular (x : L) (m : ℤ) (hm : normInfinityHeight D w x ≤ m) (j : Fin q) :
    normInfinityScaled D w x m j ∈ branchNormRegular := by
  by_cases hx : x = 0
  · simp [hx,normInfinityScaled,branchNormRegular]
  rw [branchNormRegular_iff,normInfinityScaled_order D w hx]
  have H := (normInfinityHeight_le D w x m).mp hm j
  linarith

private theorem normInfinityHeight_lt_of_lead_zero (x : L) (hx : x ≠ 0) (m : ℤ)
    (hm : normInfinityHeight D w x ≤ m)
    (hz : ∀ j, (normInfinityScaled D w x m j).coeff 0 = 0) :
    normInfinityHeight D w x < m := by
  suffices H : normInfinityHeight D w x ≤ m - 1 by omega
  apply (normInfinityHeight_le D w x _).mpr
  intro j
  have H := (branchNormRegular_iff _).mp (normInfinityScaled_regular D w x m hm j)
  have hh : (normInfinityScaled D w x m j).order ≠ 0 := by
    intro he
    have HN := mt HahnSeries.coeff_order_eq_zero.mp (normInfinityScaled_nonzero D w hx m j)
    exact HN (he.symm ▸ hz j)
  rw [normInfinityScaled_order D w hx] at H hh
  omega

omit [NeZero q] in
private theorem normInfinity_aeval_cover (p : K[X]) :
    aeval (infinityCoverX F q) p = coverPolynomial F q p := by
  change p.eval₂ (infinityCoverConst F q) (infinityCoverX F q) = _
  rw [← coverPolynomial_eq_eval₂]

private theorem normInfinity_poly_monomial (a : K) (m : ℕ) :
    infinityPolynomialMap (C a * X^m) = infinityConst a * infinityMonomial (-(m : ℤ)) := by
  rw [map_mul,map_pow,show infinityPolynomialMap (C a) = infinityConst a from eval₂_C _ _,
    show infinityPolynomialMap X = (infinityZ : LaurentSeries K)⁻¹ from eval₂_X _ _,
    ← zpow_natCast,inv_zpow,← zpow_neg,← RatFunc.single_zpow]

omit [NeZero q] in
private theorem normInfinity_replace_col {M : Type} [AddCommGroup M] [Module K[X] M]
    (b : Module.Basis (Fin q) K[X] M) (j : Fin q) (v : Fin q → K[X]) (hv : v j = 1) :
    ∃ b' : Module.Basis (Fin q) K[X] M,
      b' j = ∑ i, v i • b i ∧ ∀ i, i ≠ j → b' i = b i := by
  classical
  let z := (∑ i, v i • b i) - b j
  let f := b.coord j
  have hz : f z = 0 := by
    change (b.repr ((∑ i, v i • b i) - b j)) j = 0
    rw [map_sub,sub_apply,Module.Basis.repr_sum_self,Module.Basis.repr_self_apply,hv,ite_eq_left rfl,sub_self]
  let T : M →ₗ[K[X]] M := LinearMap.id + f.smulRight z
  let S : M →ₗ[K[X]] M := LinearMap.id - f.smulRight z
  have hT (x : M) : T x = x + f x • z := rfl
  have hS (x : M) : S x = x - f x • z := rfl
  let e : M ≃ₗ[K[X]] M :=
    { T with
      invFun := S
      left_inv := fun x => by
        change S (T x) = x
        rw [hS,hT,map_add,map_smul,hz,smul_zero,add_zero,add_sub_cancel_right]
      right_inv := fun x => by
        change T (S x) = x
        rw [hT,hS,map_sub,map_smul,hz,smul_zero,sub_zero,sub_add_cancel] }
  refine ⟨b.map e, ?_, ?_⟩
  · rw [Module.Basis.map_apply]
    change T (b j) = _
    rw [hT]
    simp [f,z,Module.Basis.coord_apply]
  · intro i hi
    rw [Module.Basis.map_apply]
    change T (b i) = _
    rw [hT]
    simp [f,Module.Basis.coord_apply,Ne.symm hi]

private theorem normInfinity_reducing_relation {M : Type} [AddCommGroup M] [Module K[X] M]
    (φ : M →ₗ[K[X]] L) (hφ : Function.Injective φ)
    (hscalar : ∀ p : K[X], ∀ x : L, p • x = coverPolynomial F q p * x)
    (b : Module.Basis (Fin q) K[X] M)
    (c : Fin q → K) (hc : ∑ i, c i • normInfinityLead D w (φ (b i)) = 0)
    (j : Fin q) (hj : c j ≠ 0)
    (hmax : ∀ i, c i ≠ 0 → normInfinityHeight D w (φ (b i)) ≤ normInfinityHeight D w (φ (b j))) :
    ∃ b' : Module.Basis (Fin q) K[X] M,
      normInfinityHeight D w (φ (b' j)) < normInfinityHeight D w (φ (b j)) ∧
      ∀ i, i ≠ j → b' i = b i := by
  classical
  let hf (i : Fin q) := normInfinityHeight D w (φ (b i))
  let m := hf j
  let v (i : Fin q) : K[X] := C (c i / c j) * X^((m - hf i).toNat)
  have hv : v j = 1 := by simp [v,m,div_self hj]
  obtain ⟨b',hb',hb⟩ := normInfinity_replace_col b j v hv
  refine ⟨b',?_,hb⟩
  let y := φ (b' j)
  have hy : y ≠ 0 := fun h => (b'.ne_zero j) (hφ (h.trans (map_zero φ).symm))
  have hs (r : Fin q) :
      normInfinityScaled D w y m r =
        ∑ i, infinityConst (c i / c j) * normInfinityScaled D w (φ (b i)) (hf i) r := by
    unfold normInfinityScaled
    change infinityMonomial (m+w r) * coverInfinityMap D r (φ (b' j)) = _
    rw [hb',map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,hscalar,map_mul]
    have he : coverInfinityMap D r (coverPolynomial F q (v i)) =
        infinityRatFuncMap (algebraMap K[X] (RatFunc K) (v i)) := coverInfinityMap_of D r _
    rw [he]
    change infinityMonomial (m+w r) * (infinityRatFuncMap (algebraMap K[X] (RatFunc K) (v i)) *
      coverInfinityMap D r (φ (b i))) = _
    rw [infinityRatFuncMap_ofPolynomial,normInfinity_poly_monomial]
    by_cases hci : c i = 0
    · simp [hci]
    · have hcast : ((m - hf i).toNat : ℤ) = m - hf i :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hmax i hci))
      rw [hcast]
      calc
        _ = infinityConst (c i / c j) *
            ((infinityMonomial (m+w r) * infinityMonomial (-(m-hf i))) *
                coverInfinityMap D r (φ (b i))) := by ring
        _ = _ := by
          rw [infinityMonomial_mul,show m+w r + -(m-hf i) = hf i+w r by ring]
  have hr (r : Fin q) : normInfinityScaled D w y m r ∈ branchNormRegular := by
    rw [hs]
    apply Subring.sum_mem
    intro i _
    apply Subring.mul_mem
    · exact ⟨PowerSeries.C _,rfl⟩
    · exact normInfinityScaled_regular D w _ _ le_rfl r
  have hm : normInfinityHeight D w y ≤ m := by
    apply (normInfinityHeight_le D w y m).mpr
    intro r
    have H := (branchNormRegular_iff _).mp (hr r)
    rw [normInfinityScaled_order D w hy] at H
    linarith
  apply normInfinityHeight_lt_of_lead_zero D w y hy m hm
  intro r
  rw [hs,HahnSeries.coeff_sum]
  have H (i : Fin q) :
      (infinityConst (c i / c j) * normInfinityScaled D w (φ (b i)) (hf i) r).coeff 0 =
        (c i / c j) * normInfinityLead D w (φ (b i)) r := by
    rw [show infinityConst (c i / c j) = HahnSeries.single (0 : ℤ) (c i / c j) by
      exact HahnSeries.ofPowerSeries_C _,
      HahnSeries.coeff_single_mul,sub_zero]
    rfl
  simp_rw [H,div_eq_mul_inv,mul_right_comm _ (c j)⁻¹,← Finset.sum_mul]
  have HH := congrFun hc r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at HH
  rw [HH,zero_mul]

/-- Exact reducedness existence in the actual Laurent height: no
infinity rows or degree bounds are assumed. Only a lower bound for
nonzero elements of the finite lattice is needed to minimize. -/
theorem normInfinity_exists_reduced {M : Type} [AddCommGroup M] [Module K[X] M]
    (φ : M →ₗ[K[X]] L) (hφ : Function.Injective φ)
    (hscalar : ∀ p : K[X], ∀ x : L, p • x = coverPolynomial F q p * x)
    (b₀ : Module.Basis (Fin q) K[X] M) (m₀ : ℤ)
    (hfloor : ∀ x : M, x ≠ 0 → m₀ ≤ normInfinityHeight D w (φ x)) :
    ∃ b : Module.Basis (Fin q) K[X] M, LinearIndependent K (fun i => normInfinityLead D w (φ (b i))) := by
  classical
  let measure := fun b : Module.Basis (Fin q) K[X] M =>
    ∑ i : Fin q, (normInfinityHeight D w (φ (b i)) - m₀).toNat
  have existence : ∃ n : ℕ, ∃ b, measure b = n := ⟨measure b₀,b₀,rfl⟩
  obtain ⟨b,hb⟩ := Nat.find_spec existence
  refine ⟨b,Fintype.linearIndependent_iff.mpr (fun c hc i => ?_)⟩
  by_contra hi
  let S := (Finset.univ : Finset (Fin q)).filter (fun j => c j ≠ 0)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun k => normInfinityHeight D w (φ (b k))) hS
  obtain ⟨b',hdrop,hother⟩ := normInfinity_reducing_relation D w φ hφ hscalar b c hc j
    (Finset.mem_filter.mp hj).2 (fun k hk => hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  have lower : Nat.find existence ≤ measure b' := Nat.find_min' existence ⟨b',rfl⟩
  have upper : measure b' < measure b := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases h : k = j
      · subst k
        exact Int.toNat_le_toNat (sub_le_sub_right hdrop.le _)
      · rw [hother k h]
    · refine ⟨j,Finset.mem_univ _,?_⟩
      have hh₀ := hfloor _ (b'.ne_zero j)
      have hh := hfloor _ (b.ne_zero j)
      omega
  omega


private theorem normInfinity_scale_coeff (x : L) (p : K[X]) (k : ℕ) (hk : p.natDegree ≤ k)
    (j : Fin q) :
    normInfinityScaled D w (coverPolynomial F q p * x) ((k : ℤ)+normInfinityHeight D w x) j =
      infinityPS (boundedInfinityReflect k p) * normInfinityScaled D w x (normInfinityHeight D w x) j := by
  unfold normInfinityScaled
  rw [map_mul]
  have h : coverInfinityMap D j (coverPolynomial F q p) = infinityPolynomialMap p := by
    exact (coverInfinityMap_of D j (algebraMap K[X] (RatFunc K) p)).trans
      (infinityRatFuncMap_ofPolynomial p)
  rw [h,add_assoc,← infinityMonomial_mul]
  calc
    _ = (infinityMonomial (k : ℤ) * infinityPolynomialMap p) *
        (infinityMonomial (normInfinityHeight D w x+w j) * coverInfinityMap D j x) := by ring
    _ = _ := by rw [boundedInfinityReflect_map k p hk]

/-- Predictable degree for the actual Laurent height. The maximum is
taken over the nonzero multipliers only; tied degrees cannot cancel
because the normalized leading vectors are independent. -/
theorem normInfinity_predictable (cols : Fin q → L)
    (hli : LinearIndependent K (fun i => normInfinityLead D w (cols i)))
    (u : Fin q → K[X]) (hu : u ≠ 0) :
    ∃ j, u j ≠ 0 ∧ normInfinityHeight D w (hermiteEval (infinityCoverX F q) cols u) =
      (u j).natDegree + normInfinityHeight D w (cols j) ∧
      ∀ i, u i ≠ 0 → (u i).natDegree + normInfinityHeight D w (cols i) ≤
        (u j).natDegree + normInfinityHeight D w (cols j) := by
  classical
  let S := (Finset.univ : Finset (Fin q)).filter (fun i => u i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hn
    apply hu
    funext i
    by_contra hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let h (i : Fin q) := normInfinityHeight D w (cols i)
  let H (i : Fin q) : ℤ := (u i).natDegree + h i
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S H hS
  let m := H j
  let e (i : Fin q) := (m-h i).toNat
  let x := hermiteEval (infinityCoverX F q) cols u
  have he (i : Fin q) (hi : u i ≠ 0) : (u i).natDegree ≤ e i ∧ (e i : ℤ) + h i = m := by
    have hh := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    change (u i).natDegree + h i ≤ m at hh
    have heq : (e i : ℤ) = m - h i := Int.toNat_of_nonneg (by omega)
    omega
  have hscaled (k : Fin q) :
      normInfinityScaled D w x m k = ∑ i : Fin q,
        infinityPS (boundedInfinityReflect (e i) (u i)) * normInfinityScaled D w (cols i) (h i) k := by
    unfold x hermiteEval
    simp only [normInfinity_aeval_cover]
    have HH : normInfinityScaled D w (∑ i, coverPolynomial F q (u i) * cols i) m k =
        ∑ i, normInfinityScaled D w (coverPolynomial F q (u i) * cols i) m k := by
      simp only [normInfinityScaled,map_sum,Finset.mul_sum]
    rw [HH]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u i = 0
    · simp [hi,normInfinityScaled,coverPolynomial,boundedInfinityReflect]
    · rw [← (he i hi).2]
      exact normInfinity_scale_coeff D w (cols i) (u i) (e i) (he i hi).1 k
  have hrow (k : Fin q) : normInfinityScaled D w x m k ∈ branchNormRegular := by
    rw [hscaled]
    exact Subring.sum_mem _ (fun i _ => Subring.mul_mem _ ⟨_,rfl⟩
      (normInfinityScaled_regular D w _ _ le_rfl _))
  have hf (k : Fin q) :
      (normInfinityScaled D w x m k).coeff 0 =
        ∑ i, (u i).coeff (e i) * normInfinityLead D w (cols i) k := by
    rw [hscaled,HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨A,hA⟩ := normInfinityScaled_regular D w (cols i) (h i) le_rfl k
    rw [← hA,← map_mul]
    change (infinityPS (boundedInfinityReflect (e i) (u i) * A)).coeff ((0 : ℕ) : ℤ) =
      (u i).coeff (e i) * normInfinityLead D w (cols i) k
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      boundedInfinityReflect_const]
    unfold normInfinityLead
    change _ = _ * (normInfinityScaled D w (cols i) (h i) k).coeff ((0 : ℕ) : ℤ)
    rw [← hA,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hlead : ∃ k, (normInfinityScaled D w x m k).coeff 0 ≠ 0 := by
    by_contra hz
    push Not at hz
    have Hz : ∑ i, (u i).coeff (e i) • normInfinityLead D w (cols i) = 0 := by
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,← hf k,hz k]
    have Hj := Fintype.linearIndependent_iff.mp hli _ Hz j
    have hj0 := (Finset.mem_filter.mp hj).2
    have hdeg : e j = (u j).natDegree := by have := (he j hj0).2; dsimp [m,H] at this; omega
    rw [hdeg,← leadingCoeff] at Hj
    exact hj0 (leadingCoeff_eq_zero.mp Hj)
  obtain ⟨k,hk⟩ := hlead
  have hx : x ≠ 0 := fun hzero => hk (by simp [normInfinityScaled,hzero])
  have hsame : normInfinityHeight D w x = m := by
    apply le_antisymm
    · apply (normInfinityHeight_le D w _ _).mpr
      intro r
      have hh := (branchNormRegular_iff _).mp (hrow r)
      rw [normInfinityScaled_order D w hx] at hh
      linarith
    · have hh := HahnSeries.order_le_of_coeff_ne_zero hk
      rw [normInfinityScaled_order D w hx] at hh
      have hkm : m ≤ -coverInfinityOrder D k x - w k := by linarith
      exact hkm.trans (Finset.le_sup' (fun r => -coverInfinityOrder D r x - w r) (Finset.mem_univ k))
  exact ⟨j,(Finset.mem_filter.mp hj).2,hsame,fun i hi =>
    hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩



/-- The true signed height inequality is tested using only the actual
finite numerator jet path, with the correct signed cutoff at each sheet. -/
theorem normInfinity_height_iff_jets (hq : (q : K) ≠ 0) (x : L) (hx : x ≠ 0)
    (c : K[X]) (hc : c ≠ 0) (v : Fin q → K[X])
    (hrep : coverPolynomial F q c * x = coverNumerator F q v) (m : ℤ) :
    normInfinityHeight D w x ≤ m ↔
      ∀ j k, k < numeratorJetLength (-(m+w j)) (infinityHeight d v) c.natDegree →
        kummerNumeratorRow D v j k = 0 := by
  rw [normInfinityHeight_le]
  exact forall_congr' fun j =>
    (show -coverInfinityOrder D j x - w j ≤ m ↔ -(m+w j) ≤ coverInfinityOrder D j x by omega).trans
      (kummerNumeratorRows_vanish_iff_order D hq x hx c hc v hrep j _).symm

/-- At or above the true height, the literal leading row is one
computed numerator jet divided by the nonzero denominator leading
coefficient. The negative index case is genuinely zero. -/
theorem normInfinity_scaledCoeff_jet (hq : (q : K) ≠ 0) (x : L)
    (c : K[X]) (hc : c ≠ 0) (v : Fin q → K[X])
    (hrep : coverPolynomial F q c * x = coverNumerator F q v) (m : ℤ)
    (hm : normInfinityHeight D w x ≤ m) (j : Fin q) :
    let k := (infinityHeight d v : ℤ) - c.natDegree - m - w j
    (normInfinityScaled D w x m j).coeff 0 =
      if k < 0 then 0 else kummerNumeratorRow D v j k.toNat / c.leadingCoeff := by
  dsimp only
  let k := (infinityHeight d v : ℤ) - c.natDegree - m - w j
  let A := poleClearedNumerator d v (infinitySheet D.S D.alpha j)
  let J := normInfinityScaled D w x m j
  obtain ⟨U,hU⟩ := normInfinityScaled_regular D w x m hm j
  have H := coverInfinityMap_poleCleared D j v
  rw [← hrep,map_mul,coverPolynomial,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial,
    infinityPolynomialMap_reverse] at H
  have H' : (infinityMonomial k : LaurentSeries K) * (J * infinityPS (c.reverse : PowerSeries K)) =
      infinityPS A := by
    change _ = _ at H
    change infinityMonomial k * ((infinityMonomial (m+w j) * coverInfinityMap D j x) *
      infinityPS (c.reverse : PowerSeries K)) = infinityPS A
    calc
      _ = infinityMonomial (k+(m+w j)) * (infinityPS (c.reverse : PowerSeries K) * coverInfinityMap D j x) := by
        rw [← infinityMonomial_mul k (m+w j)]
        ring
      _ = _ := by
        have hE : k+(m+w j) = (infinityHeight d v : ℤ) - c.natDegree := by dsimp [k]; ring
        rw [hE,sub_eq_add_neg,← infinityMonomial_mul (infinityHeight d v : ℤ) (-(c.natDegree : ℤ)),
          mul_assoc,← mul_assoc (infinityMonomial (-(c.natDegree : ℤ)))]
        exact H
  have HC := congrArg (fun z : LaurentSeries K => z.coeff k) H'
  rw [HahnSeries.coeff_single_mul,sub_self,one_mul] at HC
  have HL : (J * infinityPS (c.reverse : PowerSeries K)).coeff 0 = J.coeff 0 * c.leadingCoeff := by
    have hu : infinityPS U = J := hU
    rw [← hu,← map_mul]
    change (infinityPS (U * (c.reverse : PowerSeries K))).coeff ((0 : ℕ) : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      Polynomial.constantCoeff_coe,coeff_zero_reverse]
    change _ * _ = (infinityPS U).coeff ((0 : ℕ) : ℤ) * _
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [HL] at HC
  change J.coeff 0 = if k < 0 then 0 else kummerNumeratorRow D v j k.toNat / c.leadingCoeff
  by_cases hk : k < 0
  · rw [ite_eq_left hk]
    have HZ : (infinityPS A).coeff k = 0 := by
      by_cases hA : A = 0
      · simp [hA]
      · apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [laurent_order_of_powerSeries A hA]
        exact hk.trans_le (by positivity)
    exact (mul_eq_zero.mp (HC.trans HZ)).resolve_right (leadingCoeff_ne_zero.mpr hc)
  · rw [ite_eq_right hk]
    apply (eq_div_iff (leadingCoeff_ne_zero.mpr hc)).mpr
    rw [HC,kummerNumeratorRow_eq_coeff D hq]
    change (infinityPS A).coeff k = PowerSeries.coeff k.toNat A
    have Hk := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) A k.toNat
    simpa only [Int.toNat_of_nonneg (le_of_not_gt hk)] using Hk


end Reduce

section Actual

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "deg" => splitCoverDivisorDegree
variable (D : SplitKummerInfinityData F (n+1) d)

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

/-- The actual public coefficient divisor before discarding infinity:
the branch correction is finite, and the same prefix sets the
infinity shifts. -/
def normInfinityCoeffDivisor (E : V) (hs : F.Separable) (b : Fin (n+1)) : V :=
  postNormPrefix D E b.val + n • actualBranchDivisor (q := (n+1)) D.monic hs

omit [FiniteDimensional (RatFunc K) L] in
/-- The exact finite lower bounds are minus the affine restriction
of this very coefficient divisor, not independent input exponents. -/
theorem normInfinityCoeffDivisor_finite (E : V) (hs : F.Separable) (b : Fin (n+1)) (p : P) :
    normFiniteRequirement D E hs b.val p = -normInfinityCoeffDivisor D E hs b (.inl p) :=
  rfl

omit [FiniteDimensional (RatFunc K) L] in
/-- Nothing is contributed at infinity by the actual reduced branch
divisor. The shifts thus use exactly the signed deck prefix. -/
theorem normInfinityCoeffDivisor_infinity (E : V) (hs : F.Separable) (b j : Fin (n+1)) :
    normInfinityCoeffDivisor D E hs b (.inr j) = postNormPrefix D E b.val (.inr j) := by
  have H : actualBranchDivisor (q := (n+1)) D.monic hs (.inr j) = 0 := by
    classical
    simp [actualBranchDivisor,_root_.sum_apply]
  simp [normInfinityCoeffDivisor,H]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem normInfinity_scalar_cover (p : K[X]) (x : L) :
    p • x = coverPolynomial F (n+1) p * x := by
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  rfl

/-- The genuine fraction inclusion of the corrected affine ideal;
its scalar denominator is the same explicit polynomial as in
the checked finite membership and meet construction. -/
def normInfinityFractionLinear (D₀ : P →₀ ℤ) :
    ↥(affineIdealModule (correctedAffineIdeal D₀)) →ₗ[K[X]] L :=
  (algebraMap K[X] L (affineNegativeDenominator D₀))⁻¹ •
    ((IsScalarTower.toAlgHom K[X] B L).toLinearMap.comp (affineIdealModule (correctedAffineIdeal D₀)).subtype)

theorem normInfinityFractionLinear_apply (D₀ : P →₀ ℤ)
    (x : ↥(affineIdealModule (correctedAffineIdeal D₀))) :
    normInfinityFractionLinear D₀ x =
      algebraMap B L x.val / algebraMap K[X] L (affineNegativeDenominator D₀) := by
  simp only [normInfinityFractionLinear,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    Submodule.subtype_apply,IsScalarTower.coe_toAlgHom',smul_eq_mul,div_eq_mul_inv]
  ring

private theorem normInfinityFraction_injective (D₀ : P →₀ ℤ) :
    Function.Injective (normInfinityFractionLinear D₀) := by
  intro x y h
  rw [normInfinityFractionLinear_apply,normInfinityFractionLinear_apply] at h
  have hc : algebraMap K[X] L (affineNegativeDenominator D₀) ≠ 0 := affineClearingValue_ne_zero D₀
  apply Subtype.ext
  exact (IsIntegralClosure.algebraMap_injective B K[X] L)
    (div_left_inj₀ hc |>.mp h)

private theorem normInfinityCoeff_height_floor (A : V) (x : Lˣ)
    (hx : ∀ p : P, -A (.inl p) ≤ ord (x : L) p) :
    -(deg A).natAbs ≤ normInfinityHeight D (fun j => A (.inr j)) (x : L) := by
  let m := normInfinityHeight D (fun j => A (.inr j)) (x : L)
  let W := coverPrincipalFinsupp D x + A + infinityDivisorOfSheets (fun _ : Fin (n+1) => m)
  have he : 0 ≤ W := by
    intro p
    cases p with
    | inl p =>
      change 0 ≤ W (.inl p)
      simp only [W,add_apply,infinityDivisorOfSheets_affine,add_zero]
      change 0 ≤ ord (x : L) p + A (.inl p)
      have := hx p
      linarith
    | inr j =>
      change 0 ≤ W (.inr j)
      simp only [W,add_apply,infinityDivisorOfSheets_infinity]
      change 0 ≤ coverInfinityOrder D j (x : L) + A (.inr j) + m
      have := (normInfinityHeight_le D (fun j => A (.inr j)) (x : L) m).mp le_rfl j
      linarith
  have hdeg : 0 ≤ deg W := by
    change 0 ≤ W.sum (fun p c => coverPlaceDegree p * c)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (he p)
  rw [show W = _ from rfl,map_add,map_add,splitCoverDegree_principal,zero_add,
    infinityDivisorOfSheets_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hdeg
  change -((deg A).natAbs : ℤ) ≤ m
  have Habs : deg A ≤ (deg A).natAbs := Int.le_natAbs
  by_contra! h
  have hm : m < 0 := h.trans_le (by omega)
  have H := mul_le_mul_of_nonpos_right
    (show (1 : ℤ) ≤ ((n+1 : ℕ) : ℤ) by exact_mod_cast Nat.succ_pos n) hm.le
  rw [one_mul] at H
  linarith

/-- There is a genuine polynomial basis of the actual finite norm
coefficient lattice whose true normalized infinity leading vectors
are independent. Both the finite membership and signed infinity
shifts are on the same returned fractional columns. -/
theorem normInfinityCoeff_exists_reduced (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (k : Fin (n+1)) :
    let A := normInfinityCoeffDivisor D E hs k
    let req := normFiniteRequirement D E hs k.val
    ∃ b : Module.Basis (Fin (n+1)) K[X] ↥(affineIdealModule (correctedAffineIdeal req)),
      LinearIndependent K (fun i =>
        normInfinityLead D (fun j => A (.inr j)) (affineIdealFractionBasis b (affineNegativeDenominator req) i)) := by
  let A := normInfinityCoeffDivisor D E hs k
  let req := normFiniteRequirement D E hs k.val
  let b₀ := affineIdealBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (correctedAffineIdeal req) (effectiveAffineIdeal_ne_bot _)
  let φ := normInfinityFractionLinear req
  obtain ⟨b,hb⟩ := normInfinity_exists_reduced D (fun j => A (.inr j)) φ
    (normInfinityFraction_injective req) normInfinity_scalar_cover b₀ (-(deg A).natAbs) (by
      intro x hx
      have hφ : φ x ≠ 0 := fun h => hx ((normInfinityFraction_injective req) (h.trans (map_zero φ).symm))
      have hc : φ x = 0 ∨ ∀ p : P, req p ≤ ord (φ x) p :=
        (correctedAffineIdeal_fraction_iff req (φ x)).mpr
          ⟨x.val,x.property,normInfinityFractionLinear_apply req x⟩
      exact normInfinityCoeff_height_floor D A (Units.mk0 (φ x) hφ) (hc.resolve_left hφ))
  refine ⟨b,?_⟩
  have H (i : Fin (n+1)) : φ (b i) = affineIdealFractionBasis b (affineNegativeDenominator req) i :=
    normInfinityFractionLinear_apply req (b i)
  simpa only [H] using hb

end Actual
end
end PrimeFieldFactorization.RiemannRoch
