module

public import FactorizationAlgebra.RetainedMarkedNormGluing

/-! The local ramified norm order is the least weighted power-basis
coordinate order. In the actual multiplication determinant, every
permutation's row/column index weights cancel. The unique minimizing
nonzero determinant term is the cyclic shift by the least coordinate,
so there is no cancellation or assertion of a local valuation ring
without proof. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]

private theorem branchNorm_prod_order {I : Type} (s : Finset I) (f : I → LaurentSeries K)
    (h : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      HahnSeries.order_mul (h i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

private theorem branchNorm_sum_gt {I : Type} (s : Finset I) (f : I → LaurentSeries K) (m : ℤ)
    (h : ∀ i ∈ s, (m : WithTop ℤ) < (f i).orderTop) :
    (m : WithTop ℤ) < (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).trans_le
        HahnSeries.min_orderTop_le_orderTop_add

private theorem branchNorm_unique_sum {I : Type} [Fintype I] (f : I → LaurentSeries K)
    (j : I) (hj : f j ≠ 0) (h : ∀ i, i ≠ j → ((f j).order : WithTop ℤ) < (f i).orderTop) :
    (∑ i, f i).order = (f j).order := by
  classical
  let s := (Finset.univ : Finset I).erase j
  have H := branchNorm_sum_gt s f (f j).order (fun i hi => h i (Finset.mem_erase.mp hi).1)
  have he : (∑ i, f i).orderTop = (f j).orderTop := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_comm]
    apply HahnSeries.orderTop_add_eq_left
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hj]
  have hn : (∑ i, f i) ≠ 0 := by
    intro hz
    rw [hz,HahnSeries.orderTop_zero] at he
    exact hj (HahnSeries.orderTop_eq_top.mp he.symm)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hn,← HahnSeries.order_eq_orderTop_of_ne_zero hj,WithTop.coe_eq_coe] at he
  exact he

section Local

variable (F : K[X]) (q : ℕ) [NeZero q] (t : K)
variable [Fact (Irreducible (branchLocalEquation F q t))]

local notation "Bₜ" => LaurentSeries K
local notation "Lₜ" => BranchLocalField F q t
local notation "Yₜ" => AdjoinRoot.root (branchLocalEquation F q t)
local notation "κₜ" => algebraMap Bₜ Lₜ
local notation "fₜ" => branchRatFuncMap t (coverRadicand F)
local notation "pb" => branchLocalPowerBasis F q t
local notation "cv" => Module.Basis.repr (branchLocalPowerBasis F q t)

local instance : FiniteDimensional Bₜ Lₜ := Module.Finite.of_basis (pb)

private theorem branchNorm_powerMul (i j : Fin q) :
    (pb) i * (pb) j =
      (if q ≤ i.val+j.val then fₜ else 1) • (pb) (i+j) := by
  rw [branchLocalPowerBasis_apply,branchLocalPowerBasis_apply,branchLocalPowerBasis_apply,← pow_add]
  by_cases h : q ≤ i.val+j.val
  · rw [ite_eq_left h,Algebra.smul_def,← branchLocal_root_pow,← pow_add,Fin.val_add_eq_ite,ite_eq_left h]
    rw [Nat.add_sub_of_le h]
  · rw [ite_eq_right h,one_smul,Fin.val_add_eq_ite,ite_eq_right h]

/-- The actual local multiplication matrix, with one cyclic wrap. -/
theorem branchNorm_mulMatrix (x : Lₜ) (i j : Fin q) :
    Algebra.leftMulMatrix (pb) x i j =
      cv x (i-j) * (if j ≤ i then 1 else fₜ) := by
  classical
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have he : x * (pb) j =
      ∑ b : Fin q, (cv x b * (if q ≤ b.val+j.val then fₜ else 1)) • (pb) (b+j) := by
    conv_lhs => rw [← (pb).sum_repr x]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [smul_mul_assoc,branchNorm_powerMul,smul_smul]
  rw [he,map_sum,sum_apply]
  have hwrap : q ≤ (i-j).val+j.val ↔ ¬j ≤ i := by
    by_cases h : j ≤ i
    · simp [h,Fin.sub_val_of_le h,Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp h),
        not_le_of_gt i.isLt]
    · have hval := Fin.intCast_val_sub_eq_sub_add_ite i j
      rw [ite_eq_right h] at hval
      omega
  calc
    _ = ∑ b : Fin q, if b+j = i then cv x b * (if q ≤ b.val+j.val then fₜ else 1) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,
        mul_one,mul_zero]
      by_cases h : b+j = i
      · simp [h]
      · simp [h,Ne.symm h]
    _ = _ := by
      rw [Finset.sum_eq_single (i-j)]
      · rw [sub_add_cancel,ite_eq_left rfl]
        by_cases h : j ≤ i
        · rw [ite_eq_right (fun hh => (hwrap.mp hh) h),ite_eq_left h]
        · rw [ite_eq_left (hwrap.mpr h),ite_eq_right h]
      · intro b _ hb
        rw [ite_eq_right]
        intro h
        exact hb ((eq_sub_iff_add_eq).mpr h)
      · simp

/-- Weight of a nonzero coordinate in the actual Kummer monomial
basis. The caller treats vanishing coordinates separately. -/
def branchNorm_weight (x : Lₜ) (i : Fin q) : ℤ :=
  (q : ℤ) * (cv x i).order + i.val

private theorem branchNorm_weight_injective (x : Lₜ) : Function.Injective (branchNorm_weight F q t x) := by
  intro i j h
  unfold branchNorm_weight at h
  have hh : (q : ℤ) * ((cv x i).order - (cv x j).order) = (j.val : ℤ) - i.val := by linarith
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hi : (i.val : ℤ) < q := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < q := by exact_mod_cast j.isLt
  have hi0 : 0 ≤ (i.val : ℤ) := by positivity
  have hj0 : 0 ≤ (j.val : ℤ) := by positivity
  have H : (cv x i).order - (cv x j).order = 0 := by
    rcases lt_trichotomy ((cv x i).order - (cv x j).order) 0 with hn | hz | hp
    · exfalso
      have hh' := mul_le_mul_of_nonneg_left (show (cv x i).order - (cv x j).order ≤ -1 by omega) hq.le
      linarith
    · exact hz
    · exfalso
      have hh' := mul_le_mul_of_nonneg_left (show 1 ≤ (cv x i).order - (cv x j).order by omega) hq.le
      linarith
  rw [H,mul_zero] at hh
  exact Fin.ext (by omega)

private theorem branchNorm_entry_weight (x : Lₜ) (i j : Fin q)
    (hord : (fₜ).order = 1) (hf : fₜ ≠ 0) (ha : cv x (i-j) ≠ 0) :
    (q : ℤ) * (Algebra.leftMulMatrix (pb) x i j).order + (i.val : ℤ) - j.val =
      branchNorm_weight F q t x (i-j) := by
  rw [branchNorm_mulMatrix,branchNorm_weight]
  have hv := Fin.intCast_val_sub_eq_sub_add_ite i j
  by_cases h : j ≤ i
  · rw [ite_eq_left h,mul_one]
    rw [ite_eq_left h,Nat.cast_zero,add_zero] at hv
    rw [hv]
    ring
  · rw [ite_eq_right h,HahnSeries.order_mul ha hf,hord]
    rw [ite_eq_right h] at hv
    rw [hv]
    ring

private theorem branchNorm_entry_ne_zero (x : Lₜ) (i j : Fin q) (hf : fₜ ≠ 0) :
    Algebra.leftMulMatrix (pb) x i j ≠ 0 ↔ cv x (i-j) ≠ 0 := by
  rw [branchNorm_mulMatrix,mul_ne_zero_iff]
  by_cases h : j ≤ i
  · simp [h]
  · rw [ite_eq_right h,and_iff_left hf]

/-- The normalized Laurent order of the actual local norm is the
unique minimum of q·ord(a_i)+i over nonzero power-basis coordinates. -/
theorem branchNorm_order_min (hs : F.Separable) (ht : F.IsRoot t)
    (x : Lₜ) (hx : x ≠ 0) :
    ∃ k : Fin q, cv x k ≠ 0 ∧
      (Algebra.norm Bₜ x).order = branchNorm_weight F q t x k ∧
      ∀ i : Fin q, cv x i ≠ 0 → branchNorm_weight F q t x k ≤ branchNorm_weight F q t x i := by
  classical
  let weights := branchNorm_weight F q t x
  let a := fun i : Fin q => cv x i
  let M := Algebra.leftMulMatrix (pb) x
  let S := (Finset.univ : Finset (Fin q)).filter (fun i => a i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hn
    have hz : (pb).repr x = 0 := by
      apply Finsupp.ext
      intro i
      change a i = 0
      by_contra hh
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
    exact hx ((pb).repr.injective (hz.trans (map_zero _).symm))
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S weights hS
  have hk0 := (Finset.mem_filter.mp hk).2
  have hord : (fₜ).order = 1 := branchRadicand_order F t hs ht
  have hf : fₜ ≠ 0 := fun h => by rw [h,HahnSeries.order_zero] at hord; exact zero_ne_one hord
  let ρ := Equiv.addRight k
  let term (π : Equiv.Perm (Fin q)) : Bₜ := (∏ j, M (π j) j)
  let signed (π : Equiv.Perm (Fin q)) : Bₜ := Equiv.Perm.sign π • term π
  have hρ (j : Fin q) : ρ j - j = k := by
    change j+k-j = k
    rw [add_comm,add_sub_cancel_right]
  have sign_eq (π : Equiv.Perm (Fin q)) :
      signed π = term π ∨ signed π = -(term π) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · left; simp [signed,h]
    · right; simp [signed,h,Units.smul_def]
  have sign_ne (π : Equiv.Perm (Fin q)) : signed π ≠ 0 ↔ term π ≠ 0 := by
    rcases sign_eq π with h | h
    · rw [h]
    · rw [h]; simp
  have sign_order (π : Equiv.Perm (Fin q)) : (signed π).order = (term π).order := by
    rcases sign_eq π with h | h
    · rw [h]
    · rw [h]; simp
  have hn (π : Equiv.Perm (Fin q)) (hp : term π ≠ 0) :
      (q : ℤ) * (term π).order = ∑ j : Fin q, weights (π j-j) := by
    have H (j : Fin q) : M (π j) j ≠ 0 := (Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ _)
    change (q : ℤ) * (∏ j, M (π j) j).order = _
    rw [branchNorm_prod_order _ _ (fun j _ => H j),Finset.mul_sum]
    have he (j : Fin q) : (q : ℤ) * (M (π j) j).order =
        weights (π j-j) - ((π j).val : ℤ) + (j.val : ℤ) := by
      have HP := branchNorm_entry_weight F q t x (π j) j hord hf
        ((branchNorm_entry_ne_zero F q t x (π j) j hf).mp (H j))
      change _ + ((π j).val : ℤ) - (j.val : ℤ) = weights (π j-j) at HP
      linarith
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp π (fun j : Fin q => (j.val : ℤ))]
    ring
  have hr0 : term ρ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (branchNorm_entry_ne_zero F q t x (ρ j) j hf).mpr ((hρ j).symm ▸ hk0)
  have hr : (term ρ).order = weights k := by
    have H := hn ρ hr0
    simp_rw [hρ] at H
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne q) H
  have hbes (π : Equiv.Perm (Fin q)) (hπ : π ≠ ρ) (htπ : term π ≠ 0) :
      weights k < (term π).order := by
    have hpoint (j : Fin q) : weights k ≤ weights (π j - j) := by
      apply hmin
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (branchNorm_entry_ne_zero F q t x (π j) j hf).mp
          ((Finset.prod_ne_zero_iff.mp htπ) j (Finset.mem_univ _))⟩
    have hdiff : ∃ j : Fin q, π j - j ≠ k := by
      by_contra hn
      push Not at hn
      apply hπ
      apply Equiv.ext
      intro j
      exact (sub_add_cancel (π j) j).symm.trans ((congrArg (fun z : Fin q => z + j)
        ((hn j).trans (hρ j).symm)).trans (sub_add_cancel (ρ j) j))
    obtain ⟨j,hj⟩ := hdiff
    have HH : (∑ _ : Fin q, weights k) < ∑ j : Fin q, weights (π j-j) :=
      Finset.sum_lt_sum (fun i _ => hpoint i) ⟨j,Finset.mem_univ _,
        lt_of_le_of_ne (hpoint j) (fun h => hj ((branchNorm_weight_injective F q t x h).symm))⟩
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hn π htπ] at HH
    exact lt_of_mul_lt_mul_left HH (by positivity)
  have hdet : (∑ π, signed π).order = weights k := by
    rw [branchNorm_unique_sum signed ρ ((sign_ne ρ).mpr hr0) ?_,sign_order,hr]
    intro π hπ
    by_cases hp : term π = 0
    · have hp' : signed π = 0 := not_ne_iff.mp (mt (sign_ne π).mp (not_not_intro hp))
      rw [sign_order,hr,hp',HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top _
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((sign_ne π).mpr hp),WithTop.coe_lt_coe]
      rw [sign_order,sign_order,hr]
      exact hbes π hπ hp
  refine ⟨k,hk0,?_,fun i hi => hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  rw [Algebra.norm_eq_matrix_det (pb),Matrix.det_apply]
  exact hdet


/-- The downstairs regular Laurent coefficients, represented by
the actual power-series subring. -/
def branchNormRegular : Subring (LaurentSeries K) :=
  (infinityPS (K := K)).range

theorem branchNormRegular_iff (z : LaurentSeries K) :
    z ∈ branchNormRegular ↔ 0 ≤ z.order := by
  constructor
  · rintro ⟨A,rfl⟩
    by_cases hA : A = 0
    · simp [hA]
    · rw [laurent_order_of_powerSeries A hA]
      positivity
  · intro h
    change ∃ A : PowerSeries K, infinityPS A = z
    apply (LaurentSeries.val_le_one_iff_eq_coe K z).mp
    rw [← WithZero.exp_zero,show (0 : ℤ) = -0 by simp,LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    exact fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le h)

/-- The exact order-zero lattice is the literal Laurent-regular
power basis, with no supplied regular-coordinate hypothesis. -/
theorem branchNorm_order_nonneg_iff (hs : F.Separable) (ht : F.IsRoot t) (x : Lₜ) :
    0 ≤ (Algebra.norm Bₜ x).order ↔ ∀ i, cv x i ∈ branchNormRegular := by
  by_cases hx : x = 0
  · simp [hx,branchNormRegular]
  obtain ⟨j,hj,hord,hmin⟩ := branchNorm_order_min F q t hs ht x hx
  simp_rw [branchNormRegular_iff, hord]
  constructor
  · intro h i
    by_cases hi : cv x i = 0
    · rw [hi,HahnSeries.order_zero]
    · by_contra! hneg
      have hh := h.trans (hmin i hi)
      have hh' := mul_le_mul_of_nonneg_left (show (cv x i).order ≤ -1 by omega)
        (show 0 ≤ (q : ℤ) by positivity)
      have hil : (i.val : ℤ) < q := by exact_mod_cast i.isLt
      unfold branchNorm_weight at hh
      linarith
  · intro h
    exact add_nonneg (mul_nonneg (by positivity) (h j)) (by positivity)

/-- At the public over-lattice cutoff -(q-1), every coefficient
in the basis 1,Y⁻¹,…,Y⁻(q-1) is Laurent-regular. -/
theorem branchNorm_central_regular (hs : F.Separable) (ht : F.IsRoot t) (x : Lₜ)
    (hx : 1 - (q : ℤ) ≤ (Algebra.norm Bₜ x).order) (s : Fin q) :
    branchCentralCoeff F q t s x ∈ branchNormRegular := by
  by_cases hz : x = 0
  · simp [hz,branchNormRegular]
  obtain ⟨j,_,hord,hmin⟩ := branchNorm_order_min F q t hs ht x hz
  have H (i : Fin q) (hi : cv x i ≠ 0) : 1 - (q : ℤ) ≤ branchNorm_weight F q t x i :=
    (hord ▸ hx).trans (hmin i hi)
  have ho : (fₜ).order = 1 := branchRadicand_order F t hs ht
  have hf : fₜ ≠ 0 := fun h => by rw [h,HahnSeries.order_zero] at ho; exact zero_ne_one ho
  rw [branchNormRegular_iff]
  unfold branchCentralCoeff
  by_cases h : s = 0
  · rw [ite_eq_left h]
    change 0 ≤ (cv x 0).order
    by_cases h0 : cv x 0 = 0
    · rw [h0,HahnSeries.order_zero]
    · by_contra! hn
      have HH := H 0 h0
      have hh := mul_le_mul_of_nonneg_left (show (cv x 0).order ≤ -1 by omega)
        (show 0 ≤ (q : ℤ) by positivity)
      unfold branchNorm_weight at HH
      simp only [Fin.val_zero,Nat.cast_zero,add_zero] at HH
      linarith
  · rw [ite_eq_right h]
    change 0 ≤ (fₜ * cv x (-s)).order
    by_cases h0 : cv x (-s) = 0
    · rw [h0,mul_zero,HahnSeries.order_zero]
    · rw [HahnSeries.order_mul hf h0,ho]
      by_contra! hn
      have HH := H (-s) h0
      have hh := mul_le_mul_of_nonneg_left (show (cv x (-s)).order ≤ -2 by omega)
        (show 0 ≤ (q : ℤ) by positivity)
      have Hil : ((-s).val : ℤ) < q := by exact_mod_cast (-s).isLt
      unfold branchNorm_weight at HH
      linarith



private theorem branchNorm_regularEnd (hs : F.Separable) (ht : F.IsRoot t)
    (A : Module.End Bₜ Lₜ)
    (hA : ∀ i j, cv (A ((pb) j)) i ∈ branchNormRegular)
    (x : Lₜ) (hx : 0 ≤ (Algebra.norm Bₜ x).order) :
    0 ≤ (Algebra.norm Bₜ (A x)).order := by
  apply (branchNorm_order_nonneg_iff F q t hs ht _).mpr
  intro i
  have hh := (branchNorm_order_nonneg_iff F q t hs ht _).mp hx
  have H := congrArg (fun z : Lₜ => cv (A z) i) ((pb).sum_repr x)
  rw [← H,map_sum,map_sum,sum_apply]
  apply Subring.sum_mem
  intro j _
  rw [map_smul,map_smul,smul_apply,smul_eq_mul]
  exact Subring.mul_mem _ (hh j) (hA i j)

variable (ζ : K) (hz : ζ^q = 1)
local notation "τ" => branchLocalDeck F q t ζ hz

private theorem branchNorm_deck_root (b : ℕ) :
    (τ^b) Yₜ = (κₜ (infinityConst ζ))^b * Yₜ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,AlgEquiv.commutes,branchLocalDeck_y,pow_succ]
    ring

private theorem branchNorm_power_sub (hf : fₜ ≠ 0) (s j : Fin q) :
    Yₜ^j.val / Yₜ^s.val =
      if s.val ≤ j.val then Yₜ^(n2MonomialRow s j).val
      else Yₜ^(n2MonomialRow s j).val / κₜ fₜ := by
  have hY : Yₜ ≠ 0 := by
    intro hy
    have H := branchLocal_root_pow F q t
    rw [hy,zero_pow (NeZero.ne q)] at H
    exact (map_ne_zero κₜ).mpr hf H.symm
  by_cases hh : s.val ≤ j.val
  · rw [ite_eq_left hh,n2MonomialRow,dite_eq_left hh]
    apply (div_eq_iff (pow_ne_zero _ hY)).2
    rw [← pow_add]
    congr 1
    change j.val = j.val-s.val+s.val
    omega
  · rw [ite_eq_right hh,n2MonomialRow,dite_eq_right hh]
    apply (div_eq_div_iff (pow_ne_zero _ hY) ((map_ne_zero κₜ).mpr hf)).2
    rw [← branchLocal_root_pow F q t,← pow_add,← pow_add]
    congr 1
    change j.val+q = q+j.val-s.val+s.val
    have := s.isLt
    omega

/-- Literal normalized weight on the column Y^j, before the
single wrapping denominator is removed. -/
def branchNorm_weightColumn (r : Lₜ) (c : Fin q → CoverFunctionField F q) (s j : Fin q) : Bₜ :=
  ∑ b : Fin q, infinityConst (ζ^(j.val*b.val)) * branchNormalizedCoeff F q t ζ hz r c s b

private theorem branchNorm_action_repr (hf : fₜ ≠ 0) (r : Lₜ)
    (c : Fin q → CoverFunctionField F q) (j : Fin q) :
    (∑ b : Fin q, (branchCoverMap F q t (c b) * n4Twist τ r b.val) * (τ^b.val) ((pb) j)) =
      ∑ s : Fin q, (if s.val ≤ j.val then branchNorm_weightColumn F q t ζ hz r c s j
        else branchNorm_weightColumn F q t ζ hz r c s j / fₜ) • (pb) (n2MonomialRow s j) := by
  rw [branchNormalizedCoeff_action F q t ζ hz hf]
  apply Finset.sum_congr rfl
  intro s _
  have HE :
      (∑ b : Fin q, κₜ (branchNormalizedCoeff F q t ζ hz r c s b) / Yₜ^s.val *
            (τ^b.val) ((pb) j)) =
        κₜ (branchNorm_weightColumn F q t ζ hz r c s j) * (Yₜ^j.val / Yₜ^s.val) := by
    rw [branchNorm_weightColumn,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [branchLocalPowerBasis_apply,map_pow,branchNorm_deck_root F q t ζ hz,mul_pow,← pow_mul,
      map_mul,mul_comm b.val j.val]
    have HH : κₜ (infinityConst (ζ^(j.val*b.val))) =
        (κₜ (infinityConst ζ))^(j.val*b.val) := by rw [map_pow,map_pow]
    rw [HH]
    ring
  rw [HE,branchNorm_power_sub F q t hf]
  by_cases h : s.val ≤ j.val
  · rw [ite_eq_left h,ite_eq_left h,Algebra.smul_def,branchLocalPowerBasis_apply]
  · rw [ite_eq_right h,ite_eq_right h,Algebra.smul_def,branchLocalPowerBasis_apply,map_div₀]
    ring

theorem branchNorm_action_repr_exact (hf : fₜ ≠ 0) (r : Lₜ)
    (c : Fin q → CoverFunctionField F q) (j : Fin q) :
    (∑ b : Fin q, (branchCoverMap F q t (c b) * n4Twist τ r b.val) * (τ^b.val) ((pb) j)) =
      ∑ s : Fin q, (if s.val ≤ j.val then branchNorm_weightColumn F q t ζ hz r c s j
        else branchNorm_weightColumn F q t ζ hz r c s j / fₜ) • (pb) (n2MonomialRow s j) :=
  branchNorm_action_repr F q t ζ hz hf r c j

/-- The selected normalized cyclic action preserves the exact
norm-order lattice if regular unwrapped entries and regular wrap
quotients are verified. No global proof-side frame occurs here. -/
theorem branchNorm_action_stable (hs : F.Separable) (ht : F.IsRoot t) (r : Lₜ)
    (c : Fin q → CoverFunctionField F q)
    (hreg : ∀ s j, branchNorm_weightColumn F q t ζ hz r c s j ∈ branchNormRegular)
    (hwrap : ∀ s j, j.val < s.val →
      branchNorm_weightColumn F q t ζ hz r c s j / fₜ ∈ branchNormRegular)
    (x : Lₜ) (hx : 0 ≤ (Algebra.norm Bₜ x).order) :
    0 ≤ (Algebra.norm Bₜ
      (∑ b : Fin q, (branchCoverMap F q t (c b) * n4Twist τ r b.val) * (τ^b.val) x)).order := by
  classical
  let A : Module.End Bₜ Lₜ := ∑ b : Fin q,
    (branchCoverMap F q t (c b) * n4Twist τ r b.val) • (τ^b.val).toLinearMap
  have H (z : Lₜ) : A z =
      ∑ b : Fin q, (branchCoverMap F q t (c b) * n4Twist τ r b.val) * (τ^b.val) z := by
    simp [A,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hF : fₜ ≠ 0 := by
    intro h
    have hh := branchRadicand_order F t hs ht
    rw [h,HahnSeries.order_zero] at hh
    exact zero_ne_one hh
  rw [← H]
  apply branchNorm_regularEnd F q t hs ht A _ x hx
  intro i j
  rw [H,branchNorm_action_repr F q t ζ hz hF,map_sum,sum_apply]
  apply Subring.sum_mem
  intro s _
  rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply,smul_eq_mul]
  apply Subring.mul_mem
  · by_cases h : s.val ≤ j.val
    · rw [ite_eq_left h]
      exact hreg s j
    · rw [ite_eq_right h]
      exact hwrap s j (Nat.lt_of_not_ge h)
  · split <;> simp [branchNormRegular]


end Local

section Source

variable {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "deck" => coverPrincipalFinsuppDeck D

private theorem branchNorm_mark_one (hs : F.Separable) (t : K) (ht : F.IsRoot t) :
    actualBranchDivisor (q := (n+1)) D.monic hs (.inl (markedAffineCenter hs t ht)) = 1 := by
  classical
  let j : F.roots.toFinset := ⟨t,Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ht)⟩
  unfold actualBranchDivisor
  rw [sum_apply,Finset.sum_eq_single j]
  · simp [j]
  · intro i _ hi
    apply Finsupp.single_eq_of_ne'
    intro he
    have H := congrArg (fun p : P => p.asIdeal.under K[X]) (Sum.inl_injective he)
    rw [markedAffineCenter_under,markedAffineCenter_under] at H
    have hm : (X-C t) ∈ affineBaseIdeal (X-C i.val) := H.symm ▸ Ideal.subset_span (by simp)
    have hz := dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp hm)
    exact hi (Subtype.ext (by
      simpa only [j,Polynomial.IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero] using hz))
  · simp

omit [FiniteDimensional (RatFunc K) L] in
private theorem branchNorm_mark_fixed (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (E : V) :
    deck E (.inl (markedAffineCenter hs t ht)) = E (.inl (markedAffineCenter hs t ht)) := by
  rw [coverPrincipalFinsuppDeck_apply]
  have H : coverPrincipalDeckIndex D (.inl (markedAffineCenter hs t ht)) =
      .inl (markedAffineCenter hs t ht) :=
    congrArg Sum.inl (branchGlobalPlace_deck_fixed F (n+1) t _ ht _ D.zeta D.zeta_pow_eq_one)
  rw [H]

omit [FiniteDimensional (RatFunc K) L] in
private theorem branchNorm_prefix_at (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (E : V) (b : ℕ) :
    postNormPrefix D E b (.inl (markedAffineCenter hs t ht)) =
      (b : ℤ) * E (.inl (markedAffineCenter hs t ht)) := by
  induction b with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,add_apply,branchNorm_mark_fixed D hs t ht,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

/-- At the actual Hensel scale, the column regularity needed by CRT
is a consequence of the genuine finite over-lattice membership.
No auxiliary normalized-column certificate is required. -/
theorem branchNorm_sourceColumn_regular (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : RatFunc K) (hG : Algebra.norm (RatFunc K) (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (t : K) (source : MarkedBranchSource F (n+1) G t)
    (c : Fin (n+1) → L)
    (hc : ∀ b : Fin (n+1), c b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (c b) p)
    (s b : Fin (n+1)) :
    let _ : Fact (Irreducible (branchLocalEquation F (n+1) t)) :=
      ⟨branchLocal_irreducible F hp t hs source.isRoot⟩
    branchNormalizedCoeff F (n+1) t D.zeta D.zeta_pow_eq_one (branchSourceScale hp hs source) c s b ∈
      branchNormRegular := by
  let ht := source.isRoot
  let _ : Fact (Irreducible (branchLocalEquation F (n+1) t)) :=
    ⟨branchLocal_irreducible F hp t hs ht⟩
  let L' := BranchLocalField F (n+1) t
  let _ : FiniteDimensional (LaurentSeries K) L' :=
    Module.Finite.of_basis (branchLocalPowerBasis F (n+1) t)
  let p := markedAffineCenter (q := (n+1)) hs t ht
  let e := branchCoverMap F (n+1) t
  let τ := branchLocalDeck F (n+1) t D.zeta D.zeta_pow_eq_one
  let r := branchSourceScale hp hs source
  let N : L' →* LaurentSeries K := Algebra.norm (LaurentSeries K)
  change branchCentralCoeff F (n+1) t s (e (c b) * n4Twist τ r b.val) ∈ branchNormRegular
  by_cases hb0 : c b = 0
  · rw [hb0,map_zero,zero_mul,map_zero]
    exact Subring.zero_mem _
  apply branchNorm_central_regular F (n+1) t hs ht
  have htarget : N r = branchRatFuncMap t G := branchSourceScale_norm hp hs ho hq
    D.zeta D.zeta_pow_eq_one source
  have he : N r = N (e (a : L)) := by
    rw [htarget,markedGluing_norm_map F n t D.zeta (splitInfinity_primitive D),hG]
  have hn : N r ≠ 0 := by
    rw [he]
    exact Algebra.norm_ne_zero_iff.mpr ((map_ne_zero e).mpr a.ne_zero)
  have hc' : N (e (c b)) ≠ 0 := Algebra.norm_ne_zero_iff.mpr ((map_ne_zero e).mpr hb0)
  have hnTwist (j : ℕ) : N (n4Twist τ r j) = (N r)^j := by
    induction j with
    | zero => simp [N,n4Twist]
    | succ j ih =>
      rw [n4Twist_succ,map_mul]
      change N r * Algebra.norm (LaurentSeries K) (τ (n4Twist τ r j)) = _
      rw [Algebra.norm_eq_of_algEquiv τ,ih,pow_succ']
  change 1 - ((n+1 : ℕ) : ℤ) ≤ (N (e (c b) * n4Twist τ r b.val)).order
  rw [map_mul,hnTwist,HahnSeries.order_mul hc' (pow_ne_zero _ hn),HahnSeries.order_pow,he,nsmul_eq_mul]
  have ha := markedGluing_order_map hs t ht D a
  change ord (a : L) p = (N (e (a : L))).order at ha
  have hcb := markedGluing_order_map hs t ht D (Units.mk0 (c b) hb0)
  change ord (c b) p = (N (e (c b))).order at hcb
  have hval : E (.inl p) = ord (a : L) p := by
    change E (.inl (markedAffineCenter hs t ht)) = _
    rw [hN0,add_apply,sub_apply,branchNorm_mark_fixed D hs t ht,sub_self,add_zero]
    rfl
  change _ ≤ (N (e (c b))).order + (b.val : ℤ) * (N (e (a : L))).order
  rw [← ha, ← hcb]
  have H := (hc b).resolve_left hb0 p
  change normFiniteRequirement D E hs b.val (markedAffineCenter hs t ht) ≤ _ at H
  rw [normFiniteRequirement_apply,branchNorm_prefix_at D hs t ht,branchNorm_mark_one D hs t ht,mul_one] at H
  change -((b.val : ℤ) * E (.inl p) + (n : ℤ)) ≤ ord (c b) p at H
  rw [hval] at H
  push_cast
  linarith

variable {I T S : Type} [Fintype I] [Fintype T] [Fintype S]
variable [DecidableEq I] [DecidableEq T] [DecidableEq K]

/-- The selected CRT branch now preserves the exact norm-order
lattice at every original mark, with the same multipliers and Hensel
scale. The column regularity certificate is derived from the genuine
finite coefficient over-lattice assumption, not accepted as a port. -/
theorem branchNorm_returned_stable (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : RatFunc K) (hG : Algebra.norm (RatFunc K) (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (tp : T → K) (source : ∀ j, MarkedBranchSource F (n+1) G (tp j))
    (hprod : F = ∏ j, (X-C (tp j))) (cols : I → Fin (n+1) → L)
    (hc : ∀ i b, cols i b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (cols i b) p)
    (δ : I → ℕ) (u : I → K[X]) (y : N2KernelIndex (n+1) → K[X]) (Q : S → I → K) (target : S → K)
    (hrow : solveBoundedNormRelation δ F
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one cols)
      (n2KernelCols D.zeta) Q target = some (u,y)) (j : T) :
    let _ : Fact (Irreducible (branchLocalEquation F (n+1) (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (source j).isRoot⟩
    ∀ x : BranchLocalField F (n+1) (tp j),
      (x = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) x).order) →
      let z := n4SplitAct (branchLocalDeck F (n+1) (tp j) D.zeta D.zeta_pow_eq_one)
        (branchSourceScale hp hs (source j))
        (fun b => branchCoverMap F (n+1) (tp j) (n4ChosenBaseCoefficients cols u b)) x
      z = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) z).order := by
  let t := tp j
  let ht := (source j).isRoot
  let _ : Fact (Irreducible (branchLocalEquation F (n+1) t)) :=
    ⟨branchLocal_irreducible F hp t hs ht⟩
  let r := branchSourceScale hp hs (source j)
  let c := n4ChosenBaseCoefficients cols u
  have H (s b : Fin (n+1)) (i : I) :
      branchNormalizedCoeff F (n+1) t D.zeta D.zeta_pow_eq_one r (cols i) s b ∈ branchNormRegular :=
    branchNorm_sourceColumn_regular D E E₀ a hN0 G hG hp ho hq hs t (source j) (cols i) (hc i) s b
  dsimp only
  intro x hx
  rcases hx with rfl | hx
  · exact Or.inl (map_zero _)
  · right
    rw [n4SplitAct_apply]
    apply branchNorm_action_stable F (n+1) t D.zeta D.zeta_pow_eq_one hs ht r c _ _ x hx
    · intro s k
      unfold branchNorm_weightColumn
      apply Subring.sum_mem
      intro b _
      apply Subring.mul_mem
      · exact ⟨PowerSeries.C _, rfl⟩
      · change branchNormalizedCoeff F (n+1) t D.zeta D.zeta_pow_eq_one r
          (fun l => ∑ i, coverPolynomial F (n+1) (u i) * cols i l) s b ∈ branchNormRegular
        rw [branchNormalizedCoeff_assembled]
        apply Subring.sum_mem
        intro i _
        apply Subring.mul_mem
        · rw [branchRatFuncMap_poly,branchPolynomialMap_apply]
          exact ⟨_,rfl⟩
        · exact H s b i
    · intro s k hks
      obtain ⟨A,hA⟩ := branchSourceCRTReturned_wrap_regular tp source hp hs D.zeta D.zeta_pow_eq_one
        cols hprod D.monic δ u y Q target hrow j s k hks
          (fun b i => by
            obtain ⟨pseries,hP⟩ := H s b i
            exact ⟨pseries,hP.symm⟩)
      exact ⟨A,hA.symm⟩


omit [DecidableEq I] [DecidableEq K] in
private theorem branchNorm_chosen_mem (E : V) (hs : F.Separable) (cols : I → Fin (n+1) → L)
    (hc : ∀ i b, cols i b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (cols i b) p)
    (u : I → K[X]) (b : Fin (n+1)) :
    let c := n4ChosenBaseCoefficients cols u b
    c = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord c p := by
  let _ : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
  let _ : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
  let c := n4ChosenBaseCoefficients cols u b
  by_cases h : c = 0
  · exact Or.inl h
  · right
    intro p
    let v := p.valuation L
    let m := normFiniteRequirement D E hs b.val p
    have H (z : L) (hz : z ≠ 0) : v z ≤ exp (-m) ↔ m ≤ ord z p := by
      change p.valuation L z ≤ exp (-m) ↔ _
      rw [← coverAffinePrincipalCoeff_value F (n+1) z hz p,exp_le_exp,neg_le_neg_iff]
    apply (H c h).mp
    unfold c n4ChosenBaseCoefficients
    apply v.map_sum_le
    intro i _
    have hv : v (cols i b) ≤ exp (-m) := by
      by_cases hi : cols i b = 0
      · simp [hi]
      · exact (H _ hi).mpr ((hc i b).resolve_left hi p)
    have hu : v (coverPolynomial F (n+1) (u i)) ≤ 1 := by
      change v (algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (u i))) ≤ 1
      rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) L,IsScalarTower.algebraMap_apply K[X] B L]
      exact p.valuation_le_one _
    rw [map_mul]
    exact (mul_le_mul' hu hv).trans_eq (one_mul _)

/-- The same returned t now has an actual global polynomial matrix:
the normalized branch stability input of the marked gluing has
been eliminated. The statement starts from genuine finite columns
(not necessarily the proof-level chosen basis) and the existing
branch root/no-pole inputs. -/
theorem branchNorm_returned_polynomialMatrix (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : RatFunc K) (hG : Algebra.norm (RatFunc K) (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (tp : T → K) (source : ∀ j, MarkedBranchSource F (n+1) G (tp j))
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp) (cols : I → Fin (n+1) → L)
    (hc : ∀ i b, cols i b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (cols i b) p)
    (δ : I → ℕ) (u : I → K[X]) (y : N2KernelIndex (n+1) → K[X]) (Q : S → I → K) (target : S → K)
    (hrow : solveBoundedNormRelation δ F
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one cols)
      (n2KernelCols D.zeta) Q target = some (u,y)) :
    ∃ E₀' : V, E = coverPrincipalFinsupp D a + (E₀' - deck E₀') ∧
      (∀ j, E₀' (.inr j) = E₀ (.inr j)) ∧
      let basis := normFiniteMatchedBasis D E₀' hs hq
      ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) K[X],
        LinearMap.toMatrix basis basis
          (n4SplitAct (coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one)
            (a : L) (n4ChosenBaseCoefficients cols u)) =
          M.map (algebraMap K[X] (RatFunc K)) :=
  markedGluing_polynomialMatrix D tp G source E E₀ a hN0 hG hp ho hq hs hprod hinj _
    (branchNorm_chosen_mem D E hs cols hc u)
    (branchNorm_returned_stable D E E₀ a hN0 G hG hp ho hq hs tp source hprod cols hc δ u y Q target hrow)


end Source
end
end PrimeFieldFactorization.RiemannRoch
