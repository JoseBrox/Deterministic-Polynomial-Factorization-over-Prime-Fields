module

public import FactorizationAlgebra.RetainedFirstMarkRootedN4

/-! Read the actual normalized off-mark wraps in the first marked
raw coordinates, and interleave a fixed central row as a polynomial. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "Kb" => RatFunc K
local notation "cp" => coverPolynomial F (n+1)

/-- The actual raw first-mark numerator in the central row `s`.
The monomial in Y indexing this row is `s.rev`. -/
noncomputable def firstMarkInterleaveNumerator (t : K) (s b : J) (z : K[X]) : K[X] :=
  (X-C t)^(if b.val ≤ s.val then 1 else 0) * z

/-- One polynomial stores the q coefficients of a central first-edge
row. In this formula the polynomial variable is the interleaved Z. -/
noncomputable def firstMarkInterleave (t c : K) (s : J) (z : J → K[X]) : K[X] :=
  ∑ b : J, X^b.val * (firstMarkInterleaveNumerator t s b (z b)).comp (C t + C (c⁻¹) * X^Q)

/-- Evaluating the interleave at an authenticated lifted root
really substitutes the original marked residue in every input row. -/
theorem firstMarkInterleave_eval (t c μ θ : K) (hc : c ≠ 0)
    (hθ : θ^Q = c*(μ-t)) (s : J) (z : J → K[X]) :
    (firstMarkInterleave t c s z).eval θ =
      ∑ b : J, θ^b.val * (firstMarkInterleaveNumerator t s b (z b)).eval μ := by
  have h : (C t + C (c⁻¹) * X^Q : K[X]).eval θ = μ := by
    rw [eval_add,eval_mul,eval_C,eval_C,eval_pow,eval_X,hθ,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    ring
  simp only [firstMarkInterleave,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_comp,h]

/-- The factor at Z=0 is forced by the literal numerator, rather than
added to the off-mark constraints as an extra assumption. -/
theorem firstMarkInterleave_zero_dvd (t c : K) (s : J) (z : J → K[X]) :
    (X : K[X])^(s.val+1) ∣ firstMarkInterleave t c s z := by
  classical
  unfold firstMarkInterleave
  apply Finset.dvd_sum
  intro b _
  by_cases hb : b.val ≤ s.val
  · have hComp : (X-C t : K[X]).comp (C t + C (c⁻¹)*X^Q) = C (c⁻¹)*X^Q := by
      rw [sub_comp,X_comp,C_comp,add_sub_cancel_left]
    rw [firstMarkInterleaveNumerator,ite_eq_left hb,pow_one,mul_comp,hComp]
    obtain ⟨D,hD⟩ := pow_dvd_pow (X : K[X]) (show s.val+1 ≤ Q by omega)
    let P := (z b).comp (C t + C (c⁻¹)*X^Q)
    change (X : K[X])^(s.val+1) ∣ X^b.val * (C (c⁻¹)*X^Q*P)
    rw [hD]
    exact ⟨X^b.val * C (c⁻¹) * D * P, by ring⟩
  · obtain ⟨D,hD⟩ := pow_dvd_pow (X : K[X]) (show s.val+1 ≤ b.val by omega)
    let P := (firstMarkInterleaveNumerator t s b (z b)).comp (C t + C (c⁻¹)*X^Q)
    change (X : K[X])^(s.val+1) ∣ X^b.val * P
    rw [hD]
    exact ⟨D*P, by ring⟩

variable [DecidableEq K] in
/-- Its actual weight-zero source at an off-mark issues a qth root of
the target linear polynomial evaluated at that same mark. -/
theorem firstMarkInterleaveSource_pow (hs : F.Separable) (t μ : K) (ht : F.IsRoot t) (hμ : μ ≠ t)
    (src : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) μ) (hw : src.w = 0) :
    src.residueRoot^Q = F.derivative.eval t * (μ-t) := by
  have hwt : src.w = firstMarkBranchWeight t μ := hw.trans (by simp [firstMarkBranchWeight,hμ])
  simpa only [hwt,(firstMarkBranchUnitPart_exact hs t ht μ).2,
    firstMarkBranchResidue,ite_eq_right hμ] using src.rootPower

/-- The nonzero off-mark evaluation conditions are exactly the single
product divisibility, with the forced factor at zero included. -/
theorem firstMarkInterleave_dvd_iff {I : Type} [Fintype I] (θ : I → K)
    (hi : Function.Injective θ) (hn : ∀ i, θ i ≠ 0) (t c : K) (s : J) (z : J → K[X]) :
    (∀ i, (firstMarkInterleave t c s z).eval (θ i) = 0) ↔
    (X : K[X])^(s.val+1) * (∏ i : I, (X-C (θ i))) ∣ firstMarkInterleave t c s z := by
  classical
  let H := firstMarkInterleave t c s z
  constructor
  · intro hv
    obtain ⟨P,hP⟩ := firstMarkInterleave_zero_dvd t c s z
    change H = _ at hP
    have hl (i : I) : X-C (θ i) ∣ P := by
      apply dvd_iff_isRoot.mpr
      change P.eval (θ i) = 0
      have he := hv i
      change H.eval (θ i) = 0 at he
      rw [hP,eval_mul,eval_pow,eval_X] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hn i))
    obtain ⟨R,hR⟩ := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi) hl
    refine ⟨R,?_⟩
    change H = _
    rw [hP,hR,mul_assoc]
  · rintro ⟨P,hP⟩ i
    rw [hP,eval_mul,eval_mul,eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp),mul_zero,zero_mul]

/-- The raw box gives one uniform degree bound on the interleave. -/
theorem firstMarkInterleave_degree_le (t c : K) (s : J) (z : J → K[X])
    (hz : ∀ b, (z b).natDegree ≤ s.val*d + if b.val ≤ s.val then 0 else 1) :
    (firstMarkInterleave t c s z).natDegree ≤ Q*(s.val*d+1)+n := by
  have hX : (C t + C (c⁻¹)*X^Q : K[X]).natDegree ≤ Q := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_C_mul_X_pow_le _ _)
  unfold firstMarkInterleave
  apply natDegree_sum_le_of_forall_le
  intro b _
  have hP : (firstMarkInterleaveNumerator t s b (z b)).natDegree ≤ s.val*d+1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have hb := hz b
    by_cases h : b.val ≤ s.val <;> simp only [h,ite_true,ite_false] at hb ⊢ <;> omega
  have hC := natDegree_comp_le.trans (Nat.mul_le_mul hP hX)
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,mul_comm Q]
  have hb : b.val ≤ n := Nat.le_of_lt_succ b.isLt
  omega

section Local
noncomputable section

variable (μ : K) [Fact (Irreducible (branchLocalEquation F (n+1) μ))]
local notation "Bμ" => LaurentSeries K
local notation "Lμ" => BranchLocalField F (n+1) μ
local notation "Yμ" => AdjoinRoot.root (branchLocalEquation F (n+1) μ)
local notation "fμ" => branchRatFuncMap μ (coverRadicand F)
local notation "κμ" => algebraMap Bμ Lμ
local notation "basisμ" => branchLocalPowerBasis F (n+1) μ

private theorem firstMarkLocal_y_ne (hf : fμ ≠ 0) : Yμ ≠ 0 := by
  intro h
  have H := branchLocal_root_pow F (n+1) μ
  rw [h,zero_pow (Nat.succ_ne_zero n)] at H
  exact (_root_.map_ne_zero κμ).mpr hf H.symm

/-- Kronecker readback in the actual basis of powers `Y^{-r}`. -/
private theorem firstMarkCentral_divPower (hf : fμ ≠ 0) (a : Bμ) (r s : J) :
    branchCentralCoeff F (n+1) μ s (κμ a / Yμ^r.val) = if r = s then a else 0 := by
  have hY := firstMarkLocal_y_ne (n := n) μ hf
  let scale := if r = 0 then a else a/fμ
  have hv : κμ a / Yμ^r.val = scale • basisμ (-r) := by
    rw [Algebra.smul_def,branchLocalPowerBasis_apply]
    by_cases hr : r = 0
    · subst r
      simp [scale]
    · have hR : (-r).val + r.val = n+1 := by
        rw [Fin.val_neg,ite_eq_right hr]
        omega
      apply (div_eq_iff (pow_ne_zero _ hY)).2
      rw [mul_assoc,← pow_add,hR,branchLocal_root_pow]
      rw [show scale = a/fμ from ite_eq_right hr,← map_mul,div_mul_cancel₀ _ hf]
  rw [hv]
  have he (j : J) : (basisμ).repr (scale • basisμ (-r)) j = if j = -r then scale else 0 := by
    rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply]
    split <;> simp_all
  by_cases hs : s = 0
  · subst s
    rw [branchCentralCoeff,ite_eq_left rfl]
    change (basisμ).repr (scale • basisμ (-r)) 0 = if r = 0 then a else 0
    rw [he]
    by_cases hr : r = 0
    · simp [hr,scale]
    · simp [hr,scale]
  · rw [branchCentralCoeff,ite_eq_right hs]
    change fμ * (basisμ).repr (scale • basisμ (-r)) (-s) = if r = s then a else 0
    rw [he]
    by_cases hr : r = s
    · subst r
      rw [ite_eq_left rfl,ite_eq_left rfl,show scale = a/fμ from ite_eq_right hs,← mul_div_assoc,
        mul_comm fμ a,mul_div_cancel_right₀ _ hf]
    · simp [hr,Ne.symm hr]

omit [Fact (Irreducible (branchLocalEquation F (n+1) μ))] in
private theorem firstMarkLocal_poly (p : K[X]) :
    branchCoverMap F (n+1) μ (cp p) = κμ (branchRatFuncMap μ (algebraMap K[X] Kb p)) :=
  branchCoverMap_of F (n+1) μ _

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]

/-- The actual denominator `(X−t)Y^n` gives this exact local word
for a raw column, before any normalization or residue read. -/
private theorem firstMarkRaw_local (hf : fμ ≠ 0) (t : K) (htμ : μ ≠ t)
    (b r : J) (z : K[X]) :
    branchCoverMap F (n+1) μ
      (cp z * firstMarkInfinityRawValue (F := F) t b r.rev) =
    κμ (infinityPS (branchUnitRatio μ (firstMarkInterleaveNumerator t r b z) (X-C t)
      (by simpa using sub_ne_zero.mpr htμ))) / Yμ^r.val := by
  have hY := firstMarkLocal_y_ne (n := n) μ hf
  have he : markedLevelExponent ((n+1)-b.val) r.rev = if b.val ≤ r.val then 1 else 0 := by
    have H : r.rev.val < n+1-b.val ↔ b.val ≤ r.val := by
      rw [Fin.val_rev]
      omega
    by_cases hb : b.val = 0
    · simp [markedLevelExponent,hb]
    · have hq : n+1-b.val < n+1 := by omega
      rw [markedLevelExponent,Nat.div_eq_of_lt hq,Nat.mod_eq_of_lt hq,zero_add]
      exact if_congr H rfl rfl
  have hX : branchRatFuncMap μ (algebraMap K[X] Kb (X-C t)) ≠ 0 :=
    (_root_.map_ne_zero (branchRatFuncMap μ)).mpr (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _))
  rw [firstMarkInfinityRawValue,firstMarkNormColumn_value,he,map_mul,map_div₀,map_mul,map_mul,
    map_pow,map_pow,firstMarkLocal_poly,firstMarkLocal_poly,firstMarkLocal_poly,branchCoverMap_y,
    branchUnitRatio_map,firstMarkInterleaveNumerator,map_div₀,map_mul,map_mul,map_div₀,map_mul]
  have hr : r.rev.val + r.val = n := by rw [Fin.val_rev]; omega
  rw [show Yμ^n = Yμ^r.rev.val * Yμ^r.val by rw [← pow_add,hr]]
  field_simp [hY,(_root_.map_ne_zero κμ).mpr hX]

variable (ζ : K) (hζ : ζ^(n+1) = 1)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
private theorem firstMarkTwist_base (δ : Lμ ≃ₐ[Bμ] Lμ) (a : Bμ) (b : ℕ) :
    n4Twist δ (κμ a) b = κμ (a^b) := by
  induction b with
  | zero => simp [n4Twist]
  | succ b ih => rw [n4Twist_succ,ih,AlgEquiv.commutes,pow_succ',map_mul]

/-- Retain the literal raw generators of the first edge, now with q
polynomial coefficients in each cyclic block. -/
def firstMarkInterleaveRawSection (t : K) (z : J → J → K[X]) (b : J) : L :=
  ∑ r : J, cp (z b r) * firstMarkInfinityRawValue (F := F) t b r.rev

/-- At every other original mark, the actual Hensel scale lies in the
base and the actual central coefficient reads just the indicated raw
column. Not merely an algebraic evaluation of proposed weights. -/
theorem firstMarkOffNormCoeff (hp : (n+1).Prime) (hs : F.Separable) (t : K) (hμ : μ ≠ t)
    (source : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) μ) (hw : source.w = 0)
    (z : J → J → K[X]) (s b : J) :
    let v := branchNormUnitPart F (firstMarkN4Target (F := F) t) source.w
    let γ := branchHenselRoot Q source.residueRoot (branchUnitRatio μ v.num v.denom source.denominatorRegular)
    branchNormalizedCoeff F Q μ ζ hζ (branchSourceScale hp hs source)
      (firstMarkInterleaveRawSection t z) s b =
      infinityPS (branchUnitRatio μ (firstMarkInterleaveNumerator t s b (z b s)) (X-C t)
        (by simpa using sub_ne_zero.mpr hμ) * γ^b.val) := by
  dsimp only
  let v := branchNormUnitPart F (firstMarkN4Target (F := F) t) source.w
  let γ := branchHenselRoot Q source.residueRoot (branchUnitRatio μ v.num v.denom source.denominatorRegular)
  have hscl : branchSourceScale hp hs source = κμ (infinityPS γ) := by
    change branchCyclicScale F (n+1) μ γ source.w = _
    rw [branchCyclicScale,hw,zpow_zero,mul_one]
  have hf : fμ ≠ 0 := by
    intro H
    have h := branchRadicand_order F μ hs source.isRoot
    rw [H,HahnSeries.order_zero] at h
    exact zero_ne_one h
  unfold branchNormalizedCoeff firstMarkInterleaveRawSection
  rw [hscl,firstMarkTwist_base,map_sum,Finset.sum_mul,map_sum]
  have hTerm (r : J) :
      branchCentralCoeff F Q μ s
        (branchCoverMap F Q μ
          (cp (z b r) * firstMarkInfinityRawValue (F := F) t b r.rev) *
          κμ ((infinityPS γ)^b.val)) =
        if r = s then infinityPS (branchUnitRatio μ
          (firstMarkInterleaveNumerator t r b (z b r)) (X-C t)
          (by simpa using sub_ne_zero.mpr hμ) * γ^b.val) else 0 := by
    rw [firstMarkRaw_local μ hf t hμ,div_mul_eq_mul_div,← map_mul,← map_pow,← map_mul]
    exact firstMarkCentral_divPower μ hf _ r s
  simp_rw [hTerm]
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    simp [hj]
  · simp

section Weighted
variable [DecidableEq K]
include hζ

/-- The actual weighted finite wrap row, before dividing by the simple
local radicand, has the interleave value divided by μ−t. The proof uses
the genuine Hensel scale and central coefficient map. -/
theorem firstMarkOffNormWrap_eval (hp : (n+1).Prime) (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (hμ : μ ≠ t) (src : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) μ) (hw : src.w = 0)
    (z : J → J → K[X]) (s j : J) :
    (branchNorm_weightColumn F Q μ ζ hζ (branchSourceScale hp hs src)
      (firstMarkInterleaveRawSection t z) s j).coeff 0 =
      (firstMarkInterleave t (F.derivative.eval t) s (fun b => z b s)).eval
        (src.residueRoot * ζ^j.val) / (μ-t) := by
  have hc := stripRootDerivative F hs t ht
  have hρ := firstMarkInterleaveSource_pow hs t μ ht hμ src hw
  have hθ : (src.residueRoot * ζ^j.val)^Q = F.derivative.eval t * (μ-t) := by
    rw [mul_pow,hρ,← pow_mul,Nat.mul_comm j.val,pow_mul,hζ,one_pow,mul_one]
  rw [firstMarkInterleave_eval t _ μ _ hc hθ,branchNorm_weightColumn,HahnSeries.coeff_sum]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [firstMarkOffNormCoeff μ ζ hζ hp hs t hμ src hw]
  change (infinityPS (PowerSeries.C (ζ^(j.val*b.val))) * infinityPS _).coeff ((0 : ℕ) : ℤ) = _
  rw [← map_mul,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul,PowerSeries.constantCoeff_C,map_mul,map_pow,branchHenselRoot_const,branchUnitRatio_const,
    eval_sub,eval_X,eval_C,mul_pow,pow_mul]
  ring

/-- For the actual off-mark row (not assumed regular), divisibility
by the local radicand in the valuation ring is the literal vanishing
of the interleave value. -/
theorem firstMarkOffNormWrap_iff (hp : (n+1).Prime) (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (hμ : μ ≠ t) (src : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) μ) (hw : src.w = 0)
    (z : J → J → K[X]) (s j : J) :
    (∃ A : PowerSeries K, branchNorm_weightColumn F Q μ ζ hζ (branchSourceScale hp hs src)
      (firstMarkInterleaveRawSection t z) s j / fμ = infinityPS A) ↔
    (firstMarkInterleave t (F.derivative.eval t) s (fun b => z b s)).eval
        (src.residueRoot * ζ^j.val) = 0 := by
  let w := branchNorm_weightColumn F Q μ ζ hζ (branchSourceScale hp hs src)
    (firstMarkInterleaveRawSection t z) s j
  let v := branchNormUnitPart F (firstMarkN4Target (F := F) t) src.w
  let γ := branchHenselRoot Q src.residueRoot (branchUnitRatio μ v.num v.denom src.denominatorRegular)
  let W := ∑ b : J, PowerSeries.C (ζ^(j.val*b.val)) *
    (branchUnitRatio μ (firstMarkInterleaveNumerator t s b (z b s)) (X-C t)
      (by simpa using sub_ne_zero.mpr hμ) * γ^b.val)
  have he : w = infinityPS W := by
    unfold w W branchNorm_weightColumn
    simp only [map_sum,map_mul,firstMarkOffNormCoeff μ ζ hζ hp hs t hμ src hw]
    rfl
  have hf : fμ ≠ 0 := by
    intro H
    have h := branchRadicand_order F μ hs src.isRoot
    rw [H,HahnSeries.order_zero] at h
    exact zero_ne_one h
  have hrow := firstMarkOffNormWrap_eval μ ζ hζ hp hs t ht hμ src hw z s j
  change w.coeff 0 = _ at hrow
  rw [he] at hrow
  change (infinityPS W).coeff ((0 : ℕ) : ℤ) = _ at hrow
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hrow
  constructor
  · rintro ⟨A,hA⟩
    change w / fμ = infinityPS A at hA
    rw [he] at hA
    have hF : fμ = infinityPS (branchTaylorSeries μ F) := by
      rw [coverRadicand,branchRatFuncMap_poly,branchPolynomialMap_apply]
    have e : W = A * branchTaylorSeries μ F := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_mul,← hF,← hA,div_mul_cancel₀ _ hf]
    rw [e,map_mul,branchTaylorSeries_const,show F.eval μ = 0 from src.isRoot,mul_zero] at hrow
    exact (div_eq_zero_iff.mp hrow.symm).resolve_right (sub_ne_zero.mpr hμ)
  · intro h
    change ∃ A : PowerSeries K, w / fμ = infinityPS A
    rw [he]
    exact branchSimpleDivide_regular F μ hs src.isRoot W (by rw [hrow,h,zero_div])

end Weighted
end
end Local

section AllMarks

variable [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable {m : ℕ} (tp : Fin m → K) (t : K) (roots : Vector K m) (ζ : K)
local notation "Off" => {i : Fin m // tp i ≠ t}

/-- The nonzero off-mark interleave points, indexed by the genuine
ordered mark table and exactly the wrapping sheets j<s. -/
def firstMarkOffPoint (s : J) (i : Off × Fin s.val) : K :=
  roots[i.1.val.val] * ζ^i.2.val

/-- The single monic constraint polynomial, including the forced
vanishing at zero and exactly the authenticated off-mark rows. -/
noncomputable def firstMarkOffFactor (s : J) : K[X] :=
  X^(s.val+1) * ∏ i : Off × Fin s.val, (X-C (firstMarkOffPoint tp t roots ζ s i))

variable (hs : F.Separable) (ht : F.IsRoot t) (hz : IsPrimitiveRoot ζ (n+1))
variable (port : RetainedScalarRootPort K (n+1)) (hprod : F = ∏ j, (X-C (tp j)))
variable (hr : runFirstMarkRootTable port (F.derivative.eval t) t tp = some roots)
local notation "sourceOf" => firstMarkSourceOfReturnedTable hs t ht port tp hprod roots hr
local notation "theta" => firstMarkOffPoint tp t roots ζ

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
include hs ht hz port hprod hr in
/-- All the factors are distinct: qth powers distinguish the
original base marks, primitive-root powers the sheets at that mark. -/
theorem firstMarkOffPoint_injective (s : J) : Function.Injective (theta s) := by
  have htp : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have hc := stripRootDerivative F hs t ht
  have hpow (i : Off × Fin s.val) : (theta s i)^Q = F.derivative.eval t * (tp i.1.val-t) := by
    change ((sourceOf i.1.val).residueRoot * ζ^i.2.val)^Q = _
    have hp := firstMarkInterleaveSource_pow hs t (tp i.1.val) ht i.1.property (sourceOf i.1.val)
      (by simp [firstMarkSourceOfReturnedTable,firstMarkBranchWeight,i.1.property])
    rw [mul_pow,hp,← pow_mul,Nat.mul_comm i.2.val,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  rintro ⟨i,a⟩ ⟨j,b⟩ H
  have he := congrArg (·^Q) H
  rw [hpow,hpow] at he
  have e : i = j := by
    apply Subtype.ext
    apply htp
    simpa using congrArg (·+t) (mul_left_cancel₀ hc he)
  subst j
  change (sourceOf i.val).residueRoot * ζ^a.val = (sourceOf i.val).residueRoot * ζ^b.val at H
  have h := mul_left_cancel₀ (sourceOf i.val).rootNonzero H
  exact Prod.ext rfl (Fin.ext (hz.pow_inj (by omega) (by omega) h))

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
include hs ht hz port hprod hr in
/-- Nonzero comes from the actual source packet, not a rider on the
interleave evaluations. -/
theorem firstMarkOffPoint_ne_zero (s : J) (i : Off × Fin s.val) : theta s i ≠ 0 := by
  change (sourceOf i.1.val).residueRoot * ζ^i.2.val ≠ 0
  exact mul_ne_zero (sourceOf i.1.val).rootNonzero (pow_ne_zero _ (hz.ne_zero (Nat.succ_ne_zero n)))

/-- Actual first-edge off-mark wrap constraints, using each original
source from the returned table, are exactly a single polynomial
multiple. The distinguished mark and the infinity rows are separate. -/
theorem firstMarkInterleave_off_wrap_iff (hp : (n+1).Prime) (s : J) (z : J → J → K[X]) :
    (∀ i : Off × Fin s.val,
      let src := sourceOf i.1.val
      let _ : Fact (Irreducible (branchLocalEquation F (n+1) (tp i.1.val))) :=
        ⟨branchLocal_irreducible F hp _ hs src.isRoot⟩
      ∃ A : PowerSeries K,
        branchNorm_weightColumn F Q (tp i.1.val) ζ hz.pow_eq_one (branchSourceScale hp hs src)
          (firstMarkInterleaveRawSection t z) s ⟨i.2.val, i.2.isLt.trans s.isLt⟩ /
          branchRatFuncMap (tp i.1.val) (coverRadicand F) = infinityPS A) ↔
    firstMarkOffFactor tp t roots ζ s ∣ firstMarkInterleave t (F.derivative.eval t) s (fun b => z b s) := by
  have hi := firstMarkOffPoint_injective tp t roots ζ hs ht hz port hprod hr s
  have hn := firstMarkOffPoint_ne_zero tp t roots ζ hs ht hz port hprod hr s
  rw [firstMarkOffFactor,← firstMarkInterleave_dvd_iff (theta s) hi hn]
  apply forall_congr'
  intro i
  let src := sourceOf i.1.val
  let _ : Fact (Irreducible (branchLocalEquation F (n+1) (tp i.1.val))) :=
    ⟨branchLocal_irreducible F hp _ hs src.isRoot⟩
  have hw : src.w = 0 := by simp [src,firstMarkSourceOfReturnedTable,firstMarkBranchWeight,i.1.property]
  exact firstMarkOffNormWrap_iff (tp i.1.val) ζ hz.pow_eq_one hp hs t ht i.1.property src hw z s
    ⟨i.2.val,i.2.isLt.trans s.isLt⟩

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
include hs ht hprod in
/-- The exponent at zero and the exact number of off-mark factors
sum to `s * deg F + 1`; the marked point is counted only once. -/
theorem firstMarkOffFactor_degree (s : J) :
    (firstMarkOffFactor tp t roots ζ s).natDegree = s.val*F.natDegree+1 := by
  classical
  have htp : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have hdeg : F.natDegree = m := by
    rw [hprod,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have he : (∏ i : Fin m, (t-tp i)) = 0 := by
    have H := congrArg (eval t) hprod
    rw [show F.eval t = 0 from ht,eval_prod] at H
    simpa only [eval_sub,eval_X,eval_C] using H.symm
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp he
  have htpi : tp i = t := (sub_eq_zero.mp hi).symm
  have hone : Fintype.card {j : Fin m // tp j = t} = 1 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (fun j =>
      show tp j = t ↔ j = i from ⟨fun h => htp (h.trans htpi.symm),fun h => h ▸ htpi⟩))).trans
      (Fintype.card_subtype_eq i)
  have hoff : Fintype.card Off = m-1 := by
    rw [Fintype.card_subtype_compl,hone,Fintype.card_fin]
  rw [firstMarkOffFactor,(monic_X_pow _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_X_pow,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,mul_one,hoff,hdeg]
  have hm : 1 ≤ m := by have hi := i.isLt; omega
  rw [Nat.sub_mul,Nat.one_mul,mul_comm m]
  have hmul : s.val ≤ s.val*m := by simpa using Nat.mul_le_mul_left s.val hm
  calc
    s.val+1+(s.val*m-s.val) = (s.val*m-s.val)+s.val+1 := by ac_rfl
    _ = _ := by rw [Nat.sub_add_cancel hmul]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
include hs ht hprod in
/-- The remaining multiplier is represented by exactly `2q−1`
coordinates in the standard degreeLT carrier, including zero. -/
theorem firstMarkInterleave_off_bounded_factor (hdeg : F.natDegree = Q*d) (s : J)
    (z : J → K[X]) (hz : ∀ b, (z b).natDegree ≤ s.val*d + if b.val ≤ s.val then 0 else 1) :
    firstMarkOffFactor tp t roots ζ s ∣ firstMarkInterleave t (F.derivative.eval t) s z ↔
    ∃ τ : degreeLT K (2*n+1), firstMarkInterleave t (F.derivative.eval t) s z =
      firstMarkOffFactor tp t roots ζ s * (τ : K[X]) := by
  constructor
  · rintro ⟨τ,hτ⟩
    have hτB : τ ∈ degreeLT K (2*n+1) := by
      by_cases h0 : τ = 0
      · simp [h0]
      · have hm : (firstMarkOffFactor tp t roots ζ s).Monic :=
          (monic_X_pow _).mul (monic_prod_X_sub_C _ _)
        have hH := firstMarkInterleave_degree_le t (F.derivative.eval t) s z hz
        rw [hτ,natDegree_mul hm.ne_zero h0,firstMarkOffFactor_degree tp t roots ζ hs ht hprod s,hdeg] at hH
        have hB : Q*(s.val*d+1)+n = s.val*(Q*d)+2*n+1 := by ring
        rw [hB] at hH
        apply mem_degreeLT.mpr
        have hN : τ.natDegree < 2*n+1 := by omega
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hN)
    exact ⟨⟨τ,hτB⟩,hτ⟩
  · rintro ⟨τ,hτ⟩
    exact ⟨τ,hτ⟩

end AllMarks

section Reduced
noncomputable section

variable [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

/-- Read the raw central coefficients by the literal published scalar
and shift matrix of the first-mark reduction. -/
def firstMarkInterleaveReducedRows (D : SplitKummerInfinityData F (n+1) d)
    (u : J × J → K[X]) (b s : J) : K[X] :=
  ∑ i : J, firstMarkInfinityChange D.zeta d b s.rev i * u (b,i)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc K) (CoverFunctionField F (n+1))] in
/-- These raw rows represent precisely the cyclic coefficient vector
of the unchanged first-mark runner, not a second candidate vector. -/
theorem firstMarkInterleaveReduced_exact (D : SplitKummerInfinityData F (n+1) d)
    (t : K) (u : J × J → K[X]) :
    firstMarkInterleaveRawSection t (firstMarkInterleaveReducedRows D u) =
      n4ChosenBaseCoefficients
        (normCommonPackedCols Prod.fst (fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2)) u := by
  funext b
  unfold firstMarkInterleaveRawSection firstMarkInterleaveReducedRows
  let rev : J ≃ J := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have hRev : (∑ r : J, cp (∑ i : J, firstMarkInfinityChange D.zeta d b r.rev i * u (b,i)) *
      firstMarkInfinityRawValue (F := F) t b r.rev) =
      ∑ k : J, cp (∑ i : J, firstMarkInfinityChange D.zeta d b k i * u (b,i)) *
        firstMarkInfinityRawValue (F := F) t b k :=
    Equiv.sum_comp rev (fun k : J =>
      cp (∑ i : J, firstMarkInfinityChange D.zeta d b k i * u (b,i)) *
        firstMarkInfinityRawValue (F := F) t b k)
  refine hRev.trans ?_
  have hp : n4ChosenBaseCoefficients
      (normCommonPackedCols Prod.fst (fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2)) u b =
      ∑ i : J, cp (u (b,i)) * firstMarkInfinityReducedValue D t b i := by
    rw [n4ChosenBaseCoefficients,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp [normCommonPackedCols]
    · intro a _ ha
      simp [normCommonPackedCols,Ne.symm ha]
    · simp
  rw [hp]
  simp only [firstMarkInfinityReducedValue]
  let ψ : K[X] →+* L := (AdjoinRoot.of (coverKummerPolynomial F (n+1))).comp (algebraMap K[X] Kb)
  change (∑ k, ψ (∑ i, firstMarkInfinityChange D.zeta d b k i * u (b,i)) *
      firstMarkInfinityRawValue (F := F) t b k) =
    ∑ i, ψ (u (b,i)) * ∑ k, ψ (firstMarkInfinityChange D.zeta d b k i) *
      firstMarkInfinityRawValue (F := F) t b k
  simp only [Finset.mul_sum,map_sum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))] [IsGalois (RatFunc K) (CoverFunctionField F (n+1))] in
/-- The raw width follows from the actual scalar/shift change and
existing bounded reduced widths, rather than a second box premise. -/
theorem firstMarkInterleaveReducedRows_bound (D : SplitKummerInfinityData F (n+1) d) (hd : 1 ≤ d)
    (u : J × J → K[X]) (hu : ∀ i, (u i).natDegree ≤ firstMarkInfinityWidth d i.1 i.2) (b s : J) :
    (firstMarkInterleaveReducedRows D u b s).natDegree ≤ s.val*d + if b.val ≤ s.val then 0 else 1 := by
  have hV : firstMarkInfinityVanishing d b s.rev = s.val*d + if b.val ≤ s.val then 0 else 1 := by
    unfold firstMarkInfinityVanishing
    have hr : s.rev.val = n-s.val := by rw [Fin.val_rev]; omega
    rw [hr,show n-(n-s.val) = s.val by omega]
    exact congrArg (s.val*d+·) (if_congr (by omega) rfl rfl)
  rw [← hV]
  unfold firstMarkInterleaveReducedRows
  apply natDegree_sum_le_of_forall_le
  intro k _
  by_cases hk : s.rev ≤ k
  · have hA := firstMarkInfinityVanishing_anti hd b s.rev k hk
    have hU : (u (b,k)).natDegree ≤ firstMarkInfinityVanishing d b k :=
      (hu (b,k)).trans (Nat.sub_le _ _)
    have hC := natDegree_C_mul_X_pow_le (firstMarkPhaseCoeff D.zeta b s.rev k)
      (firstMarkInfinityShift d b s.rev k)
    apply natDegree_mul_le.trans
    change (C (firstMarkPhaseCoeff D.zeta b s.rev k) * X^firstMarkInfinityShift d b s.rev k).natDegree +
      (u (b,k)).natDegree ≤ _
    exact (Nat.add_le_add hC hU).trans (Nat.sub_add_cancel hA).le
  · have hc : firstMarkPhaseCoeff D.zeta b s.rev k = 0 := by
      rw [firstMarkPhaseCoeff_value]
      apply coeff_eq_zero_of_natDegree_lt
      rw [firstMarkPhasePolynomial_degree]
      exact lt_of_not_ge hk
    simp [firstMarkInfinityChange,hc]

variable {m : ℕ} (tp : Fin m → K) (t : K) (roots : Vector K m)
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (ht : F.IsRoot t)
variable (port : RetainedScalarRootPort K (n+1)) (hprod : F = ∏ j, (X-C (tp j)))
variable (hr : runFirstMarkRootTable port (F.derivative.eval t) t tp = some roots)
local notation "sourceOf" => firstMarkSourceOfReturnedTable hs t ht port tp hprod roots hr
local notation "Off" => {i : Fin m // tp i ≠ t}

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc K) (CoverFunctionField F (n+1))] in
/-- For the actual unchanged bounded first-edge cyclic coefficients,
the off-mark part of the finite constraint is exactly one bounded
polynomial multiplier per central row. The original marked and
infinity conditions, the solver, and its cost are separate. -/
theorem firstMarkInterleaveReduced_off_bounded (hp : (n+1).Prime) (hd : 1 ≤ d)
    (s : J) (u : J × J → K[X]) (hu : ∀ i, (u i).natDegree ≤ firstMarkInfinityWidth d i.1 i.2) :
    let cols := normCommonPackedCols Prod.fst
      (fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2)
    (∀ i : Off × Fin s.val,
      let src := sourceOf i.1.val
      letI : Fact (Irreducible (branchLocalEquation F (n+1) (tp i.1.val))) :=
        ⟨branchLocal_irreducible F hp _ hs src.isRoot⟩
      ∃ A : PowerSeries K,
        branchNorm_weightColumn F Q (tp i.1.val) D.zeta D.zeta_pow_eq_one (branchSourceScale hp hs src)
          (n4ChosenBaseCoefficients cols u) s ⟨i.2.val, i.2.isLt.trans s.isLt⟩ /
          branchRatFuncMap (tp i.1.val) (coverRadicand F) = infinityPS A) ↔
    ∃ τ : degreeLT K (2*n+1),
      firstMarkInterleave t (F.derivative.eval t) s (fun b => firstMarkInterleaveReducedRows D u b s) =
        firstMarkOffFactor tp t roots D.zeta s * (τ : K[X]) := by
  dsimp only
  rw [← firstMarkInterleaveReduced_exact D t u,
    firstMarkInterleave_off_wrap_iff tp t roots D.zeta hs ht (splitInfinity_primitive D) port hprod hr hp s,
    firstMarkInterleave_off_bounded_factor tp t roots D.zeta hs ht hprod D.degree_eq s]
  exact fun b => firstMarkInterleaveReducedRows_bound D hd u hu b s

end
end Reduced

end PrimeFieldFactorization.RiemannRoch
