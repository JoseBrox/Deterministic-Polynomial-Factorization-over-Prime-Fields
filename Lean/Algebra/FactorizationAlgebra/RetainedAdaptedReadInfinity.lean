module

public import FactorizationAlgebra.RetainedAdaptedReadAffine

/-! The normalized leading line of the actual returned power,
in the same G-only matrix in which the caller selected its boundary,
eliminates infinity support for the primitive affine image. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial LinearMap WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "Kb" => RatFunc K
local notation "J" => Fin (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "ev" => coverInfinityMap D
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

private theorem normRead_map_pow {R S : Type} [Semiring R] [Semiring S] (f : R →+* S)
    (M : Matrix J J R) (k : ℕ) : (M^k).map f = (M.map f)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ k ih => rw [pow_succ,pow_succ,Matrix.map_mul,ih]

private theorem normRead_map_sum (f : Kb →+* T) (A : J → Matrix J J Kb) :
    (∑ i, A i).map f = ∑ i, (A i).map f := by
  ext i j
  simp [Matrix.sum_apply]

private theorem normRead_conj_pow (U : (Matrix J J T)ˣ) (M : Matrix J J T) (k : ℕ) :
    U.val * M^k * U.val⁻¹ = (U.val*M*U.val⁻¹)^k := by
  have H := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  induction k with
  | zero => rw [pow_zero,pow_zero,mul_one,Matrix.mul_nonsing_inv _ H]
  | succ k ih =>
    rw [pow_succ,pow_succ,← ih]
    symm
    calc
      _ = (U.val * M^k) * (U.val⁻¹*U.val) * M * U.val⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ H,mul_one,← mul_assoc U.val (M^k)]

/-- The actual observation equations imply the unshifted residue
matrix is an idempotent and its image is the prescribed line. -/
theorem normRead_boundary_line (v : J → K) (hv : v 0 = 1) (M : Matrix J J K)
    (H : ∀ o, normLeadingObserve o (normBoundaryChange v M) = normLeadingTarget o) :
    M*M = M ∧ M.mulVec v = v ∧ ∀ z, ∃ c : K, M.mulVec z = c • v := by
  let e : J → K := Pi.single 0 1
  let P := 1+normBoundaryShift v
  let Q := 1-normBoundaryShift v
  let A := normBoundaryChange v M
  have hPQ : P*Q = 1 := (normBoundaryChange_inverse v hv).1
  have hQP : Q*P = 1 := (normBoundaryChange_inverse v hv).2
  obtain ⟨hA,hAe,hline⟩ := normLeading_rankOne A H
  have hM : P*A*Q = M := by
    change P*(Q*M*P)*Q = M
    calc
      _ = (P*Q)*M*(P*Q) := by simp only [mul_assoc]
      _ = _ := by rw [hPQ,one_mul,mul_one]
  have hev : P.mulVec e = v := by
    unfold P normBoundaryShift
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
    have he : e ⬝ᵥ e = 1 := by simp [e,dotProduct,Pi.single_apply]
    change e + MulOpposite.op (e ⬝ᵥ e) • (v-e) = v
    rw [he]
    change e + (1 : Kᵐᵒᵖ) • (v-e) = v
    rw [one_smul]
    abel
  refine ⟨?_,?_,?_⟩
  · rw [← hM]
    calc
      _ = P*A*(Q*P)*A*Q := by simp only [mul_assoc]
      _ = _ := by rw [hQP,mul_one,mul_assoc P A A,hA]
  · have hqv : Q.mulVec v = e := by
      conv_lhs => rw [← hev,Matrix.mulVec_mulVec,hQP,Matrix.one_mulVec]
    rw [← hM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hqv,hAe,hev]
  · intro z
    obtain ⟨c,hc⟩ := hline (Q.mulVec z)
    refine ⟨c,?_⟩
    rw [← hM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,hev]

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normRead_split_sum (a : Lˣ) (c : J → L) :
    n4SplitAct σ (a : L) c = ∑ b : J, n4SplitAct σ (a : L) (Pi.single b (c b)) := by
  classical
  apply LinearMap.ext
  intro x
  rw [n4SplitAct_apply,LinearMap.sum_apply]
  simp_rw [n4SplitAct_apply,Pi.single_apply,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normRead_scaled_order (x : Lˣ) (w : J → ℤ) (m : ℤ) (j : J) :
    (normInfinityScaled D w (x : L) m j).order = m+w j+coverInfinityOrder D j (x : L) := by
  unfold normInfinityScaled coverInfinityOrder
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (ev j)).mpr x.ne_zero),
    HahnSeries.order_single one_ne_zero]

/-- At the true common height the actual affine generator and its
trace dual have opposite Laurent shifts. Every normalized generator
sheet has nonzero residue, forced by the literal returned all-sheet
boundary of the power, not supplied by an independently chosen line. -/
theorem normRead_infinity_orders (E E₀ : V) (a s t : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (basis : Module.Basis J Kb L) (b : Module.End Kb L) (W : Matrix J J (PowerSeries K))
    (htrace : ∀ x : L, (b^(n+1)) x =
      (s : L)*algebraMap Kb L (Algebra.trace Kb L ((t : L)*x)))
    (hinf : let U := normGaugeMatchedUnit D E E₀ a basis
      U.val * (LinearMap.toMatrix basis basis b).map infinityRatFuncMap * U.val⁻¹ = W.map infinityPS)
    (v : J → K) (hv0 : v 0 = 1) (hv : ∀ j, v j ≠ 0)
    (hb : ∀ o, normLeadingObserve o (normBoundaryChange v (W.map PowerSeries.constantCoeff)) =
      normLeadingTarget o) :
    ∃ m : ℤ, ∀ j : J,
      normInfinityScaled D (fun l => E₀ (.inr l)) (s : L) m j ∈ branchNormRegular ∧
      (normInfinityScaled D (fun l => E₀ (.inr l)) (s : L) m j).coeff 0 ≠ 0 ∧
      normInfinityScaled D (fun l => -E₀ (.inr l)) (t : L) (-m) j ∈ branchNormRegular := by
  classical
  let U := normGaugeMatchedUnit D E E₀ a basis
  let e := b^(n+1)
  let c := normRankOneCyclicCoeffs D a s t
  have hAct : n4SplitAct σ (a : L) c = e := by
    apply LinearMap.ext
    intro x
    rw [normRankOne_cyclic_trace D a s t,htrace x]
  have he : U.val * (LinearMap.toMatrix basis basis e).map infinityRatFuncMap * U.val⁻¹ =
      (W^(n+1)).map infinityPS := by
    rw [show e = b^(n+1) from rfl,← LinearMap.toMatrix_pow,normRead_map_pow,
      normRead_conj_pow,hinf,← normRead_map_pow]
  have hmat : (W^(n+1)).map infinityPS =
      ∑ i : J, normGaugeLocalColumn D E G i.val (c i) 0 := by
    rw [← he,← hAct,normRead_split_sum D a c,map_sum,normRead_map_sum,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have H := normGauge_localColumn_conj D E E₀ a G hG i (c i) 0 basis
    simpa [U] using H
  let w (j : J) := E₀ (.inr j)
  let m := normInfinityHeight D w (s : L)
  let S (j : J) := normInfinityScaled D w (s : L) m j
  let T₀ (j : J) := normInfinityScaled D (fun l => -w l) (t : L) (-m) j
  let g := normGaugeDiagonal D E E₀ a
  let S₀ (j : J) := g j * S j
  let U₀ (j : J) := (g j)⁻¹ * T₀ j
  have Hval (i j : J) : ((W^(n+1)).map infinityPS) i j = S₀ i * U₀ j := by
    rw [hmat,Matrix.sum_apply]
    exact normRankOne_cyclic_gauge_matrix D E E₀ a s t G m hN0 hG i j
  have hS (i : J) : S i ∈ branchNormRegular := normInfinityScaled_regular D w _ _ le_rfl i
  have hsreg (i : J) : S₀ i ∈ branchNormRegular :=
    Subring.mul_mem _ (normRankOne_gauge_order D E E₀ a hN0 i).2.2.1 (hS i)
  have hslead : ∃ i : J, (S₀ i).coeff 0 ≠ 0 := by
    let H (i : J) := -coverInfinityOrder D i (s : L) - w i
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset J) H Finset.univ_nonempty
    have hm : m = H i := by
      apply le_antisymm
      · change (Finset.univ : Finset J).sup' Finset.univ_nonempty H ≤ H i
        rw [Finset.sup'_le_iff]
        exact hi
      · exact Finset.le_sup' H (Finset.mem_univ i)
    have ho : (S i).order = 0 := by
      unfold S
      rw [normRead_scaled_order D,hm]
      unfold H
      ring
    have hs0 : S i ≠ 0 :=
      mul_ne_zero (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (ev i)).mpr s.ne_zero)
    have H' := mt HahnSeries.coeff_order_eq_zero.mp hs0
    rw [ho] at H'
    exact ⟨i,by
      change (g i*S i).coeff 0 ≠ 0
      rw [normRankOne_coeff _ _ (normRankOne_gauge_order D E E₀ a hN0 i).2.2.1 (hS i)]
      exact mul_ne_zero (normRankOne_gauge_order D E E₀ a hN0 i).2.2.2.2 H'⟩
  obtain ⟨i,hi⟩ := hslead
  have hsord : (S₀ i).order = 0 := by
    have H := (branchNormRegular_iff _).mp (hsreg i)
    by_contra! h
    exact hi (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne H h.symm))
  have hU (j : J) : U₀ j ∈ branchNormRegular := by
    by_cases h : U₀ j = 0
    · rw [h]; exact Subring.zero_mem _
    have H := (branchNormRegular_iff _).mp (show ((W^(n+1)).map infinityPS) i j ∈ branchNormRegular from ⟨_,rfl⟩)
    have hs0 : S₀ i ≠ 0 := by intro he; exact hi (by simp [he])
    rw [Hval,HahnSeries.order_mul hs0 h,hsord,zero_add] at H
    exact (branchNormRegular_iff _).mpr H
  let M := W.map PowerSeries.constantCoeff
  obtain ⟨hMM,hMv,hLine⟩ := normRead_boundary_line v hv0 M hb
  have hPower (k : ℕ) : M^(k+1) = M := by
    induction k with
    | zero => rw [pow_one]
    | succ k ih => rw [pow_succ,ih,hMM]
  have hMp := hPower n
  have hres (i j : J) : M i j = (S₀ i).coeff 0 * (U₀ j).coeff 0 := by
    have H := congrArg (fun z : T => z.coeff ((0 : ℕ) : ℤ)) (Hval i j)
    change (infinityPS ((W^(n+1)) i j)).coeff ((0 : ℕ) : ℤ) =
      (S₀ i * U₀ j).coeff 0 at H
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      normRankOne_coeff _ _ (hsreg i) (hU j)] at H
    change ((W^(n+1)).map PowerSeries.constantCoeff) i j = _ at H
    rwa [normRead_map_pow,hMp] at H
  have hUlead : ∃ j : J, (U₀ j).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have HM : M = 0 := by
      apply Matrix.ext
      intro i j
      rw [hres,h j,mul_zero]
      rfl
    rw [HM,Matrix.zero_mulVec] at hMv
    exact (hv 0) (congrFun hMv.symm 0)
  obtain ⟨k,hk⟩ := hUlead
  obtain ⟨γ,hγ⟩ := hLine (Pi.single k 1)
  rw [Matrix.mulVec_single_one] at hγ
  have hγ0 : γ ≠ 0 := by
    intro hz
    have hn := congrFun hγ i
    change M i k = γ * v i at hn
    rw [hres,hz,zero_mul] at hn
    exact mul_ne_zero hi hk hn
  refine ⟨m,fun j => ⟨hS j,?_,?_⟩⟩
  · intro h
    have h' : (S₀ j).coeff 0 = 0 := by
      change (g j*S j).coeff 0 = 0
      rw [normRankOne_coeff _ _ (normRankOne_gauge_order D E E₀ a hN0 j).2.2.1 (hS j),h,mul_zero]
    have H := congrFun hγ j
    change M j k = γ * v j at H
    rw [hres,h',zero_mul] at H
    exact mul_ne_zero hγ0 (hv j) H.symm
  · have hg := normRankOne_gauge_order D E E₀ a hN0 j
    have he : g j * U₀ j = T₀ j := by
      unfold U₀
      rw [← mul_assoc,mul_inv_cancel₀ hg.1,one_mul]
    rw [show normInfinityScaled D (fun l => -E₀ (.inr l)) (t : L) (-m) j = T₀ j from rfl,← he]
    exact Subring.mul_mem _ hg.2.2.1 (hU j)

end
end PrimeFieldFactorization.RiemannRoch
