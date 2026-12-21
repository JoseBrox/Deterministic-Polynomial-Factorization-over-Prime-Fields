module

public import FactorizationAlgebra.RetainedOriginalBranchRR

/-! Literal initial S2 execution after the observed RR reduction:
if the first solve returns h/Y, the new finite lattice is (h), and the
deck correction is represented by (ζh)/σ(h). -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v w : ℕ}

def rrInitialUnitRow (i : Fin q) : DenseMaskRow K 1 :=
  fun _ => if i.val = 0 then 1 else 0

def rrReducedInitialLevel (ζ : K) (f : DenseMaskRow K v) (u : Fin q × Fin w → K) :
    RetainedFactorFreeLevel K q where
  affine := ⟨w+(1+v),
    fun i j => denseAffinePacketMul f (fun k a => u (k,a)) (denseAffineUnitPackets j) i,
    ⟨w,1,fun i k => ζ*u (i,k),rrInitialUnitRow⟩,
    ⟨w,1,retainedCrossDeckPacket ζ (fun i k => u (i,k)),rrInitialUnitRow⟩⟩
  req := 0

/-- Two actual executions on one original input: keep the actual RR
packet and the actual initial selected circuit packet, without a
second section solve in either execution. -/
def runRRThenInitial [DecidableEq K] (hq : 1 < q) (d a : ℕ) (ζ : K) (f : DenseMaskRow K v) :
    Option (AffineSupportFractionPacket K q × AffineSupportFractionPacket K q) := do
  let u ← solveOriginalBranchRR (q := q) d a ζ f
  let out ← runFactorFreeRetainedCorrection d ζ f (fun _ => rrReducedInitialLevel ζ f u) 1
  pure (originalBranchRRPacket hq u,out.2)

section Geometry
variable [NeZero q] [Fact (Nat.Prime q)] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "R" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local notation "ι" => algebraMap R L
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)
variable (hsep : F.Separable)
local notation "hq₁" => Nat.Prime.one_lt (Fact.out : Nat.Prime q)
local notation "divisor" => coverPrincipalFinsupp D
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)
local notation "aval" => affinePresentationValue D.zeta hz hq hsep.squarefree
local notation "b₀" => affineMonomialBasis D.zeta hz hq hsep.squarefree
local notation "e₀" => (Finsupp.single (Sum.inr 0) 1 : V)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrInitialDivMul (u v : Lˣ) : divisor (u*v) = divisor u + divisor v :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrInitialDivDiv (u v : Lˣ) : divisor (u/v) = divisor u - divisor v :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)

omit [Fact (Nat.Prime q)] in
private theorem rrInitialUnitRow_poly : denseAffineRawPolynomial (rrInitialUnitRow (K := K) (q := q)) = 1 := by
  let z : Fin q := ⟨0,NeZero.pos q⟩
  unfold denseAffineRawPolynomial
  rw [Finset.sum_eq_single z]
  · simp [rrInitialUnitRow,denseCertificatePolynomial,z]
  · intro j _ hj
    have H : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [rrInitialUnitRow,denseCertificatePolynomial,H]
  · simp

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialAmbientColumn (j : Fin q) :
    aval (denseAffineRawPolynomial (denseAffineUnitPackets j)) = b₀ j := by
  rw [denseAffineRawPolynomial_value,Finset.sum_eq_single j]
  · have E : denseCertificatePolynomial (denseAffineUnitPackets (K := K) j j) = 1 := by
      simp [denseAffineUnitPackets,denseCertificatePolynomial]
    rw [E,one_smul]
  · intro i _ hij
    have E : denseCertificatePolynomial (denseAffineUnitPackets (K := K) j i) = 0 := by
      simp [denseAffineUnitPackets,denseCertificatePolynomial,Ne.symm hij]
    rw [E,zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialChart (a : K[X][X]) :
    branchCoverMk F q a = ι (aval a) :=
  (affineChartEquiv_value D.zeta hz hq hsep.squarefree (AdjoinRoot.mk (equation F q) a)).symm

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialPacket_num (u : Fin q × Fin w → K) :
    correctionRowValue F q (originalBranchRRPacket hq₁ u).rows =
      ι (aval (denseAffineRawPolynomial (fun i k => u (i,k)))) / Y₀ := by
  have Hd : denseAffineRawPolynomial (rootedCorrectionRow ([] : List (K × ℕ)) (⟨1,hq₁⟩ : Fin q)) =
      (X : K[X][X]) := by
    rw [rootedCorrectionRow_exact]
    simp [rootedCorrectionPolynomial]
  change branchCoverMk F q (denseAffineRawPolynomial (fun i k => u (i,k))) /
    branchCoverMk F q (denseAffineRawPolynomial (rootedCorrectionRow [] (⟨1,hq₁⟩ : Fin q))) = _
  rw [rrInitialChart D hz hq hsep,Hd,
    show branchCoverMk F q (X : K[X][X]) = Y₀ from coverChartMap_y F q]

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrInitialIntegralOrders (b : R) (hb : b ≠ 0) :
    ∀ p : P, 0 ≤ coverAffinePrincipalCoeff F q (ι b) p := by
  have hb₀ : ι b ≠ 0 := (map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective R K[X] L)).mpr hb
  apply (coverAffine_integral_iff_nonnegative_orders (ι b) hb₀).mp
  exact (IsIntegralClosure.isIntegral_iff (A := R)).mpr ⟨b,rfl⟩

private noncomputable def rrInitialFiniteExp (b : R) (hb : b ≠ 0) : P →₀ ℕ :=
  (Finsupp.ofSupportFinite (coverAffinePrincipalCoeff F q (ι b))
    (finitePrincipalCoeff_support _ ((map_ne_zero_iff _
      (IsIntegralClosure.algebraMap_injective R K[X] L)).mpr hb))).mapRange Int.toNat (by simp)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrInitialFiniteExp_coeff (b : R) (hb : b ≠ 0) (p : P) :
    (rrInitialFiniteExp b hb p : ℤ) = coverAffinePrincipalCoeff F q (ι b) p :=
  Int.toNat_of_nonneg (rrInitialIntegralOrders b hb p)

include D in
omit [NeZero q] [Fact (Nat.Prime q)] in
/-- The finite ideal of the observed reduced numerator is principal
in the actual normalized affine carrier. The proof uses the same
nonnegative finite-order criterion as fractional RR membership. -/
private theorem rrInitialFiniteExp_principal (b : R) (hb : b ≠ 0) :
    effectiveAffineIdeal (rrInitialFiniteExp b hb) = Ideal.span {b} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp
  rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right hx,Ideal.mem_span_singleton]
  let g : Lˣ := Units.mk0 (ι x) ((map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective R K[X] L)).mpr hx)
  let a : Lˣ := Units.mk0 (ι b) ((map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective R K[X] L)).mpr hb)
  have he (p : P) : (rrInitialFiniteExp b hb p : ℤ) ≤ coverAffinePrincipalCoeff F q (ι x) p ↔
      0 ≤ coverAffinePrincipalCoeff F q ((g/a : Lˣ) : L) p := by
    have H := congrArg (fun z : V => z (.inl p)) (rrInitialDivDiv D g a)
    rw [sub_apply,coverPrincipalFinsupp_apply,coverPrincipalFinsupp_apply,coverPrincipalFinsupp_apply,
      coverPrincipalCoeff,coverPrincipalCoeff,coverPrincipalCoeff] at H
    change coverAffinePrincipalCoeff F q ((g/a : Lˣ) : L) p =
      coverAffinePrincipalCoeff F q (ι x) p - coverAffinePrincipalCoeff F q (ι b) p at H
    rw [rrInitialFiniteExp_coeff,H]
    omega
  rw [forall_congr' he,← coverAffine_integral_iff_nonnegative_orders _ (g/a).ne_zero,
    IsIntegralClosure.isIntegral_iff (A := R)]
  have hn : ι b ≠ 0 := a.ne_zero
  constructor
  · rintro ⟨z,hz'⟩
    refine ⟨z,?_⟩
    apply IsIntegralClosure.algebraMap_injective R K[X] L
    rw [map_mul]
    change ι z = ι x / ι b at hz'
    rw [mul_comm (ι b) (ι z)]
    exact ((eq_div_iff hn).mp hz').symm
  · rintro ⟨z,hz'⟩
    refine ⟨z,?_⟩
    change ι z = ι x / ι b
    apply (eq_div_iff hn).mpr
    rw [hz',map_mul,mul_comm]

omit [Fact (Nat.Prime q)] in
/-- Literal h·Y^j columns are an actual basis of the reduced finite
ideal, not only a generating family or a full-rank surrogate. -/
private theorem rrInitialDenseBasis_auth (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (u : Fin q × Fin w → K) (hb : aval (denseAffineRawPolynomial (fun i k => u (i,k))) ≠ 0) :
    let b := aval (denseAffineRawPolynomial (fun i k => u (i,k)))
    ∃ basis : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal (rrInitialFiniteExp b hb))),
      denseCertificateMatrix (rrReducedInitialLevel D.zeta f u).affine.finiteBasis =
        affineIdealMatrix D.zeta hz hq hsep.squarefree basis := by
  dsimp only
  let b := aval (denseAffineRawPolynomial (fun i k => u (i,k)))
  let I := effectiveAffineIdeal (rrInitialFiniteExp b hb)
  have hI : I = Ideal.span {b} := rrInitialFiniteExp_principal D b hb
  let m₀ : R →ₗ[K[X]] R :=
    { toFun := fun x => b*x
      map_add' := mul_add b
      map_smul' := fun c x => by
        simp only [Algebra.smul_def,RingHom.id_apply]
        ring }
  let m : R →ₗ[K[X]] ↥(affineIdealModule I) := m₀.codRestrict _ (fun x => by
    change b*x ∈ I
    rw [hI,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _)
  have hinj : Function.Injective m := by
    intro x y he
    exact mul_left_cancel₀ hb (congrArg Subtype.val he)
  have hsur : Function.Surjective m := by
    intro x
    have hx : (x : R) ∈ Ideal.span {b} := hI ▸ x.property
    obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨z,Subtype.ext hz'.symm⟩
  let e := LinearEquiv.ofBijective m ⟨hinj,hsur⟩
  let basis := (b₀).map e
  refine ⟨basis,?_⟩
  apply Matrix.ext
  intro i j
  rw [affineIdealMatrix,LinearMap.toMatrix_apply,Module.Basis.map_apply]
  change denseCertificatePolynomial (denseAffinePacketMul (w := w+(1+v)) f
    (fun k a => u (k,a)) (denseAffineUnitPackets j) i) = (b₀).repr (b * b₀ j) i
  have H := denseAffinePacketMul_value D.zeta hz hq hsep.squarefree f hf le_rfl
    (fun k a => u (k,a)) (denseAffineUnitPackets j)
  rw [rrInitialAmbientColumn D hz hq hsep j] at H
  rw [← H,denseAffineRawPolynomial_value,(b₀).repr_sum_self]

private theorem rrInitialScale_poly (z : K) (u : Fin w → K) :
    denseCertificatePolynomial (fun j => z*u j) = C z * denseCertificatePolynomial u := by
  ext k
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hk : k < w <;> simp [denseCertificateRead,hk]

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrInitialScale_rows (z : K) (u : Fin q → Fin w → K) :
    denseAffineRawPolynomial (fun i j => z*u i j) = C (C z) * denseAffineRawPolynomial u := by
  rw [denseAffineRawPolynomial,denseAffineRawPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rrInitialScale_poly,map_mul,mul_assoc]

local notation "ζL" => algebraMap (RatFunc K) L (coverConstant D.zeta)

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialC_value (f : Fin v → K) (u : Fin q × Fin w → K) :
    correctionRowValue F q (rrReducedInitialLevel D.zeta f u).affine.infinityCorrection.rows =
      ζL * ι (aval (denseAffineRawPolynomial (fun i k => u (i,k)))) := by
  let ψ : K[X][X] →+* L := (coverChartMap F q).comp (AdjoinRoot.mk (equation F q))
  change ψ (denseAffineRawPolynomial (fun i j => D.zeta*u (i,j))) /
    ψ (denseAffineRawPolynomial rrInitialUnitRow) = _
  rw [rrInitialUnitRow_poly,map_one,div_one,rrInitialScale_rows,map_mul]
  change coverChartMap F q (AdjoinRoot.of (equation F q) (C D.zeta)) *
    branchCoverMk F q (denseAffineRawPolynomial (fun i k => u (i,k))) = _
  rw [coverChartMap_of,rrInitialChart D hz hq hsep]
  rfl

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] in
private theorem rrInitialB_value (f : Fin v → K) (u : Fin q × Fin w → K) :
    correctionRowValue F q (rrReducedInitialLevel D.zeta f u).affine.reductionCorrection.rows =
      σ (ι (aval (denseAffineRawPolynomial (fun i k => u (i,k))))) := by
  let ψ : K[X][X] →+* L := (coverChartMap F q).comp (AdjoinRoot.mk (equation F q))
  change branchCoverMk F q (denseAffineRawPolynomial (retainedCrossDeckPacket D.zeta (fun i k => u (i,k)))) /
    ψ (denseAffineRawPolynomial rrInitialUnitRow) = _
  rw [rrInitialUnitRow_poly,map_one,div_one,rrInitialChart D hz hq hsep]
  have E := retainedCrossDeckPacket_value D hz hq hsep.squarefree (fun i k => u (i,k))
  change aval (denseAffineRawPolynomial (retainedCrossDeckPacket D.zeta (fun i k => u (i,k)))) =
    galRestrict K[X] (RatFunc K) L R σ (aval (denseAffineRawPolynomial (fun i k => u (i,k)))) at E
  rw [E,algebraMap_galRestrict_apply]

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialY_deck : σ Y₀ = ζL*Y₀ := by
  have E := coverKummerGenerator_y F q D.zeta D.zeta_pow_eq_one
  rw [coverChartMap_y] at E
  exact E

include hz in
omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rrInitialζ_nonzero : ζL ≠ 0 :=
  (map_ne_zero (algebraMap (RatFunc K) L)).mpr
    ((map_ne_zero (coverConstant (k := K))).mpr (hz.ne_zero (NeZero.ne q)))

include hz hq hsep in
omit [FiniteDimensional (RatFunc K) L] in
private theorem rrInitialReductionWord_exact (f : Fin v → K) (u : Fin q × Fin w → K)
    (r : Lˣ) (hr : (r : L) = correctionRowValue F q (originalBranchRRPacket hq₁ u).rows) :
    let A := rrReducedInitialLevel D.zeta f u
    correctionRowValue F q A.affine.infinityCorrection.rows ≠ 0 ∧
      correctionRowValue F q A.affine.reductionCorrection.rows ≠ 0 ∧
      factorFreePacketUnit (F := F) A.affine.infinityCorrection /
        factorFreePacketUnit (F := F) A.affine.reductionCorrection = initialLambdaUnit D r := by
  let h := ι (aval (denseAffineRawPolynomial (fun i k => u (i,k))))
  have hY := coverBranchCoordinate_ne_zero (q := q) D.monic
  have H : (r : L) = h/Y₀ := hr.trans (rrInitialPacket_num D hz hq hsep u)
  have hn : h ≠ 0 := by
    intro he
    exact r.ne_zero (by rw [H,he,zero_div])
  have hc : correctionRowValue F q (rrReducedInitialLevel D.zeta f u).affine.infinityCorrection.rows ≠ 0 := by
    rw [rrInitialC_value D hz hq hsep]
    exact mul_ne_zero (rrInitialζ_nonzero D hz) hn
  have hb : correctionRowValue F q (rrReducedInitialLevel D.zeta f u).affine.reductionCorrection.rows ≠ 0 := by
    rw [rrInitialB_value D hz hq hsep]
    exact (map_ne_zero σ).mpr hn
  refine ⟨hc,hb,?_⟩
  apply Units.ext
  rw [Units.val_div_eq_div_val,factorFreePacketUnit_value _ hc,factorFreePacketUnit_value _ hb,
    rrInitialC_value D hz hq hsep,rrInitialB_value D hz hq hsep]
  rw [initialLambdaUnit,Units.val_div_eq_div_val]
  simp only [coverPrincipalDeckUnits,Units.coe_map]
  change ζL*h / σ h = (r : L) / σ (r : L)
  rw [H,map_div₀,rrInitialY_deck D]
  have hfσ : σ h ≠ 0 := (map_ne_zero σ).mpr hn
  field_simp [hY,hfσ,rrInitialζ_nonzero D hz]

private theorem rrInitialReducedDiv (hs : F.Splits) (u : Fin q × Fin w → K)
    (r : Lˣ) (hr : (r : L) = correctionRowValue F q (originalBranchRRPacket hq₁ u).rows) :
    let b := aval (denseAffineRawPolynomial (fun i k => u (i,k)))
    ∃ (hb : b ≠ 0), ∀ p : P, (originalBranchRRSource D hsep + divisor r) (.inl p) =
      (rrInitialFiniteExp b hb p : ℤ) := by
  dsimp only
  let b := aval (denseAffineRawPolynomial (fun i k => u (i,k)))
  have H : (r : L) = ι b / Y₀ := hr.trans (rrInitialPacket_num D hz hq hsep u)
  have hb : b ≠ 0 := by
    intro he
    exact r.ne_zero (by rw [H,he,map_zero,zero_div])
  let h : Lˣ := Units.mk0 (ι b)
    ((map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective R K[X] L)).mpr hb)
  let Y := originalBranchRRYUnit D
  have hr' : r = h / Y := Units.ext H
  have Hraw : originalBranchRRSource D hsep =
      (d • baseInfinityPullback D hq hz - F.natDegree • e₀) + divisor Y := by
    have H := actualBranch_augmentation_principal D hq hz hs hsep
    change originalBranchRRSource D hsep -
      (d • baseInfinityPullback D hq hz - F.natDegree • e₀) = divisor Y at H
    rw [← H]
    abel
  have E : originalBranchRRSource D hsep + divisor r =
      (d • baseInfinityPullback D hq hz - F.natDegree • e₀) + divisor h := by
    rw [Hraw,hr',rrInitialDivDiv D]
    abel
  refine ⟨hb,fun p => ?_⟩
  rw [E,baseInfinityPullback_eq_all,rrInitialFiniteExp_coeff]
  simp [coverPrincipalCoeff,h,b]

local notation "cnt" => F.natDegree
local notation "cap" => (1+(q-1)*Nat.factorization F.natDegree q)
local notation "Wterm" => terminalInfinityDivisor (F := F) (q := q) F.natDegree
local notation "W₀" => retainedInfinityAt D F.natDegree 0

omit [FiniteDimensional (RatFunc K) L] in
private theorem rrInitialRawTarget_zero (hs : F.Splits) :
    lamD (originalBranchRRSource D hsep) - W₀ = 0 := by
  classical
  have E : originalBranchRRSource D hsep =
      ∑ t : F.roots.toFinset, firstRamificationLift (q := q) hsep t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) := by
    rw [originalBranchRRSource,actualBranchDivisor]
    simp only [firstRamificationLift,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
  rw [E,map_sum]
  simp only [firstRamificationLift_lambda,Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
  have H := terminalInfinityChain_normalized D cnt 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at H
  change W₀ = _ at H
  rw [H,sub_self]

private theorem rrInitialReducedTarget (hs : F.Splits) (r : Lˣ) :
    lamD (originalBranchRRSource D hsep + divisor r) - W₀ =
      divisor (initialLambdaUnit D r) := by
  rw [map_add,initialLambdaUnit_divisor]
  calc
    _ = (lamD (originalBranchRRSource D hsep) - W₀) + lamD (divisor r) := by abel
    _ = _ := by rw [rrInitialRawTarget_zero D hsep hs,zero_add]

/-- At the actual reduced initial level the generated h·Y^j basis and
ζh/σ(h) correction remove all independently supplied lattice and
infinity rows. The auxiliary target is exactly zero. -/
theorem rrReducedInitialLevel_auth (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (hs : F.Splits) (u : Fin q × Fin w → K) (r : Lˣ)
    (hr : (r : L) = correctionRowValue F q (originalBranchRRPacket hq₁ u).rows) :
    let A := rrReducedInitialLevel D.zeta f u
    let R₀ := originalBranchRRSource D hsep + divisor r
    let Z := lamD R₀ - W₀
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree A R₀
      (divisor (factorFreePacketUnit (F := F) A.affine.infinityCorrection) -
       divisor (factorFreePacketUnit (F := F) A.affine.reductionCorrection) - Z) := by
  dsimp only
  obtain ⟨hb,he⟩ := rrInitialReducedDiv D hz hq hsep hs u r hr
  obtain ⟨basis,hbasis⟩ := rrInitialDenseBasis_auth D hz hq hsep f hf u hb
  obtain ⟨hc,hbb,hword⟩ := rrInitialReductionWord_exact D hz hq hsep f u r hr
  refine ⟨⟨_,basis,hbasis,he⟩,hc,hbb,?_⟩
  have H := congrArg (coverPrincipalFinsupp D) hword
  rw [rrInitialDivDiv D] at H
  change (0 : Fin q → ℤ) =
    preparedPrincipalInfinity (_ - _ - (lamD (originalBranchRRSource D hsep + divisor r) - W₀))
  rw [H,rrInitialReducedTarget D hsep hs,sub_self]
  rfl


variable [DecidableEq K]

set_option maxHeartbeats 850000 in
include hz hq in
/-- At the success of the real first RR call, the reconstructed initial
packet succeeds in the original chosen-level solver. Both the actual
RR vector's correction and the actual chosen vector are identified;
transporting the latter packet by the inverse of the actual RR deck
word yields the original (raw) principal criterion. -/
theorem runRRThenInitial_exact (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (hs : F.Splits) (a : ℕ)
    (u : Fin q × Fin (originalBranchRRWidth (retainedDenseDegree f) d a) → K)
    (hu : solveOriginalBranchRR d a D.zeta f = some u) :
    let A := rrReducedInitialLevel D.zeta f u
    let rr := originalBranchRRPacket hq₁ u
    ∃ (packet : AffineSupportFractionPacket K q) (r : Lˣ),
      runRRThenInitial hq₁ d a D.zeta f = some (rr,packet) ∧
      (r : L) = correctionRowValue F q rr.rows ∧
      ((∀ p : CoverPrincipalPlace F q, 0 ≤ (originalBranchRRSource D hsep + divisor r + a • e₀) p)) ∧
      (∃ x, runFactorFreeRetained d D.zeta f (fun _ => A) 1 = some x ∧ x.1 = 0 ∧
        packet = factorFreeSelectedCorrection f (fun _ => A) x) ∧
      ∃ (g : Lˣ) (c : K), correctionRowValue F q packet.rows = (g : L) ∧
        divisor g = lamD (originalBranchRRSource D hsep + divisor r) - W₀ ∧
        divisor (g / initialLambdaUnit D r) = lamD (originalBranchRRSource D hsep) - W₀ ∧
        c ≠ 0 ∧ Algebra.norm (RatFunc K) (g : L) = coverConstant c := by
  dsimp only
  let A := rrReducedInitialLevel D.zeta f u
  let rr := originalBranchRRPacket hq₁ u
  have hrOut : runOriginalBranchRR hq₁ d a D.zeta f = some rr := by
    change (solveOriginalBranchRR d a D.zeta f).map (originalBranchRRPacket hq₁) = some rr
    rw [hu]
    rfl
  obtain ⟨r,hr,_,heff,_,_⟩ := runOriginalBranchRR_reduces D hz hq f hf hsep hs a hrOut
  let R₀ := originalBranchRRSource D hsep + divisor r
  let Div : ℕ → V := fun _ => R₀
  have hW (p : P) : W₀ (.inl p) = 0 :=
    (Finsupp.notMem_support_iff.mp ((retainedInfinityAntecedent_exact D cnt 0).2.2.1 p))
  have hWdeg : splitCoverDivisorDegree W₀ = 0 :=
    splitCoverDegree_infinityChain D cap Wterm (terminalInfinityDivisor_degree_zero cnt) 0
  have hchain : ∀ t, t+1 < 1 → Div t = lamD (Div (t+1)) + divisor (1 : Lˣ) :=
    fun t ht => by omega
  have Auth : ∀ t < 1, RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree A (Div t)
      (preparedS2Target D (retainedPrincipalTarget D 1 Div W₀)
        (fun _ => factorFreePacketUnit (F := F) A.affine.infinityCorrection)
        (fun _ => factorFreePacketUnit (F := F) A.affine.reductionCorrection) t) := by
    intro t ht
    obtain rfl : t = 0 := by omega
    exact rrReducedInitialLevel_auth D hz hq hsep f hf hs u r hr
  have H := runFactorFreeRetainedCorrection_exact D hz hq hsep.squarefree f hf (fun _ => A)
    1 Div W₀ hW hWdeg (fun _ => 1) hchain Auth
  dsimp only at H
  have hRun : runFactorFreeRetainedCorrection d D.zeta f (fun _ => A) 1 ≠ none := by
    intro hn
    apply (H.1.mp hn 0 (by decide)) ⟨initialLambdaUnit D r,?_⟩
    exact (rrInitialReducedTarget D hsep hs r).symm
  obtain ⟨⟨k,packet⟩,hp⟩ := Option.ne_none_iff_exists'.mp hRun
  obtain ⟨hk,⟨x,hx,hxk,hpack⟩,_,_,_,_,⟨g,hg,hdiv,c,hc,hNorm⟩,_⟩ := H.2 k packet hp
  have hk₀ : k = 0 := by omega
  have hx₀ : x.1 = 0 := hxk.trans hk₀
  rw [hk₀] at hdiv
  refine ⟨packet,r,?_,hr,heff,⟨x,hx,hx₀,hpack⟩,g,c,hg,hdiv,?_,hc,hNorm⟩
  · unfold runRRThenInitial
    rw [hu]
    change (runFactorFreeRetainedCorrection d D.zeta f (fun _ => A) 1).bind _ = _
    rw [hp]
    rfl
  · rw [rrInitialDivDiv D, hdiv]
    change (lamD R₀ - W₀) - divisor (initialLambdaUnit D r) =
      lamD (originalBranchRRSource D hsep) - W₀
    rw [rrInitialReducedTarget D hsep hs,rrInitialRawTarget_zero D hsep hs,sub_self]

include hz hq hsep in
theorem runRRThenInitial_genus_some (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (hs : F.Splits) (hlarge : 5 ≤ F.natDegree) (hq3 : 3 ≤ q) :
    ∃ out, runRRThenInitial hq₁ d (originalBranchRRGenus q (retainedDenseDegree f)) D.zeta f = some out := by
  obtain ⟨rr,hr⟩ := runOriginalBranchGenusRR_some D hz hq f hf hsep hs hlarge hq3
  change (solveOriginalBranchRR d (originalBranchRRGenus q (retainedDenseDegree f)) D.zeta f).map
    (originalBranchRRPacket hq₁) = some rr at hr
  obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨packet,_,H,_⟩ := runRRThenInitial_exact D hz hq hsep f hf hs _ u hu
  exact ⟨_,H⟩

end Geometry
end PrimeFieldFactorization.RiemannRoch
