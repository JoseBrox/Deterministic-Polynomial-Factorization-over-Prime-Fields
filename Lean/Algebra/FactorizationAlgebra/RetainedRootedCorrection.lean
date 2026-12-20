module

public import FactorizationAlgebra.RetainedMergedMarkPacket

/-! Literal nonneutral C/B acquisition for products of signed marked base
factors and the original deck-sensitive coordinate Y. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}

structure RootedCorrectionData (K : Type) (q : ℕ) where
  positive : List (K × ℕ)
  negative : List (K × ℕ)
  numY : Fin q
  denY : Fin q

/-- Split signed coefficients literally, without any root or divisor
search. Repeated factors need not be cancelled before compilation. -/
def RootedCorrectionData.ofSigned (l : List (K × ℤ)) (u v : Fin q) : RootedCorrectionData K q :=
  ⟨l.map (fun a => (a.1,a.2.toNat)),l.map (fun a => (a.1,(-a.2).toNat)),u,v⟩

def rootedCorrectionRow (l : List (K × ℕ)) (u : Fin q) :
    Fin q → DenseMaskRow K (mergedMarkWidth l) :=
  fun i => if i = u then denseMergedMarkCoordinate (0 : Fin 1) l else 0

def RootedCorrectionData.packet (a : RootedCorrectionData K q) : AffineSupportFractionPacket K q :=
  ⟨mergedMarkWidth a.positive,mergedMarkWidth a.negative,
    rootedCorrectionRow a.positive a.numY,rootedCorrectionRow a.negative a.denY⟩

def RootedCorrectionData.infinityOrder (a : RootedCorrectionData K q) (d : ℕ) : ℤ :=
  ((a.negative.map Prod.snd).sum : ℤ) + (d : ℤ) * a.denY.val -
    (((a.positive.map Prod.snd).sum : ℤ) + (d : ℤ) * a.numY.val)

def RootedCorrectionData.infinityLead (a : RootedCorrectionData K q) (ζ : K) (j : Fin q) : K :=
  (ζ⁻¹ ^ j.val) ^ a.numY.val / (ζ⁻¹ ^ j.val) ^ a.denY.val

noncomputable def rootedCorrectionPolynomial (l : List (K × ℕ)) : K[X] :=
  (l.map (fun a => (X-C a.1)^a.2)).prod

private theorem rootedCorrectionPolynomial_exact (l : List (K × ℕ)) :
    denseCertificatePolynomial (denseMergedMarkCoordinate (0 : Fin 1) l) =
      rootedCorrectionPolynomial l := by
  rw [denseMergedMarkCoordinate_exact]
  induction l with
  | nil => simp [mergedMarkCoordinatePoly,rootedCorrectionPolynomial]
  | cons a l ih =>
    change mergedMarkLinearPower (0 : Fin 1) a * mergedMarkCoordinatePoly 0 l =
      (X-C a.1)^a.2 * rootedCorrectionPolynomial l
    rw [ih]
    simp [mergedMarkLinearPower,markedLevelExponent,Nat.mod_one]

theorem rootedCorrectionRow_exact (l : List (K × ℕ)) (u : Fin q) :
    denseAffineRawPolynomial (rootedCorrectionRow l u) = C (rootedCorrectionPolynomial l) * X^u.val := by
  rw [denseAffineRawPolynomial,Finset.sum_eq_single u]
  · simp [rootedCorrectionRow,rootedCorrectionPolynomial_exact]
  · intro j _ hj
    simp [rootedCorrectionRow,hj,denseCertificatePolynomial]
  · simp

theorem rootedCorrectionPolynomial_monic (l : List (K × ℕ)) :
    (rootedCorrectionPolynomial l).Monic := by
  induction l with
  | nil => simp [rootedCorrectionPolynomial]
  | cons a l ih =>
    change ((X-C a.1)^a.2 * rootedCorrectionPolynomial l).Monic
    exact ((monic_X_sub_C a.1).pow _).mul ih

theorem rootedCorrectionPolynomial_degree (l : List (K × ℕ)) :
    (rootedCorrectionPolynomial l).natDegree = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [rootedCorrectionPolynomial]
  | cons a l ih =>
    change ((X-C a.1)^a.2 * rootedCorrectionPolynomial l).natDegree = a.2 + (l.map Prod.snd).sum
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (rootedCorrectionPolynomial_monic l).ne_zero,
      natDegree_pow,natDegree_X_sub_C,mul_one,ih]

section FieldValue
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "L" => CoverFunctionField F q
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)
local notation "cp" => coverPolynomial F q

omit [NeZero q] in
private theorem rootedCorrectionTerm_value (l : List (K × ℕ)) (u : Fin q) :
    branchCoverMk F q (denseAffineRawPolynomial (rootedCorrectionRow l u)) =
      cp (rootedCorrectionPolynomial l) * Y₀ ^ u.val := by
  let ψ : K[X][X] →+* L := (coverChartMap F q).comp (AdjoinRoot.mk (equation F q))
  rw [rootedCorrectionRow_exact]
  change ψ (C (rootedCorrectionPolynomial l) * X^u.val) = _
  rw [map_mul,map_pow]
  change coverChartMap F q (AdjoinRoot.of (equation F q) (rootedCorrectionPolynomial l)) *
    (coverChartMap F q (yCoord F q))^u.val = _
  rw [coverChartMap_of,coverChartMap_y]
  rfl

omit [NeZero q] in
theorem rootedCorrectionPacket_value (a : RootedCorrectionData K q) :
    correctionRowValue F q a.packet.rows =
      (cp (rootedCorrectionPolynomial a.positive) * Y₀ ^ a.numY.val) /
        (cp (rootedCorrectionPolynomial a.negative) * Y₀ ^ a.denY.val) := by
  change branchCoverMk F q (denseAffineRawPolynomial (rootedCorrectionRow a.positive a.numY)) /
    branchCoverMk F q (denseAffineRawPolynomial (rootedCorrectionRow a.negative a.denY)) = _
  rw [rootedCorrectionTerm_value,rootedCorrectionTerm_value]

theorem rootedCorrectionPacket_ne_zero (hm : F.Monic) (a : RootedCorrectionData K q) :
    correctionRowValue F q a.packet.rows ≠ 0 := by
  rw [rootedCorrectionPacket_value]
  have hY := coverBranchCoordinate_ne_zero (q := q) hm
  exact div_ne_zero (mul_ne_zero (basePolynomial_map_ne_zero (rootedCorrectionPolynomial_monic _).ne_zero)
      (pow_ne_zero _ hY))
    (mul_ne_zero (basePolynomial_map_ne_zero (rootedCorrectionPolynomial_monic _).ne_zero)
      (pow_ne_zero _ hY))

end FieldValue

section Infinity
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "L" => CoverFunctionField F q
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)

private theorem rootedPowerSeries_lead (s : PowerSeries K) (h : s.constantCoeff ≠ 0) :
    (infinityPS s).leadingCoeff = s.constantCoeff := by
  have hn : s ≠ 0 := fun h0 => h (by simp [h0])
  have ho : s.order = 0 := by
    by_contra h0
    exact h (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h0)
  rw [HahnSeries.leadingCoeff_eq,laurent_order_of_powerSeries s hn,ho]
  rw [ENat.toNat_zero,← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0

private theorem rootedInfinityPoly_lead (p : K[X]) (hp : p.Monic) :
    (infinityPolynomialMap p).leadingCoeff = 1 := by
  have hc : (p.reverse : PowerSeries K).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe,coeff_zero_reverse,hp.leadingCoeff]
  rw [infinityPolynomialMap_reverse,HahnSeries.leadingCoeff_mul,
    rootedPowerSeries_lead _ (by rw [hc]; exact one_ne_zero),hc,HahnSeries.leadingCoeff_of_single,mul_one]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem rootedInfinityY_exact (D : SplitKummerInfinityData F q d) (j : Fin q) :
    (infinityY D j).order = -(d : ℤ) ∧ (infinityY D j).leadingCoeff = D.zeta⁻¹ ^ j.val := by
  let s := infinitySheet D.S D.alpha j
  have hζ : D.zeta ≠ 0 := by
    intro h
    simpa [h,zero_pow (NeZero.ne q)] using D.zeta_pow_eq_one
  have hc : s.constantCoeff = D.zeta⁻¹ ^ j.val := by
    simp [s,infinitySheet,D.constant_eq,D.sheet_eq]
  have hs : s.constantCoeff ≠ 0 := hc ▸ pow_ne_zero _ (inv_ne_zero hζ)
  have hn : s ≠ 0 := fun h => hs (by simp [h])
  have hN : infinityPS s ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hn
  have ho : s.order = 0 := by
    by_contra h0
    exact hs (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h0)
  constructor
  · rw [infinityY,HahnSeries.order_mul (infinityMonomial_ne_zero _) hN,
      HahnSeries.order_single one_ne_zero,laurent_order_of_powerSeries s hn,ho]
    simp
  · rw [infinityY,HahnSeries.leadingCoeff_mul,rootedPowerSeries_lead s hs,hc,
      HahnSeries.leadingCoeff_of_single,one_mul]

private theorem rootedLaurentLeading_pow (x : LaurentSeries K) (n : ℕ) :
    (x^n).leadingCoeff = x.leadingCoeff^n := by
  induction n with
  | zero => simp [HahnSeries.leadingCoeff_one]
  | succ n ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,ih,pow_succ]

private theorem rootedInfinityTerm_exact (D : SplitKummerInfinityData F q d)
    (j : Fin q) (l : List (K × ℕ)) (u : Fin q) :
    let x := infinityPolynomialMap (rootedCorrectionPolynomial l) * infinityY D j ^ u.val
    x ≠ 0 ∧ x.order = -(((l.map Prod.snd).sum : ℤ) + (d : ℤ) * u.val) ∧
      x.leadingCoeff = (D.zeta⁻¹ ^ j.val)^u.val := by
  let p := rootedCorrectionPolynomial l
  have hm : p.Monic := rootedCorrectionPolynomial_monic l
  have hp := (map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hm.ne_zero
  have hY : infinityY D j ≠ 0 := by
    rw [← coverInfinityMap_y]
    exact (map_ne_zero_iff _ (coverInfinityMap_injective D j)).mpr (coverBranchCoordinate_ne_zero D.monic)
  have H := rootedInfinityY_exact D j
  dsimp only
  refine ⟨mul_ne_zero hp (pow_ne_zero _ hY),?_,?_⟩
  · rw [HahnSeries.order_mul hp (pow_ne_zero _ hY),infinityPolynomialMap_order _ hm.ne_zero,
      rootedCorrectionPolynomial_degree,HahnSeries.order_pow,H.1,nsmul_eq_mul]
    ring
  · rw [HahnSeries.leadingCoeff_mul,rootedInfinityPoly_lead _ hm,rootedLaurentLeading_pow,H.2,one_mul]

/-- Computed signed infinity order and first nonzero Laurent coefficient
of the very same represented fraction, on every named sheet. -/
theorem rootedCorrectionInfinity_exact (D : SplitKummerInfinityData F q d)
    (a : RootedCorrectionData K q) (j : Fin q) :
    let u := coverInfinityMap D j (correctionRowValue F q a.packet.rows)
    u.order = a.infinityOrder d ∧ u.leadingCoeff = a.infinityLead D.zeta j := by
  dsimp only
  simp only [rootedCorrectionPacket_value,map_div₀,map_mul,map_pow,coverPolynomial,
    coverInfinityMap_of,infinityRatFuncMap_ofPolynomial,coverBranchCoordinate,coverInfinityMap_y]
  change ((infinityPolynomialMap (rootedCorrectionPolynomial a.positive) * infinityY D j^a.numY.val) /
    (infinityPolynomialMap (rootedCorrectionPolynomial a.negative) * infinityY D j^a.denY.val)).order = _ ∧
    ((infinityPolynomialMap (rootedCorrectionPolynomial a.positive) * infinityY D j^a.numY.val) /
    (infinityPolynomialMap (rootedCorrectionPolynomial a.negative) * infinityY D j^a.denY.val)).leadingCoeff = _
  let x := infinityPolynomialMap (rootedCorrectionPolynomial a.positive) * infinityY D j^a.numY.val
  let y := infinityPolynomialMap (rootedCorrectionPolynomial a.negative) * infinityY D j^a.denY.val
  have hx := rootedInfinityTerm_exact D j a.positive a.numY
  have hy := rootedInfinityTerm_exact D j a.negative a.denY
  dsimp only at hx hy
  have E : x / y * y = x := div_mul_cancel₀ _ hy.1
  change (x/y).order = _ ∧ (x/y).leadingCoeff = _
  constructor
  · have H := congrArg HahnSeries.order E
    rw [HahnSeries.order_mul (div_ne_zero hx.1 hy.1) hy.1] at H
    change (x/y).order + y.order = x.order at H
    rw [show y.order = _ from hy.2.1,show x.order = _ from hx.2.1] at H
    dsimp [RootedCorrectionData.infinityOrder]
    omega
  · have H := congrArg HahnSeries.leadingCoeff E
    rw [HahnSeries.leadingCoeff_mul] at H
    change (x/y).leadingCoeff * y.leadingCoeff = x.leadingCoeff at H
    rw [show y.leadingCoeff = _ from hy.2.2,show x.leadingCoeff = _ from hx.2.2] at H
    apply (eq_div_iff _).mpr H
    exact fun h => hy.1 (HahnSeries.leadingCoeff_eq_zero.mp (hy.2.2.trans h))

end Infinity

section Finite
variable [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)
local notation "cp" => coverPolynomial F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

private noncomputable def rootedBaseAtom (t : K) : Lˣ :=
  Units.mk0 (cp (X-C t)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))

private noncomputable def rootedBaseList : List (K × ℕ) → Lˣ
  | [] => 1
  | a :: l => (rootedBaseAtom (F := F) (q := q) a.1)^a.2 * rootedBaseList l

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rootedBaseList_value (l : List (K × ℕ)) :
    ((rootedBaseList (F := F) (q := q) l : Lˣ) : L) = cp (rootedCorrectionPolynomial l) := by
  let κ : K[X] →+* L := (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))
  change ((rootedBaseList l : Lˣ) : L) = κ (rootedCorrectionPolynomial l)
  induction l with
  | nil => simp [rootedBaseList,rootedCorrectionPolynomial]
  | cons a l ih =>
    change κ (X-C a.1)^a.2 * (rootedBaseList l : Lˣ).val =
      κ ((X-C a.1)^a.2 * rootedCorrectionPolynomial l)
    rw [ih,map_mul,map_pow]

omit [DecidableEq K] [NeZero q] in
private theorem rootedPrincipal_mul (D : SplitKummerInfinityData F q d) (u v : Lˣ) :
    coverPrincipalFinsupp D (u*v) = coverPrincipalFinsupp D u + coverPrincipalFinsupp D v :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)

omit [DecidableEq K] [NeZero q] in
private theorem rootedPrincipal_div (D : SplitKummerInfinityData F q d) (u v : Lˣ) :
    coverPrincipalFinsupp D (u/v) = coverPrincipalFinsupp D u - coverPrincipalFinsupp D v :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)

omit [DecidableEq K] [NeZero q] in
private theorem rootedPrincipal_pow (D : SplitKummerInfinityData F q d) (u : Lˣ) (n : ℕ) :
    coverPrincipalFinsupp D (u^n) = n • coverPrincipalFinsupp D u :=
  congrArg Multiplicative.toAdd (map_pow (coverPrincipalFinsuppHom D) u n)

noncomputable def rootedFiniteBaseOrder (l : List (K × ℕ)) (p : P) : ℤ := by
  classical
  exact (l.map fun a => if p.asIdeal.under K[X] = affineBaseIdeal (X-C a.1)
    then (q : ℤ) * a.2 else 0).sum

omit [DecidableEq K] in
private theorem rootedBaseAtom_affine (D : SplitKummerInfinityData F q d)
    (hsep : F.Separable) (t : K) (ht : F.IsRoot t) (p : P) :
    let a := rootedBaseAtom (F := F) (q := q) t
    have := Classical.propDecidable
    coverPrincipalFinsupp D a (.inl p) =
      if p.asIdeal.under K[X] = affineBaseIdeal (X-C t) then (q : ℤ) else 0 := by
  classical
  dsimp only
  rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff]
  change coverAffinePrincipalCoeff F q (cp (X-C t)) p = _
  rw [markedLinear_affine_pullback hsep t ht]
  have E : p = markedAffineCenter (q := q) hsep t ht ↔
      p.asIdeal.under K[X] = affineBaseIdeal (X-C t) :=
    ⟨fun h => h ▸ markedAffineCenter_under hsep t ht,
      (markedAffineCenter_full_fibre hsep t ht).2.2 p⟩
  rw [E]

omit [DecidableEq K] in
private theorem rootedBaseList_affine (D : SplitKummerInfinityData F q d)
    (hsep : F.Separable) (l : List (K × ℕ)) (hroot : ∀ a ∈ l, F.IsRoot a.1) (p : P) :
    coverPrincipalFinsupp D (rootedBaseList l) (.inl p) = rootedFiniteBaseOrder l p := by
  classical
  induction l with
  | nil =>
    have H := congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    change coverPrincipalFinsupp D 1 = 0 at H
    rw [rootedBaseList,H]
    rfl
  | cons a l ih =>
    rw [rootedBaseList,rootedPrincipal_mul,rootedPrincipal_pow,add_apply,smul_apply,
      rootedBaseAtom_affine D hsep a.1 (hroot a (by simp))]
    rw [ih (fun b hb => hroot b (List.mem_cons_of_mem _ hb))]
    unfold rootedFiniteBaseOrder
    rw [List.map_cons,List.sum_cons]
    split_ifs <;> simp [mul_comm]

omit [DecidableEq K] in
/-- Every finite order is accounted for: the Y-part contributes the
actual split branch divisor; the signed base factors contribute precisely
at the corresponding upstairs primes. No supplied valuation data. -/
theorem rootedCorrectionFinite_exact (D : SplitKummerInfinityData F q d)
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hsep : F.Separable) (hs : F.Splits)
    (a : RootedCorrectionData K q) (hp : ∀ x ∈ a.positive, F.IsRoot x.1)
    (hn : ∀ x ∈ a.negative, F.IsRoot x.1) (p : P) :
    coverPrincipalFinsupp D (factorFreePacketUnit (F := F) a.packet) (.inl p) =
      ((a.numY.val : ℤ) - a.denY.val) * actualBranchDivisor (q := q) D.monic hsep (.inl p) +
        rootedFiniteBaseOrder a.positive p - rootedFiniteBaseOrder a.negative p := by
  let Y : Lˣ := Units.mk0 Y₀ (coverBranchCoordinate_ne_zero D.monic)
  have he : factorFreePacketUnit (F := F) a.packet =
      (rootedBaseList a.positive * Y^a.numY.val) / (rootedBaseList a.negative * Y^a.denY.val) := by
    apply Units.ext
    rw [factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic a),
      rootedCorrectionPacket_value,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,
      rootedBaseList_value,rootedBaseList_value,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    rfl
  have hY : coverPrincipalFinsupp D Y (.inl p) = actualBranchDivisor (q := q) D.monic hsep (.inl p) := by
    have H := coverBranchCoordinate_divisor D hq hz hs hsep
    change coverPrincipalFinsupp D Y = _ at H
    rw [H,baseInfinityPullback_eq_all,sub_apply,smul_apply,infinityDivisorOfSheets_affine,smul_zero,sub_zero]
  rw [he,rootedPrincipal_div,rootedPrincipal_mul,rootedPrincipal_mul,rootedPrincipal_pow,
    rootedPrincipal_pow,sub_apply,add_apply,add_apply,smul_apply,smul_apply,hY,
    rootedBaseList_affine D hsep a.positive hp,rootedBaseList_affine D hsep a.negative hn]
  simp only [nsmul_eq_mul]
  ring

def RootedCorrectionData.markedOrder (a : RootedCorrectionData K q) (t : K) : ℤ :=
  let weigh (l : List (K × ℕ)) :=
    (l.map fun x => if x.1 = t then (q : ℤ) * x.2 else 0).sum
  (a.numY.val : ℤ) - a.denY.val + weigh a.positive - weigh a.negative

omit [DecidableEq K] in
private theorem rootedBaseLinear_span_faithful (s t : K) :
    affineBaseIdeal (X-C s) = affineBaseIdeal (X-C t) ↔ s = t := by
  constructor
  · intro E
    have H := Polynomial.eq_of_monic_of_associated (monic_X_sub_C s) (monic_X_sub_C t)
      (Ideal.span_singleton_eq_span_singleton.mp E)
    simpa [coeff_sub,coeff_C] using congrArg (fun p : K[X] => p.coeff 0) H
  · rintro rfl
    rfl

omit [DecidableEq K] in
private theorem rootedBranchDivisor_at (hm : F.Monic) (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    actualBranchDivisor (q := q) hm hsep (.inl (markedAffineCenter hsep t ht)) = 1 := by
  classical
  let a : F.roots.toFinset := ⟨t,Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩
  rw [actualBranchDivisor,sum_apply,Finset.sum_eq_single a]
  · suffices H : (markedAffineCenter (q := q) hsep a.val
       ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp a.property))) = markedAffineCenter hsep t ht by
      rw [H,Finsupp.single_eq_same]
    rfl
  · intro b _ hb
    apply Finsupp.single_eq_of_ne
    intro h
    have h' := congrArg (fun p : P => p.asIdeal.under K[X]) (Sum.inl_injective h)
    rw [markedAffineCenter_under,markedAffineCenter_under] at h'
    exact hb (Subtype.ext ((rootedBaseLinear_span_faithful t b.val).mp h').symm)
  · simp

private theorem rootedFiniteBaseOrder_at (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (l : List (K × ℕ)) :
    rootedFiniteBaseOrder l (markedAffineCenter (q := q) hsep t ht) =
      (l.map fun x => if x.1 = t then (q : ℤ) * x.2 else 0).sum := by
  classical
  unfold rootedFiniteBaseOrder
  congr 1
  apply List.map_congr_left
  intro x _
  rw [markedAffineCenter_under]
  by_cases h : x.1 = t
  · rw [ite_eq_left ((rootedBaseLinear_span_faithful t x.1).mpr h.symm),ite_eq_left h]
  · exact (ite_eq_right (fun E => h ((rootedBaseLinear_span_faithful t x.1).mp E).symm)).trans
      (ite_eq_right h).symm

/-- Executable signed order at each original ramified mark, including
cancellation of numerator and denominator occurrences. -/
theorem rootedCorrectionMarkedOrder_exact (D : SplitKummerInfinityData F q d)
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hsep : F.Separable) (hs : F.Splits)
    (a : RootedCorrectionData K q) (hp : ∀ x ∈ a.positive, F.IsRoot x.1)
    (hn : ∀ x ∈ a.negative, F.IsRoot x.1) (t : K) (ht : F.IsRoot t) :
    coverPrincipalFinsupp D (factorFreePacketUnit (F := F) a.packet)
      (.inl (markedAffineCenter (q := q) hsep t ht)) = a.markedOrder t := by
  rw [rootedCorrectionFinite_exact D hz hq hsep hs a hp hn,rootedBranchDivisor_at,mul_one,
    rootedFiniteBaseOrder_at,rootedFiniteBaseOrder_at]
  rfl

end Finite

section Retained
variable [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- No separately supplied order vector for these actual C/B
fractions: both vectors are computed by the correction compiler. -/
def rootedMergedMarkLevel (l : List (K × ℕ)) (d N s : ℕ)
    (inf last : Fin q → ℤ) (C B : RootedCorrectionData K q) : RetainedFactorFreeLevel K q :=
  mergedMarkLevelPacket l N s inf last (fun _ => C.infinityOrder d)
    (fun _ => B.infinityOrder d) C.packet B.packet

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hsep : F.Separable)

omit [DecidableEq K] in
private theorem rootedCorrectionInfinity_principal (a : RootedCorrectionData K q) (j : Fin q) :
    coverPrincipalFinsupp D (factorFreePacketUnit (F := F) a.packet) (.inr j) =
      a.infinityOrder d := by
  rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,
    factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic a)]
  exact (rootedCorrectionInfinity_exact D a j).1

theorem rootedMergedMarkLevel_auth (l : List (K × ℕ))
    (hroot : ∀ a ∈ l, F.IsRoot a.1) (hnd : (l.map Prod.fst).Nodup)
    (N s : ℕ) (inf last : Fin q → ℤ) (C B : ℕ → RootedCorrectionData K q)
    (Div : ℕ → SplitCoverDivisor F q) (hDiv : Div s = mergedMarkDivisor hsep l hroot inf) :
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree
      (rootedMergedMarkLevel l d N s inf last (C s) (B s)) (Div s)
      (preparedS2Target D (retainedPrincipalTarget D N Div (infinityDivisorOfSheets last))
        (fun i => factorFreePacketUnit (F := F) (C i).packet)
        (fun i => factorFreePacketUnit (F := F) (B i).packet) s) := by
  exact mergedMarkLevelPacket_auth hsep l hroot D hz hq hnd N s inf last
    (fun _ => (C s).infinityOrder d) (fun _ => (B s).infinityOrder d)
    (fun i => (C i).packet) (fun i => (B i).packet) Div hDiv
    (rootedCorrectionPacket_ne_zero D.monic _) (rootedCorrectionPacket_ne_zero D.monic _)
    (fun j => (rootedCorrectionInfinity_principal D _ j).symm)
    (fun j => (rootedCorrectionInfinity_principal D _ j).symm)

end Retained
end PrimeFieldFactorization.RiemannRoch
