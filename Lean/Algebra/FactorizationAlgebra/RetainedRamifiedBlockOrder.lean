module

public import FactorizationAlgebra.RetainedOffBranchBlockOrder
public import FactorizationAlgebra.RetainedMarkedCoboundaryOrder
public import FactorizationAlgebra.RetainedReachedScalarAuth

/-! Signed orders on the actual ramified fibre, and local stripping
of the same auxiliary norm word. No infinity chart is used. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.RamifiedBlockOrder
noncomputable section

open FixedCoverCoordinates (ratMap ratMap_polynomial ratMap_fraction)
open RelativeCoboundaryBlocks (block block_value)

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n : ℕ}
local notation "q" => (n+1)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "A" => E[X]
local notation "B" => CoverAffineIntegral F₀ q
local notation "L" => CoverFunctionField F₀ q
local notation "Base" => RatFunc E
local notation "P" => HeightOneSpectrum B
local notation "J" => algebraMap Base L
local notation "Gal" => L ≃ₐ[Base] L
local notation "m" => Module.finrank K E
local notation "τ" => CoefficientFrobenius.scheduled E F q
local notation "ord" => coverAffinePrincipalCoeff F₀ q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
local instance : FiniteDimensional Base L := (AdjoinRoot.powerBasis (Fact.out : Irreducible
  (coverKummerPolynomial F₀ q)).ne_zero).finite
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A Base L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Base L

variable (t : K) (hsep : (F.map (algebraMap K E)).Separable)
variable (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hp" => branchRootProof F₀ q t₀ ht
local notation "hs" => stripRootDerivative F₀ hsep t₀ ht
local notation "R" => BranchRing F₀ q t₀ hp
local notation "j" => branchFieldMap F₀ q t₀ hp
local notation "Y" => j (branchY F₀ q t₀ hp)
local notation "w" => markedAffineCenter («q» := q) hsep t₀ ht
local notation "g" => Subtype.mk (X-Polynomial.C t) (irreducible_X_sub_C t)
local notation "h" => Subtype.mk (X-Polynomial.C t₀) (irreducible_X_sub_C t₀)

omit [Fintype K] [Finite E] in
private theorem marked_linear_map :
    (((X-C t) : K[X]).map φ) = X-C t₀ := by rw [Polynomial.map_sub,map_X,map_C]

private theorem marked_factor_fixed :
    ConstantExtensionNorm.polyFrob K E ((X-C t₀) : E[X]) = X-C t₀ := by
  change (((X-C t₀) : E[X]).map (FiniteField.frobeniusAlgHom K E).toRingHom) = _
  rw [Polynomial.map_sub,map_X,map_C]
  exact congrArg (fun x : E => X-C x) ((FiniteField.frobeniusAlgHom K E).commutes t)

/-- The literal original rational mark requires precisely one
coefficient step for its linear polynomial. -/
theorem marked_factor_period :
    ConstantExtensionNorm.factorPeriod K E ((X-C t₀) : E[X]) = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (marked_factor_fixed t)

omit [Finite E] in
private theorem marked_scalar_order (C : (RatFunc K)ˣ) :
    ((q:ℕ):ℤ)*coverBaseOrder (.some g) (C : RatFunc K) =
      ord (J (ratMap φ (C : RatFunc K))) w := by
  let _ : (w).asIdeal.LiesOver (coverPolynomialPlace h).asIdeal :=
    ⟨(markedAffineCenter_under («q» := q) hsep t₀ ht).symm⟩
  let _ : Module.IsTorsionFree A L := .trans_faithfulSMul A Base L
  let _ : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  have he := (markedAffineCenter_full_fibre («q» := q) hsep t₀ ht).1
  have hc : ratMap φ (C : RatFunc K) ≠ 0 := (_root_.map_ne_zero (ratMap φ)).mpr C.ne_zero
  have hd : (h).val ∣ (g).val.map φ := (marked_linear_map (E := E) t).symm ▸ dvd_rfl
  have H := HeightOneSpectrum.valuation_liesOver L (coverPolynomialPlace h) w
    (ratMap φ (C : RatFunc K))
  rw [he,coverBaseOrder_valuation_eq_exp_neg h _ hc,
    ConstantBaseOrder.order_ratMap g h hd _ C.ne_zero,← exp_nsmul,
    ← coverAffinePrincipalCoeff_value F₀ q _ ((_root_.map_ne_zero J).mpr hc)] at H
  exact neg_injective (by simpa only [nsmul_eq_mul,mul_neg] using exp_inj.mp H)

variable (ζ : E) (hζ : IsPrimitiveRoot ζ (n+1)) (hq : ((n+1:ℕ):E) ≠ 0)
local notation "Ψ" => FinitePlaceFrobenius.pullback E F q ζ hζ hq hsep.squarefree
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one

include hζ hq in
private theorem marked_place_fixed : Ψ w = w := by
  let I := affineBaseIdeal (X-Polynomial.C t₀)
  have he : (w).asIdeal.LiesOver I :=
    ⟨(markedAffineCenter_under («q» := q) hsep t₀ ht).symm⟩
  have H : (Ψ w).asIdeal.LiesOver I := by
    simpa only [Function.iterate_one] using UpperFactorCycle.liesOver_iterate
      (F := F) («q» := q) ζ hζ hq hsep.squarefree (h).val w he 1
      (by simpa only [Function.iterate_one] using marked_factor_fixed (E := E) t)
  exact (markedAffineCenter_full_fibre («q» := q) hsep t₀ ht).2.2 _ H.over.symm

set_option maxHeartbeats 750000 in
include ζ hζ hq in
/-- Restricting the same scalar C multiplies the downstairs order by
the actual ramification index. Its full product has m identical
signed order contributions from b at the same rational mark. -/
theorem ramified_block_order (b : Lˣ) (C : (RatFunc K)ˣ)
    (hC : J (ratMap φ (C : RatFunc K)) = (block F q m b : L)) :
    ((q:ℕ):ℤ)*coverBaseOrder (.some g) (C : RatFunc K) = (m:ℤ)*ord (b : L) w := by
  have H (i : ℕ) : (Ψ : P → P)^[i] w = w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,marked_place_fixed t hsep ht ζ hζ hq]
  rw [marked_scalar_order t hsep ht,hC]
  have hw := OffBranchBlockOrder.repeated_block_order (F := F) («q» := q) ζ hζ hq hsep.squarefree 1 m b w
  simpa only [one_mul,Function.iterate_one,H,block_value,Finset.prod_range_one,pow_zero,
    RingHom.one_def,RingHom.id_apply,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hw

include hsep hζ hq in
/-- At the marked factor, the exact root of the stripped norm residue
of the retained local unit is enough to get signed order divisibility. -/
theorem ramified_dvd_of_decomposition (ζK c : K) (hζK : φ ζK = ζ) (hc : c ≠ 0)
    (a b : Lˣ) (s : ℤ) (u : Rˣ) (ha : (a : L) = j (u : R)*Y^s)
    (N : Base) (hn : Algebra.norm Base (j (u : R)) = N)
    (hd : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀/N.denom.eval t₀ = (φ c)^q)
    (hCob : τ (a : L)/(a : L) = σ (b : L)/(b : L))
    (C : (RatFunc K)ˣ) (hC : J (ratMap φ (C : RatFunc K)) = (block F q m b : L)) :
    (↑(m / ConstantExtensionNorm.factorPeriod K E ((X-Polynomial.C t₀) : E[X])):ℤ) ∣
      coverBaseOrder (.some g) (C : RatFunc K) := by
  have hdvd : ((q:ℕ):ℤ) ∣ ord (b : L) w :=
    MarkedNormCocycle.dvd_marked_order_of_coboundary (F := F) (n := n)
      t ht hsep ζ hζ ζK c hζK hc a b s u ha N hn hd hN hCob
  obtain ⟨v,hv⟩ := hdvd
  have H := ramified_block_order t hsep ht ζ hζ hq b C hC
  rw [hv,← mul_left_comm] at H
  have hq0 : ((q:ℕ):ℤ) ≠ 0 := by positivity
  rw [marked_factor_period (E := E) t,Nat.div_one]
  exact ⟨v,mul_left_cancel₀ hq0 H⟩

omit [Fintype K] [Finite E] in
private theorem all_deck_fixed (δ : Gal) : coverGaloisPlacePullback («A» := A) δ w = w :=
  (markedAffineCenter_full_fibre («q» := q) hsep t₀ ht).2.2 _
    ((coverGaloisPlacePullback_under δ w).trans (markedAffineCenter_under («q» := q) hsep t₀ ht))

omit [Fintype K] [Finite E] [IsGalois (RatFunc E) L] in
private theorem branch_coordinate : Y = coverBranchCoordinate (F := F₀) («q» := q) := by
  change j (algebraMap (Chart F₀ q) R (yCoord F₀ q)) = _
  rw [coverMarkFieldMap_on_chart,coverChartMap_y]
  rfl

set_option maxHeartbeats 750000 in
omit [Fintype K] [Finite E] in
include hsep ζ hζ in
/-- Produce the marked unit by dividing this very auxiliary norm
word by the literal Y^s. Its actual norm is the stripped target. -/
theorem strip_actual_norm (ho : Odd q) (a : Lˣ) (G : Base)
    (hG : Algebra.norm Base (a : L) = G) (s : ℤ)
    (hd : (branchNormUnitPart F₀ G s).denom.eval t₀ ≠ 0)
    (hnz : (branchNormUnitPart F₀ G s).num.eval t₀ /
      (branchNormUnitPart F₀ G s).denom.eval t₀ ≠ 0) :
    ∃ u : Rˣ, (a : L) = j (u : R)*Y^s ∧
      Algebra.norm Base (j (u : R)) = branchNormUnitPart F₀ G s := by
  classical
  let x := (a : L)/Y^s
  let N := branchNormUnitPart F₀ G s
  have hy : Y ≠ 0 := fun he => branchY_ne_zero F₀ q t₀ hp hs
    (branchFieldMap_injective F₀ q t₀ hp (he.trans (map_zero _).symm))
  have hx : x ≠ 0 := div_ne_zero a.ne_zero (zpow_ne_zero _ hy)
  have hyN : Algebra.norm Base Y = coverRadicand F₀ := by
    rw [branch_coordinate t ht,show Algebra.norm Base (coverBranchCoordinate (F := F₀) («q» := q)) =
      (-1)^q * -(coverRadicand F₀) from norm_root_X_pow_sub_C (Nat.succ_ne_zero n),
      ho.neg_one_pow,neg_mul_neg,one_mul]
  have hxN : Algebra.norm Base x = N := by
    unfold x N branchNormUnitPart
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,hG,hyN,div_eq_mul_inv]
  obtain ⟨u,hu,_⟩ := ReachedScalarAuth.regular_base_unit (n := n) t₀ ht N hd hnz
  have hv : (w).valuation L (J N) = 1 := by
    change (branchGlobalPlace F₀ q t₀ hp ht hs).valuation L (J N) = 1
    rw [branchGlobalValuation_eq_strip F₀ q hsep t₀ ht]
    have H := (branchValuation_of_signedUnit F₀ q t₀ hp ht hs (J N) 0 u (by
      rw [zpow_zero,mul_one]; exact hu)).1
    change stripMarkValuation F₀ q hsep t₀ ht (J N) = exp (-(0:ℤ)) at H
    simpa only [neg_zero,exp_zero] using H
  have hvx := congrArg (fun y : Base => (w).valuation L (J y)) hxN
  change (w).valuation L (J (Algebra.norm Base x)) = (w).valuation L (J N) at hvx
  rw [Algebra.norm_eq_prod_automorphisms,map_prod,hv] at hvx
  simp_rw [coverGaloisPlacePullback_valuation («A» := A),all_deck_fixed t hsep ht] at hvx
  have hCard := (IsGalois.card_aut_eq_finrank Base L).trans
    (coverKummer_galois_degree F₀ (Nat.succ_ne_zero n) Fact.out ζ hζ).2
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card,hCard] at hvx
  have H := congrArg WithZero.log hvx
  rw [log_pow,log_one,Int.nsmul_eq_mul] at H
  have hq0 : ((q:ℕ):ℤ) ≠ 0 := by positivity
  have hh : WithZero.log ((w).valuation L x) = 0 := (mul_eq_zero.mp H).resolve_left hq0
  have hV : (w).valuation L x = 1 := by
    rw [← exp_log ((_root_.map_ne_zero ((w).valuation L)).mpr hx),hh,exp_zero]
  have hVal : stripMarkValuation F₀ q hsep t₀ ht x = 1 := by
    rw [← branchGlobalValuation_eq_strip F₀ q hsep t₀ ht]
    exact hV
  obtain ⟨v,hv',_⟩ := branchValue_of_valuation_one F₀ q t₀ hp ht hs x hx hVal
  refine ⟨v,(div_eq_iff (zpow_ne_zero _ hy)).mp hv',?_⟩
  rw [← hv',hxN]

omit [Fintype K] [Finite E] in
private theorem regular_map (P₀ : RatFunc K) (c : K)
    (hd : P₀.denom.eval t ≠ 0) (hr : P₀.num.eval t/P₀.denom.eval t = c) :
    let N := ratMap φ P₀
    N.denom.eval t₀ ≠ 0 ∧ N.num.eval t₀/N.denom.eval t₀ = φ c := by
  let N := ratMap φ P₀
  let p := P₀.num.map φ
  let d := P₀.denom.map φ
  have H : N = algebraMap E[X] Base p/algebraMap E[X] Base d := by
    calc
      _ = ratMap φ (algebraMap K[X] (RatFunc K) P₀.num /
          algebraMap K[X] (RatFunc K) P₀.denom) := congrArg (ratMap φ) P₀.num_div_denom.symm
      _ = _ := ratMap_fraction φ _ _
  have ep : p.eval t₀ = φ (P₀.num.eval t) := Polynomial.eval_map_apply φ t
  have ed : d.eval t₀ = φ (P₀.denom.eval t) := Polynomial.eval_map_apply φ t
  have hd' : d.eval t₀ ≠ 0 := ed.symm ▸ (_root_.map_ne_zero φ).mpr hd
  have hdiv : N.denom ∣ d := H.symm ▸ RatFunc.denom_div_dvd p d
  have hD : N.denom.eval t₀ ≠ 0 := by
    obtain ⟨a,ha⟩ := hdiv
    exact fun h0 => hd' (by rw [ha,eval_mul,h0,zero_mul])
  have hd0 : d ≠ 0 := fun h0 => hd' (h0 ▸ eval_zero)
  have hc := (RatFunc.num_mul_eq_mul_denom_iff hd0).mpr H
  refine ⟨hD,?_⟩
  calc
    _ = p.eval t₀/d.eval t₀ := (div_eq_div_iff hD hd').mpr
      (by simpa only [eval_mul] using congrArg (eval t₀) hc)
    _ = φ c := by rw [ep,ed,← map_div₀,hr]

include hsep ht hζ hq in
/-- At the same issued scalar target G, the old regularity and a root
of its actual stripped residue suffice. The auxiliary unit is
produced from the norm of the same word a, rather than supplied. -/
theorem ramified_dvd_order (ho : Odd q) (ζK c : K) (hζK : φ ζK = ζ) (hc : c ≠ 0)
    (a b : Lˣ) (G : RatFunc K) (s : ℤ)
    (hG : Algebra.norm Base (a : L) = ratMap φ G)
    (hd : (branchNormUnitPart F G s).denom.eval t ≠ 0)
    (hr : (branchNormUnitPart F G s).num.eval t/(branchNormUnitPart F G s).denom.eval t = c^q)
    (hCob : τ (a : L)/(a : L) = σ (b : L)/(b : L))
    (C : (RatFunc K)ˣ) (hC : J (ratMap φ (C : RatFunc K)) = (block F q m b : L)) :
    (↑(m / ConstantExtensionNorm.factorPeriod K E ((X-Polynomial.C t₀) : E[X])):ℤ) ∣
      coverBaseOrder (.some g) (C : RatFunc K) := by
  have H : ratMap φ (branchNormUnitPart F G s) = branchNormUnitPart F₀ (ratMap φ G) s := by
    unfold branchNormUnitPart
    have H' : ratMap φ (coverRadicand F) = coverRadicand F₀ := ratMap_polynomial φ F
    rw [map_div₀,map_zpow₀,H']
  obtain ⟨hD,hR⟩ := regular_map (E := E) t (branchNormUnitPart F G s) (c^q) hd hr
  change (ratMap φ (branchNormUnitPart F G s)).denom.eval t₀ ≠ 0 at hD
  change (ratMap φ (branchNormUnitPart F G s)).num.eval t₀ /
    (ratMap φ (branchNormUnitPart F G s)).denom.eval t₀ = φ (c^q) at hR
  rw [H] at hD hR
  rw [map_pow] at hR
  obtain ⟨u,ha,hU⟩ := strip_actual_norm t hsep ht ζ hζ ho a (ratMap φ G) hG s hD
    (hR.symm ▸ pow_ne_zero _ ((_root_.map_ne_zero φ).mpr hc))
  exact ramified_dvd_of_decomposition t hsep ht ζ hζ hq ζK c hζK hc a b s u ha
    _ hU hD hR hCob C hC

end
end PrimeFieldFactorization.RiemannRoch.RamifiedBlockOrder
