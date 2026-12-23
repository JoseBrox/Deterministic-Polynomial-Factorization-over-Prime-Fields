module

public import FactorizationAlgebra.RetainedFinishedFieldHandoff
public import FactorizationAlgebra.RetainedReverseNorm
public import FactorizationAlgebra.RetainedMarkedNormGluing

/-! Regularity for the actual reached normalization on the
embedded selected branch, not for a second supplied target. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff

noncomputable section

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K']
variable {n d s u : ℕ} {F : K'[X]}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial
local notation "B" => RatFunc K'
local notation "L" => CoverFunctionField F Q
local notation "A" => CoverAffineIntegral F Q
local notation "P" => HeightOneSpectrum A
local notation "V" => SplitCoverDivisor F Q
local notation "ord" => coverAffinePrincipalCoeff F Q
local notation "dec" => DenseRefreshMod.read

omit [DecidableEq K'] in
private theorem regularFraction (G : B) (p l : K'[X]) (t : K')
    (hr : G = algebraMap K'[X] B p / algebraMap K'[X] B l)
    (hl : l.eval t ≠ 0) :
    G.denom.eval t ≠ 0 ∧ G.num.eval t / G.denom.eval t = p.eval t / l.eval t := by
  have hdvd : G.denom ∣ l := hr.symm ▸ RatFunc.denom_div_dvd p l
  have hden : G.denom.eval t ≠ 0 := by
    intro hzero
    obtain ⟨c,hc⟩ := hdvd
    exact hl (by rw [hc,eval_mul,hzero,zero_mul])
  have hl₀ : algebraMap K'[X] B l ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hl (h ▸ eval_zero))
  have hd₀ := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
  have hcross : G.num * l = p * G.denom := RatFunc.algebraMap_injective K' (by
    rw [map_mul,map_mul]
    apply (div_eq_div_iff hd₀ hl₀).mp
    rw [RatFunc.num_div_denom,hr])
  refine ⟨hden,(div_eq_div_iff hden hl).mpr ?_⟩
  simpa only [eval_mul] using congrArg (eval t) hcross

omit [DecidableEq K'] in
/-- The selected Hasse normalization follows from the literal formula
for the emitted target. Its proof uses no second read. -/
theorem selected_unit_of_formula (hs : F.Separable) (t : K') (ht : F.IsRoot t)
    (r : ℕ) (j : K'[X]) (hj : j.eval t ≠ 0) (target : DenseMaskRow K' u)
    (hTarget : φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r) :
    let G := branchNormUnitPart F (algebraMap K'[X] B (φ target)) (r : ℤ)
    G.denom.eval t ≠ 0 ∧ G.num.eval t / G.denom.eval t = 1 := by
  obtain ⟨q,hF,hder⟩ := simple_root_factor F t ht
  have hq : q.eval t ≠ 0 := hder.symm ▸ stripRootDerivative F hs t ht
  let c := F.derivative.eval t ^ r / j.eval t
  let G := branchNormUnitPart F (algebraMap K'[X] B (φ target)) (r : ℤ)
  have hlin : algebraMap K'[X] B ((X-C t)^r) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero t))
  have hG : G = algebraMap K'[X] B (C c*j) / algebraMap K'[X] B (q^r) := by
    unfold G branchNormUnitPart
    have Hrad : coverRadicand F = algebraMap K'[X] B (X-C t) * algebraMap K'[X] B q := by
      change algebraMap K'[X] B F = _
      rw [hF,map_mul]
    rw [zpow_natCast,Hrad,mul_pow,← map_pow,← map_pow,hTarget,map_mul,
      mul_comm (algebraMap K'[X] B ((X-C t)^r))]
    exact mul_div_mul_right _ _ hlin
  obtain ⟨hden,he⟩ := regularFraction G (C c*j) (q^r) t hG (by rw [eval_pow]; exact pow_ne_zero _ hq)
  change G.denom.eval t ≠ 0 ∧ _
  refine ⟨hden,?_⟩
  change G.num.eval t / G.denom.eval t = 1
  rw [he,eval_mul,eval_C,eval_pow,hder]
  change ((F.derivative.eval t ^ r / j.eval t) * j.eval t) / F.derivative.eval t ^ r = _
  rw [div_mul_cancel₀ _ hj,div_self (pow_ne_zero _ (stripRootDerivative F hs t ht))]

/-- On the exact successful read, remove the indicated power of the
actual cover radicand. The guard's scale makes the resulting value
one, independent of the scalar relating the orbit row to its ideal. -/
theorem read_selected_unit (f : DenseMaskRow K' s) (g target : DenseMaskRow K' u) (hf : φ f = F)
    (hs : F.Separable) (t : K') (ht : F.IsRoot t)
    (r : ℕ) (k : K') (j : K'[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hOrbit : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target) :
    let G := branchNormUnitPart F (algebraMap K'[X] B (φ target)) (r : ℤ)
    G.denom.eval t ≠ 0 ∧ G.num.eval t / G.denom.eval t = 1 := by
  obtain ⟨_,_,other,hOther,hTarget⟩ :=
    readRoundedHasseTarget_exact f g F hf t k j r hOrbit hk hj
  have hSame := Option.some.inj (hOther.symm.trans hRead)
  subst other
  exact selected_unit_of_formula hs t ht r j hj target hTarget

omit [DecidableEq K'] in
private theorem polynomialOrder_of_value (t : K') (g : K'[X]) (hg : g.eval t ≠ 0) :
    (branchPolynomialMap t g).order = 0 := by
  let v := branchDenominatorUnit t g hg
  rw [branchPolynomialMap_apply,← branchDenominatorUnit_coe t g hg,
    laurent_order_of_powerSeries _ v.ne_zero, PowerSeries.order_zero_of_isUnit v.isUnit]
  rfl

omit [DecidableEq K'] in
private theorem polynomialOrder_markedPower (t : K') (j : K'[X]) (hj : j.eval t ≠ 0) (r : ℕ) :
    (branchPolynomialMap t (j*(X-C t)^r)).order = (r : ℤ) := by
  have hj₀ : j ≠ 0 := fun h => hj (by rw [h,eval_zero])
  have hj' := (map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr hj₀
  have hl' := (map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr (X_sub_C_ne_zero t)
  have he : branchPolynomialMap t (X-C t) = infinityPS (PowerSeries.X : PowerSeries K') := by
    rw [branchPolynomialMap_apply]
    change infinityPS (↑((X-C t).taylor t) : PowerSeries K') = _
    rw [Polynomial.taylor_apply,Polynomial.sub_comp,X_comp,C_comp,add_sub_cancel_right,Polynomial.coe_X]
  have ho : (branchPolynomialMap t (X-C t)).order = 1 := by
    rw [he,laurent_order_of_powerSeries _ PowerSeries.X_ne_zero,PowerSeries.order_X]
    rfl
  rw [map_mul,map_pow,HahnSeries.order_mul hj' (pow_ne_zero _ hl'),HahnSeries.order_pow,
    polynomialOrder_of_value t j hj,ho,zero_add,nsmul_eq_mul,mul_one]

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K') (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K') (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K') ≠ 0)

omit [DecidableEq K'] in
/-- The issued padding is the true coefficient of the selected
marked place: both sides of the actual orbit identity multiply it
by the same nonzero integer q. -/
theorem orbit_mark_order (W : V) (t : K') (ht : F.IsRoot t) (j : K'[X])
    (hj : j.eval t ≠ 0) (r : ℕ) (hp : j*(X-C t)^r ≠ 0)
    (hOrbit : postNormPrefix D W Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q (j*(X-C t)^r)) (basePolynomial_map_ne_zero hp))) :
    W (.inl (markedAffineCenter hs t ht)) = (r : ℤ) := by
  let place := markedAffineCenter (q := Q) hs t ht
  have H := congrArg (fun E : V => E (.inl place)) hOrbit
  rw [nextNorm_prefix_at_mark D hs W t ht Q,coverPrincipalFinsupp_apply,coverPrincipalCoeff] at H
  change (Q : ℤ) * W (.inl place) =
    ord (algebraMap B L (algebraMap K'[X] B (j*(X-C t)^r))) place at H
  rw [markedGluing_baseOrder hs t ht _ (RatFunc.algebraMap_ne_zero hp),
    branchRatFuncMap_poly,polynomialOrder_markedPower t j hj r] at H
  exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) H

set_option maxHeartbeats 2600000 in
/-- Read the regular norm unit from the very row emitted by a successful
mapped advance. The full orbit authenticates the exponent on the
same reached divisor, not a separately supplied normalized target. -/
theorem advance_selected_unit (e : K →+* K') (hn : 1 < Q) (p : Finished K Q u s)
    (hd : p.d = d) (hF : (φ p.cover).map e = F) (hζ : e p.zeta = D.zeta) (hsp : F.Splits)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*p.d) (DensePivotIdeal.bankColumn p.seed i) i)
    (W : V) (hAff : ∀ p : P, 0 ≤ W (.inl p)) (hDeg : splitCoverDivisorDegree W = 0)
    (hInf : ∀ i : J, W (.inr i) = p.inf)
    (hSpan : Submodule.span K'[X] (Set.range fun i => dec D hs hq (DenseRefreshPivot.rows (mapState e p.seed) i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars K'[X])
    (j : K[X]) (hj : j.eval p.selected ≠ 0)
    (hp : ((j*(X-C p.selected)^p.r).map e) ≠ 0)
    (hOrbit : postNormPrefix D W Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q ((j*(X-C p.selected)^p.r).map e)) (basePolynomial_map_ne_zero hp)))
    (ht : F.IsRoot (e p.selected))
    (out : DenseOrbitAllGrades.Output K' Q u (DenseOrbitRestart.orbitWidth u s p.d n))
    (target : DenseMaskRow K' (DenseOrbitRestart.orbitWidth u s p.d n))
    (hRun : advance e hn p = some (out,p.r,target)) :
    out.ready.selected = e p.selected ∧
    W (.inl (markedAffineCenter hs (e p.selected) ht)) = (p.r : ℤ) ∧
    let G := branchNormUnitPart F (algebraMap K'[X] B (φ target))
      (W (.inl (markedAffineCenter hs (e p.selected) ht)))
    G.denom.eval (e p.selected) ≠ 0 ∧ G.num.eval (e p.selected) / G.denom.eval (e p.selected) = 1 := by
  obtain ⟨prior,other,hExact,_,hMark,_,_,_,_,hG,_⟩ :=
    advance_exact D hs hq e hn p hd hF hζ hsp hpiv W hAff hDeg hInf hSpan j hj hp hOrbit
  have H := Prod.mk.inj (Option.some.inj (hExact.symm.trans hRun))
  have hO := H.1
  have hT := (Prod.mk.inj H.2).2
  subst prior
  subst other
  let t := e p.selected
  let j' := j.map e
  let b := j'*(X-C t)^p.r
  have hb : ((j*(X-C p.selected)^p.r).map e) = b := by simp [b,j',t,Polynomial.map_mul]
  have hj' : j'.eval t ≠ 0 := by simpa [j',t,Polynomial.eval_map] using hj
  have hNZ : b ≠ 0 := hb ▸ hp
  have hWO := orbit_mark_order D hs W t ht j' hj' p.r hNZ (by simpa only [hb] using hOrbit)
  refine ⟨hMark,hWO,?_⟩
  rw [hWO]
  have hRead : readRoundedHasseTarget (mapWord e p.cover) out.ready.g t p.r = some target := by
    unfold advance at hRun
    obtain ⟨seen,_,hr⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨hd₁,hd₂⟩ := Prod.mk.inj he
    cases hd₁
    cases (Prod.mk.inj hd₂).2
    simpa only [hMark] using hv
  let k := b.leadingCoeff⁻¹
  have hk : k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hNZ)
  have hO : φ out.ready.g = C k*j'*(X-C t)^p.r := by
    rw [hG,hb,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hNZ]
    change b*C k = _
    unfold b
    ring
  exact read_selected_unit (mapWord e p.cover) out.ready.g target ((word_polynomial e p.cover).trans hF)
    hs t ht p.r k j' hk hj' hO hRead

omit [DecidableEq K'] in
private theorem regularLaurentOrder (t : K') (G : B) (hd : G.denom.eval t ≠ 0)
    (hn : G.num.eval t ≠ 0) :
    (branchRatFuncMap t G).order = 0 := by
  have hd' : branchPolynomialMap t G.denom ≠ 0 :=
    (map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr (G.denom_ne_zero)
  have hn' : branchPolynomialMap t G.num ≠ 0 :=
    (map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr (fun h => hn (h ▸ eval_zero))
  have hi := HahnSeries.order_mul hd' (inv_ne_zero hd')
  rw [mul_inv_cancel₀ hd',HahnSeries.order_one,polynomialOrder_of_value t G.denom hd,zero_add] at hi
  calc
    _ = (branchPolynomialMap t G.num * (branchPolynomialMap t G.denom)⁻¹).order := by
      congr 1
      conv_lhs => rw [← G.num_div_denom]
      rw [div_eq_mul_inv,map_mul,map_inv₀,branchRatFuncMap_poly,branchRatFuncMap_poly]
    _ = 0 := by
      rw [HahnSeries.order_mul hn' (inv_ne_zero hd'),← hi,polynomialOrder_of_value t G.num hn,add_zero]

omit [DecidableEq K'] in
include D in
/-- If the norm is regular and nonzero at an actual marked place,
the very same global element is a local unit. The residue identity
uses that norm's true specialization, not necessarily one. -/
theorem regular_norm_witness_unit (prime : (n+1).Prime) (t : K') (ht : F.IsRoot t)
    (x : L) (hx : x ≠ 0) (G : B) (hn : Algebra.norm B x = G)
    (hden : G.denom.eval t ≠ 0) (hnum : G.num.eval t ≠ 0) :
    stripMarkValuation F Q hs t ht x = 1 ∧
    ∃ (v : (BranchRing F Q t (branchRootProof F Q t ht))ˣ),
      x = branchFieldMap F Q t (branchRootProof F Q t ht) v ∧
      localResidue (branchEval F Q t (branchRootProof F Q t ht))
        (v : BranchRing F Q t _) ^ Q = G.num.eval t / G.denom.eval t := by
  let _ : Fact (Irreducible (branchLocalEquation F Q t)) := ⟨branchLocal_irreducible F prime t hs ht⟩
  have hO := markedGluing_order_map hs t ht D (Units.mk0 x hx)
  change ord x (markedAffineCenter hs t ht) =
    (Algebra.norm (LaurentSeries K') (branchCoverMap F Q t x)).order at hO
  rw [markedGluing_norm_map F n t D.zeta (splitInfinity_primitive D),hn,
    regularLaurentOrder t G hden hnum] at hO
  have hval : stripMarkValuation F Q hs t ht x = 1 := by
    let _ : IsDedekindDomain A := integralClosure.isDedekindDomain K'[X] B L
    let _ : IsFractionRing A L := integralClosure.isFractionRing_of_finite_extension B L
    rw [← branchGlobalValuation_eq_strip F Q hs t ht]
    change (markedAffineCenter (q := Q) hs t ht).valuation L x = 1
    have Hv := coverAffinePrincipalCoeff_value F Q x hx (markedAffineCenter hs t ht)
    rw [hO] at Hv
    simpa using Hv.symm
  obtain ⟨v,hv,_⟩ := branchValue_of_valuation_one F Q t (branchRootProof F Q t ht) ht
    (stripRootDerivative F hs t ht) x hx hval
  exact ⟨hval,v,hv,firstMark_regularNorm_residue D.zeta (splitInfinity_primitive D) t ht
    x G hn hden v hv⟩

omit [DecidableEq K'] in
include D in
/-- If the supplied global element has norm the issued target, its
own quotient by the selected power of Y is a local unit. The norm
residue is one; the residue itself is only a q-th root of one. -/
theorem selected_norm_witness_unit (prime : (n+1).Prime) (ho : Odd Q) (t : K') (ht : F.IsRoot t)
    (target : DenseMaskRow K' u) (w : ℤ)
    (hReg : let G := branchNormUnitPart F (algebraMap K'[X] B (φ target)) w
      G.denom.eval t ≠ 0 ∧ G.num.eval t / G.denom.eval t = 1)
    (a : Lˣ) (ha : Algebra.norm B (a : L) = algebraMap K'[X] B (φ target)) :
    let x := (a : L) / (coverBranchCoordinate (F := F) (q := Q)) ^ w
    stripMarkValuation F Q hs t ht x = 1 ∧
    ∃ (v : (BranchRing F Q t (branchRootProof F Q t ht))ˣ),
      x = branchFieldMap F Q t (branchRootProof F Q t ht) v ∧
      localResidue (branchEval F Q t (branchRootProof F Q t ht))
        (v : BranchRing F Q t _) ^ Q = 1 := by
  let Y := coverBranchCoordinate (F := F) (q := Q)
  let x := (a : L) / Y^w
  let G := branchNormUnitPart F (algebraMap K'[X] B (φ target)) w
  have hY : Y ≠ 0 := coverBranchCoordinate_ne_zero (q := Q) D.monic
  have hx : x ≠ 0 := div_ne_zero a.ne_zero (zpow_ne_zero _ hY)
  have hnY : Algebra.norm B Y = coverRadicand F := by
    rw [show Algebra.norm B Y = (-1)^Q * -(coverRadicand F) from
      norm_root_X_pow_sub_C (Nat.succ_ne_zero n),ho.neg_one_pow,neg_mul_neg,one_mul]
  have hn : Algebra.norm B x = G := by
    change Algebra.norm B ((a : L) / Y ^ w) = _
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,ha,hnY]
    unfold G branchNormUnitPart
    rw [div_eq_mul_inv]
  have hnum : G.num.eval t ≠ 0 := by
    intro hz
    exact zero_ne_one ((by rw [hz,zero_div] : G.num.eval t / G.denom.eval t = 0).symm.trans hReg.2)
  obtain ⟨hval,v,hv,hres⟩ := regular_norm_witness_unit D hs prime t ht x hx G hn hReg.1 hnum
  exact ⟨hval,v,hv,hres.trans hReg.2⟩

end
end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff
