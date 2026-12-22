module

public import FactorizationAlgebra.RetainedReachedNormPromise
public import FactorizationAlgebra.RetainedFirstMarkSource
public import FactorizationAlgebra.CyclicCoverPrincipalNorm

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "B" => RatFunc K
local notation "Lf" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Qdeg" => (n+1)

/-- The actual affine divisor detects a scalar on the base, even at
irreducible places without a rational root. No pushforward premise. -/
theorem reverseNorm_base_scalar (D : SplitKummerInfinityData F Qdeg d) (z : Lfˣ) (G : B)
    (hz : (z : Lf) = algebraMap B Lf G) (hdiv : coverPrincipalFinsupp D z = 0) :
    ∃ c : K, c ≠ 0 ∧ G = coverConstant c := by
  have hG : G ≠ 0 := by
    intro he
    exact z.ne_zero (by rw [hz,he,map_zero])
  apply coverRatFunc_constant_of_zero_finite_orders G hG
  intro P
  let p := coverPolynomialPlace P
  let A := CoverAffineIntegral F Qdeg
  let : IsDedekindDomain A := integralClosure.isDedekindDomain K[X] B Lf
  let : IsFractionRing A Lf := integralClosure.isFractionRing_of_finite_extension B Lf
  let : Module.IsTorsionFree K[X] A := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b hab
    apply RatFunc.algebraMap_injective K
    apply (algebraMap B Lf).injective
    rw [← IsScalarTower.algebraMap_apply K[X] B Lf,
      ← IsScalarTower.algebraMap_apply K[X] B Lf,
      IsScalarTower.algebraMap_apply K[X] A Lf,
      IsScalarTower.algebraMap_apply K[X] A Lf, hab]
  obtain ⟨w,hw⟩ := coverAbove_in_integral_closure (K := B) (L := Lf) p
  let : w.asIdeal.LiesOver p.asIdeal := hw
  have h0 : coverAffinePrincipalCoeff F Qdeg (z : Lf) w = 0 := by
    have H := congrArg (fun U : V => U (.inl w)) hdiv
    simpa only [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] using H
  have hwG : w.valuation Lf (algebraMap B Lf G) = 1 := by
    rw [← hz, ← coverAffinePrincipalCoeff_value F Qdeg (z : Lf) z.ne_zero w,h0,neg_zero,exp_zero]
  have hp := coverBase_valuation_one_of_liesOver p w G hG hwG
  change (coverPolynomialPlace P).valuation B G = 1 at hp
  rw [coverBaseOrder_valuation_eq_exp_neg P G hG,exp_eq_one,neg_eq_zero] at hp
  exact hp

/-- Descending the ratio of the actual norm to the target, rather than
assuming a base norm-transfer formula. -/
theorem reverseNorm_scalar (D : SplitKummerInfinityData F Qdeg d) (U E : V) (a b : Lfˣ) (G : B)
    (hU : U = coverPrincipalFinsupp D a + (E - coverPrincipalFinsuppDeck D E))
    (hB : postNormPrefix D U Qdeg = coverPrincipalFinsupp D b)
    (hb : (b : Lf) = algebraMap B Lf G) :
    ∃ c : K, c ≠ 0 ∧ Algebra.norm B (a : Lf) = coverConstant c * G := by
  have hG : G ≠ 0 := by
    intro he
    exact b.ne_zero (by rw [hb,he,map_zero])
  let N := Algebra.norm B (a : Lf)
  have hn : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hn' : algebraMap B Lf N ≠ 0 := (_root_.map_ne_zero (algebraMap B Lf)).mpr hn
  let nb := Units.mk0 (algebraMap B Lf N) hn'
  have H := reachedNorm_divisor D a nb rfl
  have hdiv : coverPrincipalFinsupp D nb = coverPrincipalFinsupp D b := by
    rw [← H, ← hB]
    conv_rhs => rw [hU]
    change _ = nextNormOrbitSumHom D (coverPrincipalFinsupp D a + (E-coverPrincipalFinsuppDeck D E))
    rw [map_add]
    change postNormPrefix D (coverPrincipalFinsupp D a) Qdeg = postNormPrefix D (coverPrincipalFinsupp D a) Qdeg + postNormPrefix D ((principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) E)) Qdeg
    rw [postNormPrefix_lambda,postNormDeck_period,sub_self,add_zero]
  let z := nb / b
  have hz : (z : Lf) = algebraMap B Lf (N/G) := by
    rw [map_div₀, Units.val_div_eq_div_val]
    change algebraMap B Lf N / (b : Lf) = _
    rw [hb]
  have h0 : coverPrincipalFinsupp D z = 0 := by
    have eq : z*b = nb := div_mul_cancel _ _
    have H := congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul z b)
    change coverPrincipalFinsupp D (z*b) = coverPrincipalFinsupp D z + coverPrincipalFinsupp D b at H
    rw [eq,hdiv] at H
    exact add_right_cancel (by simpa only [zero_add] using H.symm : coverPrincipalFinsupp D z + coverPrincipalFinsupp D b = 0 + coverPrincipalFinsupp D b)
  obtain ⟨c,hc,he⟩ := reverseNorm_base_scalar D z (N/G) hz h0
  exact ⟨c,hc,(div_eq_iff hG).mp he⟩


private theorem reverseNorm_scaled_residue (P : RatFunc K) (t c : K)
    (hd : P.denom.eval t ≠ 0) (hr : P.num.eval t / P.denom.eval t = 1) :
    let Q := coverConstant c * P
    Q.denom.eval t ≠ 0 ∧ Q.num.eval t / Q.denom.eval t = c := by
  let Q := coverConstant c * P
  change Q.denom.eval t ≠ 0 ∧ Q.num.eval t / Q.denom.eval t = c
  have he : Q = algebraMap K[X] B (C c * P.num) / algebraMap K[X] B P.denom := by
    change coverConstant c * P = _
    conv_lhs => rw [← RatFunc.num_div_denom P]
    rw [map_mul, mul_div_assoc]
    rfl
  have hdiv : Q.denom ∣ P.denom := he.symm ▸ RatFunc.denom_div_dvd _ _
  have hden : Q.denom.eval t ≠ 0 := by
    intro hz
    obtain ⟨z,hz'⟩ := hdiv
    exact hd (by rw [hz',eval_mul,hz,zero_mul])
  have hd0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero P)
  have hQ0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero Q)
  have hcross : Q.num * P.denom = C c * P.num * Q.denom :=
    RatFunc.algebraMap_injective K (by
      rw [map_mul,map_mul]
      apply (div_eq_div_iff hQ0 hd0).mp
      rw [RatFunc.num_div_denom,he])
  have hnum : P.num.eval t = P.denom.eval t := by
    have H := (div_eq_iff hd).mp hr
    simpa only [one_mul] using H
  refine ⟨hden,(div_eq_iff hden).mpr ?_⟩
  apply mul_right_cancel₀ hd
  have H := congrArg (eval t) hcross
  simp only [eval_mul,eval_C,hnum] at H
  rw [H]
  ring

/-- A rational principal correction for the reached class can be
normalized to the literal issued norm by reading its regular unit at
the original marked branch. It does not construct the principal
correction or assert its existence over a particular field. -/
theorem reverseNorm_of_principal_correction (D : SplitKummerInfinityData F Qdeg d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t) (ho : Odd Qdeg)
    (U E : V) (a b : Lfˣ) (G : B)
    (hU : U = coverPrincipalFinsupp D a + (E - coverPrincipalFinsuppDeck D E))
    (hB : postNormPrefix D U Qdeg = coverPrincipalFinsupp D b)
    (hb : (b : Lf) = algebraMap B Lf G)
    (hReg : let w := U (.inl (markedAffineCenter hs t ht))
      let P := branchNormUnitPart F G w
      P.denom.eval t ≠ 0 ∧ P.num.eval t / P.denom.eval t = 1) :
    ∃ a' : Lfˣ, Algebra.norm B (a' : Lf) = G := by
  obtain ⟨c,hc,hNorm⟩ := reverseNorm_scalar D U E a b G hU hB hb
  let p := markedAffineCenter (q := Qdeg) hs t ht
  let w := U (.inl p)
  let Y := coverBranchCoordinate (F := F) (q := Qdeg)
  let g : Lf := (a : Lf) / Y^w
  have hY : Y ≠ 0 := coverBranchCoordinate_ne_zero (q := Qdeg) D.monic
  have hg : g ≠ 0 := div_ne_zero a.ne_zero (zpow_ne_zero _ hY)
  let v := stripMarkValuation F Qdeg hs t ht
  have hw : w = coverAffinePrincipalCoeff F Qdeg (a : Lf) p := by
    have H := congrArg (fun V₀ : V => V₀ (.inl p)) hU
    change U (.inl p) = (coverPrincipalFinsupp D a + (E - coverPrincipalFinsuppDeck D E)) (.inl p) at H
    rw [add_apply,sub_apply,nextNorm_deck_at_mark D hs t ht E,sub_self,add_zero,
      coverPrincipalFinsupp_apply,coverPrincipalCoeff] at H
    exact H
  have hav : v (a : Lf) = exp (-w) := by
    change stripMarkValuation F Qdeg hs t ht (a : Lf) = _
    rw [← branchGlobalValuation_eq_strip F Qdeg hs t ht,hw]
    exact (coverAffinePrincipalCoeff_value F Qdeg (a : Lf) a.ne_zero p).symm
  have hyv : v Y = exp (-1 : ℤ) := by
    dsimp only [Y]
    rw [coverBranchCoordinate,← coverChartMap_y F Qdeg]
    exact stripMarkValuation_y F Qdeg hs t ht
  have hv : v g = 1 := by
    change v ((a : Lf) / Y^w) = 1
    rw [map_div₀,map_zpow₀,hav,hyv,← exp_zsmul]
    simp
  obtain ⟨u,hu,hunit⟩ := branchValue_of_valuation_one F Qdeg t (branchRootProof F Qdeg t ht) ht
    (stripRootDerivative F hs t ht) g hg hv
  have hny : Algebra.norm B Y = coverRadicand F := by
    rw [show Algebra.norm B Y = (-1)^Qdeg * -(coverRadicand F) from
      norm_root_X_pow_sub_C (Nat.succ_ne_zero n),ho.neg_one_pow,neg_mul_neg,one_mul]
  let P := branchNormUnitPart F G w
  have hgNorm : Algebra.norm B g = coverConstant c * P := by
    change Algebra.norm B ((a : Lf) / Y^w) = _
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,hNorm,hny]
    unfold P branchNormUnitPart
    rw [div_eq_mul_inv,mul_assoc]
  obtain ⟨hpden,hpres⟩ := reverseNorm_scaled_residue P t c hReg.1 hReg.2
  let γ := localResidue (branchEval F Qdeg t (branchRootProof F Qdeg t ht))
    (u : BranchRing F Qdeg t _)
  have hγ : γ^Qdeg = c :=
    (firstMark_regularNorm_residue D.zeta (splitInfinity_primitive D) t ht g
      (coverConstant c * P) hgNorm hpden u hu).trans hpres
  have hγ0 : γ ≠ 0 := by
    intro hz
    exact hc (by rw [← hγ,hz,zero_pow (Nat.succ_ne_zero n)])
  have hdeg := (coverKummer_galois_degree F (Nat.succ_ne_zero n)
    (show Irreducible (coverKummerPolynomial F Qdeg) from Fact.out) D.zeta
      (splitInfinity_primitive D)).2
  have hγB : coverConstant γ ≠ 0 := (_root_.map_ne_zero coverConstant).mpr hγ0
  let Cγ := Units.mk0 (algebraMap B Lf (coverConstant γ))
    ((_root_.map_ne_zero (algebraMap B Lf)).mpr hγB)
  refine ⟨a/Cγ,?_⟩
  rw [Units.val_div_eq_div_val]
  change Algebra.norm B ((a : Lf) / algebraMap B Lf (coverConstant γ)) = G
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,hNorm,Algebra.norm_algebraMap,hdeg,← map_pow,hγ]
  have hcB : coverConstant c ≠ 0 := (_root_.map_ne_zero coverConstant).mpr hc
  field_simp

end
end PrimeFieldFactorization.RiemannRoch
