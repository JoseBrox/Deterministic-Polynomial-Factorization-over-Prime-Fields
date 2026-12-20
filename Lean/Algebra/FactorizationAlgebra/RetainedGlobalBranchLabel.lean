module

public import FactorizationAlgebra.PrincipalNormDegree
public import FactorizationAlgebra.S2InvariantDivisor

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

/-- The order used by S2's actual local chart is the normalized affine
principal order at the same original ramification center, with no
hidden scaling by the ramification index. The global uniformizer
represents every order up to a global unit; the local cover coordinate
has local order one and thus forces the scale to be one. -/
theorem branchGlobalValuation_eq_strip (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (x : CoverFunctionField F q) :
    (branchGlobalPlace F q t (branchRootProof F q t ht) ht
      (stripRootDerivative F hsep t ht)).valuation (CoverFunctionField F q) x =
      stripMarkValuation F q hsep t ht x := by
  let L := CoverFunctionField F q
  let hp := branchRootProof F q t ht
  let hs := stripRootDerivative F hsep t ht
  let P := branchGlobalPlace F q t hp ht hs
  let w := P.valuation L
  let v := stripMarkValuation F q hsep t ht
  obtain ⟨π,hπ⟩ := P.valuation_surjective L (exp (-1 : ℤ))
  have hπ' : w π = exp (-1 : ℤ) := hπ
  have hnπ : π ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hπ'
    exact exp_ne_zero hπ'.symm
  let a := WithZero.log (v π)
  have heπ : exp a = v π := exp_log ((_root_.map_ne_zero v).mpr hnπ)
  have ha : a ≤ 0 := by
    apply (exp_le_exp).mp
    rw [heπ,exp_zero]
    apply branchValuation_le_one_of_global F q t hp ht hs
    change w π ≤ 1
    rw [hπ', ← exp_zero]
    exact exp_le_exp.mpr (by decide)
  have hscale (z : L) (hz : z ≠ 0) :
      v z = exp (a * (-(WithZero.log (w z)))) := by
    let m := -(WithZero.log (w z))
    have hzm : w z = exp (-m) := by
      change w z = exp (-(-WithZero.log (w z)))
      rw [neg_neg, exp_log ((_root_.map_ne_zero w).mpr hz)]
    have hm : w (z / π ^ m) = 1 := by
      rw [map_div₀,hzm,map_zpow₀,hπ', ← exp_zsmul]
      change exp (-m) / exp (m * -1) = 1
      rw [mul_neg_one,div_self exp_ne_zero]
    have hz' : z / π ^ m ≠ 0 := div_ne_zero hz (zpow_ne_zero _ hnπ)
    have hvm : v (z / π ^ m) = 1 :=
      branchValuation_one_of_global F q t hp ht hs _ hz' hm
    rw [map_div₀,map_zpow₀,div_eq_iff (zpow_ne_zero _ ((_root_.map_ne_zero v).mpr hnπ)),
      one_mul,← heπ,← exp_zsmul] at hvm
    change v z = exp (a*m)
    rw [hvm]
    congr 1
    exact mul_comm _ _
  let Y := coverChartMap F q (yCoord F q)
  have hy : v Y = exp (-1 : ℤ) := stripMarkValuation_y F q hsep t ht
  have hnY : Y ≠ 0 := fun hy0 => by rw [hy0,map_zero] at hy; exact exp_ne_zero hy.symm
  have hmul := exp_injective ((hscale Y hnY).symm.trans hy)
  have ha' : a = -1 := by
    have H := Int.eq_one_or_neg_one_of_mul_eq_neg_one hmul
    omega
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  · change w x = v x
    rw [hscale x hx,ha',neg_one_mul,neg_neg,exp_log ((_root_.map_ne_zero w).mpr hx)]

variable {d : ℕ} (Inf : SplitKummerInfinityData F q d)
variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] [NeZero q] in
private theorem constUnit_divisor_zero (g : Kˣ) :
    coverPrincipalFinsupp Inf
      (Units.map (((algebraMap (RatFunc K) (CoverFunctionField F q)).comp
        (coverConstant (k := K))).toMonoidHom) g) = 0 := by
  let f := coverPrincipalFinsuppHom Inf |>.comp
    (Units.map (((algebraMap (RatFunc K) (CoverFunctionField F q)).comp
      (coverConstant (k := K))).toMonoidHom))
  let : Finite Kˣ := Finite.of_injective (fun z : Kˣ => (z : K)) Units.val_injective
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  have h := f.map_pow g (Fintype.card Kˣ)
  rw [pow_card_eq_one, map_one] at h
  have H := congrArg Multiplicative.toAdd h.symm
  change Fintype.card Kˣ • Multiplicative.toAdd (f g) = 0 at H
  exact (smul_eq_zero.mp H).resolve_left Fintype.card_ne_zero

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem principalFinsupp_div (a b : (CoverFunctionField F q)ˣ) :
    coverPrincipalFinsupp Inf (a/b) = coverPrincipalFinsupp Inf a - coverPrincipalFinsupp Inf b :=
  congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom Inf).map_div a b)

omit [DecidableEq K] [Fintype K] in
private theorem localPhase_eq_globalCoefficient
    (hζ : IsPrimitiveRoot Inf.zeta q) (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (b : (CoverFunctionField F q)ˣ) (m : ℤ)
    (phase v : Fin q) (D W₀ : SplitCoverDivisor F q)
    (hW₀ : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), W₀ (Sum.inl p) = 0)
    (hm : stripMarkValuation F q hsep t ht (b : CoverFunctionField F q) = exp (-m))
    (hphase : Inf.zeta ^ phase.val = Inf.zeta ^ (-m))
    (hv : v.val = (branchS2DivisorCoeff F q hsep D t ht : ZMod q).val) :
    let E := D - coverPrincipalFinsupp Inf b - W₀
    (v+phase).val = (branchS2DivisorCoeff F q hsep E t ht : ZMod q).val := by
  dsimp only
  let p := branchGlobalPlace F q t (branchRootProof F q t ht) ht (stripRootDerivative F hsep t ht)
  have hc : coverPrincipalFinsupp Inf b (Sum.inl p) = m := by
    change coverAffinePrincipalCoeff F q (b : CoverFunctionField F q) p = _
    have H := coverAffinePrincipalCoeff_value F q (b : CoverFunctionField F q) b.ne_zero p
    have H' := branchGlobalValuation_eq_strip F q hsep t ht (b : CoverFunctionField F q)
    have h := exp_injective (H.trans (H'.trans hm))
    omega
  have hζ0 : Inf.zeta ≠ 0 := by
    intro he
    have H := hζ.pow_eq_one
    rw [he,zero_pow (NeZero.ne q)] at H
    exact zero_ne_one H
  have hl := s2_phase_recovers_integral_residue Inf.zeta hζ hζ0 (D (Sum.inl p)) m phase.val hphase
  rw [ZMod.intCast_mod] at hl
  have hsum : ((v+phase).val : ZMod q) =
      (D (Sum.inl p) - m : ℤ) := by
    change (((v.val + phase.val) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod,Nat.cast_add,hv]
    change (((D (Sum.inl p) : ZMod q).val : ℕ) : ZMod q) + _ = _
    rw [ZMod.natCast_zmod_val]
    exact hl.symm
  have he : branchS2DivisorCoeff F q hsep (D - coverPrincipalFinsupp Inf b - W₀) t ht =
      D (Sum.inl p) - m := by
    change (D - coverPrincipalFinsupp Inf b - W₀) (Sum.inl p) = _
    rw [sub_apply,sub_apply,hc,hW₀,sub_zero]
  rw [he,← hsum,ZMod.val_natCast,Nat.mod_eq_of_lt (v+phase).isLt]

set_option maxHeartbeats 1500000 in
/-- The selected retained correction yields the actual invariant
divisor needed before the T₁ pullback calculation. The witness used
for the divisor is the same Hilbert–90 witness that controls the
arithmetic label, and the global branch coefficient of the
invariant divisor gives that label modulo q. The assumptions are the
full principal identity for the already computed rows, the common
returned scalar, authenticated input valuation masks, and an integral
infinity antecedent W₀. No orbit pullback, base divisor class, or
nonconstant label is assumed or asserted here. -/
theorem callRetainedCircuitS2_invariant_divisor
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (γ : K) (hζ : IsPrimitiveRoot Inf.zeta q)
    (r : RetainedCorrectionRows K)
    (hn : (retainedCircuitRows F q r).num ≠ 0)
    (hd : (retainedCircuitRows F q r).den ≠ 0)
    (Div W W₀ : SplitCoverDivisor F q)
    (hsame : (∃ h : (CoverFunctionField F q)ˣ, retainedCorrectionValue F q r = (h : CoverFunctionField F q) ∧
      coverPrincipalFinsupp Inf h =
        RiemannRoch.principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom Div - W))
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (hW₀ : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), W₀ (Sum.inl p) = 0)
    (hlamW₀ : RiemannRoch.principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom W₀ = W)
    (hDegD : splitCoverDivisorDegree Div = 0)
    (hγ : Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant (γ ^ q))
    (V : Fin q → MarkAlgebra F)
    (hV : ∀ t (ht : F.IsRoot t) (v : Fin q),
      markSpecialization F t ht (V v) =
        if v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0) :
    (∃ g c, callRetainedCircuitS2 F q Inf.zeta γ V (some r) = some (.inl (g,c)) ∧ ProperSplit F g c) ∨
    (∃ (M : Fin q → MarkAlgebra F) (b : (CoverFunctionField F q)ˣ),
      callRetainedCircuitS2 F q Inf.zeta γ V (some r) = some (.inr M) ∧
      γ ≠ 0 ∧
      (b : CoverFunctionField F q) / coverKummerGenerator F q Inf.zeta hζ.pow_eq_one b =
        retainedCorrectionValue F q r / algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ) ∧
      let E := Div - coverPrincipalFinsupp Inf b - W₀
      coverPrincipalFinsuppDeck Inf E = E ∧
      splitCoverDivisorDegree E = -splitCoverDivisorDegree W₀ ∧
      ∀ t (ht : F.IsRoot t) (j : Fin q),
        markSpecialization F t ht (M j) =
          if j.val = (branchS2DivisorCoeff F q hsep E t ht : ZMod q).val then 1 else 0) := by
  let p := retainedCircuitRows F q r
  let δ := coverPrincipalFinsuppDeck Inf
  let lamD := RiemannRoch.principalLambda δ.toAddMonoidHom
  obtain ⟨h,hh,hFull⟩ := hsame
  obtain ⟨hNr,hDr,hden,hrep,_,_,_,hne⟩ := retainedCircuitRows_exact F q r hn hd
  have hFinite (a : HeightOneSpectrum (CoverAffineIntegral F q)) :
      coverAffinePrincipalCoeff F q (retainedCorrectionValue F q r) a =
        Div (Sum.inl a) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q Inf.zeta hζ.pow_eq_one) a)) -
        W (Sum.inl a) := by
    have H := congrArg (fun z : SplitCoverDivisor F q => z (Sum.inl a)) hFull
    rw [hh]
    change coverAffinePrincipalCoeff F q (h : CoverFunctionField F q) a = _
    change coverAffinePrincipalCoeff F q (h : CoverFunctionField F q) a =
      (lamD Div - W) (Sum.inl a) at H
    rw [H]
    unfold lamD RiemannRoch.principalLambda
    rw [sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
    change Div (Sum.inl a) - coverPrincipalFinsuppDeck Inf Div (Sum.inl a) - W (Sum.inl a) = _
    rw [coverPrincipalFinsuppDeck_apply]
    rfl
  have hcall : callRetainedCircuitS2 F q Inf.zeta γ V (some r) =
      callBranchS2 F q Inf.zeta γ V p.num p.den := by
    rw [callRetainedCircuitS2,Option.bind_some,ite_eq_left (And.intro hn hd)]
  rw [hcall]
  rcases callBranchS2_exact F q hm hs hsep hpos Inf.zeta γ hζ _ hne
    Div W hW hFinite hγ V hV p.num p.den hNr hDr hden hrep with
    hspl | ⟨M,hM,hγ₀,b,h90,hmarks⟩
  · exact .inl hspl
  · let γK := Units.mk0 γ hγ₀
    let γL := Units.map (((algebraMap (RatFunc K) (CoverFunctionField F q)).comp
      (coverConstant (k := K))).toMonoidHom) γK
    have hu : b / coverPrincipalDeckUnits Inf b = h / γL := by
      apply Units.ext
      rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val]
      change (b : CoverFunctionField F q) / coverKummerGenerator F q Inf.zeta hζ.pow_eq_one b =
        (h : CoverFunctionField F q) / algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ)
      exact h90.trans (congrArg (fun x => x / _) hh)
    have hDiv90 := congrArg (coverPrincipalFinsupp Inf) hu
    rw [principalFinsupp_div F q Inf, principalFinsupp_div F q Inf, coverPrincipalFinsupp_deck,
      constUnit_divisor_zero F q Inf γK, sub_zero, hFull] at hDiv90
    let E := Div - coverPrincipalFinsupp Inf b - W₀
    have hInv : δ E = E := by
      have hlam : lamD E = 0 := by
        change lamD (Div - coverPrincipalFinsupp Inf b - W₀) = 0
        rw [map_sub,map_sub,hlamW₀]
        have hδ : lamD (coverPrincipalFinsupp Inf b) = lamD Div - W := by
          exact hDiv90
        rw [hδ]
        abel
      exact (sub_eq_zero.mp hlam).symm
    have hDegree : splitCoverDivisorDegree E = -splitCoverDivisorDegree W₀ := by
      change splitCoverDivisorDegree (Div-coverPrincipalFinsupp Inf b-W₀) = _
      rw [map_sub,map_sub,hDegD,splitCoverDegree_principal Inf,sub_zero,zero_sub]
    refine .inr ⟨M,b,hM,hγ₀,h90,hInv,hDegree,?_⟩
    intro t ht j
    obtain ⟨u,m,phase,v,_,hord,_,hph,hv,hmasks⟩ := hmarks t ht
    have hval := localPhase_eq_globalCoefficient F q Inf hζ hsep t ht b m phase v Div W₀ hW₀ hord hph hv
    change (v+phase).val = (branchS2DivisorCoeff F q hsep E t ht : ZMod q).val at hval
    rw [hmasks,← hval]
    congr 1
    exact propext (Fin.ext_iff.trans eq_comm)

end
end FactorizationAlgebra.CyclicCoverMarks
