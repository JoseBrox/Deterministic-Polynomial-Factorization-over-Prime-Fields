module

public import FactorizationAlgebra.RetainedPrimaryReachedFrame

/-! Authenticate the original branch scalars of the exact issued target
from its normalization formula and the reached divisor's off-mark
coefficients. The field map supplies neither a new target nor geometry. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedScalarAuth
noncomputable section

local notation "φ" => denseCertificatePolynomial

section Formula

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {u m : ℕ}

/-- Only the selected branch removes the indicated power of F.
At every other original mark the actual dense Hasse scalar is the
nonzero evaluation of the same normalized target. -/
theorem of_formula (hs : F.Separable) (t : K) (ht : F.IsRoot t) (tp : Fin m → K)
    (r : ℕ) (j : K[X]) (hSel : j.eval t ≠ 0)
    (hOff : ∀ i, tp i ≠ t → j.eval (tp i) ≠ 0)
    (target : DenseMaskRow K u)
    (hTarget : φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r) :
    RoundedBranchScalarsAuth F (algebraMap K[X] (RatFunc K) (φ target)) target t tp r := by
  let G := algebraMap K[X] (RatFunc K) (φ target)
  have hc : F.derivative.eval t ^ r / j.eval t ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (stripRootDerivative F hs t ht)) hSel
  have H (i : Fin m) :
      let P := branchNormUnitPart F G (roundedBranchWeight t (tp i) r)
      P.denom.eval (tp i) ≠ 0 ∧ P.num.eval (tp i) / P.denom.eval (tp i) =
        roundedBranchScalar target t (tp i) ∧ roundedBranchScalar target t (tp i) ≠ 0 := by
    dsimp only
    by_cases hi : tp i = t
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_left hi,ite_eq_left hi,hi]
      exact ⟨(FinishedFieldHandoff.selected_unit_of_formula hs t ht r j hSel target hTarget).1,
        (FinishedFieldHandoff.selected_unit_of_formula hs t ht r j hSel target hTarget).2,one_ne_zero⟩
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_right hi,ite_eq_right hi]
      simp only [branchNormUnitPart,zpow_zero,div_one]
      rw [denseMarkedHasse_exact,taylor_coeff_zero]
      dsimp only [G]
      rw [RatFunc.num_algebraMap,RatFunc.denom_algebraMap,eval_one,div_one]
      refine ⟨one_ne_zero,rfl,?_⟩
      rw [hTarget,eval_mul,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (mul_ne_zero hc (hOff i hi)) (pow_ne_zero _ (sub_ne_zero.mpr hi))
  exact ⟨fun i => (H i).1,fun i => (H i).2.1,fun i => (H i).2.2⟩

end Formula

section MarkedValue

variable {K : Type} [Field K] {F : K[X]} {n : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "B" => RatFunc K
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]

/-- A regular nonzero rational scalar at the marked point is represented
by its own affine-local fraction, with the same residue. -/
theorem regular_base_unit (s : K) (hs : F.IsRoot s) (P : B)
    (hd : P.denom.eval s ≠ 0) (hn : P.num.eval s / P.denom.eval s ≠ 0) :
    let pr := branchRootProof F Q s hs
    ∃ (v : (BranchRing F Q s pr)ˣ),
      algebraMap B L P = branchFieldMap F Q s pr v ∧
      localResidue (branchEval F Q s pr) (v : BranchRing F Q s pr) =
        P.num.eval s / P.denom.eval s := by
  let pr := branchRootProof F Q s hs
  let f := branchEval F Q s pr
  let a := AdjoinRoot.of (equation F Q) P.num
  let b₀ := AdjoinRoot.of (equation F Q) P.denom
  have ha : f a = P.num.eval s := by simp [f,a,evalPoint]
  have hb : f b₀ = P.denom.eval s := by simp [f,b₀,evalPoint]
  let b : markDenominators f := ⟨b₀,show f b₀ ≠ 0 from hb.symm ▸ hd⟩
  let y : BranchRing F Q s pr := IsLocalization.mk' _ a b
  have hres : localResidue f y = P.num.eval s / P.denom.eval s := by
    rw [localResidue_fraction,ha]
    rw [show f (b : Chart F Q) = P.denom.eval s from hb]
  have hy : branchFieldMap F Q s pr y = algebraMap B L P := by
    have H : branchFieldMap F Q s pr y =
        coverChartMap F Q a / coverChartMap F Q b := by
      change IsLocalization.lift _ (IsLocalization.mk' _ a b) = _
      apply (IsLocalization.lift_mk'_spec _ a _ b).mpr
      rw [mul_comm,div_mul_cancel₀ _]
      exact fun he => b.2 (by
        rw [(coverChartMap_injective F (Nat.succ_ne_zero n)) (he.trans (map_zero _).symm),map_zero])
    rw [H]
    change coverChartMap F Q (AdjoinRoot.of (equation F Q) P.num) /
      coverChartMap F Q (AdjoinRoot.of (equation F Q) P.denom) = _
    rw [coverChartMap_of,coverChartMap_of,← map_div₀,RatFunc.num_div_denom]
  obtain ⟨v,hv⟩ := (localResidue_ne_zero_iff_unit f y).mp (hres.symm ▸ hn)
  exact ⟨v,by simpa only [hv] using hy.symm,by simpa only [hv] using hres⟩

/-- At each original mark the literal target has cover order q times
its own stripping weight. The actual fraction G/F^w is a unit of
the marked local ring with residue given by the dense target scalar.
No norm witness and no choice of residue roots is used. -/
theorem marked_value [DecidableEq K] {u m : ℕ} (hs : F.Separable)
    (G : B) (target : DenseMaskRow K u) (t : K) (tp : Fin m → K) (r : ℕ)
    (auth : RoundedBranchScalarsAuth F G target t tp r)
    (i : Fin m) (hi : F.IsRoot (tp i)) :
    let w := roundedBranchWeight t (tp i) r
    let P := branchNormUnitPart F G w
    let pr := branchRootProof F Q (tp i) hi
    ∃ (v : (BranchRing F Q (tp i) pr)ˣ),
      stripMarkValuation F Q hs (tp i) hi (algebraMap B L G) =
        WithZero.exp (-((Q : ℤ)*w)) ∧
      algebraMap B L P = branchFieldMap F Q (tp i) pr v ∧
      localResidue (branchEval F Q (tp i) pr) (v : BranchRing F Q (tp i) pr) =
        roundedBranchScalar target t (tp i) := by
  let s := tp i
  let w := roundedBranchWeight t s r
  let P := branchNormUnitPart F G w
  let pr := branchRootProof F Q s hi
  obtain ⟨v,hv,hres⟩ := regular_base_unit (n := n) s hi P (auth.regular i)
    ((auth.residue i).symm ▸ auth.nonzero i)
  have hF : coverRadicand F ≠ 0 := RatFunc.algebraMap_ne_zero hs.ne_zero
  have hG : G = P * (coverRadicand F)^w := by
    exact (div_mul_cancel₀ G (zpow_ne_zero _ hF)).symm
  have hY : (branchFieldMap F Q s pr (branchY F Q s pr))^Q =
      algebraMap B L (coverRadicand F) := by
    change (coverMarkFieldMap F (Nat.succ_ne_zero n) s pr
      (algebraMap (Chart F Q) _ (yCoord F Q)))^Q = _
    rw [coverMarkFieldMap_on_chart,coverChartMap_y]
    exact coverBranchCoordinate_pow
  have hFac : algebraMap B L G =
      branchFieldMap F Q s pr v *
        (branchFieldMap F Q s pr (branchY F Q s pr)) ^ ((Q : ℤ)*w) := by
    calc
      _ = algebraMap B L (P * (coverRadicand F)^w) := congrArg (algebraMap B L) hG
      _ = _ := by
        rw [map_mul,map_zpow₀,hv,← hY,← zpow_natCast,← zpow_mul]
        push_cast
        rfl
  exact ⟨v,(branchValuation_of_signedUnit F Q s pr hi (stripRootDerivative F hs s hi)
    _ _ v hFac).1,hv,hres.trans (auth.residue i)⟩

end MarkedValue

section Orbit

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)

/-- If a marked center does not occur in the reached divisor, the
actual principal orbit word cannot vanish at that root. The proof
uses the fixed marked center and evaluation on its own local chart. -/
theorem orbit_eval_ne_zero (W : V) (P : K[X]) (hP : P ≠ 0)
    (hOrbit : postNormPrefix D W Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q P) (basePolynomial_map_ne_zero hP)))
    (s : K) (hRoot : F.IsRoot s) (hW : W (.inl (markedAffineCenter (q := Q) hs s hRoot)) = 0) :
    P.eval s ≠ 0 := by
  let a := coverPolynomial F Q P
  let hA : a ≠ 0 := basePolynomial_map_ne_zero hP
  let place := markedAffineCenter (q := Q) hs s hRoot
  have hCoeff : coverAffinePrincipalCoeff F Q a place = 0 := by
    have H := congrArg (fun E : V => E (.inl place)) hOrbit
    change postNormPrefix D W Q (.inl place) = coverAffinePrincipalCoeff F Q a place at H
    rw [nextNorm_prefix_at_mark D hs,hW,mul_zero] at H
    exact H.symm
  have hVal : stripMarkValuation F Q hs s hRoot a = 1 := by
    let : IsDedekindDomain (CoverAffineIntegral F Q) := integralClosure.isDedekindDomain K[X] (RatFunc K) L
    let : IsFractionRing (CoverAffineIntegral F Q) L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
    rw [← branchGlobalValuation_eq_strip]
    change place.valuation L a = 1
    have Hv := coverAffinePrincipalCoeff_value F Q a hA place
    rw [hCoeff] at Hv
    simpa using Hv.symm
  let pr := branchRootProof F Q s hRoot
  obtain ⟨z,hz,hRes⟩ := branchValue_of_valuation_one F Q s pr hRoot
    (stripRootDerivative F hs s hRoot) a hA hVal
  let y : BranchRing F Q s pr :=
    algebraMap (Chart F Q) _ (AdjoinRoot.of (equation F Q) P)
  have hy : branchFieldMap F Q s pr y = a := by
    change coverMarkFieldMap F (Nat.succ_ne_zero n) s pr
      (algebraMap (Chart F Q) _ (AdjoinRoot.of (equation F Q) P)) = a
    rw [coverMarkFieldMap_on_chart,coverChartMap_of]
    rfl
  have hEq : y = (z : BranchRing F Q s pr) :=
    branchFieldMap_injective F Q s pr (hy.trans hz)
  have hEv : localResidue (branchEval F Q s pr) y = P.eval s := by
    change localResidue (branchEval F Q s pr)
      (algebraMap (Chart F Q) _ (AdjoinRoot.of (equation F Q) P)) = P.eval s
    rw [localResidue_map]
    simp [evalPoint]
  exact hEv ▸ hEq.symm ▸ hRes

end Orbit

section Issued

open PrimaryReachedOwner (Tower Old Next scalar NextGeometry orbit_word_nonzero)
open FinishedFieldHandoff (Finished mapWord)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local instance scalarAuthNextDecEq : DecidableEq K := Classical.decEq _

variable {F : (Next T)[X]} {d u s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))] in
/-- Transport the exact formula through the same earlier map used
by the issued row. This is purely a comparison of literal words. -/
theorem issued_formula (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F) (j : (Old T)[X])
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T)) :
    let t := scalar T b.selected
    let j' := j.map (scalar T)
    φ target = C (F.derivative.eval t ^ b.r / j'.eval t) * j' * (X-C t)^b.r := by
  dsimp only
  let e := scalar T
  let t := e b.selected
  let j' := j.map e
  have hDer : F.derivative.eval t = e ((φ b.cover).derivative.eval b.selected) := by
    rw [← hf,FinishedFieldHandoff.word_polynomial,Polynomial.derivative_map]
    exact eval_map_apply e b.selected
  have hJ (z : Old T) : j'.eval (e z) = e (j.eval z) := eval_map_apply e z
  rw [hTarget,hDer,hJ]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,map_div₀,map_pow,e]

/-- Same normalized target and same reached geometry; the only extra
geometric input is zero at each actual off-selected marked center. -/
theorem of_issued (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (i : Fin m) (hMark : scalar T b.selected = tp i)
    (W : SplitCoverDivisor F Q) (j : (Old T)[X]) (hGeom : NextGeometry T D hs hq b W j)
    (hOff : ∀ k (hr : F.IsRoot (tp k)), tp k ≠ scalar T b.selected →
      W (.inl (markedAffineCenter (q := Q) hs (tp k) hr)) = 0)
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T)) :
    RoundedBranchScalarsAuth F (algebraMap K[X] (RatFunc K) (φ target)) target (scalar T b.selected) tp b.r := by
  let e := scalar T
  let t := e b.selected
  let j' := j.map e
  have ht : F.IsRoot t := by
    change F.IsRoot (scalar T b.selected)
    rw [hMark]
    exact cubicBranch_originalRoot tp hprod i
  have hj : j'.eval t ≠ 0 := by
    change (j.map e).eval (e b.selected) ≠ 0
    rw [eval_map_apply]
    exact (_root_.map_ne_zero e).mpr hGeom.offmark
  have hH := issued_formula T b hf j target hTarget
  refine of_formula hs t ht tp b.r j' hj (fun k hk => ?_) target hH
  let P := (j*(X-C b.selected)^b.r).map e
  have hP : P ≠ 0 := orbit_word_nonzero T b j hGeom.offmark
  have hz := cubicBranch_originalRoot tp hprod k
  have hn := orbit_eval_ne_zero D hs W P hP hGeom.orbit (tp k) hz (hOff k hz hk)
  intro hzero
  apply hn
  change ((j*(X-C b.selected)^b.r).map e).eval (tp k) = 0
  rw [Polynomial.map_mul,eval_mul,show j.map e = j' from rfl,hzero,zero_mul]

end Issued
end
end PrimeFieldFactorization.RiemannRoch.ReachedScalarAuth
