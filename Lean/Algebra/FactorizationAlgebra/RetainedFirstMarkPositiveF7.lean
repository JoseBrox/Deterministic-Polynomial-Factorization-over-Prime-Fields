module

public import FactorizationAlgebra.RetainedFirstMarkRootedN4
public import Mathlib.Algebra.Field.ZMod

/-! A genuinely admissible first marked F7 norm call, on Y^3=X^3-X
at t=0. The explicit witness is a=Y−X, not a value from the N4 solver.
The solved vector, however, must come from the actual composed caller. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial WithZero PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstMarkPositiveF7
noncomputable section

open IsDedekindDomain

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
abbrev k := ZMod 7
def F : k[X] := X^3-X
def tp : Fin 3 → k := ![0,1,6]

theorem F_prod : F = ∏ j, (X-C (tp j)) := by
  rw [Fin.prod_univ_three]
  change X^3-X = (X-C (0 : k)) * (X-C (1 : k)) * (X-C (6 : k))
  rw [show (6 : k) = -1 by decide,map_zero,map_neg,map_one]
  ring

theorem hsep : F.Separable := by
  rw [F_prod]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr
    (by decide : ∀ x y : Fin 3, tp x = tp y → x = y)

theorem hsplit : F.Splits := by
  rw [F_prod]
  exact Splits.prod (fun _ _ => Splits.X_sub_C _)

theorem hm : F.Monic := by
  unfold F
  exact (monic_X_pow 3).sub_of_left (by simp)

theorem hd : F.natDegree = (2+1)*1 := by
  unfold F
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

theorem ht : F.IsRoot (0 : k) := by
  change F.eval 0 = 0
  simp [F]

theorem h3 : (((2+1 : ℕ) : k)) ≠ 0 := by decide
theorem hder : F.derivative.eval 0 = -1 := by norm_num [F,derivative_pow]
theorem hder' : F.derivative.eval 0 ≠ 0 := hder.symm ▸ neg_ne_zero.mpr one_ne_zero

theorem hz : IsPrimitiveRoot (2 : k) (2+1) :=
  have : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

theorem hI : Irreducible (coverKummerPolynomial F (2+1)) :=
  cover_kummer_irreducible F (by decide : Nat.Prime (2+1)) 0 ht hder'
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩

abbrev Kb := RatFunc k
abbrev Lf := CoverFunctionField F (2+1)
abbrev B := CoverAffineIntegral F (2+1)
abbrev P := HeightOneSpectrum B
abbrev V := SplitCoverDivisor F (2+1)

local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F (by decide : Nat.Prime (2+1)) 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F (by decide : Nat.Prime (2+1)) 0 ht hder' 2 hz).2.1

def D : SplitKummerInfinityData F (2+1) 1 :=
  normalizedKummerInfinityData F (2+1) 1 hm hd h3 2 hz

abbrev divD := coverPrincipalFinsupp D
abbrev deckD := coverPrincipalFinsuppDeck D
abbrev σ := coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one
local notation "ord" => coverAffinePrincipalCoeff F (2+1)
local instance : DecidableEq P := Classical.decEq P
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

def Cpl : k[X] →+* Lf := (AdjoinRoot.of (coverKummerPolynomial F (2+1))).comp
  (algebraMap k[X] Kb)
def x : Lf := Cpl X
def y : Lf := coverBranchCoordinate (F := F) (q := (2+1))
def a₀ : Lf := y-x
def b₀ : Lf := y^2+y*x+x^2
def p₀ : P := markedAffineCenter (q := (2+1)) hsep 0 ht

theorem x_ne_zero : x ≠ 0 := basePolynomial_map_ne_zero X_ne_zero

theorem ab_eq : a₀*b₀ = -x := by
  calc
    _ = y^3-x^3 := by unfold a₀ b₀; ring
    _ = Cpl F-x^3 := by
      exact congrArg (fun g : Lf => g-x^3) (coverBranchCoordinate_pow (F := F) (q := (2+1)))
    _ = _ := by
      change Cpl (X^3-X)-(Cpl X)^3 = -(Cpl X)
      rw [map_sub,map_pow]
      ring

theorem a₀_ne_zero : a₀ ≠ 0 := fun h =>
  (neg_ne_zero.mpr x_ne_zero) (by simpa only [h,zero_mul] using ab_eq.symm)
theorem b₀_ne_zero : b₀ ≠ 0 := fun h =>
  (neg_ne_zero.mpr x_ne_zero) (by simpa only [h,mul_zero] using ab_eq.symm)

def a : Lfˣ := Units.mk0 a₀ a₀_ne_zero
def E : V := firstRamificationLift (q := (2+1)) hsep 0 ht
def E₀ : V := infinityDivisorOfSheets (![(-1 : ℤ),0,1] : Fin (2+1) → ℤ)

private theorem y_int : IsIntegral k[X] y := by
  let c := affineChartEquiv D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
  apply (IsIntegralClosure.isIntegral_iff (A := B)).mpr
  refine ⟨c (yCoord F (2+1)),?_⟩
  rw [affineChartEquiv_value,coverChartMap_y]
  rfl

private theorem x_int : IsIntegral k[X] x :=
  isIntegral_algebraMap (R := k[X]) (A := Lf)

private theorem ord_mul_exact (v w : Lf) (hv : v ≠ 0) (hw : w ≠ 0) (p : P) :
    ord (v*w) p = ord v p + ord w p := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,log_mul ((_root_.map_ne_zero (p.valuation Lf)).mpr hv)
    ((_root_.map_ne_zero (p.valuation Lf)).mpr hw)]
  ring

theorem a_affine_order (p : P) : ord a₀ p = if p = p₀ then 1 else 0 := by
  have hxord : ord x p = if p = p₀ then 3 else 0 := by
    have H := markedLinear_affine_pullback (q := (2+1)) hsep 0 ht p
    rw [map_zero,sub_zero] at H
    exact H
  by_cases h : p = p₀
  · subst p
    rw [ite_eq_left rfl] at hxord ⊢
    let v := p₀.valuation Lf
    have hxv : v x = exp (-3 : ℤ) := by
      have H := coverAffinePrincipalCoeff_value F (2+1) x x_ne_zero p₀
      rw [hxord] at H
      exact H.symm
    have hyv : v y = exp (-1 : ℤ) := by
      change (markedAffineCenter (q := (2+1)) hsep 0 ht).valuation Lf y = _
      rw [markedAffineCenter,branchGlobalValuation_eq_strip,y,coverBranchCoordinate,← coverChartMap_y F (2+1)]
      exact stripMarkValuation_y F (2+1) hsep 0 ht
    have hv : v x < v y := by rw [hxv,hyv,exp_lt_exp]; decide
    unfold a₀ coverAffinePrincipalCoeff
    change -log (v (y-x)) = 1
    rw [v.map_sub_eq_of_lt_left hv,hyv,log_exp,neg_neg]
  · have H := ord_mul_exact a₀ b₀ a₀_ne_zero b₀_ne_zero p
    rw [ab_eq] at H
    have Hx : ord (-x) p = ord x p := by simp [coverAffinePrincipalCoeff]
    rw [Hx,hxord,ite_eq_right h] at H
    rw [ite_eq_right h]
    have ha := (coverAffine_integral_iff_nonnegative_orders a₀ a₀_ne_zero).mp
      (y_int.sub x_int) p
    have hb := (coverAffine_integral_iff_nonnegative_orders b₀ b₀_ne_zero).mp
      (((y_int.pow 2).add (y_int.mul x_int)).add (x_int.pow 2)) p
    omega

private theorem laurent_unit_order (s : PowerSeries k) (hs : s.constantCoeff ≠ 0) (m : ℤ) :
    (infinityMonomial m * infinityPS s).order = m := by
  have hs' : s ≠ 0 := fun h => hs (by rw [h,map_zero])
  have hi : infinityPS s ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hs'
  have ho : s.order = 0 := by
    by_contra h
    exact hs (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) hi,HahnSeries.order_single one_ne_zero,
    laurent_order_of_powerSeries s hs',ho]
  simp

private theorem x_inf (j : Fin (2+1)) : coverInfinityMap D j x = infinityMonomial (-1) := by
  change coverInfinityMap D j (coverPolynomial F (2+1) X) = _
  rw [coverInfinityMap_x,← zpow_neg_one,← RatFunc.single_zpow]

private def S (j : Fin (2+1)) : PowerSeries k := infinitySheet D.S D.alpha j

private theorem S_const (j : Fin (2+1)) : (S j).constantCoeff = D.alpha j := by
  simp [S,infinitySheet,D.constant_eq]

private theorem y_inf (j : Fin (2+1)) :
    coverInfinityMap D j y = infinityMonomial (-1) * infinityPS (S j) := by
  rw [y,coverBranchCoordinate,coverInfinityMap_y D j]
  rfl

private theorem alpha_zero : D.alpha (0 : Fin (2+1)) = 1 := by
  rw [D.sheet_eq]
  simp

theorem a_infinity_order (j : Fin (2+1)) :
    coverInfinityOrder D j a₀ = if j = 0 then 1 else -1 := by
  by_cases h : j = 0
  · subst j
    rw [ite_eq_left rfl]
    have hbmap : coverInfinityMap D 0 b₀ = infinityMonomial (-2) *
        infinityPS ((S 0)^2+S 0+1) := by
      have hM : (infinityMonomial (-1) : LaurentSeries k)^2 = infinityMonomial (-2) := by
        rw [pow_two,infinityMonomial_mul]; norm_num
      rw [b₀,map_add,map_add,map_mul,map_pow,map_pow,y_inf,x_inf,
        map_add,map_add,map_pow,map_one,← hM]
      ring
    have hb0 : (((S 0)^2+S 0+1)).constantCoeff ≠ 0 := by
      rw [map_add,map_add,map_pow,map_one,S_const,alpha_zero]
      decide
    have hb : (coverInfinityMap D 0 b₀).order = -2 := by
      rw [hbmap]
      exact laurent_unit_order _ hb0 (-2)
    have hprod := congrArg (fun f : Lf => (coverInfinityMap D 0 f).order) ab_eq
    change (coverInfinityMap D 0 (a₀*b₀)).order = (coverInfinityMap D 0 (-x)).order at hprod
    rw [map_mul,HahnSeries.order_mul ((_root_.map_ne_zero (coverInfinityMap D 0)).mpr a₀_ne_zero)
      ((_root_.map_ne_zero (coverInfinityMap D 0)).mpr b₀_ne_zero),hb,map_neg,x_inf,
      HahnSeries.order_neg,HahnSeries.order_single one_ne_zero] at hprod
    change (coverInfinityMap D 0 a₀).order = 1
    omega
  · rw [ite_eq_right h]
    have hneq : D.alpha j ≠ 1 := fun H => h (D.sheets_distinct (H.trans alpha_zero.symm))
    have ha0 : (S j-1).constantCoeff ≠ 0 := by rw [map_sub,map_one,S_const]; exact sub_ne_zero.mpr hneq
    have H : coverInfinityMap D j (y-x) = infinityMonomial (-1) * infinityPS (S j-1) := by
      rw [map_sub,y_inf,x_inf,map_sub,map_one,mul_sub,mul_one]
    change (coverInfinityMap D j (y-x)).order = _
    rw [H]
    exact laurent_unit_order _ ha0 (-1)

theorem a_N0 : E = divD a + (E₀ - deckD E₀) := by
  ext p
  cases p with
  | inl p =>
    rw [E,firstRamificationLift,sub_apply,add_apply,sub_apply,coverPrincipalFinsuppDeck_apply]
    change _ = divD a (.inl p) +
      (E₀ (.inl p) - E₀ (.inl (coverGaloisPlacePullback (A := k[X]) σ p)))
    simp only [E₀,infinityDivisorOfSheets_affine,sub_self,add_zero,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
    change (Finsupp.single (Sum.inl p₀) (1:ℤ) : V) (.inl p) -
      (Finsupp.single (.inr 0) (1:ℤ) : V) (.inl p) = ord a₀ p
    rw [Finsupp.single_eq_of_ne (by simp : (.inl p : CoverPrincipalPlace F (2+1)) ≠ .inr 0),
      sub_zero,a_affine_order]
    by_cases h : p = p₀
    · subst p
      rw [Finsupp.single_eq_same,ite_eq_left rfl]
    · have hp : Sum.inl p ≠
          (Sum.inl p₀ : CoverPrincipalPlace F (2+1)) := Sum.inl_injective.ne h
      rw [Finsupp.single_eq_of_ne hp,ite_eq_right h]
  | inr j =>
    rw [E,firstRamificationLift,sub_apply,add_apply,sub_apply,coverPrincipalFinsuppDeck_apply]
    change _ = divD a (.inr j) + (E₀ (.inr j) - E₀ (.inr ((finRotate (2+1)).symm j)))
    simp only [E₀,infinityDivisorOfSheets_infinity,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
    change _ = coverInfinityOrder D j a₀ + _
    rw [a_infinity_order,Finsupp.single_eq_of_ne
      (by simp : (.inr j : CoverPrincipalPlace F (2+1)) ≠ .inl (markedAffineCenter hsep 0 ht)),
      Finsupp.single_apply]
    fin_cases j <;> simp only [Sum.inr.injEq] <;> decide

private def cEmb : k →+* Lf :=
  (algebraMap Kb Lf).comp (coverConstant (k := k))
private def z : Lf := cEmb 2

theorem a_norm : Algebra.norm Kb (a : Lf) = firstMarkN4Target (F := F) (0 : k) := by
  classical
  have ho := n4Cover_order D
  have hc := n4Cover_card D
  have hBij : Function.Bijective (fun j : Fin (2+1) => σ^j.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro i j h
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
      · simpa only [ho,Set.mem_Iio] using i.isLt
      · simpa only [ho,Set.mem_Iio] using j.isLt
    · rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]
  let e := Equiv.ofBijective _ hBij
  have hy : σ y = z*y := by
    have H := coverKummerGenerator_y F (2+1) D.zeta D.zeta_pow_eq_one
    rw [coverChartMap_y] at H
    exact H
  have hx : σ x = x := AlgEquiv.commutes σ _
  have hz' : σ z = z := AlgEquiv.commutes σ _
  have hs₀ : σ a₀ = z*y-x := by rw [a₀,map_sub,hy,hx]
  have hs₁ : (σ^2) a₀ = z^2*y-x := by
    rw [pow_two,AlgEquiv.mul_apply,hs₀,map_sub,map_mul,hz',hy,hx]
    ring
  have hpow : z^3 = 1 := by
    unfold z
    rw [← map_pow,show (2 : k)^3 = 1 by decide,map_one]
  have hsum : z+z^2+1 = 0 := by
    have H := congrArg cEmb (show (2 : k)+2^2+1 = 0 by decide)
    simpa only [z,map_add,map_pow,map_one,map_zero] using H
  apply (algebraMap Kb Lf).injective
  change algebraMap Kb Lf (Algebra.norm Kb a₀) = _
  rw [Algebra.norm_eq_prod_automorphisms]
  calc
    _ = ∏ j : Fin (2+1), (σ^j.val) a₀ := (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = a₀ * (σ a₀) * ((σ^2) a₀) := by rw [Fin.prod_univ_three]; simp
    _ = y^3-x^3 := by
      rw [hs₀,hs₁,a₀]
      calc
        _ = z^3*y^3-(z+z^2+z^3)*y^2*x+(z+z^2+1)*y*x^2-x^3 := by ring
        _ = _ := by rw [hpow,hsum]; simp only [one_mul,zero_mul,sub_zero,add_zero]
    _ = -x := by rw [← ab_eq]; unfold a₀ b₀; ring
    _ = _ := by
      rw [firstMarkN4Target,hder,map_zero,sub_zero]
      change -Cpl X = Cpl (C (-1) * X)
      simp

def refRoot (c : k) : Option k :=
  if c = 1 then some 2 else if c = 6 then some 3 else none

def port : RetainedScalarRootPort k (2+1) := ⟨refRoot,by decide,by decide⟩

theorem hport : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some #v[1,3,2] := by
  apply (firstMarkRootTable_exact _ _ _ _ _).mpr
  rw [hder]
  intro j
  fin_cases j <;> decide

theorem hp : (2+1).Prime := by decide
private theorem ho : Odd (2+1) := by decide

/-- A positive first-mark solve with the actual explicit N0 witness.
Neither the bounded vector nor the returned norm unit is supplied.
The adapted finite divisor is tied to that same returned unit. -/
theorem composed_success :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots) (A₁ : V),
      let source := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hroot
      let G := firstMarkN4Target (F := F) (0 : k)
      let cols := fun i : Fin (2+1) × Fin (2+1) => firstMarkInfinityReducedValue (n := 2) D 0 i.1 i.2
      let w := fun i : Fin (2+1) × Fin (2+1) => firstMarkInfinityWidth (n := 2) 1 i.1 i.2
      let pack := normCommonPackedCols Prod.fst cols
      let Cframe := branchSourceCRTFrame tp source hp hsep D.zeta D.zeta_pow_eq_one pack
      let Lframe := (normBoundaryChange (fun _ : Fin (2+1) => 1)).comp
        (normGaugeFiniteLeadingFrame D E G Prod.fst cols w)
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      out.roots = #v[1,3,2] ∧
      solveBoundedNormRelation w F Cframe (n2KernelCols D.zeta)
        (normLeadingEntries Lframe) normLeadingTarget = some (out.u,out.y) ∧
      solveBoundedNormN4Power D w Cframe (n2KernelCols D.zeta) Lframe G pack = some out.unit ∧
      (out.unit : Lf) = n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients pack out.u) 2) ∧
      Algebra.norm Kb (out.unit : Lf) = -algebraMap k[X] Kb X ∧
      divD out.unit = E - (A₁ - deckD A₁) ∧ 0 ≤ A₁ ∧
      splitCoverDivisorDegree A₁ ≤ 6 ∧ ∀ j : Fin (2+1), A₁ (.inr j) = 0 := by
  obtain ⟨out,hroot,A₁,hr,hsolve,hn4,hn,hw,ha,he,hdeg,hinf⟩ :=
    runFirstMarkRootedN4_exact (n := 2) D hsep 0 ht port tp F_prod hp
      (by decide : 1 ≤ 1) E₀ a a_N0 a_norm ho h3 hsplit
  refine ⟨out,hroot,A₁,hr,Option.some.inj (hroot.symm.trans hport),
    hsolve,hn4,hw,?_,ha,he,?_,hinf⟩
  · rw [hn,firstMarkN4Target,hder,map_zero,sub_zero]
    simp
  · rw [hd] at hdeg
    exact hdeg

end
end PrimeFieldFactorization.FirstMarkPositiveF7
