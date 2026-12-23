module

public import FactorizationAlgebra.RetainedFinitePlaceFrobenius
public import FactorizationAlgebra.RetainedUnramifiedCoboundaryOrbit
public import FactorizationAlgebra.RetainedConstantPrimeComap
public import FactorizationAlgebra.RetainedUpperFactorCycle
public import FactorizationAlgebra.RetainedOffBranchBlockOrder
public import FactorizationAlgebra.AffineUnramifiedFiber
public import RetainedCoefficientFrobeniusF7
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FinitePlaceFrobeniusF7
open AffineFieldExtensionF7
noncomputable section

local notation "k" => ZMod 7
local instance finiteFrobPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance finiteFrobF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance finiteFrobF49Finite : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)
local instance finiteFrobCoverIrred :
    Fact (Irreducible (coverKummerPolynomial (radicand.map (algebraMap k K49)) 2)) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance finiteFrobTwo : NeZero 2 := ⟨by decide⟩

local notation "Fext" => radicand.map (algebraMap k K49)
local notation "A" => Chart Fext 2
local notation "B" => CoverAffineIntegral Fext 2
local notation "Hpoly" => equation Fext 2

theorem two_ne : (2:K49) ≠ 0 := by
  intro h
  exact (by decide : (2:k) ≠ 0)
    ((algebraMap k K49).injective ((map_ofNat (algebraMap k K49) 2).trans
      (h.trans (map_zero _).symm)))

theorem minus_one_primitive : IsPrimitiveRoot (-1 : K49) 2 := by
  have hp : IsPrimitiveRoot (-1 : k) 2 := by
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  simpa only [map_neg,map_one] using hp.map_of_injective (algebraMap k K49).injective

theorem geom_squarefree : Squarefree Fext := by
  have H := (separable_X_pow_sub_C (n := 2) (1:K49) two_ne one_ne_zero).squarefree
  simpa only [radicand,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,C_1]
    using H
local notation "aEquiv" => affineChartEquiv (-1 : K49) minus_one_primitive two_ne geom_squarefree
local notation "frobPull" =>
  FinitePlaceFrobenius.pullback K49 radicand 2 (-1 : K49) minus_one_primitive two_ne geom_squarefree
local notation "fr" => FiniteField.frobeniusAlgHom k K49

def closureEval (s : K49) (hs : s^2 = (Fext).eval (e 2)) : B →+* K49 :=
  (evalPoint Fext 2 (e 2) s hs).toRingHom.comp (aEquiv).symm.toRingEquiv.toRingHom

theorem closureEval_ideal_nonzero (s : K49) (hs : s^2 = (Fext).eval (e 2)) :
    RingHom.ker (closureEval s hs) ≠ ⊥ := by
  let x := aEquiv (AdjoinRoot.of Hpoly (X-C (e 2)))
  have hx : x ∈ RingHom.ker (closureEval s hs) := by
    rw [RingHom.mem_ker]
    change evalPoint Fext 2 (e 2) s hs ((aEquiv).symm (aEquiv _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rw [map_sub (AdjoinRoot.of Hpoly)]
    rw [map_sub (evalPoint Fext 2 (e 2) s hs)]
    change evalPoint Fext 2 (e 2) s hs (xCoord Fext 2) -
      evalPoint Fext 2 (e 2) s hs (algebraMap K49 A (e 2)) = _
    rw [evalPoint_x,AlgHom.commutes]
    exact sub_self _
  intro hb
  rw [hb,Ideal.mem_bot] at hx
  have ha := (aEquiv).injective (hx.trans (map_zero aEquiv).symm)
  have he := congrArg (coverChartMap Fext 2) ha
  rw [coverChartMap_of,map_zero] at he
  exact X_sub_C_ne_zero _ ((RatFunc.algebraMap_injective K49)
    ((algebraMap (RatFunc K49) (CoverFunctionField Fext 2)).injective
      (he.trans (map_zero _).symm) |>.trans (map_zero _).symm))

def namedPlace (s : K49) (hs : s^2 = (Fext).eval (e 2)) : HeightOneSpectrum B :=
  ⟨RingHom.ker (closureEval s hs),RingHom.ker_isPrime _,closureEval_ideal_nonzero s hs⟩

private theorem u_frob : fr u = -u := by
  change u ^ Fintype.card k = -u
  rw [ZMod.card]
  calc
    u^7 = (u^2)^3 * u := by rw [← pow_mul]; exact pow_succ u 6
    _ = e ((3:k)^3) * u := by rw [square_u,map_pow]
    _ = e (-1) * u := by rfl
    _ = -u := by rw [map_neg,map_one,neg_one_mul]

theorem plus_at : u^2 = (Fext).eval (e 2) := positive_point
theorem minus_at : (-u)^2 = (Fext).eval (e 2) := negative_point

private theorem chart_points :
    (evalPoint Fext 2 (e 2) u plus_at).toRingHom.comp
      (MarkedCoefficientFrobenius.chart K49 radicand 2) =
    (fr).toRingHom.comp (evalPoint Fext 2 (e 2) (-u) minus_at).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro P
    change evalPoint Fext 2 (e 2) u plus_at
        (MarkedCoefficientFrobenius.chart K49 radicand 2 (AdjoinRoot.of Hpoly P)) =
      fr (evalPoint Fext 2 (e 2) (-u) minus_at (AdjoinRoot.of Hpoly P))
    rw [MarkedCoefficientFrobenius.chart_of]
    have h₀ (s : K49) (hs : s^2 = (Fext).eval (e 2)) (p : K49[X]) :
        evalPoint Fext 2 (e 2) s hs (AdjoinRoot.of Hpoly p) = p.eval (e 2) := by
      rw [evalPoint,AdjoinRoot.liftAlgHom_of]
      rfl
    rw [h₀,h₀]
    have h : fr (e 2) = e 2 := (fr).commutes (2:k)
    have H' := eval_map_apply (fr).toRingHom (e 2) (p := P)
    change (P.map (fr).toRingHom).eval (fr (e 2)) = fr (P.eval (e 2)) at H'
    rwa [h] at H'
  · change evalPoint Fext 2 (e 2) u plus_at
        (MarkedCoefficientFrobenius.chart K49 radicand 2 (yCoord Fext 2)) =
      fr (evalPoint Fext 2 (e 2) (-u) minus_at (yCoord Fext 2))
    rw [MarkedCoefficientFrobenius.chart_Y,evalPoint_y,evalPoint_y,map_neg,u_frob,neg_neg]

/-- At X=2 the two actual primes over F49 are interchanged on
pullback. This is not a fixed selected ramification point. -/
theorem moving_prime :
    frobPull (namedPlace u plus_at) = namedPlace (-u) minus_at ∧
      namedPlace u plus_at ≠ namedPlace (-u) minus_at := by
  constructor
  · apply HeightOneSpectrum.ext
    ext x
    change closureEval u plus_at
        (FinitePlaceFrobenius.integralEquiv K49 radicand 2 (-1:K49)
          minus_one_primitive two_ne geom_squarefree x) = 0 ↔
      closureEval (-u) minus_at x = 0
    have H := DFunLike.congr_fun chart_points ((aEquiv).symm x)
    change evalPoint Fext 2 (e 2) u plus_at
        (MarkedCoefficientFrobenius.chart K49 radicand 2 ((aEquiv).symm x)) =
      fr (closureEval (-u) minus_at x) at H
    rw [show closureEval u plus_at
        (FinitePlaceFrobenius.integralEquiv K49 radicand 2 (-1:K49)
          minus_one_primitive two_ne geom_squarefree x) =
        evalPoint Fext 2 (e 2) u plus_at
          (MarkedCoefficientFrobenius.chart K49 radicand 2 ((aEquiv).symm x)) from by
          change evalPoint Fext 2 (e 2) u plus_at ((aEquiv).symm (aEquiv _)) = _
          rw [AlgEquiv.symm_apply_apply]; rfl, H]
    exact map_eq_zero_iff (fr) (fr).injective
  · intro he
    let x := aEquiv (yCoord Fext 2 - algebraMap K49 A u)
    have h (s : K49) (hs : s^2 = (Fext).eval (e 2)) : closureEval s hs x = s-u := by
      change evalPoint Fext 2 (e 2) s hs ((aEquiv).symm (aEquiv _)) = _
      rw [AlgEquiv.symm_apply_apply,map_sub,evalPoint_y,AlgHom.commutes]
      rfl
    have hx : x ∈ (namedPlace u plus_at).asIdeal := by
      change closureEval u plus_at x = 0
      rw [h,sub_self]
    have hy : x ∈ (namedPlace (-u) minus_at).asIdeal := he ▸ hx
    change closureEval (-u) minus_at x = 0 at hy
    rw [h,sub_eq_zero] at hy
    exact points_distinct hy.symm

local notation "L" => CoverFunctionField Fext 2
local notation "Base" => RatFunc K49
local notation "hI" => CoefficientFrobeniusF7.cover_irreducible
local notation "δ" => coverKummerGenerator Fext 2 (-1:K49) minus_one_primitive.pow_eq_one
local notation "deckPull" => coverGaloisPlacePullback («A» := K49[X]) δ
local notation "w" => namedPlace u plus_at
local notation "g₂" => ((X-C (e 2)) : K49[X])
private def pTwo : {g : K49[X] // Irreducible g} := ⟨g₂, irreducible_X_sub_C (e 2)⟩
local notation "FixGal" => (L ≃ₐ[Base] L)

local instance orbitF7Finite : FiniteDimensional Base L := (AdjoinRoot.powerBasis (hI).ne_zero).finite
local instance orbitF7Galois : IsGalois Base L :=
  (coverKummer_galois_degree Fext (by decide : 2 ≠ 0) hI _ minus_one_primitive).1
local instance orbitF7AutFintype : Fintype FixGal := AlgEquiv.fintype Base L
local instance orbitF7Dedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K49[X] Base L
local instance orbitF7Fraction : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension Base L

private theorem pull_deck_at_two : deckPull w = namedPlace (-u) minus_at := by
  let d := deckChart Fext 2 (-1:K49) minus_one_primitive.pow_eq_one
  have he : (evalPoint Fext 2 (e 2) u plus_at).comp d = evalPoint Fext 2 (e 2) (-u) minus_at := by
    apply ext_point Fext 2
    · change evalPoint Fext 2 (e 2) u plus_at
        (deckChart Fext 2 (-1:K49) minus_one_primitive.pow_eq_one (xCoord Fext 2)) =
          evalPoint Fext 2 (e 2) (-u) minus_at (xCoord Fext 2)
      rw [deckChart_x,evalPoint_x,evalPoint_x]
    · change evalPoint Fext 2 (e 2) u plus_at
        (deckChart Fext 2 (-1:K49) minus_one_primitive.pow_eq_one (yCoord Fext 2)) =
          evalPoint Fext 2 (e 2) (-u) minus_at (yCoord Fext 2)
      rw [deckChart_y,map_mul,AlgHom.commutes,evalPoint_y,evalPoint_y,map_neg,map_one,neg_one_mul]
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  let r := galRestrict K49[X] Base L B δ
  change closureEval u plus_at (r b) = 0 ↔ closureEval (-u) minus_at b = 0
  have h : r b = aEquiv (d ((aEquiv).symm b)) := by
    apply IsIntegralClosure.algebraMap_injective B K49[X] L
    change algebraMap B L ((galRestrict K49[X] Base L B δ) b) = _
    rw [algebraMap_galRestrict_apply K49[X] δ b,affineChartEquiv_value]
    have H := DFunLike.congr_fun
      (coverKummerGenerator_agrees_chart Fext 2 (-1:K49) minus_one_primitive.pow_eq_one)
      ((aEquiv).symm b)
    change δ (coverChartMap Fext 2 ((aEquiv).symm b)) = _ at H
    rwa [← affineChartEquiv_value (-1:K49) minus_one_primitive two_ne geom_squarefree,
      AlgEquiv.apply_symm_apply] at H
  rw [h]
  change evalPoint Fext 2 (e 2) u plus_at ((aEquiv).symm (aEquiv _)) = 0 ↔ _
  rw [AlgEquiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (· = 0) (DFunLike.congr_fun he ((aEquiv).symm b)))

private theorem w_over : (w).asIdeal.LiesOver (coverPolynomialPlace pTwo).asIdeal := by
  refine ⟨?_⟩
  apply Ideal.ext
  intro p
  change p ∈ Ideal.span {g₂} ↔ closureEval u plus_at (algebraMap K49[X] B p) = 0
  have ebase : aEquiv (AdjoinRoot.of Hpoly p) = algebraMap K49[X] B p := (aEquiv).commutes p
  rw [← ebase]
  change p ∈ Ideal.span {g₂} ↔
    evalPoint Fext 2 (e 2) u plus_at ((aEquiv).symm (aEquiv _)) = 0
  rw [AlgEquiv.symm_apply_apply,Ideal.mem_span_singleton,dvd_iff_isRoot]
  have H : evalPoint Fext 2 (e 2) u plus_at (AdjoinRoot.of Hpoly p) = p.eval (e 2) := by
    rw [evalPoint,AdjoinRoot.liftAlgHom_of]
    rfl
  rw [H]
  rfl

/-- At the genuine translated fibre X=2 (not a branch point),
coefficient Frobenius has the nonzero deck rotation k=1.
Use norm-one a=1 and actual c=X−2 to test a nonzero order sum 2. -/
theorem actual_rotating_orbit_order :
    frobPull w = deckPull w ∧ w ≠ deckPull w ∧
    let C := coverPolynomial Fext 2 g₂
    let s := ∑ d : FixGal,
      coverAffinePrincipalCoeff Fext 2 C (coverGaloisPlacePullback («A» := K49[X]) (K := Base) («L» := L) («B» := B) d w)
    s = 2 ∧ (2 : ℤ) ∣ s := by
  classical
  refine ⟨moving_prime.1.trans pull_deck_at_two.symm, pull_deck_at_two.symm ▸ moving_prime.2, ?_⟩
  let C := coverPolynomial Fext 2 g₂
  let c := Units.mk0 C (basePolynomial_map_ne_zero (X_sub_C_ne_zero _))
  have hg : ¬ g₂ ∣ Fext := by
    rw [dvd_iff_isRoot,IsRoot]
    change (radicand.map e).eval (e 2) ≠ 0
    rw [new_specialization]
    exact (map_ne_zero e).mpr (by decide : (3:k) ≠ 0)
  let _ : Fact (Irreducible g₂) := ⟨irreducible_X_sub_C _⟩
  let Q : (affineBaseIdeal g₂).primesOver B := ⟨(w).asIdeal,(w).isPrime,w_over⟩
  have he : (w).asIdeal.ramificationIdx K49[X] = 1 :=
    affineOffBranch_ramificationIdx_one (-1:K49) minus_one_primitive two_ne geom_squarefree hg Q
  have H := UnramifiedCoboundaryOrbit.dvd_order_sum_of_rotation
    (F := radicand) (q := 2) (-1:K49) minus_one_primitive two_ne geom_squarefree pTwo w w_over he
    (1:Lˣ) c 1 1 (by rw [map_neg,map_one])
    (by simpa only [Function.iterate_one,pow_one] using moving_prime.1.trans pull_deck_at_two.symm)
    (by
      change CoefficientFrobenius.scheduled K49 radicand 2 1 / 1 = δ C / C
      rw [map_one,div_one,show δ C = C from (δ).commutes _]
      exact (div_self c.ne_zero).symm)
    (by
      change (2:ℤ) ∣ coverBaseOrder (.some pTwo) (Algebra.norm Base (1:L))
      rw [(Algebra.norm Base).map_one,coverBaseOrder,RatFunc.num_one,RatFunc.denom_one,
        multiplicity_one_right,sub_self]
      exact dvd_zero _)
  refine ⟨?_,H⟩
  have hold (d : L ≃ₐ[Base] L) :
      coverAffinePrincipalCoeff Fext 2 C (coverGaloisPlacePullback («A» := K49[X]) (K := Base) («L» := L) («B» := B) d w) = 1 := by
    rw [affineOffBranch_principalCoeff (-1:K49) minus_one_primitive two_ne geom_squarefree hg,
      coverGaloisPlacePullback_under,
      ite_eq_left (show (w).asIdeal.under K49[X] = affineBaseIdeal g₂ from w_over.over.symm)]
  have hcard : Fintype.card (L ≃ₐ[Base] L) = 2 := by
    rw [Fintype.card_eq_nat_card]
    exact (IsGalois.card_aut_eq_finrank Base L).trans
      (coverKummer_galois_degree Fext (by decide : 2 ≠ 0) hI _ minus_one_primitive).2
  calc
    (∑ d : FixGal, coverAffinePrincipalCoeff Fext 2 C
        (coverGaloisPlacePullback («A» := K49[X]) (K := Base) («L» := L) («B» := B) d w)) =
        ∑ _ : FixGal, (1 : ℤ) := by
      exact Finset.sum_congr rfl fun d _ => hold d
    _ = 2 := by
      rw [Finset.sum_const,Finset.card_univ,hcard]
      norm_num

local notation "Lk" => CoverFunctionField radicand 2
local instance oldInertCoverIrreducible : Fact (Irreducible (coverKummerPolynomial radicand 2)) := ⟨by
  apply cover_kummer_irreducible radicand (by decide) (1:k)
  · simp [radicand]
  · have H : radicand.derivative.eval (1:k) = (2:k) := by norm_num [radicand,derivative_pow]
    rw [H]
    decide⟩

private theorem old_zeta_primitive : IsPrimitiveRoot (-1:k) 2 := by
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

local instance oldInertCoverGalois : IsGalois (RatFunc k) Lk :=
  (coverKummer_galois_degree radicand (by decide : 2 ≠ 0) Fact.out _ old_zeta_primitive).1

/-- Contract the same rotating upper point (2,u) of the actual F₄₉
chart. Its old point over X−2 is inert of residue degree two. -/
theorem actual_old_inert_comap :
    ∃ p : HeightOneSpectrum (CoverAffineIntegral radicand 2),
      p.asIdeal.LiesOver (affineBaseIdeal ((X-C 2) : k[X])) ∧
        p.asIdeal.inertiaDeg k[X] = 2 := by
  have hsep : radicand.Separable := by
    exact separable_X_pow_sub_C (n := 2) (1:k) (by decide) one_ne_zero
  let g : k[X] := X-C 2
  let _ : Fact (Irreducible g) := ⟨irreducible_X_sub_C _⟩
  have hg : ¬ g ∣ radicand := by
    change ¬ X-C (2:k) ∣ radicand
    rw [dvd_iff_isRoot,IsRoot,radicand_at_two]
    decide
  have hmap : g.map (algebraMap k K49) = g₂ := by
    change ((X-C (2:k)) : k[X]).map (algebraMap k K49) = _
    rw [Polynomial.map_sub,map_X,map_C]
    rfl
  have hdiv : g₂ ∣ g.map (algebraMap k K49) := hmap.symm ▸ dvd_rfl
  have hη : algebraMap k K49 (-1:k) = (-1:K49) := by rw [map_neg,map_one]
  obtain ⟨p,_,hp,hi⟩ := ConstantPrimeComap.inert_comap_of_nonidentity_rotation
    (F := radicand) (q := 2) (-1:k) old_zeta_primitive (by decide) hsep
    g g₂ hg (by decide) hdiv w w_over 1 1 (by decide) (by decide) (by
      simpa only [Function.iterate_one,pow_one,hη] using actual_rotating_orbit_order.1)
  exact ⟨p,hp,hi⟩


/-- The actual F₄₉ point above X=2 has factor period one and
its relative coefficient block is the positive deck pullback by one.
Its two-block repetition is certified on the same fibre. -/
theorem actual_factor_fibre_rotation :
    ConstantExtensionNorm.factorPeriod k K49 g₂ = 1 ∧
    (frobPull : HeightOneSpectrum B → HeightOneSpectrum B)^[1] w = deckPull w ∧
    2 ∣ Module.finrank k K49 / ConstantExtensionNorm.factorPeriod k K49 g₂ ∧
    ∀ s : ℕ, (frobPull : HeightOneSpectrum B → HeightOneSpectrum B)^[s] w =
      coverGaloisPlacePullback («A» := K49[X]) (δ^s) w := by
  let f := ConstantExtensionNorm.polyFrob k K49
  have hfixed : Function.IsFixedPt f g₂ := by
    change (g₂).map (fr).toRingHom = g₂
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact congrArg (fun c : K49 => X-C c) ((fr).commutes (2:k))
  have hr : ConstantExtensionNorm.factorPeriod k K49 g₂ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed
  have hη : fr (-1) = -1 := by rw [map_neg,map_one]
  have hg : ¬ g₂ ∣ Fext := by
    rw [dvd_iff_isRoot,IsRoot]
    change (radicand.map e).eval (e 2) ≠ 0
    rw [new_specialization]
    exact (map_ne_zero e).mpr (by decide : (3:k) ≠ 0)
  let _ : Fact (Irreducible g₂) := ⟨irreducible_X_sub_C _⟩
  have H := UpperFactorCycle.factor_fibre (F := radicand) (q := 2)
    (-1:K49) minus_one_primitive two_ne geom_squarefree g₂ hg (by decide) hη w w_over
  rcases H with H | ⟨n,hn,hn',hrot,_,hdiv⟩
  · rw [hr,Function.iterate_one] at H
    exact False.elim (moving_prime.2 (H.symm.trans moving_prime.1))
  · have hn1 : n = 1 := by omega
    subst n
    rw [hr,pow_one] at hrot
    refine ⟨hr,hrot,hdiv,fun s => ?_⟩
    simpa only [Function.iterate_one,one_mul] using UpperFactorCycle.iterate_rotation
      (F := radicand) (q := 2) (-1:K49) minus_one_primitive two_ne geom_squarefree hη w 1 1
      (by simpa only [pow_one] using hrot) s


/-- Real rotation at X=2 over F₇→F₄₉, with a reciprocal scalar
coboundary word. This is a norm-one control, not a reached issued
solver target. The same descended block has the signed pole −2. -/
theorem actual_rotating_block_pole :
    let g : {f : k[X] // Irreducible f} := ⟨X-C 2,irreducible_X_sub_C _⟩
    let x := coverPolynomial Fext 2 g₂
    let b := (Units.mk0 x (basePolynomial_map_ne_zero (X_sub_C_ne_zero _)))⁻¹
    ∃ C : (RatFunc k)ˣ, algebraMap Base L
      (FixedCoverCoordinates.ratMap (algebraMap k K49) (C : RatFunc k)) =
        (RelativeCoboundaryBlocks.block radicand 2 (Module.finrank k K49) b : L) ∧
      (2:ℤ) ∣ coverBaseOrder (.some g) (C : RatFunc k) ∧
      coverBaseOrder (.some g) (C : RatFunc k) = -2 := by
  let g : {f : k[X] // Irreducible f} := ⟨X-C 2,irreducible_X_sub_C _⟩
  let x := coverPolynomial Fext 2 g₂
  let b := (Units.mk0 x (basePolynomial_map_ne_zero (X_sub_C_ne_zero _)))⁻¹
  let τ := CoefficientFrobenius.scheduled K49 radicand 2
  let a : Lˣ := 1
  have hη : fr (-1) = -1 := by rw [map_neg,map_one]
  have hCob : τ (a : L)/(a : L) = δ (b : L)/(b : L) := by
    have H : δ x = x := (δ).commutes (algebraMap K49[X] Base g₂)
    change τ 1 / 1 = δ (x⁻¹) / x⁻¹
    rw [map_one,div_one,map_inv₀,H,div_self (inv_ne_zero (basePolynomial_map_ne_zero
      (X_sub_C_ne_zero _)))]
  obtain ⟨_,_,C,hC⟩ := RelativeCoboundaryBlocks.full_block_descends radicand 2
    (-1:K49) minus_one_primitive hη a b hCob
  have hsep : radicand.Separable :=
    separable_X_pow_sub_C (n := 2) (1:k) (by decide) one_ne_zero
  have hoff : ¬ g.val ∣ radicand := by
    change ¬ X-Polynomial.C (2:k) ∣ radicand
    rw [dvd_iff_isRoot,IsRoot,radicand_at_two]
    decide
  have hg : ¬ g₂ ∣ Fext := by
    rw [dvd_iff_isRoot,IsRoot]
    change (radicand.map e).eval (e 2) ≠ 0
    rw [new_specialization]
    exact (map_ne_zero e).mpr (by decide : (3:k) ≠ 0)
  have he : g.val.map (algebraMap k K49) = g₂ := by
    change ((X-Polynomial.C (2:k)) : k[X]).map (algebraMap k K49) = _
    rw [Polynomial.map_sub,map_X,map_C]
    rfl
  have hd : pTwo.val ∣ g.val.map (algebraMap k K49) := he.symm ▸ dvd_rfl
  refine ⟨C,hC,?_,?_⟩
  · have hN : Algebra.norm Base (a : L) =
        FixedCoverCoordinates.ratMap (algebraMap k K49) (1 : RatFunc k) := by
      change (Algebra.norm Base) 1 = _
      rw [map_one,map_one]
    have hCob' : τ (a : L)/(a : L) =
        coverKummerGenerator Fext 2 (algebraMap k K49 (-1:k))
          (ConstantPrimeComap.mapped_primitive (E := K49) old_zeta_primitive).pow_eq_one
          (b : L)/(b : L) := by
      have H : algebraMap k K49 (-1:k) = (-1:K49) := by rw [map_neg,map_one]
      simpa only [H] using hCob
    have H := OffBranchBlockOrder.offBranch_dvd_order (F := radicand) (q := 2)
      (-1:k) old_zeta_primitive (by decide) hsep (by decide) g pTwo hd hoff w w_over a b
      1 C hN hCob' hC (fun _ _ _ => by
        rw [coverBaseOrder,RatFunc.num_one,RatFunc.denom_one,multiplicity_one_right,sub_self]
        exact dvd_zero _)
    rw [show ConstantExtensionNorm.factorPeriod k K49 pTwo.val = 1 from actual_factor_fibre_rotation.1,
      degree_two,Nat.div_one] at H
    exact H
  · have hOrder := ConstantBaseOrder.order_upper_off_branch (F := radicand) (q := 2)
      (-1:K49) minus_one_primitive two_ne geom_squarefree g pTwo hd hg w w_over
      (C : RatFunc k) C.ne_zero
    rw [hC,degree_two] at hOrder
    have H := (OffBranchBlockOrder.repeated_block_order (F := radicand) (q := 2)
      (-1:K49) minus_one_primitive two_ne geom_squarefree 1 2 b w).symm.trans hOrder
    let _ : Fact (Irreducible g₂) := ⟨irreducible_X_sub_C _⟩
    have order_inverse (p : HeightOneSpectrum B)
        (hp : p.asIdeal.under K49[X] = affineBaseIdeal g₂) :
        coverAffinePrincipalCoeff Fext 2 (b : L) p = -1 := by
      have H := affineOffBranch_principalCoeff (-1:K49) minus_one_primitive two_ne geom_squarefree hg p
      rw [ite_eq_left hp] at H
      change coverAffinePrincipalCoeff Fext 2 x⁻¹ p = _
      unfold coverAffinePrincipalCoeff at H ⊢
      rw [map_inv₀,WithZero.log_inv]
      exact congrArg Neg.neg H
    rw [RelativeCoboundaryBlocks.block_value,Finset.prod_range_one,pow_zero,RingHom.one_def,
      RingHom.id_apply,Function.iterate_one,Finset.sum_range_succ,Finset.sum_range_one,
      Function.iterate_zero_apply,Function.iterate_one,actual_rotating_orbit_order.1,
      order_inverse w w_over.over.symm,
      order_inverse (deckPull w) ((coverGaloisPlacePullback_under δ w).trans w_over.over.symm)] at H
    simpa using H.symm

end
end PrimeFieldFactorization.RiemannRoch.FinitePlaceFrobeniusF7
