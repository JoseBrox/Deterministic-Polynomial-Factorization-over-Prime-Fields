module

public import FactorizationAlgebra.RetainedFinitePlaceFrobenius
public import RetainedCoefficientFrobeniusF7
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

open scoped Polynomial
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

end
end PrimeFieldFactorization.RiemannRoch.FinitePlaceFrobeniusF7
