module

public import FactorizationAlgebra.CyclicCoverKummer
public import Mathlib.FieldTheory.Finite.Basic

/-! Lift the relative finite-field Frobenius by applying it only to
coefficients of the actual cover. In particular neither X nor Y is
raised to the characteristic power. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.CoefficientFrobenius

noncomputable section

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem coefficients_nonzero (f : E →+* E) :
    nonZeroDivisors E[X] ≤ Submonoid.comap (Polynomial.mapRingHom f) (nonZeroDivisors E[X]) := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hx)
    ((Polynomial.map_injective f f.injective) (hz.trans (Polynomial.map_zero f).symm))

/-- The coefficient map on the same polynomial numerator and denominator. -/
def coefficients (f : E →+* E) : RatFunc E →+* RatFunc E :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f) (coefficients_nonzero f)

private theorem coefficients_div (f : E →+* E) (p s : E[X]) :
    coefficients f (algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) s) =
      algebraMap E[X] (RatFunc E) (p.map f) / algebraMap E[X] (RatFunc E) (s.map f) := by
  exact RatFunc.map_apply_div (Polynomial.mapRingHom f) (coefficients_nonzero f) p s

private theorem coefficients_poly (f : E →+* E) (p : E[X]) :
    coefficients f (algebraMap E[X] (RatFunc E) p) =
      algebraMap E[X] (RatFunc E) (p.map f) := by
  simpa only [map_one,div_one,Polynomial.map_one] using coefficients_div f p 1

variable (E) (F : K[X]) (q : ℕ)

local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "G" => coverKummerPolynomial F₀ q
local notation "L" => CoverFunctionField F₀ q

private theorem base_map_fixed (f : E →ₐ[K] E) :
    (G).map (coefficients f.toRingHom) = G := by
  change (X^q-C (algebraMap E[X] (RatFunc E) F₀) : (RatFunc E)[X]).map
      (coefficients f.toRingHom) = _
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,coefficients_poly,
    Polynomial.map_map,show f.toRingHom.comp φ = φ from AlgHom.comp_algebraMap f]

/-- Apply f to polynomial coefficients before passing to the rational
function coefficients and the same binomial quotient. -/
def action (f : E →ₐ[K] E) : L →+* L :=
  AdjoinRoot.map (coefficients f.toRingHom) G G
    (by rw [base_map_fixed])

theorem action_of (f : E →ₐ[K] E) (x : RatFunc E) :
    action E F q f (AdjoinRoot.of G x) = AdjoinRoot.of G (coefficients f.toRingHom x) :=
  AdjoinRoot.map_of _ _ _ _ _

/-- Literal coefficient readback on any embedded polynomial fraction. -/
theorem action_fraction (f : E →ₐ[K] E) (p s : E[X]) :
    action E F q f (AdjoinRoot.of G
      (algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) s)) =
      AdjoinRoot.of G
        (algebraMap E[X] (RatFunc E) (p.map f.toRingHom) /
          algebraMap E[X] (RatFunc E) (s.map f.toRingHom)) := by
  rw [action_of,coefficients_div]

theorem action_poly (f : E →ₐ[K] E) (p : E[X]) :
    action E F q f (AdjoinRoot.of G (algebraMap E[X] (RatFunc E) p)) =
      AdjoinRoot.of G (algebraMap E[X] (RatFunc E) (p.map f.toRingHom)) := by
  rw [action_of,coefficients_poly]

theorem action_C (f : E →ₐ[K] E) (c : E) :
    action E F q f (AdjoinRoot.of G (coverConstant c)) =
      AdjoinRoot.of G (coverConstant (f c)) := by
  change action E F q f (AdjoinRoot.of G (algebraMap E[X] (RatFunc E) (C c))) = _
  rw [action_poly,Polynomial.map_C]
  rfl

theorem action_X (f : E →ₐ[K] E) :
    action E F q f (AdjoinRoot.of G (algebraMap E[X] (RatFunc E) X)) =
      AdjoinRoot.of G (algebraMap E[X] (RatFunc E) X) := by
  rw [action_poly,Polynomial.map_X]

theorem action_Y (f : E →ₐ[K] E) :
    action E F q f (AdjoinRoot.root G) = AdjoinRoot.root G :=
  AdjoinRoot.map_root _ _ _ _

/-- The extension is an actual monoid action: composition acts only
on the stored coefficients, while the two chart coordinates stay fixed. -/
def monoidAction : (E →ₐ[K] E) →* (L →+* L) where
  toFun := action E F q
  map_one' := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      induction x using RatFunc.induction_on with
      | f p s _ =>
        change action E F q 1 (AdjoinRoot.of G _) = AdjoinRoot.of G _
        rw [action_fraction]
        change AdjoinRoot.of G (algebraMap E[X] (RatFunc E) (p.map (RingHom.id E)) /
          algebraMap E[X] (RatFunc E) (s.map (RingHom.id E))) = _
        rw [Polynomial.map_id,Polynomial.map_id]
    · exact action_Y E F q _
  map_mul' f g := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      induction x using RatFunc.induction_on with
      | f p s _ =>
        change action E F q (f*g) (AdjoinRoot.of G _) =
          action E F q f (action E F q g (AdjoinRoot.of G _))
        rw [action_fraction,action_fraction (f := g),action_fraction (f := f)]
        simp only [Polynomial.map_map]
        rfl
    · change action E F q (f*g) (AdjoinRoot.root G) =
        action E F q f (action E F q g (AdjoinRoot.root G))
      rw [action_Y,action_Y,action_Y]

/-- Positive binomial degree makes coefficient restriction faithful,
without requiring irreducibility or a Galois instance for the cover. -/
theorem monoidAction_injective [NeZero q] : Function.Injective (monoidAction E F q) := by
  intro f g h
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hI : Function.Injective (AdjoinRoot.of G) := by
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C _ (NeZero.ne q))
    change 0 < (X^q-C (algebraMap E[X] (RatFunc E) F₀) : (RatFunc E)[X]).degree
    rw [degree_X_pow_sub_C hq]
    exact WithBot.coe_lt_coe.mpr hq
  ext c
  have he := congrArg (fun h : L →+* L => h (AdjoinRoot.of G (coverConstant c))) h
  change action E F q f (AdjoinRoot.of G (coverConstant c)) =
    action E F q g (AdjoinRoot.of G (coverConstant c)) at he
  rw [action_C,action_C] at he
  apply C_injective
  apply RatFunc.algebraMap_injective E
  exact hI he

/-- When ζ is the image of a base constant, the coefficient action
commutes with the literal deck generator Y ↦ ζY. -/
theorem commutes_deck [NeZero q] (f : E →ₐ[K] E) (z : E) (hz : z^q = 1) (hf : f z = z) :
    (action E F q f).comp (coverKummerGenerator F₀ q z hz).toRingHom =
      (coverKummerGenerator F₀ q z hz).toRingHom.comp (action E F q f) := by
  let δ := (coverKummerGenerator F₀ q z hz).toRingHom
  have hbase (r : RatFunc E) : δ (AdjoinRoot.of G r) = AdjoinRoot.of G r := by
    exact (coverKummerGenerator F₀ q z hz).commutes r
  have hY : δ (AdjoinRoot.root G) =
      AdjoinRoot.of G (coverConstant z) * AdjoinRoot.root G := by
    simp [δ,coverKummerGenerator,autAdjoinRootXPowSubC_root,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change action E F q f (δ (AdjoinRoot.of G r)) =
      δ (action E F q f (AdjoinRoot.of G r))
    rw [hbase,action_of,hbase]
  · change action E F q f (δ (AdjoinRoot.root G)) =
      δ (action E F q f (AdjoinRoot.root G))
    rw [hY,map_mul,action_C,hf]
    simp only [action_Y,hY]

variable [Fintype K]

/-- The scheduled |K|-Frobenius is the relative coefficient action,
not the absolute Frobenius of the function field. -/
def scheduled : L →+* L := monoidAction E F q (FiniteField.frobeniusAlgHom K E)

theorem scheduled_C (c : E) :
    scheduled E F q (AdjoinRoot.of G (coverConstant c)) =
      AdjoinRoot.of G (coverConstant (c ^ Fintype.card K)) := by
  exact action_C E F q (FiniteField.frobeniusAlgHom K E) c

theorem scheduled_deck [NeZero q] (z : K) (hz : (φ z)^q = 1) :
    (scheduled E F q).comp (coverKummerGenerator F₀ q (φ z) hz).toRingHom =
      (coverKummerGenerator F₀ q (φ z) hz).toRingHom.comp (scheduled E F q) :=
  commutes_deck E F q _ (φ z) hz ((FiniteField.frobeniusAlgHom K E).commutes z)

variable [Finite E]

/-- The automorphism period neither drops nor grows on the cover. -/
theorem scheduled_orderOf [NeZero q] :
    orderOf (scheduled E F q) = Module.finrank K E := by
  rw [scheduled,orderOf_injective _ (monoidAction_injective E F q),
    FiniteField.orderOf_frobeniusAlgHom]

theorem scheduled_pow_eq_one_iff [NeZero q] (n : ℕ) :
    scheduled E F q ^ n = 1 ↔ Module.finrank K E ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one,scheduled_orderOf]

/-- The actual cover automorphism, with inverse the preceding power
in the exact coefficient-field period. -/
def scheduledEquiv [NeZero q] : L ≃+* L := by
  let n := Module.finrank K E
  let s := scheduled E F q
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Module.finrank_pos : 0 < n)
  have he : s^n = 1 := (scheduled_pow_eq_one_iff E F q n).mpr (dvd_refl _)
  apply RingEquiv.ofRingHom s (s^(n-1))
  · change s * s^(n-1) = 1
    rwa [← pow_succ',hn]
  · change s^(n-1) * s = 1
    rwa [← pow_succ,hn]

theorem scheduledEquiv_toRingHom [NeZero q] :
    (scheduledEquiv E F q).toRingHom = scheduled E F q := rfl

end
end PrimeFieldFactorization.RiemannRoch.CoefficientFrobenius
