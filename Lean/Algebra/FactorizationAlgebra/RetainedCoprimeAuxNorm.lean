module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import FactorizationAlgebra.RetainedMarkedNormGluing

/-! A genuinely separate descent when the exact auxiliary coefficient
degree is prime to the cover degree. Relative Frobenius transport gives
a base norm of the degree-th power; the central power and Bézout then
recover the target. No auxiliary divisor or marked witness is needed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.CoprimeAuxNorm
noncomputable section

open FixedCoverCoordinates (coverMap cover_descent norm_map ratMap ratMap_polynomial)

private theorem next_apply {H : Type} [Field H] (f : H →+* H) (i : ℕ) (x : H) :
    (f^(i+1)) x = f ((f^i) x) := by
  rw [pow_succ']
  rfl

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F q
local notation "L'" => CoverFunctionField F' q
local notation "Kx" => RatFunc K
local notation "Ex" => RatFunc E
local notation "φ" => CoefficientFrobenius.scheduled E F q
local notation "m" => Module.finrank K E

/-- Multiply the conjugates of the same auxiliary word. The resulting
norm is precisely the m-th power of the original polynomial target. -/
theorem norm_power (ζ : K) (hζ : IsPrimitiveRoot ζ q) (G : K[X]) (a : L'ˣ)
    (ha : Algebra.norm Ex (a : L') = algebraMap E[X] Ex (G.map e)) :
    ∃ b : Lˣ, Algebra.norm Kx (b : L) = (algebraMap K[X] Kx G)^m := by
  classical
  have hζE := hζ.map_of_injective (e).injective
  let _ : FiniteDimensional Ex L' :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F' q)).ne_zero).finite
  obtain ⟨hGal,hDim⟩ := coverKummer_galois_degree F' (NeZero.ne q) Fact.out (e ζ) hζE
  let _ : IsGalois Ex L' := hGal
  let σ := coverKummerGenerator F' q (e ζ) hζE.pow_eq_one
  have hCard : Nat.card (L' ≃ₐ[Ex] L') = q :=
    (IsGalois.card_aut_eq_finrank Ex L').trans hDim
  have hOrder : orderOf σ = q := by
    exact (orderOf_eq_card_of_forall_mem_zpowers
      (coverKummer_selected_generator F' Fact.out (e ζ) hζE)).trans hCard
  have hComm (x : L') : φ (σ x) = σ (φ x) :=
    DFunLike.congr_fun (CoefficientFrobenius.scheduled_deck E F q ζ hζE.pow_eq_one) x
  have hTwist (x : L') (i : ℕ) : n4Twist σ (φ x) i = φ (n4Twist σ x i) := by
    induction i with
    | zero => simp [n4Twist]
    | succ i ih => rw [n4Twist_succ,n4Twist_succ,ih,map_mul,hComm]
  let g := algebraMap E[X] Ex (G.map e)
  have hFixedTarget : φ (algebraMap Ex L' g) = algebraMap Ex L' g := by
    change CoefficientFrobenius.action E F q (FiniteField.frobeniusAlgHom K E)
      (AdjoinRoot.of _ (algebraMap E[X] Ex (G.map e))) =
        AdjoinRoot.of _ (algebraMap E[X] Ex (G.map e))
    rw [CoefficientFrobenius.action_poly,Polynomial.map_map,
      show (FiniteField.frobeniusAlgHom K E).toRingHom.comp e = e from
        AlgHom.comp_algebraMap (FiniteField.frobeniusAlgHom K E)]
  have hN (i : ℕ) : Algebra.norm Ex ((φ^i) (a : L')) = g := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      apply (algebraMap Ex L').injective
      rw [next_apply,← markedGluing_twist_norm σ q hOrder hCard,hTwist,
        markedGluing_twist_norm σ q hOrder hCard,ih,hFixedTarget]
  let P (k : ℕ) : L' := ∏ i ∈ Finset.range k, (φ^i) (a : L')
  have hStep (k : ℕ) : φ (P k) * (a : L') = P (k+1) := by
    unfold P
    rw [map_prod,Finset.prod_range_succ']
    simp only [pow_zero,RingHom.one_def,RingHom.id_apply,next_apply]
  have hCycle : φ^m = 1 :=
    (CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _)
  have hFixed : φ (P m) = P m := by
    apply mul_right_cancel₀ a.ne_zero
    rw [hStep,show P (m+1) = P m * (φ^m) (a : L') from Finset.prod_range_succ _ _,hCycle]
    rfl
  have hNZ : P m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero (φ^i)).mpr a.ne_zero
  have hProd : Algebra.norm Ex (P m) = g^m := by
    unfold P
    rw [map_prod]
    simp only [hN,Finset.prod_const,Finset.card_range]
  obtain ⟨p,_,hp⟩ := cover_descent F q (P m) hFixed
  let x := AdjoinRoot.mk (coverKummerPolynomial F q) p
  have hx : x ≠ 0 := by
    intro h
    have H : coverMap (E := E) F q x = P m := hp
    rw [h,map_zero] at H
    exact hNZ H.symm
  refine ⟨Units.mk0 x hx,?_⟩
  apply (ratMap e).injective
  change ratMap e (Algebra.norm Kx x) = _
  rw [← norm_map F q,show coverMap (E := E) F q x = P m from hp,hProd,map_pow,ratMap_polynomial]

/-- At any prescribed coefficient field K in which the literal
cover has its primitive deck scalar, an authentic auxiliary norm over
an extension of coprime degree already gives the same norm in K.
There is no claim that an arbitrary auxiliary extension is coprime. -/
theorem norm_of_coprime (ζ : K) (hζ : IsPrimitiveRoot ζ q) (G : K[X])
    (a : L'ˣ) (ha : Algebra.norm Ex (a : L') = algebraMap E[X] Ex (G.map e))
    (hCoprime : (m).Coprime q) :
    ∃ b : Lˣ, Algebra.norm Kx (b : L) = algebraMap K[X] Kx G := by
  obtain ⟨b,hb⟩ := norm_power ζ hζ G a ha
  have hDim := (coverKummer_galois_degree F (NeZero.ne q) Fact.out ζ hζ).2
  let _ : FiniteDimensional Kx L :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F q)).ne_zero).finite
  let _ : FiniteDimensional Ex L' :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F' q)).ne_zero).finite
  let g := algebraMap K[X] Kx G
  have hg : g ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr a.ne_zero) (by rw [ha,← ratMap_polynomial e,show algebraMap K[X] Kx G = g from rfl,h,map_zero])
  let c := Units.mk0 (algebraMap Kx L g) ((map_ne_zero (algebraMap Kx L)).mpr hg)
  let r := Nat.gcdA m q
  let s := Nat.gcdB m q
  have H := Nat.gcd_eq_gcd_ab m q
  rw [hCoprime.gcd_eq_one] at H
  refine ⟨b^r*c^s,?_⟩
  simp only [Units.val_mul,Units.val_zpow_eq_zpow_val]
  change Algebra.norm Kx ((b : L)^r * (c : L)^s) = g
  rw [map_mul,Algebra.norm_zpow,Algebra.norm_zpow,
    show Algebra.norm Kx (b : L) = g^m from hb,
    show Algebra.norm Kx (c : L) = g^q from by
      change Algebra.norm Kx (algebraMap Kx L g) = _
      rw [Algebra.norm_algebraMap,hDim],
    ← zpow_natCast g m,← zpow_natCast g q,← zpow_mul,← zpow_mul,← zpow_add₀ hg,
    show (m:ℤ)*r+(q:ℤ)*s = 1 from H.symm,zpow_one]

end
end PrimeFieldFactorization.RiemannRoch.CoprimeAuxNorm
