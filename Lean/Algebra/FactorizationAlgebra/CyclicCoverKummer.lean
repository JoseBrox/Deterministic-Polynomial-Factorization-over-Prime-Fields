/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverDeck
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section
open Polynomial
variable {k : Type*} [Field k]

abbrev coverConstant : k →+* RatFunc k :=
  (algebraMap k[X] (RatFunc k)).comp C

abbrev coverRadicand (F : k[X]) : RatFunc k :=
  algebraMap k[X] (RatFunc k) F

abbrev coverKummerPolynomial (F : k[X]) (q : ℕ) : (RatFunc k)[X] :=
  X ^ q - C (coverRadicand F)

abbrev CoverFunctionField (F : k[X]) (q : ℕ) :=
  AdjoinRoot (coverKummerPolynomial F q)

/-- The simple base root obstructs being a qth power in k(X); cross
multiplication is done before comparing exact polynomial multiplicities. -/
theorem cover_radicand_not_power (F : k[X]) (q : ℕ) (hq : 1 < q) (t : k)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    ∀ x : RatFunc k, x ^ q ≠ coverRadicand F := by
  intro x hx
  have hF : F ≠ 0 := by intro hf; simp [hf] at hs
  have hmF : F.rootMultiplicity t = 1 := by
    obtain ⟨G,hG,hder⟩ := simple_root_factor F t ht
    have hg : G.eval t ≠ 0 := hder ▸ hs
    have hG0 : G ≠ 0 := by intro hh; simp [hh] at hg
    conv_lhs => rw [hG, mul_comm, ← pow_one (X - C t)]
    rw [rootMultiplicity_mul_X_sub_C_pow hG0, rootMultiplicity_eq_zero hg, zero_add]
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hx
    exact hF ((RatFunc.algebraMap_injective k) (hx.symm.trans (map_zero _).symm))
  let p := RatFunc.num x
  let d := RatFunc.denom x
  have hp0 : p ≠ 0 := (RatFunc.num_ne_zero hx0)
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero x
  let f := algebraMap k[X] (RatFunc k)
  have hx' : f p ^ q / f d ^ q = f F := by
    rw [← div_pow, RatFunc.num_div_denom]
    exact hx
  have he : p ^ q = F * d ^ q := (RatFunc.algebraMap_injective k) (by
    simp only [map_mul, map_pow]
    exact (div_eq_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd0))).mp hx')
  have hpw (P : k[X]) (hP : P ≠ 0) (n : ℕ) :
      (P ^ n).rootMultiplicity t = n * P.rootMultiplicity t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih,
        Nat.succ_mul]
  have hh := congrArg (rootMultiplicity t) he
  rw [hpw p hp0, rootMultiplicity_mul (mul_ne_zero hF (pow_ne_zero _ hd0)), hmF,
    hpw d hd0] at hh
  have hmod := congrArg (fun n : ℕ => n % q) hh
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq] at hmod
  exact Nat.zero_ne_one hmod

theorem cover_kummer_irreducible (F : k[X]) {q : ℕ} (hq : q.Prime) (t : k)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    Irreducible (coverKummerPolynomial F q) :=
  irreducible_X_pow_sub_C_of_prime hq (cover_radicand_not_power F q hq.one_lt t ht hs)

/-- Canonical coefficient extension from the affine chart into its
prescribed radical field; does not choose a different root. -/
def coverChartMap (F : k[X]) (q : ℕ) : Chart F q →+* CoverFunctionField F q :=
  AdjoinRoot.map (algebraMap k[X] (RatFunc k)) (equation F q) (coverKummerPolynomial F q)
    (by simp [equation])

@[simp] theorem coverChartMap_of (F : k[X]) (q : ℕ) (P : k[X]) :
    coverChartMap F q (AdjoinRoot.of (equation F q) P) =
      algebraMap (RatFunc k) (CoverFunctionField F q) (algebraMap k[X] (RatFunc k) P) := by
  exact AdjoinRoot.map_of _ _ _ _ _

@[simp] theorem coverChartMap_y (F : k[X]) (q : ℕ) :
    coverChartMap F q (yCoord F q) = AdjoinRoot.root (coverKummerPolynomial F q) := by
  exact AdjoinRoot.map_root _ _ _ _

theorem coverChartMap_mk (F : k[X]) (q : ℕ) (P : (k[X])[X]) :
    coverChartMap F q (AdjoinRoot.mk (equation F q) P) =
      AdjoinRoot.mk (coverKummerPolynomial F q) (P.map (algebraMap k[X] (RatFunc k))) := by
  rw [coverChartMap, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
  simpa only [aeval_def, AdjoinRoot.algebraMap_eq] using
    (AdjoinRoot.aeval_eq (f := coverKummerPolynomial F q)
      (P.map (algebraMap k[X] (RatFunc k))))

/-- Monic division descends along the injective coefficient map, so
the affine map is an embedding, not merely a quotient homomorphism. -/
theorem coverChartMap_injective (F : k[X]) {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (coverChartMap F q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  change coverChartMap F q (AdjoinRoot.mk (equation F q) P) = 0 at hx
  rw [coverChartMap_mk, AdjoinRoot.mk_eq_zero] at hx
  change AdjoinRoot.mk (equation F q) P = 0
  rw [AdjoinRoot.mk_eq_zero]
  have hmonic : (equation F q).Monic := monic_X_pow_sub_C _ hq
  apply (Polynomial.map_dvd_map (algebraMap k[X] (RatFunc k)) (RatFunc.algebraMap_injective k) hmonic).mp
  simpa [equation] using hx

/-- The embedding of actual regular fractions at the affine mark
in the prescribed Kummer field. -/
def coverMarkFieldMap (F : k[X]) {q : ℕ} (hq : q ≠ 0) (t : k)
    (h : (0 : k) ^ q = F.eval t) [Fact (Irreducible (coverKummerPolynomial F q))] :
    MarkLocal (evalPoint F q t 0 h).toRingHom →+* CoverFunctionField F q :=
  IsLocalization.lift (M := markDenominators (evalPoint F q t 0 h).toRingHom)
    (g := coverChartMap F q) (fun d => isUnit_iff_ne_zero.mpr (by
      intro hz
      have hzero := (coverChartMap_injective F hq) (hz.trans (map_zero _).symm)
      exact d.2 (by rw [hzero, map_zero])))


/-- Kummer generator with the correct action on functions: Y maps to ζY. -/
def coverKummerGenerator (F : k[X]) (q : ℕ) [NeZero q] (ζ : k) (hζ : ζ ^ q = 1) :
    CoverFunctionField F q ≃ₐ[RatFunc k] CoverFunctionField F q :=
  autAdjoinRootXPowSubC q (coverRadicand F)
    (rootsOfUnity.mkOfPowEq ((coverConstant (k := k)) ζ) (by rw [← map_pow, hζ, map_one]))

theorem coverKummerGenerator_y (F : k[X]) (q : ℕ) [NeZero q] (ζ : k) (hζ : ζ ^ q = 1) :
    coverKummerGenerator F q ζ hζ (coverChartMap F q (yCoord F q)) =
      (algebraMap (RatFunc k) (CoverFunctionField F q) ((coverConstant (k := k)) ζ)) *
        coverChartMap F q (yCoord F q) := by
  rw [coverChartMap_y, coverKummerGenerator, autAdjoinRootXPowSubC_root]
  simp [Algebra.smul_def]

theorem coverKummerGenerator_x (F : k[X]) (q : ℕ) [NeZero q] (ζ : k) (hζ : ζ ^ q = 1) :
    coverKummerGenerator F q ζ hζ (coverChartMap F q (xCoord F q)) =
      coverChartMap F q (xCoord F q) := by
  rw [xCoord, coverChartMap_of]
  exact AlgEquiv.commutes _ _

theorem coverKummerGenerator_agrees_chart (F : k[X]) (q : ℕ) [NeZero q] (ζ : k) (hζ : ζ ^ q = 1) :
    (coverKummerGenerator F q ζ hζ).toRingHom.comp (coverChartMap F q) =
      (coverChartMap F q).comp (deckChart F q ζ hζ).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro P
    change coverKummerGenerator F q ζ hζ (coverChartMap F q (AdjoinRoot.of _ P)) =
      coverChartMap F q (deckChart F q ζ hζ (AdjoinRoot.of _ P))
    rw [show deckChart F q ζ hζ (AdjoinRoot.of _ P) = AdjoinRoot.of (equation F q) P from by
          simp [deckChart],
        coverChartMap_of]
    exact AlgEquiv.commutes _ _
  · change coverKummerGenerator F q ζ hζ (coverChartMap F q (yCoord F q)) =
      coverChartMap F q (deckChart F q ζ hζ (yCoord F q))
    rw [coverKummerGenerator_y, deckChart_y, map_mul]
    congr 1
    exact (coverChartMap_of F q (C ζ)).symm

/-- The selected automorphism, not an abstract isomorphic cyclic action,
generates the finite Galois group. The primitive root is the common constant. -/
theorem coverKummer_selected_generator (F : k[X]) {q : ℕ} [NeZero q]
    (H : Irreducible (coverKummerPolynomial F q)) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    ∀ σ : CoverFunctionField F q ≃ₐ[RatFunc k] CoverFunctionField F q,
      σ ∈ Subgroup.zpowers (coverKummerGenerator F q ζ hζ.pow_eq_one) := by
  let η := (coverConstant (k := k)) ζ
  have hη : IsPrimitiveRoot η q := hζ.map_of_injective ((coverConstant (k := k))).injective
  let E := autAdjoinRootXPowSubCEquiv
    ⟨η, (mem_primitiveRoots (NeZero.pos q)).mpr hη⟩ H
  intro σ
  obtain ⟨u,rfl⟩ := E.surjective σ
  obtain ⟨m,hm,hu⟩ := hη.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp u.property)
  let v : rootsOfUnity q (RatFunc k) := rootsOfUnity.mkOfPowEq η hη.pow_eq_one
  have h : v ^ m = u := by
    apply Subtype.ext
    apply Units.ext
    simpa [v] using hu
  refine ⟨(m : ℤ), ?_⟩
  change (coverKummerGenerator F q ζ hζ.pow_eq_one) ^ (m : ℤ) = E u
  rw [zpow_natCast]
  change E v ^ m = E u
  rw [← map_pow, h]

/-- The actual radical field is finite of degree q and Galois.
Primitive roots and the established irreducibility supply separability. -/
theorem coverKummer_galois_degree (F : k[X]) {q : ℕ} (hq : q ≠ 0)
    (H : Irreducible (coverKummerPolynomial F q)) (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    letI : Fact (Irreducible (coverKummerPolynomial F q)) := ⟨H⟩
    IsGalois (RatFunc k) (CoverFunctionField F q) ∧
      Module.finrank (RatFunc k) (CoverFunctionField F q) = q := by
  let : Fact (Irreducible (coverKummerPolynomial F q)) := ⟨H⟩
  let η := (coverConstant (k := k)) ζ
  have hη : IsPrimitiveRoot η q := hζ.map_of_injective ((coverConstant (k := k))).injective
  have he : (primitiveRoots q (RatFunc k)).Nonempty :=
    ⟨η, (mem_primitiveRoots (Nat.pos_of_ne_zero hq)).mpr hη⟩
  let := isSplittingField_AdjoinRoot_X_pow_sub_C he H
  exact ⟨isGalois_of_isSplittingField_X_pow_sub_C he H _,
    finrank_of_isSplittingField_X_pow_sub_C he H _⟩

/-- Every element of the prescribed extension is a fraction of actual
affine chart images, by clearing denominators in a polynomial in Y. -/
theorem coverField_eq_chart_fraction (F : k[X]) (q : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F q))] (z : CoverFunctionField F q) :
    ∃ a b : Chart F q, coverChartMap F q b ≠ 0 ∧
      z = coverChartMap F q a / coverChartMap F q b := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  change ∃ a b : Chart F q, coverChartMap F q b ≠ 0 ∧
    AdjoinRoot.mk (coverKummerPolynomial F q) P =
      coverChartMap F q a / coverChartMap F q b
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,b,hb,ha⟩ := hp
    obtain ⟨c,d,hd,hc⟩ := hq
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_add, ha, hc, div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul,
      mul_comm (coverChartMap F q b) (coverChartMap F q c)]
  | monomial n c =>
    let a := AdjoinRoot.of (equation F q) (RatFunc.num c)
    let b := AdjoinRoot.of (equation F q) (RatFunc.denom c)
    refine ⟨a * yCoord F q ^ n, b, ?_, ?_⟩
    · change coverChartMap F q (AdjoinRoot.of (equation F q) (RatFunc.denom c)) ≠ 0
      rw [coverChartMap_of]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc k) (CoverFunctionField F q)).injective).mpr
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c))
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        ← AdjoinRoot.algebraMap_eq, map_mul, map_pow, coverChartMap_y]
      change _ = (coverChartMap F q a * _ ) / coverChartMap F q b
      rw [mul_comm (coverChartMap F q a), mul_div_assoc, mul_comm, show
        coverChartMap F q a / coverChartMap F q b =
          algebraMap (RatFunc k) (CoverFunctionField F q) c from by
          simp only [a,b,coverChartMap_of, ← map_div₀,RatFunc.num_div_denom]]
      rfl

/-- The canonical polynomial-to-rational coefficient extension realizes
the fraction field of the affine chart itself. -/
theorem coverField_isFractionRing (F : k[X]) {q : ℕ} (hq : q ≠ 0)
    [Fact (Irreducible (coverKummerPolynomial F q))] :
    letI : Algebra (Chart F q) (CoverFunctionField F q) := (coverChartMap F q).toAlgebra
    IsFractionRing (Chart F q) (CoverFunctionField F q) := by
  let : Algebra (Chart F q) (CoverFunctionField F q) := (coverChartMap F q).toAlgebra
  have : FaithfulSMul (Chart F q) (CoverFunctionField F q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (coverChartMap_injective F hq)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,_,hab⟩ := coverField_eq_chart_fraction F q z
  exact ⟨a,b,hab⟩

theorem coverMarkFieldMap_on_chart (F : k[X]) {q : ℕ} (hq : q ≠ 0) (t : k)
    (h : (0 : k) ^ q = F.eval t) [Fact (Irreducible (coverKummerPolynomial F q))]
    (x : Chart F q) :
    coverMarkFieldMap F hq t h (algebraMap (Chart F q)
      (MarkLocal (evalPoint F q t 0 h).toRingHom) x) = coverChartMap F q x := by
  exact IsLocalization.lift_eq _ _

theorem coverKummerGenerator_agrees_mark (F : k[X]) (q : ℕ) [NeZero q]
    [Fact (Irreducible (coverKummerPolynomial F q))] (ζ : k) (hζ : ζ ^ q = 1)
    (t : k) (h : (0 : k) ^ q = F.eval t) (x : MarkLocal (evalPoint F q t 0 h).toRingHom) :
    coverKummerGenerator F q ζ hζ (coverMarkFieldMap F (NeZero.ne q) t h x) =
      coverMarkFieldMap F (NeZero.ne q) t h (deckMarkLocal F q ζ hζ t h x) := by
  apply deckMarkLocal_commutes_of_chart F q ζ hζ t h
    (coverKummerGenerator F q ζ hζ).toRingEquiv (coverMarkFieldMap F (NeZero.ne q) t h)
  dsimp only
  intro z
  rw [coverMarkFieldMap_on_chart, coverMarkFieldMap_on_chart]
  exact DFunLike.congr_fun (coverKummerGenerator_agrees_chart F q ζ hζ) z

/-- The complete finite-cyclic package needed by the common-norm
Hilbert 90 theorem, with irreducibility discharged at the simple root. -/
theorem coverKummer_hilbert90_hypotheses (F : k[X]) {q : ℕ} (hq : q.Prime)
    (t : k) (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (ζ : k) (hζ : IsPrimitiveRoot ζ q) :
    let H := cover_kummer_irreducible F hq t ht hs
    letI : Fact (Irreducible (coverKummerPolynomial F q)) := ⟨H⟩
    FiniteDimensional (RatFunc k) (CoverFunctionField F q) ∧
      IsGalois (RatFunc k) (CoverFunctionField F q) ∧
      Module.finrank (RatFunc k) (CoverFunctionField F q) = q ∧
      IsCyclic (CoverFunctionField F q ≃ₐ[RatFunc k] CoverFunctionField F q) := by
  let H := cover_kummer_irreducible F hq t ht hs
  let : Fact (Irreducible (coverKummerPolynomial F q)) := ⟨H⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let η := (coverConstant (k := k)) ζ
  have hη : IsPrimitiveRoot η q := hζ.map_of_injective ((coverConstant (k := k))).injective
  let he : (primitiveRoots q (RatFunc k)).Nonempty :=
    ⟨η, (mem_primitiveRoots hq.pos).mpr hη⟩
  let := isSplittingField_AdjoinRoot_X_pow_sub_C he H
  have hd := coverKummer_galois_degree F hq.ne_zero H ζ hζ
  refine ⟨IsSplittingField.finiteDimensional (CoverFunctionField F q) (coverKummerPolynomial F q), hd.1, hd.2, ?_⟩
  exact ⟨⟨coverKummerGenerator F q ζ hζ.pow_eq_one, coverKummer_selected_generator F H ζ hζ⟩⟩

end
end FactorizationAlgebra.CyclicCoverMarks

