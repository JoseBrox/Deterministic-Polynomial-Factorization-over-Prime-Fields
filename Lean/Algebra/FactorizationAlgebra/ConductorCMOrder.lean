module

public import FactorizationAlgebra.QuadraticConductorBatch
public import FactorizationAlgebra.SharedCMWitness
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic

@[expose] public section

namespace PrimeFieldFactorization.ConductorCMOrder

open Polynomial QuadraticConductorBatch QuadraticConductorSymbol
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- The basis is (1,(1+√(-a))/2) when a≡3 mod 4, and (1,√(-a)) otherwise. -/
def traceParam (a : Nat) : Nat := if a%4=3 then 1 else 0
def normParam (a : Nat) : Nat := if a%4=3 then (a+1)/4 else a

theorem parity_parameters (a : Nat) :
    traceParam a ^ 2 + discriminantSize a = 4*normParam a := by
  by_cases h : a%4=3
  · simp only [traceParam, normParam, discriminantSize, h, ite_true, one_pow]
    omega
  · simp [traceParam, normParam, discriminantSize, h]

theorem signed_discriminant (a : Nat) :
    QuadraticAlgebra.discr (-(normParam a : ℤ)) (traceParam a : ℤ) =
      -(discriminantSize a : ℤ) := by
  have h := parity_parameters a
  rw [QuadraticAlgebra.discr_def]
  have hh : (traceParam a : ℤ)^2 + (discriminantSize a : ℤ) = 4*(normParam a : ℤ) := by
    exact_mod_cast h
  linear_combination hh

theorem fundamental (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-(normParam a : ℤ)) (traceParam a : ℤ)) := by
  rw [signed_discriminant]
  have hp := (Fact.out : Nat.Prime a)
  have ho : a % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hs : Squarefree (-(a : ℤ)) := by
    rw [← Int.squarefree_natAbs]
    simpa using hp.squarefree
  by_cases h : a%4=3
  · simp only [discriminantSize, h, ite_true]
    apply Int.isFundamentalDiscr_iff_squarefree.mpr
    exact Or.inl ⟨by omega, hs⟩
  · have h1 : a%4=1 := by omega
    simp only [discriminantSize, h, ite_false, Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_neg]
    exact Int.isFundamentalDiscr_four_mul.mpr ⟨hs, Or.inr (by omega)⟩

abbrev QA (T N : Nat) := QuadraticAlgebra ℤ (-(N : ℤ)) (T : ℤ)

/-- The literal quotient used by the executable stage presents the
standard quadratic order with parameters −N,T. -/
noncomputable def polyToQA (T N : Nat) : IntOrder T N →ₐ[ℤ] QA T N :=
  AdjoinRoot.liftAlgHom (intPoly T N) (Algebra.ofId ℤ (QA T N)) QuadraticAlgebra.omega (by
    unfold intPoly
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    simp only [map_neg, map_natCast]
    have h := QuadraticAlgebra.omega_pow_two_eq_add (R := ℤ) (a := -(N : ℤ)) (b := (T : ℤ))
    change (QuadraticAlgebra.omega : QA T N)^2 + (- (T : QA T N)*QuadraticAlgebra.omega + (N : QA T N)) = 0
    rw [h, zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
    ring)

private theorem omegaWord_relation (T N : Nat) :
    AdjoinRoot.root (intPoly T N)^2 + (-(T : IntOrder T N)*AdjoinRoot.root (intPoly T N) + N) = 0 := by
  have h := AdjoinRoot.mk_self (f := intPoly T N)
  change AdjoinRoot.mk (intPoly T N) (X^2 + (C (-(T : ℤ))*X + C (N : ℤ))) = 0 at h
  simp only [map_add, map_mul, map_pow, map_neg, map_natCast, AdjoinRoot.mk_X] at h
  exact h

noncomputable def qaToPoly (T N : Nat) : QA T N →ₐ[ℤ] IntOrder T N :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (intPoly T N), by
    rw [← pow_two, zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
    linear_combination omegaWord_relation T N⟩

@[simp] theorem polyToQA_root (T N : Nat) :
    polyToQA T N (AdjoinRoot.root (intPoly T N)) = QuadraticAlgebra.omega :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem qaToPoly_omega (T N : Nat) :
    qaToPoly T N QuadraticAlgebra.omega = AdjoinRoot.root (intPoly T N) := by
  simp [qaToPoly, QuadraticAlgebra.lift_apply_apply]

noncomputable def polyEquiv (T N : Nat) : IntOrder T N ≃ₐ[ℤ] QA T N :=
  AlgEquiv.ofAlgHom (polyToQA T N) (qaToPoly T N)
    (QuadraticAlgebra.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

@[simp] theorem polyEquiv_root (T N : Nat) :
    polyEquiv T N (AdjoinRoot.root (intPoly T N)) = QuadraticAlgebra.omega :=
  polyToQA_root T N

theorem polyEquiv_intImage (T N : Nat) (x : IntPair) :
    polyEquiv T N (intImage T N x) = ⟨x.1,x.2⟩ := by
  simp only [intImage, map_add, map_mul, map_intCast, polyEquiv_root]
  ext <;> simp

/-- A concrete model for the quadratic field named in the paper. -/
abbrev RawCM (a : Nat) := QuadraticAlgebra ℚ (-(a : ℚ)) 0

instance negativeNotSquare (a : Nat) [Fact a.Prime] : Fact (¬ IsSquare (-(a : ℚ))) := ⟨by
  rintro ⟨b,hb⟩
  have h : (0 : ℚ) < a := by exact_mod_cast (Fact.out : Nat.Prime a).pos
  nlinarith [sq_nonneg b]⟩

instance rawCMNumberField (a : Nat) [Fact a.Prime] : NumberField (RawCM a) where

abbrev RationalModel (a : Nat) :=
  QuadraticAlgebra ℚ (Int.cast (-(normParam a : ℤ))) (Int.cast (traceParam a : ℤ))

noncomputable def scale (a : Nat) : ℚˣ :=
  if a%4=3 then Units.mk0 (1/2 : ℚ) (by norm_num) else 1

noncomputable def shift (a : Nat) : ℚ := if a%4=3 then 1/2 else 0

/-- Change from the prepared root to the usual square-root model.
This keeps the chosen sign of the basis generator. -/
noncomputable def rationalModelEquiv (a : Nat) : RationalModel a ≃ₐ[ℚ] RawCM a :=
  QuadraticAlgebra.changeGeneratorEquiv (-(a : ℚ)) 0 (scale a) (shift a) (by
    by_cases h : a%4=3
    · have hq : (4 : ℚ)*(((a+1)/4 : Nat) : ℚ) = (a : ℚ)+1 := by
        exact_mod_cast (show 4*((a+1)/4) = a+1 by omega)
      simp only [scale, shift, normParam, h, ite_true, Int.cast_neg, Int.cast_natCast,
        Units.val_mk0, mul_zero]
      linear_combination (-1/4 : ℚ)*hq
    · simp [normParam, scale, shift, h]) (by
    by_cases h : a%4=3 <;> norm_num [traceParam, scale, shift, h])

theorem rationalModelEquiv_omega (a : Nat) :
    rationalModelEquiv a QuadraticAlgebra.omega =
      if a%4=3 then (1/2 : ℚ) • (1 + (QuadraticAlgebra.omega : RawCM a))
      else QuadraticAlgebra.omega := by
  unfold rationalModelEquiv
  simp only [QuadraticAlgebra.changeGeneratorEquiv_apply, QuadraticAlgebra.changeGenerator_omega]
  by_cases h : a%4=3
  · simp only [scale, shift, h, ite_true, Units.val_mk0, smul_add,
      Algebra.algebraMap_eq_smul_one]
    abel
  · simp [scale, shift, h]

noncomputable def intClosureCongr {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃ₐ[ℤ] B) : integralClosure ℤ A ≃+* integralClosure ℤ B where
  toFun x := ⟨e (x:A), x.2.map e.toAlgHom⟩
  invFun x := ⟨e.symm (x:B), x.2.map e.symm.toAlgHom⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x:A))
  right_inv x := Subtype.ext (e.apply_symm_apply (x:B))
  map_mul' x y := Subtype.ext (map_mul e (x:A) (y:A))
  map_add' x y := Subtype.ext (map_add e (x:A) (y:A))

/-- Under the manuscript's actual prime-radicand condition, no unexplained
order-equivalence premise is needed: the prepared quotient is the full
ring of integers of Q(√(-a)). This uses the pinned Mathlib theorem of Roblot. -/
noncomputable def cmOrderEquiv (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    IntOrder (traceParam a) (normParam a) ≃+* 𝓞 (RawCM a) :=
  (polyEquiv (traceParam a) (normParam a)).toRingEquiv.trans
    ((QuadraticAlgebra.Int.algEquivIntegralClosure (fundamental a ha)).toRingEquiv.trans
      (intClosureCongr (rationalModelEquiv a).toRingEquiv.toIntAlgEquiv))

theorem cmOrderEquiv_root (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    ((cmOrderEquiv a ha (AdjoinRoot.root (intPoly (traceParam a) (normParam a)))) : RawCM a) =
      if a%4=3 then (1 + (QuadraticAlgebra.omega : RawCM a))/2 else QuadraticAlgebra.omega := by
  change (rationalModelEquiv a)
    (((QuadraticAlgebra.Int.algEquivIntegralClosure (fundamental a ha))
      ((polyEquiv _ _) (AdjoinRoot.root _))).val) = _
  rw [polyEquiv_root, QuadraticAlgebra.Int.coe_algEquivIntegralClosure_omega]
  rw [rationalModelEquiv_omega]
  split
  · rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
    ring
  · rfl

/-- The basis produced from the integral algebra is exactly the
manuscript's basis on the full ring of integers. -/
noncomputable def cmQuadraticEquiv (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    QA (traceParam a) (normParam a) ≃+* 𝓞 (RawCM a) :=
  (polyEquiv (traceParam a) (normParam a)).symm.toRingEquiv.trans (cmOrderEquiv a ha)

/-- The scan's signed discriminant is the actual number-field
discriminant, not only the discriminant of a polynomial model. -/
theorem cmFieldDiscriminant (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    NumberField.discr (RawCM a) = -(discriminantSize a : ℤ) := by
  rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr (cmQuadraticEquiv a ha).symm,
    signed_discriminant]

noncomputable def cmIntegralBasis (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    Module.Basis (Fin 2) ℤ (𝓞 (RawCM a)) :=
  (QuadraticAlgebra.basis (-(normParam a : ℤ)) (traceParam a : ℤ)).map
    (cmQuadraticEquiv a ha).toIntAlgEquiv.toLinearEquiv

theorem cmIntegralBasis_zero (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    cmIntegralBasis a ha 0 = 1 := by
  change cmQuadraticEquiv a ha ((QuadraticAlgebra.basis _ _) 0) = 1
  rw [QuadraticAlgebra.basis_apply_zero, map_one]

theorem cmIntegralBasis_one (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    ((cmIntegralBasis a ha 1 : 𝓞 (RawCM a)) : RawCM a) =
      if a%4=3 then (1 + (QuadraticAlgebra.omega : RawCM a))/2 else QuadraticAlgebra.omega := by
  change ((cmOrderEquiv a ha ((polyEquiv _ _).symm ((QuadraticAlgebra.basis _ _) 1))) :
    RawCM a) = _
  rw [QuadraticAlgebra.basis_apply_one, ← polyEquiv_root (traceParam a) (normParam a),
    AlgEquiv.symm_apply_apply, cmOrderEquiv_root]

theorem rawOmega_sq (a : Nat) :
    (QuadraticAlgebra.omega : RawCM a)^2 = -(a : RawCM a) := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [Algebra.smul_def]

/-- Specialization of the full CM ring of integers through its proved
integral basis. The existing packed probe uses this same map. -/
noncomputable def specializeCM (a : Nat) [Fact a.Prime] (ha : 3 < a) (q : Nat) :
    𝓞 (RawCM a) →+* A q (traceParam a) (normParam a) :=
  (specialize q (traceParam a) (normParam a)).comp (cmOrderEquiv a ha).symm.toRingHom

theorem specializeCM_words (a : Nat) [Fact a.Prime] (ha : 3 < a)
    (q : Nat) (hq : 0 < q) (x : IntPair) :
    image q (traceParam a) (normParam a) (reducePair q x) =
      specializeCM a ha q (cmOrderEquiv a ha (intImage (traceParam a) (normParam a) x)) := by
  simpa only [specializeCM, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    using (reducePair_correct q _ _ hq x).2

/-- Packed multiplication is the reduction of multiplication of the
actual integral CM elements, not just of formal coefficient pairs. -/
theorem packed_specializeCM_mul (a : Nat) [Fact a.Prime] (ha : 3 < a)
    (q : Nat) (hq : 0 < q) (x y : IntPair) :
    let T := traceParam a
    let N := normParam a
    image q T N (mulPacked q T (negN q N) (reducePair q x) (reducePair q y)) =
      specializeCM a ha q
        (cmOrderEquiv a ha (intImage T N x) * cmOrderEquiv a ha (intImage T N y)) := by
  dsimp only
  rw [packed_correct _ _ _ hq, specializeCM_words a ha q hq x,
    specializeCM_words a ha q hq y, map_mul]

end PrimeFieldFactorization.ConductorCMOrder
