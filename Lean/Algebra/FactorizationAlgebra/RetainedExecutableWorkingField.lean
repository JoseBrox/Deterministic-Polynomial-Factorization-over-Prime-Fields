module

public import FactorizationAlgebra.RetainedDenseNativeRead
public import Mathlib.FieldTheory.Finite.Basic

/-! Working-field arithmetic on actual fixed-width power-basis words.
The quotient field is used only as a proof model. -/

@[expose] public section

open scoped Polynomial BigOperators NNRat
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace ExecutableWorking

variable {p d : ℕ} [Fact (Nat.Prime p)]

/-- Genuine monic irreducible modulus; only `packet` is runtime data. -/
structure Modulus (p d : ℕ) [Fact (Nat.Prime p)] where
  packet : WorkingWord p (d+1)
  monic : (denseCertificatePolynomial packet).Monic
  degree : (denseCertificatePolynomial packet).natDegree = d
  positive : 0 < d
  irreducible : Irreducible (denseCertificatePolynomial packet)

noncomputable abbrev Modulus.polynomial (M : Modulus p d) : (ZMod p)[X] :=
  denseCertificatePolynomial M.packet

instance (M : Modulus p d) : Fact (Irreducible M.polynomial) := ⟨M.irreducible⟩

/-- Keeping the vector as data prevents a repeated coefficient read
from recomputing the preceding power or reduction. -/
structure E (M : Modulus p d) where
  word : Vector (ZMod p) d
deriving DecidableEq

variable {M : Modulus p d}

def E.coeffs (x : E M) : WorkingWord p d := fun i => x.word[i.val]

noncomputable def view (x : E M) : AdjoinRoot M.polynomial :=
  RetainedResidueRoot.value M.polynomial x.word

def coordEquiv (M : Modulus p d) : (Fin d → ZMod p) ≃ E M where
  toFun a := ⟨Vector.ofFn a⟩
  invFun x := x.coeffs
  left_inv a := by funext j; simp [E.coeffs]
  right_inv x := by
    cases x with
    | mk r =>
      change (⟨Vector.ofFn (fun j : Fin d => r[j.val])⟩ : E M) = ⟨r⟩
      rw [Vector.ofFn_getElem]

instance : Fintype (E M) := Fintype.ofEquiv _ (coordEquiv M)

theorem card_eq : Fintype.card (E M) = p ^ d := by
  change @Fintype.card (E M) (Fintype.ofEquiv _ (coordEquiv M)) = _
  rw [Fintype.ofEquiv_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]

private theorem basis_bijective (m : (ZMod p)[X]) (hm : m.Monic) (hd : m.natDegree = d) :
    Function.Bijective (fun a : Fin d → ZMod p => AdjoinRoot.mk m (denseCertificatePolynomial a)) := by
  subst d
  exact RetainedResidueRoot.value_dense_bijective m hm

theorem view_bijective : Function.Bijective (view (M := M)) := by
  have E : view (M := M) ∘ coordEquiv M =
      fun a : Fin d → ZMod p => AdjoinRoot.mk M.polynomial (denseCertificatePolynomial a) := by
    funext a
    exact RetainedResidueRoot.value_pack _ _
  exact (Function.Bijective.of_comp_iff view (coordEquiv M).bijective).mp
    ((congrArg Function.Bijective E).mpr (basis_bijective M.polynomial M.monic M.degree))

noncomputable def viewEquiv (M : Modulus p d) : E M ≃ AdjoinRoot M.polynomial :=
  Equiv.ofBijective view view_bijective

def const (x : ZMod p) : E M :=
  ⟨Vector.ofFn fun i => if i.val = 0 then x else 0⟩

def add (x y : E M) : E M := ⟨Vector.ofFn fun i => x.coeffs i + y.coeffs i⟩
def neg (x : E M) : E M := ⟨Vector.ofFn fun i => -x.coeffs i⟩
def sub (x y : E M) : E M := ⟨Vector.ofFn fun i => x.coeffs i - y.coeffs i⟩
def mul (x y : E M) : E M :=
  ⟨NativeFrobenius.mul (denseCertificateRead M.packet) x.word y.word⟩

def pow (x : E M) (n : ℕ) : E M :=
  binaryPowerWith (const 1) x mul n

def inv (x : E M) : E M :=
  if x = const 0 then const 0 else pow x (p ^ d - 2)

def div (x y : E M) : E M := mul x (inv y)

def zpow (x : E M) : ℤ → E M
  | .ofNat n => pow x n
  | .negSucc n => inv (pow x (n+1))

theorem view_const (x : ZMod p) : view (const (M := M) x) = AdjoinRoot.of M.polynomial x := by
  rw [view,const,RetainedResidueRoot.value_pack]
  change AdjoinRoot.mk M.polynomial (denseCertificatePolynomial _) =
    AdjoinRoot.mk M.polynomial (C x)
  apply congrArg (AdjoinRoot.mk M.polynomial)
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C]
  by_cases hj : j < d
  · simp [denseCertificateRead,hj]
  · have h0 := M.positive
    simp [denseCertificateRead,hj,show j ≠ 0 by omega]

theorem view_add (x y : E M) : view (add x y) = view x + view y := by
  rw [view,add,RetainedResidueRoot.value_pack]
  have H (a : E M) : view a = AdjoinRoot.mk M.polynomial (denseCertificatePolynomial a.coeffs) :=
    RetainedResidueRoot.value_dense _ _
  rw [H,H,← map_add]
  congr 1
  simp only [denseCertificatePolynomial,map_add,Finset.sum_add_distrib]

theorem view_neg (x : E M) : view (neg x) = -view x := by
  rw [view,neg,RetainedResidueRoot.value_pack]
  rw [view,RetainedResidueRoot.value_dense]
  change _ = -AdjoinRoot.mk M.polynomial (denseCertificatePolynomial x.coeffs)
  rw [← map_neg]
  congr 1
  simp [denseCertificatePolynomial,monomial_neg,Finset.sum_neg_distrib]

theorem view_sub (x y : E M) : view (sub x y) = view x - view y := by
  rw [view,sub,RetainedResidueRoot.value_pack]
  simp only [view,RetainedResidueRoot.value_dense]
  change _ = AdjoinRoot.mk M.polynomial (denseCertificatePolynomial x.coeffs) -
    AdjoinRoot.mk M.polynomial (denseCertificatePolynomial y.coeffs)
  rw [← map_sub]
  congr 1
  simp [denseCertificatePolynomial,monomial_sub,Finset.sum_sub_distrib]

private theorem view_nativeMul {m : (ZMod p)[X]} (hm : m.Monic) (hd : m.natDegree = d)
    (a b : Vector (ZMod p) d) :
    RetainedResidueRoot.value m (NativeFrobenius.mul m.coeff a b) =
      RetainedResidueRoot.value m a * RetainedResidueRoot.value m b := by
  subst d
  exact NativeFrobenius.image_mul m hm a b

theorem view_mul (x y : E M) : view (mul x y) = view x * view y := by
  have E : denseCertificateRead M.packet = M.polynomial.coeff := by
    funext i
    exact (denseCertificatePolynomial_coeff _ _).symm
  rw [view,mul,E]
  exact view_nativeMul M.monic M.degree x.word y.word

theorem view_pow (x : E M) (n : ℕ) : view (pow x n) = view x ^ n := by
  exact binaryPowerWith_image _ _ _ view (by rw [view_const,map_one]) view_mul n

theorem view_inv (x : E M) : view (inv x) = (view x)⁻¹ := by
  by_cases hx : x = const 0
  · rw [inv,ite_eq_left hx,hx,view_const,map_zero,inv_zero]
  · rw [inv,ite_eq_right hx,view_pow]
    let : Fintype (AdjoinRoot M.polynomial) := Fintype.ofEquiv (E M) (viewEquiv M)
    have hc : Fintype.card (AdjoinRoot M.polynomial) = p ^ d :=
      (Fintype.ofEquiv_card (viewEquiv M)).trans card_eq
    have H := Fintype.one_lt_card (α := AdjoinRoot M.polynomial)
    have hn : view x ≠ 0 := by
      intro h
      apply hx
      apply view_bijective.1
      rw [h,view_const,map_zero]
    have hF := FiniteField.pow_card_sub_one_eq_one (view x) hn
    rw [hc] at hF H
    rw [← mul_eq_one_iff_eq_inv₀ hn,← pow_succ,show p ^ d - 2 + 1 = p ^ d - 1 by omega]
    exact hF

theorem view_div (x y : E M) : view (div x y) = view x / view y := by
  rw [div,view_mul,view_inv,div_eq_mul_inv]

theorem view_zpow (x : E M) (n : ℤ) : view (zpow x n) = view x ^ n := by
  cases n
  · rw [zpow,view_pow]
    exact (zpow_natCast _ _).symm
  · rw [zpow,view_inv,view_pow,zpow_negSucc]

section Instances
local instance : Zero (E M) := ⟨const 0⟩
local instance : One (E M) := ⟨const 1⟩
local instance : Add (E M) := ⟨add⟩
local instance : Neg (E M) := ⟨neg⟩
local instance : Sub (E M) := ⟨sub⟩
local instance : Mul (E M) := ⟨mul⟩
local instance : Inv (E M) := ⟨inv⟩
local instance : Div (E M) := ⟨div⟩
local instance : SMul ℕ (E M) := ⟨fun n x => mul (const (n : ZMod p)) x⟩
local instance : SMul ℤ (E M) := ⟨fun n x => mul (const (n : ZMod p)) x⟩
local instance : SMul ℚ≥0 (E M) := ⟨fun n x => mul (const (n : ZMod p)) x⟩
local instance : SMul ℚ (E M) := ⟨fun n x => mul (const (n : ZMod p)) x⟩
local instance : Pow (E M) ℕ := ⟨pow⟩
local instance : Pow (E M) ℤ := ⟨zpow⟩
local instance : NatCast (E M) := ⟨fun n => const (n : ZMod p)⟩
local instance : IntCast (E M) := ⟨fun n => const (n : ZMod p)⟩
local instance : NNRatCast (E M) := ⟨fun n => const (n : ZMod p)⟩
local instance : RatCast (E M) := ⟨fun n => const (n : ZMod p)⟩

/-- Proof-only model with the same operations. Kept out of the
actual dictionary's data fields. -/
@[instance_reducible] private noncomputable def modelField : Field (E M) :=
  (view_bijective (M := M)).1.field view
    (by change view (const (M := M) 0) = _; rw [view_const,map_zero])
    (by change view (const (M := M) 1) = _; rw [view_const,map_one])
    view_add view_mul view_neg view_sub view_inv view_div
    (by intro n x; change view (mul (const (n : ZMod p)) x) = _
        rw [view_mul,view_const,map_natCast,nsmul_eq_mul])
    (by intro n x; change view (mul (const (n : ZMod p)) x) = _
        rw [view_mul,view_const,map_intCast,zsmul_eq_mul])
    (by intro n x; change view (mul (const (n : ZMod p)) x) = _
        rw [view_mul,view_const,map_nnratCast,NNRat.smul_def])
    (by intro n x; change view (mul (const (n : ZMod p)) x) = _
        rw [view_mul,view_const,map_ratCast,Rat.smul_def])
    view_pow view_zpow
    (by intro n; change view (const (M := M) (n : ZMod p)) = _; rw [view_const,map_natCast])
    (by intro n; change view (const (M := M) (n : ZMod p)) = _; rw [view_const,map_intCast])
    (by intro n; change view (const (M := M) (n : ZMod p)) = _; rw [view_const,map_nnratCast])
    (by intro n; change view (const (M := M) (n : ZMod p)) = _; rw [view_const,map_ratCast])


/-- All data fields are direct dense code. Only the law proofs consult
the mathematical quotient model. -/
instance : Field (E M) where
  zero := const 0
  one := const 1
  add := add
  neg := neg
  sub := sub
  mul := mul
  inv := inv
  div := div
  nsmul n x := mul (const (n : ZMod p)) x
  zsmul n x := mul (const (n : ZMod p)) x
  npow n x := pow x n
  zpow n x := zpow x n
  natCast n := const (n : ZMod p)
  intCast n := const (n : ZMod p)
  nnratCast n := const (n : ZMod p)
  ratCast n := const (n : ZMod p)
  nnqsmul n x := mul (const (n : ZMod p)) x
  qsmul n x := mul (const (n : ZMod p)) x
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl
  exists_pair_ne := by
    let : Field (E M) := modelField
    exact exists_pair_ne (E M)
  add_assoc := by
    let : Field (E M) := modelField
    exact add_assoc
  zero_add := by
    let : Field (E M) := modelField
    exact zero_add
  add_zero := by
    let : Field (E M) := modelField
    exact add_zero
  nsmul_zero := by
    let : Field (E M) := modelField
    exact zero_nsmul
  nsmul_succ := by
    let : Field (E M) := modelField
    exact AddMonoid.nsmul_succ
  add_comm := by
    let : Field (E M) := modelField
    exact add_comm
  mul_assoc := by
    let : Field (E M) := modelField
    exact mul_assoc
  one_mul := by
    let : Field (E M) := modelField
    exact one_mul
  mul_one := by
    let : Field (E M) := modelField
    exact mul_one
  npow_zero := by
    let : Field (E M) := modelField
    exact pow_zero
  npow_succ := by
    let : Field (E M) := modelField
    exact Monoid.npow_succ
  zero_mul := by
    let : Field (E M) := modelField
    exact zero_mul
  mul_zero := by
    let : Field (E M) := modelField
    exact mul_zero
  left_distrib a b c := by
    apply view_bijective.1
    change view (mul a (add b c)) = view (add (mul a b) (mul a c))
    rw [view_mul,view_add,view_add,view_mul,view_mul,mul_add]
  right_distrib a b c := by
    apply view_bijective.1
    change view (mul (add a b) c) = view (add (mul a c) (mul b c))
    rw [view_mul,view_add,view_add,view_mul,view_mul,add_mul]
  natCast_zero := by
    let : Field (E M) := modelField
    exact Nat.cast_zero
  natCast_succ := by
    let : Field (E M) := modelField
    exact Nat.cast_succ
  sub_eq_add_neg := by
    let : Field (E M) := modelField
    exact sub_eq_add_neg
  zsmul_zero' := by
    let : Field (E M) := modelField
    exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by
    let : Field (E M) := modelField
    exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by
    let : Field (E M) := modelField
    exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by
    let : Field (E M) := modelField
    exact neg_add_cancel
  intCast_ofNat := by
    let : Field (E M) := modelField
    exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by
    let : Field (E M) := modelField
    exact Int.cast_negSucc
  mul_comm := by
    let : Field (E M) := modelField
    exact mul_comm
  div_eq_mul_inv := by
    let : Field (E M) := modelField
    exact div_eq_mul_inv
  zpow_zero' := by
    let : Field (E M) := modelField
    exact DivInvMonoid.zpow_zero'
  zpow_succ' := by
    let : Field (E M) := modelField
    exact DivInvMonoid.zpow_succ'
  zpow_neg' := by
    let : Field (E M) := modelField
    exact DivInvMonoid.zpow_neg'
  mul_inv_cancel _ h := by
    let : Field (E M) := modelField
    exact mul_inv_cancel₀ h
  inv_zero := by
    let : Field (E M) := modelField
    exact inv_zero
  nnratCast_def := by
    let : Field (E M) := modelField
    exact DivisionRing.nnratCast_def
  ratCast_def := by
    let : Field (E M) := modelField
    exact DivisionRing.ratCast_def

end Instances

noncomputable def viewRingEquiv (M : Modulus p d) : E M ≃+* AdjoinRoot M.polynomial where
  __ := viewEquiv M
  map_mul' := view_mul
  map_add' := view_add

/-- Canonical native scalar injection; its data path is a vector fill. -/
def nativeMap (M : Modulus p d) : ZMod p →+* E M where
  toFun := const
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := (view_bijective (M := M)).1 (by
    change view (const (x+y)) = view (add (const x) (const y))
    rw [view_const,view_add,view_const,view_const,map_add])
  map_mul' x y := (view_bijective (M := M)).1 (by
    change view (const (x*y)) = view (mul (const x) (const y))
    rw [view_const,view_mul,view_const,view_const,map_mul])

instance : Algebra (ZMod p) (E M) := (nativeMap M).toAlgebra

instance : CharP (E M) p := charP_of_injective_ringHom
  (f := nativeMap M) (fun x y h => (AdjoinRoot.of M.polynomial).injective (by
    have H := congrArg (view (M := M)) h
    change view (const x) = view (const y) at H
    simpa only [view_const] using H)) p

section Emit
variable {q w v u : ℕ}

local notation "poly" => denseCertificatePolynomial

/-- No re-encoding callback: every scalar is already a canonical
power-basis word produced by the computational field dictionary. -/
def emitWorkingFactor (r : DenseYFactorReply (E M) q w) : WorkingFactorReply p q d w :=
  match r with
  | .inl (g,c) => .inl (fun j => (g j).coeffs,fun j => (c j).coeffs)
  | .inr (γ,j,g,c) => .inr (γ.coeffs,j,fun k => (g k).coeffs,fun k => (c k).coeffs)

def denseWorkingRows : DenseYFactorReply (E M) q w →
    DenseMaskRow (E M) w × DenseMaskRow (E M) w
  | .inl (g,c) => (g,c)
  | .inr (_,_,g,c) => (g,c)

theorem emitWorkingRows_exact (a : DenseMaskRow (E M) w) :
    workingRowsValue M.polynomial (fun j => (a j).coeffs) =
      (poly a).map (viewRingEquiv M).toRingHom := by
  have H (x : E M) : workingWordValue M.polynomial x.coeffs = viewRingEquiv M x :=
    (RetainedResidueRoot.value_dense M.polynomial x.word).symm
  ext j
  rw [workingRowsValue,coeff_map,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hj : j < w
  · simp [denseCertificateRead,hj,H]
  · simp [denseCertificateRead,hj]

def readDenseWorkingFactor (r : DenseYFactorReply (E M) q w) :
    Option (NativeWorkingFactorReply p q d w) :=
  readNativeWorkingSplit d M.packet (emitWorkingFactor r)

private theorem view_nativeMap :
    (viewRingEquiv M).toRingHom.comp (nativeMap M) = AdjoinRoot.of M.polynomial := by
  ext x
  exact view_const x

private theorem properSplit_map {K L : Type} [Field K] [Field L] (e : K →+* L)
    {h g c : K[X]} (hp : ProperSplit h g c) :
    ProperSplit (h.map e) (g.map e) (c.map e) := by
  refine ⟨?_,hp.leftMonic.map e,hp.rightMonic.map e,?_,?_,?_,?_⟩
  · rw [← Polynomial.map_mul,hp.factorization]
  · simpa only [natDegree_map] using hp.leftPositive
  · simpa only [natDegree_map] using hp.rightPositive
  · simpa only [natDegree_map] using hp.leftStrict
  · simpa only [natDegree_map] using hp.rightStrict

/-- The actual prime-node factors in the computational extension
read back successfully. Their base extensions are the original
computational rows, not just two associated representatives. -/
theorem readDenseWorkingFactor_proper (h : (ZMod p)[X]) (hh : h.Monic) (hs : h.Splits)
    (r : DenseYFactorReply (E M) q w)
    (hp : ProperSplit (h.map (nativeMap M)) (poly (denseWorkingRows r).1)
      (poly (denseWorkingRows r).2)) :
    ∃ (g c : DenseMaskRow (ZMod p) w),
      readDenseWorkingFactor r = some (nativeWorkingTag (emitWorkingFactor r) g c) ∧
      ProperSplit h (poly g) (poly c) ∧
      (poly g).map (nativeMap M) = poly (denseWorkingRows r).1 ∧
      (poly c).map (nativeMap M) = poly (denseWorkingRows r).2 := by
  have hL : workingRowsValue M.polynomial (workingFactorRows (emitWorkingFactor r)).1 =
      (poly (denseWorkingRows r).1).map (viewRingEquiv M).toRingHom := by
    cases r with
    | inl x => exact emitWorkingRows_exact x.1
    | inr x => exact emitWorkingRows_exact x.2.2.1
  have hR : workingRowsValue M.polynomial (workingFactorRows (emitWorkingFactor r)).2 =
      (poly (denseWorkingRows r).2).map (viewRingEquiv M).toRingHom := by
    cases r with
    | inl x => exact emitWorkingRows_exact x.2
    | inr x => exact emitWorkingRows_exact x.2.2.2
  have H := properSplit_map (viewRingEquiv M).toRingHom hp
  rw [Polynomial.map_map,view_nativeMap,← hL,← hR] at H
  have hD : 0 < M.polynomial.natDegree := M.degree.symm ▸ M.positive
  obtain ⟨g,c,hOut,hP,hg,hc⟩ :=
    readNativeWorkingSplit_proper M.monic hD M.packet rfl h hh hs (emitWorkingFactor r) H
  rw [M.degree] at hOut
  refine ⟨g,c,hOut,hP,?_,?_⟩
  · apply Polynomial.map_injective (viewRingEquiv M).toRingHom (viewRingEquiv M).injective
    rwa [Polynomial.map_map,view_nativeMap,← hL]
  · apply Polynomial.map_injective (viewRingEquiv M).toRingHom (viewRingEquiv M).injective
    rwa [Polynomial.map_map,view_nativeMap,← hR]

/-- A direct executable specialization of the dense factor continuation,
retaining indices and the selected packet. This adds no field reader or
output encoding premise to the runtime interface. -/
def runNativeWorkingFactor {q : ℕ} [NeZero q] (s : ℕ) (ζ : E M)
    (f : Fin v → E M) (A : ℕ → RetainedFactorFreeLevel (E M) q) (N : ℕ)
    (port : RetainedScalarRootPort (E M) q) (masks : ℕ → Fin q → DenseMaskRow (E M) u) :
    Option (ℕ × (Σ a : AffineSupportFractionPacket (E M) q,
      Option (NativeWorkingFactorReply p q d (max v (max u (max a.numWidth a.denWidth)))))) :=
  (runDenseFactorFreeSplit s ζ f A N port masks).map fun (t,o) =>
    (t,⟨o.1,o.2.bind readDenseWorkingFactor⟩)

end Emit

end ExecutableWorking
end PrimeFieldFactorization.RiemannRoch
