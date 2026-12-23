module

public import FactorizationAlgebra.RetainedPrimaryBinomialField
public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import FactorizationAlgebra.AffineIdealPresentation

/-! Literal coefficient handoff between the binomial fields in the
scheduled tower, with an exact one-step power-basis row transform. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial Module
namespace PrimeFieldFactorization.RiemannRoch.PrimaryCoefficientHandoff
noncomputable section

open PrimaryBinomialField (At modulus)

variable {K : Type} [Field K]

theorem modulus_monic {q : ℕ} (hq : 0 < q) (v : ℕ) (ω : K) :
    (modulus q v ω).Monic := monic_X_pow_sub_C ω (pow_ne_zero _ hq.ne')

theorem modulus_degree (q v : ℕ) (ω : K) :
    (modulus q v ω).natDegree = q ^ v := natDegree_X_pow_sub_C ω

/-- Literal coefficient coordinates, in increasing powers of the
actual quotient indeterminate. -/
def basis {q : ℕ} (hq : 0 < q) (v : ℕ) (ω : K) : Basis (Fin (q ^ v)) K (At q v ω) :=
  (AdjoinRoot.powerBasis' (modulus_monic hq v ω)).basis.reindex (finCongr (modulus_degree q v ω))

theorem basis_pow {q : ℕ} (hq : 0 < q) (v : ℕ) (ω : K) (i : Fin (q ^ v)) :
    basis hq v ω i = AdjoinRoot.root (modulus q v ω) ^ i.val := by
  rw [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The `i`th old coefficient goes to position `iq`, still below
the new modulus degree. No modulus reduction is needed. -/
def strideIndex {q : ℕ} (hq : 0 < q) (v : ℕ) (i : Fin (q ^ v)) : Fin (q ^ (v+1)) :=
  ⟨i.val * q, pow_succ q v ▸ Nat.mul_lt_mul_of_pos_right i.isLt hq⟩

def expandStride {q : ℕ} (hq : 0 < q) {v : ℕ} (x : Fin (q ^ v) → K)
    (j : Fin (q ^ (v+1))) : K :=
  if j.val % q = 0 then x ⟨j.val / q, (Nat.div_lt_iff_lt_mul hq).mpr
    ((pow_succ q v) ▸ j.isLt)⟩ else 0

theorem step_basis {q : ℕ} (hq : 0 < q) (v : ℕ) (ω : K) (i : Fin (q ^ v)) :
    PrimaryBinomialField.step q v ω (basis hq v ω i) =
      basis hq (v+1) ω (strideIndex hq v i) := by
  rw [basis_pow, basis_pow, map_pow, PrimaryBinomialField.step_root, ← pow_mul]
  change AdjoinRoot.root (modulus q (v+1) ω) ^ (q*i.val) = _ ^ (i.val*q)
  rw [Nat.mul_comm q i.val]

/-- The literal one-step write on all coefficient indices, including
zero at every position that is not a multiple of the stride. -/
theorem step_coordinates {q : ℕ} (hq : 0 < q) (v : ℕ) (ω : K) (u : At q v ω) (j : Fin (q ^ (v+1))) :
    (basis hq (v+1) ω).equivFun (PrimaryBinomialField.step q v ω u) j =
      expandStride hq ((basis hq v ω).equivFun u) j := by
  classical
  let c := (basis hq v ω).equivFun u
  have hex : PrimaryBinomialField.step q v ω u =
      ∑ i : Fin (q ^ v), c i • basis hq (v+1) ω (strideIndex hq v i) := by
    have H := congrArg (PrimaryBinomialField.step q v ω) ((basis hq v ω).sum_equivFun u)
    simpa only [map_sum, map_smul, step_basis] using H.symm
  rw [hex, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, Basis.equivFun_self, smul_eq_mul]
  unfold expandStride
  split
  · rename_i h
    let i : Fin (q^v) := ⟨j.val / q, (Nat.div_lt_iff_lt_mul hq).mpr
      ((pow_succ q v) ▸ j.isLt)⟩
    have hie : strideIndex hq v i = j := by
      apply Fin.ext
      change j.val / q * q = j.val
      exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr h)
    rw [Finset.sum_eq_single i]
    · simp [hie, c, i]
    · intro k _ hki
      have hk : strideIndex hq v k ≠ j := by
        intro hkj
        apply hki
        apply Fin.ext
        exact Nat.eq_of_mul_eq_mul_right hq (congrArg Fin.val (hkj.trans hie.symm))
      simp [hk]
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro i hi
    have hne : strideIndex hq v i ≠ j := by
      intro he
      apply h
      rw [← he]
      exact Nat.mul_mod_left i.val q
    simp [hne]

/-- One scalar map for any reported depth increment. At equal depths
the quotient and its indeterminate are literally unchanged. -/
def advance (q v w : ℕ) (ω : K) (h : v ≤ w) : At q v ω →ₐ[K] At q w ω :=
  AdjoinRoot.liftAlgHom (modulus q v ω) (Algebra.ofId K (At q w ω))
    (AdjoinRoot.root (modulus q w ω) ^ (q ^ (w-v))) (by
      change (X ^ (q ^ v) - C ω : K[X]).eval₂ (algebraMap K (At q w ω)) _ = 0
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
      change (AdjoinRoot.root (modulus q w ω) ^ (q ^ (w-v))) ^ (q^v) -
        algebraMap K (At q w ω) ω = 0
      rw [← pow_mul, Nat.mul_comm, ← pow_add, Nat.add_sub_of_le h, PrimaryBinomialField.root_pow, sub_self])

theorem advance_root (q v w : ℕ) (ω : K) (h : v ≤ w) :
    advance q v w ω h (AdjoinRoot.root (modulus q v ω)) =
      AdjoinRoot.root (modulus q w ω) ^ (q ^ (w-v)) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem advance_same (q v : ℕ) (ω : K) (h : v ≤ v) :
    advance q v v ω h = AlgHom.id K (At q v ω) := by
  apply AdjoinRoot.algHom_ext
  rw [advance_root, Nat.sub_self, pow_zero, pow_one]
  rfl

theorem advance_step (q v : ℕ) (ω : K) (h : v ≤ v+1) :
    advance q v (v+1) ω h = PrimaryBinomialField.step q v ω := by
  apply AdjoinRoot.algHom_ext
  rw [advance_root, PrimaryBinomialField.step_root, Nat.add_sub_cancel_left, pow_one]

/-- Each depth increment belongs to the fixed manuscript schedule. -/
abbrev depth (p q ell : ℕ) := LevelPairWindow.depth ell (orderOf ((p : ℕ) : ZMod q)) (q-1)

abbrev Window (p q ell : ℕ) (ω : K) := At q (depth p q ell) ω

def adjacent {p q ell : ℕ} (hq : 1 < q) (ω : K) : Window p q ell ω →ₐ[K] Window p q (ell+1) ω :=
  advance q _ _ ω (ScheduledField.depth_mono (by omega) (Nat.le_succ ell))

theorem adjacent_depth {p q ell : ℕ} (hq : 1 < q) :
    depth p q (ell+1) = depth p q ell ∨ depth p q (ell+1) = depth p q ell + 1 :=
  ScheduledField.depth_adjacent (by omega) ell

theorem adjacent_scalar {p q ell : ℕ} (hq : 1 < q) (ω x : K) :
    adjacent (p := p) (ell := ell) hq ω (algebraMap K (Window p q ell ω) x) =
      algebraMap K (Window p q (ell+1) ω) x :=
  (adjacent hq ω).commutes x

theorem adjacent_injective [Finite K] {p q ell : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) :
    Function.Injective (adjacent (p := p) (ell := ell) hq.one_lt ω) := by
  let : Field (Window p q ell ω) := PrimaryBinomialField.field hq hq2 hs hω _
  let : Field (Window p q (ell+1) ω) := PrimaryBinomialField.field hq hq2 hs hω _
  exact (adjacent hq.one_lt ω).injective

theorem advance_same_of_eq (q v w : ℕ) (ω : K) (h : v ≤ w) (he : w = v) (x : At q v ω) :
    advance q v w ω h x = cast (congrArg (fun z => At q z ω) he.symm) x := by
  subst w
  rw [advance_same]
  rfl

theorem advance_step_of_eq (q v w : ℕ) (ω : K) (h : v ≤ w) (he : w = v+1) (x : At q v ω) :
    advance q v w ω h x =
      cast (congrArg (fun z => At q z ω) he.symm) (PrimaryBinomialField.step q v ω x) := by
  subst w
  rw [advance_step]
  rfl

theorem adjacent_plateau {p q ell : ℕ} (hq : 1 < q) (ω : K)
    (he : depth p q (ell+1) = depth p q ell) (x : Window p q ell ω) :
    adjacent hq ω x = cast (congrArg (fun z => At q z ω) he.symm) x :=
  advance_same_of_eq q _ _ ω _ he x

theorem adjacent_extension {p q ell : ℕ} (hq : 1 < q) (ω : K)
    (he : depth p q (ell+1) = depth p q ell + 1) (x : Window p q ell ω) :
    adjacent hq ω x =
      cast (congrArg (fun z => At q z ω) he.symm) (PrimaryBinomialField.step q (depth p q ell) ω x) :=
  advance_step_of_eq q _ _ ω _ he x

theorem advance_step_coordinates {q : ℕ} (hq : 0 < q) (v w : ℕ) (ω : K)
    (h : v ≤ w) (he : w = v+1) (x : At q v ω) (j : Fin (q^w)) :
    (basis hq w ω).equivFun (advance q v w ω h x) j =
      expandStride hq ((basis hq v ω).equivFun x) (Fin.cast (congrArg (q ^ ·) he) j) := by
  subst w
  rw [advance_step]
  exact step_coordinates hq v ω x j

/-- On an adjacent extension the ready-to-use coordinate map is
exactly the stride transform on the existing coefficient row. -/
theorem adjacent_extension_coordinates {p q ell : ℕ} (hq : 1 < q) (ω : K)
    (he : depth p q (ell+1) = depth p q ell + 1) (x : Window p q ell ω)
    (j : Fin (q ^ depth p q (ell+1))) :
    (basis (show 0 < q by omega) (depth p q (ell+1)) ω).equivFun (adjacent hq ω x) j =
      expandStride (show 0 < q by omega) ((basis (show 0 < q by omega) (depth p q ell) ω).equivFun x)
        (Fin.cast (congrArg (q ^ ·) he) j) :=
  advance_step_coordinates _ _ _ _ _ he x j

/-- Coefficientwise transport of the original polynomial by the same
map that carries the original indexed root labels and deck scalar. -/
theorem adjacent_base_polynomial {p q ell : ℕ} (hq : 1 < q) (ω : K) (P : K[X]) :
    (P.map (algebraMap K (Window p q ell ω))).map (adjacent hq ω).toRingHom =
      P.map (algebraMap K (Window p q (ell+1) ω)) := by
  rw [map_map]
  congr 1
  exact RingHom.ext (adjacent_scalar hq ω)

/-- No re-enumeration or order change of old labels is performed. -/
theorem adjacent_label_order {p q ell : ℕ} (hq : 1 < q) (ω : K) {m : ℕ} (tp : Fin m → K) :
    (fun j => adjacent hq ω (algebraMap K (Window p q ell ω) (tp j))) =
      fun j => algebraMap K (Window p q (ell+1) ω) (tp j) :=
  funext (fun j => adjacent_scalar hq ω (tp j))

theorem adjacent_label_isRoot {p q ell : ℕ} (hq : 1 < q) (ω : K) {P : (Window p q ell ω)[X]}
    {t : Window p q ell ω} (ht : P.IsRoot t) :
    (P.map (adjacent hq ω).toRingHom).IsRoot (adjacent hq ω t) := by
  change (P.map (adjacent hq ω).toRingHom).eval ((adjacent hq ω).toRingHom t) = 0
  rw [eval_map_apply,ht,map_zero]

/-- The field actually attached to a scheduled quotient when the
radicand has the certified full primary order. -/
noncomputable abbrev windowField [Finite K] {p q ell : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) : Field (Window p q ell ω) :=
  PrimaryBinomialField.field hq hq2 hs hω _

/-- Dense rows over the coefficient field use exactly the same
polynomial map. The original affine row shape is unchanged. -/
theorem adjacent_dense [Finite K] {p q ell w : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q))
    (f : Fin w → Window p q ell ω) :
    let _ := windowField (p := p) (ell := ell) hq hq2 hs hω
    let _ := windowField (p := p) (ell := ell+1) hq hq2 hs hω
    denseCertificatePolynomial (fun i => adjacent hq.one_lt ω (f i)) =
      (denseCertificatePolynomial f).map (adjacent hq.one_lt ω).toRingHom := by
  let _ := windowField (p := p) (ell := ell) hq hq2 hs hω
  let _ := windowField (p := p) (ell := ell+1) hq hq2 hs hω
  change denseCertificatePolynomial (fun i => adjacent hq.one_lt ω (f i)) =
    (denseCertificatePolynomial f).map (adjacent hq.one_lt ω).toRingHom
  unfold denseCertificatePolynomial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.map_monomial]
  rfl

/-- Fraction coordinates follow the same scalar embedding, not
another field choice. The geometric divisor transport is separate. -/
theorem adjacent_fraction [Finite K] {p q ell : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q))
    (N B : (Window p q ell ω)[X]) :
    let _ := windowField (p := p) (ell := ell) hq hq2 hs hω
    let _ := windowField (p := p) (ell := ell+1) hq hq2 hs hω
    let φ := (adjacent (p := p) (ell := ell) hq.one_lt ω).toRingHom
    FixedCoverCoordinates.ratMap φ
      (algebraMap _ (RatFunc (Window p q ell ω)) N / algebraMap _ (RatFunc (Window p q ell ω)) B) =
      algebraMap _ (RatFunc (Window p q (ell+1) ω)) (N.map φ) /
        algebraMap _ (RatFunc (Window p q (ell+1) ω)) (B.map φ) := by
  let _ := windowField (p := p) (ell := ell) hq hq2 hs hω
  let _ := windowField (p := p) (ell := ell+1) hq hq2 hs hω
  exact FixedCoverCoordinates.ratMap_fraction (adjacent (p := p) (ell := ell) hq.one_lt ω).toRingHom N B

end
end PrimeFieldFactorization.RiemannRoch.PrimaryCoefficientHandoff
