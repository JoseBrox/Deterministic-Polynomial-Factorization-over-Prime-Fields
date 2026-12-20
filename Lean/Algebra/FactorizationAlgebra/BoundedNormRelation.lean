module

public import FactorizationAlgebra.AffineJointMeet
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot

/-! A dense semantic solve of the actual bounded coefficient relation
(116.14) with the affine leading boundary conditions (116.15).
This does not construct the matched maximal order, prove geometric
consistency for its coefficient frames, or implement the fast shifted
relation algorithm. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K]

section NormalizedKernel

variable [DecidableEq K] {n : ℕ}

/-- Search actual native nullspace columns for nonzero homogenizer
and scale the entire first passing column, not just its projection. -/
def solveNormalizedNativeKernel (A : Matrix (Fin n) (Fin n) K) (u : Fin n) : Option (Fin n → K) :=
  (buildFirstPassKernel A (Nat.zero_lt_of_lt u.isLt)).bind fun out =>
    (firstCertifiedTest (fun j => out.nativeColumn j u ≠ 0)
      (List.finRange (n-out.pivots))).map (fun j =>
        (out.nativeColumn j u)⁻¹ • out.nativeColumn j)

theorem solveNormalizedNativeKernel_sound (A : Matrix (Fin n) (Fin n) K) (u : Fin n)
    (x : Fin n → K) (hx : solveNormalizedNativeKernel A u = some x) :
    A.mulVec x = 0 ∧ x u = 1 := by
  let hn := Nat.zero_lt_of_lt u.isLt
  obtain ⟨out,hout⟩ := buildFirstPassKernel_total A hn
  unfold solveNormalizedNativeKernel at hx
  rw [hout,Option.bind_some] at hx
  cases hj : firstCertifiedTest (fun j => out.nativeColumn j u ≠ 0)
    (List.finRange (n-out.pivots)) with
  | none => rw [hj] at hx; contradiction
  | some j =>
    simp only [hj,Option.map_some,Option.some.injEq] at hx
    subst x
    have hu := (firstCertifiedTest_sound _ _ hj).2
    refine ⟨?_,?_⟩
    · rw [mulVec_smul,affineModular_native_mem A hn out hout j,smul_zero]
    · simp [Pi.smul_apply,hu]

theorem solveNormalizedNativeKernel_complete (A : Matrix (Fin n) (Fin n) K) (u : Fin n)
    (x : Fin n → K) (hx : A.mulVec x = 0) (hu : x u = 1) :
    ∃ y, solveNormalizedNativeKernel A u = some y := by
  let hn := Nat.zero_lt_of_lt u.isLt
  obtain ⟨out,hout⟩ := buildFirstPassKernel_total A hn
  obtain ⟨c,hc,_⟩ := (buildFirstPassKernel_native_exact A hn out hout x).mp hx
  have H : ∃ j, out.nativeColumn j u ≠ 0 := by
    by_contra! h
    have hzero : x u = 0 := by
      rw [hc,Finset.sum_apply]
      exact Finset.sum_eq_zero (fun j _ => by simp [Pi.smul_apply,h j])
    exact one_ne_zero (hu.symm.trans hzero)
  obtain ⟨j,hj⟩ := firstCertifiedTest_complete
    (fun j => out.nativeColumn j u ≠ 0) (List.finRange (n-out.pivots))
    (by obtain ⟨j,hj⟩ := H; exact ⟨j,List.mem_finRange j,hj⟩)
  refine ⟨(out.nativeColumn j u)⁻¹ • out.nativeColumn j,?_⟩
  unfold solveNormalizedNativeKernel
  rw [hout,Option.bind_some,hj]
  rfl

end NormalizedKernel

noncomputable section

variable {I J R S : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
variable (d : I → ℕ) (f : K[X])
variable (C : R → I → K[X]) (Q : R → J → K) (B : S → I → K) (b₀ : S → K)

abbrev BoundedNormVars (d : I → ℕ) (N : ℕ) := CoeffIndex (fun i => d i + 1) ⊕
  (CoeffIndex (fun _ : J => N) ⊕ Unit)
abbrev BoundedNormRow (N : ℕ) := (R × Fin N) ⊕ S
abbrev BoundedNormSize (d : I → ℕ) (N : ℕ) := Fintype.card (BoundedNormVars (J := J) d N) +
  Fintype.card (BoundedNormRow (R := R) (S := S) N)

variable [DecidableEq I] [DecidableEq J]

/-- Recover exactly the original polynomial multipliers. No
basis vectors from other columns enter this read-out. -/
def boundedNormT (x : BoundedNormVars (J := J) d f.natDegree → K) : I → K[X] :=
  multipliers (fun i => d i + 1) (fun a => x (.inl a))

def boundedNormY (x : BoundedNormVars (J := J) d f.natDegree → K) : J → K[X] :=
  multipliers (fun _ => f.natDegree) (fun a => x (.inr (.inl a)))

/-- The unreversed residual in the actual finite congruence. -/
def boundedNormResidual (t : I → K[X]) (y : J → K[X]) (r : R) : K[X] :=
  (∑ i, C r i * t i) - ∑ j, Polynomial.C (Q r j) * y j

/-- Literal coefficient of the selected homogenizer. -/
def boundedNormU : BoundedNormVars (J := J) d f.natDegree := .inr (.inr ())

private theorem boundedMultiplier_add {H : Type} [DecidableEq H] (w : H → ℕ)
    (x y : CoeffIndex w → K) :
    multipliers w (x+y) = multipliers w x + multipliers w y := by
  funext i
  simp only [multipliers,Pi.add_apply,map_add,Finset.sum_add_distrib]

private theorem boundedMultiplier_smul {H : Type} [DecidableEq H] (w : H → ℕ)
    (a : K) (x : CoeffIndex w → K) :
    multipliers w (a • x) = a • multipliers w x := by
  funext i
  simp only [multipliers,Pi.smul_apply,Finset.smul_sum,smul_monomial]

private theorem boundedMultiplier_coeff_zero {H : Type} [DecidableEq H] (w : H → ℕ)
    (x : CoeffIndex w → K) (i : H) (k : ℕ) (hk : w i ≤ k) :
    (multipliers w x i).coeff k = 0 := by
  unfold multipliers
  simp only [finsetSum_coeff,coeff_monomial]
  apply Finset.sum_eq_zero
  intro j _
  have hne : (j : ℕ) ≠ k := Nat.ne_of_lt (j.isLt.trans_le hk)
  simp [Ne.symm hne]

/-- Coefficient equations of the *specific* public bounded relation:
all coefficients below deg f of the monic remainder, and the affine
boundary on the top coefficients. -/
def boundedNormRows :
    (BoundedNormVars (J := J) d f.natDegree → K) →ₗ[K]
      (BoundedNormRow (R := R) (S := S) f.natDegree → K) where
  toFun x
    | .inl (r,k) => (boundedNormResidual C Q (boundedNormT d f x) (boundedNormY d f x) r %ₘ f).coeff k
    | .inr s =>
      (∑ i, B s i * x (.inl ⟨i,⟨d i,Nat.lt_succ_self _⟩⟩)) -
        b₀ s * x (boundedNormU (J := J) d f)
  map_add' x y := by
    funext row
    cases row with
    | inl a =>
      have hT : boundedNormT d f (x+y) = boundedNormT d f x + boundedNormT d f y :=
        boundedMultiplier_add _ _ _
      have hY : boundedNormY d f (x+y) = boundedNormY d f x + boundedNormY d f y :=
        boundedMultiplier_add _ _ _
      have hres : boundedNormResidual C Q (boundedNormT d f (x+y)) (boundedNormY d f (x+y)) a.1 =
          boundedNormResidual C Q (boundedNormT d f x) (boundedNormY d f x) a.1 +
          boundedNormResidual C Q (boundedNormT d f y) (boundedNormY d f y) a.1 := by
        simp only [hT,hY,boundedNormResidual,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        abel
      exact congrArg (fun p : K[X] => p.coeff a.2) (add_modByMonic _ _) |>.trans
        (coeff_add _ _ _) |> (congrArg (fun p : K[X] => (p %ₘ f).coeff a.2) hres).trans
    | inr s =>
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      abel
  map_smul' a x := by
    funext row
    cases row with
    | inl r =>
      have hT : boundedNormT d f (a • x) = a • boundedNormT d f x := boundedMultiplier_smul _ _ _
      have hY : boundedNormY d f (a • x) = a • boundedNormY d f x := boundedMultiplier_smul _ _ _
      have hres : boundedNormResidual C Q (boundedNormT d f (a • x)) (boundedNormY d f (a • x)) r.1 =
          a • boundedNormResidual C Q (boundedNormT d f x) (boundedNormY d f x) r.1 := by
        simp only [hT,hY,boundedNormResidual,Pi.smul_apply,mul_smul_comm,← Finset.smul_sum,smul_sub]
      change (boundedNormResidual C Q (boundedNormT d f (a • x)) (boundedNormY d f (a • x)) r.1 %ₘ f).coeff _ = _
      rw [hres,smul_modByMonic,AddMonoidAlgebra.coeff_smul_apply]
      rfl
    | inr s =>
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_left_comm _ a,← Finset.mul_sum,mul_sub]

/-- The finite and named boundary constraints, expressed on the
decoded polynomials, including their original individual widths. -/
def BoundedNormSpec (t : I → K[X]) (y : J → K[X]) : Prop :=
  (∀ i k, d i < k → (t i).coeff k = 0) ∧
  (∀ j k, f.natDegree ≤ k → (y j).coeff k = 0) ∧
  (∀ r, f ∣ boundedNormResidual C Q t y r) ∧
  ∀ s, (∑ i, B s i * (t i).coeff (d i)) = b₀ s

omit [Fintype R] [Fintype S] in
/-- Proof that zero in the finite padded box is precisely the
original polynomial divisibility (not a truncated approximation). -/
theorem boundedNormRows_iff (hf : f.Monic) (x : BoundedNormVars (J := J) d f.natDegree → K)
    (hu : x (boundedNormU (J := J) d f) = 1) :
    boundedNormRows d f C Q B b₀ x = 0 ↔
      BoundedNormSpec d f C Q B b₀ (boundedNormT d f x) (boundedNormY d f x) := by
  let t := boundedNormT d f x
  let y := boundedNormY d f x
  have ht : ∀ i k, d i < k → (t i).coeff k = 0 := fun i k hk =>
    boundedMultiplier_coeff_zero _ _ i k (Nat.succ_le_of_lt hk)
  have hy : ∀ j k, f.natDegree ≤ k → (y j).coeff k = 0 := fun j k hk =>
    boundedMultiplier_coeff_zero _ _ j k hk
  have htop (i : I) : (t i).coeff (d i) = x (.inl ⟨i,⟨d i,Nat.lt_succ_self _⟩⟩) :=
    coeff_multipliers _ _ i ⟨d i,Nat.lt_succ_self _⟩
  constructor
  · intro h
    refine ⟨ht,hy,?_,?_⟩
    · intro r
      apply (modByMonic_eq_zero_iff_dvd hf).mp
      ext k
      rw [coeff_zero]
      by_cases hk : k < f.natDegree
      · exact congrFun h (.inl (r,⟨k,hk⟩))
      · apply coeff_eq_zero_of_degree_lt
        exact (degree_modByMonic_lt _ hf).trans_le
          (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (Nat.le_of_not_gt hk)))
    · intro s
      have hh := congrFun h (.inr s)
      change (∑ i, B s i * _) - b₀ s * x (boundedNormU (J := J) d f) = 0 at hh
      rw [hu,mul_one,sub_eq_zero] at hh
      change (∑ i, B s i * (t i).coeff (d i)) = b₀ s
      simpa only [htop] using hh
  · rintro ⟨_,_,hdiv,hb⟩
    funext row
    cases row with
    | inl a =>
      change (boundedNormResidual C Q t y a.1 %ₘ f).coeff (a.2 : ℕ) = 0
      rw [(modByMonic_eq_zero_iff_dvd hf).mpr (hdiv a.1),coeff_zero]
    | inr s =>
      change (∑ i, B s i * _) - b₀ s * x (boundedNormU (J := J) d f) = 0
      have hb' : (∑ i, B s i * (t i).coeff (d i)) = b₀ s := hb s
      simpa only [htop,hu,mul_one,sub_eq_zero] using hb'

/-- Dense storage pads variables and equations with disjoint
zero blocks. The actual rows and coordinates keep their exact indices. -/
def boundedNormColIndex :
    BoundedNormVars (J := J) d f.natDegree ⊕ Fin (Fintype.card
      (BoundedNormRow (R := R) (S := S) f.natDegree)) ≃
        Fin (BoundedNormSize (J := J) (R := R) (S := S) d f.natDegree) :=
  (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans finSumFinEquiv

def boundedNormRowIndex :
    BoundedNormRow (R := R) (S := S) f.natDegree ⊕ Fin (Fintype.card
      (BoundedNormVars (J := J) d f.natDegree)) ≃
        Fin (BoundedNormSize (J := J) (R := R) (S := S) d f.natDegree) :=
  ((Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans finSumFinEquiv).trans finAddFlip

local notation "nSize" => BoundedNormSize (J := J) (R := R) (S := S) d f.natDegree
local notation "colIdx" => boundedNormColIndex (J := J) (R := R) (S := S) d f
local notation "rowIdx" => boundedNormRowIndex (J := J) (R := R) (S := S) d f
local notation "uIndex" => colIdx (Sum.inl (boundedNormU (J := J) d f))

def boundedNormUnpack (x : Fin nSize → K) (j : BoundedNormVars (J := J) d f.natDegree) : K :=
  x (colIdx (.inl j))

def packedBoundedNormRows : (Fin nSize → K) →ₗ[K] (Fin nSize → K) where
  toFun x i := match (rowIdx).symm i with
    | .inl r => boundedNormRows d f C Q B b₀ (boundedNormUnpack d f x) r
    | .inr _ => 0
  map_add' x y := by
    funext j
    have H : boundedNormUnpack (J := J) (R := R) (S := S) d f (x+y) =
        boundedNormUnpack d f x + boundedNormUnpack d f y := rfl
    change (match (rowIdx).symm j with
      | .inl r => boundedNormRows d f C Q B b₀ (boundedNormUnpack d f (x+y)) r
      | .inr _ => 0) = _
    cases hj : (rowIdx).symm j <;> simp [H,hj]
  map_smul' a x := by
    funext j
    have H : boundedNormUnpack (J := J) (R := R) (S := S) d f (a • x) =
        a • boundedNormUnpack d f x := rfl
    change (match (rowIdx).symm j with
      | .inl r => boundedNormRows d f C Q B b₀ (boundedNormUnpack d f (a • x)) r
      | .inr _ => 0) = _
    cases hj : (rowIdx).symm j <;> simp [H,hj]

def boundedNormMatrix : Matrix (Fin nSize) (Fin nSize) K :=
  (packedBoundedNormRows d f C Q B b₀).toMatrix'

theorem boundedNormMatrix_kernel (x : Fin nSize → K) :
    (boundedNormMatrix d f C Q B b₀).mulVec x = 0 ↔
      boundedNormRows d f C Q B b₀ (boundedNormUnpack d f x) = 0 := by
  rw [boundedNormMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    funext r
    have h := congrFun h (rowIdx (.inl r))
    simpa [packedBoundedNormRows] using h
  · intro h
    funext j
    change (match (rowIdx).symm j with
      | .inl r => boundedNormRows d f C Q B b₀ (boundedNormUnpack d f x) r
      | .inr _ => 0) = 0
    rw [h]
    cases (rowIdx).symm j <;> rfl

variable [DecidableEq K]

/-- Perform one native solve. Retain the original-coordinate
polynomials t,y from that very column after normalizing u=1. -/
def solveBoundedNormRelation : Option ((I → K[X]) × (J → K[X])) :=
  (solveNormalizedNativeKernel (boundedNormMatrix d f C Q B b₀) uIndex).map fun x =>
    let z := boundedNormUnpack d f x
    (boundedNormT d f z,boundedNormY d f z)

theorem solveBoundedNormRelation_sound (hf : f.Monic) (t : I → K[X]) (y : J → K[X])
    (h : solveBoundedNormRelation d f C Q B b₀ = some (t,y)) :
    BoundedNormSpec d f C Q B b₀ t y ∧
    ∃ x, solveNormalizedNativeKernel (boundedNormMatrix d f C Q B b₀) uIndex = some x ∧
      t = boundedNormT d f (boundedNormUnpack d f x) ∧
      y = boundedNormY d f (boundedNormUnpack d f x) := by
  unfold solveBoundedNormRelation at h
  cases hx : solveNormalizedNativeKernel (boundedNormMatrix d f C Q B b₀) uIndex with
  | none => rw [hx] at h; contradiction
  | some x =>
    rw [hx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hn,hu⟩ := solveNormalizedNativeKernel_sound _ _ _ hx
    exact ⟨(boundedNormRows_iff d f C Q B b₀ hf (boundedNormUnpack d f x) hu).mp
      ((boundedNormMatrix_kernel d f C Q B b₀ x).mp hn), x,rfl,rfl,rfl⟩

theorem solveBoundedNormRelation_complete (hf : f.Monic) (t : I → K[X]) (y : J → K[X])
    (h : BoundedNormSpec d f C Q B b₀ t y) :
    ∃ ty, solveBoundedNormRelation d f C Q B b₀ = some ty := by
  let z : BoundedNormVars (J := J) d f.natDegree → K
    | .inl a => (t a.1).coeff a.2
    | .inr (.inl a) => (y a.1).coeff a.2
    | .inr (.inr _) => 1
  let x (k : Fin nSize) : K := match (colIdx).symm k with
    | .inl j => z j
    | .inr _ => 0
  have he : boundedNormUnpack (R := R) (S := S) d f x = z := by
    funext j
    change (match (colIdx).symm (colIdx (.inl j)) with | .inl a => z a | .inr _ => 0) = z j
    rw [Equiv.symm_apply_apply]
  have hT : boundedNormT d f z = t :=
    multipliers_coeff_inverse _ _ (fun i k hk => h.1 i k (Nat.lt_of_succ_le hk))
  have hY : boundedNormY d f z = y := multipliers_coeff_inverse _ _ h.2.1
  have hu : x uIndex = 1 := congrFun he (boundedNormU (J := J) d f)
  have hz : boundedNormRows d f C Q B b₀ z = 0 := by
    apply (boundedNormRows_iff d f C Q B b₀ hf z rfl).mpr
    rwa [hT,hY]
  have hx : (boundedNormMatrix d f C Q B b₀).mulVec x = 0 :=
    (boundedNormMatrix_kernel d f C Q B b₀ x).mpr (by rw [he]; exact hz)
  obtain ⟨v,hv⟩ := solveNormalizedNativeKernel_complete _ _ _ hx hu
  unfold solveBoundedNormRelation
  rw [hv,Option.map_some]
  exact ⟨_,rfl⟩

/-- Only geometric consistency remains: none rules out every
bounded solution in the exact supplied coefficient frames. -/
theorem solveBoundedNormRelation_none_iff (hf : f.Monic) :
    solveBoundedNormRelation d f C Q B b₀ = none ↔
      ¬ ∃ (t : I → K[X]) (y : J → K[X]), BoundedNormSpec d f C Q B b₀ t y := by
  constructor
  · rintro hn ⟨t,y,h⟩
    obtain ⟨ty,hty⟩ := solveBoundedNormRelation_complete d f C Q B b₀ hf t y h
    rw [hn] at hty
    contradiction
  · intro h
    cases hr : solveBoundedNormRelation d f C Q B b₀ with
    | none => rfl
    | some ty =>
      exact (h ⟨ty.1,ty.2,(solveBoundedNormRelation_sound d f C Q B b₀ hf ty.1 ty.2
        (by simpa only [Prod.mk.eta] using hr)).1⟩).elim

section LeadingBoundary

variable {n : ℕ}

abbrev NormLeadingRow (n : ℕ) := (Fin n × Fin (n+1)) ⊕ Unit

/-- In the changed frame, impose exactly the nonfirst rows and
the single fixing entry (0,0). -/
def normLeadingObserve (s : NormLeadingRow n) :
    Matrix (Fin (n+1)) (Fin (n+1)) K →ₗ[K] K where
  toFun M := match s with
    | .inl (i,j) => M i.succ j
    | .inr _ => M 0 0
  map_add' _ _ := by cases s <;> rfl
  map_smul' _ _ := by cases s <;> rfl

def normLeadingTarget : NormLeadingRow n → K
  | .inl _ => 0
  | .inr _ => 1

/-- Generate the actual boundary rows from the supplied changed
leading frame, rather than take an unrelated affine matrix. -/
def normLeadingEntries
    (frame : (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K) :
    NormLeadingRow n → I → K :=
  fun s i => normLeadingObserve s (frame (Pi.single i 1))

omit [DecidableEq K] in
theorem normLeadingEntries_auth
    (frame : (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K)
    (v : I → K) (s : NormLeadingRow n) :
    (∑ i, normLeadingEntries frame s i * v i) = normLeadingObserve s (frame v) := by
  have H : v = ∑ i, v i • Pi.single i (1 : K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [H]
  simp only [map_sum,map_smul,normLeadingEntries,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

omit [DecidableEq K] in
/-- The literal observed boundary is a rank-one idempotent on
the first coordinate line. This statement is local to the supplied
changed frame, not a rank assertion about the unknown global section. -/
theorem normLeading_rankOne (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ s, normLeadingObserve s M = normLeadingTarget s) :
    M*M = M ∧ M.mulVec (Pi.single 0 (1 : K)) = Pi.single 0 1 ∧
      ∀ v, ∃ a : K, M.mulVec v = a • Pi.single 0 (1 : K) := by
  classical
  have hrow (i j : Fin (n+1)) (hi : i ≠ 0) : M i j = 0 := by
    revert hi
    refine Fin.cases (fun hi => (hi rfl).elim) (fun k _ => ?_) i
    exact h (.inl (k,j))
  have h00 : M 0 0 = 1 := h (.inr ())
  refine ⟨?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 0
    · subst i
      rw [Finset.sum_eq_single (0 : Fin (n+1))]
      · simp [h00]
      · intro k _ hk
        rw [hrow k j hk,mul_zero]
      · simp
    · rw [hrow i j hi]
      exact Finset.sum_eq_zero (fun k _ => by rw [hrow i k hi,zero_mul])
  · funext i
    simp only [Matrix.mulVec,dotProduct,Pi.single_apply]
    by_cases hi : i = 0
    · subst i
      simp [h00]
    · simp [hrow i 0 hi,hi]
  · intro v
    refine ⟨M.mulVec v 0,?_⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Matrix.mulVec,dotProduct,hrow i _ hi,hi]

/-- End-to-end boundary authentication for the returned column in
the actual supplied changed leading frame. -/
theorem solveBoundedNormRelation_leading
    (frame : (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hf : f.Monic) (t : I → K[X]) (y : J → K[X])
    (h : solveBoundedNormRelation d f C Q (normLeadingEntries frame) normLeadingTarget =
      some (t,y)) :
    let M := frame (fun i => (t i).coeff (d i))
    M*M = M ∧ M.mulVec (Pi.single 0 (1 : K)) = Pi.single 0 1 ∧
      ∀ v, ∃ a : K, M.mulVec v = a • Pi.single 0 (1 : K) := by
  apply normLeading_rankOne
  intro s
  rw [← normLeadingEntries_auth]
  exact (solveBoundedNormRelation_sound d f C Q (normLeadingEntries frame) normLeadingTarget
    hf t y h).1.2.2.2 s

end LeadingBoundary

end
end PrimeFieldFactorization.RiemannRoch
