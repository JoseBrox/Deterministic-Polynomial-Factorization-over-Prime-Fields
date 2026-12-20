module

public import FactorizationAlgebra.BoundedNormRelation
public import FactorizationAlgebra.RetainedPostNormLift
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Trace.Basic

/-! Literal N4 read-back from a represented cyclic power. The
existential splitting unit is only a verifier witness and never an
input to the extraction. The matched-order construction and the
global characteristic-polynomial authentication are separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial LinearMap
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section PowerLine

variable {k M : Type} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- Independently prove the rank-one condition needed for extraction:
the power of the actual endomorphism with the indicated characteristic
polynomial is the identity on its one-dimensional image. -/
theorem n4Power_imageLine (n : ℕ) (b : Module.End k M)
    (hc : b.charpoly = X^n * (X-1)) :
    ∃ s : M, s ≠ 0 ∧ (b^(n+1)) s = s ∧
      ∀ x : M, ∃ a : k, (b^(n+1)) x = a • s := by
  have H := LinearMap.aeval_self_charpoly b
  simp only [hc,map_mul,map_pow,aeval_X,map_sub,map_one] at H
  have hp : b^(n+1) = b^n := by
    rw [pow_succ]
    exact sub_eq_zero.mp (by simpa only [mul_sub,mul_one] using H)
  have heig : b.HasEigenvalue 1 := (Module.End.hasEigenvalue_iff_isRoot_charpoly b 1).2 (by
    simp [hc,Polynomial.IsRoot])
  obtain ⟨s,hs⟩ := heig.exists_hasEigenvector
  have hs0 : s ≠ 0 := hs.2
  have hs1 : b s = s := by simpa using hs.apply_eq_smul
  have hfix (m : ℕ) : (b^m) s = s := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,hs1]
  have hmem (x : M) : (b^(n+1)) x ∈ b.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff,one_smul,hp]
    change (b*b^n) x = (b^n) x
    rw [← pow_succ',hp]
  let Z := b.eigenspace 1
  let sz : Z := ⟨s,hs.1⟩
  have hsz : sz ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
  let : Nontrivial Z := nontrivial_of_ne _ _ hsz
  have hm : b.charpoly.rootMultiplicity 1 = 1 := by
    have H₀ : (X^n : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hm₀ : (X^n : k[X]).rootMultiplicity 1 = 0 := rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
    rw [hc,show (1 : k[X]) = C (1:k) by simp,← pow_one (X-C (1:k)),
      rootMultiplicity_mul_X_sub_C_pow H₀,hm₀,zero_add]
  have hdim : Module.finrank k Z = 1 := le_antisymm
    ((LinearMap.finrank_eigenspace_le b 1).trans_eq hm) Module.finrank_pos
  refine ⟨s,hs0,hfix _,?_⟩
  intro x
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' sz hsz).mp hdim ⟨_,hmem x⟩
  exact ⟨a,congrArg Subtype.val ha.symm⟩

end PowerLine

section Cyclic

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable [FiniteDimensional k L] [IsGalois k L] {n : ℕ}
variable (σ : L ≃ₐ[k] L)

/-- In an existential split model, (aσ)^j = twist(j) σ^j. -/
def n4Twist (a : L) (j : ℕ) : L := ∏ i ∈ Finset.range j, (σ^i) a

omit [FiniteDimensional k L] [IsGalois k L] in
theorem n4Twist_succ (a : L) (j : ℕ) : n4Twist σ a (j+1) = a * σ (n4Twist σ a j) := by
  unfold n4Twist
  rw [Finset.prod_range_succ',pow_zero,AlgEquiv.one_apply,map_prod,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ',AlgEquiv.mul_apply]

omit [FiniteDimensional k L] [IsGalois k L] in
theorem n4Twist_ne_zero (a : Lˣ) (j : ℕ) : n4Twist σ (a : L) j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => (_root_.map_ne_zero _).mpr a.ne_zero)

/-- Semantic representation of the cyclic coefficient vector. This
map is verifier-only; its split unit a is unavailable to the algorithm. -/
def n4SplitAct (a : L) (c : Fin (n+1) → L) : Module.End k L :=
  ∑ j : Fin (n+1), (c j * n4Twist σ a j.val) • (σ^j.val).toLinearMap

omit [FiniteDimensional k L] [IsGalois k L] in
theorem n4SplitAct_apply (a : L) (c : Fin (n+1) → L) (x : L) :
    n4SplitAct σ a c x = ∑ j : Fin (n+1), (c j * n4Twist σ a j.val) * (σ^j.val) x := by
  simp [n4SplitAct,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

/-- N4 at j=0: a bounded fixed-coordinate read, not a search for a
norm preimage. This definition never receives a splitting unit. -/
def n4WrapRead (G : k) (c : Fin (n+1) → L) : L :=
  algebraMap k L G * σ (c (Fin.last n)) / c 0

omit [IsGalois k L] in
private theorem n4Powers_bijective (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) :
    Function.Bijective (fun j : Fin (n+1) => σ^j.val) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa [ho] using i.isLt
    · simpa [ho] using j.isLt
  · rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]

private theorem n4Twist_whole (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) :
    n4Twist σ a (n+1) = algebraMap k L (Algebra.norm k a) := by
  classical
  let e := Equiv.ofBijective _ (n4Powers_bijective σ ho hc)
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i ∈ Finset.range (n+1), (σ^i) a) = _
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

private theorem n4Trace_cyclic (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (s t x : L) :
    s * algebraMap k L (Algebra.trace k L (t*x)) =
      ∑ j : Fin (n+1), (s * (σ^j.val) t) * (σ^j.val) x := by
  classical
  rw [trace_eq_sum_automorphisms]
  let e := Equiv.ofBijective _ (n4Powers_bijective σ ho hc)
  rw [← Fintype.sum_equiv e (fun j => (σ^j.val) (t*x)) (fun τ => τ (t*x)) (fun _ => rfl)]
  simp only [Finset.mul_sum,map_mul,mul_assoc]

private theorem n4Trace_coeff (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a s t : L) (c : Fin (n+1) → L)
    (htrace : ∀ x, n4SplitAct σ a c x = s * algebraMap k L (Algebra.trace k L (t*x))) :
    ∀ j, c j * n4Twist σ a j.val = s * (σ^j.val) t := by
  classical
  let v (j : Fin (n+1)) : Module.End k L := (σ^j.val).toLinearMap
  have hlin : LinearIndependent L v :=
    (linearIndependent_algHom_toLinearMap k L L).comp
      (fun j : Fin (n+1) => (σ^j.val).toAlgHom)
      (AlgEquiv.coe_toAlgHom_injective.comp (n4Powers_bijective σ ho hc).1)
  have hsum : (∑ j, (c j * n4Twist σ a j.val) • v j) =
      (∑ j, (s * (σ^j.val) t) • v j) := by
    ext x
    change n4SplitAct σ a c x = _
    rw [htrace,n4Trace_cyclic σ ho hc]
    simp [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,v]
  have H := hlin.fintypeLinearCombination_injective
    (show (Fintype.linearCombination L v (fun j => c j * n4Twist σ a j.val)) =
      Fintype.linearCombination L v (fun j => s * (σ^j.val) t) from hsum)
  exact congrFun H


/-- The same returned wrap word may be read against any genuine
trace section and retraction of its actual rank-one action.
Scaling the proof-side generator does not change this read-back. -/
theorem n4WrapRead_trace_ratio (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (G : k) (a s t : Lˣ)
    (ha : Algebra.norm k (a : L) = G) (c : Fin (n+1) → L)
    (htrace : ∀ x, n4SplitAct σ (a : L) c x =
      (s : L) * algebraMap k L (Algebra.trace k L ((t : L)*x))) :
    n4WrapRead σ G c = (a : L) * σ (s : L) / (s : L) := by
  have H := n4Trace_coeff σ ho hc (a : L) (s : L) (t : L) c htrace
  have h0 : c 0 = (s : L)*t := by simpa [n4Twist] using H 0
  have hq : σ^(n+1) = 1 := by simpa only [ho] using pow_orderOf_eq_one σ
  have hw : algebraMap k L G = (a : L) * σ (n4Twist σ (a : L) n) := by
    rw [← ha,← n4Twist_whole σ ho hc,n4Twist_succ]
  have he := congrArg σ (H (Fin.last n))
  change σ (c (Fin.last n) * n4Twist σ (a : L) n) = σ ((s : L)*(σ^n) (t : L)) at he
  rw [map_mul,map_mul,← AlgEquiv.mul_apply,← pow_succ',hq,AlgEquiv.one_apply] at he
  unfold n4WrapRead
  rw [hw,h0]
  rw [show (a : L) * σ (n4Twist σ (a : L) n) * σ (c (Fin.last n)) =
      (a : L) * (σ (c (Fin.last n)) * σ (n4Twist σ (a : L) n)) by ring,he]
  rw [← mul_assoc,mul_div_mul_right _ _ t.ne_zero]

/-- N4 denominators, exact wrap ratio and the norm identity. No
coefficient nonvanishing is assumed: trace-duality on the actual
rank-one line and independence of the deck powers give it. -/
theorem n4WrapRead_of_power (ho : orderOf σ = n+1) (hc : Nat.card (L ≃ₐ[k] L) = n+1)
    (G : k) (b : Module.End k L) (c : Fin (n+1) → L)
    (hpoly : b.charpoly = X^n * (X-1))
    (hsplit : ∃ a : Lˣ, Algebra.norm k (a : L) = G ∧ n4SplitAct σ (a : L) c = b^(n+1)) :
    (∀ j, c j ≠ 0) ∧ n4WrapRead σ G c ≠ 0 ∧ Algebra.norm k (n4WrapRead σ G c) = G := by
  classical
  obtain ⟨a,ha,haPow⟩ := hsplit
  obtain ⟨s,hs,hsfix,hline⟩ := n4Power_imageLine n b hpoly
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hs
  let ell : Module.Dual k L := φ.comp (b^(n+1))
  let traceDual := (Algebra.traceForm k L).toDual (traceForm_nondegenerate k L)
  let t := traceDual.symm ell
  have htEq (x : L) : Algebra.trace k L (t*x) = ell x :=
    (LinearMap.BilinForm.toDual_def _).symm.trans (DFunLike.congr_fun (traceDual.apply_symm_apply ell) x)
  have ht : t ≠ 0 := by
    intro ht
    have H := htEq s
    change Algebra.trace k L (t*s) = φ ((b^(n+1)) s) at H
    rw [ht,zero_mul,map_zero,hsfix,hφ] at H
    exact zero_ne_one H
  have hl (x : L) : n4SplitAct σ (a : L) c x =
      s * algebraMap k L (Algebra.trace k L (t*x)) := by
    obtain ⟨u,hu⟩ := hline x
    have hu' : ell x = u := by
      change φ ((b^(n+1)) x) = u
      rw [hu,map_smul,hφ,smul_eq_mul,mul_one]
    rw [haPow,hu,htEq,hu',Algebra.smul_def,mul_comm]
  have hct := n4Trace_coeff σ ho hc (a : L) s t c hl
  have hnz (j : Fin (n+1)) : c j ≠ 0 := by
    intro H
    have hh := hct j
    rw [H,zero_mul] at hh
    exact mul_ne_zero hs ((_root_.map_ne_zero _).mpr ht) hh.symm
  have h0 : c 0 = s*t := by simpa [n4Twist] using hct 0
  have hq : σ^(n+1) = 1 := by simpa only [ho] using pow_orderOf_eq_one σ
  have hw : algebraMap k L G = (a : L) * σ (n4Twist σ (a : L) n) := by
    rw [← ha,← n4Twist_whole σ ho hc,n4Twist_succ]
  have he := congrArg σ (hct (Fin.last n))
  change σ (c (Fin.last n) * n4Twist σ (a : L) n) = σ (s*(σ^n) t) at he
  rw [map_mul,map_mul,← AlgEquiv.mul_apply,← pow_succ',hq,AlgEquiv.one_apply] at he
  have hratio : n4WrapRead σ G c = (a : L) * σ s / s := by
    unfold n4WrapRead
    rw [hw,h0]
    rw [show (a : L) * σ (n4Twist σ (a : L) n) * σ (c (Fin.last n)) =
      (a : L) * (σ (c (Fin.last n)) * σ (n4Twist σ (a : L) n)) by ring,he]
    rw [← mul_assoc,mul_div_mul_right _ _ ht]
  refine ⟨hnz,?_,?_⟩
  · rw [hratio]
    exact div_ne_zero (mul_ne_zero a.ne_zero ((_root_.map_ne_zero _).mpr hs)) hs
  · rw [hratio,div_eq_mul_inv,map_mul,map_mul,Algebra.norm_eq_of_algEquiv,Algebra.norm_inv,
      mul_assoc,mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr hs),mul_one,ha]

end Cyclic

section DirectCaller

open FactorizationAlgebra.CyclicCoverMarks
open scoped Matrix Classical

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n infdeg : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L∞" => CoverFunctionField F (n+1)
local notation "B∞" => RatFunc K

omit [DecidableEq K] in
/-- Characteristic polynomial of the literal matrix read in the
changed infinity frame, deduced from its first-line boundary rows. -/
theorem n4Boundary_charpoly (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ s, normLeadingObserve s M = normLeadingTarget s) :
    M.charpoly = X^n*(X-1) := by
  classical
  have hrow (i j : Fin (n+1)) (hi : i ≠ 0) : M i j = 0 := by
    revert hi
    refine Fin.cases (fun hi => (hi rfl).elim) (fun k _ => ?_) i
    exact h (.inl (k,j))
  have h00 : M 0 0 = 1 := h (.inr ())
  have hM : M = Matrix.vecMulVec (Pi.single 0 (1:K)) (fun j => M 0 j) := by
    ext i j
    by_cases hi : i = 0
    · subst i
      simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply,hi,hrow i j hi]
  have hdot : (Pi.single 0 (1:K)) ⬝ᵥ (fun j => M 0 j) = 1 := by
    simp [dotProduct,Pi.single_apply,h00]
  rw [hM,Matrix.charpoly_vecMulVec]
  rw [hdot,Fintype.card_fin,Nat.add_sub_cancel,one_smul,pow_succ,mul_sub,mul_one]

variable (D : SplitKummerInfinityData F (n+1) infdeg)
local notation "deck" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

omit [DecidableEq K] in
include D in
theorem n4Cover_card : Nat.card (L∞ ≃ₐ[B∞] L∞) = n+1 :=
  (IsGalois.card_aut_eq_finrank B∞ L∞).trans
    (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out _ (splitInfinity_primitive D)).2

omit [DecidableEq K] in
theorem n4Cover_order : orderOf deck = n+1 :=
  (orderOf_eq_card_of_forall_mem_zpowers
    (coverKummer_selected_generator F Fact.out D.zeta (splitInfinity_primitive D))).trans
      (n4Cover_card D)

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J]
variable (d : I → ℕ) (C : R → I → K[X]) (Q : R → J → K)
variable (frame : (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K)

/-- Given the represented cyclic-power reconstruction port, retain
only the N4 unit from the very bounded solver output. Neither the
verifier's existential splitting unit nor an independent h is read. -/
def solveBoundedNormN4 (normTarget : RatFunc K) (reconstruct : (I → K[X]) → (Fin (n+1) → L∞)) : Option L∞ˣ :=
  (solveBoundedNormRelation d F C Q (normLeadingEntries frame) normLeadingTarget).bind fun ty =>
    let w := n4WrapRead deck normTarget (reconstruct ty.1)
    if hw : w ≠ 0 then some (Units.mk0 w hw) else none

/-- If the supplied global reconstruction of the returned column
matches its leading characteristic polynomial, and its cyclic list
represents the one global power, the actual N4 caller succeeds. These
are separate globalization inputs, not an assumed adapted root. -/
theorem solveBoundedNormN4_of_returned (normTarget : RatFunc K) (hf : F.Monic)
    (reconstruct : (I → K[X]) → (Fin (n+1) → L∞)) (t : I → K[X]) (y : J → K[X])
    (hrow : solveBoundedNormRelation d F C Q (normLeadingEntries frame) normLeadingTarget = some (t,y))
    (b : Module.End B∞ L∞)
    (hchar : b.charpoly = ((frame (fun i => (t i).coeff (d i))).charpoly).map coverConstant)
    (hsplit : ∃ a : L∞ˣ, Algebra.norm B∞ (a : L∞) = normTarget ∧
      n4SplitAct deck (a : L∞) (reconstruct t) = b^(n+1)) :
    ∃ h : L∞ˣ, solveBoundedNormN4 D d C Q frame normTarget reconstruct = some h ∧
      (h : L∞) = n4WrapRead deck normTarget (reconstruct t) ∧ Algebra.norm B∞ (h : L∞) = normTarget := by
  have hl (s : NormLeadingRow n) :
      normLeadingObserve s (frame (fun i => (t i).coeff (d i))) = normLeadingTarget s := by
    rw [← normLeadingEntries_auth]
    exact (solveBoundedNormRelation_sound d F C Q (normLeadingEntries frame) normLeadingTarget
      hf t y hrow).1.2.2.2 s
  simp only [n4Boundary_charpoly _ hl,Polynomial.map_mul,Polynomial.map_pow,map_X,
    Polynomial.map_sub,Polynomial.map_one] at hchar
  obtain ⟨_,hnz,hn⟩ :=
    n4WrapRead_of_power deck (n4Cover_order D) (n4Cover_card D) normTarget b (reconstruct t) hchar hsplit
  refine ⟨Units.mk0 _ hnz,?_,rfl,hn⟩
  unfold solveBoundedNormN4
  rw [hrow,Option.bind_some,dite_eq_left hnz]

end DirectCaller

end
end PrimeFieldFactorization.RiemannRoch
