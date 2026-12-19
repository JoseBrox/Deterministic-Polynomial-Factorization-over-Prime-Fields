module
public import Mathlib.Data.ZMod.Basic
public import FactorizationAlgebra.CyclicCoverMarks
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

open scoped BigOperators

namespace PrimeFieldFactorization

section CyclicDivisor
variable {I U : Type*} {q : ℕ}

/-- After base change to the geometric field, index the actual fixed branch
points by I and the chosen complete free orbits by U × ZMod q. These are
coefficients of the actual divisor in the supplied orbit chart, not labels. -/
abbrev OrbitDivisor (I U : Type*) (q : ℕ) :=
  (I → ℤ) × (U → ZMod q → ℤ)

/-- For point motion j ↦ j+1, the coefficient at j is pulled from j-1. -/
def orbitDivisorShift (D : OrbitDivisor I U q) : OrbitDivisor I U q :=
  (D.1, fun u j => D.2 u (j - 1))

/-- The pullback has ramification index q at branch points and index one
on each point of every complete free orbit. -/
def orbitDivisorPullback (b : I → ℤ) (c : U → ℤ) : OrbitDivisor I U q :=
  (fun i => (q : ℤ) * b i, fun u _ => c u)

def orbitDivisorBranch (a : I → ℤ) : OrbitDivisor I U q :=
  (a, fun _ _ => 0)

def orbitDivisorDifference (D B W : OrbitDivisor I U q) : OrbitDivisor I U q :=
  D - B - W

theorem orbitDivisorDifference_invariant
    (D B W H : OrbitDivisor I U q)
    (hdiv : H = D - orbitDivisorShift D - (W - orbitDivisorShift W))
    (hHilbert : H = B - orbitDivisorShift B) :
    orbitDivisorShift (orbitDivisorDifference D B W) = orbitDivisorDifference D B W := by
  apply Prod.ext
  · rfl
  · funext u j
    have hh := congrArg (fun z : OrbitDivisor I U q => z.2 u j) (hdiv.symm.trans hHilbert)
    change D.2 u j - D.2 u (j-1) - (W.2 u j - W.2 u (j-1)) =
      B.2 u j - B.2 u (j-1) at hh
    change D.2 u (j-1) - B.2 u (j-1) - W.2 u (j-1) =
      D.2 u j - B.2 u j - W.2 u j
    omega

theorem orbitDivisor_free_coeff_constant [NeZero q]
    (E : OrbitDivisor I U q) (hfix : orbitDivisorShift E = E) (u : U) (j : ZMod q) :
    E.2 u j = E.2 u 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective j
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (fun z : OrbitDivisor I U q => z.2 u ((n : ZMod q) + 1)) hfix
    change E.2 u ((n : ZMod q) + 1 - 1) = E.2 u ((n : ZMod q) + 1) at h
    rw [add_sub_cancel_right] at h
    rw [Nat.cast_succ, ← h, ih]

/-- Canonical integral pullback decomposition: divide a signed branch
coefficient by q with Euclidean remainder, and take one value per free
orbit. No inverse of q in the divisor coefficient ring is used. -/
theorem invariant_orbitDivisor_integral_pullback [NeZero q]
    (E : OrbitDivisor I U q) (hfix : orbitDivisorShift E = E) :
    E = orbitDivisorBranch (fun i => E.1 i % (q : ℤ)) +
      orbitDivisorPullback (fun i => E.1 i / (q : ℤ)) (fun u => E.2 u 0) := by
  apply Prod.ext
  · funext i
    exact (Int.emod_add_mul_ediv _ _).symm
  · funext u j
    exact (orbitDivisor_free_coeff_constant E hfix u j).trans (zero_add _).symm

/-- The remainder, including for negative original valuations, is canonical.
Thus extra multiples of q can move only inside the base pullback. -/
theorem orbitDivisor_pullback_coefficients_unique [NeZero q]
    (E : OrbitDivisor I U q) (a b : I → ℤ) (c : U → ℤ)
    (h : E = orbitDivisorBranch a + orbitDivisorPullback b c)
    (hrange : ∀ i, 0 ≤ a i ∧ a i < (q : ℤ)) :
    a = (fun i => E.1 i % (q : ℤ)) ∧ b = (fun i => E.1 i / (q : ℤ)) ∧
      c = fun u => E.2 u 0 := by
  have he (i : I) : E.1 i = a i + (q : ℤ) * b i := congrArg (fun z => z.1 i) h
  have ha (i : I) : E.1 i % (q : ℤ) = a i := by
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hrange i).1 (hrange i).2]
  have hb (i : I) : E.1 i / (q : ℤ) = b i := by
    have he' := Int.emod_add_mul_ediv (E.1 i) q
    rw [ha] at he'
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne q)) (add_left_cancel (he'.trans (he i)))
  refine ⟨funext (fun i => (ha i).symm),funext (fun i => (hb i).symm),funext fun u => ?_⟩
  have hz : E.2 u 0 = 0 + c u := congrArg (fun z => z.2 u 0) h
  simpa only [zero_add] using hz.symm

end CyclicDivisor

section Residue
variable {F : Type*} [Field F] {q : ℕ}

/-- Exact reduced integer branch valuation from the local phase convention.
The geometric caller must prove that the *same* h/γ is b/σb, and that
the latter residue is ζ^(-ord b), with σ(Y)=ζY. This lemma verifies the
sign and reduction once that actual local equality is supplied. -/
theorem s2_phase_recovers_integral_residue (ζ : F) (hz : IsPrimitiveRoot ζ q)
    (hζ0 : ζ ≠ 0) (ordD ordB : ℤ) (phase : ℕ)
    (hphase : ζ ^ phase = ζ ^ (-ordB)) :
    (↑((ordD - ordB) % (q : ℤ)) : ZMod q) = (ordD : ZMod q) + (phase : ZMod q) := by
  have he : ζ ^ ((phase : ℤ) + ordB) = 1 := by
    rw [zpow_add₀ hζ0, zpow_natCast, hphase, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hζ0)]
  have he' : ((phase : ℤ) + ordB : ZMod q) = 0 := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((phase : ℤ) + ordB) q).mpr ((hz.zpow_eq_one_iff_dvd _).mp he)
  have heq : (((ordD - ordB) % (q : ℤ)) : ZMod q) = (ordD - ordB : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    exact ⟨(ordD - ordB) / q, by
      have hh := Int.emod_add_mul_ediv (ordD - ordB) q
      omega⟩
  rw [heq, Int.cast_sub]
  have hsum : (phase : ZMod q) + (ordB : ZMod q) = 0 := by exact_mod_cast he'
  exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, hsum, add_zero])

end Residue


section Degree
open scoped BigOperators
variable {I U : Type*} [Fintype I] [Fintype U] {q : ℕ} [NeZero q]

def orbitDivisorDegree (D : OrbitDivisor I U q) : ℤ :=
  (∑ i, D.1 i) + ∑ u, ∑ j : ZMod q, D.2 u j

theorem orbitDivisor_pullback_degree (a b : I → ℤ) (c : U → ℤ) :
    orbitDivisorDegree (orbitDivisorBranch a + orbitDivisorPullback (q := q) b c) =
      (∑ i, a i) + (q : ℤ) * ((∑ i, b i) + ∑ u, c u) := by
  classical
  have hc (u : U) : (∑ _ : ZMod q, c u) = (q : ℤ) * c u := by
    simp [ZMod.card]
  change ((∑ i, (a i + (q : ℤ) * b i)) + ∑ u, ∑ _ : ZMod q, (0 + c u)) = _
  simp only [zero_add, Finset.sum_add_distrib, hc, ← Finset.mul_sum, mul_add, add_assoc]

theorem orbitDivisor_difference_degree (D B W : OrbitDivisor I U q) :
    orbitDivisorDegree (orbitDivisorDifference D B W) =
      orbitDivisorDegree D - orbitDivisorDegree B - orbitDivisorDegree W := by
  unfold orbitDivisorDegree orbitDivisorDifference
  change ((∑ i, (D.1 i - B.1 i - W.1 i)) + ∑ u, ∑ j, (D.2 u j - B.2 u j - W.2 u j)) = _
  simp only [Finset.sum_sub_distrib]
  omega

variable {F : Type*} [Field F]

/-- End of the finite-divisor calculation for Lemma labels111. No collection
of independent scalar roots is allowed: hAt shares a single γ. H and B
must be the divisor arrays of the actual correcting function and its
Hilbert-90 witness; the two exact divisor identities are explicit. -/
theorem s2_orbit_pullback_of_common_correction
    (D B W H : OrbitDivisor I U q)
    (hdiv : H = D - orbitDivisorShift D - (W - orbitDivisorShift W))
    (hHilbert : H = B - orbitDivisorShift B)
    (hW : ∀ i, W.1 i = 0)
    (hDegD : orbitDivisorDegree D = 0) (hDegB : orbitDivisorDegree B = 0)
    (ζ γ : F) (hz : IsPrimitiveRoot ζ q) (hζ0 : ζ ≠ 0)
    (hAt : I → F) (phase : I → ℕ)
    (hphase : ∀ i, hAt i / γ = ζ ^ phase i)
    (hlocal : ∀ i, hAt i / γ = ζ ^ (-B.1 i)) :
    let a : I → ℤ := fun i => (((D.1 i : ZMod q) + (phase i : ZMod q)).val : ℤ)
    let E := orbitDivisorDifference D B W
    let b : I → ℤ := fun i => E.1 i / (q : ℤ)
    let c : U → ℤ := fun u => E.2 u 0
    E = orbitDivisorBranch a + orbitDivisorPullback b c ∧
      (∑ i, a i) + orbitDivisorDegree W + (q : ℤ) * ((∑ i, b i) + ∑ u, c u) = 0 := by
  dsimp only
  let E := orbitDivisorDifference D B W
  have hi := orbitDivisorDifference_invariant D B W H hdiv hHilbert
  have hh := invariant_orbitDivisor_integral_pullback E hi
  have hres (i : I) :
      (((D.1 i : ZMod q) + (phase i : ZMod q)).val : ℤ) = E.1 i % (q : ℤ) := by
    have hc : E.1 i = D.1 i - B.1 i := by
      change D.1 i - B.1 i - W.1 i = _
      rw [hW, sub_zero]
    rw [hc, ← s2_phase_recovers_integral_residue ζ hz hζ0 (D.1 i) (B.1 i) (phase i)
      ((hphase i).symm.trans (hlocal i)), ZMod.val_intCast, Int.emod_emod]
  change E = orbitDivisorBranch _ + orbitDivisorPullback _ _ ∧ _
  simp only [hres]
  refine ⟨hh, ?_⟩
  have hr := congrArg orbitDivisorDegree hh
  rw [orbitDivisor_pullback_degree] at hr
  have he : orbitDivisorDegree E = -orbitDivisorDegree W := by
    change orbitDivisorDegree (orbitDivisorDifference D B W) = _
    rw [orbitDivisor_difference_degree, hDegD, hDegB, sub_zero, zero_sub]
  change (∑ i, E.1 i % (q : ℤ)) + orbitDivisorDegree W +
    (q : ℤ) * ((∑ i, E.1 i / (q : ℤ)) + ∑ u, E.2 u 0) = 0
  rw [he] at hr
  omega

end Degree


section ActualFiber
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks
variable {K : Type*} [Field K] {q : ℕ} [NeZero q]

/-- At a nonzero affine fibre, after choosing one geometric point y₀,
the actual q points are its primitive-root rotations. The inverse power
orientation is point motion corresponding to σ(Y)=ζY on functions. -/
noncomputable def cyclicNonzeroFiberCoordinates (F : K[X]) (x y₀ ζ : K)
    (hy : y₀ ^ q = F.eval x) (hx : F.eval x ≠ 0) (hζ : IsPrimitiveRoot ζ q) :
    Fin q ≃ { y : K // y ^ q = F.eval x } := by
  let f (i : Fin q) : { y : K // y ^ q = F.eval x } :=
    ⟨ζ⁻¹ ^ i.val * y₀, by rw [mul_pow, pow_right_comm, hζ.inv.pow_eq_one, one_pow, one_mul, hy]⟩
  have hn : y₀ ≠ 0 := fun h => hx (by rw [← hy, h, zero_pow (NeZero.ne q)])
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    apply hζ.inv.pow_inj i.isLt j.isLt
    exact mul_right_cancel₀ hn (congrArg Subtype.val hij)
  · intro y
    have hh : (y.val / y₀) ^ q = 1 := by rw [div_pow, y.property, hy, div_self hx]
    obtain ⟨i, hi, he⟩ := hζ.inv.eq_pow_of_pow_eq_one hh
    refine ⟨⟨i,hi⟩, Subtype.ext ?_⟩
    change ζ⁻¹ ^ i * y₀ = y.val
    rw [he, div_mul_cancel₀ _ hn]

/-- Actual Weyl affine mark chart; no new coordinate evaluator is substituted. -/
noncomputable def cyclicNonzeroAffineMarkCoordinates (F : K[X]) (x y₀ ζ : K)
    (hy : y₀ ^ q = F.eval x) (hx : F.eval x ≠ 0) (hζ : IsPrimitiveRoot ζ q) :
    Fin q ≃ { f : Chart F q →ₐ[K] K // f (xCoord F q) = x } :=
  (cyclicNonzeroFiberCoordinates F x y₀ ζ hy hx hζ).trans (fiberEquiv F q x).symm

/-- On the marked infinity chart the initial point is U=1, with no supplied
root search. This only describes the points of the chart, not its gluing
onto the smooth projective curve or the Picard class of an infinity divisor. -/
noncomputable def cyclicInfinityMarkCoordinates (F : K[X]) (hm : F.Monic)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) :
    Fin q ≃ { f : Chart F.reverse q →ₐ[K] K // f (xCoord F.reverse q) = 0 } := by
  have hh : F.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hm]
  exact cyclicNonzeroAffineMarkCoordinates F.reverse 0 1 ζ (by rw [hh, one_pow])
    (by rw [hh]; exact one_ne_zero) hζ

end ActualFiber

section SignedControl

private instance : NeZero (3 : ℕ) := ⟨by decide⟩

example : ∀ F₃ : ZMod 3,
    let E : OrbitDivisor Unit Unit 3 := (fun _ => -1, fun _ _ => -2)
    let a : Unit → ℤ := fun _ => 2
    let b : Unit → ℤ := fun _ => -1
    let c : Unit → ℤ := fun _ => -2
    orbitDivisorShift E = E ∧
      E = orbitDivisorBranch a + orbitDivisorPullback b c ∧
      E.2 () F₃ = E.2 () 0 := by
  intro j
  refine ⟨rfl, ?_, rfl⟩
  apply Prod.ext
  · funext i
    change (-1 : ℤ) = 2 + 3 * (-1)
    decide
  · funext u k
    change (-2 : ℤ) = 0 + (-2)
    decide

end SignedControl

end PrimeFieldFactorization
