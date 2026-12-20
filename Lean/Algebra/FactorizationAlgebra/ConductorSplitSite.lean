module

public import FactorizationAlgebra.QuadraticConductorBatch
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

namespace PrimeFieldFactorization.ConductorSplitSite
open Polynomial QuadraticConductorSymbol QuadraticConductorUnit QuadraticConductorBatch

/-- An orientation of a split unramified quadratic algebra, for the proof or
after acceptance only. Neither root is an input to the arithmetic probe. -/
structure Site (q T N : Nat) where
  left : ZMod q
  right : ZMod q
  distinct : left ≠ right
  trace_eq : left + right = T
  norm_eq : left * right = N

namespace Site
variable {q T N : Nat}

/-- The selected finishing step need only present one simple scalar root;
its other coordinate and the quadratic factorization are derived. -/
def ofSimpleRoot (u : ZMod q) (h : (poly q T N).IsRoot u)
    (hs : 2*u ≠ (T : ZMod q)) : Site q T N where
  left := u
  right := T-u
  distinct := fun he => hs (by linear_combination he)
  trace_eq := by abel
  norm_eq := by
    have hu : u^2 + (-(T : ZMod q)*u + N) = 0 := by
      simpa only [IsRoot, poly, eval_add, eval_pow, eval_X, eval_mul, eval_C] using h
    linear_combination -hu

theorem factor (s : Site q T N) :
    poly q T N = (X-C s.left)*(X-C s.right) := by
  unfold poly
  rw [← s.trace_eq, ← s.norm_eq, map_neg, map_add, map_mul]
  ring

noncomputable def atRoot (w : ZMod q) (h : (poly q T N).IsRoot w) :
    A q T N →+* ZMod q :=
  AdjoinRoot.lift (RingHom.id _) w (by simpa [Polynomial.IsRoot] using h)

noncomputable def atLeft (s : Site q T N) : A q T N →+* ZMod q :=
  atRoot s.left (by rw [s.factor]; simp [IsRoot])

noncomputable def atRight (s : Site q T N) : A q T N →+* ZMod q :=
  atRoot s.right (by rw [s.factor]; simp [IsRoot])

theorem eq_of_coordinates [Fact q.Prime] (s : Site q T N) {x y : A q T N}
    (hl : s.atLeft x = s.atLeft y) (hr : s.atRight x = s.atRight y) : x = y := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective y
  have hf : f.eval s.left = g.eval s.left := by
    simpa [atLeft, atRoot, AdjoinRoot.lift_mk] using hl
  have hg : f.eval s.right = g.eval s.right := by
    simpa [atRight, atRoot, AdjoinRoot.lift_mk] using hr
  apply AdjoinRoot.mk_eq_mk.mpr
  rw [s.factor]
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr s.distinct).isUnit).mul_dvd
    (dvd_iff_isRoot.mpr (by simp [IsRoot, hf]))
    (dvd_iff_isRoot.mpr (by simp [IsRoot, hg]))

theorem conjugate_coordinate (s : Site q T N) (x : A q T N) :
    s.atLeft (conj q T N x) = s.atRight x := by
  have he : s.atLeft.comp (conj q T N) = s.atRight := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · change s.atLeft (conj q T N (AdjoinRoot.root _)) = _
      rw [conj_root, map_sub, map_natCast, ← s.trace_eq]
      simp only [atLeft, atRight, atRoot, AdjoinRoot.lift_root]
      abel
  exact DFunLike.congr_fun he x

/-- A norm-one element and its powers have inverse coordinates; testing either
coordinate detects nonidentity. This uses the genuine quotient conjugation,
not a hypothesis identifying the batch flag with an oriented symbol. -/
theorem power_eq_one_iff [Fact q.Prime] (s : Site q T N) (β : A q T N) (e : Nat)
    (hβ : β * conj q T N β = 1) :
    β^e = 1 ↔ (s.atLeft β)^e = 1 := by
  constructor
  · intro h
    simpa using congrArg s.atLeft h
  · intro h
    have hm : s.atLeft β * s.atRight β = 1 := by
      simpa only [map_mul, map_one, s.conjugate_coordinate] using congrArg s.atLeft hβ
    have hr : (s.atRight β)^e = 1 := by
      have hh := congrArg (fun z : ZMod q => z^e) hm
      simpa [mul_pow, h] using hh
    exact s.eq_of_coordinates (by simpa using h) (by simpa using hr)

/-- The formula for the represented coefficient norm authenticates norm one
whenever the denominator is a unit. No inversion or root orientation is
needed to test equality of these two integer residues. -/
theorem norm_one_of_words [Fact q.Prime] (a b : IntPair) (β : A q T N)
    (hquot : specialize q T N (intImage T N a) = β * specialize q T N (intImage T N b))
    (hu : IsUnit (specialize q T N (intImage T N b)))
    (hw : normWord q T N (reducePair q a) = normWord q T N (reducePair q b)) :
    β * conj q T N β = 1 := by
  let f := conj q T N
  let B := specialize q T N (intImage T N b)
  have hc := (hu.mul (hu.map f)).mul_left_inj (b := β*f β) (c := 1)
  apply hc.mp
  rw [one_mul]
  calc
    (β*f β)*(B*f B) = (β*B)*f (β*B) := by rw [map_mul]; ring
    _ = _ := by
      change (β * specialize q T N (intImage T N b)) *
        f (β * specialize q T N (intImage T N b)) =
        specialize q T N (intImage T N b) * f (specialize q T N (intImage T N b))
      rw [← hquot, ← (reducePair_correct q T N (Fact.out : Nat.Prime q).pos a).2,
        ← (reducePair_correct q T N (Fact.out : Nat.Prime q).pos b).2]
      simp only [f, conjugate_product, hw]

/-- End-to-end bridge from an addressed batch record on the actual integral
numerator/denominator to the selected oriented residue field. Reversing the
orientation changes neither the arithmetic record nor its acceptance. -/
theorem accepted_record_iff (bound i r T N : Nat) [Fact (i+2).Prime]
    (s : Site (i+2) T N) (a b : IntPair) (hi : i < bound-1) (β : A (i+2) T N)
    (hquot : specialize (i+2) T N (intImage T N a) =
      β * specialize (i+2) T N (intImage T N b))
    (hw : normWord (i+2) T N (reducePair (i+2) a) =
      normWord (i+2) T N (reducePair (i+2) b)) :
    ((batchSymbols bound r T N a b)[i]?.map Prod.fst = some true) ↔
      (1 < i+2 ∧ 1 < r ∧ (i+2-1)%r = 0 ∧
        IsUnit (specialize (i+2) T N (intImage T N b))) ∧
        (s.atLeft β)^((i+2-1)/r) ≠ 1 := by
  rw [accepted_record_correct bound i r T N a b hi β hquot]
  exact and_congr_right (fun h => not_congr (s.power_eq_one_iff β _
    (norm_one_of_words a b β hquot h.2.2.2 hw)))

end Site
end PrimeFieldFactorization.ConductorSplitSite
