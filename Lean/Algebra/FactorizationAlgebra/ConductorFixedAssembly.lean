module

public import FactorizationAlgebra.ConductorSplitSite

@[expose] public section

namespace PrimeFieldFactorization.ConductorFixedAssembly

open Polynomial QuadraticConductorSymbol QuadraticConductorUnit QuadraticConductorBatch

/-- A fixed list of integral generator coordinates and signed exponents,
produced before examining candidate primes. -/
abbrev Fixed := List (IntPair × Int)

def conjugateWord (T : Nat) (a : IntPair) : IntPair :=
  (a.1 + (T : Int) * a.2, -a.2)

/-- A negative exponent is handled without inversion: exchange numerator
and denominator before raising both to the absolute exponent. -/
def factorWords (T : Nat) (a : IntPair × Int) : IntPair × IntPair :=
  if a.2 < 0 then (conjugateWord T a.1, a.1)
  else (a.1, conjugateWord T a.1)

/-- The only candidate-dependent operations are local reduction, packed
multiplication and binary powers. There is no global common denominator
and no choice of root or division in the scan. -/
def assemble (q T N : Nat) : Fixed → Pair × Pair
  | [] => ((1,0),(1,0))
  | a :: xs =>
    let w := factorWords T a
    let c := negN q N
    let n := (powPair q T c (reducePair q w.1) a.2.natAbs).1
    let d := (powPair q T c (reducePair q w.2) a.2.natAbs).1
    let v := assemble q T N xs
    (mulPacked q T c n v.1, mulPacked q T c d v.2)

private theorem conj_twice (q T N : Nat) (x : A q T N) :
    conj q T N (conj q T N x) = x := by
  have he : (conj q T N).comp (conj q T N) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change (AdjoinRoot.lift _ _ _) (AdjoinRoot.lift _ _ _ ((AdjoinRoot.of (poly q T N)) z)) =
        (AdjoinRoot.of (poly q T N)) z
      simp only [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    · simp only [RingHom.comp_apply, RingHom.id_apply, conj_root, map_sub, map_natCast, sub_sub_cancel]
  exact DFunLike.congr_fun he x

theorem conjugateWord_correct (q T N : Nat) [Fact q.Prime] (a : IntPair) :
    image q T N (reducePair q (conjugateWord T a)) =
      conj q T N (image q T N (reducePair q a)) := by
  let z := AdjoinRoot.root (poly q T N)
  have hc (u : Int) : (reduceInt q u : A q T N) = (u : A q T N) := by
    exact_mod_cast congrArg (algebraMap (ZMod q) (A q T N))
      (reduceInt_cast q (Fact.out : Nat.Prime q).pos u)
  simp only [image_eq, reducePair, hc, conjugateWord, map_add, map_mul, map_intCast,
    conj_root, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  change (a.1 : A q T N) + T * (a.2 : A q T N) + -(a.2 : A q T N) * z =
    (a.1 : A q T N) + (a.2 : A q T N) * (T-z)
  ring

private theorem factorWords_conjugate (q T N : Nat) [Fact q.Prime] (a : IntPair × Int) :
    image q T N (reducePair q (factorWords T a).2) =
      conj q T N (image q T N (reducePair q (factorWords T a).1)) := by
  unfold factorWords
  split
  · rw [conjugateWord_correct, conj_twice]
  · exact conjugateWord_correct q T N _

theorem assemble_reduced (q T N : Nat) (hq : 1 < q) (xs : Fixed) :
    reduced q (assemble q T N xs).1 ∧ reduced q (assemble q T N xs).2 := by
  cases xs
  · simpa [assemble, reduced] using (show 1 < q ∧ 0 < q from ⟨hq, by omega⟩)
  · exact ⟨packed_reduced (by omega) _ _ _ _, packed_reduced (by omega) _ _ _ _⟩

theorem assemble_conjugate (q T N : Nat) [Fact q.Prime] (xs : Fixed) :
    image q T N (assemble q T N xs).2 = conj q T N (image q T N (assemble q T N xs).1) := by
  induction xs with
  | nil => simp [assemble, image_eq]
  | cons a xs ih =>
    simp only [assemble, packed_correct q T N (Fact.out : Nat.Prime q).pos,
      powPair_correct q T N (Fact.out : Nat.Prime q).pos, ih,
      factorWords_conjugate q T N a, map_mul, map_pow]

/-- For verification after choosing a site: ordinary scalar evaluation of
the original fixed integral words, with no quadratic inversion. -/
def evalFixed (q T : Nat) (u : ZMod q) : Fixed → ZMod q
  | [] => 1
  | a :: xs =>
    let b := (factorWords T a).1
    ((b.1 : ZMod q) + (b.2 : ZMod q) * u)^a.2.natAbs * evalFixed q T u xs

theorem assemble_eval (q T N : Nat) [Fact q.Prime] (u : ZMod q)
    (hu : (poly q T N).IsRoot u) (xs : Fixed) :
    ConductorSplitSite.Site.atRoot u hu (image q T N (assemble q T N xs).1) =
      evalFixed q T u xs := by
  have hc (a : IntPair) :
      ConductorSplitSite.Site.atRoot u hu (image q T N (reducePair q a)) =
        (a.1 : ZMod q) + (a.2 : ZMod q) * u := by
    simp only [image_eq, map_add, map_mul, map_natCast, reducePair,
      reduceInt_cast q (Fact.out : Nat.Prime q).pos,
      ConductorSplitSite.Site.atRoot, AdjoinRoot.lift_root]
  induction xs with
  | nil => simp [assemble, evalFixed, image_eq]
  | cons a xs ih =>
    simp only [assemble, packed_correct q T N (Fact.out : Nat.Prime q).pos,
      powPair_correct q T N (Fact.out : Nat.Prime q).pos, map_mul, map_pow,
      evalFixed, hc, ih]

/-- The selected-site test is derived directly from the actual Boolean,
using the same fixed represented factors. The two scalar values are
never needed by the scan itself, and no quotient witness is supplied. -/
theorem probe_iff_fixed (q r T N : Nat) [Fact q.Prime]
    (s : ConductorSplitSite.Site q T N) (xs : Fixed) :
    let v := assemble q T N xs
    (guardedProbe q r T N v.1 v.2).1 = true ↔
      (1 < q ∧ 1 < r ∧ (q-1)%r = 0 ∧ IsUnit (image q T N v.2)) ∧
        (evalFixed q T s.left xs)^((q-1)/r) ≠ (evalFixed q T s.right xs)^((q-1)/r) := by
  let v := assemble q T N xs
  let e := (q-1)/r
  let a := image q T N v.1
  let d := image q T N v.2
  have hd : d = conj q T N a := assemble_conjugate q T N xs
  have hL : s.atLeft a = evalFixed q T s.left xs := assemble_eval q T N _ _ xs
  have hR : s.atRight a = evalFixed q T s.right xs := assemble_eval q T N _ _ xs
  have hs : a^e = d^e ↔ (evalFixed q T s.left xs)^e = (evalFixed q T s.right xs)^e := by
    have hl := s.conjugate_coordinate a
    have hr := s.conjugate_coordinate d
    constructor
    · intro he
      simpa only [map_pow, hd, hl, hL, hR] using congrArg s.atLeft he
    · intro he
      apply s.eq_of_coordinates
      · simpa only [map_pow, hd, hl, hL, hR] using he
      · have hb : s.atRight d = s.atLeft a := by rw [← hr, hd, conj_twice]
        simpa only [map_pow, hb, hL, hR] using he.symm
  have hp := (Fact.out : Nat.Prime q).one_lt
  obtain ⟨h1,h2⟩ := assemble_reduced q T N hp xs
  change (probe q r T N (denUnit q T N v.2) v.1 v.2).1 = true ↔ _
  rw [← denUnit_correct]
  by_cases hg : gate q r (denUnit q T N v.2)
  · have hb : (powPair q T (negN q N) v.1 e).1 =
        (powPair q T (negN q N) v.2 e).1 ↔ a^e = d^e := by
      rw [← powPair_correct q T N (by omega) v.1 e,
        ← powPair_correct q T N (by omega) v.2 e]
      exact ⟨congrArg (image q T N), image_injective_reduced q T N _ _
        (powPair_reduced hp T (negN q N) v.1 h1 e)
        (powPair_reduced hp T (negN q N) v.2 h2 e)⟩
    change (probe q r T N (denUnit q T N v.2) v.1 v.2).1 = true ↔
      gate q r (denUnit q T N v.2) ∧ _
    simp [probe, hg]
    exact not_congr (hb.trans hs)
  · change (probe q r T N (denUnit q T N v.2) v.1 v.2).1 = true ↔
      gate q r (denUnit q T N v.2) ∧ _
    simp [probe, hg]

-- The empty product is a valid ratio but never distinguishes a conductor.
example : (guardedProbe 7 3 1 1 (assemble 7 1 1 []).1
    (assemble 7 1 1 []).2).1 = false := by decide
-- Negative exponents exchange the two represented sides.
example : assemble 7 1 1 [((0,1), -1)] = ((1,6),(0,1)) := by decide

end PrimeFieldFactorization.ConductorFixedAssembly
