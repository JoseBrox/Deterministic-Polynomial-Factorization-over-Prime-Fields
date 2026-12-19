module

public import FactorizationAlgebra.QuadraticConductorUnit

@[expose] public section

namespace PrimeFieldFactorization.QuadraticConductorBatch
open Polynomial QuadraticConductorSymbol QuadraticConductorUnit

abbrev IntPair := Int × Int

/-- The integral order with the same signed equation as the local quotient. -/
noncomputable def intPoly (T N : Nat) : ℤ[X] :=
  X^2 + (C (-(T : ℤ))*X + C (N : ℤ))

abbrev IntOrder (T N : Nat) := AdjoinRoot (intPoly T N)

noncomputable def intImage (T N : Nat) (x : IntPair) : IntOrder T N :=
  (x.1 : IntOrder T N) + (x.2 : IntOrder T N) * AdjoinRoot.root (intPoly T N)

noncomputable def specialize (q T N : Nat) : IntOrder T N →+* A q T N :=
  AdjoinRoot.lift (Int.castRingHom (A q T N)) (AdjoinRoot.root (poly q T N)) (by
    let z := AdjoinRoot.root (poly q T N)
    change (X^2 + (C (-(T : ℤ))*X + C (N : ℤ))).eval₂
      (Int.castRingHom (A q T N)) z = 0
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    simp only [map_neg, map_natCast]
    have h := root_relation q T N
    change z^2 = (T : A q T N)*z-(N : A q T N) at h
    linear_combination h)

def reduceInt (q : Nat) (x : Int) : Nat := (x % (q : Int)).toNat

def reducePair (q : Nat) (x : IntPair) : Pair :=
  (reduceInt q x.1, reduceInt q x.2)

theorem reduceInt_lt (q : Nat) (hq : 0 < q) (x : Int) : reduceInt q x < q := by
  unfold reduceInt
  rw [Int.toNat_lt' hq]
  exact Int.emod_lt_of_pos _ (by omega)

theorem reduceInt_cast (q : Nat) (hq : 0 < q) (x : Int) :
    (reduceInt q x : ZMod q) = (x : ZMod q) := by
  have hh : (reduceInt q x : Int) = x%(q:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [← Int.cast_natCast, hh, ZMod.intCast_mod]

theorem reducePair_correct (q T N : Nat) (hq : 0 < q) (x : IntPair) :
    reduced q (reducePair q x) ∧
      image q T N (reducePair q x) = specialize q T N (intImage T N x) := by
  refine ⟨⟨reduceInt_lt q hq _, reduceInt_lt q hq _⟩, ?_⟩
  have hc (z : Int) : (reduceInt q z : A q T N) = (z : A q T N) := by
    exact_mod_cast congrArg (algebraMap (ZMod q) (A q T N)) (reduceInt_cast q hq z)
  rw [image_eq]
  simp only [reducePair, intImage, map_add, map_mul, map_intCast, hc]
  rw [show specialize q T N (AdjoinRoot.root (intPoly T N)) =
    AdjoinRoot.root (poly q T N) from AdjoinRoot.lift_root _]

/-- One exact remainder level. Products may be large; this is not a fast
remainder-tree implementation or charge. -/
def pre (qs : List Nat) (x : IntPair) : IntPair :=
  let m : Int := qs.prod
  (x.1 % m, x.2 % m)

theorem reduce_pre (qs : List Nat) (q : Nat) (hq : q ∈ qs) (x : IntPair) :
    reducePair q (pre qs x) = reducePair q x := by
  have hd : (q : Int) ∣ (qs.prod : Int) := Int.natCast_dvd_natCast.mpr (List.dvd_prod hq)
  simp only [reducePair, reduceInt, pre, Int.emod_emod_of_dvd _ hd]

structure Row where
  modulus : Nat
  numerator : Pair
  denominator : Pair
  deriving DecidableEq

def batch (qs : List Nat) (a b : IntPair) : List Row :=
  let au := pre qs a
  let bu := pre qs b
  qs.map (fun q => ⟨q, reducePair q au, reducePair q bu⟩)

theorem batch_exact (qs : List Nat) (a b : IntPair) :
    batch qs a b = qs.map (fun q => ⟨q, reducePair q a, reducePair q b⟩) := by
  unfold batch
  apply List.map_congr_left
  intro q hq
  rw [reduce_pre qs q hq a, reduce_pre qs q hq b]

def candidates (bound : Nat) : List Nat := List.range' 2 (bound-1)

theorem get_row (bound i : Nat) (a b : IntPair) (hi : i < bound-1) :
    (batch (candidates bound) a b)[i]? =
      some ⟨i+2, reducePair (i+2) a, reducePair (i+2) b⟩ := by
  rw [batch_exact, List.getElem?_map]
  have hx : (candidates bound)[i]? = some (i+2) := by
    unfold candidates
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range']
    simp [Nat.add_comm]
  rw [hx]
  rfl

/-- The arithmetic symbol record stream, same offset even with composite
candidates; the outer scan's primality flag is separate. -/
def batchSymbols (bound r T N : Nat) (a b : IntPair) : List (Bool × Nat) :=
  (batch (candidates bound) a b).map
    (fun row => guardedProbe row.modulus r T N row.numerator row.denominator)

theorem symbol_row (bound i r T N : Nat) (a b : IntPair) (hi : i < bound-1) :
    (batchSymbols bound r T N a b)[i]? =
      some (guardedProbe (i+2) r T N (reducePair (i+2) a) (reducePair (i+2) b)) := by
  rw [batchSymbols, List.getElem?_map, get_row bound i a b hi]
  rfl

theorem normalized_symbol (q r T N : Nat) [Fact q.Prime] (a b : IntPair)
    (β : A q T N)
    (hβ : specialize q T N (intImage T N a) =
      β * specialize q T N (intImage T N b)) :
    (guardedProbe q r T N (reducePair q a) (reducePair q b)).1 = true ↔
      (1 < q ∧ 1 < r ∧ (q-1)%r = 0 ∧ IsUnit (specialize q T N (intImage T N b))) ∧
        β^((q-1)/r) ≠ 1 := by
  have hp := (Fact.out : Nat.Prime q).pos
  obtain ⟨ha, he⟩ := reducePair_correct q T N hp a
  obtain ⟨hb, hf⟩ := reducePair_correct q T N hp b
  rw [guardedProbe_correct q r T N _ _ ha hb β (by rw [he, hf, hβ]), hf]

/-- Every addressed prime row uses precisely the images of the same four
integer coefficients, not a row-dependent radicand or denominator. -/
theorem accepted_record_correct (bound i r T N : Nat) [Fact (i+2).Prime]
    (a b : IntPair) (hi : i < bound-1) (β : A (i+2) T N)
    (hβ : specialize (i+2) T N (intImage T N a) =
      β * specialize (i+2) T N (intImage T N b)) :
    ((batchSymbols bound r T N a b)[i]?.map Prod.fst = some true) ↔
      (1 < i+2 ∧ 1 < r ∧ (i+2-1)%r = 0 ∧
        IsUnit (specialize (i+2) T N (intImage T N b))) ∧ β^((i+2-1)/r) ≠ 1 := by
  rw [symbol_row bound i r T N a b hi]
  simp only [Option.map_some, Option.some.injEq]
  exact normalized_symbol (i+2) r T N a b β hβ

example : batch [3,5,7] (-2,-15) (1,-4) =
    [⟨3,(1,0),(1,2)⟩,⟨5,(3,0),(1,1)⟩,⟨7,(5,6),(1,3)⟩] := by decide
example : (batch (candidates 7) (-2,-15) (1,-4))[5]? =
    some ⟨7,(5,6),(1,3)⟩ := by decide
example : batch (candidates 1) (-2,-15) (1,-4) = [] := by decide
example : (batchSymbols 7 3 1 1 (0,1) (-3,1))[5]? = some (false,0) := by decide

end PrimeFieldFactorization.QuadraticConductorBatch
