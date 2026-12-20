module

public import FactorizationAlgebra.RetainedDenseYStrip
public import FactorizationAlgebra.RetainedResidueRoot

/-! Native readback for represented working-field factor packets.
The working coefficients really are polynomial words over Fp; reduce
each word by the actual monic extension modulus, test that the result
is constant, then copy that coefficient. Readback does not use a
sparse-polynomial reader, rerun a gcd, or choose another mask. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization
namespace PrimeFieldFactorization.RiemannRoch

variable {p q u v w d : ℕ}

abbrev WorkingWord (p u : ℕ) := Fin u → ZMod p
abbrev WorkingFactorRows (p u w : ℕ) := Fin w → WorkingWord p u

local notation "poly" => denseCertificatePolynomial

variable [Fact (Nat.Prime p)]

/-- Decide membership in the native prime field by testing the actual
reduced coordinates. This works even for unreduced working words. -/
def readNativeWorkingWord (d : ℕ) (modulus : WorkingWord p v) (a : WorkingWord p u) :
    Option (ZMod p) :=
  if d = 0 then none
  else
    let r := RetainedResidueRoot.radicand d modulus a
    let c := NativeFrobenius.read r 0
    if ∀ i : Fin d, r[i.val] = (if i.val = 0 then c else 0) then some c else none

section FieldProof
variable {m : (ZMod p)[X]}

noncomputable def workingWordValue (m : (ZMod p)[X]) (a : WorkingWord p u) : AdjoinRoot m :=
  AdjoinRoot.mk m (poly a)

private theorem constantWord_poly (n : ℕ) (hn : 0 < n) (c : ZMod p) :
    poly (fun i : Fin n => if i.val = 0 then c else 0) = C c := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C]
  by_cases hj : j < n
  · simp [denseCertificateRead,hj]
  · simp [denseCertificateRead,hj,show j ≠ 0 by omega]

/-- The gate returns the unique native scalar exactly when the actual
represented class equals that scalar in the public quotient field. -/
theorem readNativeWorkingWord_exact (hm : m.Monic) (hpos : 0 < m.natDegree)
    (modulus : WorkingWord p v) (hmod : poly modulus = m)
    (a : WorkingWord p u) (c : ZMod p) :
    readNativeWorkingWord m.natDegree modulus a = some c ↔
      workingWordValue m a = AdjoinRoot.of m c := by
  let d := m.natDegree
  let r := RetainedResidueRoot.radicand d modulus a
  let b := NativeFrobenius.read r 0
  let constV (x : ZMod p) : Vector (ZMod p) d :=
    Vector.ofFn fun i => if i.val = 0 then x else 0
  have H := RetainedResidueRoot.value_radicand m hm modulus hmod a
  have hR : RetainedResidueRoot.value m r = workingWordValue m a := H
  have hC (x : ZMod p) : RetainedResidueRoot.value m (constV x) = AdjoinRoot.of m x := by
    change RetainedResidueRoot.value m (Vector.ofFn (fun i : Fin d => if i.val = 0 then x else 0)) = _
    rw [RetainedResidueRoot.value_pack,constantWord_poly d hpos]
    rfl
  have hEq : workingWordValue m a = AdjoinRoot.of m c ↔ r = constV c := by
    rw [← hR,← hC]
    constructor
    · intro he
      apply Vector.ext
      intro i hi
      have he' : AdjoinRoot.mk m (poly r.get) = AdjoinRoot.mk m (poly (constV c).get) := by
        simpa only [RetainedResidueRoot.value_dense] using he
      exact congrFun ((RetainedResidueRoot.value_dense_bijective m hm).1 he') ⟨i,hi⟩
    · intro he
      rw [he]
  have h0 (x : ZMod p) : NativeFrobenius.read (constV x) 0 = x := by
    have hd : 0 < d := hpos
    simp [constV,NativeFrobenius.read,hd]
  have hV (x : ZMod p) : (∀ i : Fin d, r[i.val] = if i.val = 0 then x else 0) ↔
      r = constV x := by
    constructor
    · intro h
      apply Vector.ext
      intro i hi
      simpa only [constV,Vector.getElem_ofFn] using h ⟨i,hi⟩
    · intro he i
      rw [he]
      simp [constV]
  rw [hEq,readNativeWorkingWord,ite_eq_right (Nat.ne_of_gt hpos)]
  change (if ∀ i : Fin d, r[i.val] = (if i.val = 0 then b else 0) then some b else none) =
    some c ↔ _
  constructor
  · intro h
    split at h
    · rename_i hgate
      rw [← Option.some.inj h]
      exact (hV b).mp hgate
    · contradiction
  · intro h
    have hb : b = c := by
      change NativeFrobenius.read r 0 = c
      rw [h,h0]
    rw [hb,ite_eq_left ((hV c).mpr h)]

end FieldProof

/-- Materialize all coordinate decisions once. The result is a dense
native polynomial row, with the original X width and zero padding. -/
def readNativeWorkingRows (d : ℕ) (modulus : WorkingWord p v)
    (a : WorkingFactorRows p u w) : Option (DenseMaskRow (ZMod p) w) :=
  let r := Vector.ofFn (fun j => readNativeWorkingWord d modulus (a j))
  if ∀ j : Fin w, (r[j.val]).isSome then some (fun j => (r[j.val]).getD 0) else none

section RowProof
variable {m : (ZMod p)[X]} [Fact (Irreducible m)]

noncomputable def workingRowsValue (m : (ZMod p)[X]) [Fact (Irreducible m)] (a : WorkingFactorRows p u w) :
    (AdjoinRoot m)[X] :=
  poly (fun j => workingWordValue m (a j))

/-- Reading every coordinate succeeds exactly for the dense polynomial
whose base extension equals the literal working row. -/
theorem readNativeWorkingRows_exact (hm : m.Monic) (hpos : 0 < m.natDegree)
    (modulus : WorkingWord p v) (hmod : poly modulus = m) (a : WorkingFactorRows p u w)
    (b : DenseMaskRow (ZMod p) w) :
    readNativeWorkingRows m.natDegree modulus a = some b ↔
      (poly b).map (AdjoinRoot.of m) = workingRowsValue m a := by
  let run (j : Fin w) := readNativeWorkingWord m.natDegree modulus (a j)
  have he : (∀ j, run j = some (b j)) ↔ (poly b).map (AdjoinRoot.of m) = workingRowsValue m a := by
    constructor
    · intro h
      ext k
      simp only [coeff_map,workingRowsValue,denseCertificatePolynomial_coeff]
      by_cases hk : k < w
      · simp only [denseCertificateRead,dite_eq_left hk]
        exact ((readNativeWorkingWord_exact hm hpos modulus hmod (a ⟨k,hk⟩) (b ⟨k,hk⟩)).mp
          (h ⟨k,hk⟩)).symm
      · simp [denseCertificateRead,hk]
    · intro h j
      have hh := congrArg (fun x : (AdjoinRoot m)[X] => x.coeff j.val) h
      apply (readNativeWorkingWord_exact hm hpos modulus hmod (a j) (b j)).mpr
      simpa [coeff_map,workingRowsValue,denseCertificatePolynomial_coeff,
        denseCertificateRead,j.isLt] using hh.symm
  rw [← he,readNativeWorkingRows]
  simp only [Vector.getElem_ofFn]
  change ((if ∀ j, (run j).isSome then some (fun j => (run j).getD 0) else none) = some b) ↔ _
  constructor
  · intro h j
    split at h
    · rename_i hr
      have hB := congrFun (Option.some.inj h) j
      cases hj : run j with
      | none => simpa [hj] using hr j
      | some x => simp [hj,← hB]
    · contradiction
  · intro h
    have hr : ∀ j : Fin w, (run j).isSome := fun j => by rw [h]; rfl
    rw [ite_eq_left hr]
    congr 1
    funext j
    rw [h]
    rfl

/-- Every sparse native polynomial exhibited by descent has the
unique recovered dense row, with no supplied bound certificate. The
bound is derived from the genuine working packet itself. -/
theorem readNativeWorkingRows_of_map (hm : m.Monic) (hpos : 0 < m.natDegree)
    (modulus : WorkingWord p v) (hmod : poly modulus = m) (a : WorkingFactorRows p u w)
    (g : (ZMod p)[X]) (hg : g.map (AdjoinRoot.of m) = workingRowsValue m a) :
    ∃ b, readNativeWorkingRows m.natDegree modulus a = some b ∧ poly b = g := by
  let b : DenseMaskRow (ZMod p) w := fun i => g.coeff i.val
  have hb : poly b = g := by
    ext j
    rw [denseCertificatePolynomial_coeff]
    by_cases hj : j < w
    · simp [denseCertificateRead,hj,b]
    · rw [show denseCertificateRead b j = 0 by simp [denseCertificateRead,hj]]
      apply (AdjoinRoot.of.injective_of_monic_of_degree_pos hm
        ((natDegree_pos_iff_degree_pos).mp hpos))
      have H := congrArg (fun x : (AdjoinRoot m)[X] => x.coeff j) hg
      simpa [coeff_map,workingRowsValue,denseCertificatePolynomial_coeff,denseCertificateRead,hj]
        using H.symm
  exact ⟨b,(readNativeWorkingRows_exact hm hpos modulus hmod a b).mpr (hb.symm ▸ hg),hb⟩

end RowProof

/-- Keep gamma as its actual working word: a norm root need not itself
be native. Only the two polynomial factors are read into the base field. -/
abbrev WorkingFactorReply (p q u w : ℕ) :=
  (WorkingFactorRows p u w × WorkingFactorRows p u w) ⊕
    (WorkingWord p u × Fin q × WorkingFactorRows p u w × WorkingFactorRows p u w)

abbrev NativeWorkingFactorReply (p q u w : ℕ) :=
  (DenseMaskRow (ZMod p) w × DenseMaskRow (ZMod p) w) ⊕
    (WorkingWord p u × Fin q × DenseMaskRow (ZMod p) w × DenseMaskRow (ZMod p) w)

def workingFactorRows : WorkingFactorReply p q u w → WorkingFactorRows p u w × WorkingFactorRows p u w
  | .inl (g,c) => (g,c)
  | .inr (_,_,g,c) => (g,c)

def nativeWorkingTag (r : WorkingFactorReply p q u w) (g c : DenseMaskRow (ZMod p) w) :
    NativeWorkingFactorReply p q u w :=
  match r with
  | .inl _ => .inl (g,c)
  | .inr (γ,j,_,_) => .inr (γ,j,g,c)

/-- Both tags execute the same checked dense recovery on the actual
returned rows; gamma and the selector index are literally untouched. -/
def readNativeWorkingSplit (d : ℕ) (modulus : WorkingWord p v) (r : WorkingFactorReply p q u w) :
    Option (NativeWorkingFactorReply p q u w) :=
  let (g,c) := workingFactorRows r
  (readNativeWorkingRows d modulus g).bind fun g₀ =>
    (readNativeWorkingRows d modulus c).map fun c₀ => nativeWorkingTag r g₀ c₀

section TagsProof
variable {m : (ZMod p)[X]} [Fact (Irreducible m)]

/-- On the original completely split prime-field input, both literal
working factors are native. Thus neither decoder can reject. This
uses the existing both-tag proper split theorem, not any sparse
coefficient reader, factorization oracle or radix assumption. -/
theorem readNativeWorkingSplit_proper (hm : m.Monic) (hpos : 0 < m.natDegree)
    (modulus : WorkingWord p v) (hmod : poly modulus = m)
    (h : (ZMod p)[X]) (hh : h.Monic) (hs : h.Splits) (r : WorkingFactorReply p q u w)
    (hProper : ProperSplit (h.map (AdjoinRoot.of m))
      (workingRowsValue m (workingFactorRows r).1) (workingRowsValue m (workingFactorRows r).2)) :
    ∃ (g c : DenseMaskRow (ZMod p) w),
      readNativeWorkingSplit m.natDegree modulus r = some (nativeWorkingTag r g c) ∧
      ProperSplit h (poly g) (poly c) ∧
      (poly g).map (AdjoinRoot.of m) = workingRowsValue m (workingFactorRows r).1 ∧
      (poly c).map (AdjoinRoot.of m) = workingRowsValue m (workingFactorRows r).2 := by
  let : CharP (AdjoinRoot m) p := charP_of_injective_algebraMap
    (AdjoinRoot.of.injective_of_monic_of_degree_pos hm ((natDegree_pos_iff_degree_pos).mp hpos)) p
  obtain ⟨g₀,hSplit,hg,hc⟩ := split_native_proper_pair_descends p h hh hs
    (workingRowsValue m (workingFactorRows r).1) (workingRowsValue m (workingFactorRows r).2) hProper
  obtain ⟨g,hgOut,hgPoly⟩ := readNativeWorkingRows_of_map hm hpos modulus hmod
    (workingFactorRows r).1 g₀ hg
  obtain ⟨c,hcOut,hcPoly⟩ := readNativeWorkingRows_of_map hm hpos modulus hmod
    (workingFactorRows r).2 (h /ₘ g₀) hc
  refine ⟨g,c,?_,by rw [hgPoly,hcPoly]; exact hSplit,by rw [hgPoly]; exact hg,
    by rw [hcPoly]; exact hc⟩
  unfold readNativeWorkingSplit
  cases hR : workingFactorRows r with
  | mk a b =>
    simp only [hR] at hgOut hcOut
    simp only [hgOut,hcOut,Option.bind_some,Option.map_some]

end TagsProof

end PrimeFieldFactorization.RiemannRoch
