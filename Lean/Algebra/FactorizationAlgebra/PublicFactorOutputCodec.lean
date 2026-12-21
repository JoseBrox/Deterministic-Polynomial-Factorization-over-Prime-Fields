import FactorizationAlgebra.PublicDispatcher
import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldFactorization.PublicFactorOutputCodec

open Polynomial
open PrimeFieldTapeLedger.ReducedAddTape
open scoped BigOperators

/-- A reference reader for a word in the existing little-endian packed
alphabet. A separator ends exactly the current word. -/
def readWord : List PackedCell → Option (List Bool × List PackedCell)
  | [] => none
  | .sep :: tail => some ([],tail)
  | .data b :: tail => (readWord tail).map fun (w,rest) => (b::w,rest)

theorem readWord_packet (w : List Bool) (tail : List PackedCell) :
    readWord (packet w ++ tail) = some (w,tail) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (readWord (packet w ++ tail)).map (fun (t,rest) => (b::t,rest)) = _
    rw [ih]
    rfl

/-- Positive minimal binary width, also one cell for the zero word. -/
def width (n : Nat) : Nat := (Nat.log 2 n).succ

theorem readCanonicalBits (w n : Nat) (hn : n < 2^w) :
    represented id (canonicalBits w n) = n := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w n 0 0 hn (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

def natFrame (n : Nat) : List PackedCell := packet (canonicalBits (width n) n)

def readNat (s : List PackedCell) : Option (Nat × List PackedCell) :=
  (readWord s).map fun (bits,rest) => (represented id bits,rest)

theorem readNat_frame (n : Nat) (tail : List PackedCell) :
    readNat (natFrame n ++ tail) = some (n,tail) := by
  simp [readNat, natFrame, readWord_packet, readCanonicalBits,
    show n < 2^width n from Nat.lt_pow_succ_log_self (by decide) n]

variable {p : Nat} [Fact p.Prime]

/-- Every scalar reuses the already specified packed coefficient word
with a public common width. -/
def scalarFrame (x : ZMod p) : List PackedCell := packet (canonicalBits (width p) x.val)

def readScalar (s : List PackedCell) : Option (ZMod p × List PackedCell) := do
  let (bits,rest) ← readWord s
  let n := represented id bits
  if bits.length = width p ∧ n < p then some ((n : ZMod p),rest) else none

theorem readScalar_frame (x : ZMod p) (tail : List PackedCell) :
    readScalar (scalarFrame x ++ tail) = some (x,tail) := by
  have hx := ZMod.val_lt x
  have hfit : x.val < 2^width p := hx.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
  rw [readScalar, scalarFrame, readWord_packet]
  change (if (canonicalBits (width p) x.val).length = width p ∧
    represented id (canonicalBits (width p) x.val) < p then
    some ((represented id (canonicalBits (width p) x.val) : ZMod p),tail) else none) = _
  rw [canonicalBits_length, readCanonicalBits _ _ hfit]
  simp [hx]

/-- Read exactly the prefixed number of coefficient words. -/
def readCoeffs : Nat → List PackedCell → Option (List (ZMod p) × List PackedCell)
  | 0, s => some ([],s)
  | n+1, s => do
    let (a,t) ← readScalar s
    let (as,u) ← readCoeffs n t
    some (a::as,u)

theorem readCoeffs_frames (xs : List (ZMod p)) (tail : List PackedCell) :
    readCoeffs xs.length (xs.flatMap scalarFrame ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [readCoeffs, List.append_assoc, readScalar_frame, ih]

/-- Low-to-high dense polynomial presentation. The top term is included. -/
def dense (g : (ZMod p)[X]) : List (ZMod p) :=
  List.ofFn fun i : Fin (g.natDegree+1) => g.coeff i

/-- Rebuild the polynomial from its low-to-high words without reordering. -/
def ofDense (cs : List (ZMod p)) : (ZMod p)[X] :=
  ⟨{ support := (Finset.range cs.length).filter (fun i => cs[i]?.getD 0 ≠ 0)
     toFun := fun i => cs[i]?.getD 0
     mem_support_toFun := by
       intro i
       simp only [Finset.mem_filter, Finset.mem_range]
       refine ⟨And.right, fun hn => ⟨?_,hn⟩⟩
       by_contra! h
       exact hn (by rw [List.getElem?_eq_none h, Option.getD_none]) }⟩

private theorem coeff_ofDense (cs : List (ZMod p)) (i : Nat) :
    (ofDense cs).coeff i = cs[i]?.getD 0 := rfl

theorem ofDense_dense (g : (ZMod p)[X]) : ofDense (dense g) = g := by
  ext i
  rw [coeff_ofDense]
  by_cases h : i < g.natDegree+1
  · have hb : i < (dense g).length := by simpa [dense] using h
    rw [List.getElem?_eq_getElem hb]
    exact List.getElem_ofFn (f := fun j : Fin (g.natDegree+1) => g.coeff j)
      (i := i) (by simpa only [List.length_ofFn] using h)
  · have hb : (dense g).length ≤ i := by simpa [dense] using Nat.le_of_not_gt h
    rw [List.getElem?_eq_none hb, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Each factor record carries its positive multiplicity, its dense
word count, and exactly those coefficient words. -/
def factorFrame (a : (ZMod p)[X] × Nat) : List PackedCell :=
  natFrame a.2 ++ natFrame (dense a.1).length ++ (dense a.1).flatMap scalarFrame

def readFactor (s : List PackedCell) : Option (((ZMod p)[X] × Nat) × List PackedCell) := do
  let (m,t) ← readNat s
  let (n,u) ← readNat t
  if m = 0 ∨ n = 0 then none else
    let (xs,v) ← readCoeffs n u
    some ((ofDense xs,m),v)

theorem readFactor_frame (a : (ZMod p)[X] × Nat) (ha : 0 < a.2)
    (tail : List PackedCell) : readFactor (factorFrame a ++ tail) = some (a,tail) := by
  have hn : (dense a.1).length ≠ 0 := by simp [dense]
  simp [readFactor, factorFrame, List.append_assoc, readNat_frame, Nat.ne_of_gt ha,
    hn, readCoeffs_frames, ofDense_dense]

def readFactors : Nat → List PackedCell → Option (List ((ZMod p)[X] × Nat) × List PackedCell)
  | 0, s => some ([],s)
  | n+1, s => do
    let (a,t) ← readFactor s
    let (as,u) ← readFactors n t
    some (a::as,u)

theorem readFactors_frames (rs : List ((ZMod p)[X] × Nat))
    (hr : ∀ a ∈ rs, 0 < a.2) (tail : List PackedCell) :
    readFactors rs.length (rs.flatMap factorFrame ++ tail) = some (rs,tail) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have ha := hr a List.mem_cons_self
    have hrs : ∀ b ∈ rs, 0 < b.2 := fun b hb => hr b (List.mem_cons_of_mem _ hb)
    simp [readFactors, List.append_assoc, readFactor_frame a ha, ih hrs]

/-- The nonzero payload is the original validator tuple, not a new
factorization carrier. Zero is distinct from a nonzero constant. -/
abbrev Payload (p : Nat) := Option (ZMod p × List ((ZMod p)[X] × Nat))

def emit : Payload p → List PackedCell
  | none => [.data false]
  | some (u,rs) => [.data true] ++ scalarFrame u ++ natFrame rs.length ++ rs.flatMap factorFrame

def parsePrefix : List PackedCell → Option (Payload p × List PackedCell)
  | .data false :: t => some (none,t)
  | .data true :: s => do
    let (u,t) ← readScalar s
    if u = 0 then none else
      let (n,v) ← readNat t
      let (rs,w) ← readFactors n v
      some (some (u,rs),w)
  | _ => none

/-- A full record must consume all cells; an outer failure is malformed,
whereas successful parsing of the zero tag gives the zero answer. -/
def parse (s : List PackedCell) : Option (Payload p) := do
  let (o,t) ← parsePrefix s
  if t.isEmpty then some o else none

theorem parsePrefix_emit_zero (tail : List PackedCell) :
    parsePrefix (p := p) (emit (p := p) none ++ tail) = some (none,tail) := rfl

theorem parsePrefix_emit_nonzero (u : ZMod p) (rs : List ((ZMod p)[X] × Nat)) (hu : u ≠ 0)
    (hrs : ∀ a ∈ rs, 0 < a.2) (tail : List PackedCell) :
    parsePrefix (emit (some (u,rs)) ++ tail) = some (some (u,rs),tail) := by
  simp [emit, List.append_assoc, parsePrefix, readScalar_frame, hu, readNat_frame, readFactors_frames rs hrs]

/-- Choose the same record list as the already existing validator
interface. The public Finset has no independent record order. -/
noncomputable def payload (o : Option (PublicNonzeroOutput (ZMod p))) : Payload p :=
  o.map fun out => (out.leading, factorPublicRecords out)

noncomputable def emitPublic (o : Option (PublicNonzeroOutput (ZMod p))) : List PackedCell :=
  emit (payload o)

/-- Feed the actual composed result to the existing independent
validator, without repeating a split or adapting its record values. -/
theorem composed_records_checked
    (solve : ∀ h : (ZMod p)[X], h.Monic → CertifiedLeaves h)
    {f : (ZMod p)[X]} {o : PublicNonzeroOutput (ZMod p)}
    (ho : factorPublicComposed solve f = some o) :
    o.leading ≠ 0 ∧ ValidFactorRecords (factorPublicRecords o) ∧
      C o.leading * factorRecordProduct (factorPublicRecords o) = f := by
  obtain ⟨_, hnz, hs, hi, hprod⟩ := factorPublicComposed_spec solve ho
  refine ⟨hnz, ⟨?_, ?_⟩, ?_⟩
  · simpa [factorPublicRecords,List.map_map,Function.comp_def] using o.factors.nodup_toList
  · intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    have hg' := Finset.mem_toList.mp hg
    exact ⟨(hi _ hg').1,(hi _ hg').2,(hs _).mp hg'⟩
  · convert hprod using 2
    unfold factorPublicRecords factorRecordProduct
    rw [List.map_map, ← Finset.prod_map_val, ← Finset.coe_toList]
    rfl

/-- Round-trip of the literal public composed output, preserving the
chosen validator list exactly and allowing any untouched following cells. -/
theorem parsePrefix_emit_composed
    (solve : ∀ h : (ZMod p)[X], h.Monic → CertifiedLeaves h) (f : (ZMod p)[X])
    (tail : List PackedCell) :
    parsePrefix (emitPublic (factorPublicComposed solve f) ++ tail) =
      some (payload (factorPublicComposed solve f),tail) := by
  cases ho : factorPublicComposed solve f with
  | none => exact parsePrefix_emit_zero tail
  | some o =>
    obtain ⟨hu,hr,_⟩ := composed_records_checked solve ho
    exact parsePrefix_emit_nonzero _ _ hu (fun a ha => (hr.2 a ha).2.2) tail

theorem parse_emit_composed
    (solve : ∀ h : (ZMod p)[X], h.Monic → CertifiedLeaves h) (f : (ZMod p)[X]) :
    parse (emitPublic (factorPublicComposed solve f)) =
      some (payload (factorPublicComposed solve f)) := by
  have hp := parsePrefix_emit_composed solve f []
  rw [List.append_nil] at hp
  simp [parse, hp]

end PrimeFieldFactorization.PublicFactorOutputCodec
