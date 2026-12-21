import FactorizationAlgebra.PublicFactorOutputCodec
import PrimeFieldFactorization.RawCoefficientFraming

namespace PrimeFieldFactorization.PublicFactorInputCodec

open Polynomial PublicFactorOutputCodec
open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

/-- External coefficients retain their minimal common raw width. The
existing physical framer appends one high zero, so its outputs are wider. -/
def rawWidth (p : Nat) : Nat := Nat.clog 2 p

variable {p : Nat} [Fact p.Prime]

private theorem rawWidth_pos (p : Nat) [Fact p.Prime] : 0 < rawWidth p :=
  Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt

/-- The existing scalar parser's width/range check, with its width made
explicit for both the padded input and the original output context. -/
def readScalarAt (w : Nat) (s : List PackedCell) : Option (ZMod p × List PackedCell) := do
  let (bits,rest) ← readWord s
  let n := represented id bits
  if bits.length = w ∧ n < p then some ((n : ZMod p),rest) else none

theorem readScalar_original_width (s : List PackedCell) :
    readScalarAt (p := p) (width p) s = readScalar s := rfl

private theorem represented_pad (xs : List Bool) :
    represented id (xs++[false]) = represented id xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append, represented, ih]

/-- The external coefficient bits use the same canonical bit routine as
the internal coefficient packets; no independently coded bit order. -/
def rawWord (c : ZMod p) : List Bool := canonicalBits (rawWidth p) c.val

def rawCoefficients (cs : List (ZMod p)) : List Bool := (cs.map rawWord).flatten

def paddedCoefficients (cs : List (ZMod p)) : List PackedCell := framedWords (cs.map rawWord)

theorem readScalar_padded (c : ZMod p) (tail : List PackedCell) :
    readScalarAt (rawWidth p+1) (packet (rawWord c ++ [false]) ++ tail) = some (c,tail) := by
  have hc := ZMod.val_lt c
  have hfit : c.val < 2^rawWidth p := hc.trans_le (Nat.le_pow_clog (by decide) p)
  rw [readScalarAt, readWord_packet]
  change (if (rawWord c ++ [false]).length = rawWidth p+1 ∧
    represented id (rawWord c ++ [false]) < p then
      some ((represented id (rawWord c ++ [false]) : ZMod p),tail) else none) = _
  rw [represented_pad, rawWord, readCanonicalBits _ _ hfit]
  simp [canonicalBits_length, hc]

def readCoeffsAt (w : Nat) : Nat → List PackedCell → Option (List (ZMod p) × List PackedCell)
  | 0, s => some ([],s)
  | n+1, s => do
    let (a,t) ← readScalarAt w s
    let (as,u) ← readCoeffsAt w n t
    some (a::as,u)

theorem readCoeffs_padded (cs : List (ZMod p)) (tail : List PackedCell) :
    readCoeffsAt (rawWidth p+1) cs.length (paddedCoefficients cs ++ tail) = some (cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change readCoeffsAt (rawWidth p+1) (cs.length+1)
      ((packet (rawWord c ++ [false]) ++ paddedCoefficients cs) ++ tail) = _
    rw [List.append_assoc]
    simp [readCoeffsAt, readScalar_padded, ih]

omit [Fact p.Prime] in
private theorem rawCoefficients_length (cs : List (ZMod p)) :
    (rawCoefficients cs).length = rawWidth p*cs.length := by
  induction cs with
  | nil => simp [rawCoefficients]
  | cons c cs ih =>
    change (rawWord c ++ rawCoefficients cs).length = rawWidth p*(cs.length+1)
    rw [List.length_append, rawWord, canonicalBits_length, ih, Nat.mul_succ, Nat.add_comm]

omit [Fact p.Prime] in
private theorem paddedCoefficients_length (cs : List (ZMod p)) :
    (paddedCoefficients cs).length = (rawWidth p+2)*cs.length := by
  induction cs with
  | nil => simp [paddedCoefficients, framedWords]
  | cons c cs ih =>
    change (packet (rawWord c ++ [false]) ++ paddedCoefficients cs).length = (rawWidth p+2)*(cs.length+1)
    simp only [List.length_append, packet, List.length_map, List.length_cons, List.length_nil,
      rawWord, canonicalBits_length, ih, Nat.mul_succ]
    omega

/-- Exactly one coefficient word is allowed for zero. A longer input
must contain its nonzero highest coefficient, not leading zero padding. -/
abbrev CanonicalDense (cs : List (ZMod p)) : Prop :=
  cs.length = 1 ∨ (1 < cs.length ∧ cs[cs.length-1]?.getD 0 ≠ 0)

private theorem canonical_dense (f : (ZMod p)[X]) : CanonicalDense (dense f) := by
  have hl : (dense f).length = f.natDegree+1 := by simp [dense]
  by_cases hn : f.natDegree = 0
  · exact Or.inl (hl.trans (by omega))
  · have hb : (dense f).length-1 < (dense f).length := by omega
    have hc : (dense f)[(dense f).length-1]?.getD 0 = f.coeff f.natDegree := by
      rw [List.getElem?_eq_getElem hb]
      change (List.ofFn (fun j : Fin (f.natDegree+1) => f.coeff j))[(dense f).length-1] = _
      exact (List.getElem_ofFn (f := fun j : Fin (f.natDegree+1) => f.coeff j)
        (by simpa only [dense] using hb)).trans (congrArg f.coeff (show (dense f).length-1 = f.natDegree by omega))
    apply Or.inr
    refine ⟨by omega, ?_⟩
    rw [hc]
    intro h
    have hf : f = 0 := leadingCoeff_eq_zero.mp h
    exact hn (by simp [hf])

/-- The exact original degree is recovered from the read coefficient
words themselves, with the ordinary degree convention for zero. -/
theorem ofDense_degree (cs : List (ZMod p)) (h : CanonicalDense cs) :
    (ofDense cs).natDegree = cs.length-1 := by
  have hlen : 0 < cs.length := by rcases h with h | h <;> omega
  have hup : (ofDense cs).natDegree ≤ cs.length-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change cs[i]?.getD 0 = 0
    rw [List.getElem?_eq_none (by omega), Option.getD_none]
  apply le_antisymm hup
  rcases h with h | h
  · omega
  · apply le_natDegree_of_ne_zero
    exact h.2

/-- Reference readout of the actual packed head; a whole-polynomial read
needs no supplied degree, per-word length header, or factorization answer. -/
def readPadded (s : List PackedCell) : Option (Nat × (ZMod p)[X]) := do
  let (cs,rest) ← readCoeffsAt (rawWidth p+1) (s.length/(rawWidth p+2)) s
  if rest = [] ∧ CanonicalDense cs then some (cs.length-1,ofDense cs) else none

theorem readPadded_degree {s : List PackedCell} {d : Nat} {f : (ZMod p)[X]}
    (h : readPadded s = some (d,f)) : f.natDegree = d := by
  unfold readPadded at h
  cases he : readCoeffsAt (p := p) (rawWidth p+1) (s.length/(rawWidth p+2)) s with
  | none => simp [he] at h
  | some a =>
    rcases a with ⟨cs,rest⟩
    by_cases hc : rest = [] ∧ CanonicalDense cs
    · simp [he,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ofDense_degree cs hc.2
    · simp [he,hc] at h

theorem readPadded_padded (cs : List (ZMod p)) (h : CanonicalDense cs) :
    readPadded (paddedCoefficients cs) = some (cs.length-1,ofDense cs) := by
  have hc : (paddedCoefficients cs).length/(rawWidth p+2) = cs.length := by
    rw [paddedCoefficients_length, Nat.mul_div_cancel_left _ (by omega)]
  have he := readCoeffs_padded cs []
  rw [List.append_nil] at he
  simp [readPadded, hc, he, h]

/-- Run the existing physical framer on the original raw cells. The
ruler is mounted as the known modulus word; ruler initialization and
the reference fuel calculation are not charged to this framer clock. -/
def frameRaw (p : Nat) (src : List Bool) : RawFramer × List Bool :=
  execute rawFramerTick (framingSteps (rawWidth p) (src.length/rawWidth p))
    (rawFramerInput src (canonicalBits (rawWidth p+1) p))

theorem frameRaw_coefficients (cs : List (ZMod p)) :
    frameRaw p (rawCoefficients cs) =
      (⟨.ready,⟨(rawCoefficients cs).reverse,[]⟩,⟨[],canonicalBits (rawWidth p+1) p⟩,
          ⟨[],paddedCoefficients cs⟩⟩,[]) := by
  have hc : (rawCoefficients cs).length/rawWidth p = cs.length := by
    rw [rawCoefficients_length, Nat.mul_div_cancel_left _ (rawWidth_pos p)]
  unfold frameRaw
  rw [hc]
  have h := rawFramingRun (rawWidth p) (cs.map rawWord) (canonicalBits (rawWidth p+1) p)
    (rawWidth_pos p) (canonicalBits_length _ _) (by
      intro bs hb
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      exact canonicalBits_length _ _)
  simpa only [rawCoefficients, paddedCoefficients, List.length_map] using h

/-- The ready output is taken from the executed framer, not a purported
decoded input supplied by the caller. The length guard and readout are
reference computations, not physical transitions. -/
def readRaw (src : List Bool) : Option (Nat × (ZMod p)[X]) :=
  if src.length % rawWidth p = 0 then
    let z := (frameRaw p src).1
    match z.phase with
    | .ready => readPadded z.output.rest
    | _ => none
  else none

theorem readRaw_coefficients (cs : List (ZMod p)) (h : CanonicalDense cs) :
    readRaw (rawCoefficients cs) = some (cs.length-1,ofDense cs) := by
  have hz : (rawCoefficients cs).length % rawWidth p = 0 := by
    rw [rawCoefficients_length, Nat.mul_mod_right]
  simp [readRaw, hz, frameRaw_coefficients, readPadded_padded cs h]

theorem readRaw_degree {src : List Bool} {d : Nat} {f : (ZMod p)[X]}
    (h : readRaw src = some (d,f)) : f.natDegree = d := by
  unfold readRaw at h
  split at h
  · dsimp only at h
    split at h <;> first | exact readPadded_degree h | contradiction
  · simp at h

/-- The canonical actual input view includes the top word, also for zero. -/
def encodeRaw (f : (ZMod p)[X]) : List Bool := rawCoefficients (dense f)

theorem readRaw_encode (f : (ZMod p)[X]) :
    readRaw (encodeRaw f) = some (f.natDegree,f) := by
  change readRaw (rawCoefficients (dense f)) = _
  rw [readRaw_coefficients (dense f) (canonical_dense f), ofDense_dense]
  simp [dense]

/-- Reference launch of the existing dispatcher with the actual recovered
polynomial. This does not lower the readout or the dispatcher to tape. -/
noncomputable def launchRaw
    (solve : ∀ h : (ZMod p)[X], h.Monic → CertifiedLeaves h) (src : List Bool) :
    Option (Nat × Option (PublicNonzeroOutput (ZMod p))) :=
  (readRaw src).map fun (d,f) => (d,factorPublicComposed solve f)

theorem launchRaw_encode
    (solve : ∀ h : (ZMod p)[X], h.Monic → CertifiedLeaves h) (f : (ZMod p)[X]) :
    launchRaw solve (encodeRaw f) = some (f.natDegree,factorPublicComposed solve f) := by
  simp [launchRaw, readRaw_encode]

end PrimeFieldFactorization.PublicFactorInputCodec
