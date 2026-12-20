import FactorizationAlgebra.ConductorIdealTrace

namespace PrimeFieldFactorization.ConductorIdealPower

open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace
  QuadraticConductorBatch

/-- The four raw products at a stage have this local coefficient-growth
bound if both input basis words are bounded by H. The independently
supplied compressed bases and combination coefficients have no claimed
size bound; this is not a bit-cost statement. -/
theorem rawWord_bound (T N H : Nat) (x y : IntPair)
    (hx : x.1.natAbs ≤ H ∧ x.2.natAbs ≤ H)
    (hy : y.1.natAbs ≤ H ∧ y.2.natAbs ≤ H) :
    (mulWord T N x y).1.natAbs ≤ (1+N)*(H*H) ∧
      (mulWord T N x y).2.natAbs ≤ (2+T)*(H*H) := by
  constructor
  · change (x.1*y.1-(N : Int)*x.2*y.2).natAbs ≤ _
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.1)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx.2 hy.2))
  · change (x.1*y.2+x.2*y.1+(T : Int)*x.2*y.2).natAbs ≤ _
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (Int.natAbs_add_le _ _) (Nat.le_refl _) |>.trans ?_)
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc, Nat.add_mul, two_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx.2 hy.2))

/-- A rank-two compression certificate for one product. Its integer
coefficients are supplied and checked exactly; width is not bounded. -/
structure Receipt where
  proposed : Two
  rawToProposed : List (List Int)
  proposedToRaw : List (List Int)

structure ReplayState where
  current : Two
  remaining : List Receipt

/-- One tested product starts with four computed words and consumes
one receipt. The previous state is not replayed to calculate a square. -/
def useReceipt (T N : Nat) (x y : Two) : List Receipt → Option ReplayState
  | [] => none
  | r :: rs =>
    if checkEq (mulWords T N (words x) (words y)) (words r.proposed)
        r.rawToProposed r.proposedToRaw
    then some ⟨r.proposed,rs⟩ else none

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

theorem useReceipt_sound (x y : Two) (rs : List Receipt) (out : ReplayState)
    (h : useReceipt (wT a) (wN a) x y rs = some out) :
    genIdeal ha (words out.current) = genIdeal ha (words x)*genIdeal ha (words y) ∧
      rs.length = out.remaining.length+1 := by
  cases rs with
  | nil => simp [useReceipt] at h
  | cons r rs =>
    by_cases hc : checkEq (mulWords (wT a) (wN a) (words x) (words y)) (words r.proposed)
        r.rawToProposed r.proposedToRaw = true
    · have he : (⟨r.proposed,rs⟩ : ReplayState) = out := by
        simpa [useReceipt, hc] using h
      subst out
      have hh := checkEq_sound ha _ _ hc
      rw [genIdeal_mulWords] at hh
      exact ⟨hh.symm, by simp⟩
    · simp [useReceipt,hc] at h

/-- Number of arithmetic-compression stages in a binary replay. Zero and
one require none; each later bit uses a square plus one product iff set. -/
def stages : Nat → Nat :=
  Nat.binaryRecFromOne 0 0 fun bit _ _ n => n + (if bit then 2 else 1)

theorem stages_le (n : Nat) : stages n ≤ 2*n.log2 := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp [stages]
  | one => simp [stages]
  | bit bit n h ih =>
    have hlog : (Nat.bit bit n).log2 = n.log2+1 := by
      have h' : Nat.bit bit n >>> 1 ≠ 0 := by
        simpa only [Nat.bit_shiftRight_one] using h
      rw [Nat.log2_eq_succ_log2_shiftRight h', Nat.bit_shiftRight_one]
    rw [hlog]
    simp only [stages, Nat.binaryRecFromOne_eq _ _ h] at *
    cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Replay the binary chain on one branch only, with one shared previous
result for a squaring and no duplication of its certificate history. -/
def powAux (T N : Nat) (base : Two) : Nat → List Receipt → Option ReplayState :=
  Nat.binaryRecFromOne (fun rs => some ⟨oneWords,rs⟩) (fun rs => some ⟨base,rs⟩)
    (fun bit _ _ go rs => do
      let x ← go rs
      let sq ← useReceipt T N x.current x.current x.remaining
      if bit then useReceipt T N sq.current base sq.remaining else some sq)

theorem powAux_sound (base : Two) (n : Nat) (rs : List Receipt) (out : ReplayState)
    (h : powAux (wT a) (wN a) base n rs = some out) :
    genIdeal ha (words out.current) = genIdeal ha (words base)^n ∧
      rs.length = out.remaining.length + stages n := by
  induction n using Nat.binaryRecFromOne generalizing rs out with
  | zero =>
    simp only [powAux, Nat.binaryRecFromOne_zero, Option.some.injEq] at h
    cases h
    simp [stages, genIdeal_oneWords]
  | one =>
    simp only [powAux, Nat.binaryRecFromOne_one, Option.some.injEq] at h
    cases h
    simp [stages]
  | bit bit n hn ih =>
    rw [powAux, Nat.binaryRecFromOne_eq _ _ hn] at h
    change (do
      let x ← powAux (wT a) (wN a) base n rs
      let sq ← useReceipt (wT a) (wN a) x.current x.current x.remaining
      if bit then useReceipt (wT a) (wN a) sq.current base sq.remaining else some sq) = some out at h
    cases hx : powAux (wT a) (wN a) base n rs with
    | none => simp [hx] at h
    | some x =>
      obtain ⟨hxi,hxl⟩ := ih rs x hx
      cases hsq : useReceipt (wT a) (wN a) x.current x.current x.remaining with
      | none => simp [hx,hsq] at h
      | some sq =>
        obtain ⟨hsi,hsl⟩ := useReceipt_sound ha x.current x.current x.remaining sq hsq
        cases bit
        · have e : sq = out := by simpa [hx,hsq] using h
          subst out
          constructor
          · rw [hsi, hxi, Nat.bit_false_apply, two_mul, pow_add]
          · rw [stages, Nat.binaryRecFromOne_eq _ _ hn]
            simp only [Bool.false_eq_true, ite_false]
            change rs.length = sq.remaining.length + (stages n+1)
            omega
        · have hf : useReceipt (wT a) (wN a) sq.current base sq.remaining = some out := by
            simpa [hx,hsq] using h
          obtain ⟨hoi,hol⟩ := useReceipt_sound ha sq.current base sq.remaining out hf
          constructor
          · rw [hoi, hsi, hxi, Nat.bit_true_apply, two_mul, pow_succ, pow_add]
          · rw [stages, Nat.binaryRecFromOne_eq _ _ hn]
            simp only [ite_true]
            change rs.length = out.remaining.length + (stages n+2)
            omega

/-- Complete prescribed power. Reject both a short certificate list and
any unused suffix, even at zero or one. -/
def powerReplay (T N : Nat) (base : Two) (n : Nat) (rs : List Receipt) : Option Two := do
  let out ← powAux T N base n rs
  if out.remaining.isEmpty then some out.current else none

theorem powerReplay_sound (base : Two) (n : Nat) (rs : List Receipt) (out : Two)
    (h : powerReplay (wT a) (wN a) base n rs = some out) :
    genIdeal ha (words out) = genIdeal ha (words base)^n ∧
      rs.length = stages n ∧ rs.length ≤ 2*n.log2 := by
  cases hp : powAux (wT a) (wN a) base n rs with
  | none => simp [powerReplay,hp] at h
  | some p =>
    obtain ⟨hr, hp'⟩ : p.remaining = [] ∧ p.current = out := by
      simpa [powerReplay,hp] using h
    obtain ⟨hi,hl⟩ := powAux_sound ha base n rs p hp
    simp [hr] at hl
    subst out
    exact ⟨hi, hl, hl ▸ stages_le n⟩

/-- Complete prescribed affine product: the shared power followed by
exactly one certified multiplication by P. -/
def affineReplay (T N : Nat) (P barA : Two) (n : Nat) (rs : List Receipt) :
    Option Two := do
  let x ← powAux T N barA n rs
  let y ← useReceipt T N P x.current x.remaining
  if y.remaining.isEmpty then some y.current else none

theorem affineReplay_sound (P barA : Two) (n : Nat) (rs : List Receipt) (out : Two)
    (h : affineReplay (wT a) (wN a) P barA n rs = some out) :
    genIdeal ha (words out) = genIdeal ha (words P)*genIdeal ha (words barA)^n ∧
      rs.length = stages n+1 ∧ rs.length ≤ 2*n.log2+1 := by
  cases hp : powAux (wT a) (wN a) barA n rs with
  | none => simp [affineReplay,hp] at h
  | some p =>
    cases hg : useReceipt (wT a) (wN a) P p.current p.remaining with
    | none => simp [affineReplay,hp,hg] at h
    | some v =>
      obtain ⟨hr, ht⟩ : v.remaining = [] ∧ v.current = out := by
        simpa [affineReplay,hp,hg] using h
      obtain ⟨hi,hl⟩ := powAux_sound ha barA n rs p hp
      obtain ⟨hj,hm⟩ := useReceipt_sound ha P p.current p.remaining v hg
      simp [hr] at hm
      have hk := stages_le n
      subst out
      exact ⟨by rw [hj,hi], by omega, by omega⟩

/-- The final principal comparison is separate from the multiplication
stage count; neither stage count includes costs of bit arithmetic,
coefficient growth, or finding compression certificates. -/
def verifyBasisBinary (T N : Nat) (I : Two) (r : Nat) (rs : List Receipt) (alpha : IntPair)
    (xy yx : List (List Int)) : Bool :=
  match powerReplay T N I r rs with
  | none => false
  | some out => checkEq (words out) (principalWords T N alpha) xy yx

def verifyAffineBinary (T N : Nat) (P barA : Two) (r : Nat) (rs : List Receipt)
    (alpha : IntPair) (xy yx : List (List Int)) : Bool :=
  match affineReplay T N P barA r rs with
  | none => false
  | some out => checkEq (words out) (principalWords T N alpha) xy yx

theorem verifyBasisBinary_sound (I : Two) (r : Nat) (rs : List Receipt) (alpha : IntPair)
    (xy yx : List (List Int))
    (h : verifyBasisBinary (wT a) (wN a) I r rs alpha xy yx = true) :
    Ideal.span {decode a ha alpha} = genIdeal ha (words I)^r ∧ rs.length ≤ 2*r.log2 := by
  cases he : powerReplay (wT a) (wN a) I r rs with
  | none => simp [verifyBasisBinary,he] at h
  | some out =>
    simp only [verifyBasisBinary, he] at h
    obtain ⟨hi,_,hb⟩ := powerReplay_sound ha I r rs out he
    have hg := checkEq_sound ha xy yx h
    rw [genIdeal_principalWords, hi] at hg
    exact ⟨hg.symm,hb⟩

theorem verifyAffineBinary_sound (P barA : Two) (r : Nat) (rs : List Receipt)
    (alpha : IntPair) (xy yx : List (List Int))
    (h : verifyAffineBinary (wT a) (wN a) P barA r rs alpha xy yx = true) :
    Ideal.span {decode a ha alpha} = genIdeal ha (words P)*genIdeal ha (words barA)^r ∧
      rs.length ≤ 2*r.log2+1 := by
  cases he : affineReplay (wT a) (wN a) P barA r rs with
  | none => simp [verifyAffineBinary,he] at h
  | some out =>
    simp only [verifyAffineBinary, he] at h
    obtain ⟨hi,_,hb⟩ := affineReplay_sound ha P barA r rs out he
    have hg := checkEq_sound ha xy yx h
    rw [genIdeal_principalWords, hi] at hg
    exact ⟨hg.symm,hb⟩

private def square1 : Receipt := ⟨((4,0),(-2,1)),
  [[1,0],[1,2],[1,2],[0,1]], [[1,0,0,0],[0,0,0,1]]⟩
private def square2 : Receipt := ⟨((16,0),(10,1)),
  [[1,0],[-3,4],[-3,4],[2,-3]], [[1,0,0,0],[1,1,0,1]]⟩
private def timesBase : Receipt := ⟨((8,0),(2,1)),
  [[1,0],[-1,4],[-1,2],[0,-1]], [[1,0,0,0],[0,0,0,-1]]⟩
private def affineLast : Receipt := ⟨((8,0),(2,1)),
  [[1,0],[-1,2],[-1,4],[0,-1]], [[1,0,0,0],[0,0,0,-1]]⟩
-- Two checked squarings instead of three copied multiplications.
example : verifyBasisBinary 1 2 ((2,0),(0,1)) 4 [square1,square2] (2,-3)
    [[-1,3],[-1,2]] [[2,-3],[1,-1]] = true := by decide
example : verifyBasisBinary 1 2 ((2,0),(0,1)) 4 [square1] (2,-3)
    [[-1,3],[-1,2]] [[2,-3],[1,-1]] = false := by decide
example : verifyBasisBinary 1 2 ((2,0),(0,1)) 4 [square1,square2,square2] (2,-3)
    [[-1,3],[-1,2]] [[2,-3],[1,-1]] = false := by decide
example : powerReplay 1 2 ((2,0),(0,1)) 0 [] = some ((1,0),(0,1)) := by decide

-- A set bit consumes an additional multiply-by-base certificate.
example : verifyBasisBinary 1 2 ((2,0),(0,1)) 3 [square1,timesBase] (-2,-1)
    [[-3,1],[-1,0]] [[0,-1],[1,-3]] = true := by decide
example : verifyAffineBinary 1 2 ((2,0),(0,1)) ((2,0),(0,1)) 2
    [square1,affineLast] (-2,-1) [[-3,1],[-1,0]] [[0,-1],[1,-3]] = true := by decide

end PrimeFieldFactorization.ConductorIdealPower
