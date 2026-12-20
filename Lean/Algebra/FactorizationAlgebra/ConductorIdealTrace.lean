import FactorizationAlgebra.ConductorPrincipalWords

namespace PrimeFieldFactorization.ConductorIdealTrace
open ConductorCMOrder ConductorPrincipalWords QuadraticConductorBatch
open scoped NumberField Pointwise

abbrev Two := IntPair × IntPair
def words (x : Two) : List IntPair := [x.1,x.2]

def addWord (x y : IntPair) : IntPair := (x.1+y.1, x.2+y.2)
def scaleWord (z : Int) (x : IntPair) : IntPair := (z*x.1,z*x.2)
def mulWord (T N : Nat) (x y : IntPair) : IntPair :=
  (x.1*y.1-(N : Int)*x.2*y.2, x.1*y.2+x.2*y.1+(T : Int)*x.2*y.2)

private theorem decode_pair (a : Nat) [Fact a.Prime] (ha : 3 < a) (x : IntPair) :
    decode a ha x = cmQuadraticEquiv a ha ⟨x.1,x.2⟩ := by
  change cmOrderEquiv a ha (intImage _ _ x) =
    cmOrderEquiv a ha ((polyEquiv _ _).symm ⟨x.1,x.2⟩)
  apply congrArg (cmOrderEquiv a ha)
  apply (polyEquiv _ _).injective
  rw [AlgEquiv.apply_symm_apply, polyEquiv_intImage]

private theorem decode_zero (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    decode a ha (0,0) = 0 := by
  rw [decode_pair]
  exact map_zero (cmQuadraticEquiv a ha)

private theorem decode_one (a : Nat) [Fact a.Prime] (ha : 3 < a) :
    decode a ha (1,0) = 1 := by
  rw [decode_pair]
  exact map_one (cmQuadraticEquiv a ha)

theorem decode_add (a : Nat) [Fact a.Prime] (ha : 3 < a) (x y : IntPair) :
    decode a ha (addWord x y) = decode a ha x + decode a ha y := by
  simp only [decode_pair, ← map_add]
  rfl

theorem decode_scale (a : Nat) [Fact a.Prime] (ha : 3 < a) (z : Int) (x : IntPair) :
    decode a ha (scaleWord z x) = (z : 𝓞 (RawCM a)) * decode a ha x := by
  simp only [decode_pair, ← map_intCast (cmQuadraticEquiv a ha) z, ← map_mul]
  congr 1
  apply QuadraticAlgebra.ext <;> simp [scaleWord]

theorem decode_mul (a : Nat) [Fact a.Prime] (ha : 3 < a) (x y : IntPair) :
    decode a ha (mulWord (wT a) (wN a) x y) = decode a ha x * decode a ha y := by
  simp only [decode_pair, ← map_mul]
  congr 1
  apply QuadraticAlgebra.ext
  · simp [mulWord]
    ring
  · simp [mulWord]

def combo : List IntPair → List Int → IntPair
  | x :: xs, z :: zs => addWord (scaleWord z x) (combo xs zs)
  | _, _ => (0,0)

/-- Every requested word is verified against the supplied full row of
integer coefficients. Both kinds of truncated transcript are rejected. -/
def checkIn (target : List IntPair) : List IntPair → List (List Int) → Bool
  | [], [] => true
  | x :: xs, z :: zs =>
    decide (z.length = target.length ∧ combo target z = x) && checkIn target xs zs
  | _, _ => false

def checkEq (xs ys : List IntPair) (xy yx : List (List Int)) : Bool :=
  checkIn ys xs xy && checkIn xs ys yx

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

def genSet (xs : List IntPair) : Set (𝓞 (RawCM a)) :=
  {z | ∃ x ∈ xs, decode a ha x = z}

noncomputable def genIdeal (xs : List IntPair) : Ideal (𝓞 (RawCM a)) :=
  Ideal.span (genSet ha xs)

private theorem mem_of_word {xs : List IntPair} {x : IntPair} (h : x ∈ xs) :
    decode a ha x ∈ genIdeal ha xs := Ideal.subset_span ⟨x,h,rfl⟩

private theorem combo_mem (I : Ideal (𝓞 (RawCM a))) (xs : List IntPair) (row : List Int)
    (h : ∀ x ∈ xs, decode a ha x ∈ I) : decode a ha (combo xs row) ∈ I := by
  induction xs generalizing row with
  | nil => simp [combo, decode_zero]
  | cons x xs ih =>
    cases row with
    | nil => simp [combo, decode_zero]
    | cons z zs =>
      rw [combo, decode_add, decode_scale]
      exact I.add_mem (I.mul_mem_left _ (h x (by simp))) (ih zs fun x hx => h x (by simp [hx]))

theorem checkIn_sound {xs ys : List IntPair} (cert : List (List Int))
    (h : checkIn ys xs cert = true) : genIdeal ha xs ≤ genIdeal ha ys := by
  apply Ideal.span_le.mpr
  rintro z ⟨x,hx,rfl⟩
  induction xs generalizing cert with
  | nil => simp at hx
  | cons t xs ih =>
    cases cert with
    | nil => simp [checkIn] at h
    | cons row rest =>
      have hh := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with he | he
      · subst t
        have hc := (of_decide_eq_true hh.1).2
        rw [← hc]
        exact combo_mem ha _ _ _ (fun x hx => mem_of_word ha hx)
      · exact ih rest hh.2 he

theorem checkEq_sound {xs ys : List IntPair} (xy yx : List (List Int))
    (h : checkEq xs ys xy yx = true) : genIdeal ha xs = genIdeal ha ys :=
  le_antisymm (checkIn_sound ha xy (Bool.and_eq_true_iff.mp h).1)
    (checkIn_sound ha yx (Bool.and_eq_true_iff.mp h).2)

def mulWords (T N : Nat) (xs ys : List IntPair) : List IntPair :=
  xs.flatMap fun x => ys.map fun y => mulWord T N x y

theorem genIdeal_mulWords (xs ys : List IntPair) :
    genIdeal ha (mulWords (wT a) (wN a) xs ys) = genIdeal ha xs * genIdeal ha ys := by
  unfold genIdeal
  rw [Ideal.span_mul_span]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Set.mem_mul.mpr ⟨decode a ha x, ⟨x,hx,rfl⟩, decode a ha y, ⟨y,hy,rfl⟩,
      (decode_mul a ha x y).symm⟩
  · intro h
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_mul.mp h
    exact ⟨mulWord (wT a) (wN a) x y, List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩, decode_mul a ha x y⟩

def oneWords : Two := ((1,0),(0,1))

theorem genIdeal_oneWords : genIdeal ha (words oneWords) = 1 := by
  rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
  simpa only [decode_one] using (mem_of_word ha (xs := words oneWords) (x := (1,0)) (by simp [words, oneWords]))

def principalWords (T N : Nat) (alpha : IntPair) : List IntPair :=
  [alpha,mulWord T N alpha (0,1)]

theorem genIdeal_principalWords (alpha : IntPair) :
    genIdeal ha (principalWords (wT a) (wN a) alpha) = Ideal.span {decode a ha alpha} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨x,hx,rfl⟩
    simp only [principalWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · rw [decode_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact mem_of_word ha (by simp [principalWords])

/-- A supplied product-and-normalization trace. Leaves are addresses of
fixed input bases; every claimed compression must pass exact word checks.
No certificate is trusted merely for having a reduced shape. -/
inductive Trace where
  | input (i : Nat)
  | unity
  | multiply (left right : Trace) (candidate : Two)
      (rawToCandidate candidateToRaw : List (List Int))

def replay (T N : Nat) (inputs : List Two) : Trace → Option Two
  | .input i => inputs[i]?
  | .unity => some oneWords
  | .multiply l r c a b => do
      let x ← replay T N inputs l
      let y ← replay T N inputs r
      if checkEq (mulWords T N (words x) (words y)) (words c) a b then some c else none

/-- Mathematical product of the actual ideals. Ignores all supplied
intermediate candidate bases and their certificates. -/
noncomputable def denote (inputs : List Two) : Trace → Option (Ideal (𝓞 (RawCM a)))
  | .input i => inputs[i]?.map (fun x => genIdeal ha (words x))
  | .unity => some 1
  | .multiply l r _ _ _ => do
      let x ← denote inputs l
      let y ← denote inputs r
      pure (x*y)

theorem replay_sound (inputs : List Two) (t : Trace) (out : Two)
    (h : replay (wT a) (wN a) inputs t = some out) :
    denote ha inputs t = some (genIdeal ha (words out)) := by
  induction t generalizing out with
  | input i => simp only [replay] at h; simp [denote, h]
  | unity =>
    simp only [replay, Option.some.injEq] at h
    subst out
    simp [denote, genIdeal_oneWords]
  | multiply l r cand xy yx ihl ihr =>
    cases hl : replay (wT a) (wN a) inputs l with
    | none => simp [replay, hl] at h
    | some x =>
      cases hr : replay (wT a) (wN a) inputs r with
      | none => simp [replay, hl, hr] at h
      | some y =>
        have hx := ihl x hl
        have hy := ihr y hr
        by_cases hc : checkEq (mulWords (wT a) (wN a) (words x) (words y)) (words cand) xy yx = true
        · have hs : cand = out := by simpa [replay, hl, hr, hc] using h
          subst out
          have hg := checkEq_sound ha xy yx hc
          rw [genIdeal_mulWords] at hg
          simp [denote, hx, hy, hg]
        · simp [replay, hl, hr, hc] at h

/-- Reject if the trace fails or if the actual product does not equal
the principal ideal of the given candidate. Successful replay uses two
integral word matrices, not an ideal-equality oracle. -/
def verifyPrincipal (T N : Nat) (inputs : List Two) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int)) : Bool :=
  match replay T N inputs t with
  | none => false
  | some out => checkEq (words out) (principalWords T N alpha) xy yx

theorem verifyPrincipal_sound (inputs : List Two) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int))
    (h : verifyPrincipal (wT a) (wN a) inputs t alpha xy yx = true) :
    denote ha inputs t = some (Ideal.span {decode a ha alpha}) := by
  cases ht : replay (wT a) (wN a) inputs t with
  | none => simp [verifyPrincipal,ht] at h
  | some out =>
    simp only [verifyPrincipal, ht] at h
    have hg := checkEq_sound ha xy yx h
    rw [genIdeal_principalWords] at hg
    rw [replay_sound ha inputs t out ht, hg]

/-- The arithmetic tree itself also authenticates the exponents and leaf
identities of the two supplied ideals. Equalities of arbitrary products
cannot be substituted for the intended basis or affine relation. -/
structure Counts where
  first : Nat
  second : Nat
  other : Nat
  deriving DecidableEq

def counts : Trace → Counts
  | .input 0 => ⟨1,0,0⟩
  | .input 1 => ⟨0,1,0⟩
  | .input (_+2) => ⟨0,0,1⟩
  | .unity => ⟨0,0,0⟩
  | .multiply l r _ _ _ =>
      let a := counts l
      let b := counts r
      ⟨a.first+b.first,a.second+b.second,a.other+b.other⟩

theorem denote_counts (I J : Two) (t : Trace) (h : (counts t).other = 0) :
    denote ha [I,J] t =
      some (genIdeal ha (words I)^(counts t).first * genIdeal ha (words J)^(counts t).second) := by
  induction t with
  | input i =>
    cases i with
    | zero => simp [counts, denote]
    | succ i =>
      cases i with
      | zero => simp [counts, denote]
      | succ i => simp [counts] at h
  | unity => simp [counts, denote]
  | multiply l r cand xy yx ihl ihr =>
    simp only [counts, Nat.add_eq_zero_iff] at h
    simp [denote, ihl h.1, ihr h.2, counts, pow_add]
    ac_rfl

/-- Verify a basis relation for the exact requested power of I. -/
def verifyBasis (T N : Nat) (I : Two) (r : Nat) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int)) : Bool :=
  decide (counts t = ⟨r,0,0⟩) && verifyPrincipal T N [I,oneWords] t alpha xy yx

theorem verifyBasis_sound (I : Two) (r : Nat) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int)) (h : verifyBasis (wT a) (wN a) I r t alpha xy yx = true) :
    Ideal.span {decode a ha alpha} = genIdeal ha (words I)^r := by
  have hh := Bool.and_eq_true_iff.mp h
  have hc : counts t = ⟨r,0,0⟩ := of_decide_eq_true hh.1
  have hn := denote_counts ha I oneWords t (by simp [hc])
  have hg := verifyPrincipal_sound ha [I,oneWords] t alpha xy yx hh.2
  rw [hg] at hn
  simpa [hc] using hn

/-- Verify the affine relation for the exact product P · barA^r. -/
def verifyAffine (T N : Nat) (P barA : Two) (r : Nat) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int)) : Bool :=
  decide (counts t = ⟨1,r,0⟩) && verifyPrincipal T N [P,barA] t alpha xy yx

theorem verifyAffine_sound (P barA : Two) (r : Nat) (t : Trace) (alpha : IntPair)
    (xy yx : List (List Int))
    (h : verifyAffine (wT a) (wN a) P barA r t alpha xy yx = true) :
    Ideal.span {decode a ha alpha} = genIdeal ha (words P) * genIdeal ha (words barA)^r := by
  have hh := Bool.and_eq_true_iff.mp h
  have hc : counts t = ⟨1,r,0⟩ := of_decide_eq_true hh.1
  have hn := denote_counts ha P barA t (by simp [hc])
  have hg := verifyPrincipal_sound ha [P,barA] t alpha xy yx hh.2
  rw [hg] at hn
  simpa [hc] using hn

private def sample : Trace :=
  .multiply (.input 0) (.input 0) ((4,0),(-2,1))
    [[1,0],[1,2],[1,2],[0,1]] [[1,0,0,0],[0,0,0,1]]

-- In the order of discriminant -7, (2,ω)^2 is generated by ω².
example : verifyPrincipal 1 2 [((2,0),(0,1))] sample (-2,1)
    [[-1,-1],[1,0]] [[0,1],[-1,-1]] = true := by decide
example : verifyPrincipal 1 2 [((2,0),(0,1))] sample (-2,1)
    [[-1,-1],[1,0]] [[0,1],[-1,0]] = false := by decide
example : verifyPrincipal 1 2 [] sample (-2,1)
    [[-1,-1],[1,0]] [[0,1],[-1,-1]] = false := by decide

example : verifyBasis 1 2 ((2,0),(0,1)) 2 sample (-2,1)
    [[-1,-1],[1,0]] [[0,1],[-1,-1]] = true := by decide
example : verifyBasis 1 2 ((2,0),(0,1)) 3 sample (-2,1)
    [[-1,-1],[1,0]] [[0,1],[-1,-1]] = false := by decide

end PrimeFieldFactorization.ConductorIdealTrace
