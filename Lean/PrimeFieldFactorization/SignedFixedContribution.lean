import PrimeFieldFactorization.RadixOutputWindow

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Finite carry control for a fixed signed interpolation coefficient.
Only the coefficient, not the length of the data, determines its size. -/
def fixedCarryRadius (c : Int) : Nat := c.natAbs+1

abbrev FixedSignedCarry (c : Int) := Fin (2*fixedCarryRadius c+1)

def fixedCarryValue {c : Int} (r : FixedSignedCarry c) : Int :=
  (r.val : Int) - (fixedCarryRadius c : Int)

def fixedCarryZero (c : Int) : FixedSignedCarry c :=
  ⟨fixedCarryRadius c,by omega⟩

private theorem fixedCarryZeroValue (c : Int) :
    fixedCarryValue (fixedCarryZero c) = 0 := by simp [fixedCarryValue,fixedCarryZero]

private theorem fixedCarryBounds {c : Int} (r : FixedSignedCarry c) :
    -(fixedCarryRadius c : Int) ≤ fixedCarryValue r ∧
    fixedCarryValue r ≤ (fixedCarryRadius c : Int) := by
  have H := r.isLt
  unfold fixedCarryValue
  omega

private def fixedCarryOf (c z : Int) (lo : -(fixedCarryRadius c : Int) ≤ z)
    (hi : z ≤ (fixedCarryRadius c : Int)) : FixedSignedCarry c :=
  ⟨(z+(fixedCarryRadius c : Int)).toNat,by omega⟩

private theorem fixedCarryOfValue (c z : Int) (lo : -(fixedCarryRadius c : Int) ≤ z)
    (hi : z ≤ (fixedCarryRadius c : Int)) : fixedCarryValue (fixedCarryOf c z lo hi) = z := by
  simp only [fixedCarryOf,fixedCarryValue]
  omega

private theorem coefficientBounds (c : Int) : -(c.natAbs : Int) ≤ c ∧ c ≤ (c.natAbs : Int) := by
  have H := Int.le_natAbs (a := -c)
  simp only [Int.natAbs_neg] at H
  exact ⟨by omega,Int.le_natAbs⟩

private def signedColumnRaw {c : Int} (r : FixedSignedCarry c) (a b : Bool) : Int :=
  fixedCarryValue r+(bitN a : Int)+(if b then c else 0)

private theorem signedHalfBounds {c : Int} (r : FixedSignedCarry c) (a b : Bool) :
    -(fixedCarryRadius c : Int) ≤ signedColumnRaw r a b / 2 ∧
    signedColumnRaw r a b / 2 ≤ (fixedCarryRadius c : Int) := by
  have H := fixedCarryBounds r
  have C := coefficientBounds c
  have B : bitN a ≤ 1 := by cases a <;> decide
  cases b <;> simp only [signedColumnRaw,↓reduceIte,Bool.false_eq_true] <;>
    unfold fixedCarryRadius at * <;> omega

/-- One finite-control entry: add the chosen constant or zero to the
current accumulator bit and bounded carry. Division here is a shift
by one on the fixed finite control interval, not a division of a word
on a tape. -/
def fixedSignedColumn {c : Int} (r : FixedSignedCarry c) (a b : Bool) :
    Bool × FixedSignedCarry c :=
  let v := signedColumnRaw r a b
  let half := v / 2
  (decide (v-2*half = 1),fixedCarryOf c half (signedHalfBounds r a b).1 (signedHalfBounds r a b).2)

theorem fixedSignedColumnValue {c : Int} (r : FixedSignedCarry c) (a b : Bool) :
    let z := fixedSignedColumn r a b
    (bitN z.1 : Int) + 2*fixedCarryValue z.2 = fixedCarryValue r+(bitN a : Int)+c*(bitN b : Int) := by
  let v := signedColumnRaw r a b
  have V : v = fixedCarryValue r+(bitN a : Int)+c*(bitN b : Int) := by cases b <;> simp [v,signedColumnRaw,bitN]
  change (bitN (decide (v-2*(v/2) = 1)) : Int) +
    2*fixedCarryValue (fixedCarryOf c (v/2) (signedHalfBounds r a b).1 (signedHalfBounds r a b).2) = _
  rw [fixedCarryOfValue,← V]
  by_cases P : v-2*(v/2) = 1 <;> simp [P,bitN] <;> omega

def fixedSignedScan {c : Int} : List Bool → List Bool → FixedSignedCarry c →
    List Bool × FixedSignedCarry c
  | [],_,r => ([],r)
  | a::as,bs,r =>
    let z := fixedSignedColumn r a (bs.headD false)
    let t := fixedSignedScan as bs.tail z.2
    (z.1::t.1,t.2)

private theorem fixedSignedScanLength {c : Int} (as bs : List Bool) (r : FixedSignedCarry c) :
    (fixedSignedScan as bs r).1.length = as.length := by
  induction as generalizing bs r with
  | nil => rfl
  | cons a as ih => simp only [fixedSignedScan,List.length_cons,ih]

private def wordInt (bs : List Bool) : Int := (represented id bs : Int)

private theorem wordIntCons (b : Bool) (bs : List Bool) :
    wordInt (b::bs) = (bitN b : Int)+2*wordInt bs := by
  simp [wordInt,represented,Int.natCast_add,Int.natCast_mul]

private theorem wordIntTakeStep (bs : List Bool) (w : Nat) :
    wordInt (bs.take (w+1)) = (bitN (bs.headD false) : Int)+2*wordInt (bs.tail.take w) := by
  cases bs <;> simp [wordInt,represented,bitN,Int.natCast_add,Int.natCast_mul]

/-- Whole-word bit-column identity before interpreting the modular
word as a signed integer. -/
theorem fixedSignedScanValue {c : Int} (as bs : List Bool) (r : FixedSignedCarry c) :
    let z := fixedSignedScan as bs r
    wordInt z.1 + (2 : Int)^as.length*fixedCarryValue z.2 =
      wordInt as + c*wordInt (bs.take as.length)+fixedCarryValue r := by
  induction as generalizing bs r with
  | nil => simp [fixedSignedScan,wordInt,represented]
  | cons a as ih =>
    let z := fixedSignedColumn r a (bs.headD false)
    let u := fixedSignedScan as bs.tail z.2
    have H := ih bs.tail z.2
    have C := fixedSignedColumnValue r a (bs.headD false)
    change wordInt u.1 + 2^as.length*fixedCarryValue u.2 =
      wordInt as+c*wordInt (bs.tail.take as.length)+fixedCarryValue z.2 at H
    change (bitN z.1 : Int) + 2*fixedCarryValue z.2 =
      fixedCarryValue r+(bitN a : Int)+c*(bitN (bs.headD false) : Int) at C
    change wordInt (z.1::u.1)+2^(as.length+1)*fixedCarryValue u.2 =
      wordInt (a::as)+c*wordInt (bs.take (as.length+1))+fixedCarryValue r
    rw [wordIntCons,wordIntCons,wordIntTakeStep]
    have K (a : Int) : (2:Int)^(as.length+1)*a = 2*(2^as.length*a) := by
      rw [Int.pow_succ,Int.mul_comm (2^as.length) 2,Int.mul_assoc]
    rw [K,Int.add_assoc (bitN z.1 : Int),← Int.mul_add 2 (wordInt u.1),H]
    simp only [Int.mul_add]
    rw [← Int.mul_assoc c 2,Int.mul_comm c 2,Int.mul_assoc]
    omega

inductive SignedContributionPhase (c : Int) where
  | scan (carry : FixedSignedCarry c)
  | back | ready

structure SignedContributionState (c : Int) where
  phase : SignedContributionPhase c
  accumulator : WordHead
  delay : WordHead
  sample : WordHead

private def readDelayed (delay sample : WordHead) : Bool × WordHead × WordHead :=
  match delay.rest with
  | x::xs => (false,delay.advance x xs,sample)
  | [] =>
    match sample.rest with
    | b::bs => (b,delay,sample.advance b bs)
    | [] => (false,delay,sample)

private def stepLeft (h : WordHead) : WordHead :=
  match h.past with
  | [] => h
  | b::bs => ⟨bs,b::h.rest⟩

/-- In-place signed multiply-add by the fixed constant. A marked delay
supplies zeros without writing any sample padding. Only the current
accumulator bit is overwritten in the forward pass. The return pass
rewinds all heads on their actual already-mounted buffers. -/
def fixedContributionTick {c : Int} (s : SignedContributionState c) :
    SignedContributionState c × List Bool :=
  match s.phase with
  | .scan r =>
    match s.accumulator.rest with
    | [] => ({s with phase := .back},[])
    | a::as =>
      let y := readDelayed s.delay s.sample
      let z := fixedSignedColumn r a y.1
      (⟨.scan z.2,⟨z.1::s.accumulator.past,as⟩,y.2.1,y.2.2⟩,[])
  | .back =>
    match s.accumulator.past with
    | [] => ({s with phase := .ready},[])
    | _::_ => (⟨.back,stepLeft s.accumulator,stepLeft s.delay,stepLeft s.sample⟩,[])
  | .ready => (s,[])

private def afterSpan (xs : List Bool) (n : Nat) (pre : List Bool) : WordHead :=
  ⟨(xs.take n).reverse++pre,xs.drop n⟩

private theorem forwardRun {c : Int} (as ds ys pre dp yp : List Bool) (r : FixedSignedCarry c) :
    let z := fixedSignedScan as (List.replicate ds.length false++ys) r
    execute fixedContributionTick (as.length+1) ⟨.scan r,⟨pre,as⟩,⟨dp,ds⟩,⟨yp,ys⟩⟩ =
      (⟨.back,⟨z.1.reverse++pre,[]⟩,afterSpan ds as.length dp,
        afterSpan ys (as.length-ds.length) yp⟩,[]) := by
  induction as generalizing ds ys pre dp yp r with
  | nil => simp [fixedContributionTick,afterSpan,fixedSignedScan,execute]
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    cases ds with
    | cons d ds =>
      simp only [fixedContributionTick,readDelayed,WordHead.advance,List.nil_append]
      rw [ih ds ys ((fixedSignedColumn r a false).1::pre) (d::dp) yp (fixedSignedColumn r a false).2]
      simp [afterSpan,List.replicate_succ,fixedSignedScan,List.reverse_cons,List.append_assoc]
    | nil =>
      cases ys with
      | nil =>
        simp only [fixedContributionTick,readDelayed,List.nil_append]
        rw [ih [] [] ((fixedSignedColumn r a false).1::pre) dp yp (fixedSignedColumn r a false).2]
        simp [afterSpan,fixedSignedScan,List.reverse_cons,List.append_assoc]
      | cons b bs =>
        simp only [fixedContributionTick,readDelayed,WordHead.advance,List.nil_append]
        rw [ih [] bs ((fixedSignedColumn r a b).1::pre) dp (b::yp) (fixedSignedColumn r a b).2]
        simp [afterSpan,fixedSignedScan,List.reverse_cons,List.append_assoc]

private def afterReturn (n : Nat) (h : WordHead) : WordHead :=
  ⟨h.past.drop n,(h.past.take n).reverse++h.rest⟩

private theorem returnStep (n : Nat) (h : WordHead) :
    afterReturn n (stepLeft h) = afterReturn (n+1) h := by
  obtain ⟨p,r⟩ := h
  cases p <;> simp [afterReturn,stepLeft,List.reverse_cons,List.append_assoc]

private theorem backRun {c : Int} (ps rs : List Bool) (delay sample : WordHead) :
    execute (fixedContributionTick (c := c)) (ps.length+1) ⟨.back,⟨ps,rs⟩,delay,sample⟩ =
      (⟨.ready,⟨[],ps.reverse++rs⟩,afterReturn ps.length delay,afterReturn ps.length sample⟩,[]) := by
  induction ps generalizing rs delay sample with
  | nil => cases delay; cases sample; rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [fixedContributionTick,show stepLeft ⟨x::xs,rs⟩ = ⟨xs,x::rs⟩ from rfl,List.nil_append]
    rw [ih (x::rs) (stepLeft delay) (stepLeft sample),returnStep,returnStep]
    simp [List.reverse_cons,List.append_assoc]

private theorem returnSpan (n steps : Nat) (xs : List Bool) (H : n ≤ steps) :
    afterReturn steps (afterSpan xs n []) = ⟨[],xs⟩ := by
  have K : (xs.take n).reverse.length ≤ steps := by
    rw [List.length_reverse]
    exact Nat.le_trans (List.length_take_le _ _) H
  simp [afterReturn,afterSpan,List.take_of_length_le K,List.drop_eq_nil_of_le K]

/-- The arithmetic bound interprets the accumulator as fixed-width
two's complement. The top bit is identified by its numerical threshold,
not by scanning or charging another pass. -/
def signedWordValue (bits : List Bool) : Int :=
  if wordInt bits < (2:Int)^(bits.length-1) then wordInt bits
  else wordInt bits-(2:Int)^bits.length

theorem signedWordNonnegative (bits : List Bool) (h : 0 ≤ signedWordValue bits) :
    signedWordValue bits = represented id bits := by
  by_cases E : wordInt bits < (2:Int)^(bits.length-1)
  · change (if wordInt bits < (2:Int)^(bits.length-1) then wordInt bits
        else wordInt bits-(2:Int)^bits.length) = wordInt bits
    simp [E]
  · have R : wordInt bits < (2:Int)^bits.length := by
      unfold wordInt; exact_mod_cast represented_lt id bits
    simp only [signedWordValue,E,↓reduceIte] at h
    omega

private theorem wordIntBounds (bits : List Bool) :
    0 ≤ wordInt bits ∧ wordInt bits < (2:Int)^bits.length := by
  refine ⟨Int.natCast_nonneg _,?_⟩
  unfold wordInt
  exact_mod_cast represented_lt id bits

private theorem signedWordMod (bits : List Bool) :
    signedWordValue bits % (2:Int)^bits.length = wordInt bits % (2:Int)^bits.length := by
  unfold signedWordValue
  split
  · rfl
  · rw [Int.sub_eq_add_neg,show -(2:Int)^bits.length = (2:Int)^bits.length*(-1) by simp,
      Int.add_mul_emod_self_left]

private theorem signedOfRange (u : List Bool) (value : Int) (L : 0 < u.length)
    (lo : -((2:Int)^(u.length-1)) ≤ value) (hi : value < (2:Int)^(u.length-1))
    (V : wordInt u = value % (2:Int)^u.length) : signedWordValue u = value := by
  let h : Int := 2^(u.length-1)
  let m : Int := 2^u.length
  have HM : m = 2*h := by
    have I : u.length = (u.length-1)+1 := by omega
    calc
      m = (2:Int)^((u.length-1)+1) := congrArg (fun n : Nat => (2:Int)^n) I
      _ = 2*h := by rw [Int.pow_succ,Int.mul_comm]
  change -h ≤ value at lo
  change value < h at hi
  change wordInt u = value % m at V
  change (if wordInt u < h then wordInt u else wordInt u - m) = _
  by_cases N : 0 ≤ value
  · have E := Int.emod_eq_of_lt N (show value < m by omega)
    rw [V,E,ite_eq_left hi]
  · have P : 0 ≤ value+m := by omega
    have Q : value+m < m := by omega
    have E : value%m = value+m := by
      have A : (value+m)%m = value%m := by simp
      rw [← A,Int.emod_eq_of_lt P Q]
    rw [V,E,ite_eq_right (by omega)]
    omega

private theorem rawConcat (as bs : List Bool) :
    wordInt (as++bs) = wordInt as + (2:Int)^as.length*wordInt bs := by
  induction as with
  | nil => simp [wordInt,represented]
  | cons a as ih =>
    simp only [List.cons_append,List.length_cons,wordIntCons,ih,Int.pow_succ]
    rw [Int.mul_add,Int.mul_comm (2^as.length) 2,Int.mul_assoc]
    omega

private theorem zeroPad (n : Nat) : wordInt (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,wordIntCons,ih,bitN]

theorem signedZeroBits (n : Nat) : signedWordValue (List.replicate n false) = 0 := by
  unfold signedWordValue
  rw [zeroPad]
  have P : 0 < (2:Int)^((List.replicate n false).length-1) :=
    Int.pow_pos (by decide)
  rw [ite_eq_left P]

def fixedContributionInput (c : Int) (acc delay sample : List Bool) : SignedContributionState c :=
  ⟨.scan (fixedCarryZero c),⟨[],acc⟩,⟨[],delay⟩,⟨[],sample⟩⟩

/-- One complete mounted contribution on the actual working accumulator.
For the indicated signed range the result is an integer equality, not
just congruence modulo the word width. Both source heads are restored.
Every transition is charged, including the return pass. -/
theorem mountedSignedContribution (c : Int) (acc delay sample : List Bool)
    (L : 0 < acc.length) (Space : delay.length+sample.length ≤ acc.length)
    (lo : -((2:Int)^(acc.length-1)) ≤
      signedWordValue acc+c*(represented id sample : Int)*2^delay.length)
    (hi : signedWordValue acc+c*(represented id sample : Int)*2^delay.length <
      (2:Int)^(acc.length-1)) :
    ∃ result : List Bool, result.length = acc.length ∧
      signedWordValue result = signedWordValue acc+c*(represented id sample : Int)*2^delay.length ∧
      execute fixedContributionTick (2*acc.length+2) (fixedContributionInput c acc delay sample) =
        (⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩,[]) := by
  let z := fixedSignedScan acc (List.replicate delay.length false++sample) (fixedCarryZero c)
  let m : Int := 2^acc.length
  let addend : Int := c*(represented id sample : Int)*2^delay.length
  have ZL : z.1.length = acc.length := fixedSignedScanLength _ _ _
  have P := fixedSignedScanValue acc (List.replicate delay.length false++sample) (fixedCarryZero c)
  change wordInt z.1+m*fixedCarryValue z.2 =
    wordInt acc+c*wordInt ((List.replicate delay.length false++sample).take acc.length)+
      fixedCarryValue (fixedCarryZero c) at P
  have All : (List.replicate delay.length false++sample).length ≤ acc.length := by simpa using Space
  rw [List.take_of_length_le All,rawConcat,zeroPad,List.length_replicate,Int.zero_add,fixedCarryZeroValue,
    Int.add_zero] at P
  have Q : wordInt z.1+m*fixedCarryValue z.2 = wordInt acc+addend := by
    unfold addend wordInt at *
    rw [Int.mul_comm (2^delay.length) (represented id sample : Int),← Int.mul_assoc] at P
    exact P
  have Mod : wordInt z.1 = (signedWordValue acc+addend)%m := by
    have J := congrArg (fun x : Int => x%m) Q
    simp only [Int.add_mul_emod_self_left] at J
    have Z := (wordIntBounds z.1)
    rw [ZL] at Z
    have Zhi : wordInt z.1 < m := Z.2
    rw [Int.emod_eq_of_lt Z.1 Zhi] at J
    exact J.trans (Int.add_emod_eq_add_emod_right addend (signedWordMod acc).symm)
  refine ⟨z.1,ZL,?_ ,?_⟩
  · apply signedOfRange z.1 (signedWordValue acc+addend)
    · simpa only [ZL] using L
    · simpa only [ZL,addend] using lo
    · simpa only [ZL,addend] using hi
    · simpa only [ZL,m] using Mod
  · rw [fixedContributionInput,show 2*acc.length+2 = (acc.length+1)+(acc.length+1) by omega,
      execute_add,forwardRun]
    simp only [List.append_nil]
    let a := afterSpan delay acc.length []
    let b := afterSpan sample (acc.length-delay.length) []
    change ((execute fixedContributionTick (acc.length+1) ⟨.back,⟨z.1.reverse,[]⟩,a,b⟩).1,
      []++(execute fixedContributionTick (acc.length+1) ⟨.back,⟨z.1.reverse,[]⟩,a,b⟩).2) = _
    have B := backRun (c := c) z.1.reverse [] a b
    simp only [List.length_reverse,ZL,List.reverse_reverse,List.append_nil,a,b,
      returnSpan _ _ delay (Nat.le_refl _),returnSpan _ _ sample (Nat.sub_le _ _)] at B
    rw [B]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape
