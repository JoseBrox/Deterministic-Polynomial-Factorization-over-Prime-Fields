import PrimeFieldFactorization.ReciprocalBlockReduction
import PrimeFieldFactorization.LocalWorkspaceErase

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- A column of binary long division. For a fixed positive divisor, both
the residual state and the argument to the test/subtraction are bounded
independently of input word width; this is a finite-control table, not a
per-bit call to host division. -/
def fixedDivisorColumn (d : Nat) (r : Fin d) (b : Bool) : Fin d × Bool :=
  let v := 2*r.val + bitN b
  if hv : d ≤ v then
    (⟨v-d,by
      have H := r.isLt
      have B : bitN b ≤ 1 := by cases b <;> decide
      unfold v at *
      omega⟩,true)
  else
    (⟨v,Nat.lt_of_not_ge hv⟩,false)

theorem fixedDivisorColumnValue (d : Nat) (r : Fin d) (b : Bool) :
    let a := fixedDivisorColumn d r b
    a.1.val + d*bitN a.2 = 2*r.val + bitN b := by
  unfold fixedDivisorColumn
  dsimp only
  split
  · rename_i h
    change 2*r.val+bitN b-d+d*1 = 2*r.val+bitN b
    rw [Nat.mul_one]
    exact Nat.sub_add_cancel h
  · simp [bitN]

/-- Specification view of scanning bits from most significant to least.
The physical implementation below never reverses or spills a word in
a single transition. -/
def fixedDivisorScan (d : Nat) : List Bool → Fin d → List Bool × Fin d
  | [],r => ([],r)
  | b::bs,r =>
    let z := fixedDivisorColumn d r b
    let j := fixedDivisorScan d bs z.1
    (z.2::j.1,j.2)

private theorem scanLength (d : Nat) (bits : List Bool) (r : Fin d) :
    (fixedDivisorScan d bits r).1.length = bits.length := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih => simp only [fixedDivisorScan,List.length_cons,ih]

private theorem rawConcat (xs ys : List Bool) :
    represented id (xs++ys) = represented id xs + 2^xs.length*represented id ys := by
  induction xs with
  | nil => simp [represented]
  | cons a as ih =>
    simp only [List.cons_append,List.length_cons,represented,ih,Nat.pow_succ]
    rw [Nat.mul_add,Nat.mul_comm (2^as.length) 2,Nat.mul_assoc]
    omega

private def mostSignificantValue (bs : List Bool) := represented id bs.reverse

private theorem msCons (b : Bool) (bs : List Bool) :
    mostSignificantValue (b::bs) = mostSignificantValue bs + 2^bs.length*bitN b := by
  simp [mostSignificantValue,List.reverse_cons,rawConcat,represented]

theorem fixedDivisorScanValue (d : Nat) (bits : List Bool) (r : Fin d) :
    let ans := fixedDivisorScan d bits r
    d*mostSignificantValue ans.1 + ans.2.val =
      2^bits.length*r.val + mostSignificantValue bits := by
  induction bits generalizing r with
  | nil => simp [fixedDivisorScan,mostSignificantValue,represented]
  | cons b bs ih =>
    let z := fixedDivisorColumn d r b
    let v := fixedDivisorScan d bs z.1
    have H := ih z.1
    have X := fixedDivisorColumnValue d r b
    change d*mostSignificantValue v.1 + v.2.val = 2^bs.length*z.1.val + mostSignificantValue bs at H
    change z.1.val+d*bitN z.2 = 2*r.val+bitN b at X
    change d*mostSignificantValue (z.2::v.1) + v.2.val =
      2^(bs.length+1)*r.val+mostSignificantValue (b::bs)
    rw [msCons,msCons,scanLength]
    calc
      d*(mostSignificantValue v.1 + 2^bs.length*bitN z.2)+v.2.val =
          (d*mostSignificantValue v.1+v.2.val)+2^bs.length*(d*bitN z.2) := by
        rw [Nat.mul_add,Nat.mul_left_comm d (2^bs.length)]
        omega
      _ = 2^bs.length*(z.1.val+d*bitN z.2)+mostSignificantValue bs := by
        rw [H,Nat.mul_add]
        omega
      _ = 2^(bs.length+1)*r.val+(mostSignificantValue bs+2^bs.length*bitN b) := by
        rw [X,Nat.mul_add,← Nat.mul_assoc,Nat.pow_succ]
        omega

inductive FixedDividePhase (d : Nat)
  | seek
  | divide (r : Fin d)
  | ready (r : Fin d)
  | bad

structure FixedDivideState (d : Nat) where
  phase : FixedDividePhase d
  numerator : WordHead
  quotient : WordHead

/-- Two physical heads. The forward pass writes one placeholder on the
quotient tape per input bit. The backward pass rewinds both actual heads,
erases one input cell, and replaces one output placeholder per tick.
No transition moves a cursor by a list length or remounts a buffer. -/
def fixedDivideTick {d : Nat} (hd : 0 < d) (s : FixedDivideState d) :
    FixedDivideState d × List Bool :=
  match s.phase with
  | .seek =>
    match s.numerator.rest with
    | [] => ({s with phase := .divide ⟨0,hd⟩},[])
    | b::bs =>
      ({s with numerator := s.numerator.advance b bs,quotient := ⟨false::s.quotient.past,[]⟩},[])
  | .divide r =>
    match s.numerator.past,s.quotient.past with
    | [],[] => ({s with phase := .ready r},[])
    | b::bs,_::qs =>
      let z := fixedDivisorColumn d r b
      ({s with phase := .divide z.1,numerator := ⟨bs,s.numerator.rest⟩,
                quotient := ⟨qs,z.2::s.quotient.rest⟩},[])
    | _,_ => ({s with phase := .bad},[])
  | .ready _ | .bad => (s,[])

private theorem seekRun {d : Nat} (hd : 0 < d) (bits pre qs : List Bool) :
    execute (fixedDivideTick hd) (bits.length+1) ⟨.seek,⟨pre,bits⟩,⟨qs,[]⟩⟩ =
      (⟨.divide ⟨0,hd⟩,⟨bits.reverse++pre,[]⟩,⟨List.replicate bits.length false++qs,[]⟩⟩,[]) := by
  induction bits generalizing pre qs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [fixedDivideTick,WordHead.advance,ih,List.nil_append]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem divideRun {d : Nat} (hd : 0 < d) (bits out : List Bool) (r : Fin d) :
    let ans := fixedDivisorScan d bits r
    execute (fixedDivideTick hd) (bits.length+1)
      ⟨.divide r,⟨bits,[]⟩,⟨List.replicate bits.length false,out⟩⟩ =
      (⟨.ready ans.2,⟨[],[]⟩,⟨[],ans.1.reverse++out⟩⟩,[]) := by
  induction bits generalizing out r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [fixedDivideTick,List.replicate_succ,ih,List.nil_append,fixedDivisorScan]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

def fixedDivideInput (d : Nat) (bits : List Bool) : FixedDivideState d :=
  ⟨.seek,⟨[],bits⟩,⟨[],[]⟩⟩

/-- For every actual mounted word, the two passes return a rewound
full-width quotient, the actual remainder in the finite control, and
the physically erased input tape. There is no exactness assumption. -/
theorem mountedFixedDivide {d : Nat} (hd : 0 < d) (bits : List Bool) :
    ∃ (r : Fin d) (quotient : List Bool),
      r.val = represented id bits % d ∧ quotient.length = bits.length ∧
      represented id quotient = represented id bits / d ∧
      execute (fixedDivideTick hd) (2*bits.length+2) (fixedDivideInput d bits) =
        (⟨.ready r,⟨[],[]⟩,⟨[],quotient⟩⟩,[]) := by
  let ans := fixedDivisorScan d bits.reverse ⟨0,hd⟩
  let quotient := ans.1.reverse
  have H := fixedDivisorScanValue d bits.reverse ⟨0,hd⟩
  change d*mostSignificantValue ans.1+ans.2.val =
    2^bits.reverse.length*0+mostSignificantValue bits.reverse at H
  simp only [mostSignificantValue,List.reverse_reverse,Nat.mul_zero,Nat.zero_add] at H
  change d*represented id quotient+ans.2.val = represented id bits at H
  have R : ans.2.val = represented id bits % d := by
    rw [← H,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ans.2.isLt]
  have Q : represented id quotient = represented id bits / d := by
    rw [← H,Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt ans.2.isLt,Nat.zero_add]
  have Len : quotient.length = bits.length := by
    simp only [quotient,ans,List.length_reverse,scanLength]
  refine ⟨ans.2,quotient,R,Len,Q,?_⟩
  rw [fixedDivideInput,show 2*bits.length+2 = (bits.length+1)+(bits.length+1) by omega,execute_add,seekRun]
  simpa only [List.length_reverse,List.append_nil,List.nil_append] using divideRun hd bits.reverse [] ⟨0,hd⟩

inductive ExactDivideState (d : Nat)
  | division (s : FixedDivideState d) (ruler out : WordHead)
  | copy (s : RadixWindow) (blankInput : WordHead)
  | erase (s : EraseHead Bool) (blankInput ruler output : WordHead)
  | ready (blankInput blankScratch ruler output : WordHead)
  | reject (r : Fin d) (blankInput quotient ruler output : WordHead)

private def divideFinished {d : Nat} (s : FixedDivideState d) : Bool :=
  match s.phase with
  | .ready _ => true
  | _ => false

private def copyFinished (s : RadixWindow) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def eraseFinished (s : EraseHead Bool) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def route {A S : Type} (f : A → A × List Bool) (done : A → Bool)
    (stay exit : A → S) (a : A) : S × List Bool :=
  if done a then (exit a,[])
  else let u := f a; (stay u.1,u.2)

private def divisionExit {d : Nat} (ruler out : WordHead) (s : FixedDivideState d) :
    ExactDivideState d :=
  match s.phase with
  | .ready r =>
    if r.val = 0 then .copy ⟨.copy,s.quotient,ruler,out⟩ s.numerator
    else .reject r s.numerator s.quotient ruler out
  | _ => .division s ruler out

private def copyExit {d : Nat} (blankInput : WordHead) (s : RadixWindow) :
    ExactDivideState d :=
  .erase ⟨.gather,s.product.past,s.product.rest⟩ blankInput s.width s.chunk

private def eraseExit {d : Nat} (blankInput ruler output : WordHead) (s : EraseHead Bool) :
    ExactDivideState d :=
  .ready blankInput ⟨s.past,s.rest⟩ ruler output

/-- Check the finite remainder before accepting. A true quotient is
copied, truncated or zero-extended into the actual requested output
width and rewound; the full trial quotient is then physically erased. -/
def exactDivideTick {d : Nat} (hd : 0 < d) : ExactDivideState d → ExactDivideState d × List Bool
  | .division s r o => route (fixedDivideTick hd) divideFinished
      (fun t => .division t r o) (divisionExit r o) s
  | .copy s b => route radixWindowTick copyFinished (fun t => .copy t b) (copyExit b) s
  | .erase s b r o => route eraseHeadTick eraseFinished (fun t => .erase t b r o) (eraseExit b r o) s
  | s@(.ready _ _ _ _) => (s,[])
  | s@(.reject _ _ _ _ _) => (s,[])

private theorem phaseRun {A S : Type} (f : A → A × List Bool) (g : S → S × List Bool)
    (done : A → Bool) (stay exit : A → S)
    (rule : ∀ a, g (stay a) = route f done stay exit a)
    (idle : ∀ a, done a = true → f a = (a,[]))
    {start stop : A} {k : Nat}
    (run : execute f k start = (stop,[])) (finish : done stop = true) :
    ChargedSegment g (stay start) (exit stop) [] (k+1) := by
  induction k generalizing start with
  | zero =>
    cases run
    exact ⟨1,by omega,by simp [execute,rule,route,finish]⟩
  | succ k ih =>
    cases F : done start with
    | true =>
      have I (n : Nat) : execute f n start = (start,[]) := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [execute.eq_2,idle start F,ih,List.nil_append]
      rw [I] at run
      cases run
      exact ⟨1,by omega,by simp [execute,rule,route,F]⟩
    | false =>
      have E := congrArg Prod.fst run
      have O := congrArg Prod.snd run
      rw [execute.eq_2] at E O
      change (f start).2 ++ (execute f k (f start).1).2 = [] at O
      obtain ⟨O₁,O₂⟩ := List.append_eq_nil_iff.mp O
      obtain ⟨l,hl,L⟩ := ih (start := (f start).1) (Prod.ext E O₂)
      refine ⟨l+1,by omega,?_⟩
      rw [execute.eq_2,rule]
      simp only [route,F,Bool.false_eq_true,ite_false,L,O₁,List.nil_append]

private theorem divideIdle {d : Nat} (hd : 0 < d) (s : FixedDivideState d)
    (H : divideFinished s = true) : fixedDivideTick hd s = (s,[]) := by
  cases s with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

private theorem copyIdle (s : RadixWindow) (H : copyFinished s = true) :
    radixWindowTick s = (s,[]) := by
  cases s with
  | mk phase _ _ _ => cases phase <;> first | rfl | contradiction

private theorem eraseIdle (s : EraseHead Bool) (H : eraseFinished s = true) :
    eraseHeadTick s = (s,[]) := by
  cases s with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

def exactDivideInput (d : Nat) (numerator ruler : List Bool) : ExactDivideState d :=
  .division (fixedDivideInput d numerator) ⟨[],ruler⟩ ⟨[],[]⟩

private theorem quotientTakeValue (bits : List Bool) (w : Nat) (fit : represented id bits < 2^w) :
    represented id (bits.take w) = represented id bits := by
  have D := reciprocalShiftValue bits w
  rw [Nat.div_eq_of_lt fit] at D
  have V : represented id bits = represented id (bits.take w++bits.drop w) :=
    congrArg (represented id) (List.take_append_drop w bits).symm
  rw [rawConcat,D,Nat.mul_zero,Nat.add_zero] at V
  exact V.symm

private theorem canonicalValue (w x : Nat) (fit : x < 2^w) :
    represented id (canonicalBits w x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Fixed-positive exact division from an actual mounted numerator.
Acceptance checks zero remainder. The output is the canonical word of
the supplied width; numerator and temporary quotient are both blank
at their origins and the real width ruler is restored. The cap charges
every head motion and phase handoff in this controller. -/
theorem mountedExactFixedDivide {d expected : Nat} (hd : 0 < d)
    (numerator ruler : List Bool) (value : represented id numerator = d*expected)
    (fit : expected < 2^ruler.length) :
    ChargedSegment (exactDivideTick hd)
      (exactDivideInput d numerator ruler)
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonicalBits ruler.length expected⟩)
      [] (4*numerator.length+2*ruler.length+9) := by
  obtain ⟨r,q,R,L,Q,D⟩ := mountedFixedDivide hd numerator
  have R₀ : r.val = 0 := by rw [R,value,Nat.mul_mod_right]
  have Q₀ : represented id q = expected := by rw [Q,value,Nat.mul_div_cancel_left _ hd]
  let startCopy : RadixWindow := ⟨.copy,⟨[],q⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  have C₁ : ChargedSegment (exactDivideTick hd) (exactDivideInput d numerator ruler)
      (.copy startCopy ⟨[],[]⟩) [] (2*numerator.length+3) := by
    have H := phaseRun (fixedDivideTick hd) (exactDivideTick hd) divideFinished
      (fun s => .division s ⟨[],ruler⟩ ⟨[],[]⟩) (divisionExit ⟨[],ruler⟩ ⟨[],[]⟩)
      (fun _ => rfl) (divideIdle hd) D rfl
    simpa [divisionExit,R₀,exactDivideInput,startCopy] using H
  let canonical := canonicalBits ruler.length expected
  have W : paddedWindow ruler.length q = canonical := by
    apply sameBits
    · simp [canonical,canonicalBits_length]
    · rw [paddedWindowValue,quotientTakeValue q _ (Q₀ ▸ fit),Q₀]
      exact (canonicalValue _ _ fit).symm
  let waste : EraseHead Bool := ⟨.gather,(q.take ruler.length).reverse,q.drop ruler.length⟩
  have C := radixWindowRun ruler q []
  have C' : execute radixWindowTick (2*ruler.length+2) startCopy =
      (⟨.ready,⟨waste.past,waste.rest⟩,⟨[],ruler⟩,⟨[],canonical⟩⟩,[]) := by
    simpa [startCopy,W,waste] using C
  have C₂ : ChargedSegment (exactDivideTick hd) (.copy startCopy ⟨[],[]⟩)
      (.erase waste ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonical⟩) [] (2*ruler.length+3) := by
    exact phaseRun radixWindowTick (exactDivideTick hd) copyFinished
      (fun s => .copy s ⟨[],[]⟩) (copyExit ⟨[],[]⟩) (fun _ => rfl) copyIdle C' rfl
  have WasteCap : eraseCost waste.past waste.rest ≤ 2*numerator.length+2 := by
    simp only [waste,eraseCost,List.length_reverse,List.length_take,List.length_drop,L]
    omega
  have E : execute eraseHeadTick (2*numerator.length+2) waste = (⟨.ready,[],[]⟩,[]) :=
    eraseHeadAtCap _ _ _ WasteCap
  have C₃ : ChargedSegment (exactDivideTick hd)
      (.erase waste ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonical⟩)
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonical⟩) [] (2*numerator.length+3) :=
    phaseRun eraseHeadTick (exactDivideTick hd) eraseFinished
      (fun s => .erase s ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonical⟩)
      (eraseExit ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonical⟩) (fun _ => rfl) eraseIdle E rfl
  obtain ⟨t,ht,H⟩ := (C₁.join C₂).join C₃
  exact ⟨t,by omega,H⟩

/-- The nonzero remainder guard is also part of a charged real run.
An invalid numerator is rejected before the output-copy phase, so the
input ruler is unchanged and the output tape is still blank. -/
theorem mountedExactDivideRejects {d : Nat} (hd : 0 < d) (numerator ruler : List Bool)
    (invalid : represented id numerator % d ≠ 0) :
    ∃ (r : Fin d) (q : List Bool), r.val = represented id numerator % d ∧
      ChargedSegment (exactDivideTick hd) (exactDivideInput d numerator ruler)
        (.reject r ⟨[],[]⟩ ⟨[],q⟩ ⟨[],ruler⟩ ⟨[],[]⟩) [] (2*numerator.length+3) := by
  obtain ⟨r,q,R,_,_,D⟩ := mountedFixedDivide hd numerator
  have H := phaseRun (fixedDivideTick hd) (exactDivideTick hd) divideFinished
    (fun s => .division s ⟨[],ruler⟩ ⟨[],[]⟩) (divisionExit ⟨[],ruler⟩ ⟨[],[]⟩)
    (fun _ => rfl) (divideIdle hd) D rfl
  exact ⟨r,q,R,by simpa [divisionExit,R,invalid,exactDivideInput] using H⟩

end PrimeFieldTapeLedger.ReducedAddTape
