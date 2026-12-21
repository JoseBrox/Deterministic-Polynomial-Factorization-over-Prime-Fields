import FactorizationAlgebra.MountedToomInterpolation
import PrimeFieldFactorization.MountedReciprocalReducer
import PrimeFieldFactorization.ReciprocalBlockReduction

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All three work ports start blank, not pre-seeded or pre-rulered. -/
structure SchoolbookWork where
  acc : WordHead
  ruler : WordHead
  delay : WordHead

def blankSchoolbookWork : SchoolbookWork := ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩

private def backWord (p : WordHead) : WordHead :=
  match p.past with
  | [] => p
  | b::bs => ⟨bs,b::p.rest⟩

private def writeRight (p : WordHead) (b : Bool) : WordHead :=
  ⟨b::p.past,p.rest.tail⟩

private def backView (n : Nat) (p : WordHead) : WordHead :=
  ⟨p.past.drop n,(p.past.take n).reverse++p.rest⟩

private theorem backViewOne (n : Nat) (p : WordHead) :
    backView n (backWord p) = backView (n+1) p := by
  obtain ⟨ps,rs⟩ := p
  cases ps <;> simp [backView,backWord,List.reverse_cons,List.append_assoc]

private theorem backViewWhole (n : Nat) (xs : List Bool) (fit : xs.length ≤ n) :
    backView n ⟨xs.reverse,[]⟩ = ⟨[],xs⟩ := by
  have K : xs.reverse.length ≤ n := by simpa using fit
  simp [backView,List.take_of_length_le K,List.drop_eq_nil_of_le K]

inductive SchoolbookSeedPhase where
  | left | right | back | ready

structure SchoolbookSeed where
  phase : SchoolbookSeedPhase
  left : WordHead
  right : WordHead
  acc : WordHead
  ruler : WordHead

/-- Scan both actual input words. For each data position write one
zero and one width marker on the two original blank work tapes.
Write one extra sign zero, then rewind all four heads together. -/
def schoolbookSeedTick (s : SchoolbookSeed) : SchoolbookSeed × List Bool :=
  match s.phase with
  | .left =>
    match s.left.rest with
    | [] => ({s with phase := .right},[])
    | b::bs => (⟨.left,s.left.advance b bs,s.right,writeRight s.acc false,writeRight s.ruler true⟩,[])
  | .right =>
    match s.right.rest with
    | [] => ({s with phase := .back,acc := writeRight s.acc false},[])
    | b::bs => (⟨.right,s.left,s.right.advance b bs,writeRight s.acc false,writeRight s.ruler true⟩,[])
  | .back =>
    match s.acc.past with
    | [] => ({s with phase := .ready},[])
    | _::_ => (⟨.back,backWord s.left,backWord s.right,backWord s.acc,backWord s.ruler⟩,[])
  | .ready => (s,[])

private theorem seedLeft (xs xp ap rp : List Bool) (y : WordHead) :
    execute schoolbookSeedTick (xs.length+1) ⟨.left,⟨xp,xs⟩,y,⟨ap,[]⟩,⟨rp,[]⟩⟩ =
      (⟨.right,⟨xs.reverse++xp,[]⟩,y,⟨List.replicate xs.length false++ap,[]⟩,
        ⟨List.replicate xs.length true++rp,[]⟩⟩,[]) := by
  induction xs generalizing xp ap rp with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [schoolbookSeedTick,WordHead.advance,writeRight,List.tail_nil,List.nil_append,ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem seedRight (ys yp ap rp : List Bool) (x : WordHead) :
    execute schoolbookSeedTick (ys.length+1) ⟨.right,x,⟨yp,ys⟩,⟨ap,[]⟩,⟨rp,[]⟩⟩ =
      (⟨.back,x,⟨ys.reverse++yp,[]⟩,⟨false::(List.replicate ys.length false++ap),[]⟩,
        ⟨List.replicate ys.length true++rp,[]⟩⟩,[]) := by
  induction ys generalizing yp ap rp with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [schoolbookSeedTick,WordHead.advance,writeRight,List.tail_nil,List.nil_append,ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem seedBack (ap ar : List Bool) (x y r : WordHead) :
    execute schoolbookSeedTick (ap.length+1) ⟨.back,x,y,⟨ap,ar⟩,r⟩ =
      (⟨.ready,backView ap.length x,backView ap.length y,⟨[],ap.reverse++ar⟩,backView ap.length r⟩,[]) := by
  induction ap generalizing ar x y r with
  | nil => cases x; cases y; cases r; rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [schoolbookSeedTick,show backWord ⟨a::as,ar⟩ = ⟨as,a::ar⟩ from rfl,List.nil_append]
    rw [ih (a::ar) (backWord x) (backWord y) (backWord r),backViewOne,backViewOne,backViewOne]
    simp [List.reverse_cons,List.append_assoc]

theorem mountedSchoolbookSeed (xs ys : List Bool) :
    let n := xs.length+ys.length
    execute schoolbookSeedTick (2*n+4) ⟨.left,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩,⟨[],[]⟩⟩ =
      (⟨.ready,⟨[],xs⟩,⟨[],ys⟩,⟨[],List.replicate (n+1) false⟩,⟨[],List.replicate n true⟩⟩,[]) := by
  let n := xs.length+ys.length
  change execute schoolbookSeedTick (2*n+4) _ = _
  have Cost : 2*n+4 = (xs.length+1)+((ys.length+1)+(n+2)) := by unfold n; omega
  rw [Cost,execute_add,seedLeft]
  simp only [List.append_nil,List.nil_append]
  rw [execute_add,seedRight]
  simp only [List.append_nil,List.nil_append]
  have F (b : Bool) : List.replicate ys.length b++List.replicate xs.length b = List.replicate n b := by
    rw [← List.replicate_add,Nat.add_comm]
  rw [F,F,← List.replicate_succ]
  have B := seedBack (List.replicate (n+1) false) []
    ⟨xs.reverse,[]⟩ ⟨ys.reverse,[]⟩ ⟨List.replicate n true,[]⟩
  simp only [List.length_replicate,List.reverse_replicate,List.append_nil] at B
  have HX : xs.length ≤ n+1 := by unfold n; omega
  have HY : ys.length ≤ n+1 := by unfold n; omega
  rw [backViewWhole _ _ HX,backViewWhole _ _ HY] at B
  have Q : backView (n+1) ⟨List.replicate n true,[]⟩ = ⟨[],List.replicate n true⟩ := by
    simpa only [List.reverse_replicate] using
      backViewWhole (n+1) (List.replicate n true) (by simp)
  rw [Q] at B
  exact B

inductive SchoolbookDelayPhase where
  | seek | back | ready

structure SchoolbookDelay where
  phase : SchoolbookDelayPhase
  ruler : WordHead

/-- Append one actual width mark and rewind, including end detection. -/
def schoolbookDelayTick (s : SchoolbookDelay) : SchoolbookDelay × List Bool :=
  match s.phase with
  | .seek =>
    match s.ruler.rest with
    | [] => (⟨.back,writeRight s.ruler true⟩,[])
    | b::bs => (⟨.seek,s.ruler.advance b bs⟩,[])
  | .back =>
    match s.ruler.past with
    | [] => (⟨.ready,s.ruler⟩,[])
    | _::_ => (⟨.back,backWord s.ruler⟩,[])
  | .ready => (s,[])

private theorem delaySeek (bits past : List Bool) :
    execute schoolbookDelayTick (bits.length+1) ⟨.seek,⟨past,bits⟩⟩ =
      (⟨.back,⟨true::(bits.reverse++past),[]⟩⟩,[]) := by
  induction bits generalizing past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [schoolbookDelayTick,WordHead.advance,ih,List.reverse_cons,List.append_assoc]

private theorem delayBack (past rest : List Bool) :
    execute schoolbookDelayTick (past.length+1) ⟨.back,⟨past,rest⟩⟩ =
      (⟨.ready,⟨[],past.reverse++rest⟩⟩,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [schoolbookDelayTick,backWord,ih,List.reverse_cons,List.append_assoc]

theorem mountedSchoolbookDelay (j : Nat) :
    execute schoolbookDelayTick (2*j+3) ⟨.seek,⟨[],List.replicate j true⟩⟩ =
      (⟨.ready,⟨[],List.replicate (j+1) true⟩⟩,[]) := by
  rw [show 2*j+3 = (j+1)+(j+2) by omega,execute_add]
  have A := delaySeek (List.replicate j true) []
  simp only [List.length_replicate,List.reverse_replicate,List.append_nil] at A
  rw [A]
  simp only [List.nil_append]
  have B := delayBack (true::List.replicate j true) []
  simp only [← List.replicate_succ,List.length_replicate,List.reverse_replicate,List.append_nil] at B
  exact B

private structure SchoolbookWipe where
  acc : EraseHead Bool
  ruler : EraseHead Bool
  delay : EraseHead Bool
  right : WordHead

private def wipeSchoolbookTick (s : SchoolbookWipe) : SchoolbookWipe × List Bool :=
  (⟨(eraseHeadTick s.acc).1,(eraseHeadTick s.ruler).1,(eraseHeadTick s.delay).1,backWord s.right⟩,[])

private def eraseStart (h : WordHead) : EraseHead Bool := ⟨.gather,h.past,h.rest⟩
private def erasePort (h : EraseHead Bool) : WordHead := ⟨h.past,h.rest⟩

private def cleanHead (h : EraseHead Bool) : Bool :=
  match h.phase with
  | .ready => true
  | _ => false

private def cleanSchoolbook (s : SchoolbookWipe) : Bool :=
  cleanHead s.acc && cleanHead s.ruler && cleanHead s.delay && s.right.past.isEmpty

private theorem eraseIdle (s : EraseHead Bool) (H : cleanHead s = true) : eraseHeadTick s = (s,[]) := by
  cases s with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

private theorem schoolbookWipeIdle (s : SchoolbookWipe) (H : cleanSchoolbook s = true) :
    wipeSchoolbookTick s = (s,[]) := by
  cases s with
  | mk acc ruler delay right =>
    simp only [cleanSchoolbook,Bool.and_eq_true,List.isEmpty_iff] at H
    rcases H with ⟨⟨⟨A,R⟩,D⟩,Y⟩
    simp [wipeSchoolbookTick,eraseIdle _ A,eraseIdle _ R,eraseIdle _ D,backWord,Y]

private theorem schoolbookWipeRun (u : Nat) (s : SchoolbookWipe) :
    execute wipeSchoolbookTick u s =
      (⟨(execute eraseHeadTick u s.acc).1,(execute eraseHeadTick u s.ruler).1,
        (execute eraseHeadTick u s.delay).1,backView u s.right⟩,[]) := by
  induction u generalizing s with
  | zero =>
    cases s with
    | mk acc ruler delay right => cases right; rfl
  | succ u ih =>
    simp only [execute.eq_2,wipeSchoolbookTick,ih,List.nil_append,backViewOne]

private def seedReady (s : SchoolbookSeed) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def delayReady (s : SchoolbookDelay) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def signedReady {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def windowReady (s : RadixWindow) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem seedIdle (s : SchoolbookSeed) (H : seedReady s = true) :
    schoolbookSeedTick s = (s,[]) := by
  cases s with
  | mk p _ _ _ _ => cases p <;> first | rfl | contradiction

private theorem delayIdle (s : SchoolbookDelay) (H : delayReady s = true) :
    schoolbookDelayTick s = (s,[]) := by
  cases s with
  | mk p _ => cases p <;> first | rfl | contradiction

private theorem signedIdle {c : Int} (s : SignedContributionState c) (H : signedReady s = true) :
    fixedContributionTick s = (s,[]) := by
  cases s with
  | mk p _ _ _ => cases p <;> first | rfl | contradiction

private theorem windowIdle (s : RadixWindow) (H : windowReady s = true) :
    radixWindowTick s = (s,[]) := by
  cases s with
  | mk p _ _ _ => cases p <;> first | rfl | contradiction

private def gate (b : Bool) : Int := (bitN b : Int)

inductive SchoolbookProductState where
  | seed (s : SchoolbookSeed) (delay product : WordHead)
  | choose (left right acc ruler delay product : WordHead)
  | add (b : Bool) (s : SignedContributionState (gate b)) (right ruler product : WordHead)
  | delay (s : SchoolbookDelay) (left right acc ruler product : WordHead)
  | copy (s : RadixWindow) (left right delay : WordHead)
  | wipe (s : SchoolbookWipe) (left product : WordHead)
  | ready (p : ReusableProductPorts SchoolbookWork)

/-- An actual fixed-head quadratic reference multiplier. Each right bit
is consumed once, each addend is gated by this bit (only coefficient
zero or one), and every shift mark, setup cell, copy and erasure is
generated by a local transition. -/
def schoolbookProductTick : SchoolbookProductState → SchoolbookProductState × List Bool
  | .seed s delay product =>
    if seedReady s then (.choose s.left s.right s.acc s.ruler delay product,[])
    else let v := schoolbookSeedTick s; (.seed v.1 delay product,v.2)
  | .choose left right acc ruler delay product =>
    match right.rest with
    | [] => (.copy ⟨.copy,acc,ruler,product⟩ left right delay,[])
    | b::bs => (.add b ⟨.scan (fixedCarryZero (gate b)),acc,delay,left⟩
        (right.advance b bs) ruler product,[])
  | .add b s right ruler product =>
    if signedReady s then (.delay ⟨.seek,s.delay⟩ s.sample right s.accumulator ruler product,[])
    else let v := fixedContributionTick s; (.add b v.1 right ruler product,v.2)
  | .delay s left right acc ruler product =>
    if delayReady s then (.choose left right acc ruler s.ruler product,[])
    else let v := schoolbookDelayTick s; (.delay v.1 left right acc ruler product,v.2)
  | .copy s left right delay =>
    if windowReady s then (.wipe ⟨eraseStart s.product,eraseStart s.width,eraseStart delay,right⟩ left s.chunk,[])
    else let v := radixWindowTick s; (.copy v.1 left right delay,v.2)
  | .wipe s left product =>
    if cleanSchoolbook s then (.ready ⟨⟨erasePort s.acc,erasePort s.ruler,erasePort s.delay⟩,left,s.right,product⟩,[])
    else let v := wipeSchoolbookTick s; (.wipe v.1 left product,v.2)
  | s@(.ready _) => (s,[])

def schoolbookProductEnter (p : ReusableProductPorts SchoolbookWork) : SchoolbookProductState :=
  .seed ⟨.left,p.left,p.right,p.bank.acc,p.bank.ruler⟩ p.bank.delay p.product

def schoolbookMountedProduct : ReusableMountedProduct SchoolbookWork SchoolbookProductState :=
  ⟨schoolbookProductEnter,schoolbookProductTick,fun s => match s with
    | .ready p => some p
    | _ => none⟩

def schoolbookBaseBudget (X Y : Nat) : Nat :=
  let n := X+Y
  Y*(2*n+2*Y+10)+6*n+14


private theorem baseConcat (xs ys : List Bool) :
    represented id (xs++ys) = represented id xs + 2^xs.length*represented id ys := by
  induction xs with
  | nil => simp [represented]
  | cons a as ih => simp only [List.cons_append,List.length_cons,represented,pow_succ,ih]; ring

private theorem baseCanonValue (w x : Nat) (fit : x < 2^w) :
    represented id (canonicalBits w x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem baseCanonZero (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  have H (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · simp [canonicalBits_length]
  · rw [baseCanonValue _ _ (Nat.two_pow_pos _),H]

private theorem prefixProductFits (xs seenBits : List Bool) (Y : Nat) (fit : seenBits.length ≤ Y) :
    represented id xs * represented id seenBits < 2^(xs.length+Y) := by
  have A := represented_lt id xs
  have B := (represented_lt id seenBits).trans_le (Nat.pow_le_pow_right (by decide) fit)
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ A.le).trans_lt (Nat.mul_lt_mul_of_pos_left B (Nat.two_pow_pos _))

private theorem signedBaseCanon (n x : Nat) (fit : x < 2^n) :
    signedWordValue (canonicalBits (n+1) x) = (x : Int) := by
  let bits := canonicalBits (n+1) x
  have P : x < 2^(n+1) := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have A : (represented id bits : Int) = x := congrArg Int.ofNat (baseCanonValue _ _ P)
  have B : bits.length = n+1 := canonicalBits_length _ _
  have C : (x : Int) < (2:Int)^n := by exact_mod_cast fit
  change (if (represented id bits : Int) < (2:Int)^(bits.length-1)
    then (represented id bits : Int) else (represented id bits : Int)-(2:Int)^bits.length) = _
  rw [A,B,Nat.add_sub_cancel,ite_eq_left C]

private def schoolbookAcc (xs seenBits : List Bool) (Y : Nat) : List Bool :=
  canonicalBits (xs.length+Y+1) (represented id xs * represented id seenBits)

private def schoolbookRowInput (xs pre todo : List Bool) (Y : Nat) (product : WordHead) :
    SchoolbookProductState :=
  .choose ⟨[],xs⟩ ⟨pre.reverse,todo⟩ ⟨[],schoolbookAcc xs pre Y⟩
    ⟨[],List.replicate (xs.length+Y) true⟩ ⟨[],List.replicate pre.length true⟩ product

/-- One literal multiplier bit. The numerical invariant is exact
unsigned accumulation of the already-read multiplier seenBits; the
signed tape representation has one additional high zero capacity. -/
theorem mountedSchoolbookRow (xs pre todo : List Bool) (b : Bool) (Y : Nat) (product : WordHead)
    (len : pre.length+(b::todo).length = Y) :
    ChargedSegment schoolbookProductTick (schoolbookRowInput xs pre (b::todo) Y product)
      (schoolbookRowInput xs (pre++[b]) todo Y product) []
      (2*(xs.length+Y)+2*pre.length+10) := by
  let n := xs.length+Y
  let p := pre++[b]
  let acc := schoolbookAcc xs pre Y
  let out := schoolbookAcc xs p Y
  let delay := List.replicate pre.length true
  let ruler : WordHead := ⟨[],List.replicate n true⟩
  let right : WordHead := ⟨b::pre.reverse,todo⟩
  let x := represented id xs
  let want := x*represented id p
  let c := gate b
  have NP : pre.length ≤ Y := by simp at len; omega
  have PP : p.length ≤ Y := by simp [p] at *; omega
  have Fit : want < 2^n := prefixProductFits xs p Y PP
  have Len : acc.length = n+1 := canonicalBits_length _ _
  have Old : signedWordValue acc = (x*represented id pre : Nat) :=
    signedBaseCanon _ _ (prefixProductFits xs pre Y NP)
  have E : signedWordValue acc+c*(represented id xs : Int)*2^delay.length = (want : Int) := by
    rw [Old,List.length_replicate]
    unfold want p c gate x
    rw [baseConcat]
    simp only [represented,id_eq,Nat.mul_zero,Nat.add_zero,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    ring
  have Space : delay.length+xs.length ≤ acc.length := by
    rw [Len,List.length_replicate]
    unfold n
    omega
  have Lpos : 0 < acc.length := by rw [Len]; omega
  have Lower : -((2:Int)^(acc.length-1)) ≤ signedWordValue acc+c*(represented id xs : Int)*2^delay.length := by
    rw [E]
    have H : 0 < (2:Int)^(acc.length-1) := Int.pow_pos (by decide)
    omega
  have Upper : signedWordValue acc+c*(represented id xs : Int)*2^delay.length < (2:Int)^(acc.length-1) := by
    rw [E,Len,Nat.add_sub_cancel]
    exact_mod_cast Fit
  obtain ⟨result,Rlen,Value,R⟩ :=
    mountedSignedContribution c acc delay xs Lpos Space Lower Upper
  have Expected : signedWordValue result = (want : Int) := Value.trans E
  have Canon : result = out := by
    have Nonneg : 0 ≤ signedWordValue result := by rw [Expected]; exact Int.natCast_nonneg _
    apply sameBits
    · rw [Rlen,Len,show out.length = n+1 from canonicalBits_length _ _]
    · have Rv : represented id result = want := by
        exact_mod_cast (signedWordNonnegative result Nonneg).symm.trans Expected
      exact Rv.trans (baseCanonValue _ _ (Fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rw [Canon,Len] at R
  let startAdd := fixedContributionInput c acc delay xs
  let startDelay : SchoolbookDelay := ⟨.seek,⟨[],delay⟩⟩
  have A : ChargedSegment schoolbookProductTick (schoolbookRowInput xs pre (b::todo) Y product)
      (.add b startAdd right ruler product) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have B : ChargedSegment schoolbookProductTick (.add b startAdd right ruler product)
      (.delay startDelay ⟨[],xs⟩ right ⟨[],out⟩ ruler product) [] (2*(n+1)+3) := by
    exact toomChargedRoute fixedContributionTick schoolbookProductTick signedReady
      (fun s => .add b s right ruler product)
      (fun s => .delay ⟨.seek,s.delay⟩ s.sample right s.accumulator ruler product)
      signedIdle (fun s h => by simp [schoolbookProductTick,h])
      (fun s h => by simp [schoolbookProductTick,h]) R rfl
  have D := mountedSchoolbookDelay pre.length
  have C' : ChargedSegment schoolbookProductTick (.delay startDelay ⟨[],xs⟩ right ⟨[],out⟩ ruler product)
      (schoolbookRowInput xs p todo Y product) [] (2*pre.length+4) := by
    have K := toomChargedRoute schoolbookDelayTick schoolbookProductTick delayReady
      (fun s => .delay s ⟨[],xs⟩ right ⟨[],out⟩ ruler product)
      (fun s => .choose ⟨[],xs⟩ right ⟨[],out⟩ ruler s.ruler product) delayIdle
      (fun s h => by simp [schoolbookProductTick,h])
      (fun s h => by simp [schoolbookProductTick,h]) D rfl
    simpa [startDelay,right,ruler,delay,out,p,schoolbookRowInput,List.reverse_append,n] using K
  obtain ⟨z,h,Z⟩ := (A.join B).join C'
  exact ⟨z,by unfold n at *; omega,Z⟩

private theorem schoolbookRows (xs pre todo : List Bool) (Y : Nat) (product : WordHead)
    (len : pre.length+todo.length = Y) :
    ChargedSegment schoolbookProductTick (schoolbookRowInput xs pre todo Y product)
      (schoolbookRowInput xs (pre++todo) [] Y product) []
      (todo.length*(2*(xs.length+Y)+2*Y+10)) := by
  induction todo generalizing pre with
  | nil => exact ⟨0,Nat.zero_le _,by simp [execute]⟩
  | cons b todo ih =>
    have A := mountedSchoolbookRow xs pre todo b Y product len
    have L : (pre++[b]).length+todo.length = Y := by simp at len ⊢; omega
    have B := ih (pre++[b]) L
    obtain ⟨t,ht,H⟩ := A.join B
    refine ⟨t,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      have P : pre.length ≤ Y := by simp at len; omega
      omega
    · simpa only [List.append_assoc,List.singleton_append,List.nil_append] using H


private theorem baseLowValue (bits : List Bool) (w : Nat) (fit : represented id bits < 2^w) :
    represented id (bits.take w) = represented id bits := by
  have D := reciprocalShiftValue bits w
  rw [Nat.div_eq_of_lt fit] at D
  have V := congrArg (represented id) (List.take_append_drop w bits).symm
  rw [baseConcat,D,Nat.mul_zero,Nat.add_zero] at V
  exact V.symm

private theorem paddedBaseReadback (n v : Nat) (fit : v < 2^n) :
    paddedWindow n (canonicalBits (n+1) v) = canonicalBits n v := by
  have Cap : v < 2^(n+1) := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have V := baseCanonValue (n+1) v Cap
  apply sameBits
  · rw [paddedWindowLength,canonicalBits_length]
  · have F : represented id (canonicalBits (n+1) v) < 2^n := by rwa [V]
    rw [paddedWindowValue,baseLowValue _ _ F,V,baseCanonValue _ _ fit]

/-- The actual, full quadratic base-case run. It produces the canonical
sum-width unsigned product, restores both source heads at their original
positions and returns the *same* wholly blank internal workspace.
No ruler, arithmetic oracle, or reset premise is supplied. -/
theorem mountedSchoolbookBase (xs ys : List Bool) :
    let n := xs.length+ys.length
    let bits := canonicalBits n (represented id xs * represented id ys)
    ChargedSegment schoolbookProductTick
      (schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩)
      (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],bits⟩⟩)
      [] (schoolbookBaseBudget xs.length ys.length) := by
  let n := xs.length+ys.length
  let Y := ys.length
  let v := represented id xs * represented id ys
  let bits := canonicalBits n v
  let acc := schoolbookAcc xs ys Y
  let ruler := List.replicate n true
  let delay := List.replicate Y true
  let blank : WordHead := ⟨[],[]⟩
  let r : WordHead := ⟨ys.reverse,[]⟩
  let staged := schoolbookRowInput xs [] ys Y blank
  have A : ChargedSegment schoolbookProductTick
      (schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,blank⟩)
      staged [] (2*n+5) := by
    have H := toomChargedRoute schoolbookSeedTick schoolbookProductTick seedReady
      (fun t => .seed t blank blank) (fun t => .choose t.left t.right t.acc t.ruler blank blank)
      seedIdle (fun s h => by simp [schoolbookProductTick,h])
      (fun s h => by simp [schoolbookProductTick,h]) (mountedSchoolbookSeed xs ys) rfl
    simpa [staged,schoolbookProductEnter,blankSchoolbookWork,schoolbookRowInput,schoolbookAcc,
      represented,baseCanonZero,n,Y,blank] using H
  let after := schoolbookRowInput xs ys [] Y blank
  have B : ChargedSegment schoolbookProductTick staged after [] (Y*(2*n+2*Y+10)) := by
    simpa only [List.nil_append] using schoolbookRows xs [] ys Y blank (by simp [Y])
  let startCopy : RadixWindow := ⟨.copy,⟨[],acc⟩,⟨[],ruler⟩,blank⟩
  have C : ChargedSegment schoolbookProductTick after (.copy startCopy ⟨[],xs⟩ r ⟨[],delay⟩) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  let accTail : WordHead := ⟨(acc.take n).reverse,acc.drop n⟩
  let work : SchoolbookWipe := ⟨eraseStart accTail,eraseStart ⟨[],ruler⟩,eraseStart ⟨[],delay⟩,r⟩
  have Fit : v < 2^n := prefixProductFits xs ys Y (Nat.le_refl _)
  have Copy : execute radixWindowTick (2*n+2) startCopy =
      (⟨.ready,accTail,⟨[],ruler⟩,⟨[],bits⟩⟩,[]) := by
    simpa [startCopy,ruler,accTail,acc,schoolbookAcc,n,Y,v,bits,paddedBaseReadback _ _ Fit] using
      (radixWindowRun ruler acc [])
  have D : ChargedSegment schoolbookProductTick (.copy startCopy ⟨[],xs⟩ r ⟨[],delay⟩)
      (.wipe work ⟨[],xs⟩ ⟨[],bits⟩) [] (2*n+3) :=
    toomChargedRoute radixWindowTick schoolbookProductTick windowReady
      (fun s => .copy s ⟨[],xs⟩ r ⟨[],delay⟩)
      (fun s => .wipe ⟨eraseStart s.product,eraseStart s.width,eraseStart ⟨[],delay⟩,r⟩ ⟨[],xs⟩ s.chunk)
      windowIdle (fun s h => by simp [schoolbookProductTick,h])
      (fun s h => by simp [schoolbookProductTick,h]) Copy rfl
  let clean : EraseHead Bool := ⟨.ready,[],[]⟩
  have Len : acc.length = n+1 := canonicalBits_length _ _
  have CA : eraseCost work.acc.past work.acc.rest ≤ 2*n+4 := by
    simp only [work,accTail,eraseStart,eraseCost,List.length_reverse,List.length_take,List.length_drop,Len]
    omega
  have CR : eraseCost work.ruler.past work.ruler.rest ≤ 2*n+4 := by
    simp [work,ruler,eraseStart,eraseCost]
  have CD : eraseCost work.delay.past work.delay.rest ≤ 2*n+4 := by
    simp [work,delay,eraseStart,eraseCost]
    unfold n Y
    omega
  have YA : ys.length ≤ 2*n+4 := by unfold n; omega
  have Clean : execute wipeSchoolbookTick (2*n+4) work = (⟨clean,clean,clean,⟨[],ys⟩⟩,[]) := by
    rw [schoolbookWipeRun]
    change ((⟨(execute eraseHeadTick (2*n+4) ⟨.gather,work.acc.past,work.acc.rest⟩).1,
          (execute eraseHeadTick (2*n+4) ⟨.gather,work.ruler.past,work.ruler.rest⟩).1,
          (execute eraseHeadTick (2*n+4) ⟨.gather,work.delay.past,work.delay.rest⟩).1,
          backView (2*n+4) ⟨ys.reverse,[]⟩⟩ : SchoolbookWipe),[]) = _
    rw [eraseHeadAtCap _ _ _ CA,eraseHeadAtCap _ _ _ CR,eraseHeadAtCap _ _ _ CD,backViewWhole _ _ YA]
  have E : ChargedSegment schoolbookProductTick (.wipe work ⟨[],xs⟩ ⟨[],bits⟩)
      (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],bits⟩⟩) [] (2*n+5) :=
    toomChargedRoute wipeSchoolbookTick schoolbookProductTick cleanSchoolbook
      (fun s => .wipe s ⟨[],xs⟩ ⟨[],bits⟩)
      (fun s => .ready ⟨⟨erasePort s.acc,erasePort s.ruler,erasePort s.delay⟩,⟨[],xs⟩,s.right,⟨[],bits⟩⟩)
      schoolbookWipeIdle (fun s h => by simp [schoolbookProductTick,h])
      (fun s h => by simp [schoolbookProductTick,h]) Clean rfl
  obtain ⟨t,ht,H⟩ := (((A.join B).join C).join D).join E
  refine ⟨t,?_,H⟩
  change t ≤ Y*(2*n+2*Y+10)+6*n+14
  omega

/-- Instantiation of the exact reusable child interface used by the
mounted Toom layer. Its workspace is genuinely blank again at exit.
This is quadratic and intended only as a base-case/reference worker. -/
theorem mountedSchoolbookBaseBound (X Y : Nat) :
    ReusableMountedProductBound schoolbookMountedProduct blankSchoolbookWork X Y (schoolbookBaseBudget X Y) := by
  constructor
  · intro s h
    cases s <;> first | rfl | contradiction
  · intro xs ys hx hy
    obtain ⟨t,ht,H⟩ := mountedSchoolbookBase xs ys
    let n := X+Y
    let v := represented id xs * represented id ys
    have Fit : v < 2^n := by simpa only [hx,hy] using prefixProductFits xs ys ys.length (Nat.le_refl _)
    let bits := canonicalBits n v
    rw [hx,hy] at ht
    have R : execute schoolbookProductTick t
        (schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩) =
        (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],bits⟩⟩,[]) := by
      simpa only [hx,hy,bits,n,v] using H
    exact ⟨t,ht,bits,by simp [schoolbookMountedProduct,R],by simp [schoolbookMountedProduct,R],
      baseCanonValue _ _ Fit,(canonicalBits_length _ _).le⟩

/-- Original wipe ingress, with three owned work heads and the already
consumed right operand. Left and completed product remain owned. -/
def schoolbookWipeInput (acc ruler delay right left product : WordHead) : SchoolbookProductState :=
  .wipe ⟨eraseStart acc,eraseStart ruler,eraseStart delay,right⟩ left product

/-- Expose the parallel run of the existing wipe phase to an enclosing
controller. The exact original wipe ticks are reused, including
rewinding the right operand and the final clean gate. -/
theorem mountedSchoolbookWipeRoute {S : Type} (tick : S → S × List Bool)
    (wrap : SchoolbookProductState → S)
    (step : ∀ s, (match s with | .wipe .. => true | _ => false) = true →
      tick (wrap s)=(wrap (schoolbookProductTick s).1,(schoolbookProductTick s).2))
    (accPast accRest ruler delay ys : List Bool) (left product : WordHead) (cap : Nat)
    (A : eraseCost accPast accRest ≤ cap) (R : eraseCost [] ruler ≤ cap)
    (D : eraseCost [] delay ≤ cap) (Y : ys.length ≤ cap) :
    ChargedSegment tick
      (wrap (schoolbookWipeInput ⟨accPast,accRest⟩ ⟨[],ruler⟩ ⟨[],delay⟩ ⟨ys.reverse,[]⟩ left product))
      (wrap (.ready ⟨blankSchoolbookWork,left,⟨[],ys⟩,product⟩)) [] (cap+1) := by
  let work : SchoolbookWipe := ⟨⟨.gather,accPast,accRest⟩,⟨.gather,[],ruler⟩,⟨.gather,[],delay⟩,⟨ys.reverse,[]⟩⟩
  let clean : EraseHead Bool := ⟨.ready,[],[]⟩
  have E : execute wipeSchoolbookTick cap work = (⟨clean,clean,clean,⟨[],ys⟩⟩,[]) := by
    rw [schoolbookWipeRun]
    change ((⟨(execute eraseHeadTick cap ⟨.gather,accPast,accRest⟩).1,
      (execute eraseHeadTick cap ⟨.gather,[],ruler⟩).1,
      (execute eraseHeadTick cap ⟨.gather,[],delay⟩).1,backView cap ⟨ys.reverse,[]⟩⟩ : SchoolbookWipe),[]) = _
    rw [eraseHeadAtCap _ _ _ A,eraseHeadAtCap _ _ _ R,eraseHeadAtCap _ _ _ D,backViewWhole _ _ Y]
  exact toomChargedRoute wipeSchoolbookTick tick cleanSchoolbook
    (fun s => wrap (.wipe s left product))
    (fun s => wrap (.ready ⟨⟨erasePort s.acc,erasePort s.ruler,erasePort s.delay⟩,left,s.right,product⟩))
    schoolbookWipeIdle
    (fun s H => by rw [step (.wipe s left product) rfl]; simp only [schoolbookProductTick,H,Bool.false_eq_true,ite_false])
    (fun s H => by rw [step (.wipe s left product) rfl]; simp only [schoolbookProductTick,H,ite_true])
    E rfl

end PrimeFieldTapeLedger.ReducedAddTape
