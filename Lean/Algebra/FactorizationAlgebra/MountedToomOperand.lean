import FactorizationAlgebra.MountedToomInterpolation
import PrimeFieldFactorization.LocalWorkspaceErase

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All point tapes have the same actual width required by the child
multiplier. The argument below proves there is a spare sign bit here. -/
def toomPointWidth (w k : Nat) : Nat := w+toomSlack k

def toomPointCount (k : Nat) : Nat := 2*k-1

abbrev ToomPoints (k : Nat) := Fin (toomPointCount k) → WordHead

private def operandFactor {k : Nat} (j : Fin k) (i : Fin (toomPointCount k)) : Int :=
  (i.val^j.val : Nat)

private def retapePoint {k : Nat} (i : Fin (toomPointCount k))
    (other : {j : Fin (toomPointCount k) // j ≠ i} → WordHead) (active : WordHead) : ToomPoints k :=
  fun j => if h : j=i then active else other ⟨j,h⟩

structure ToomOperandPorts where
  source : WordHead
  ruler : WordHead

inductive ToomOperandState (k : Nat) where
  | limb (i : Fin (k+1)) (points : ToomPoints k) (ports : ToomOperandPorts) (scratch delay : WordHead)
  | copy (j : Fin k) (s : RadixWindow) (points : ToomPoints k) (delay : WordHead)
  | site (j : Fin k) (i : Fin (toomPointCount k+1)) (points : ToomPoints k)
      (ports : ToomOperandPorts) (scratch delay : WordHead)
  | add (j : Fin k) (i : Fin (toomPointCount k))
      (inactive : {t : Fin (toomPointCount k) // t ≠ i} → WordHead) (ports : ToomOperandPorts)
      (s : SignedContributionState (operandFactor j i))
  | erase (j : Fin k) (s : EraseHead Bool) (points : ToomPoints k) (ports : ToomOperandPorts) (delay : WordHead)
  | restore (points : ToomPoints k) (ports : ToomOperandPorts) (scratch delay : WordHead)
  | ready (points : ToomPoints k) (ports : ToomOperandPorts) (scratch delay : WordHead)

private def afterLimb {k : Nat} (j : Fin k) : Fin (k+1) :=
  ⟨j.val+1,by have := j.isLt; omega⟩

private def afterSite {k : Nat} (i : Fin (toomPointCount k)) : Fin (toomPointCount k+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private def firstSite (k : Nat) : Fin (toomPointCount k+1) := ⟨0,by omega⟩

private def windowReady (s : RadixWindow) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def signedReady {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private def wipeReady (s : EraseHead Bool) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem windowIdle (s : RadixWindow) (H : windowReady s = true) :
    radixWindowTick s = (s,[]) := by
  cases s with
  | mk phase _ _ _ => cases phase <;> first | rfl | contradiction

private theorem signedIdle {c : Int} (s : SignedContributionState c) (H : signedReady s = true) :
    fixedContributionTick s = (s,[]) := by
  cases s with
  | mk phase _ _ _ => cases phase <;> first | rfl | contradiction

private theorem wipeIdle (s : EraseHead Bool) (H : wipeReady s = true) :
    eraseHeadTick s = (s,[]) := by
  cases s with
  | mk phase _ _ => cases phase <;> first | rfl | contradiction

/-- Per limb, copy an actual raw window into the only limb scratch;
reuse that same mounted word for all fixed site contributions; erase
its cells before reading the next limb. The current point tape is
excluded from the inactive bank while the signed submachine owns it.
There are n fixed point tapes, not a random-access tape of point words. -/
def toomOperandTick {k : Nat} : ToomOperandState k → ToomOperandState k × List Bool
  | .limb i p r scratch delay =>
    if h : i.val < k then (.copy ⟨i.val,h⟩ ⟨.copy,r.source,r.ruler,scratch⟩ p delay,[])
    else (.restore p r scratch delay,[])
  | .copy j s p delay =>
    if windowReady s then (.site j (firstSite k) p ⟨s.product,s.width⟩ s.chunk delay,[])
    else let t := radixWindowTick s; (.copy j t.1 p delay,t.2)
  | .site j i p r scratch delay =>
    if h : i.val < toomPointCount k then
      let i' : Fin (toomPointCount k) := ⟨i.val,h⟩
      (.add j i' (fun t => p t.val) r
        ⟨.scan (fixedCarryZero (operandFactor j i')),p i',delay,scratch⟩,[])
    else (.erase j ⟨.gather,scratch.past,scratch.rest⟩ p r delay,[])
  | .add j i p r s =>
    if signedReady s then
      (.site j (afterSite i) (retapePoint i p s.accumulator) r s.sample s.delay,[])
    else let t := fixedContributionTick s; (.add j i p r t.1,t.2)
  | .erase j s p r delay =>
    if wipeReady s then (.limb (afterLimb j) p r ⟨s.past,s.rest⟩ delay,[])
    else let t := eraseHeadTick s; (.erase j t.1 p r delay,t.2)
  | .restore p r scratch delay =>
    match r.source.past with
    | [] => (.ready p r scratch delay,[])
    | b::bs => (.restore p ⟨⟨bs,b::r.source.rest⟩,r.ruler⟩ scratch delay,[])
  | s@(.ready _ _ _ _) => (s,[])

/-- The actual next operand limb seen from the raw LSB-first source. -/
def toomLimbWord (w : Nat) (source : List Bool) (j : Nat) : List Bool :=
  paddedWindow w (source.drop (w*j))

private def toomPrefixEvaluation (w k : Nat) (source : List Bool) (j i : Nat) : Nat :=
  Nat.ofDigits i ((toomLimbs w k source).take j)

private theorem limbWordValue (w k : Nat) (source : List Bool) (j : Nat) (hj : j < k) :
    represented id (toomLimbWord w source j) = (toomLimbs w k source)[j]?.getD 0 := by
  induction k generalizing j source with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [toomLimbWord,toomLimbs,paddedWindowValue]
    | succ j =>
      have J := ih (source.drop w) j (by omega)
      simpa [toomLimbWord,toomLimbs,List.drop_drop,Nat.mul_succ,Nat.add_comm] using J

private theorem prefixEvaluationStep (w k : Nat) (source : List Bool) (j i : Nat) (hj : j < k) :
    toomPrefixEvaluation w k source (j+1) i =
      toomPrefixEvaluation w k source j i + i^j * represented id (toomLimbWord w source j) := by
  have H : j < (toomLimbs w k source).length := by simpa using hj
  unfold toomPrefixEvaluation
  rw [List.take_succ_eq_append_getElem H,Nat.ofDigits_append,List.length_take,
    Nat.min_eq_left H.le,limbWordValue w k source j hj,List.getElem?_eq_getElem H]
  simp [Nat.ofDigits_cons]

private theorem rawDigitValueFits (w k : Nat) (source : List Bool) :
    ∀ x ∈ toomLimbs w k source, x < 2^w := by
  induction k generalizing source with
  | zero => simp [toomLimbs]
  | succ k ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact (represented_lt id _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
    · exact ih (source.drop w) x h

private theorem ofDigitsRestricted (B i : Nat) (digits : List Nat) (hb : 0 < B)
    (H : ∀ a ∈ digits, a < B) :
    Nat.ofDigits i digits < B*(i+1)^digits.length := by
  induction digits with
  | nil => simpa [Nat.ofDigits] using hb
  | cons a as ih =>
    have L := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
    have A := H a List.mem_cons_self
    have B₀ : B ≤ B*(i+1)^as.length := by
      simpa using Nat.mul_le_mul_left B (Nat.one_le_pow as.length (i+1) (by omega))
    have E : B*(i+1)^(as.length+1) =
        B*(i+1)^as.length+i*(B*(i+1)^as.length) := by rw [pow_succ]; ring
    simp only [Nat.ofDigits_cons,List.length_cons,E]
    have M := Nat.mul_le_mul_left i L.le
    omega

/-- Even the full evaluation at each fixed nonnegative site leaves the
high sign bit clear, and so does every partial evaluation. The point
tape can be passed to the existing q-bit multiplier without resizing. -/
theorem toomPrefixEvaluationFits (w k : Nat) (source : List Bool) (j i : Nat)
    (hk : 0 < k) (hi : i < toomPointCount k) :
    toomPrefixEvaluation w k source j i < 2^(toomPointWidth w k-1) := by
  let digits := (toomLimbs w k source).take j
  have D : ∀ a ∈ digits, a < 2^w := fun a ha =>
    rawDigitValueFits w k source a (List.mem_of_mem_take ha)
  have V := ofDigitsRestricted (2^w) i digits (Nat.two_pow_pos _) D
  change Nat.ofDigits i digits < _
  apply V.trans_le
  have I : i+1 ≤ 2^(toomPointCount k) :=
    (show i+1 ≤ toomPointCount k by omega).trans (Nat.lt_two_pow_self (n := toomPointCount k)).le
  have P₁ := Nat.pow_le_pow_left I digits.length
  have P₂ : digits.length ≤ k := by simp [digits,List.length_take]
  have P₃ : (i+1)^digits.length ≤ (2^toomPointCount k)^k :=
    P₁.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) P₂)
  have K : toomPointCount k*k+k = toomSlack k := by
    rw [← Nat.succ_mul,show (toomPointCount k).succ = 2*k by unfold toomPointCount; omega,toomSlack,Nat.mul_comm]
  have W : w+toomPointCount k*k ≤ toomPointWidth w k-1 := by unfold toomPointWidth; omega
  exact (Nat.mul_le_mul_left _ P₃).trans (by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) W)

private theorem canonicalNatValue (w v : Nat) (fit : v < 2^w) :
    represented id (canonicalBits w v) = v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w v 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem evaluationFitsWide (w k : Nat) (source : List Bool) (j i : Nat)
    (hk : 0 < k) (hi : i < toomPointCount k) :
    toomPrefixEvaluation w k source j i < 2^toomPointWidth w k :=
  (toomPrefixEvaluationFits w k source j i hk hi).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

private theorem evaluationSignedValue (w k : Nat) (source : List Bool) (j i : Nat)
    (hk : 0 < k) (hi : i < toomPointCount k) :
    signedWordValue (canonicalBits (toomPointWidth w k) (toomPrefixEvaluation w k source j i)) =
      (toomPrefixEvaluation w k source j i : Int) := by
  let bits := canonicalBits (toomPointWidth w k) (toomPrefixEvaluation w k source j i)
  have B : (represented id bits : Int) = (toomPrefixEvaluation w k source j i : Int) :=
    congrArg Int.ofNat (canonicalNatValue _ _ (evaluationFitsWide w k source j i hk hi))
  have L : bits.length = toomPointWidth w k := canonicalBits_length _ _
  have K : (toomPrefixEvaluation w k source j i : Int) < (2:Int)^(toomPointWidth w k-1) := by
    exact_mod_cast toomPrefixEvaluationFits w k source j i hk hi
  change (if (represented id bits : Int) < (2:Int)^(bits.length-1)
    then (represented id bits : Int) else (represented id bits : Int)-(2:Int)^bits.length) = _
  rw [L,B,ite_eq_left K]

private def operandPointBank (w k : Nat) (source : List Bool) (limbsDone pointsDone : Nat) :
    ToomPoints k :=
  fun i => ⟨[],canonicalBits (toomPointWidth w k)
    (toomPrefixEvaluation w k source (if i.val<pointsDone then limbsDone+1 else limbsDone) i.val)⟩

private theorem operandPointAdvance (w k : Nat) (source : List Bool) (j : Nat)
    (i : Fin (toomPointCount k)) :
    retapePoint i (fun x => operandPointBank w k source j i.val x.val)
        ⟨[],canonicalBits (toomPointWidth w k) (toomPrefixEvaluation w k source (j+1) i.val)⟩ =
      operandPointBank w k source j (i.val+1) := by
  funext t
  by_cases E : t=i
  · subst t
    simp [retapePoint,operandPointBank]
  · have N : t.val ≠ i.val := fun H => E (Fin.ext H)
    have H : t.val < i.val+1 ↔ t.val < i.val := by omega
    simp [retapePoint,operandPointBank,E,H]

private theorem operandNextBank (w k : Nat) (source : List Bool) (j : Nat) :
    operandPointBank w k source j (toomPointCount k) = operandPointBank w k source (j+1) 0 := by
  funext i
  simp [operandPointBank,i.isLt]

private def operandSourceAfter (w j : Nat) (source : List Bool) : WordHead :=
  ⟨(source.take (w*j)).reverse,source.drop (w*j)⟩

def toomOperandInput (w k : Nat) (source ruler : List Bool) : ToomOperandState k :=
  .limb ⟨0,by omega⟩ (operandPointBank w k source 0 0) ⟨⟨[],source⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩

def toomOperandLimbBudget (w k : Nat) : Nat :=
  4*w+8+toomPointCount k*(2*toomPointWidth w k+4)


private theorem operandPointReceipt (w k : Nat) (source : List Bool) (hk : 0 < k)
    (j : Fin k) (i : Fin (toomPointCount k)) (ports : ToomOperandPorts) :
    let q := toomPointWidth w k
    let scratch : WordHead := ⟨[],toomLimbWord w source j.val⟩
    ChargedSegment toomOperandTick
      (.site j ⟨i.val,by have := i.isLt; omega⟩ (operandPointBank w k source j.val i.val) ports scratch ⟨[],[]⟩)
      (.site j (afterSite i) (operandPointBank w k source j.val (i.val+1)) ports scratch ⟨[],[]⟩)
      [] (2*q+4) := by
  let q := toomPointWidth w k
  let bits := toomLimbWord w source j.val
  let scratch : WordHead := ⟨[],bits⟩
  let old := toomPrefixEvaluation w k source j.val i.val
  let next := toomPrefixEvaluation w k source (j.val+1) i.val
  let acc := canonicalBits q old
  let done := canonicalBits q next
  let c := operandFactor j i
  have E : signedWordValue acc+c*(represented id bits : Int)*2^(([] : List Bool).length) = (next : Int) := by
    have H := prefixEvaluationStep w k source j.val i.val j.isLt
    have W : signedWordValue acc = (old : Int) := evaluationSignedValue w k source j.val i.val hk i.isLt
    rw [W,List.length_nil,pow_zero,mul_one]
    dsimp only [old,next,c,operandFactor,bits]
    exact_mod_cast H.symm
  have Cap : (next : Int) < (2:Int)^(q-1) := by
    exact_mod_cast toomPrefixEvaluationFits w k source (j.val+1) i.val hk i.isLt
  have AL : acc.length = q := canonicalBits_length _ _
  have Pos : 0 < acc.length := by
    rw [AL]
    unfold q toomPointWidth toomSlack
    have H : 0 < k*(2*k) := Nat.mul_pos hk (by omega)
    omega
  have S : ([] : List Bool).length+bits.length ≤ acc.length := by
    rw [AL]
    simp [bits,toomLimbWord,q,toomPointWidth]
  obtain ⟨out,L,V,U⟩ := mountedSignedContribution c acc [] bits Pos S
    (by rw [AL,E]; have H : 0 < (2:Int)^(q-1) := Int.pow_pos (by decide); omega)
    (by rw [AL,E]; exact Cap)
  have Norm : out = done := by
    have Uv : signedWordValue out = (next : Int) := V.trans E
    have Nonneg : 0 ≤ signedWordValue out := by rw [Uv]; exact Int.natCast_nonneg _
    apply sameBits
    · rw [L,AL,show done.length = q from canonicalBits_length _ _]
    · have R : represented id out = next := by
        exact_mod_cast (signedWordNonnegative out Nonneg).symm.trans Uv
      exact R.trans (canonicalNatValue _ _ (evaluationFitsWide w k source (j.val+1) i.val hk i.isLt)).symm
  rw [Norm,AL] at U
  let bank := operandPointBank w k source j.val i.val
  let others : {x : Fin (toomPointCount k) // x ≠ i} → WordHead := fun x => bank x.val
  let middle : ToomOperandState k := .add j i others ports (fixedContributionInput c acc [] bits)
  have A : ChargedSegment toomOperandTick
      (.site j ⟨i.val,by have := i.isLt; omega⟩ bank ports scratch ⟨[],[]⟩) middle [] 1 := by
    exact ⟨1,Nat.le_refl _,by
      simp [execute,toomOperandTick,i.isLt,middle,others,bank,operandPointBank,
        fixedContributionInput,scratch,acc,q,old,c]⟩
  have B : ChargedSegment toomOperandTick middle
      (.site j (afterSite i) (operandPointBank w k source j.val (i.val+1)) ports scratch ⟨[],[]⟩)
      [] (2*q+3) := by
    have R := toomChargedRoute fixedContributionTick toomOperandTick signedReady (.add j i others ports)
      (fun t => .site j (afterSite i) (retapePoint i others t.accumulator) ports t.sample t.delay)
      signedIdle (fun a h => by simp [toomOperandTick,h]) (fun a h => by simp [toomOperandTick,h]) U rfl
    simpa [middle,others,bank,done,q,next,scratch,operandPointAdvance] using R
  obtain ⟨t,ht,H⟩ := A.join B
  exact ⟨t,by omega,H⟩

private theorem operandSitesPrefix (w k : Nat) (source : List Bool) (hk : 0 < k)
    (j : Fin k) (ports : ToomOperandPorts) (t : Nat) (ht : t ≤ toomPointCount k) :
    let q := toomPointWidth w k
    let scratch : WordHead := ⟨[],toomLimbWord w source j.val⟩
    ChargedSegment toomOperandTick
      (.site j (firstSite k) (operandPointBank w k source j.val 0) ports scratch ⟨[],[]⟩)
      (.site j ⟨t,by omega⟩ (operandPointBank w k source j.val t) ports scratch ⟨[],[]⟩)
      [] (t*(2*q+4)) := by
  induction t with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ t ih =>
    let i : Fin (toomPointCount k) := ⟨t,by omega⟩
    have A := ih (by omega)
    have B := operandPointReceipt w k source hk j i ports
    simpa only [Nat.succ_mul,List.nil_append,afterSite,i] using A.join B

private theorem operandSourceStep (w j : Nat) (source : List Bool) :
    (⟨((source.drop (w*j)).take w).reverse++(source.take (w*j)).reverse,
      (source.drop (w*j)).drop w⟩ : WordHead) =
      operandSourceAfter w (j+1) source := by
  simp only [operandSourceAfter,Nat.mul_succ,List.take_add,List.reverse_append,List.drop_drop]

private theorem operandCopyReceipt (w k : Nat) (source ruler : List Bool) (hr : ruler.length = w)
    (j : Fin k) (points : ToomPoints k) :
    let before : ToomOperandPorts := ⟨operandSourceAfter w j.val source,⟨[],ruler⟩⟩
    let after : ToomOperandPorts := ⟨operandSourceAfter w (j.val+1) source,⟨[],ruler⟩⟩
    ChargedSegment toomOperandTick
      (.limb ⟨j.val,by have := j.isLt; omega⟩ points before ⟨[],[]⟩ ⟨[],[]⟩)
      (.site j (firstSite k) points after ⟨[],toomLimbWord w source j.val⟩ ⟨[],[]⟩) [] (2*w+4) := by
  let before : ToomOperandPorts := ⟨operandSourceAfter w j.val source,⟨[],ruler⟩⟩
  let after : ToomOperandPorts := ⟨operandSourceAfter w (j.val+1) source,⟨[],ruler⟩⟩
  let start : RadixWindow := ⟨.copy,before.source,before.ruler,⟨[],[]⟩⟩
  have A : ChargedSegment toomOperandTick
      (.limb ⟨j.val,by have := j.isLt; omega⟩ points before ⟨[],[]⟩ ⟨[],[]⟩)
      (.copy j start points ⟨[],[]⟩) [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomOperandTick,j.isLt,start]⟩
  have E : execute radixWindowTick (2*w+2) start =
      (⟨.ready,after.source,after.ruler,⟨[],toomLimbWord w source j.val⟩⟩,[]) := by
    have K := radixWindowRun ruler (source.drop (w*j.val)) (source.take (w*j.val)).reverse
    rw [hr] at K
    rw [operandSourceStep w j.val source] at K
    exact K
  have B : ChargedSegment toomOperandTick
      (.copy j start points ⟨[],[]⟩)
      (.site j (firstSite k) points after ⟨[],toomLimbWord w source j.val⟩ ⟨[],[]⟩) [] (2*w+3) := by
    exact toomChargedRoute radixWindowTick toomOperandTick windowReady
      (fun t => .copy j t points ⟨[],[]⟩)
      (fun t => .site j (firstSite k) points ⟨t.product,t.width⟩ t.chunk ⟨[],[]⟩)
      windowIdle (fun a h => by simp [toomOperandTick,h]) (fun a h => by simp [toomOperandTick,h]) E rfl
  obtain ⟨t,ht,H⟩ := A.join B
  exact ⟨t,by omega,H⟩

private theorem operandEraseReceipt (w k : Nat) (source : List Bool)
    (j : Fin k) (points : ToomPoints k) (ports : ToomOperandPorts) :
    let bits := toomLimbWord w source j.val
    ChargedSegment toomOperandTick
      (.site j ⟨toomPointCount k,by omega⟩ points ports ⟨[],bits⟩ ⟨[],[]⟩)
      (.limb (afterLimb j) points ports ⟨[],[]⟩ ⟨[],[]⟩) [] (2*w+4) := by
  let bits := toomLimbWord w source j.val
  let waste : EraseHead Bool := ⟨.gather,[],bits⟩
  have A : ChargedSegment toomOperandTick
      (.site j ⟨toomPointCount k,by omega⟩ points ports ⟨[],bits⟩ ⟨[],[]⟩)
      (.erase j waste points ports ⟨[],[]⟩) [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomOperandTick,waste]⟩
  have E : execute eraseHeadTick (2*w+2) waste = (⟨.ready,[],[]⟩,[]) := by
    simpa [waste,eraseCost,bits,toomLimbWord] using eraseHeadRun [] bits
  have B : ChargedSegment toomOperandTick
      (.erase j waste points ports ⟨[],[]⟩)
      (.limb (afterLimb j) points ports ⟨[],[]⟩ ⟨[],[]⟩) [] (2*w+3) := by
    exact toomChargedRoute eraseHeadTick toomOperandTick wipeReady
      (fun t => .erase j t points ports ⟨[],[]⟩)
      (fun t => .limb (afterLimb j) points ports ⟨t.past,t.rest⟩ ⟨[],[]⟩)
      wipeIdle (fun a h => by simp [toomOperandTick,h]) (fun a h => by simp [toomOperandTick,h]) E rfl
  obtain ⟨t,ht,H⟩ := A.join B
  exact ⟨t,by omega,H⟩

private theorem operandLimbReceipt (w k : Nat) (source ruler : List Bool) (hr : ruler.length = w)
    (hk : 0 < k) (j : Fin k) :
    let before : ToomOperandPorts := ⟨operandSourceAfter w j.val source,⟨[],ruler⟩⟩
    let after : ToomOperandPorts := ⟨operandSourceAfter w (j.val+1) source,⟨[],ruler⟩⟩
    ChargedSegment toomOperandTick
      (.limb ⟨j.val,by have := j.isLt; omega⟩ (operandPointBank w k source j.val 0) before ⟨[],[]⟩ ⟨[],[]⟩)
      (.limb (afterLimb j) (operandPointBank w k source (j.val+1) 0) after ⟨[],[]⟩ ⟨[],[]⟩)
      [] (toomOperandLimbBudget w k) := by
  let p := operandPointBank w k source j.val 0
  let after : ToomOperandPorts := ⟨operandSourceAfter w (j.val+1) source,⟨[],ruler⟩⟩
  have Copy := operandCopyReceipt w k source ruler hr j p
  have Eval := operandSitesPrefix w k source hk j after (toomPointCount k) (Nat.le_refl _)
  have Erase := operandEraseReceipt w k source j (operandPointBank w k source j.val (toomPointCount k)) after
  obtain ⟨t,ht,H⟩ := (Copy.join Eval).join Erase
  exact ⟨t,by unfold toomOperandLimbBudget; omega,by simpa only [operandNextBank,p,after,List.nil_append] using H⟩

private theorem operandLimbsPrefix (w k : Nat) (source ruler : List Bool) (hr : ruler.length = w)
    (hk : 0 < k) (t : Nat) (ht : t ≤ k) :
    ChargedSegment toomOperandTick (toomOperandInput w k source ruler)
      (.limb ⟨t,by omega⟩ (operandPointBank w k source t 0)
        ⟨operandSourceAfter w t source,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      [] (t*toomOperandLimbBudget w k) := by
  induction t with
  | zero =>
    exact ⟨0,Nat.zero_le _,by simp [execute,toomOperandInput,operandSourceAfter]⟩
  | succ t ih =>
    let j : Fin k := ⟨t,by omega⟩
    have A := ih (by omega)
    have B := operandLimbReceipt w k source ruler hr hk j
    simpa only [Nat.succ_mul,List.nil_append,afterLimb,j] using A.join B

private theorem operandRestoreRun {k : Nat} (points : ToomPoints k)
    (ps rs : List Bool) (ruler scratch delay : WordHead) :
    execute toomOperandTick (ps.length+1) (.restore points ⟨⟨ps,rs⟩,ruler⟩ scratch delay) =
      (.ready points ⟨⟨[],ps.reverse++rs⟩,ruler⟩ scratch delay,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [toomOperandTick,ih,List.reverse_cons,List.append_assoc]

/-- Complete charged evaluation bank for one actual operand. Every source
limb is copied from the raw LSB-first stream, reused at all fixed sites,
and erased before the next limb. The source and ruler are restored, and
the exactly-q-bit site words are positioned at their actual tape origins.
The mounted zero point tapes, blank scratch/delay and width ruler are
initial preparations, not part of this transaction. -/
theorem mountedToomOperand (w k : Nat) (source ruler : List Bool) (hk : 0 < k)
    (hr : ruler.length = w) :
    ChargedSegment toomOperandTick (toomOperandInput w k source ruler)
      (.ready (fun i => ⟨[],toomNodeWord w k i.val source⟩)
        ⟨⟨[],source⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      [] (k*toomOperandLimbBudget w k+source.length+2) := by
  let p := operandPointBank w k source k 0
  let final := operandSourceAfter w k source
  have A := operandLimbsPrefix w k source ruler hr hk k (Nat.le_refl _)
  have B : ChargedSegment toomOperandTick
      (.limb ⟨k,by omega⟩ p ⟨final,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (.restore p ⟨final,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩) [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomOperandTick]⟩
  have O : p = fun i => ⟨[],toomNodeWord w k i.val source⟩ := by
    funext i
    simp [p,operandPointBank,toomPrefixEvaluation,toomNodeWord,toomPointWidth,
      List.take_of_length_le]
  have C : ChargedSegment toomOperandTick
      (.restore p ⟨final,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (.ready p ⟨⟨[],source⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩) [] (source.length+1) := by
    refine ⟨final.past.length+1,?_,?_⟩
    · simp [final,operandSourceAfter,List.length_take]
    · have Z : final.past.reverse++final.rest = source := by simp [final,operandSourceAfter]
      rw [← Z]
      exact operandRestoreRun p final.past final.rest ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩
  obtain ⟨t,ht,H⟩ := (A.join B).join C
  rw [← O]
  exact ⟨t,by omega,H⟩

/-- Under the actual source-length capacity, the produced site bank is
for the whole operand, not for a truncated prefix. -/
theorem mountedToomWholeOperand (w k : Nat) (source ruler : List Bool) (hk : 0 < k)
    (hr : ruler.length = w) (fits : source.length ≤ k*w) :
    Nat.ofDigits (2^w) (toomLimbs w k source) = represented id source ∧
    ChargedSegment toomOperandTick (toomOperandInput w k source ruler)
      (.ready (fun i => ⟨[],toomNodeWord w k i.val source⟩)
        ⟨⟨[],source⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      [] (k*toomOperandLimbBudget w k+source.length+2) :=
  ⟨toomLimbsValue w k source fits,mountedToomOperand w k source ruler hk hr⟩

end PrimeFieldTapeLedger.ReducedAddTape
