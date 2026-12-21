import PrimeFieldFactorization.SetupRawCandidateDiscriminant
import PrimeFieldFactorization.SetupRawCandidateCongruence
import PrimeFieldFactorization.SetupRawCandidateExclusions

namespace PrimeFieldSetupLedger.RawCandidateIngress
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job Stage)
open PrimeFieldFactorization.ConductorScan (Data)
abbrev Reader := RawCandidateDiscriminant.State
abbrev Cursor := RawCandidateLower.Cursor
abbrev Token := RawCandidateLower.Cell
abbrev Trial := ConductorTrialPrimeTape.State
abbrev Gate := ConductorGateTape.State
abbrev Opposed := RawCandidateTrial.Opposed

/-- All three more dividend tracks are distinct physical heads.
The cold head remains just to the left of its image; its right move
and any root/packet access belong to the successful split continuation. -/
structure Copies where
  congruence : Opposed
  square : Opposed
  cold : Opposed

private def Copies.put (h : Copies) (b : Bool) : Copies :=
  ⟨h.congruence.writeLeft b,h.square.writeLeft b,h.cold.writeLeft b⟩

private def side (a : Reader) (h : Copies) : Copies :=
  match a with
  | .prepare (.fanout (.loading s _ _) _ _) _ _ =>
    match s.rest with
    | .data b::_ => h.put b
    | _ => h
  | _ => h

structure Banks where
  trial : RawCandidateTrial.DivisorPorts
  discriminant : RawCandidateDiscriminant.Rows
  D : List Bool
  fixed : RawCandidateCongruence.Divisors

structure Leases where
  trial : Trial
  discriminant : Job
  congruence : Job
  square : Job
  cold : Opposed

structure Mounted where
  gate : Gate
  trial : Trial
  candidate : Cursor
  comparisons : RawCandidateExclusions.InputHead
  cold : Opposed

inductive State where
  | reading (old : Reader) (extra : Copies) (fixed : RawCandidateCongruence.Divisors)
      (comparisons : RawCandidateExclusions.InputHead)
  | pairing (old : RawCandidateExclusions.State) (parked : Leases)
  | ready (m : Mounted)

/-- Existing fixed D, r, r² and comparison frames only; none is a job
or contains a supplied candidate word. All six candidate copies start
empty (or in the discriminator's bounded blank interval). -/
def start (src : Cursor) (comp : RawCandidateExclusions.InputHead) (b : Banks) : State :=
  .reading (RawCandidateDiscriminant.start src [] b.trial b.discriminant b.D)
    ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ b.fixed comp

def relay (h : Copies) (f : RawCandidateCongruence.Divisors)
    (t : Trial) (rows : RawCandidateDiscriminant.Rows) (d : List Bool) : Leases :=
  ⟨t,RawCandidateDiscriminant.discriminatorAt d rows,
    .residue .congruence (RawCandidateCongruence.mounted h.congruence f.congruence),
    .residue .square (RawCandidateCongruence.mounted h.square f.square),h.cold⟩

private def installed (p : Leases) (lower : ConductorGateTape.Lower.State)
    (src : Cursor) (cmp : RawCandidateExclusions.InputHead) (direct avoid : Job) : Mounted :=
  ⟨.running (.lower lower)
      [direct,p.discriminant,avoid,p.congruence,p.square] [],
    p.trial,src,cmp,p.cold⟩

/-- One predecessor reader (the old three-destination reader) is
ticked. The other three heads write only on one of its accepted
data reads. The fixed divisors and exclusions remain parked until
handoff. The two congruence heads then settle together; the third
extra head deliberately does not settle. The exclusion controller
loans the real lower head, which is not read from the raw tape again. -/
def tick : State → State × List (Stage × Bool)
  | .reading (.prepare (.lower g src trial) rows d) h f c =>
    (.pairing (.entry (.gate g src) c) (relay h f trial rows d),[])
  | .reading a h f c =>
    let z := (RawCandidateDiscriminant.tick a).1
    let h' := match z with | .malformed _ _ _ => h | _ => side a h
    (.reading z h' f c,[])
  | .pairing (.paired (.running (.lower low) [] []) s c x y) p =>
    (.ready (installed p low s c x y),[])
  | .pairing a p => (.pairing (RawCandidateExclusions.tick a).1 p,[])
  | .ready m =>
    let z := ConductorGateTape.tick m.gate
    (.ready {m with gate := z.1},z.2)

private def row (b : Bool) : Cell := .raw ⟨false,false,b⟩

/-- The synchronized write lemma treats all three extra ports uniformly;
the underlying old reader still owns the other three physical ports
and the only raw source cursor. -/
theorem six_writes (bs lo hi r sq cold : List Bool) (past rest : List Token)
    (todo : List Job) (trial : RawCandidateTrial.DivisorPorts) (l t : List Cell)
    (spare : List Unit) (d : List Bool) (fixed : RawCandidateCongruence.Divisors)
    (comp : RawCandidateExclusions.InputHead) :
    execute tick bs.length
      (.reading (.prepare (.fanout (.loading ⟨past,bs.map .data++rest⟩ lo todo) ⟨hi⟩ trial)
        ⟨l,List.replicate bs.length ()++spare,t⟩ d) ⟨⟨r⟩,⟨sq⟩,⟨cold⟩⟩ fixed comp) =
      (.reading (.prepare (.fanout (.loading ⟨bs.reverse.map .data++past,rest⟩
        (bs.reverse++lo) todo) ⟨bs.reverse++hi⟩ trial)
        ⟨bs.reverse.map row++l,spare,t⟩ d)
        ⟨⟨bs.reverse++r⟩,⟨bs.reverse++sq⟩,⟨bs.reverse++cold⟩⟩ fixed comp,[]) := by
  induction bs generalizing lo hi r sq cold past l with
  | nil => rfl
  | cons b bs ih =>
    have step :
      tick (.reading (.prepare (.fanout (.loading
          ⟨past,(b::bs).map .data++rest⟩ lo todo) ⟨hi⟩ trial)
          ⟨l,List.replicate (bs.length+1) ()++spare,t⟩ d)
          ⟨⟨r⟩,⟨sq⟩,⟨cold⟩⟩ fixed comp) =
        (.reading (.prepare (.fanout (.loading ⟨.data b::past,bs.map .data++rest⟩
            (b::lo) todo) ⟨b::hi⟩ trial) ⟨row b::l,List.replicate bs.length ()++spare,t⟩ d)
          ⟨⟨b::r⟩,⟨b::sq⟩,⟨b::cold⟩⟩ fixed comp,[]) := rfl
    rw [List.length_cons,execute.eq_2,step]
    simp only [ih,List.nil_append,List.reverse_cons,List.append_assoc,List.map_append,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append]

private theorem rewind (p s : List Bool) (src : Cursor) (todo : List Job) (o : Opposed)
    (trial : RawCandidateTrial.DivisorPorts) (l r : List Cell) (d : List Bool)
    (h : Copies) (fixed : RawCandidateCongruence.Divisors) (comp : RawCandidateExclusions.InputHead) :
    execute tick (p.length+1)
      (.reading (.prepare (.fanout (.rewind src p s todo) o trial)
        ⟨p.map row++l,[],r⟩ d) h fixed comp) =
      (.reading (.prepare (.fanout (.expectTag src (p.reverse++s) todo) o trial)
        ⟨l,[],p.reverse.map row++r⟩ d) h fixed comp,[]) := by
  induction p generalizing s r with
  | nil => rfl
  | cons b bs ih =>
    have step : tick (.reading (.prepare (.fanout (.rewind src (b::bs) s todo) o trial)
        ⟨(b::bs).map row++l,[],r⟩ d) h fixed comp) =
      (.reading (.prepare (.fanout (.rewind src bs (b::s) todo) o trial)
        ⟨bs.map row++l,[],row b::r⟩ d) h fixed comp,[]) := rfl
    rw [List.length_cons,execute.eq_2,step]
    simp [ih,List.reverse_cons,List.append_assoc]

private def equalCopies (bs : List Bool) : Copies := ⟨⟨bs⟩,⟨bs⟩,⟨bs⟩⟩

def banks (w : Nat) (d : Data) (trialTail : List Cell) : Banks :=
  ⟨RawCandidateTrial.DivisorPorts.two w trialTail,RawCandidateDiscriminant.blank w [],
    (canonicalBits w d.D).reverse,RawCandidateCongruence.divisorPair w w d.r [] []⟩

private theorem before_tag (bs : List Bool) (past rest : List Token)
    (trial : RawCandidateTrial.DivisorPorts) (tail : List Cell) (d : List Bool)
    (f : RawCandidateCongruence.Divisors) (comp : RawCandidateExclusions.InputHead) :
    execute tick (2*bs.length+2) (start ⟨past,bs.map .data++ .port::rest⟩ comp
      ⟨trial,RawCandidateDiscriminant.blank bs.length tail,d,f⟩) =
      (.reading (.prepare (.fanout
        (.expectTag ⟨.port::(bs.reverse.map .data++past),rest⟩ bs []) ⟨bs.reverse⟩ trial)
        (RawCandidateDiscriminant.readyRows bs tail) d) (equalCopies bs.reverse) f comp,[]) := by
  have P := six_writes bs [] [] [] [] [] past (.port::rest) [] trial [.start] (.stop::tail) [] d f comp
  simp only [List.append_nil] at P
  let c : Cursor := ⟨.port::(bs.reverse.map .data++past),rest⟩
  let h := equalCopies bs.reverse
  have Q : tick (.reading (.prepare (.fanout (.loading
      ⟨bs.reverse.map .data++past,.port::rest⟩ bs.reverse []) ⟨bs.reverse⟩ trial)
      ⟨bs.reverse.map row++[.start],[],.stop::tail⟩ d) h f comp) =
    (.reading (.prepare (.fanout (.rewind c bs.reverse [] []) ⟨bs.reverse⟩ trial)
      ⟨bs.reverse.map row++[.start],[],.stop::tail⟩ d) h f comp,[]) := rfl
  have R := rewind bs.reverse [] c [] ⟨bs.reverse⟩ trial [.start] (.stop::tail) d h f comp
  have N : 2*bs.length+2=bs.length+(bs.reverse.length+1+1) := by
    simp only [List.length_reverse]
    omega
  rw [N,start,RawCandidateDiscriminant.start,RawCandidateTrial.start,RawCandidateLower.start,
    RawCandidateDiscriminant.blank,execute_add,P]
  change execute tick (bs.reverse.length+1+1)
      (.reading (.prepare (.fanout (.loading
        ⟨bs.reverse.map .data++past,.port::rest⟩ bs.reverse []) ⟨bs.reverse⟩ trial)
        ⟨bs.reverse.map row++[.start],[],.stop::tail⟩ d) h f comp) = _
  rw [execute.eq_2,Q]
  simp only [R,List.reverse_reverse,List.append_nil,c,h,RawCandidateDiscriminant.readyRows]
  rfl

/-- One frame, one raw cursor advance, a common rewind of the lower
and discriminator ports, then actual trial and congruence settlement.
The cold copy is still parked on its blank; no cold data was read. -/
theorem framed_pairing (bs : List Bool) (past rest : List Token)
    (trial : RawCandidateTrial.DivisorPorts) (tail : List Cell) (d : List Bool)
    (f : RawCandidateCongruence.Divisors) (comp : RawCandidateExclusions.InputHead) :
    let src := RawCandidateLower.installed bs past rest
    let leases := relay (equalCopies bs.reverse) f
      (RawCandidateTrial.settle ⟨bs.reverse⟩ trial) (RawCandidateDiscriminant.readyRows bs tail) d
    execute tick (2*bs.length+5) (start ⟨past,RawCandidateLower.frame bs++rest⟩ comp
      ⟨trial,RawCandidateDiscriminant.blank bs.length tail,d,f⟩) =
      (.pairing (.entry (.gate (RawCandidateLower.lowerAt bs []) src) comp) leases,[]) := by
  have E : RawCandidateLower.frame bs++rest=bs.map .data++ .port::.frame ()::rest := by
    simp [RawCandidateLower.frame,List.append_assoc]
  rw [E,show 2*bs.length+5=(2*bs.length+2)+3 by omega,execute_add,before_tag]
  have C : RawCandidateLower.installed bs past rest =
      ⟨.frame ()::.port::(bs.reverse.map .data++past),rest⟩ := by
    simp [RawCandidateLower.installed,RawCandidateLower.frame,List.reverse_append,List.map_reverse]
  rw [C]
  rfl

private def paired : RawCandidateExclusions.State → Bool
  | .paired (.running (.lower _) [] []) _ _ _ _ => true
  | _ => false

private theorem exclusion_idle (a : RawCandidateExclusions.State) (h : paired a=true) :
    RawCandidateExclusions.tick a=(a,[]) := by
  cases a <;> first | rfl | cases h

private theorem exclusion_follow (a : RawCandidateExclusions.State) (p : Leases)
    (h : paired a=false) :
    tick (.pairing a p)=(.pairing (RawCandidateExclusions.tick a).1 p,[]) := by
  cases a with
  | paired q src c x y =>
    cases q with
    | finished => rfl
    | running j todo done =>
      cases j <;> try rfl
      rename_i low
      cases todo <;> cases done <;> first | rfl | cases h
  | _ => rfl

/-- The wrapped controller has the same physical pair-tape trace up
to its first return; any stuttering ticks of the old endpoint can be
dropped, not charged as fictitious work. -/
private theorem follow_exclusions (a z : RawCandidateExclusions.State) (p : Leases) (n : Nat)
    (E : (execute RawCandidateExclusions.tick n a).1=z) :
    ChargedSegment tick (.pairing a p) (.pairing z p) [] n := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst z
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases H : paired a with
    | true =>
      have F (k : Nat) : execute RawCandidateExclusions.tick k a=(a,[]) := by
        induction k with
        | zero => rfl
        | succ k j => simp only [execute.eq_2,exclusion_idle a H,j,List.nil_append]
      rw [F] at E
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      rw [execute.eq_2] at E
      obtain ⟨j,hj,J⟩ := ih (RawCandidateExclusions.tick a).1 E
      refine ⟨j+1,by omega,?_⟩
      simp only [execute.eq_2,exclusion_follow a p H,J,List.nil_append]

private theorem disc_cols (w q : Nat) :
    (canonicalBits w q).map row=(encode w 0 0 q).map Cell.raw := by
  induction w generalizing q with
  | zero => rfl
  | succ w ih =>
    change row (low q)::(canonicalBits w (q/2)).map row =
      row (low q)::(encode w 0 0 (q/2)).map Cell.raw
    rw [ih]

def compFrame (w : Nat) (d : Data) (rest : List RawCandidateExclusions.Input) :
    List RawCandidateExclusions.Input :=
  RawCandidateExclusions.block ([d.r,d.p].map (canonicalBits w)) ++
    RawCandidateExclusions.block (d.avoid.map (canonicalBits w)) ++ rest

def compAt (w : Nat) (d : Data) (past rest : List RawCandidateExclusions.Input) :
    RawCandidateExclusions.InputHead :=
  ⟨(RawCandidateExclusions.block (d.avoid.map (canonicalBits w))).reverse++
    (RawCandidateExclusions.block ([d.r,d.p].map (canonicalBits w))).reverse++past,rest⟩

def ingressCost (w count : Nat) : Nat :=
  (2*w+5)+(1+RawCandidateExclusions.cost w 2+1+RawCandidateExclusions.cost w count+1)+1

/-- The entire old six-job gate and the whole old trial *input* are
literal results of a single raw candidate frame. The only other
numeric inputs are the independently supplied fixed/authenticated
rows and comparison frames; the unrun trial and the parked cold
head have not acted as Boolean oracles. -/
theorem canonical_gate_trial (w q : Nat) (d : Data) (past rest : List Token)
    (cp cr : List RawCandidateExclusions.Input) (trialTail : List Cell) :
    let bs := canonicalBits w q
    ChargedSegment tick
      (start ⟨past,RawCandidateLower.frame bs++rest⟩ ⟨cp,compFrame w d cr⟩ (banks w d trialTail))
      (.ready ⟨ConductorGateTape.start w d q,ConductorTrialPrimeTape.mounted w q 2 trialTail,
        RawCandidateLower.installed bs past rest,compAt w d cp cr,⟨bs.reverse⟩⟩)
      [] (ingressCost w d.avoid.length) := by
  let bs := canonicalBits w q
  let src := RawCandidateLower.installed bs past rest
  let b := banks w d trialTail
  let comp : RawCandidateExclusions.InputHead := ⟨cp,compFrame w d cr⟩
  let lease := relay (equalCopies bs.reverse) b.fixed
    (RawCandidateTrial.settle ⟨bs.reverse⟩ b.trial)
    (RawCandidateDiscriminant.readyRows bs []) b.D
  have W : bs.length=w := by simp [bs,canonicalBits,encode_length]
  have F : ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ comp b)
      (.pairing (.entry (.gate (RawCandidateLower.lowerAt bs []) src) comp) lease) [] (2*w+5) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    simpa only [W,b,banks,src,lease] using
      framed_pairing bs past rest b.trial [] b.D b.fixed comp
  let lower : ConductorGateTape.Lower.State := ⟨.low,[],bs⟩
  let j := Job.exclude true (ConductorGateTape.Exclusion.start w q [d.r,d.p] [])
  let k := Job.exclude false (ConductorGateTape.Exclusion.start w q d.avoid [])
  let pairTime := 1+RawCandidateExclusions.cost w 2+1+RawCandidateExclusions.cost w d.avoid.length+1
  let pairEnd : RawCandidateExclusions.State :=
    .paired (RawCandidateLower.lowerAt bs []) src (compAt w d cp cr) j k
  have E : execute RawCandidateExclusions.tick pairTime
      (.entry (.gate (RawCandidateLower.lowerAt bs []) src) comp) = (pairEnd,[]) := by
    exact RawCandidateExclusions.original_exclusions w q d.r d.p d.avoid cp cr src []
  have P := follow_exclusions _ _ lease _ (congrArg Prod.fst E)
  have S : tick (.pairing pairEnd lease) = (.ready (installed lease lower src (compAt w d cp cr) j k),[]) := rfl
  have A : installed lease lower src (compAt w d cp cr) j k =
      ⟨ConductorGateTape.start w d q,ConductorTrialPrimeTape.mounted w q 2 trialTail,
        src,compAt w d cp cr,⟨bs.reverse⟩⟩ := by
    have rows : (bs.map row)=(encode w 0 0 q).map Cell.raw := disc_cols w q
    unfold installed
    dsimp only [lease,relay,b,banks,lower,j,k,equalCopies,RawCandidateDiscriminant.discriminatorAt,
      RawCandidateDiscriminant.readyRows]
    change (⟨.running (.lower lower) [j,
      .residue .discriminant ⟨.ready .zero,(canonicalBits w d.D).reverse,
        [.start],bs.map row++[.stop]⟩,k,_,_] [],_,src,compAt w d cp cr,⟨bs.reverse⟩⟩ : Mounted) = _
    rw [rows]
    rfl
  have L : ChargedSegment tick (.pairing pairEnd lease) (.ready (installed lease lower src
      (compAt w d cp cr) j k)) [] 1 := ⟨1,Nat.le_refl _,by simp only [execute.eq_2,S,execute.eq_1,List.nil_append]⟩
  simpa only [ingressCost,pairTime,A,List.nil_append] using (F.join P).join L

/-- After ingress, literal execution of the old gate; neither a trial
nor a cold or candidate/comparison head is opened by these ticks. -/
theorem old_gate_clock (m : Mounted) (n : Nat) :
    let z := execute ConductorGateTape.tick n m.gate
    execute tick n (.ready m)=(.ready {m with gate := z.1},z.2) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

/-- The gate conclusion is for the original raw-ingress run, using the
already proved old predicate theorem. An early rejection keeps the
unrun arithmetic suffix, trial and physical cold head unchanged. -/
theorem canonical_gate_run (w q : Nat) (d : Data) (past rest : List Token)
    (cp cr : List RawCandidateExclusions.Input) (trialTail : List Cell)
    (wQ : q<2^w) (wR : d.r<2^w) (wP : d.p<2^w) (wD : d.D<2^w)
    (wSq : d.r*d.r<2^w) (hr : 0<d.r) (wA : ∀ a ∈ d.avoid, a<2^w) :
    let bs := canonicalBits w q
    let specs := ConductorGateTape.specs w d q
    ∃ completed, ChargedSegment tick
      (start ⟨past,RawCandidateLower.frame bs++rest⟩ ⟨cp,compFrame w d cr⟩ (banks w d trialTail))
      (.ready ⟨.finished (decide (PrimeFieldFactorization.ConductorScan.arithmeticGate d q))
          (ConductorGateTape.unrun specs) completed,
        ConductorTrialPrimeTape.mounted w q 2 trialTail,
        RawCandidateLower.installed bs past rest,compAt w d cp cr,⟨bs.reverse⟩⟩)
      (ConductorGateTape.answers specs)
      (ingressCost w d.avoid.length+ConductorGateTape.budget specs) := by
  let bs := canonicalBits w q
  let specs := ConductorGateTape.specs w d q
  let m : Mounted := ⟨ConductorGateTape.start w d q,ConductorTrialPrimeTape.mounted w q 2 trialTail,
    RawCandidateLower.installed bs past rest,compAt w d cp cr,⟨bs.reverse⟩⟩
  let accept := decide (PrimeFieldFactorization.ConductorScan.arithmeticGate d q)
  obtain ⟨done,j,hj,J⟩ := ConductorGateTape.gate_run w d q wQ wR wP wD wSq hr wA
  let g : Gate := .finished accept (ConductorGateTape.unrun specs) done
  have B : ChargedSegment tick (.ready m) (.ready {m with gate := g})
      (ConductorGateTape.answers specs) (ConductorGateTape.budget specs) := by
    refine ⟨j,hj,?_⟩
    have H := old_gate_clock m j
    change execute tick j (.ready m) =
      let z := execute ConductorGateTape.tick j (ConductorGateTape.start w d q)
      (.ready {m with gate := z.1},z.2) at H
    simpa only [J] using H
  exact ⟨done,by simpa only [List.nil_append] using
    (canonical_gate_trial w q d past rest cp cr trialTail).join B⟩

end PrimeFieldSetupLedger.RawCandidateIngress
