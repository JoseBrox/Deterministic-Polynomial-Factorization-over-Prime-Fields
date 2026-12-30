import PrimeFieldFactorization.SetupRawCandidateLower
import PrimeFieldFactorization.ConductorTrialPrimeTape

namespace PrimeFieldSetupLedger.RawCandidateTrial
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job Stage)
abbrev Raw := RawCandidateLower.State
abbrev Cursor := RawCandidateLower.Cursor
abbrev Token := RawCandidateLower.Cell
abbrev Trial := ConductorTrialPrimeTape.State
abbrev Gate := ConductorGateTape.State

/-- At each write the trial head is on the fresh blank immediately to
the left of these occupied cells. The write-left step writes the
current blank and exposes a fresh blank to its left. No rewind of
the source, or traversal of the new word, is needed for this port. -/
structure Opposed where
  rightOfBlank : List Bool

def Opposed.writeLeft (s : Opposed) (b : Bool) : Opposed := ⟨b::s.rightOfBlank⟩

/-- These are the already mounted, stationary divisor workspace rows.
They supply no candidate input or trial result. -/
structure DivisorPorts where
  left : List Cell
  right : List Cell

/-- Used for the compatibility theorem and fixtures, not the loader. -/
def DivisorPorts.two (w : Nat) (tail : List Cell) : DivisorPorts :=
  ⟨[.start],(encode w 0 0 2).map .raw++ .stop::tail⟩

/-- Settlement moves right from the opposing blank to the MSB port.
The existing remainder's stage owns that actual word. -/
def settle (s : Opposed) (d : DivisorPorts) : Trial :=
  .division ⟨⟨.ready .zero,s.rightOfBlank,d.left,d.right⟩,[]⟩

inductive Out where
  | lower (b : Bool)
  | trial (b : Bool)
  deriving DecidableEq

inductive State where
  | fanout (reader : Raw) (opposed : Opposed) (divisor : DivisorPorts)
  | lower (gate : Gate) (source : Cursor) (prepared : Trial)
  | testing (retainedGate : Gate) (source : Cursor) (trial : Trial)
  | refused (retainedGate : Gate) (source : Cursor) (unopenedTrial : Trial)
  | malformed (reader : Raw) (opposed : Opposed) (divisor : DivisorPorts)

def start (s : Cursor) (later : List Job) (d : DivisorPorts) : State :=
  .fanout (RawCandidateLower.start s later) ⟨[]⟩ d

private def copyOnRead (s : Raw) (o : Opposed) : Opposed :=
  match s with
  | .loading c _ _ =>
    match c.rest with
    | .data b::_ => o.writeLeft b
    | _ => o
  | _ => o

private def branch (b : Bool) (q : Gate) (s : Cursor) (t : Trial) : State :=
  if b then .testing q s t else .refused q s t

/-- The single raw read feeds the existing lower reader and a fixed
additional write-left head in the same multi-tape transition. During
the original reader's rewind, the opposing head does not move. The
subsequent settlement tick moves ownership to the ordinary trial
controller. This scoped experiment evaluates only the first lower
probe of the gate; it does not run the remaining gate jobs. -/
def tick : State → State × List Out
  | .fanout (.gate q c) o d => (.lower q c (settle o d),[])
  | .fanout (s@(.malformed _ _ _)) o d => (.malformed s o d,[])
  | .fanout s o d =>
    (.fanout (RawCandidateLower.tick s).1 (copyOnRead s o) d,[])
  | .lower q c t =>
    let z := ConductorGateTape.tick q
    match z.2 with
    | [] => (.lower z.1 c t,[])
    | (.lower,b)::_ => (branch b z.1 c t,[.lower b])
    | _ => (.refused z.1 c t,[])
  | .testing q c t =>
    let z := ConductorTrialPrimeTape.tick t
    (.testing q c z.1,z.2.map .trial)
  | s@(.refused _ _ _) | s@(.malformed _ _ _) => (s,[])

/-- Pay for each source cell once. Both destinations record the same
observed bits. One head is behind a word to be rewound; the opposing
head is already just left of the MSB-first image. -/
theorem one_read_two_heads (bs ds os : List Bool) (past rest : List Token)
    (todo : List Job) (d : DivisorPorts) :
    execute tick bs.length
      (.fanout (.loading ⟨past,bs.map .data++rest⟩ ds todo) ⟨os⟩ d) =
      (.fanout (.loading ⟨bs.reverse.map .data++past,rest⟩ (bs.reverse++ds) todo)
        ⟨bs.reverse++os⟩ d,[]) := by
  induction bs generalizing ds os past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,tick,RawCandidateLower.tick,copyOnRead,
      Opposed.writeLeft,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem lower_rewind (p r : List Bool) (s : Cursor) (todo : List Job)
    (o : Opposed) (d : DivisorPorts) :
    execute tick (p.length+1) (.fanout (.rewind s p r todo) o d) =
      (.fanout (.expectTag s (p.reverse++r) todo) o d,[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,RawCandidateLower.tick,copyOnRead,ih,List.nil_append,List.reverse_cons,
      List.append_assoc,List.cons_append]

private theorem near_tag (bs : List Bool) (past rest : List Token) (todo : List Job)
    (d : DivisorPorts) :
    execute tick (2*bs.length+2) (start ⟨past,bs.map .data++ .port::rest⟩ todo d) =
      (.fanout (.expectTag ⟨.port::(bs.reverse.map .data++past),rest⟩ bs todo) ⟨bs.reverse⟩ d,[]) := by
  have P := one_read_two_heads bs [] [] past (.port::rest) todo d
  let c : Cursor := ⟨.port::(bs.reverse.map .data++past),rest⟩
  have Q : tick (.fanout (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ (bs.reverse++[]) todo)
        ⟨bs.reverse++[]⟩ d) =
      (.fanout (.rewind c bs.reverse [] todo) ⟨bs.reverse⟩ d,[]) := by
    simp [tick,RawCandidateLower.tick,copyOnRead,c]
  have R := lower_rewind bs.reverse [] c todo ⟨bs.reverse⟩ d
  have sum : 2*bs.length+2=bs.length+(bs.reverse.length+1+1) := by
    simp only [List.length_reverse]
    omega
  rw [sum,start,RawCandidateLower.start,execute_add,P]
  change execute tick (bs.reverse.length+1+1)
      (.fanout (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ (bs.reverse++[]) todo)
        ⟨bs.reverse++[]⟩ d) = _
  rw [execute.eq_2,Q]
  simp only [R,List.reverse_reverse,List.append_nil,c]

/-- Same literal frame and exact lower rewind as the original reader,
followed by one charged move off the opposing blank. The input
cursor contains the original unopened suffix; no recomputed bit word
is a runtime operand. -/
theorem frame_settlement (bs : List Bool) (past rest : List Token) (todo : List Job)
    (d : DivisorPorts) :
    execute tick (2*bs.length+4) (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo d) =
      (.lower (RawCandidateLower.lowerAt bs todo) (RawCandidateLower.installed bs past rest)
        (settle ⟨bs.reverse⟩ d),[]) := by
  have E : RawCandidateLower.frame bs++rest=bs.map .data++ .port::.frame ()::rest := by
    simp [RawCandidateLower.frame,List.append_assoc]
  rw [E,show 2*bs.length+4=(2*bs.length+2)+2 by omega,execute_add,near_tag]
  simp [RawCandidateLower.installed,RawCandidateLower.frame,execute,tick,RawCandidateLower.tick,
    copyOnRead,List.reverse_append,List.map_reverse]

theorem settles_mounted_trial (w q : Nat) (tail : List Cell) :
    settle ⟨(canonicalBits w q).reverse⟩ (DivisorPorts.two w tail) =
      ConductorTrialPrimeTape.mounted w q 2 tail := rfl

private def lowerFinish (b : Bool) (p : List Bool) (todo : List Job) : Gate :=
  let j : Job := .lower ⟨.done b,p,[]⟩
  if b then ConductorGateTape.begin todo [j] else .finished false todo [j]

private theorem lower_high (bs p : List Bool) (f : Bool) (todo : List Job) (s : Cursor) (t : Trial) :
    let b := f || bs.any id
    execute tick (bs.length+1) (.lower (.running (.lower ⟨.high f,p,bs⟩) todo []) s t) =
      (branch b (lowerFinish b (bs.reverse++p) todo) s t,[.lower b]) := by
  induction bs generalizing f p with
  | nil => cases f <;> rfl
  | cons b bs ih =>
    have Go : tick (.lower (.running (.lower ⟨.high f,p,b::bs⟩) todo []) s t) =
        (.lower (.running (.lower ⟨.high (f||b),b::p,bs⟩) todo []) s t,[]) := rfl
    rw [List.length_cons,execute.eq_2,Go]
    simp [ih,List.reverse_cons,List.append_assoc,Bool.or_assoc]

/-- The genuine first gate job alone determines the route. False
parks the unread trial; true enters the existing trial preprocessor
with the actual candidate view. All other gate jobs are frozen. -/
theorem run_lower (bs : List Bool) (todo : List Job) (s : Cursor) (t : Trial) :
    let b := bs.tail.any id
    execute tick (bs.length+1) (.lower (RawCandidateLower.lowerAt bs todo) s t) =
      (branch b (lowerFinish b bs.reverse todo) s t,[.lower b]) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have Go : tick (.lower (RawCandidateLower.lowerAt (b::bs) todo) s t) =
        (.lower (.running (.lower ⟨.high false,[b],bs⟩) todo []) s t,[]) := rfl
    rw [List.length_cons,execute.eq_2,Go]
    simp [lower_high,List.reverse_cons]

/-- The first real preprocessing transition consumes the leading
bit at the transferred head, placing it in the actual trial history
and using it as the first carry of the existing remainder machine. -/
theorem first_trial_bit (q : Gate) (s : Cursor) (b : Bool) (bs : List Bool) (d : DivisorPorts) :
    tick (.testing q s (settle ⟨b::bs⟩ d)) =
      (.testing q s (.division ⟨⟨.scan b false,bs,d.left,d.right⟩,[b]⟩),[]) := rfl

theorem trial_projection (q : Gate) (s : Cursor) (t : Trial) (n : Nat) :
    execute tick n (.testing q s t) =
      let z := execute ConductorTrialPrimeTape.tick n t
      (.testing q s z.1,z.2.map .trial) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih,List.map_append]

private theorem has_one (bs : List Bool) (P : 0<represented id bs) : bs.any id=true := by
  induction bs with
  | nil => simp [represented] at P
  | cons b bs ih =>
    cases b with
    | true => rfl
    | false =>
      have Q : 0<represented id bs := by
        simp [represented,bitN] at P
        omega
      exact ih Q

private theorem lower_answer (w q : Nat) (fit : q<2^w) (lo : 2≤q) :
    (canonicalBits w q).tail.any id=true := by
  have A : represented id (canonicalBits w q)=q := by
    simpa only [canonicalBits,represented_map,id_eq] using
      (encode_read w q 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  cases E : canonicalBits w q with
  | nil =>
    have Z := (congrArg (represented id) E).symm.trans A
    change 0=q at Z
    omega
  | cons b bs =>
    have Z := (congrArg (represented id) E).symm.trans A
    change bitN b+2*represented id bs=q at Z
    apply has_one
    change 0<represented id bs
    cases b <;> simp [bitN] at Z <;> omega

private theorem loaded_trial_entry (w q : Nat) (tail : List Cell)
    (todo : List Job) (past rest : List Token) (fit : q < 2^w) (big : 2 < q) :
    let bs := canonicalBits w q
    let s := RawCandidateLower.installed bs past rest
    ChargedSegment tick
      (start ⟨past, RawCandidateLower.frame bs ++ rest⟩ todo (DivisorPorts.two w tail))
      (.testing (lowerFinish true bs.reverse todo) s (ConductorTrialPrimeTape.mounted w q 2 tail))
      [.lower true] ((2 * w + 4) + (w + 1)) := by
  let bs := canonicalBits w q
  let s := RawCandidateLower.installed bs past rest
  let d := DivisorPorts.two w tail
  have W : bs.length=w := by simp [bs,canonicalBits,encode_length]
  have P : ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo d)
      (.lower (RawCandidateLower.lowerAt bs todo) s (ConductorTrialPrimeTape.mounted w q 2 tail)) [] (2*w+4) :=
    ⟨2*w+4,Nat.le_refl _,by simpa only [W,bs,d,settles_mounted_trial] using frame_settlement bs past rest todo d⟩
  have L := run_lower bs todo s (ConductorTrialPrimeTape.mounted w q 2 tail)
  have h : bs.tail.any id=true := lower_answer w q fit (by omega)
  have X : ChargedSegment tick (.lower (RawCandidateLower.lowerAt bs todo) s (ConductorTrialPrimeTape.mounted w q 2 tail))
      (.testing (lowerFinish true bs.reverse todo) s (ConductorTrialPrimeTape.mounted w q 2 tail))
      [.lower true] (w+1) :=
    ⟨_,Nat.le_refl _,by simpa only [W,h,branch,↓reduceIte] using L⟩
  simpa only [List.nil_append] using P.join X

/-- The actual first candidate 4 has already been consumed. The three
spent words and the original divisor-two rows are all still present. -/
theorem loaded_four_false (w : Nat) (tail : List Cell) (fit : 4 < 2^w) :
    let bs := canonicalBits w 4
    ∃ rows : List Digit, rows.length = w ∧ represented Digit.p rows = 2 ∧
      ChargedSegment tick (start ⟨[], RawCandidateLower.frame bs⟩ [] (DivisorPorts.two w tail))
        (.testing (.finished true [] [.lower ⟨.done true, bs.reverse, []⟩])
          (RawCandidateLower.installed bs [] [])
          (.done false (ConductorTrialPrimeTape.candidate w 4) [] [.start]
            (rows.map .raw ++ .stop :: tail)))
        [.lower true] (((2 * w + 4) + (w + 1)) + (ConductorRemainderTape.cost w w + 1)) := by
  let bs := canonicalBits w 4
  let source := RawCandidateLower.installed bs [] []
  let gate : Gate := .finished true [] [.lower ⟨.done true, bs.reverse, []⟩]
  have entry := loaded_trial_entry w 4 tail [] [] [] fit (by decide)
  obtain ⟨rows, size, modulus, n, bound, run⟩ :=
    ConductorTrialPrimeTape.first_divisor_zero w 4 tail fit (by decide) (by decide)
  have trial : ChargedSegment tick
      (.testing gate source (ConductorTrialPrimeTape.mounted w 4 2 tail))
      (.testing gate source
        (.done false (ConductorTrialPrimeTape.candidate w 4) [] [.start]
          (rows.map .raw ++ .stop :: tail))) [] (ConductorRemainderTape.cost w w + 1) :=
    ⟨n, bound, by simp only [trial_projection, run, List.map_nil]⟩
  have E : ChargedSegment tick
      (start ⟨[], RawCandidateLower.frame bs⟩ [] (DivisorPorts.two w tail))
      (.testing gate source (ConductorTrialPrimeTape.mounted w 4 2 tail))
      [.lower true] ((2 * w + 4) + (w + 1)) := by
    simpa only [bs, source, gate, lowerFinish, ↓reduceIte, ConductorGateTape.begin,
      List.append_nil] using entry
  exact ⟨rows, size, modulus, by simpa only [gate, source, List.append_nil] using E.join trial⟩

/-- On a composite admitted candidate, retain the actual returned
trial rows, rather than substituting a freshly mounted divisor.
The composite witness is proof-only and does not choose a transition. -/
theorem loaded_composite (w a : Nat) (tail : List Cell) (fit : a<2^w) (big : 2<a)
    (composite : ∃ d : Nat, 2≤d ∧ d<a ∧ a%d=0) :
    let bs := canonicalBits w a
    ∃ rows : List Digit, rows.length=w ∧
      ChargedSegment tick (start ⟨[],RawCandidateLower.frame bs⟩ [] (DivisorPorts.two w tail))
        (.testing (.finished true [] [.lower ⟨.done true,bs.reverse,[]⟩])
          (RawCandidateLower.installed bs [] [])
          (.done false (ConductorTrialPrimeTape.candidate w a) [] [.start]
            (rows.map .raw++ .stop::tail)))
        [.lower true] (((2*w+4)+(w+1))+ConductorTrialPrimeTape.budget w a) := by
  let bs := canonicalBits w a
  let s := RawCandidateLower.installed bs [] []
  let gate : Gate := .finished true [] [.lower ⟨.done true,bs.reverse,[]⟩]
  have entry := loaded_trial_entry w a tail [] [] [] fit big
  obtain ⟨b,qp,qr,l,r,B,_,D,E⟩ :=
    ConductorTrialPrimeTape.reference_run_heads_with_divisor w a tail fit big
  have bf : b=false := by
    rcases composite with ⟨d,hd,da,hz⟩
    cases b with
    | false => rfl
    | true => exact False.elim ((B.mp rfl) d hd da hz)
  subst b
  obtain ⟨_,rows,_,_,_,_,W,_,rfl,rfl,rfl,rfl⟩ := D rfl
  obtain ⟨n,h,E⟩ := E
  have trial : ChargedSegment tick
      (.testing gate s (ConductorTrialPrimeTape.mounted w a 2 tail))
      (.testing gate s
        (.done false (ConductorTrialPrimeTape.candidate w a) [] [.start]
          (rows.map .raw++ .stop::tail))) [] (ConductorTrialPrimeTape.budget w a) :=
    ⟨n,h,by simp only [trial_projection,E,List.map_nil]⟩
  have mounted : ChargedSegment tick (start ⟨[],RawCandidateLower.frame bs⟩ [] (DivisorPorts.two w tail))
      (.testing gate s (ConductorTrialPrimeTape.mounted w a 2 tail))
      [.lower true] ((2*w+4)+(w+1)) := by
    simpa only [bs,s,gate,lowerFinish,↓reduceIte,ConductorGateTape.begin,List.append_nil] using entry
  exact ⟨rows,W,by simpa only [s,gate,List.append_nil] using mounted.join trial⟩

/-- The already loaded trial retains every original head at its
observed true stop, without a prior primality premise. -/
theorem loaded_trial_heads_with_true_stop (w q : Nat) (tail : List Cell) (todo : List Job) (past rest : List Token)
    (fit : q<2^w) (big : 2<q) :
    let bs := canonicalBits w q
    let s := RawCandidateLower.installed bs past rest
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors q 2) ∧
      (b=true → qp=[] ∧ qr=(ConductorTrialPrimeTape.candidate w q).reverse ∧ l=[.start] ∧
        r=(encode w 0 0 q).map .raw ++ .stop :: tail) ∧
      ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo (DivisorPorts.two w tail))
        (.testing (lowerFinish true bs.reverse todo) s (.done b qp qr l r))
        [.lower true] ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w q) := by
  let bs := canonicalBits w q
  let s := RawCandidateLower.installed bs past rest
  have entry := loaded_trial_entry w q tail todo past rest fit big
  obtain ⟨b,qp,qr,l,r,B,head,_,H⟩ :=
    ConductorTrialPrimeTape.reference_run_heads_with_stops w q tail fit big
  obtain ⟨n,hn,E⟩ := H
  have T : ChargedSegment tick (.testing (lowerFinish true bs.reverse todo) s (ConductorTrialPrimeTape.mounted w q 2 tail))
      (.testing (lowerFinish true bs.reverse todo) s (.done b qp qr l r)) [] (ConductorTrialPrimeTape.budget w q) :=
    ⟨n,hn,by simp only [trial_projection,E,List.map_nil]⟩
  exact ⟨b,qp,qr,l,r,B,head,by simpa only [List.nil_append,List.append_nil] using entry.join T⟩

/-- Execute the actual reference trial, after the physically loaded
frame and the actual lower probe. The supplied width bounds are the
existing reference trial hypotheses, not a primality oracle. -/
theorem loaded_trial_heads (w q : Nat) (tail : List Cell) (todo : List Job) (past rest : List Token)
    (fit : q<2^w) (big : 2<q) :
    let bs := canonicalBits w q
    let s := RawCandidateLower.installed bs past rest
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors q 2) ∧
      (b=true → qp=[] ∧ qr=(ConductorTrialPrimeTape.candidate w q).reverse) ∧
      ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo (DivisorPorts.two w tail))
        (.testing (lowerFinish true bs.reverse todo) s (.done b qp qr l r))
        [.lower true] ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w q) := by
  intro bs s
  obtain ⟨b,qp,qr,l,r,B,P,H⟩ := loaded_trial_heads_with_true_stop w q tail todo past rest fit big
  exact ⟨b,qp,qr,l,r,B,(fun h => ⟨(P h).1,(P h).2.1⟩),H⟩

/-- Same already mounted raw trial, with the exact positive terminal
bank retained for a subsequent Euler loan. No new read or arithmetic. -/
theorem loaded_prime (w q : Nat) (tail : List Cell) (todo : List Job)
    (past rest : List Token) (fit : q<2^w) (big : 2<q)
    (valid : ConductorTrialPrimeTape.nondivisors q 2) :
    let bs := canonicalBits w q
    let s := RawCandidateLower.installed bs past rest
    ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo (DivisorPorts.two w tail))
      (.testing (lowerFinish true bs.reverse todo) s
        (.done true [] (ConductorTrialPrimeTape.candidate w q).reverse [.start]
          ((encode w 0 0 q).map .raw ++ .stop :: tail)))
      [.lower true] ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w q) := by
  intro bs s
  let gate := lowerFinish true bs.reverse todo
  have entry := loaded_trial_entry w q tail todo past rest fit big
  obtain ⟨n,hn,E⟩ := ConductorTrialPrimeTape.reference_run_prime w q tail fit big valid
  have T : ChargedSegment tick
      (.testing gate s (ConductorTrialPrimeTape.mounted w q 2 tail))
      (.testing gate s
        (.done true [] (ConductorTrialPrimeTape.candidate w q).reverse [.start]
          ((encode w 0 0 q).map .raw ++ .stop :: tail))) [] (ConductorTrialPrimeTape.budget w q) :=
    ⟨n,hn,by simp only [trial_projection,E,List.map_nil]⟩
  simpa only [List.append_nil,gate] using entry.join T

theorem loaded_trial (w q : Nat) (tail : List Cell) (todo : List Job) (past rest : List Token)
    (fit : q<2^w) (big : 2<q) :
    let bs := canonicalBits w q
    let s := RawCandidateLower.installed bs past rest
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors q 2) ∧
      ChargedSegment tick (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo (DivisorPorts.two w tail))
        (.testing (lowerFinish true bs.reverse todo) s (.done b qp qr l r))
        [.lower true] ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w q) := by
  intro bs s
  obtain ⟨b,qp,qr,l,r,B,_,H⟩ := loaded_trial_heads w q tail todo past rest fit big
  exact ⟨b,qp,qr,l,r,B,H⟩

end PrimeFieldSetupLedger.RawCandidateTrial
