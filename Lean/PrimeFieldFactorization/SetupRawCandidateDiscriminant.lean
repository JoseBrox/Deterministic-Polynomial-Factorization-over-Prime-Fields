import PrimeFieldFactorization.SetupRawCandidateTrial

namespace PrimeFieldSetupLedger.RawCandidateDiscriminant
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job)
abbrev LowerTrial := RawCandidateTrial.State
abbrev Cursor := RawCandidateLower.Cursor
abbrev Token := RawCandidateLower.Cell
abbrev Gate := ConductorGateTape.State
abbrev Trial := ConductorTrialPrimeTape.State

/-- A real blank interval separates the left anchor from the occupied
right suffix. Once scanning has overwritten that interval, the same
head moves left and exposes the divisor rows in low-to-high order. -/
structure Rows where
  left : List Cell
  blanks : List Unit
  right : List Cell

def blank (w : Nat) (tail : List Cell) : Rows :=
  ⟨[.start],List.replicate w (),.stop::tail⟩

private def row (b : Bool) : Cell := .raw ⟨false,false,b⟩

def readyRows (bs : List Bool) (tail : List Cell) : Rows :=
  ⟨[.start],[],bs.map row++ .stop::tail⟩

/-- The extra track is written on the same local multi-head step as
the raw bit read. The physically present blanks bound the writes.
The port consumes no extra cell on this track. A prematurely closed
or overlong word cannot overwrite the next occupied cell. -/
private def rowsTick (a : LowerTrial) (d : Rows) : Option Rows :=
  match a with
  | .fanout (.loading s _ _) _ _ =>
    match s.rest with
    | .data b::_ =>
      match d.blanks with
      | [] => none
      | _::bs => some ⟨row b::d.left,bs,d.right⟩
    | .port::_ => if d.blanks.isEmpty then some d else none
    | _ => some d
  | .fanout (.rewind _ (_::_) _ _) _ _ =>
    match d.left with
    | (.raw b)::past => some ⟨past,d.blanks,.raw b::d.right⟩
    | _ => none
  | _ => some d

inductive Out where
  | prefix (out : RawCandidateTrial.Out)
  | discriminant (b : Bool)
  deriving DecidableEq

inductive State where
  | prepare (old : LowerTrial) (rows : Rows) (fixedDividend : List Bool)
  | divide (retainedGate : Gate) (unopened : Cursor) (parkedTrial : Trial) (job : Job)
  | malformed (old : LowerTrial) (rows : Rows) (fixedDividend : List Bool)

def start (s : Cursor) (todo : List Job) (trial : RawCandidateTrial.DivisorPorts)
    (rows : Rows) (fixedDividend : List Bool) : State :=
  .prepare (RawCandidateTrial.start s todo trial) rows fixedDividend

def discriminatorAt (d : List Bool) (p : Rows) : Job :=
  .residue .discriminant ⟨.ready .zero,d,p.left,p.right⟩

/-- Park the trial at its actual input boundary after the original
lower probe; this scoped continuation runs the discriminator, not
trial or the other pending gate jobs. The fixed dividend and the
physically produced rows become the actual old job's owned tapes. -/
def tick : State → State × List Out
  | .prepare (.testing q c trial) rows d =>
    (.divide q c trial (discriminatorAt d rows),[])
  | .prepare s rows d =>
    match rowsTick s rows with
    | none => (.malformed s rows d,[])
    | some r =>
      let z := RawCandidateTrial.tick s
      (.prepare z.1 r d,z.2.map .prefix)
  | .divide q c t j =>
    let z := ConductorGateTape.jobTick j
    (.divide q c t z.1,z.2.map .discriminant)
  | s@(.malformed _ _ _) => (s,[])

/-- All three destinations use the one actual raw read. The third
writes one raw modulus column into each existing blank. -/
theorem one_read_three_heads (bs lo hi : List Bool) (past rest : List Token)
    (todo : List Job) (trial : RawCandidateTrial.DivisorPorts) (l r : List Cell)
    (spare : List Unit) (d : List Bool) :
    execute tick bs.length
      (.prepare (.fanout (.loading ⟨past,bs.map .data++rest⟩ lo todo) ⟨hi⟩ trial)
        ⟨l,List.replicate bs.length ()++spare,r⟩ d) =
      (.prepare (.fanout (.loading ⟨bs.reverse.map .data++past,rest⟩ (bs.reverse++lo) todo)
        ⟨bs.reverse++hi⟩ trial) ⟨bs.reverse.map row++l,spare,r⟩ d,[]) := by
  induction bs generalizing lo hi past l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.replicate_succ,List.map_cons,List.cons_append,tick,rowsTick,RawCandidateTrial.tick,
      RawCandidateLower.tick,ih,List.map_nil,List.nil_append]
    simp [List.reverse_cons,List.append_assoc] <;> rfl

private theorem both_rewind (p s : List Bool) (c : Cursor) (todo : List Job)
    (o : RawCandidateTrial.Opposed) (trial : RawCandidateTrial.DivisorPorts)
    (l r : List Cell) (d : List Bool) :
    execute tick (p.length+1)
      (.prepare (.fanout (.rewind c p s todo) o trial) ⟨p.map row++l,[],r⟩ d) =
      (.prepare (.fanout (.expectTag c (p.reverse++s) todo) o trial)
        ⟨l,[],p.reverse.map row++r⟩ d,[]) := by
  induction p generalizing s r with
  | nil => rfl
  | cons b bs ih =>
    have Go : tick (.prepare (.fanout (.rewind c (b::bs) s todo) o trial)
        ⟨(b::bs).map row++l,[],r⟩ d) =
      (.prepare (.fanout (.rewind c bs (b::s) todo) o trial)
        ⟨bs.map row++l,[],row b::r⟩ d,[]) := rfl
    rw [List.length_cons,execute.eq_2,Go]
    simp [ih,List.reverse_cons,List.append_assoc]

private theorem near_tag (bs : List Bool) (past rest : List Token) (todo : List Job)
    (trial : RawCandidateTrial.DivisorPorts) (tail : List Cell) (d : List Bool) :
    execute tick (2*bs.length+2) (start ⟨past,bs.map .data++ .port::rest⟩ todo trial (blank bs.length tail) d) =
      (.prepare (.fanout (.expectTag ⟨.port::(bs.reverse.map .data++past),rest⟩ bs todo) ⟨bs.reverse⟩ trial)
        (readyRows bs tail) d,[]) := by
  have P := one_read_three_heads bs [] [] past (.port::rest) todo trial [.start] (.stop::tail) [] d
  simp only [List.append_nil] at P
  let c : Cursor := ⟨.port::(bs.reverse.map .data++past),rest⟩
  have Q : tick (.prepare (.fanout (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ bs.reverse todo)
        ⟨bs.reverse⟩ trial) ⟨bs.reverse.map row++[.start],[],.stop::tail⟩ d) =
      (.prepare (.fanout (.rewind c bs.reverse [] todo) ⟨bs.reverse⟩ trial)
        ⟨bs.reverse.map row++[.start],[],.stop::tail⟩ d,[]) := rfl
  have R := both_rewind bs.reverse [] c todo ⟨bs.reverse⟩ trial [.start] (.stop::tail) d
  have N : 2*bs.length+2=bs.length+(bs.reverse.length+1+1) := by
    simp only [List.length_reverse]
    omega
  rw [N,start,RawCandidateTrial.start,RawCandidateLower.start,blank,execute_add,P]
  change execute tick (bs.reverse.length+1+1) _ = _
  rw [execute.eq_2,Q]
  simp only [R,List.reverse_reverse,List.append_nil,c,readyRows]

/-- The actual old lower and trial heads settle as before. The third
is already at its left marker and retains the very rows just written. -/
theorem mounted_three (bs : List Bool) (past rest : List Token) (todo : List Job)
    (trial : RawCandidateTrial.DivisorPorts) (tail : List Cell) (d : List Bool) :
    execute tick (2*bs.length+4)
      (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo trial (blank bs.length tail) d) =
    (.prepare (.lower (RawCandidateLower.lowerAt bs todo) (RawCandidateLower.installed bs past rest)
      (RawCandidateTrial.settle ⟨bs.reverse⟩ trial)) (readyRows bs tail) d,[]) := by
  have E : RawCandidateLower.frame bs++rest=bs.map .data++ .port::.frame ()::rest := by
    simp [RawCandidateLower.frame,List.append_assoc]
  rw [E,show 2*bs.length+4=(2*bs.length+2)+2 by omega,execute_add,near_tag]
  simp [RawCandidateLower.installed,RawCandidateLower.frame,execute,tick,rowsTick,
    RawCandidateTrial.tick,RawCandidateLower.tick,List.reverse_append,List.map_reverse] <;> rfl

private theorem relay_high (bs p : List Bool) (f : Bool) (todo : List Job) (s : Cursor)
    (trial : Trial) (r : Rows) (d : List Bool) :
    let a : LowerTrial := .lower (.running (.lower ⟨.high f,p,bs⟩) todo []) s trial
    let z := execute RawCandidateTrial.tick (bs.length+1) a
    execute tick (bs.length+1) (.prepare a r d) = (.prepare z.1 r d,z.2.map .prefix) := by
  induction bs generalizing f p with
  | nil => cases f <;> rfl
  | cons b bs ih =>
    have Q : RawCandidateTrial.tick (.lower (.running (.lower ⟨.high f,p,b::bs⟩) todo []) s trial) =
      (.lower (.running (.lower ⟨.high (f||b),b::p,bs⟩) todo []) s trial,[]) := rfl
    have P : tick (.prepare (.lower (.running (.lower ⟨.high f,p,b::bs⟩) todo []) s trial) r d) =
      (.prepare (.lower (.running (.lower ⟨.high (f||b),b::p,bs⟩) todo []) s trial) r d,[]) := rfl
    let a : LowerTrial := .lower (.running (.lower ⟨.high f,p,b::bs⟩) todo []) s trial
    let a' : LowerTrial := .lower (.running (.lower ⟨.high (f||b),b::p,bs⟩) todo []) s trial
    have X : execute tick (bs.length+1+1) (.prepare a r d) =
        execute tick (bs.length+1) (.prepare a' r d) := by
      rw [execute.eq_2,show tick (.prepare a r d)=(.prepare a' r d,[]) from P]
      rfl
    have Y : execute RawCandidateTrial.tick (bs.length+1+1) a =
        execute RawCandidateTrial.tick (bs.length+1) a' := by
      rw [execute.eq_2,show RawCandidateTrial.tick a=(a',[]) from Q]
      rfl
    change execute tick (bs.length+1+1) (.prepare a r d) =
      let z := execute RawCandidateTrial.tick (bs.length+1+1) a
      (.prepare z.1 r d,z.2.map .prefix)
    rw [X,Y]
    exact ih (b::p) (f||b)

private theorem relay_lower (bs : List Bool) (todo : List Job) (s : Cursor)
    (trial : Trial) (r : Rows) (d : List Bool) :
    let a : LowerTrial := .lower (RawCandidateLower.lowerAt bs todo) s trial
    let z := execute RawCandidateTrial.tick (bs.length+1) a
    execute tick (bs.length+1) (.prepare a r d) = (.prepare z.1 r d,z.2.map .prefix) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have Q : RawCandidateTrial.tick (.lower (RawCandidateLower.lowerAt (b::bs) todo) s trial) =
      (.lower (.running (.lower ⟨.high false,[b],bs⟩) todo []) s trial,[]) := rfl
    have P : tick (.prepare (.lower (RawCandidateLower.lowerAt (b::bs) todo) s trial) r d) =
      (.prepare (.lower (.running (.lower ⟨.high false,[b],bs⟩) todo []) s trial) r d,[]) := rfl
    let a : LowerTrial := .lower (RawCandidateLower.lowerAt (b::bs) todo) s trial
    let a' : LowerTrial := .lower (.running (.lower ⟨.high false,[b],bs⟩) todo []) s trial
    have X : execute tick (bs.length+1+1) (.prepare a r d) =
        execute tick (bs.length+1) (.prepare a' r d) := by
      rw [execute.eq_2,show tick (.prepare a r d)=(.prepare a' r d,[]) from P]
      rfl
    have Y : execute RawCandidateTrial.tick (bs.length+1+1) a =
        execute RawCandidateTrial.tick (bs.length+1) a' := by
      rw [execute.eq_2,show RawCandidateTrial.tick a=(a',[]) from Q]
      rfl
    change execute tick (bs.length+1+1) (.prepare a r d) =
      let z := execute RawCandidateTrial.tick (bs.length+1+1) a
      (.prepare z.1 r d,z.2.map .prefix)
    rw [X,Y]
    exact relay_high bs [b] false todo s trial r d

/-- The running operation is exactly the original discriminant residue
job. Its Boolean result is its original nonzero classification. -/
theorem divider_clock (q : Gate) (c : Cursor) (t : Trial) (n : Nat) (r : ConductorRemainderTape.State) :
    let z := execute ConductorRemainderTape.tick n r
    execute tick n (.divide q c t (.residue .discriminant r)) =
      (.divide q c t (.residue .discriminant z.1),
        z.2.map (fun b => .discriminant (decide (b≠.zero)))) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ConductorGateTape.jobTick,ih,List.map_append,List.map_map]
    rfl

private theorem canonical_columns (n q : Nat) :
    (canonicalBits n q).map row=(encode n 0 0 q).map Cell.raw := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change row (low q)::(canonicalBits n (q/2)).map row =
      row (low q)::(encode n 0 0 (q/2)).map Cell.raw
    rw [ih]

/-- One real discriminator invocation, from a single candidate
frame, blank cells between the original divisor sentinels, and
one supplied fixed MSB dividend. The original lower probe is
run, then the trial and the other gate jobs are parked. -/
theorem loaded_discriminant (n q m D : Nat) (fit : q<2^n) (Df : D<2^m) (positive : 0<q)
    (pass : (canonicalBits n q).tail.any id=true) (past rest : List Token) (todo : List Job)
    (trial : RawCandidateTrial.DivisorPorts) (tail : List Cell) :
    let bs := canonicalBits n q
    let src := RawCandidateLower.installed bs past rest
    let parkedTrial := RawCandidateTrial.settle ⟨bs.reverse⟩ trial
    let parkedGate := ConductorGateTape.begin todo [.lower ⟨.done true,bs.reverse,[]⟩]
    ∃ ys : List Digit, ys.length=n ∧ represented Digit.p ys=q ∧ represented Digit.x ys=D%q ∧
      execute tick ((2*n+4)+(n+1)+1+ConductorRemainderTape.cost n m)
        (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo trial (blank n tail) (canonicalBits m D).reverse) =
      (.divide parkedGate src parkedTrial (.residue .discriminant
        {ConductorRemainderTape.ready (ConductorRemainderTape.classify (D%q)) [] ys tail with
          mode := .done (ConductorRemainderTape.classify (D%q))}),
        [.prefix (.lower true),.discriminant (decide (D%q≠0))]) := by
  let bs := canonicalBits n q
  let src := RawCandidateLower.installed bs past rest
  let t := RawCandidateTrial.settle ⟨bs.reverse⟩ trial
  let g := ConductorGateTape.begin todo [.lower ⟨.done true,bs.reverse,[]⟩]
  let d := (canonicalBits m D).reverse
  let r := readyRows bs tail
  have W : bs.length=n := by simp [bs,canonicalBits,encode_length]
  have F : execute tick (2*n+4)
      (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo trial (blank n tail) d) =
    (.prepare (.lower (RawCandidateLower.lowerAt bs todo) src t) r d,[]) := by
    simpa only [W] using mounted_three bs past rest todo trial tail d
  have L : execute RawCandidateTrial.tick (n+1) (.lower (RawCandidateLower.lowerAt bs todo) src t) =
       (.testing g src t,[.lower true]) := by
    have H : bs.tail.any id=true := pass
    have E := RawCandidateTrial.run_lower bs todo src t
    simp only [W,H] at E
    exact E
  have P : execute tick (n+1) (.prepare (.lower (RawCandidateLower.lowerAt bs todo) src t) r d) =
      (.prepare (.testing g src t) r d,[.prefix (.lower true)]) := by
    simpa only [W,L,List.map_cons,List.map_nil] using relay_lower bs todo src t r d
  have M : discriminatorAt d r=.residue .discriminant (ConductorRemainderTape.start n m D q tail) := by
    simp only [discriminatorAt,r,readyRows,d,bs,canonical_columns]
    rfl
  have J : execute tick 1 (.prepare (.testing g src t) r d) =
      (.divide g src t (.residue .discriminant (ConductorRemainderTape.start n m D q tail)),[]) := by
    have B : tick (.prepare (.testing g src t) r d)=(.divide g src t (discriminatorAt d r),[]) := rfl
    simp only [execute.eq_2,execute.eq_1,B,M,List.nil_append]
  let initial := start ⟨past,RawCandidateLower.frame bs++rest⟩ todo trial (blank n tail) d
  let begin : State := .divide g src t (.residue .discriminant (ConductorRemainderTape.start n m D q tail))
  have FP : execute tick ((2*n+4)+(n+1)) initial =
      (.prepare (.testing g src t) r d,[.prefix (.lower true)]) := by
    rw [execute_add]
    simp only [initial,F,P,List.nil_append]
  have FPJ : execute tick ((2*n+4)+(n+1)+1) initial =
      (begin,[.prefix (.lower true)]) := by
    rw [execute_add]
    simp only [FP,J,List.append_nil,begin]
  obtain ⟨ys,Ly,Qy,Ry,A⟩ := ConductorRemainderTape.compute n m D q tail Df fit positive
  have Z := divider_clock g src t (ConductorRemainderTape.cost n m) (ConductorRemainderTape.start n m D q tail)
  rw [A] at Z
  let final : ConductorRemainderTape.State :=
    {ConductorRemainderTape.ready (ConductorRemainderTape.classify (D%q)) [] ys tail with
      mode := .done (ConductorRemainderTape.classify (D%q))}
  have classicalFlag : decide (ConductorRemainderTape.classify (D%q)≠.zero)=decide (D%q≠0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,ConductorRemainderTape.classify_zero]
  have ZZ : execute tick (ConductorRemainderTape.cost n m) begin =
      (.divide g src t (.residue .discriminant final),[.discriminant (decide (D%q≠0))]) := by
    simpa only [begin,final,List.map_cons,List.map_nil,classicalFlag] using Z
  refine ⟨ys,Ly,Qy,Ry,?_⟩
  change execute tick ((2*n+4)+(n+1)+1+ConductorRemainderTape.cost n m) initial =
    (.divide g src t (.residue .discriminant final),[.prefix (.lower true),.discriminant (decide (D%q≠0))])
  rw [execute_add]
  simp only [FPJ,ZZ,List.singleton_append]

end PrimeFieldSetupLedger.RawCandidateDiscriminant
