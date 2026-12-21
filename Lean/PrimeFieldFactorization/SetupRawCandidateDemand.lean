import PrimeFieldFactorization.SetupRawCandidateCounter

namespace PrimeFieldSetupLedger.RawCandidateDemand
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PreparedPredicateReturn (Out)
open PreparedPredicateContinue (Writer)
open RawCandidateReturn (Pending Setup)
abbrev Generator := RawCandidateCounter.State
abbrev Inc := ConductorTrialPrimeTape.Increment.State
abbrev Token := RawCandidateLower.Cell
abbrev Queue := RawCandidateQueue.State

inductive State where
  | form (g : Generator) (v : Writer) (p : Pending)
  | rewind (g : Generator) (v : Writer) (p : Pending)
  | query (parked : Inc) (q : Queue)
  | erase (parked : Inc) (occupied : List Token) (v : Writer) (p : Pending)
  | advance (i : Inc) (v : Writer) (p : Pending)
  | bad (parked : Inc) (v : Writer) (p : Pending)

/-- On entry only one frame can be written. Its completed frame
selects its true left anchor after physical rewind. In particular,
the original successor is still parked when the old queue starts. -/
def start (w a stop : Nat) (tail : List Cell) (v : Writer) (p : Pending) : State :=
  .form (RawCandidateCounter.start w a stop tail) v p

private def advancement (i : Inc) (v : Writer) (p : Pending) : State :=
  match i.mode with
  | .ready true => .rewind (.lastTag i [.frame ()]) v p
  | .ready false =>
    match p.setups with
    | [] => .bad i v p
    | _::_ => .form (.write i.left i.right ⟨i.qPast,i.qRight⟩ []) v p
  | .bad => .bad i v p
  | _ => .advance (ConductorTrialPrimeTape.Increment.tick i).1 v p

/-- Only the original queue's real miss is a demand for a successor.
The miss has transferred ownership of the one just-consumed output
track. Move left once, erase/left once per occupied cell, then move
right into the first reusable blank, and only then tick Increment.
The terminal marker is authored only when that successor equals
the exclusive endpoint. It goes to the same original raw parser. -/
def tick : State → State × List Out
  | .form (.increment i out) v p => (.rewind (.outputBack i out []) v p,[])
  | .form g v p => (.form (RawCandidateCounter.tick g).1 v p,[])
  | .rewind (.ready i input) v p => (.query i (.select ⟨[],input⟩ v p),[])
  | .rewind g v p => (.rewind (RawCandidateCounter.tick g).1 v p,[])
  | .query i (.running (.miss v h last p)) =>
    match h.raw.rest with
    | [] => (.erase i h.raw.past v ⟨p.setups,some last⟩,[])
    | _::_ => (.bad i v p,[])
  | .query i q =>
    let z := RawCandidateQueue.tick q
    (.query i z.1,z.2)
  | .erase i (_::bs) v p => (.erase i bs v p,[])
  | .erase i [] v p => (.advance i v p,[])
  | .advance i v p => (advancement i v p,[])
  | s@(.bad _ _ _) => (s,[])

private theorem next {s z : State} (h : tick s=(z,[])) (n : Nat) :
    execute tick (n+1) s=execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

abbrev dataOf := fun d : Digit => (WordFrameCell.data d.p : Token)

private theorem writes (ds : List Digit) (bs past : List Bool) (l r : List Cell)
    (out : List Token) (v : Writer) (p : Pending) (W : bs.length=ds.length) :
    execute tick ds.length (.form (.write l (ds.map .raw++r) ⟨past,bs⟩ out) v p) =
      (.form (.write (ds.reverse.map .raw++l) r ⟨bs.reverse++past,[]⟩
        (ds.reverse.map dataOf++out)) v p,[]) := by
  induction ds generalizing bs past l out with
  | nil => cases bs <;> first | rfl | simp at W
  | cons d ds ih =>
    cases bs with
    | nil => simp at W
    | cons b bs =>
      have F : tick (.form (.write l ((d::ds).map .raw++r) ⟨past,b::bs⟩ out) v p) =
        (.form (.write (.raw d::l) (ds.map .raw++r) ⟨b::past,bs⟩ (dataOf d::out)) v p,[]) := rfl
      rw [List.length_cons,next F,ih _ _ _ _ (by simpa only [List.length_cons,Nat.succ.injEq] using W)]
      simp [List.reverse_cons,List.append_assoc]

private theorem back_counter (ds : List Digit) (r : List Cell) (q : WordHead) (out : List Token)
    (v : Writer) (p : Pending) :
    execute tick (ds.length+1) (.form (.counterBack (ds.map .raw++[.start]) r q out) v p) =
      (.form (.increment (ConductorTrialPrimeTape.Increment.start q.past [.start] (ds.reverse.map .raw++r))
        (.frame ()::out)) v p,[]) := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    have F : tick (.form (.counterBack ((d::ds).map .raw++[.start]) r q out) v p) =
      (.form (.counterBack (ds.map .raw++[.start]) (.raw d::r) q out) v p,[]) := rfl
    rw [List.length_cons,next F,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem digit_cols (w a : Nat) :
    (encode w 0 0 a).map Digit.p=canonicalBits w a := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    change low a::(encode w 0 0 (a/2)).map Digit.p=low a::canonicalBits w (a/2)
    rw [ih]

def incAt (w a stop : Nat) (tail : List Cell) : Inc :=
  ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w stop)
    [.start] (RawCandidateCounter.rowsAt w a tail)

private theorem one_write (w a stop : Nat) (tail : List Cell) (v : Writer) (p : Pending) :
    execute tick (2*w+2) (start w a stop tail v p) =
      (.form (.increment (incAt w a stop tail) (RawCandidateLower.frame (canonicalBits w a)).reverse) v p,[]) := by
  let ds := encode w 0 0 a
  let bs := ConductorTrialPrimeTape.candidate w stop
  let r := Cell.stop::tail
  let rev := ds.reverse.map dataOf
  have W : ds.length=w := encode_length _ _ _ _
  have B : bs.length=w := by simp [bs,ConductorTrialPrimeTape.candidate,encode_length]
  have F := writes ds bs.reverse [] [.start] r [] v p (by simp [W,B])
  simp only [W,List.reverse_reverse,List.append_nil] at F
  have P : tick (.form (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev) v p) =
      (.form (.counterBack (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ (.port::rev)) v p,[]) := rfl
  have T := back_counter ds.reverse r ⟨bs,[]⟩ (.port::rev) v p
  simp only [List.length_reverse,W,List.reverse_reverse] at T
  have M : ds.reverse.map dataOf = ((canonicalBits w a).map (WordFrameCell.data : Bool → Token)).reverse := by
    rw [List.map_reverse]
    have Z : ds.map Digit.p=canonicalBits w a := digit_cols w a
    have H := congrArg (fun ys : List Bool => (ys.map (WordFrameCell.data : Bool → Token)).reverse) Z
    simpa only [List.map_map,Function.comp_def,dataOf] using H
  rw [show 2*w+2=w+(w+1+1) by omega,execute_add]
  change (let t := execute tick w (.form (.write [.start] (ds.map .raw++r) ⟨[],bs.reverse⟩ []) v p)
      let z := execute tick (w+1+1) t.1
      (z.1,t.2++z.2)) = _
  rw [F]
  simp only [List.nil_append]
  change execute tick (w+1+1) (.form (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev) v p) = _
  rw [next P,T]
  simp [RawCandidateLower.frame,rev,incAt,RawCandidateCounter.rowsAt,ds,bs,r,M,List.reverse_append,List.cons_append]

private theorem rewind_port (i : Inc) (l r : List Token) (v : Writer) (p : Pending) :
    execute tick (l.length+1) (.rewind (.outputBack i l r) v p) =
      (.rewind (.ready i (l.reverse++r)) v p,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have F : tick (.rewind (.outputBack i (b::bs) r) v p) =
      (.rewind (.outputBack i bs (b::r)) v p,[]) := rfl
    rw [List.length_cons,next F]
    simp [ih,List.reverse_cons,List.append_assoc]

def frameCost (w : Nat) : Nat := (2*w+2)+1+(w+3)+1
def reclaimCost (w : Nat) : Nat := w+4

theorem one_frame_query (w a stop : Nat) (tail : List Cell) (v : Writer) (p : Pending) :
    execute tick (frameCost w) (start w a stop tail v p) =
      (.query (incAt w a stop tail)
        (.select ⟨[],RawCandidateLower.frame (canonicalBits w a)⟩ v p),[]) := by
  let f := RawCandidateLower.frame (canonicalBits w a)
  let i := incAt w a stop tail
  have W : f.length=w+2 := by simp [f,RawCandidateLower.frame,canonicalBits,encode_length]
  have T := one_write w a stop tail v p
  have B : tick (.form (.increment i f.reverse) v p)=(.rewind (.outputBack i f.reverse []) v p,[]) := rfl
  have R := rewind_port i f.reverse [] v p
  simp only [List.length_reverse,W,List.reverse_reverse,List.append_nil] at R
  have Z : tick (.rewind (.ready i f) v p)=(.query i (.select ⟨[],f⟩ v p),[]) := rfl
  have L : execute tick ((2*w+2)+1) (start w a stop tail v p) =
      (.rewind (.outputBack i f.reverse []) v p,[]) := by
    rw [execute_add,T]
    rfl
  have P : execute tick ((2*w+2)+1+(w+3)) (start w a stop tail v p) =
      (.rewind (.ready i f) v p,[]) := by
    rw [execute_add,L]
    exact R
  rw [frameCost,execute_add,P]
  rfl

/-- At the handoff the exclusive bound and original counter remain
in the parked pre-increment state, and the sole scratch output
contains exactly w+2 occupied cells. -/
theorem one_frame_extent (w a : Nat) :
    (RawCandidateLower.frame (canonicalBits w a)).length=w+2 := by
  simp [RawCandidateLower.frame,canonicalBits,encode_length]

private theorem erase_steps (i : Inc) (bs : List Token) (v : Writer) (p : Pending) :
    execute tick (bs.length+1) (.erase i bs v p)=(.advance i v p,[]) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [show (b::bs).length+1=(bs.length+1)+1 by simp, next (show tick _=(.erase i bs v p,[]) from rfl)]
    exact ih

/-- The used physical tape is not reset for free or remounted.
Erase every occupied cell in place, keep the old writer and
the most recent returned packet bank, and reclaim this one bank. -/
theorem reclaim_miss (i : Inc) (v : Writer) (h : RawCandidateReturn.History)
    (last : RawCandidateReturn.Released) (p : Pending) (Z : h.raw.rest=[]) :
    execute tick (h.raw.past.length+2) (.query i (.running (.miss v h last p))) =
      (.advance i v ⟨p.setups,some last⟩,[]) := by
  have F : tick (.query i (.running (.miss v h last p))) =
      (.erase i h.raw.past v ⟨p.setups,some last⟩,[]) := by simp [tick,Z]
  rw [show h.raw.past.length+2=(h.raw.past.length+1)+1 by omega,next F]
  exact erase_steps _ _ _ _

/-- No copy accumulates during the actual destructive reclaim. -/
theorem erase_prefix (i : Inc) (bs : List Token) (v : Writer) (p : Pending)
    (n : Nat) (N : n≤bs.length) :
    execute tick n (.erase i bs v p)=(.erase i (bs.drop n) v p,[]) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp at N
    | cons b bs =>
      have F : tick (.erase i (b::bs) v p)=(.erase i bs v p,[]) := rfl
      rw [next F]
      exact ih bs (Nat.succ_le_succ_iff.mp N)

private def ready (i : Inc) : Bool := match i.mode with | .ready _ => true | _ => false

private theorem increment_follow (a z : Inc) (v : Writer) (p : Pending) (n : Nat)
    (E : (execute ConductorTrialPrimeTape.Increment.tick n a).1=z) (Z : ready z=true) :
    ChargedSegment tick (.advance a v p) (advancement z v p) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst z
    exact ⟨1,Nat.le_refl _,rfl⟩
  | succ n ih =>
    rcases a with ⟨m,qp,qr,l,r⟩
    cases m with
    | ready k =>
      have F (j : Nat) : (execute ConductorTrialPrimeTape.Increment.tick j ⟨.ready k,qp,qr,l,r⟩).1=
          ⟨.ready k,qp,qr,l,r⟩ := by
        induction j with
        | zero => rfl
        | succ j ih' => exact ih'
      rw [F] at E
      subst z
      exact ⟨1,by omega,rfl⟩
    | bad =>
      have F (j : Nat) : (execute ConductorTrialPrimeTape.Increment.tick j ⟨.bad,qp,qr,l,r⟩).1=
          ⟨.bad,qp,qr,l,r⟩ := by
        induction j with
        | zero => rfl
        | succ j ih' => exact ih'
      rw [F] at E
      subst z
      cases Z
    | scan c e | back e =>
      rw [execute.eq_2] at E
      obtain ⟨j,hj,H⟩ := ih _ E
      exact ⟨j+1,by omega,by rw [next (show tick _=(.advance _ v p,[]) from rfl)]; exact H⟩

private theorem actual_successor (w a b : Nat) (tail : List Cell) (v : Writer) (p : Pending)
    (B : b<2^w) (A : a+1<2^w) :
    ChargedSegment tick (.advance (incAt w a b tail) v p)
      (advancement (RawCandidateCounter.haltedAt w (a+1) b tail) v p) [] (2*w+3) := by
  have hz := Nat.two_pow_pos w
  have fit : a<2^w := by omega
  have rd := (encode_read w 0 0 a hz hz fit).2.2
  have I := ConductorTrialPrimeTape.Increment.run w b a (encode w 0 0 a) tail
    (encode_length _ _ _ _) rd B A
  exact increment_follow _ _ _ _ _ (congrArg Prod.fst I) rfl

/-- The next frame is produced only from the actual returned
successor and only when a descriptor has been supplied. -/
theorem successor_query (w a b : Nat) (tail : List Cell) (v : Writer)
    (s : Setup) (more : List Setup) (previous : Option RawCandidateReturn.Released)
    (H : a+1<b) (B : b<2^w) :
    ChargedSegment tick (.advance (incAt w a b tail) v ⟨s::more,previous⟩)
      (.query (incAt w (a+1) b tail)
        (.select ⟨[],RawCandidateLower.frame (canonicalBits w (a+1))⟩ v ⟨s::more,previous⟩))
      [] ((2*w+3)+frameCost w) := by
  have I := actual_successor w a b tail v ⟨s::more,previous⟩ B (by omega)
  have E : advancement (RawCandidateCounter.haltedAt w (a+1) b tail) v ⟨s::more,previous⟩ =
      start w (a+1) b tail v ⟨s::more,previous⟩ := by
    simp [advancement,RawCandidateCounter.haltedAt,show a+1≠b by omega,start,
      RawCandidateCounter.start,RawCandidateCounter.rowsAt]
  rw [E] at I
  have F := one_frame_query w (a+1) b tail v ⟨s::more,previous⟩
  exact I.join ⟨_,Nat.le_refl _,F⟩

/-- On genuine equality, the only new output is the two-cell marker.
It reaches the same marker-authenticating queue, not a bypassed
parser or an empty-list exhaustion convention. -/
theorem terminal_query (w a : Nat) (tail : List Cell) (v : Writer) (p : Pending)
    (B : a+1<2^w) :
    ChargedSegment tick (.advance (incAt w a (a+1) tail) v p)
      (.query (RawCandidateCounter.haltedAt w (a+1) (a+1) tail)
        (.select ⟨[],RawCandidateQueue.marker⟩ v p)) [] ((2*w+3)+5) := by
  let i := RawCandidateCounter.haltedAt w (a+1) (a+1) tail
  have I := actual_successor w a (a+1) tail v p B B
  have Z : advancement i v p=.rewind (.lastTag i [.frame ()]) v p := by
    simp [i,advancement,RawCandidateCounter.haltedAt]
  have F : execute tick 5 (.rewind (.lastTag i [.frame ()]) v p) =
      (.query i (.select ⟨[],RawCandidateQueue.marker⟩ v p),[]) := rfl
  rw [show RawCandidateCounter.haltedAt w (a+1) (a+1) tail=i from rfl,Z] at I
  exact I.join ⟨_,Nat.le_refl _,F⟩

/-- Measure the first ready state of the existing Increment alone.
This is a proof and fixture function; the runtime uses its phase
bit directly and never obtains a host clock or successor. -/
def measure (i : Inc) : Nat → Option (Inc × Nat)
  | 0 => if ready i then some (i,0) else none
  | n+1 =>
    if ready i then some (i,0)
    else (measure (ConductorTrialPrimeTape.Increment.tick i).1 n).map
      (fun r => (r.1,r.2+1))

theorem measure_exact (i z : Inc) (fuel elapsed : Nat) (v : Writer) (p : Pending)
    (H : measure i fuel=some (z,elapsed)) :
    execute tick (elapsed+1) (.advance i v p)=(advancement z v p,[]) ∧ elapsed≤fuel := by
  induction fuel generalizing i z elapsed with
  | zero =>
    cases K : ready i
    · simp [measure,K] at H
    · simp only [measure,K,↓reduceIte,Option.some.injEq] at H
      cases H
      exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    cases K : ready i
    · let j := (ConductorTrialPrimeTape.Increment.tick i).1
      cases M : measure j n with
      | none => simp [measure,K,← show j=(ConductorTrialPrimeTape.Increment.tick i).1 from rfl,M] at H
      | some mid =>
        have N : some (mid.1,mid.2+1)=some (z,elapsed) := by
          simpa only [measure,K,Bool.false_eq_true,↓reduceIte,← show j=
            (ConductorTrialPrimeTape.Increment.tick i).1 from rfl,M,Option.map_some] using H
        cases N
        obtain ⟨P,Q⟩ := ih j mid.1 mid.2 M
        have noBad : i.mode≠.bad := by
          intro E
          have stay : j=i := by cases i; cases E; rfl
          have no (x : Nat) : measure i x=none := by
            induction x with
            | zero => simp [measure,K]
            | succ x hz => simpa [measure,K,← show j=(ConductorTrialPrimeTape.Increment.tick i).1 from rfl,
                stay] using hz
          rw [stay,no] at M
          cases M
        have G : tick (.advance i v p)=(.advance j v p,[]) := by
          rcases i with ⟨m,qp,qr,l,r⟩
          cases m with
          | scan => rfl
          | back => rfl
          | ready => cases K
          | bad => exact False.elim (noBad rfl)
        exact ⟨by rw [next G]; exact P,Nat.succ_le_succ Q⟩
    · simp only [measure,K,↓reduceIte,Option.some.injEq] at H
      cases H
      exact ⟨rfl,Nat.zero_le _⟩

private theorem measure_exists (i z : Inc) (n : Nat)
    (H : (execute ConductorTrialPrimeTape.Increment.tick n i).1=z) (Z : ready z=true) :
    ∃ t, measure i n=some (z,t) := by
  induction n generalizing i with
  | zero =>
    change i=z at H
    subst i
    exact ⟨0,by simp [measure,Z]⟩
  | succ n ih =>
    cases K : ready i
    · rw [execute.eq_2] at H
      obtain ⟨j,J⟩ := ih _ H
      exact ⟨j+1,by simp [measure,K,J]⟩
    · have stay : ConductorTrialPrimeTape.Increment.tick i=(i,[]) := by
        rcases i with ⟨m,qp,qr,l,r⟩
        cases m <;> first | rfl | cases K
      have F (k : Nat) : execute ConductorTrialPrimeTape.Increment.tick k i=(i,[]) := by
        induction k with
        | zero => rfl
        | succ k h => simp only [execute.eq_2,stay,h,List.nil_append]
      rw [F] at H
      change i=z at H
      subst i
      exact ⟨0,by simp [measure,Z]⟩

/-- Exact bounded demanded frame clock: measure the original live
binary successor, then charge one actual selection tick and the
exact fixed-width frame clock. The previous miss reclaim is the
separate exact w+4 in reclaim_miss. -/
theorem successor_exact (w a b : Nat) (tail : List Cell) (v : Writer)
    (s : Setup) (more : List Setup) (previous : Option RawCandidateReturn.Released)
    (H : a+1<b) (B : b<2^w) :
    ∃ t ≤ 2*w+2,
      measure (incAt w a b tail) (2*w+2)=some (RawCandidateCounter.haltedAt w (a+1) b tail,t) ∧
      execute tick (t+1+frameCost w) (.advance (incAt w a b tail) v ⟨s::more,previous⟩) =
        (.query (incAt w (a+1) b tail)
          (.select ⟨[],RawCandidateLower.frame (canonicalBits w (a+1))⟩ v ⟨s::more,previous⟩),[]) := by
  have hz := Nat.two_pow_pos w
  have fita : a<2^w := by omega
  have rd := (encode_read w 0 0 a hz hz fita).2.2
  have I := ConductorTrialPrimeTape.Increment.run w b a (encode w 0 0 a) tail
    (encode_length _ _ _ _) rd B (by omega)
  obtain ⟨t,M⟩ := measure_exists (incAt w a b tail) (RawCandidateCounter.haltedAt w (a+1) b tail)
    (2*w+2) (congrArg Prod.fst I) rfl
  obtain ⟨A,T⟩ := measure_exact _ _ _ _ v ⟨s::more,previous⟩ M
  refine ⟨t,T,M,?_⟩
  have E : advancement (RawCandidateCounter.haltedAt w (a+1) b tail) v ⟨s::more,previous⟩ =
      start w (a+1) b tail v ⟨s::more,previous⟩ := by
    simp [advancement,RawCandidateCounter.haltedAt,show a+1≠b by omega,start,
      RawCandidateCounter.start,RawCandidateCounter.rowsAt]
  rw [E] at A
  rw [execute_add,A]
  exact one_frame_query w (a+1) b tail v ⟨s::more,previous⟩

/-- Exact, measured bound-hit handoff: one selection tick and five
further transitions write the two tags, rewind and enter the queue. -/
theorem terminal_exact (w a : Nat) (tail : List Cell) (v : Writer) (p : Pending)
    (B : a+1<2^w) :
    ∃ t ≤ 2*w+2,
      measure (incAt w a (a+1) tail) (2*w+2)=some (RawCandidateCounter.haltedAt w (a+1) (a+1) tail,t) ∧
      execute tick (t+1+5) (.advance (incAt w a (a+1) tail) v p) =
        (.query (RawCandidateCounter.haltedAt w (a+1) (a+1) tail)
          (.select ⟨[],RawCandidateQueue.marker⟩ v p),[]) := by
  let i := RawCandidateCounter.haltedAt w (a+1) (a+1) tail
  have hz := Nat.two_pow_pos w
  have fita : a<2^w := by omega
  have rd := (encode_read w 0 0 a hz hz fita).2.2
  have I := ConductorTrialPrimeTape.Increment.run w (a+1) a (encode w 0 0 a) tail
    (encode_length _ _ _ _) rd B B
  obtain ⟨t,M⟩ := measure_exists (incAt w a (a+1) tail) i (2*w+2) (congrArg Prod.fst I) rfl
  obtain ⟨A,T⟩ := measure_exact _ _ _ _ v p M
  refine ⟨t,T,M,?_⟩
  have Z : advancement i v p=.rewind (.lastTag i [.frame ()]) v p := by
    simp [i,advancement,RawCandidateCounter.haltedAt]
  rw [Z] at A
  rw [execute_add,A]
  rfl

/-- The measured physical frame, reclaim and successor bounds
compose at the literal old miss. There is no reset of the consumed
frame and no intervening host generation. -/
theorem miss_then_next (w a b : Nat) (tail : List Cell) (v : Writer)
    (h : RawCandidateReturn.History) (last : RawCandidateReturn.Released)
    (s : Setup) (more : List Setup) (previous : Option RawCandidateReturn.Released)
    (Z : h.raw.rest=[]) (W : h.raw.past.length=w+2) (H : a+1<b) (B : b<2^w) :
    ChargedSegment tick (.query (incAt w a b tail) (.running (.miss v h last ⟨s::more,previous⟩)))
      (.query (incAt w (a+1) b tail)
        (.select ⟨[],RawCandidateLower.frame (canonicalBits w (a+1))⟩ v ⟨s::more,some last⟩))
      [] (reclaimCost w+((2*w+3)+frameCost w)) := by
  have E := reclaim_miss (incAt w a b tail) v h last ⟨s::more,previous⟩ Z
  have N : h.raw.past.length+2=reclaimCost w := by simp [W,reclaimCost]
  rw [N] at E
  have P : ChargedSegment tick
      (.query (incAt w a b tail) (.running (.miss v h last ⟨s::more,previous⟩)))
      (.advance (incAt w a b tail) v ⟨s::more,some last⟩) [] (reclaimCost w) :=
    ⟨_,Nat.le_refl _,E⟩
  exact P.join (successor_query w a b tail v s more (some last) H B)

/-- In a real parser hit the parked increment machine, output frame
and every still supplied descriptor are untouched forever. -/
theorem hit_idle (i : Inc) (g : GateReply.State) (held : PreparedPredicateReturn.Held)
    (reply : GateReply.ReplyHead) (parser : ConductorFlagTape.Heads) (q : WordHead)
    (roots : RawCandidateCold.RootHead) (h : RawCandidateCold.History) (p : Pending)
    (H : parser.mode=.hit) (n : Nat) :
    let s : State := .query i (.running (.returning (.parse g held reply parser) q roots h p))
    execute tick n s=(s,[]) := by
  let a : Queue := .running (.returning (.parse g held reply parser) q roots h p)
  let s : State := .query i a
  have F : RawCandidateQueue.tick a=(a,[]) := by
    simpa only [execute.eq_2,execute.eq_1,List.append_nil] using
      RawCandidateQueue.hit_preserves g held reply parser q roots h p H 1
  have T : tick s=(s,[]) := by simp only [s,a,tick,show RawCandidateQueue.tick
    (.running (.returning (.parse g held reply parser) q roots h p))=(_,[]) from F]
  change execute tick n s=(s,[])
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,T,ih,List.nil_append]

end PrimeFieldSetupLedger.RawCandidateDemand
