import PrimeFieldFactorization.SetupRawCandidateQueue

namespace PrimeFieldSetupLedger.RawCandidateCounter
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
abbrev Inc := ConductorTrialPrimeTape.Increment.State
abbrev Token := RawCandidateLower.Cell
abbrev Cursor := RawCandidateLower.Cursor
abbrev Writer := PreparedPredicateContinue.Writer

/-- Fixed tracks: live counter, read-only exclusive bound, output.
The output tape is virgin to the right of its supplied left history. -/
inductive State where
  | write (left right : List Cell) (bound : WordHead) (written : List Token)
  | counterBack (left right : List Cell) (bound : WordHead) (written : List Token)
  | increment (s : Inc) (written : List Token)
  | lastTag (s : Inc) (written : List Token)
  | outputBack (s : Inc) (written unread : List Token)
  | ready (s : Inc) (unread : List Token)
  | bad (left right : List Cell) (bound : WordHead) (written : List Token)
  | badIncrement (s : Inc) (written : List Token)

private def after (s : Inc) (out : List Token) : State :=
  match s.mode with
  | .ready true => .lastTag s (.frame ()::out)
  | .ready false => .write s.left s.right ⟨s.qPast,s.qRight⟩ out
  | .bad => .badIncrement s out
  | _ => .increment (ConductorTrialPrimeTape.Increment.tick s).1 out

/-- While reading the live little-endian counter, restore the actual
immutable bound head from its MSB position. The port and close are
written in separate paid steps. Reuse the old exact charge for
increment/compare; the first equality to the exclusive bound writes
the two stop tags, never another candidate. The original output
then physically rewinds to the queue's input anchor. -/
def tick : State → State × List Unit
  | .write l r q out =>
    match r,q.rest with
    | .raw d::rs,b::bs =>
      (.write (.raw d::l) rs ⟨b::q.past,bs⟩ (.data d.p::out),[])
    | .stop::_,[] => (.counterBack l r q (.port::out),[])
    | _,_ => (.bad l r q out,[])
  | .counterBack l r q out =>
    match l with
    | .raw d::ls => (.counterBack ls (.raw d::r) q out,[])
    | .start::_ =>
      (.increment (ConductorTrialPrimeTape.Increment.start q.past l r) (.frame ()::out),[])
    | _ => (.bad l r q out,[])
  | .increment s out => (after s out,[])
  | .lastTag s out => (.outputBack s (.frame ()::out) [],[])
  | .outputBack s (b::bs) r => (.outputBack s bs (b::r),[])
  | .outputBack s [] r => (.ready s r,[])
  | s@(.ready _ _) | s@(.bad _ _ _ _) | s@(.badIncrement _ _) => (s,[])

/-- Canonical initial mount for a fixed-width counter and exclusive
bound, used in specifications and fixtures only. There is no host
encode or numerical comparison in the transition system. -/
def start (w a stop : Nat) (tail : List Cell) : State :=
  .write [.start] ((encode w 0 0 a).map .raw++ .stop::tail)
    ⟨[],(ConductorTrialPrimeTape.candidate w stop).reverse⟩ []

def rowsAt (w a : Nat) (tail : List Cell) : List Cell :=
  (encode w 0 0 a).map .raw++ .stop::tail

def amount (w a stop : Nat) (tail : List Cell) (out : List Token) : State :=
  .write [.start] (rowsAt w a tail) ⟨[],(ConductorTrialPrimeTape.candidate w stop).reverse⟩ out

def haltedAt (w a stop : Nat) (tail : List Cell) : Inc :=
  ⟨.ready (decide (a=stop)),[],(ConductorTrialPrimeTape.candidate w stop).reverse,[.start],
    rowsAt w a tail⟩

private theorem next {s z : State} (h : tick s=(z,[])) (n : Nat) :
    execute tick (n+1) s=execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

theorem write_rows (ds : List Digit) (bs past : List Bool) (l r : List Cell)
    (out : List Token) (W : bs.length=ds.length) :
    execute tick ds.length (.write l (ds.map .raw++r) ⟨past,bs⟩ out) =
      (.write (ds.reverse.map .raw++l) r ⟨bs.reverse++past,[]⟩
        (ds.reverse.map (fun d => .data d.p)++out),[]) := by
  induction ds generalizing bs past l out with
  | nil => cases bs <;> first | rfl | simp at W
  | cons d ds ih =>
    cases bs with
    | nil => simp at W
    | cons b bs =>
      have F : tick (.write l ((d::ds).map .raw++r) ⟨past,b::bs⟩ out) =
        (.write (.raw d::l) (ds.map .raw++r) ⟨b::past,bs⟩ (.data d.p::out),[]) := rfl
      rw [List.length_cons,next F,ih _ _ _ _ (by simpa only [List.length_cons,Nat.succ.injEq] using W)]
      simp [List.reverse_cons,List.append_assoc]

private theorem back_counter (ds : List Digit) (r : List Cell) (q : WordHead) (out : List Token) :
    execute tick (ds.length+1) (.counterBack (ds.map .raw++[.start]) r q out) =
      (.increment (ConductorTrialPrimeTape.Increment.start q.past [.start] (ds.reverse.map .raw++r))
        (.frame ()::out),[]) := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    have H : tick (.counterBack ((d::ds).map .raw++[.start]) r q out) =
      (.counterBack (ds.map .raw++[.start]) (.raw d::r) q out,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem digit_cols (w a : Nat) :
    (encode w 0 0 a).map Digit.p=canonicalBits w a := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    change low a::(encode w 0 0 (a/2)).map Digit.p=low a::canonicalBits w (a/2)
    rw [ih]

/-- Every digit, delimiter, writer head advance and counter rewind
is real. At handoff the old successor owns those same rows and the
restored exclusive endpoint. -/
theorem one_frame (w a stop : Nat) (tail : List Cell) (out : List Token) :
    execute tick (2*w+2) (amount w a stop tail out) =
      (.increment (ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w stop)
        [.start] (rowsAt w a tail)) ((RawCandidateLower.frame (canonicalBits w a)).reverse++out),[]) := by
  let ds := encode w 0 0 a
  let bs := ConductorTrialPrimeTape.candidate w stop
  let r := Cell.stop::tail
  let rev := ds.reverse.map (fun d => (WordFrameCell.data d.p : Token))++out
  have W : ds.length=w := encode_length _ _ _ _
  have B : bs.length=w := by simp [bs,ConductorTrialPrimeTape.candidate,encode_length]
  have F := write_rows ds bs.reverse [] [.start] r out (by simp [W,B])
  simp only [W,List.reverse_reverse,List.append_nil] at F
  have P : tick (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev) =
      (.counterBack (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ (.port::rev),[]) := rfl
  have T := back_counter ds.reverse r ⟨bs,[]⟩ (.port::rev)
  simp only [List.length_reverse,W,List.reverse_reverse] at T
  have M : ds.reverse.map (fun d => (WordFrameCell.data d.p : Token)) =
      ((canonicalBits w a).map (WordFrameCell.data : Bool → Token)).reverse := by
    rw [List.map_reverse]
    have Z : ds.map Digit.p=canonicalBits w a := digit_cols w a
    have H := congrArg (fun ys : List Bool => (ys.map (WordFrameCell.data : Bool → Token)).reverse) Z
    simpa only [List.map_map,Function.comp_def] using H
  rw [show 2*w+2=w+(w+1+1) by omega,execute_add]
  change (let t := execute tick w (.write [.start] (ds.map .raw++r) ⟨[],bs.reverse⟩ out)
      let z := execute tick (w+1+1) t.1
      (z.1,t.2++z.2)) = _
  rw [F]
  simp only [List.nil_append]
  change execute tick (w+1+1) (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev) = _
  rw [next P,T]
  simp [RawCandidateLower.frame,rev,rowsAt,ds,bs,r,M,List.reverse_append,List.cons_append]

private def ready (s : Inc) : Bool := match s.mode with | .ready _ => true | _ => false

private theorem idle (s : Inc) (H : ready s=true) :
    ConductorTrialPrimeTape.Increment.tick s=(s,[]) := by
  rcases s with ⟨m,qp,qr,l,r⟩
  cases m <;> first | rfl | cases H

private theorem increment_follow (a z : Inc) (out : List Token) (n : Nat)
    (E : (execute ConductorTrialPrimeTape.Increment.tick n a).1=z) (Z : ready z=true) :
    ChargedSegment tick (.increment a out) (after z out) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst z
    exact ⟨1,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases K : ready a with
    | true =>
      have F (j : Nat) : execute ConductorTrialPrimeTape.Increment.tick j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
      rw [F] at E
      change a=z at E
      subst z
      exact ⟨1,by omega,rfl⟩
    | false =>
      rcases a with ⟨m,qp,qr,l,r⟩
      cases m with
      | ready => cases K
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
        exact ⟨j+1,by omega,by rw [next (show tick _=(.increment _ out,[]) from rfl)]; exact H⟩

private theorem real_increment (w a b : Nat) (tail : List Cell) (out : List Token)
    (B : b<2^w) (A : a+1<2^w) :
    ChargedSegment tick (.increment
      (ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w b) [.start] (rowsAt w a tail))
        out) (after (haltedAt w (a+1) b tail) out) [] (2*w+3) := by
  have hz := Nat.two_pow_pos w
  have fit : a<2^w := by omega
  have rd := (encode_read w 0 0 a hz hz fit).2.2
  have I := ConductorTrialPrimeTape.Increment.run w b a (encode w 0 0 a) tail
    (encode_length _ _ _ _) rd B A
  exact increment_follow _ _ _ _ (congrArg Prod.fst I) rfl

/-- Proof-only image of the nonempty half-open interval; the writer
never constructs this list or decodes either input numeral. -/
def frames (w a : Nat) : Nat → List Token
  | 0 => []
  | n+1 => RawCandidateLower.frame (canonicalBits w a)++frames w (a+1) n

private theorem frames_len (w a n : Nat) : (frames w a n).length=n*(w+2) := by
  induction n generalizing a with
  | zero => simp [frames]
  | succ n ih =>
    simp only [frames,RawCandidateLower.frame,List.length_append,List.length_map,List.length_cons,
      List.length_nil,canonicalBits,encode_length,ih,Nat.succ_mul]
    omega

/-- Same bounded successor at every iteration; the guard compares
the freshly written successor against the actual exclusive endpoint.
Only the equality transition emits terminal tags. -/
theorem produce (w a n : Nat) (tail : List Cell) (old : List Token)
    (fit : a+n+1<2^w) :
    let b := a+n+1
    ChargedSegment tick (amount w a b tail old)
      (.outputBack (haltedAt w b b tail)
        ((frames w a (n+1)++RawCandidateQueue.marker).reverse++old) [])
      [] ((n+1)*(4*w+5)+1) := by
  induction n generalizing a old with
  | zero =>
    let f := RawCandidateLower.frame (canonicalBits w a)
    let o := f.reverse++old
    have I := one_frame w a (a+1) tail old
    have G := real_increment w a (a+1) tail o (by omega) (by omega)
    have A : ChargedSegment tick (amount w a (a+1) tail old)
        (.increment (ConductorTrialPrimeTape.Increment.start
          (ConductorTrialPrimeTape.candidate w (a+1)) [.start] (rowsAt w a tail)) o) [] (2*w+2) :=
      ⟨_,Nat.le_refl _,I⟩
    have J : tick (after (haltedAt w (a+1) (a+1) tail) o) =
      (.outputBack (haltedAt w (a+1) (a+1) tail) (.frame ()::.frame ()::o) [],[]) := by
      simp [after,haltedAt,tick]
    have T : ChargedSegment tick (after (haltedAt w (a+1) (a+1) tail) o)
        (.outputBack (haltedAt w (a+1) (a+1) tail) (.frame ()::.frame ()::o) []) [] 1 :=
      ⟨1,Nat.le_refl _,by simp only [execute.eq_2,J,execute.eq_1,List.nil_append]⟩
    have N : (2*w+2)+(2*w+3)+1 = (0+1)*(4*w+5)+1 := by omega
    simpa [N,frames,RawCandidateQueue.marker,f,o,List.reverse_append,List.append_assoc] using (A.join G).join T
  | succ n ih =>
    let b := a+(n+1)+1
    let f := RawCandidateLower.frame (canonicalBits w a)
    let o := f.reverse++old
    have AB : a+1<b := by dsimp [b]; omega
    have I := one_frame w a b tail old
    have G := real_increment w a b tail o (by simpa [b] using fit) (by dsimp [b] at AB; omega)
    have A : ChargedSegment tick (amount w a b tail old)
        (.increment (ConductorTrialPrimeTape.Increment.start
          (ConductorTrialPrimeTape.candidate w b) [.start] (rowsAt w a tail)) o) [] (2*w+2) :=
      ⟨_,Nat.le_refl _,I⟩
    have NB : a+1≠b := by omega
    have J : after (haltedAt w (a+1) b tail) o=amount w (a+1) b tail o := by
      simp [after,haltedAt,NB,amount]
    rw [J] at G
    have E : a+1+n+1=b := by dsimp [b]; omega
    have T := ih (a+1) o (by rw [E]; exact fit)
    dsimp only at T
    rw [E] at T
    have N : (2*w+2)+(2*w+3)+((n+1)*(4*w+5)+1) = ((n+1)+1)*(4*w+5)+1 := by
      rw [Nat.add_mul (n+1) 1]
      omega
    simpa [N,b,frames,RawCandidateQueue.marker,f,o,List.reverse_append,List.append_assoc] using
      (A.join G).join T

theorem output_rewind (s : Inc) (p r : List Token) :
    execute tick (p.length+1) (.outputBack s p r)=(.ready s (p.reverse++r),[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,next (show tick _=(.outputBack s bs (b::r),[]) from rfl)]
    simp [ih,List.reverse_cons,List.append_assoc]

def generatorCost (w count : Nat) : Nat := count*(4*w+5)+1+(count*(w+2)+3)

/-- Charged generation and physical rewind from the two fixed words.
The last counter rows are the exclusive endpoint, not an overflow
wrap or an extra candidate. -/
theorem mounted_stream (w a n : Nat) (tail : List Cell) (fit : a+n+1<2^w) :
    let stop := a+n+1
    ChargedSegment tick (start w a stop tail)
      (.ready (haltedAt w stop stop tail) (frames w a (n+1)++RawCandidateQueue.marker))
      [] (generatorCost w (n+1)) := by
  let stop := a+n+1
  let cells := frames w a (n+1)++RawCandidateQueue.marker
  have P := produce w a n tail [] fit
  have W : cells.length=(n+1)*(w+2)+2 := by simp [cells,frames_len,RawCandidateQueue.marker]
  have H := output_rewind (haltedAt w stop stop tail) cells.reverse []
  simp only [List.length_reverse,W,List.reverse_reverse,List.append_nil] at H
  have T : ChargedSegment tick (.outputBack (haltedAt w stop stop tail) cells.reverse [])
      (.ready (haltedAt w stop stop tail) cells) [] ((n+1)*(w+2)+3) := ⟨_,Nat.le_refl _,H⟩
  have P' : ChargedSegment tick (start w a stop tail)
      (.outputBack (haltedAt w stop stop tail) cells.reverse []) [] ((n+1)*(4*w+5)+1) := by
    simpa only [List.append_nil,start,amount,rowsAt,stop,cells] using P
  simpa only [generatorCost,List.nil_append] using P'.join T

/-- Ownership transfer into the actual raw queue. The original frames
and terminal cells are the recently rewound tape, not a resupplied
list of candidates. Ancillary heads stay outside this producer. -/
inductive Driven where
  | generating (g : State) (past : List Token) (v : Writer) (p : RawCandidateReturn.Pending)
  | searching (g : Inc) (s : RawCandidateQueue.State)

def drive : Driven → Driven × List PreparedPredicateReturn.Out
  | .generating (.ready g input) past v p => (.searching g (.select ⟨past,input⟩ v p),[])
  | .generating a past v p => (.generating (tick a).1 past v p,[])
  | .searching g a =>
    let z := RawCandidateQueue.tick a
    (.searching g z.1,z.2)

private def finished : State → Bool
  | .ready _ _ => true
  | _ => false

private theorem driver_follow (a : State) (g : Inc) (input past : List Token) (v : Writer)
    (p : RawCandidateReturn.Pending) (n : Nat) (E : (execute tick n a).1=.ready g input) :
    ChargedSegment drive (.generating a past v p) (.searching g (.select ⟨past,input⟩ v p)) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=.ready g input at E
    subst a
    exact ⟨1,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases K : finished a with
    | true =>
      cases a <;> try cases K
      rename_i s word
      have F (k : Nat) : (execute tick k (.ready s word)).1=.ready s word := by
        induction k with
        | zero => rfl
        | succ k ih' => exact ih'
      rw [F] at E
      cases E
      exact ⟨1,by omega,rfl⟩
    | false =>
      have G : drive (.generating a past v p)=(.generating (tick a).1 past v p,[]) := by
        cases a <;> first | rfl | cases K
      rw [execute.eq_2] at E
      obtain ⟨j,hj,J⟩ := ih _ E
      exact ⟨j+1,by omega,by simp only [execute.eq_2,G,J,List.nil_append]⟩

theorem old_queue_input (w a n : Nat) (tail : List Cell) (fit : a+n+1<2^w)
    (past : List Token) (v : Writer) (p : RawCandidateReturn.Pending) :
    let stop := a+n+1
    ChargedSegment drive (.generating (start w a stop tail) past v p)
      (.searching (haltedAt w stop stop tail)
        (.select ⟨past,frames w a (n+1)++RawCandidateQueue.marker⟩ v p))
      [] (generatorCost w (n+1)+1) := by
  obtain ⟨j,hj,J⟩ := mounted_stream w a n tail fit
  obtain ⟨k,hk,K⟩ := driver_follow _ _ _ past v p j (congrArg Prod.fst J)
  exact ⟨k,by omega,K⟩

end PrimeFieldSetupLedger.RawCandidateCounter
