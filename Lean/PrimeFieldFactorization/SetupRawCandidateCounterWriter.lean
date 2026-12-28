import PrimeFieldFactorization.SetupRawCandidateLower
import PrimeFieldFactorization.ConductorTrialPrimeTape

namespace PrimeFieldSetupLedger.RawCandidateCounter
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
abbrev Inc := ConductorTrialPrimeTape.Increment.State
abbrev Token := RawCandidateLower.Cell
abbrev Cursor := RawCandidateLower.Cursor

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

/-- The actual next route of the resident increment. The legacy
queue producer names this same transition; the standalone frame
writer need not import its queue. -/
def after (s : Inc) (out : List Token) : State :=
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

private theorem next {A B : Type} {step : A → A × List B} {s z : A}
    (h : step s=(z,[])) (n : Nat) :
    execute step (n+1) s=execute step n z := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem write_silent (l r : List Cell) (q : WordHead) (o : List Token) :
    tick (.write l r q o) = ((tick (.write l r q o)).1, []) := by
  rcases q with ⟨p,bs⟩
  cases r with
  | nil => cases bs <;> rfl
  | cons c rs => cases c <;> cases bs <;> rfl

private theorem counter_back_silent (l r : List Cell) (q : WordHead) (o : List Token) :
    tick (.counterBack l r q o) = ((tick (.counterBack l r q o)).1, []) := by
  cases l with
  | nil => rfl
  | cons c ls => cases c <;> rfl

private theorem write_rows_lift {A B : Type} (step : A → A × List B) (embed : State → A)
    (write : ∀ l r q o, step (embed (.write l r q o)) = (embed (tick (.write l r q o)).1, []))
    (ds : List Digit) (bs past : List Bool) (l r : List Cell)
    (out : List Token) (W : bs.length=ds.length) :
    execute step ds.length (embed (.write l (ds.map .raw++r) ⟨past,bs⟩ out)) =
      (embed (.write (ds.reverse.map .raw++l) r ⟨bs.reverse++past,[]⟩
        (ds.reverse.map (fun d => .data d.p)++out)),[]) := by
  induction ds generalizing bs past l out with
  | nil => cases bs <;> first | rfl | simp at W
  | cons d ds ih =>
    cases bs with
    | nil => simp at W
    | cons b bs =>
      have F : step (embed (.write l ((d::ds).map .raw++r) ⟨past,b::bs⟩ out)) =
          (embed (.write (.raw d::l) (ds.map .raw++r) ⟨b::past,bs⟩ (.data d.p::out)),[]) :=
        write _ _ _ _
      rw [List.length_cons,next F,ih _ _ _ _ (by simpa only [List.length_cons,Nat.succ.injEq] using W)]
      simp [List.reverse_cons,List.append_assoc]

theorem write_rows (ds : List Digit) (bs past : List Bool) (l r : List Cell)
    (out : List Token) (W : bs.length=ds.length) :
    execute tick ds.length (.write l (ds.map .raw++r) ⟨past,bs⟩ out) =
      (.write (ds.reverse.map .raw++l) r ⟨bs.reverse++past,[]⟩
        (ds.reverse.map (fun d => .data d.p)++out),[]) :=
  write_rows_lift tick id write_silent ds bs past l r out W

private theorem back_counter_lift {A B : Type} (step : A → A × List B) (embed : State → A)
    (back : ∀ l r q o,
      step (embed (.counterBack l r q o)) = (embed (tick (.counterBack l r q o)).1, []))
    (ds : List Digit) (r : List Cell) (q : WordHead) (out : List Token) :
    execute step (ds.length+1) (embed (.counterBack (ds.map .raw++[.start]) r q out)) =
      (embed (.increment (ConductorTrialPrimeTape.Increment.start q.past [.start] (ds.reverse.map .raw++r))
        (.frame ()::out)),[]) := by
  induction ds generalizing r with
  | nil =>
    change execute step 1 (embed (.counterBack [.start] r q out)) =
      (embed (.increment (ConductorTrialPrimeTape.Increment.start q.past [.start] r)
        (.frame ()::out)),[])
    have H := back [.start] r q out
    simp only [execute.eq_2, H, execute.eq_1, List.nil_append] <;> rfl
  | cons d ds ih =>
    have H : step (embed (.counterBack ((d::ds).map .raw++[.start]) r q out)) =
        (embed (.counterBack (ds.map .raw++[.start]) (.raw d::r) q out),[]) :=
      back _ _ _ _
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem digit_cols (w a : Nat) :
    (encode w 0 0 a).map Digit.p=canonicalBits w a := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    change low a::(encode w 0 0 (a/2)).map Digit.p=low a::canonicalBits w (a/2)
    rw [ih]

/-- Only the original write and counter-rewind rows are lifted. The
caller owns the resulting untouched pre-increment state; no assumption
is made about what it does on the next row. -/
theorem one_frame_lift {A B : Type} (step : A → A × List B) (embed : State → A)
    (write : ∀ l r q o, step (embed (.write l r q o)) = (embed (tick (.write l r q o)).1, []))
    (back : ∀ l r q o,
      step (embed (.counterBack l r q o)) = (embed (tick (.counterBack l r q o)).1, []))
    (w a stop : Nat) (tail : List Cell) (out : List Token) :
    execute step (2*w+2) (embed (amount w a stop tail out)) =
      (embed (.increment (ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w stop)
        [.start] (rowsAt w a tail)) ((RawCandidateLower.frame (canonicalBits w a)).reverse++out)),[]) := by
  let ds := encode w 0 0 a
  let bs := ConductorTrialPrimeTape.candidate w stop
  let r := Cell.stop::tail
  let rev := ds.reverse.map (fun d => (WordFrameCell.data d.p : Token))++out
  have W : ds.length=w := encode_length _ _ _ _
  have B : bs.length=w := by simp [bs,ConductorTrialPrimeTape.candidate,encode_length]
  have F := write_rows_lift step embed write ds bs.reverse [] [.start] r out (by simp [W,B])
  simp only [W,List.reverse_reverse,List.append_nil] at F
  have P : step (embed (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev)) =
      (embed (.counterBack (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ (.port::rev)),[]) :=
    write _ _ _ _
  have T := back_counter_lift step embed back ds.reverse r ⟨bs,[]⟩ (.port::rev)
  simp only [List.length_reverse,W,List.reverse_reverse] at T
  have M : ds.reverse.map (fun d => (WordFrameCell.data d.p : Token)) =
      ((canonicalBits w a).map (WordFrameCell.data : Bool → Token)).reverse := by
    rw [List.map_reverse]
    have Z : ds.map Digit.p=canonicalBits w a := digit_cols w a
    have H := congrArg (fun ys : List Bool => (ys.map (WordFrameCell.data : Bool → Token)).reverse) Z
    simpa only [List.map_map,Function.comp_def] using H
  rw [show 2*w+2=w+(w+1+1) by omega,execute_add]
  change (let t := execute step w (embed (.write [.start] (ds.map .raw++r) ⟨[],bs.reverse⟩ out))
      let z := execute step (w+1+1) t.1
      (z.1,t.2++z.2)) = _
  rw [F]
  simp only [List.nil_append]
  change execute step (w+1+1) (embed (.write (ds.reverse.map .raw++[.start]) r ⟨bs,[]⟩ rev)) = _
  rw [next P,T]
  simp [RawCandidateLower.frame,rev,rowsAt,ds,bs,r,M,List.reverse_append,List.cons_append]

/-- Every digit, delimiter, writer head advance and counter rewind
is real. At handoff the old successor owns those same rows and the
restored exclusive endpoint. -/
theorem one_frame (w a stop : Nat) (tail : List Cell) (out : List Token) :
    execute tick (2*w+2) (amount w a stop tail out) =
      (.increment (ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w stop)
        [.start] (rowsAt w a tail)) ((RawCandidateLower.frame (canonicalBits w a)).reverse++out),[]) :=
  one_frame_lift tick id write_silent counter_back_silent w a stop tail out

/-- Lift just the output-back rows. The caller can intercept the
actual ready word on the subsequent row. -/
theorem output_rewind_lift {A B : Type} (step : A → A × List B) (embed : State → A)
    (back : ∀ i p r,
      step (embed (.outputBack i p r)) = (embed (tick (.outputBack i p r)).1, []))
    (s : Inc) (p r : List Token) :
    execute step (p.length+1) (embed (.outputBack s p r))=(embed (.ready s (p.reverse++r)),[]) := by
  induction p generalizing r with
  | nil =>
    have H : step (embed (.outputBack s [] r)) = (embed (.ready s r),[]) := back _ _ _
    simp only [List.length_nil, List.reverse_nil, List.nil_append, execute.eq_2, H, execute.eq_1]
  | cons b bs ih =>
    have H : step (embed (.outputBack s (b::bs) r))=(embed (.outputBack s bs (b::r)),[]) :=
      back _ _ _
    rw [List.length_cons,next H]
    simp [ih,List.reverse_cons,List.append_assoc]

theorem output_rewind (s : Inc) (p r : List Token) :
    execute tick (p.length+1) (.outputBack s p r)=(.ready s (p.reverse++r),[]) :=
  output_rewind_lift tick id (by intro i p r; cases p <;> rfl) s p r

end PrimeFieldSetupLedger.RawCandidateCounter
