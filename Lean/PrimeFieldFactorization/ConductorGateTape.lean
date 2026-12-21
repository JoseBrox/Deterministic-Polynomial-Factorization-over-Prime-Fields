import PrimeFieldFactorization.ConductorRemainderTape

namespace PrimeFieldTapeLedger.ConductorGateTape
open ReducedAddTape (Digit represented bitN)
open PrimeFieldFactorization.ConductorScan (Data arithmeticGate)
open ConductorFlagTape (observe)

private def word (n x : Nat) : List Bool :=
  (ReducedAddTape.encode n x 0 0).map Digit.x

private theorem word_value (n x : Nat) (hx : x < 2^n) :
    represented id (word n x) = x := by
  have hp := Nat.two_pow_pos n
  simpa only [word,ReducedAddTape.represented_map,id_eq] using
    (ReducedAddTape.encode_read n x 0 0 hx hp hp).1

/-! The two non-modular circuits read actual mounted bits. The lower-bound
scan consumes the candidate once. Each exclusion packet contains equal-width
columns for the candidate and an excluded value; a finite-state equality scan
concatenates those packets and stops at the first equality. -/

namespace Lower
inductive Mode where | low | high (seen : Bool) | done (answer : Bool)
  deriving DecidableEq

structure State where
  m : Mode
  past : List Bool
  rest : List Bool
  deriving DecidableEq

def tick : State → State × List Bool
  | ⟨.low,past,[]⟩ => (⟨.done false,past,[]⟩,[false])
  | ⟨.low,past,b::bs⟩ => (⟨.high false,b::past,bs⟩,[])
  | ⟨.high f,past,[]⟩ => (⟨.done f,past,[]⟩,[f])
  | ⟨.high f,past,b::bs⟩ => (⟨.high (f || b),b::past,bs⟩,[])
  | s@⟨.done _,_,_⟩ => (s,[])

private theorem high_run (bs past : List Bool) (f : Bool) :
    execute tick (bs.length+1) ⟨.high f,past,bs⟩ =
      (⟨.done (f || bs.any id),bs.reverse++past,[]⟩,[f || bs.any id]) := by
  induction bs generalizing past f with
  | nil => cases f <;> rfl
  | cons b bs ih =>
    have H : tick ⟨.high f,past,b::bs⟩ = (⟨.high (f || b),b::past,bs⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2,H]
    simp [ih,List.reverse_cons,List.append_assoc,Bool.or_assoc]

private theorem any_one (bs : List Bool) : bs.any id = true ↔ 0 < represented id bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [represented,bitN,ih] <;> omega

theorem run (bs : List Bool) :
    let b := decide (2 ≤ represented id bs)
    execute tick (bs.length+1) ⟨.low,[],bs⟩ =
      (⟨.done b,bs.reverse,[]⟩,[b]) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have H : tick ⟨.low,[],b::bs⟩ = (⟨.high false,[b],bs⟩,[]) := rfl
    have eq : decide (2 ≤ represented id (b::bs)) = bs.any id := by
      have h : (2 ≤ represented id (b::bs)) ↔ 0 < represented id bs := by
        cases b <;> simp [represented,bitN] <;> omega
      cases he : bs.any id
      · have hz : ¬ 0 < represented id bs := fun h' => by
          have j := (any_one bs).mpr h'
          rw [he] at j
          cases j
        simp [h,hz]
      · simp [h,(any_one bs).mp he]
    rw [List.length_cons,execute.eq_2,H]
    simp [high_run,eq,List.reverse_cons]


end Lower

namespace Exclusion
inductive Cell where
  | pair (d : Digit) | separator | stop
  deriving DecidableEq
inductive Mode where
  | boundary | scan (equalSoFar : Bool) | done (answer : Bool) | malformed
  deriving DecidableEq
structure State where
  m : Mode
  past : List Cell
  rest : List Cell
  deriving DecidableEq

def tick (s : State) : State × List Bool :=
  match s.m,s.rest with
  | .boundary,.pair d::ds =>
    (⟨.scan (decide (d.x=d.y)),.pair d::s.past,ds⟩,[])
  | .scan eq,.pair d::ds =>
    (⟨.scan (eq && decide (d.x=d.y)),.pair d::s.past,ds⟩,[])
  | .boundary,.separator::ds =>
    (⟨.done false,.separator::s.past,ds⟩,[false])
  | .scan eq,.separator::ds =>
    (⟨if eq then .done false else .boundary,.separator::s.past,ds⟩,if eq then [false] else [])
  | .boundary,.stop::ds => (⟨.done true,.stop::s.past,ds⟩,[true])
  | .done _,_ | .malformed,_ => (s,[])
  | _,_ => ({s with m := .malformed},[])

private def eql (ds : List Digit) : Bool := ds.all (fun d => decide (d.x=d.y))

private theorem eql_value (ds : List Digit) :
    eql ds = decide (represented Digit.x ds = represented Digit.y ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have col : (represented Digit.x (d::ds) = represented Digit.y (d::ds)) ↔
        d.x = d.y ∧ represented Digit.x ds = represented Digit.y ds := by
      obtain ⟨x,y,p⟩ := d
      cases x <;> cases y <;> simp [represented,bitN] <;> omega
    simp [eql,List.all_cons,show ds.all (fun d => decide (d.x=d.y)) = _ from ih,col]

private theorem scanned (ds : List Digit) (l r : List Cell) (f : Bool) :
    execute tick ds.length ⟨.scan f,l,ds.map .pair++r⟩ =
      (⟨.scan (f && eql ds),ds.reverse.map .pair++l,r⟩,[]) := by
  induction ds generalizing l f with
  | nil => cases f <;> rfl
  | cons d ds ih =>
    have H : tick ⟨.scan f,l,(d::ds).map .pair++r⟩ =
        (⟨.scan (f && decide (d.x=d.y)),.pair d::l,ds.map .pair++r⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2,H]
    simp [ih,List.reverse_cons,List.append_assoc,eql,Bool.and_assoc]

private theorem word_run (ds : List Digit) (l r : List Cell) :
    execute tick (ds.length+1) ⟨.boundary,l,ds.map .pair++ .separator::r⟩ =
      (⟨if eql ds then .done false else .boundary,
        .separator::(ds.reverse.map .pair++l),r⟩,if eql ds then [false] else []) := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    have H : tick ⟨.boundary,l,(d::ds).map .pair++ .separator::r⟩ =
        (⟨.scan (decide (d.x=d.y)),.pair d::l,ds.map .pair++ .separator::r⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2,H]
    change execute tick (ds.length+1) ⟨.scan (decide (d.x=d.y)),.pair d::l,
      ds.map .pair++ .separator::r⟩ = _
    rw [execute_add,scanned]
    simp [execute,tick,eql,List.reverse_cons,List.append_assoc]

def layout (w x : Nat) : List Nat → List Cell
  | [] => []
  | y::ys => (ReducedAddTape.encode w x y 0).map .pair ++ .separator :: layout w x ys

/-- Exact number of paid local moves to stop, including each visited
separator, and the trailing stop only if every comparison failed. -/
def time (w x : Nat) : List Nat → Nat
  | [] => 1
  | y::ys => (w+1) + if x=y then 0 else time w x ys

private theorem layout_run (w x : Nat) (ys : List Nat) (l r : List Cell)
    (hx : x < 2^w) (hm : ∀ y ∈ ys, y < 2^w) :
    ∃ z, execute tick (time w x ys) ⟨.boundary,l,layout w x ys++ .stop::r⟩ =
      (z,[decide (x ∉ ys)]) := by
  induction ys generalizing l with
  | nil => exact ⟨_,rfl⟩
  | cons y ys ih =>
    let ds := ReducedAddTape.encode w x y 0
    have hlen : ds.length = w := ReducedAddTape.encode_length _ _ _ _
    have hxy := ReducedAddTape.encode_read w x y 0 hx (hm y (by simp)) (Nat.two_pow_pos w)
    have hE : eql ds = decide (x=y) := by
      change represented Digit.x ds = x ∧ represented Digit.y ds = y ∧ _ at hxy
      rw [eql_value,hxy.1,hxy.2.1]
    have h := word_run ds l (layout w x ys++ .stop::r)
    rw [hlen,hE] at h
    change execute tick _ ⟨.boundary,l,ds.map .pair ++ .separator :: (layout w x ys++ .stop::r)⟩ = _ at h
    by_cases e : x=y
    · refine ⟨⟨.done false,.separator::(ds.reverse.map .pair++l),layout w x ys++ .stop::r⟩,?_⟩
      simpa [time,layout,e,ds,List.append_assoc] using h
    · have hchild : ∀ a ∈ ys, a < 2^w := fun a ha => hm a (by simp [ha])
      obtain ⟨z,Hz⟩ := ih (.separator::(ds.reverse.map .pair++l)) hchild
      simp only [e,decide_false,Bool.false_eq_true,↓reduceIte] at h
      refine ⟨z,?_⟩
      simp only [time,e,↓reduceIte,layout,List.append_assoc,List.cons_append]
      change execute tick ((w+1)+time w x ys) ⟨.boundary,l,ds.map .pair ++
        .separator :: (layout w x ys++ .stop::r)⟩ = _
      rw [execute_add,h]
      change execute tick (time w x ys) _ = _
      simpa [e] using Hz

def start (w x : Nat) (ys : List Nat) (tail : List Cell) : State :=
  ⟨.boundary,[],layout w x ys++ .stop::tail⟩

theorem run (w x : Nat) (ys : List Nat) (tail : List Cell)
    (hx : x < 2^w) (hm : ∀ y ∈ ys, y < 2^w) :
    ∃ z, execute tick (time w x ys) (start w x ys tail) =
      (z,[decide (x ∉ ys)]) := by
  exact layout_run w x ys [] tail hx hm

end Exclusion

open ConductorRemainderTape (Class classify classify_one classify_zero)

inductive Stage where
  | lower | direct | discriminant | avoid | congruence | square
  deriving DecidableEq

inductive Job where
  | lower (s : Lower.State)
  | exclude (primary : Bool) (s : Exclusion.State)
  | residue (test : Stage) (s : ConductorRemainderTape.State)
  deriving DecidableEq

def Job.tag : Job → Stage
  | .lower _ => .lower
  | .exclude true _ => .direct
  | .exclude false _ => .avoid
  | .residue tag _ => tag

private def residueAnswer (s : Stage) (c : Class) : Bool :=
  match s with
  | .discriminant => decide (c ≠ .zero)
  | .congruence => decide (c = .one)
  | .square => decide (c ≠ .one)
  | _ => false

def jobTick : Job → Job × List Bool
  | .lower s => let t := Lower.tick s; (.lower t.1,t.2)
  | .exclude p s => let t := Exclusion.tick s; (.exclude p t.1,t.2)
  | .residue kind s =>
    let t := ConductorRemainderTape.tick s
    (.residue kind t.1,t.2.map (residueAnswer kind))

private theorem tag_fixed (j : Job) : (jobTick j).1.tag = j.tag := by
  cases j with
  | exclude p s => cases p <;> rfl
  | lower s | residue t s => rfl

/-- All six operands are already mounted on their own bounded, fixed bank
of heads. The controller merely selects a bank on the tick a reply is
emitted. The completed prefix is retained; the unrun suffix remains
bit-for-bit at its original mounts. -/
inductive State where
  | running (current : Job) (unrun completed : List Job)
  | finished (accepted : Bool) (unrun completed : List Job)
  deriving DecidableEq

def begin (jobs completed : List Job) : State :=
  match jobs with
  | [] => .finished true [] completed
  | j::js => .running j js completed

private def handoff (b : Bool) (todo done : List Job) : State :=
  if b then begin todo done else .finished false todo done

/-- One step of the real submachine, followed by a constant-size control
switch on its emitted bit. No submachine is called on a rejected suffix. -/
def tick : State → State × List (Stage × Bool)
  | .running j todo done =>
    let t := jobTick j
    match t.2 with
    | [] => (.running t.1 todo done,[])
    | b::_ => (handoff b todo (t.1::done),[(j.tag,b)])
  | s@(.finished _ _ _) => (s,[])

private theorem projected {T A : Type} (f : T → T × List A) (wrap : T → Job) (enc : A → Bool)
    (step : ∀ s, jobTick (wrap s) = (wrap (f s).1,(f s).2.map enc))
    (s : T) (n : Nat) :
    execute jobTick n (wrap s) =
      let z := execute f n s
      (wrap z.1,z.2.map enc) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2,step]
    simp [ih,List.map_append]

/-- From a concrete single-emission submachine trace, find the actual
first emission tick. No fresh tape or assumed composition boundary. -/
private theorem job_until_reply (j : Job) (todo past : List Job) (b : Bool) (n : Nat)
    (H : (execute jobTick n j).2 = [b]) :
    ∃ z t, t ≤ n ∧ execute tick t (.running j todo past) =
      (handoff b todo (z::past),[(j.tag,b)]) := by
  induction n generalizing j with
  | zero => simp [execute] at H
  | succ n ih =>
    cases h : jobTick j with
    | mk next outs =>
      rw [execute.eq_2,h] at H
      change outs ++ (execute jobTick n next).2 = [b] at H
      cases outs with
      | nil =>
        obtain ⟨z,t,ht,F⟩ := ih next (by simpa using H)
        have htag : next.tag = j.tag := by
          have E := tag_fixed j
          rwa [h] at E
        refine ⟨z,t+1,by omega,?_⟩
        have hstep : tick (.running j todo past) = (.running next todo past,[]) := by simp [tick,h]
        rw [execute.eq_2,hstep]
        simp [F,htag]
      | cons a rest =>
        have hab : a=b := (List.cons.inj H).1
        subst a
        refine ⟨next,1,by omega,?_⟩
        have hstep : tick (.running j todo past) = (handoff b todo (next::past),[(j.tag,b)]) := by
          simp [tick,h]
        simp [execute,hstep]

structure Spec where
  job : Job
  answer : Bool
  budget : Nat

def answers : List Spec → List (Stage × Bool)
  | [] => []
  | a::xs => (a.job.tag,a.answer) :: if a.answer then answers xs else []

def accepting : List Spec → Bool
  | [] => true
  | a::xs => a.answer && accepting xs

def budget : List Spec → Nat
  | [] => 0
  | a::xs => a.budget + if a.answer then budget xs else 0

def unrun : List Spec → List Job
  | [] => []
  | a::xs => if a.answer then unrun xs else xs.map Spec.job

private theorem run_specs (xs : List Spec) (past : List Job)
    (ok : ∀ a ∈ xs, (execute jobTick a.budget a.job).2 = [a.answer]) :
    ∃ completed, ChargedSegment tick (begin (xs.map Spec.job) past)
      (.finished (accepting xs) (unrun xs) completed) (answers xs) (budget xs) := by
  induction xs generalizing past with
  | nil => exact ⟨past,0,Nat.le_refl _,rfl⟩
  | cons a xs ih =>
    obtain ⟨z,t,ht,E⟩ := job_until_reply a.job (xs.map Spec.job) past a.answer a.budget (ok a (by simp))
    have step : ChargedSegment tick (.running a.job (xs.map Spec.job) past)
        (handoff a.answer (xs.map Spec.job) (z::past)) [(a.job.tag,a.answer)] a.budget :=
      ⟨t,ht,E⟩
    cases ha : a.answer
    · exact ⟨z::past,by simpa [begin,handoff,accepting,unrun,answers,budget,ha] using step⟩
    · obtain ⟨completed,tail⟩ := ih (z::past) (fun b hb => ok b (by simp [hb]))
      rw [show handoff a.answer (xs.map Spec.job) (z::past) =
          begin (xs.map Spec.job) (z::past) by simp [handoff,ha]] at step
      exact ⟨completed,by simpa [begin,accepting,unrun,answers,budget,ha] using step.join tail⟩

private def lowerSpec (w x : Nat) : Spec :=
  ⟨.lower ⟨.low,[],word w x⟩,decide (2≤x),w+1⟩

private def exSpec (primary : Bool) (w x : Nat) (ys : List Nat) : Spec :=
  ⟨.exclude primary (Exclusion.start w x ys []),decide (x ∉ ys),Exclusion.time w x ys⟩

private def modSpec (tag : Stage) (w x m : Nat) (answer : Bool) : Spec :=
  ⟨.residue tag (ConductorRemainderTape.start w w x m []),answer,
    ConductorRemainderTape.cost w w⟩

/-- Literal mounted operands and their proof-only reference comparison.
The square modulus is already encoded; no runtime tick computes it or
does an uncharged binary-to-tape conversion. The exclusion input likewise
contains actual paired columns, including its candidate-bit copies. -/
def specs (w : Nat) (d : Data) (ell : Nat) : List Spec :=
  [lowerSpec w ell,
    exSpec true w ell [d.r,d.p],
    modSpec .discriminant w d.D ell (decide (d.D % ell ≠ 0)),
    exSpec false w ell d.avoid,
    modSpec .congruence w ell d.r (decide (ell % d.r = 1)),
    modSpec .square w ell (d.r*d.r) (decide (ell % (d.r*d.r) ≠ 1))]

def start (w : Nat) (d : Data) (ell : Nat) : State :=
  begin ((specs w d ell).map Spec.job) []

private theorem lower_value (w x : Nat) (h : x < 2^w) :
    (execute jobTick (lowerSpec w x).budget (lowerSpec w x).job).2 =
      [(lowerSpec w x).answer] := by
  let bs := word w x
  have P := projected Lower.tick Job.lower id (by intro s; simp [jobTick]) ⟨.low,[],bs⟩ (w+1)
  have L : bs.length = w := by simp [bs,word,ReducedAddTape.encode_length]
  have H := Lower.run bs
  rw [L,word_value w x h] at H
  rw [H] at P
  exact congrArg Prod.snd P

private theorem ex_value (p : Bool) (w x : Nat) (ys : List Nat)
    (hx : x < 2^w) (hm : ∀ y ∈ ys, y < 2^w) :
    (execute jobTick (exSpec p w x ys).budget (exSpec p w x ys).job).2 =
      [(exSpec p w x ys).answer] := by
  have P := projected Exclusion.tick (Job.exclude p) id (by intro s; simp [jobTick])
    (Exclusion.start w x ys []) (Exclusion.time w x ys)
  obtain ⟨z,H⟩ := Exclusion.run w x ys [] hx hm
  rw [H] at P
  exact congrArg Prod.snd P

private theorem residue_value (tag : Stage) (w x m : Nat)
    (hx : x < 2^w) (hm : m < 2^w) (mp : 0 < m) :
    (execute jobTick (ConductorRemainderTape.cost w w)
      (.residue tag (ConductorRemainderTape.start w w x m []))).2 =
      [residueAnswer tag (classify (x%m))] := by
  have P := projected ConductorRemainderTape.tick (Job.residue tag) (residueAnswer tag)
    (by intro s; rfl) (ConductorRemainderTape.start w w x m []) (ConductorRemainderTape.cost w w)
  obtain ⟨ys,_,_,_,E⟩ := ConductorRemainderTape.compute w w x m [] hx hm mp
  rw [E] at P
  exact congrArg Prod.snd P

theorem bool_agrees (w : Nat) (d : Data) (ell : Nat) :
    accepting (specs w d ell) = decide (arithmeticGate d ell) := by
  apply Bool.eq_iff_iff.mpr
  simp [accepting,specs,lowerSpec,exSpec,modSpec,arithmeticGate,and_assoc]

theorem observe_agrees (w : Nat) (d : Data) (ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool) :
    accepting (specs w d ell) = (observe d pb sb ob ell).gate := by
  rw [bool_agrees]
  by_cases h : arithmeticGate d ell
  · cases hp : pb ell <;> cases hs : sb ell <;> simp [observe,h,hp,hs]
  · simp [observe,h]

private theorem specs_sound (w : Nat) (d : Data) (ell : Nat)
    (wEll : ell < 2^w) (wR : d.r < 2^w) (wP : d.p < 2^w)
    (wD : d.D < 2^w) (wSq : d.r*d.r < 2^w) (hr : 0 < d.r)
    (wAvoid : ∀ a ∈ d.avoid, a < 2^w) (h : 2 ≤ ell) :
    ∀ a ∈ specs w d ell, (execute jobTick a.budget a.job).2 = [a.answer] := by
    have L := lower_value w ell wEll
    have X := ex_value true w ell [d.r,d.p] wEll (by
      intro y hy
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl | rfl
      · exact wR
      · exact wP)
    have D : (execute jobTick (modSpec .discriminant w d.D ell (decide (d.D % ell ≠ 0))).budget
        (modSpec .discriminant w d.D ell (decide (d.D % ell ≠ 0))).job).2 =
        [(modSpec .discriminant w d.D ell (decide (d.D % ell ≠ 0))).answer] := by
      simpa [modSpec,residueAnswer,classify_zero] using
        residue_value .discriminant w d.D ell wD wEll (by omega)
    have A := ex_value false w ell d.avoid wEll wAvoid
    have R : (execute jobTick (modSpec .congruence w ell d.r (decide (ell % d.r = 1))).budget
        (modSpec .congruence w ell d.r (decide (ell % d.r = 1))).job).2 =
        [(modSpec .congruence w ell d.r (decide (ell % d.r = 1))).answer] := by
      simpa [modSpec,residueAnswer,classify_one] using
        residue_value .congruence w ell d.r wEll wR hr
    have S : (execute jobTick (modSpec .square w ell (d.r*d.r) (decide (ell % (d.r*d.r) ≠ 1))).budget
        (modSpec .square w ell (d.r*d.r) (decide (ell % (d.r*d.r) ≠ 1))).job).2 =
        [(modSpec .square w ell (d.r*d.r) (decide (ell % (d.r*d.r) ≠ 1))).answer] := by
      simpa [modSpec,residueAnswer,classify_one] using
        residue_value .square w ell (d.r*d.r) wEll wSq (Nat.mul_pos hr hr)
    intro a ha
    simp only [specs,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact L
    · exact X
    · exact D
    · exact A
    · exact R
    · exact S

/-- Every legal nonzero conductor parameter uses the same fixed controller
for all candidates, including ell below two. The canonical sequence is the
actual arithmetic gate: lower bound, r/p exclusions, discriminant, avoid
list, mod r, mod r². A rejection leaves the suffix of unrun jobs exactly
at its initial state. The trace is an observation of that same run, not a
second evaluation of the predicates. -/
theorem gate_run (w : Nat) (d : Data) (ell : Nat)
    (wEll : ell < 2^w) (wR : d.r < 2^w) (wP : d.p < 2^w)
    (wD : d.D < 2^w) (wSq : d.r*d.r < 2^w) (hr : 0 < d.r)
    (wAvoid : ∀ a ∈ d.avoid, a < 2^w) :
    ∃ completed, ChargedSegment tick (start w d ell)
      (.finished (decide (arithmeticGate d ell)) (unrun (specs w d ell)) completed)
      (answers (specs w d ell)) (budget (specs w d ell)) := by
  rw [← bool_agrees w d ell]
  by_cases h : 2≤ell
  · exact run_specs (specs w d ell) [] (specs_sound w d ell wEll wR wP wD wSq hr wAvoid h)
  · let a := lowerSpec w ell
    let tail := (specs w d ell).tail
    have EL : a.answer = false := by simp [a,lowerSpec,h]
    have L := lower_value w ell wEll
    change (execute jobTick a.budget a.job).2 = [a.answer] at L
    rw [EL] at L
    obtain ⟨z,t,ht,E⟩ := job_until_reply a.job (tail.map Spec.job) [] false a.budget L
    have hs : specs w d ell = a::tail := rfl
    have q : ChargedSegment tick (.running a.job (tail.map Spec.job) [])
        (.finished false (tail.map Spec.job) [z]) [(a.job.tag,false)] a.budget :=
      ⟨t,ht,E⟩
    refine ⟨[z],?_⟩
    simpa [start,hs,begin,accepting,unrun,answers,budget,EL] using q

/-- Actual callback bit at the terminal state of the same-run tape gate.
When false the public short-circuit caller returns the all-false record. -/
theorem observe_run (w : Nat) (d : Data) (ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (wEll : ell < 2^w) (wR : d.r < 2^w) (wP : d.p < 2^w)
    (wD : d.D < 2^w) (wSq : d.r*d.r < 2^w) (hr : 0 < d.r)
    (wAvoid : ∀ a ∈ d.avoid, a < 2^w) :
    let b := (observe d pb sb ob ell).gate
    (∃ done, ChargedSegment tick (start w d ell)
      (.finished b (unrun (specs w d ell)) done) (answers (specs w d ell)) (budget (specs w d ell))) ∧
    (b = false → observe d pb sb ob ell = ⟨false,false,false,false⟩) := by
  have H := gate_run w d ell wEll wR wP wD wSq hr wAvoid
  rw [← bool_agrees w d ell,observe_agrees w d ell pb sb ob] at H
  refine ⟨H,?_⟩
  intro hb
  by_cases g : arithmeticGate d ell
  · cases hp : pb ell <;> cases hs : sb ell <;> simp [observe,g,hp,hs] at hb
  · simp [observe,g]

/-- A completed job never moves its heads on later ticks. -/
private theorem quiet_after_reply (j : Job) (b : Bool) (out : List Bool)
    (h : (jobTick j).2 = b::out) : jobTick (jobTick j).1 = ((jobTick j).1,[]) := by
  cases j with
  | lower s =>
    rcases s with ⟨m,l,r⟩
    cases m <;> cases r <;> first | rfl | simp [jobTick,Lower.tick] at h
  | exclude p s =>
    rcases s with ⟨m,l,r⟩
    cases m <;> cases r with
    | nil => simp [jobTick,Exclusion.tick] at h
    | cons a r =>
      cases a <;> first | rfl | simp_all [jobTick,Exclusion.tick]
      all_goals rename_i eq; cases eq <;> simp_all
  | residue t s =>
    rcases s with ⟨m,i,l,r⟩
    cases m with
    | ready c => cases i <;> first | rfl | simp [jobTick,ConductorRemainderTape.tick] at h
    | scan c b' =>
      cases r with
      | nil => simp [jobTick,ConductorRemainderTape.tick] at h
      | cons a r =>
        cases a <;> first | simp [jobTick,ConductorRemainderTape.tick] at h
    | back u c =>
      cases r with
      | nil => simp [jobTick,ConductorRemainderTape.tick] at h
      | cons a r =>
        cases a <;> first | simp [jobTick,ConductorRemainderTape.tick] at h
    | done | bad => simp [jobTick,ConductorRemainderTape.tick] at h

private theorem quiet_run (j : Job) (idle : jobTick j = (j,[])) (n : Nat) :
    execute jobTick n j = (j,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,idle,ih,List.nil_append]

private theorem job_saves (j : Job) (todo past : List Job) (b : Bool) (n : Nat)
    (H : (execute jobTick n j).2 = [b]) :
    ChargedSegment tick (.running j todo past)
      (handoff b todo ((execute jobTick n j).1::past)) [(j.tag,b)] n := by
  induction n generalizing j with
  | zero => simp [execute] at H
  | succ n ih =>
    cases h : jobTick j with
    | mk next outs =>
      rw [execute.eq_2,h] at H ⊢
      change outs ++ (execute jobTick n next).2 = [b] at H
      cases outs with
      | nil =>
        obtain ⟨t,ht,F⟩ := ih next (by simpa using H)
        have htag : next.tag = j.tag := by
          have E := tag_fixed j
          rwa [h] at E
        refine ⟨t+1,by omega,?_⟩
        have hstep : tick (.running j todo past) = (.running next todo past,[]) := by simp [tick,h]
        rw [execute.eq_2,hstep]
        simp [F,htag]
      | cons a rest =>
        have hab : a=b := (List.cons.inj H).1
        subst a
        have idle := quiet_after_reply j b rest (by rw [h])
        rw [h] at idle
        simp only at idle
        change ChargedSegment tick (.running j todo past)
          (handoff b todo ((execute jobTick n next).1::past)) [(j.tag,b)] (n+1)
        rw [quiet_run next idle n]
        refine ⟨1,by omega,?_⟩
        have hstep : tick (.running j todo past) = (handoff b todo (next::past),[(j.tag,b)]) := by
          simp [tick,h]
        simp [execute,hstep]

private def completedJob (a : Spec) : Job := (execute jobTick a.budget a.job).1

private theorem run_true_specs (xs : List Spec) (past : List Job)
    (ok : ∀ a ∈ xs, (execute jobTick a.budget a.job).2 = [a.answer])
    (yes : accepting xs = true) :
    ChargedSegment tick (begin (xs.map Spec.job) past)
      (.finished true [] ((xs.map completedJob).reverse ++ past)) (answers xs) (budget xs) := by
  induction xs generalizing past with
  | nil => exact ⟨0,Nat.le_refl _,rfl⟩
  | cons a xs ih =>
    have Y : a.answer = true ∧ accepting xs = true := by simpa [accepting] using yes
    have H := job_saves a.job (xs.map Spec.job) past a.answer a.budget (ok a (by simp))
    have step : ChargedSegment tick (.running a.job (xs.map Spec.job) past)
        (begin (xs.map Spec.job) (completedJob a::past)) [(a.job.tag,true)] a.budget := by
      simpa only [Y.1,completedJob,handoff,↓reduceIte] using H
    have tail := ih (completedJob a::past) (fun b hb => ok b (by simp [hb])) Y.2
    simpa [begin,answers,budget,Y.1,List.reverse_cons,List.append_assoc] using step.join tail

/-- On any accepting run, the physical discriminator is the third saved
job. Its single live source head carries the actual remainder and modulus;
no new words are mounted by this theorem. The other five jobs are the
untouched real endpoints of their own earlier runs. -/
theorem gate_run_both_saved (w : Nat) (d : Data) (q : Nat)
    (wQ : q<2^w) (wR : d.r<2^w) (wP : d.p<2^w) (wD : d.D<2^w)
    (wSq : d.r*d.r<2^w) (hr : 0<d.r) (wA : ∀ a ∈ d.avoid, a<2^w) (hg : arithmeticGate d q) :
    ∃ (rows cRows : List Digit) (sq av direct lower : Job),
      rows.length = w ∧ represented Digit.p rows = q ∧ represented Digit.x rows = d.D%q ∧
      cRows.length=w ∧ represented Digit.p cRows=d.r ∧ represented Digit.x cRows=1 ∧
      ChargedSegment tick (start w d q)
        (.finished true [] [sq,.residue .congruence
          ⟨.done .one,[],[.start],cRows.map .raw++[.stop]⟩,av,.residue .discriminant
          {ConductorRemainderTape.ready (classify (d.D%q)) [] rows [] with
            mode := .done (classify (d.D%q))},direct,lower])
        (answers (specs w d q)) (budget (specs w d q)) := by
  obtain ⟨rows,wl,mv,rv,E⟩ := ConductorRemainderTape.compute w w d.D q [] wD wQ (by have := hg.1; omega)
  let a := modSpec .discriminant w d.D q (decide (d.D%q ≠ 0))
  have D := projected ConductorRemainderTape.tick (Job.residue .discriminant) (residueAnswer .discriminant)
    (by intro s; rfl) (ConductorRemainderTape.start w w d.D q []) (ConductorRemainderTape.cost w w)
  rw [E] at D
  have DA : completedJob a = .residue .discriminant
      {ConductorRemainderTape.ready (classify (d.D%q)) [] rows [] with
        mode := .done (classify (d.D%q))} := congrArg Prod.fst D
  have Y : accepting (specs w d q) = true := by rw [bool_agrees]; exact decide_eq_true hg
  have S := run_true_specs (specs w d q) [] (specs_sound w d q wQ wR wP wD wSq hr wA hg.1) Y
  let sq := modSpec .square w q (d.r*d.r) (decide (q%(d.r*d.r) ≠ 1))
  let cong := modSpec .congruence w q d.r (decide (q%d.r=1))
  have qmod : q%d.r=1 := hg.2.2.2.2.2.1
  obtain ⟨cRows,cW,cV,cX,E₀⟩ := ConductorRemainderTape.compute w w q d.r [] wQ wR hr
  rw [qmod] at cX E₀
  have CD := projected ConductorRemainderTape.tick (Job.residue .congruence) (residueAnswer .congruence)
    (by intro s; rfl) (ConductorRemainderTape.start w w q d.r []) (ConductorRemainderTape.cost w w)
  rw [E₀] at CD
  have CQ : completedJob cong = .residue .congruence ⟨.done .one,[],[.start],cRows.map .raw++[.stop]⟩ :=
    congrArg Prod.fst CD
  let av := exSpec false w q d.avoid
  let direct := exSpec true w q [d.r,d.p]
  let lower := lowerSpec w q
  change ChargedSegment tick (start w d q)
    (.finished true [] [completedJob sq,completedJob cong,completedJob av,completedJob a,
      completedJob direct,completedJob lower]) (answers (specs w d q)) (budget (specs w d q)) at S
  rw [DA,CQ] at S
  exact ⟨rows,cRows,_,_,_,_,wl,mv,rv,cW,cV,cX,S⟩

theorem gate_run_saved (w : Nat) (d : Data) (q : Nat)
    (wQ : q<2^w) (wR : d.r<2^w) (wP : d.p<2^w) (wD : d.D<2^w)
    (wSq : d.r*d.r<2^w) (hr : 0<d.r) (wA : ∀ a ∈ d.avoid, a<2^w) (hg : arithmeticGate d q) :
    ∃ (rows : List Digit) (sq cong av direct lower : Job),
      rows.length = w ∧ represented Digit.p rows = q ∧ represented Digit.x rows = d.D%q ∧
      ChargedSegment tick (start w d q)
        (.finished true [] [sq,cong,av,.residue .discriminant
          {ConductorRemainderTape.ready (classify (d.D%q)) [] rows [] with
            mode := .done (classify (d.D%q))},direct,lower])
        (answers (specs w d q)) (budget (specs w d q)) := by
  obtain ⟨rows,cRows,sq,av,di,lo,L,Q,R,_,_,_,E⟩ := gate_run_both_saved w d q wQ wR wP wD wSq hr wA hg
  exact ⟨rows,sq,.residue .congruence ⟨.done .one,[],[.start],cRows.map .raw++[.stop]⟩,av,di,lo,L,Q,R,E⟩

end PrimeFieldTapeLedger.ConductorGateTape
