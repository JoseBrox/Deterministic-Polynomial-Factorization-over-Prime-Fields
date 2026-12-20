import PrimeFieldFactorization.SetupFrontHitTape

namespace PrimeFieldSetupLedger.InsertTape
open PrimeFieldTapeLedger
open FrontHitTape (Frag Cell cells bits frame record pack keyBits hitTime)

/-- A two-way tape zipper. Empty lists describe implicit blank cells to
either side. The current cell is the head of right, or blank if absent. -/
structure Tape where
  left : List (Option Cell)
  right : List (Option Cell)
  deriving DecidableEq

def Tape.cur (t : Tape) := t.right.head?.getD none

def Tape.goR (t : Tape) : Tape := ⟨t.cur :: t.left,t.right.tail⟩

def Tape.goL (t : Tape) : Tape := ⟨t.left.tail,t.left.head?.getD none :: t.right⟩

def Tape.writeL (t : Tape) (cell : Cell) : Tape :=
  ⟨t.left.tail,t.left.head?.getD none :: some cell :: t.right.tail⟩

def Tape.writeR (t : Tape) (cell : Cell) : Tape := ⟨some cell :: t.left,t.right.tail⟩

inductive Phase where
  | scan | copyStop | copy | skipKey | emit | rewind | done | reject
  deriving DecidableEq

structure State where
  mode : Phase
  source : Tape
  cache : Tape
  deriving DecidableEq

/-- Only head cells and finite control are read. The source is not modified.
The cache writes grow into blank cells on the left of the old sentinel;
its existing data cells are never copied. -/
def tick (s : State) : State × List (Option Bool) :=
  let a := s.source
  let c := s.cache
  let bad := ({s with mode := .reject}, [])
  match s.mode with
  | .scan =>
    match a.cur with
    | some (.data .stop) => (⟨.copyStop,a,c.goL⟩,[])
    | some (.data _) => (⟨.scan,a.goR,c⟩,[])
    | _ => bad
  | .copyStop =>
    match a.cur,c.cur with
    | some (.data .stop),some .mark => (⟨.copy,a.goL,c.writeL (.data .stop)⟩,[])
    | _,_ => bad
  | .copy =>
    match a.cur,c.cur with
    | some (.data f),none => (⟨.copy,a.goL,c.writeL (.data f)⟩,[])
    | some .mark,none => (⟨.skipKey,a.goR,c.writeR .mark⟩,[])
    | _,_ => bad
  | .skipKey =>
    match c.cur with
    | some (.data (.bit _)) => (⟨.skipKey,a,c.goR⟩,[])
    | some (.data .sep) => (⟨.emit,a,c.goR⟩,[])
    | _ => bad
  | .emit =>
    match c.cur with
    | some (.data (.bit b)) => (⟨.emit,a,c.goR⟩,[some b])
    | some (.data .stop) => (⟨.rewind,a,c.goL⟩,[none])
    | _ => bad
  | .rewind =>
    match c.cur with
    | some (.data _) => (⟨.rewind,a,c.goL⟩,[])
    | some .mark => (⟨.done,a,c.goR⟩,[])
    | _ => bad
  | .done | .reject => (s,[])

private theorem next {s z : State} {u : List (Option Bool)} (h : tick s = (z,u)) (n : Nat) :
    execute tick (n+1) s = ((execute tick n z).1,u ++ (execute tick n z).2) := by
  rw [execute.eq_2,h]

private def data (p : List Frag) : List (Option Cell) := (cells p).map some
private def datum (f : Frag) : Option Cell := some (.data f)

@[simp] private theorem data_nil : data [] = [] := rfl

private theorem data_cons (f : Frag) (p : List Frag) : data (f::p) = datum f :: data p := rfl
private theorem data_append (p q : List Frag) : data (p ++ q) = data p ++ data q := by
  simp [data,cells]

private def mounted (r : List (Option Cell)) : Tape := ⟨[some .mark],r⟩

private def view (p : List Frag) (r : List (Option Cell)) : Tape :=
  ⟨data p ++ [some .mark],r⟩

private def back (p : List Frag) (r : List (Option Cell)) : Tape :=
  match p with
  | [] => ⟨[],some .mark :: r⟩
  | f::fs => view fs (datum f :: r)

private theorem scan_run (p l : List Frag) (t r : List (Option Cell))
    (h : Frag.stop ∉ p) :
    execute tick (p.length+1) ⟨.scan,view l (data p ++ datum .stop :: t),mounted r⟩ =
      (⟨.copyStop,view (p.reverse ++ l) (datum .stop :: t),⟨[],some .mark::r⟩⟩,[]) := by
  induction p generalizing l with
  | nil => rfl
  | cons f fs ih =>
    have hn : Frag.stop ≠ f ∧ Frag.stop ∉ fs := by simpa using h
    have H : tick ⟨.scan,view l (data (f::fs) ++ datum .stop :: t),mounted r⟩ =
        (⟨.scan,view (f::l) (data fs ++ datum .stop :: t),mounted r⟩,[]) := by
      cases f <;> first | rfl | exact False.elim (hn.1 rfl)
    rw [List.length_cons,next H,ih _ hn.2]
    simp [List.append_assoc]

private theorem copy_run (p : List Frag) (t r : List (Option Cell)) :
    execute tick (p.length+1) ⟨.copy,back p t,⟨[],none::r⟩⟩ =
      (⟨.skipKey,mounted (data p.reverse ++ t),mounted (data p.reverse ++ r)⟩,[]) := by
  induction p generalizing t r with
  | nil => rfl
  | cons f fs ih =>
    have H : tick ⟨.copy,back (f::fs) t,⟨[],none::r⟩⟩ =
        (⟨.copy,back fs (datum f :: t),⟨[],none::datum f::r⟩⟩,[]) := by
      cases fs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [data_append,data_cons,List.append_assoc]

private theorem turn (p : List Frag) (t r : List (Option Cell)) :
    tick ⟨.copyStop,view p (datum .stop :: t),⟨[],some .mark::r⟩⟩ =
      (⟨.copy,back p (datum .stop :: t),⟨[],none::datum .stop::r⟩⟩,[]) := by
  cases p <;> rfl

private theorem miss_write (p : List Frag) (t r : List (Option Cell)) (h : Frag.stop ∉ p) :
    execute tick ((p.length+1)+(p.length+2))
      ⟨.scan,mounted (data p ++ datum .stop::t),mounted r⟩ =
      (⟨.skipKey,mounted (data p ++ datum .stop::t),mounted (data p ++ datum .stop::r)⟩,[]) := by
  have H := scan_run p [] t r h
  simp only [List.append_nil, view] at H
  rw [execute_add]
  change ((execute tick (p.length+2)
      (execute tick (p.length+1) ⟨.scan,mounted (data p ++ datum .stop::t),mounted r⟩).1).1,
    (execute tick (p.length+1) ⟨.scan,mounted (data p ++ datum .stop::t),mounted r⟩).2 ++
      (execute tick (p.length+2)
        (execute tick (p.length+1) ⟨.scan,mounted (data p ++ datum .stop::t),mounted r⟩).1).2) = _
  rw [show mounted (data p ++ datum .stop::t) =
       ⟨data [] ++ [some .mark],data p ++ datum .stop::t⟩ by rfl,H]
  simp only [List.nil_append]
  change ((execute tick ((p.length+1)+1) ⟨.copyStop,view p.reverse (datum .stop::t),
      ⟨[],some .mark::r⟩⟩).1,
    (execute tick ((p.length+1)+1) ⟨.copyStop,view p.reverse (datum .stop::t),
      ⟨[],some .mark::r⟩⟩).2) = _
  rw [next (turn p.reverse t r)]
  rw [show p.length+1 = p.reverse.length+1 by simp,copy_run]
  simp [mounted]

private theorem skip_run (k : List Bool) (p : List Frag)
    (r : List (Option Cell)) (a : Tape) :
    execute tick (k.length+1) ⟨.skipKey,a,view p (data (bits k) ++ datum .sep::r)⟩ =
      (⟨.emit,a,view (.sep :: (bits k).reverse ++ p) r⟩,[]) := by
  induction k generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have H : tick ⟨.skipKey,a,view p (data (bits (b::bs)) ++ datum .sep::r)⟩ =
        (⟨.skipKey,a,view (.bit b::p) (data (bits bs) ++ datum .sep::r)⟩,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [bits,List.append_assoc]

private theorem emit_run (v : List Bool) (p : List Frag) (r : List (Option Cell)) (a : Tape) :
    execute tick (v.length+1) ⟨.emit,a,view p (data (bits v) ++ datum .stop::r)⟩ =
      (⟨.rewind,a,back ((bits v).reverse ++ p) (datum .stop::r)⟩,frame v) := by
  induction v generalizing p with
  | nil => cases p <;> rfl
  | cons b bs ih =>
    have H : tick ⟨.emit,a,view p (data (bits (b::bs)) ++ datum .stop::r)⟩ =
        (⟨.emit,a,view (.bit b::p) (data (bits bs) ++ datum .stop::r)⟩,[some b]) := rfl
    rw [List.length_cons,next H,ih]
    simp [bits,frame,List.append_assoc]

private theorem rewind_run (p : List Frag) (r : List (Option Cell)) (a : Tape) :
    execute tick (p.length+1) ⟨.rewind,a,back p r⟩ =
      (⟨.done,a,mounted (data p.reverse ++ r)⟩,[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons f fs ih =>
    have H : tick ⟨.rewind,a,back (f::fs) r⟩ =
        (⟨.rewind,a,back fs (datum f::r)⟩,[]) := by cases fs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [data_append,data_cons,List.append_assoc]

private def body (k v : List Bool) := bits k ++ .sep::bits v

private theorem body_no_stop (k v : List Bool) : Frag.stop ∉ body k v := by
  simp [body,bits]

private theorem record_map (k v : List Bool) (r : List Cell) :
    (record k v ++ r).map some = data (body k v) ++ datum .stop :: r.map some := by
  simp [record,body,data,cells,datum,List.append_assoc]

private theorem read_run (k v : List Bool) (r : List (Option Cell)) (a : Tape) :
    execute tick (hitTime k v) ⟨.skipKey,a,mounted (data (body k v) ++ datum .stop :: r)⟩ =
      (⟨.done,a,mounted (data (body k v) ++ datum .stop::r)⟩,frame v) := by
  let p := (bits v).reverse ++ .sep :: (bits k).reverse
  have ht : hitTime k v = ((k.length+1)+(v.length+1))+(p.length+1) := by
    simp [hitTime,p,bits]; omega
  have hb : data (body k v) ++ datum .stop :: r =
      data (bits k) ++ datum .sep :: (data (bits v) ++ datum .stop::r) := by
    simp [body,data_append,data_cons,List.append_assoc]
  have hk := skip_run k [] (data (bits v) ++ datum .stop::r) a
  rw [List.append_nil] at hk
  change execute tick (k.length+1)
    ⟨.skipKey,a,mounted (data (bits k) ++ datum .sep :: (data (bits v) ++ datum .stop :: r))⟩ = _ at hk
  rw [ht,execute_add,execute_add,hb,hk]
  simp only [emit_run,List.nil_append]
  change ((execute tick (p.length+1) ⟨.rewind,a,back p (datum .stop::r)⟩).1,
    frame v ++ (execute tick (p.length+1) ⟨.rewind,a,back p (datum .stop::r)⟩).2) = _
  rw [rewind_run]
  simp [p,data_append,data_cons,List.append_assoc]

/-- Initial source is an authenticated forward-framed record on an independent
read-only tape, with arbitrary unread suffix. Cache begins on its first cell. -/
def start (k v : List Bool) (suffix old : List Cell) : State :=
  ⟨.scan,mounted ((record k v ++ suffix).map some),mounted (old.map some)⟩

def finish (k v : List Bool) (suffix old : List Cell) : State :=
  ⟨.done,mounted ((record k v ++ suffix).map some),mounted ((record k v ++ old).map some)⟩

def writeTime (k v : List Bool) := 2*k.length+2*v.length+5

/-- Immediately after the charged write, both source and cache heads are
at their first record cell. The next transition begins the physical readback. -/
def installed (k v : List Bool) (suffix old : List Cell) : State :=
  {finish k v suffix old with mode := .skipKey}

theorem insert_mounted (k v : List Bool) (suffix old : List Cell) :
    execute tick (writeTime k v) (start k v suffix old) = (installed k v suffix old,[]) := by
  have h : writeTime k v = (body k v).length+1+((body k v).length+2) := by
    simp [writeTime,body,bits]; omega
  rw [h]
  simp only [start,installed,finish,record_map,miss_write _ _ _ (body_no_stop k v)]

/-- Physical insertion and readback. The source head and source suffix are
preserved, and cache head is on the first new-record cell, with fresh sentinel
immediately to its left. No transition moves any old cache data cell. -/
theorem insert_and_read (k v : List Bool) (suffix old : List Cell) :
    execute tick (writeTime k v + hitTime k v) (start k v suffix old) =
      (finish k v suffix old,frame v) := by
  rw [execute_add,insert_mounted]
  simp only [installed,finish,record_map,read_run,List.nil_append]

def storeCost (encode : V → List Bool) (k : Nat) (v : V) :=
  writeTime (keyBits k) (encode v)

def readCost (encode : V → List Bool) (k : Nat) (v : V) :=
  hitTime (keyBits k) (encode v)

/-- Exact physical execution of the write plus readback part of an official
miss. Key absence and the correctly encoded builder result are boundary
inputs. The receipt still separately charges the preceding lookup and the
construction; neither occurs or is treated as free in this stage. -/
theorem request_miss_write_read (encode : V → List Bool) (cmp : Nat → Nat → Nat)
    (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V)) (sourceSuffix : List Cell)
    (absent : k ∉ s.map Prod.fst) :
    let r := request cmp (readCost encode) (storeCost encode) build k s
    let v := (build k).1
    r.value = v ∧ r.cache = (k,v)::s ∧ r.installed = [k] ∧
    r.cost.construction = (build k).2 ∧
    r.cost.accesses = (lookup cmp k s).2 + (storeCost encode k v + readCost encode k v) ∧
    execute tick (r.cost.accesses - (lookup cmp k s).2)
      (start (keyBits k) (encode v) sourceSuffix (pack encode s)) =
      (finish (keyBits k) (encode v) sourceSuffix (pack encode s),frame (encode v)) := by
  rw [show request cmp (readCost encode) (storeCost encode) build k s = _ from
      request_miss cmp (readCost encode) (storeCost encode) build k s absent]
  refine ⟨rfl,rfl,rfl,rfl,Nat.add_assoc _ _ _,?_⟩
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  exact insert_and_read _ _ _ _

end PrimeFieldSetupLedger.InsertTape
