import PrimeFieldFactorization.SetupFrontHitTape

namespace PrimeFieldSetupLedger.SearchTape
open PrimeFieldTapeLedger
open FrontHitTape (Frag Cell cells bits frame record pack keyBits)

inductive Phase where
  | cmp (equalSoFar : Bool) | value (hit : Bool) | backCache | backQuery | reject
  deriving DecidableEq

structure Head where
  left : List Cell
  right : List Cell
  deriving DecidableEq

structure State where
  phase : Phase
  query : Head
  cache : Head
  deriving DecidableEq

/-- The zipper move reads the new cell only on the next tick. -/
def incr (h : Head) : Head := match h.right with
  | c::cs => ⟨c::h.left,cs⟩
  | [] => h

def decr (h : Head) : Head := match h.left with
  | c::cs => ⟨cs,c::h.right⟩
  | [] => h

/-- Two read-only tapes and at most one framed output cell per transition.
Different-length keys are scanned to both separators without counters. -/
def tick (s : State) : State × List (Option Bool) :=
  let q := s.query
  let c := s.cache
  match s.phase with
  | .cmp e =>
    match q.right,c.right with
    | .data (.bit a) :: _, .data (.bit b) :: _ =>
      (⟨.cmp (e && decide (a = b)), incr q, incr c⟩,[])
    | .data .sep :: _, .data (.bit _) :: _ => (⟨.cmp false,q,incr c⟩,[])
    | .data (.bit _) :: _, .data .sep :: _ => (⟨.cmp false,incr q,c⟩,[])
    | .data .sep :: _, .data .sep :: _ => (⟨.value e,q,incr c⟩,[])
    | _,_ => ({ s with phase := .reject },[])
  | .value e =>
    match c.right with
    | .data (.bit b) :: _ => (⟨.value e,q,incr c⟩,if e then [some b] else [])
    | .data .stop :: _ =>
      if e then (⟨.backCache,q,decr c⟩,[none]) else (⟨.backQuery,q,incr c⟩,[])
    | _ => ({ s with phase := .reject },[])
  | .backCache =>
    match c.right with
    | .mark :: _ => (⟨.backQuery,q,incr c⟩,[])
    | .data _ :: _ => (⟨.backCache,q,decr c⟩,[])
    | [] => ({ s with phase := .reject },[])
  | .backQuery =>
    match q.right with
    | .mark :: _ => (⟨.cmp true,incr q,c⟩,[])
    | .data _ :: _ => (⟨.backQuery,decr q,c⟩,[])
    | [] => ({ s with phase := .reject },[])
  | .reject => (s,[])

private theorem next {s z : State} {u : List (Option Bool)} (h : tick s = (z,u)) (n : Nat) :
    execute tick (n+1) s = ((execute tick n z).1,u ++ (execute tick n z).2) := by
  rw [execute.eq_2,h]

private def mount (p : List Frag) (r : List Cell) : Head := ⟨cells p ++ [.mark], r⟩

private def query (p : List Frag) (x : List Bool) (tail : List Cell) : Head :=
  mount p (cells (bits x) ++ .data .sep :: tail)

private def key (p : List Frag) (y : List Bool) (tail : List Cell) : Head :=
  query p y tail

private def valueHead (p : List Frag) (v : List Bool) (tail : List Cell) : Head :=
  mount p (cells (bits v) ++ .data .stop :: tail)

private def back (p : List Frag) (r : List Cell) : Head :=
  match p with
  | [] => ⟨[],.mark :: r⟩
  | f::fs => mount fs (.data f :: r)

private theorem queryBack (p : List Frag) (t : List Cell) (c : Head) :
    execute tick (p.length+1) ⟨.backQuery,back p t,c⟩ =
      (⟨.cmp true,mount [] (cells p.reverse ++ t),c⟩,[]) := by
  induction p generalizing t with
  | nil => rfl
  | cons f fs ih =>
    have h : tick ⟨.backQuery,back (f::fs) t,c⟩ =
        (⟨.backQuery,back fs (.data f::t),c⟩,[]) := by cases fs <;> rfl
    rw [List.length_cons,next h,ih]
    simp [cells,List.append_assoc]

private theorem cacheBack (p : List Frag) (t : List Cell) (q : Head) :
    execute tick (p.length+1) ⟨.backCache,q,back p t⟩ =
      (⟨.backQuery,q,mount [] (cells p.reverse ++ t)⟩,[]) := by
  induction p generalizing t with
  | nil => rfl
  | cons f fs ih =>
    have h : tick ⟨.backCache,q,back (f::fs) t⟩ =
        (⟨.backCache,q,back fs (.data f::t)⟩,[]) := by cases fs <;> rfl
    rw [List.length_cons,next h,ih]
    simp [cells,List.append_assoc]

private theorem compareRun (x y : List Bool) (p l : List Frag) (qt ct : List Cell) (e : Bool) :
    execute tick ((max x.length y.length)+1) ⟨.cmp e,query p x qt,key l y ct⟩ =
      (⟨.value (e && decide (x = y)),query ((bits x).reverse ++ p) [] qt,
        mount (Frag.sep :: (bits y).reverse ++ l) ct⟩,[]) := by
  induction x generalizing y p l e with
  | nil =>
    induction y generalizing l e with
    | nil => cases e <;> rfl
    | cons b bs ih =>
      have h : tick ⟨.cmp e,query p [] qt,key l (b::bs) ct⟩ =
          (⟨.cmp false, query p [] qt,key (.bit b::l) bs ct⟩,[]) := rfl
      rw [List.length_cons, List.length_nil, Nat.zero_max, next h]
      rw [show bs.length+1 = max ([] : List Bool).length bs.length+1 by simp, ih]
      simp [bits,List.append_assoc]
  | cons a as ih =>
    cases y with
    | nil =>
      have h : tick ⟨.cmp e,query p (a::as) qt,key l [] ct⟩ =
          (⟨.cmp false, query (.bit a::p) as qt,key l [] ct⟩,[]) := rfl
      rw [List.length_cons, List.length_nil, Nat.max_zero, next h]
      rw [show as.length+1 = max as.length ([] : List Bool).length+1 by simp, ih]
      simp [bits,List.append_assoc]
    | cons b bs =>
      have h : tick ⟨.cmp e,query p (a::as) qt,key l (b::bs) ct⟩ =
          (⟨.cmp (e && decide (a=b)), query (.bit a::p) as qt,
            key (.bit b::l) bs ct⟩,[]) := rfl
      rw [List.length_cons,List.length_cons,Nat.succ_max_succ,next h,ih]
      simp [bits,List.append_assoc,Bool.and_assoc]

private def afterValue (e : Bool) (q : Head) (p : List Frag) (tail : List Cell) : State :=
  if e then ⟨.backCache,q,back p (.data .stop::tail)⟩
  else ⟨.backQuery,q,mount (.stop::p) tail⟩

private theorem valueRun (v : List Bool) (p : List Frag) (t : List Cell) (q : Head) (e : Bool) :
    execute tick (v.length+1) ⟨.value e,q,valueHead p v t⟩ =
      (afterValue e q ((bits v).reverse ++ p) t,if e then frame v else []) := by
  induction v generalizing p with
  | nil => cases e <;> cases p <;> rfl
  | cons b bs ih =>
    have h : tick ⟨.value e,q,valueHead p (b::bs) t⟩ =
        (⟨.value e,q,valueHead (.bit b::p) bs t⟩,if e then [some b] else []) := rfl
    rw [List.length_cons,next h,ih]
    cases e <;> simp [bits, frame,List.append_assoc]

/-- Initial ready state; the key's trailing separator is read and charged
by the comparator, and the query is rewound to the same head position. -/
def ready (x : List Bool) (qt c : List Cell) : State :=
  ⟨.cmp true,query [] x qt,mount [] c⟩

private def readyPrefix (x : List Bool) (qt : List Cell) (p : List Frag) (c : List Cell) : State :=
  ⟨.cmp true,query [] x qt,mount p c⟩

private def frags (y v : List Bool) := bits y ++ .sep :: (bits v ++ [.stop])

private theorem record_cells (y v : List Bool) : record y v = cells (frags y v) := by
  simp [record,cells,frags]

private theorem query_back (x : List Bool) (qt : List Cell) (c : Head) :
    execute tick (x.length+2) ⟨.backQuery,query ((bits x).reverse) [] qt,c⟩ =
      (⟨.cmp true,query [] x qt,c⟩,[]) := by
  have h := queryBack (Frag.sep :: (bits x).reverse) qt c
  simpa [query,cells,bits,List.append_assoc,back] using h

/-- Cost of one unsuccessful record in the forward pass only. -/
def passTime (x y v : List Bool) :=
  ((max x.length y.length+1)+(v.length+1))+(x.length+2)

/-- One actual failed key comparison, skip, and query rewind. Cache cursor is
now at the next record, with its full left history preserved. -/
private theorem passRun (x y v : List Bool) (qt ct : List Cell) (p : List Frag) (ne : x ≠ y) :
    execute tick (passTime x y v) (readyPrefix x qt p (record y v ++ ct)) =
      (readyPrefix x qt ((frags y v).reverse ++ p) ct,[]) := by
  have hstart : readyPrefix x qt p (record y v ++ ct) =
      ⟨.cmp true,query [] x qt,key p y (cells (bits v) ++ .data .stop :: ct)⟩ := by
    simp [readyPrefix,record,key,query,List.append_assoc]
  rw [hstart,passTime,execute_add,execute_add,compareRun]
  simp only [ne, decide_false, Bool.and_false, List.nil_append, List.append_nil]
  change ((execute tick (x.length+2)
    (execute tick (v.length+1)
      ⟨.value false,query ((bits x).reverse) [] qt,valueHead (.sep :: (bits y).reverse ++ p) v ct⟩).1).1,
    (execute tick (v.length+1)
      ⟨.value false,query ((bits x).reverse) [] qt,valueHead (.sep :: (bits y).reverse ++ p) v ct⟩).2 ++
    (execute tick (x.length+2)
      (execute tick (v.length+1)
        ⟨.value false,query ((bits x).reverse) [] qt,valueHead (.sep :: (bits y).reverse ++ p) v ct⟩).1).2) = _
  rw [valueRun]
  simp only [afterValue, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [query_back]
  simp [readyPrefix,frags,List.append_assoc]

private def terminalTime (x v : List Bool) (p : List Frag) :=
  ((x.length+1)+(v.length+1))+
    ((((bits v).reverse ++ .sep :: (bits x).reverse ++ p).length+1)+(x.length+2))

/-- The successful read returns to the original mount even after skipped
records, paying for every backward move over the preserved history. -/
private theorem readRun (x v : List Bool) (qt ct : List Cell) (p : List Frag) :
    execute tick (terminalTime x v p) (readyPrefix x qt p (record x v ++ ct)) =
      (ready x qt (cells p.reverse ++ record x v ++ ct), frame v) := by
  have hstart : readyPrefix x qt p (record x v ++ ct) =
      ⟨.cmp true,query [] x qt,key p x (cells (bits v) ++ .data .stop :: ct)⟩ := by
    simp [readyPrefix,record,key,query,List.append_assoc]
  have hcmp := compareRun x x [] p qt (cells (bits v) ++ .data .stop :: ct) true
  rw [Nat.max_self] at hcmp
  rw [hstart,terminalTime,execute_add,execute_add,hcmp]
  simp only [decide_true, Bool.and_self, List.nil_append, List.append_nil]
  let q := query ((bits x).reverse) [] qt
  let z := (bits v).reverse ++ .sep :: (bits x).reverse ++ p
  let vstart : State := ⟨.value true,q,valueHead (.sep :: (bits x).reverse ++ p) v ct⟩
  have hv : execute tick (v.length+1) vstart =
      (⟨.backCache,q,back z (.data .stop::ct)⟩,frame v) := by
    simpa [vstart,z,afterValue] using valueRun v (.sep :: (bits x).reverse ++ p) ct q true
  change ((execute tick ((z.length+1)+(x.length+2)) (execute tick (v.length+1) vstart).1).1,
    (execute tick (v.length+1) vstart).2 ++
      (execute tick ((z.length+1)+(x.length+2)) (execute tick (v.length+1) vstart).1).2) = _
  rw [hv,execute_add]
  simp only [cacheBack,List.nil_append]
  change ((execute tick (x.length+2) ⟨.backQuery,query ((bits x).reverse) [] qt,
      mount [] (cells z.reverse ++ .data .stop :: ct)⟩).1,
    frame v ++ (execute tick (x.length+2) ⟨.backQuery,query ((bits x).reverse) [] qt,
      mount [] (cells z.reverse ++ .data .stop :: ct)⟩).2) = _
  rw [query_back]
  simp [z,ready,record,cells,List.append_assoc]

private theorem keyBits_inj {a b : Nat} (h : keyBits a = keyBits b) : a = b := by
  have hw : a.log2 + 1 = b.log2 + 1 := by
    simpa [keyBits] using congrArg List.length h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < a.log2 + 1
  · have hiA : i < (keyBits a).length := by simpa [keyBits] using hi
    have hiB : i < (keyBits b).length := by simpa [keyBits, ← hw] using hi
    have heq := congrArg (fun l : List Bool => l[i]?) h
    have heq' : (keyBits a)[i]? = (keyBits b)[i]? := heq
    rw [getElem?_pos (keyBits a) i hiA, getElem?_pos (keyBits b) i hiB] at heq'
    simpa [keyBits] using Option.some.inj heq'
  · have ha : a < 2 ^ i := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
    have hb : b < 2 ^ i := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (hw ▸ Nat.le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow hb]

/-- Comparison tariff derived from actual compare, skip, and rewind
transitions. On mismatches the full skipped record is crossed again when
the cache head returns to its original mount. Values need not have equal
widths; an authenticated length ledger supplies each skipped key's width. -/
def cmpCost (width : Nat → Nat) (k j : Nat) : Nat :=
  let K := (keyBits k).length
  let J := (keyBits j).length
  if k = j then 3*K+4 else max K J + K + J + 2*width j+6

/-- Only the matching payload is emitted; its delimiter and return path
are charged here. -/
def readCost (encode : V → List Bool) (_k : Nat) (v : V) := 2*(encode v).length+2

private theorem lookup_copy (encode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (v : V) (qt : List Cell) (p : List Frag)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (found : (lookup (cmpCost width) k s).1 = some v) :
    execute tick ((lookup (cmpCost width) k s).2 + readCost encode k v + p.length)
      (readyPrefix (keyBits k) qt p (pack encode s)) =
      (ready (keyBits k) qt (cells p.reverse ++ pack encode s), frame (encode v)) := by
  induction s generalizing p with
  | nil => simp [lookup] at found
  | cons a xs ih =>
    rcases a with ⟨j,w⟩
    by_cases e : k = j
    · subst j
      have hv : w = v := by simpa [lookup] using found
      subst w
      simp only [lookup,ite_true,pack]
      have ht : cmpCost width k k + readCost encode k v + p.length =
          terminalTime (keyBits k) (encode v) p := by
        simp [cmpCost,readCost,terminalTime,bits]; omega
      rw [ht,readRun]
      simp [List.append_assoc]
    · have hkw : width j = (encode w).length := width_ok (j,w) (by simp)
      have hd : keyBits k ≠ keyBits j := fun h => e (keyBits_inj h)
      have hnext : (lookup (cmpCost width) k xs).1 = some v := by
        simpa [lookup,e] using found
      have hpre : ∀ a ∈ xs, width a.1 = (encode a.2).length := by
        intro a ha
        exact width_ok a (List.mem_cons_of_mem _ ha)
      let f := frags (keyBits j) (encode w)
      have ht : cmpCost width k j
          = passTime (keyBits k) (keyBits j) (encode w) + f.length := by
        simp [cmpCost,e,passTime,f,frags,bits,hkw]; omega
      have ht' : cmpCost width k j + (lookup (cmpCost width) k xs).2 +
          readCost encode k v + p.length =
        passTime (keyBits k) (keyBits j) (encode w) +
          ((lookup (cmpCost width) k xs).2 + readCost encode k v +
            (f.reverse ++ p).length) := by
        simp only [List.length_append,List.length_reverse]
        omega
      simp only [lookup,e,↓reduceIte,pack]
      rw [ht',execute_add,passRun _ _ _ _ _ p hd]
      have hx := ih (f.reverse ++ p) hpre hnext
      change ((execute tick _ (readyPrefix (keyBits k) qt (f.reverse ++ p) (pack encode xs))).1,
        [] ++ (execute tick _ (readyPrefix (keyBits k) qt (f.reverse ++ p) (pack encode xs))).2) = _
      rw [hx]
      simp [f,record_cells,cells,List.append_assoc]

/-- For any official successful request, the physical two-head machine
really searches from the front, skips every earlier nonmatching record,
emits the exact framed value, and restores both heads, charging exactly
the access cost shown in the official receipt under these tariffs.
The cache/query input must already be mounted in the specified encoding;
only lookup and physical readback, not installation, are verified here. -/
theorem request_hit_exec (encode : V → List Bool) (width : Nat → Nat)
    (store : Nat → V → Nat) (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V))
    (v : V) (qt : List Cell) (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (found : (lookup (cmpCost width) k s).1 = some v) :
    let r := request (cmpCost width) (readCost encode) store build k s
    r.value = v ∧ r.cache = s ∧ r.installed = [] ∧ r.cost.construction = 0 ∧
    execute tick r.cost.accesses (ready (keyBits k) qt (pack encode s)) =
      (ready (keyBits k) qt (pack encode s),frame (encode v)) := by
  rw [show request (cmpCost width) (readCost encode) store build k s = _ from
      request_hit (cmpCost width) (readCost encode) store build k s found]
  exact ⟨rfl,rfl,rfl,rfl, by
    simpa [ready,readyPrefix,cells] using lookup_copy encode width k s v qt [] width_ok found⟩

end PrimeFieldSetupLedger.SearchTape
