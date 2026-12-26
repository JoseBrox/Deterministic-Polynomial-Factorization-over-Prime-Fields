import PrimeFieldFactorization.SetupInsertTape

namespace PrimeFieldSetupLedger.SearchTape
open PrimeFieldTapeLedger
open FrontHitTape (Frag Cell cells bits frame record pack keyBits)

inductive Phase where
  | cmp (equalSoFar : Bool) | value (hit : Bool) | backCache | backQuery
  | missBack | missReady | reject
  deriving DecidableEq

abbrev Head := InsertTape.Tape

structure State where
  phase : Phase
  query : Head
  cache : Head
  deriving DecidableEq

/-- The zipper move reads the new cell only on the next tick. -/
def incr (h : Head) : Head := h.goR

def decr (h : Head) : Head := h.goL

/-- Two read-only tapes and at most one framed output cell per transition.
Different-length keys are scanned to both separators without counters. -/
def tick (s : State) : State × List (Option Bool) :=
  let q := s.query
  let c := s.cache
  match s.phase with
  | .cmp e =>
    match c.cur with
    | none => (⟨.missBack,q,decr c⟩,[])
    | some c0 =>
      match q.cur,c0 with
      | some (.data (.bit a)), .data (.bit b) =>
        (⟨.cmp (e && decide (a = b)), incr q, incr c⟩,[])
      | some (.data .sep), .data (.bit _) => (⟨.cmp false,q,incr c⟩,[])
      | some (.data (.bit _)), .data .sep => (⟨.cmp false,incr q,c⟩,[])
      | some (.data .sep), .data .sep => (⟨.value e,q,incr c⟩,[])
      | _,_ => ({ s with phase := .reject },[])
  | .value e =>
    match c.cur with
    | some (.data (.bit b)) => (⟨.value e,q,incr c⟩,if e then [some b] else [])
    | some (.data .stop) =>
      if e then (⟨.backCache,q,decr c⟩,[none]) else (⟨.backQuery,q,incr c⟩,[])
    | _ => ({ s with phase := .reject },[])
  | .backCache =>
    match c.cur with
    | some .mark => (⟨.backQuery,q,incr c⟩,[])
    | some (.data _) => (⟨.backCache,q,decr c⟩,[])
    | _ => ({ s with phase := .reject },[])
  | .backQuery =>
    match q.cur with
    | some .mark => (⟨.cmp true,incr q,c⟩,[])
    | some (.data _) => (⟨.backQuery,decr q,c⟩,[])
    | _ => ({ s with phase := .reject },[])
  | .missBack =>
    match c.cur with
    | some .mark => (⟨.missReady,q,incr c⟩,[])
    | some (.data _) => (⟨.missBack,q,decr c⟩,[])
    | _ => ({ s with phase := .reject },[])
  | .missReady | .reject => (s,[])

private theorem next {s z : State} {u : List (Option Bool)} (h : tick s = (z,u)) (n : Nat) :
    execute tick (n+1) s = ((execute tick n z).1,u ++ (execute tick n z).2) := by
  rw [execute.eq_2,h]

private def mount (p : List Frag) (r : List Cell) : Head := ⟨(cells p).map some ++ [some .mark], r.map some⟩

private def query (p : List Frag) (x : List Bool) (tail : List Cell) : Head :=
  mount p (cells (bits x) ++ .data .sep :: tail)

private def key (p : List Frag) (y : List Bool) (tail : List Cell) : Head :=
  query p y tail

private def valueHead (p : List Frag) (v : List Bool) (tail : List Cell) : Head :=
  mount p (cells (bits v) ++ .data .stop :: tail)

private def back (p : List Frag) (r : List Cell) : Head :=
  match p with
  | [] => ⟨[],some .mark :: r.map some⟩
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

private theorem value_prefix (v : List Bool) (p : List Frag) (t : List Cell) (q : Head)
    (e : Bool) :
    execute tick v.length ⟨.value e,q,valueHead p v t⟩ =
      (⟨.value e,q,mount ((bits v).reverse ++ p) (.data .stop :: t)⟩,
        if e then v.map some else []) := by
  induction v generalizing p with
  | nil => cases e <;> rfl
  | cons b bs ih =>
    have h : tick ⟨.value e,q,valueHead p (b::bs) t⟩ =
        (⟨.value e,q,valueHead (.bit b::p) bs t⟩,if e then [some b] else []) := rfl
    rw [List.length_cons,next h,ih]
    cases e <;> simp [bits,List.append_assoc]

private theorem valueRun (v : List Bool) (p : List Frag) (t : List Cell) (q : Head) (e : Bool) :
    execute tick (v.length+1) ⟨.value e,q,valueHead p v t⟩ =
      (afterValue e q ((bits v).reverse ++ p) t,if e then frame v else []) := by
  have E : tick ⟨.value e,q,mount ((bits v).reverse ++ p) (.data .stop :: t)⟩ =
      (afterValue e q ((bits v).reverse ++ p) t, if e then [none] else []) := by
    cases e <;> cases h : (bits v).reverse ++ p <;> rfl
  rw [execute_add,value_prefix]
  change ((execute tick 1 ⟨.value e,q,mount ((bits v).reverse ++ p) (.data .stop :: t)⟩).1,
    (if e then v.map some else []) ++
      (execute tick 1 ⟨.value e,q,mount ((bits v).reverse ++ p) (.data .stop :: t)⟩).2) = _
  simp only [execute.eq_2,E,execute.eq_1,List.append_nil]
  cases e <;> rfl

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

/-- Split the existing hit trace at its only delimiter; the return portion first reaches
the comparison phase with both original heads restored. -/
def HitTrace (source ready : State) (v : List Bool) (cost : Nat) : Prop :=
  ∃ (before after : State) (pre backTime : Nat), cost = pre+1+backTime ∧ 0 < backTime ∧
    execute tick pre source = (before,v.map some) ∧ tick before = (after,[none]) ∧
    execute tick backTime after = (ready,[]) ∧ ready.phase = .cmp true ∧
    ∀ i < backTime, (execute tick i after).1.phase ≠ .cmp true

private def backState (cache : Bool) (p : List Frag) (r : List Cell) (other : Head) : State :=
  if cache then ⟨.backCache,other,back p r⟩ else ⟨.backQuery,back p r,other⟩

private theorem back_stays (cache : Bool) (p : List Frag) (r : List Cell)
    (other : Head) (i : Nat) (hi : i ≤ p.length) :
    (execute tick i (backState cache p r other)).1.phase =
      (if cache then .backCache else .backQuery) := by
  induction p generalizing r i with
  | nil =>
    have h : i = 0 := by simpa using hi
    subst i
    cases cache <;> rfl
  | cons f fs ih =>
    cases i with
    | zero => cases cache <;> rfl
    | succ i =>
      have T : tick (backState cache (f::fs) r other) =
          (backState cache fs (.data f::r) other,[]) := by
        cases cache <;> cases fs <;> rfl
      rw [execute.eq_2,T]
      exact ih (.data f::r) i (by simp only [List.length_cons] at hi; omega)

private theorem read_split (x v : List Bool) (qt ct : List Cell) (p : List Frag) :
    HitTrace (readyPrefix x qt p (record x v ++ ct))
      (ready x qt (cells p.reverse ++ record x v ++ ct)) v (terminalTime x v p) := by
  let qp := Frag.sep :: (bits x).reverse
  let q := query ((bits x).reverse) [] qt
  have hq : q = back qp qt := rfl
  let cp := (bits v).reverse ++ .sep :: (bits x).reverse ++ p
  let c := mount [] (cells cp.reverse ++ .data .stop :: ct)
  let before : State := ⟨.value true,q,mount cp (.data .stop :: ct)⟩
  let after := backState true cp (.data .stop :: ct) q
  refine ⟨before,after,x.length+1+v.length,(cp.length+1)+(qp.length+1),?_,by omega,?_,?_,?_,rfl,?_⟩
  · simp [terminalTime,qp,cp,bits]
    omega
  · have hstart : readyPrefix x qt p (record x v ++ ct) =
        ⟨.cmp true,query [] x qt,key p x (cells (bits v) ++ .data .stop :: ct)⟩ := by
      simp [readyPrefix,record,key,query,List.append_assoc]
    have hcmp := compareRun x x [] p qt (cells (bits v) ++ .data .stop :: ct) true
    rw [Nat.max_self] at hcmp
    rw [hstart,execute_add,hcmp]
    simp only [List.append_nil,decide_true,Bool.and_self,List.nil_append]
    change execute tick v.length ⟨.value true,q,valueHead (.sep :: (bits x).reverse ++ p) v ct⟩ = _
    simp [value_prefix,before,cp]
  · change tick ⟨.value true,q,mount cp (.data .stop :: ct)⟩ =
      (⟨.backCache,q,back cp (.data .stop :: ct)⟩,[none])
    cases cp <;> rfl
  · rw [execute_add]
    change ((execute tick _ (execute tick _ ⟨.backCache,q,back cp (.data .stop :: ct)⟩).1).1,
      (execute tick _ ⟨.backCache,q,back cp (.data .stop :: ct)⟩).2 ++
      (execute tick _ (execute tick _ ⟨.backCache,q,back cp (.data .stop :: ct)⟩).1).2) = _
    rw [cacheBack]
    change execute tick (qp.length+1) ⟨.backQuery,q,c⟩ = _
    rw [hq,queryBack]
    simp [c,cp,qp,ready,record,query,cells,List.append_assoc]
  · intro i hi
    by_cases h : i ≤ cp.length
    · have R := back_stays true cp (.data .stop :: ct) q i h
      rw [show (if true then Phase.backCache else .backQuery) = .backCache from rfl] at R
      change (execute tick i after).1.phase = .backCache at R
      rw [R]
      decide
    · have him : cp.length+1 ≤ i := by omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le him
      have hcap : j ≤ qp.length := by omega
      rw [hj,execute_add]
      change (execute tick j (execute tick (cp.length+1)
        ⟨.backCache,q,back cp (.data .stop :: ct)⟩).1).1.phase ≠ _
      rw [cacheBack]
      change (execute tick j ⟨.backQuery,q,c⟩).1.phase ≠ _
      rw [hq]
      have R := back_stays false qp qt c j hcap
      change (execute tick j ⟨.backQuery,back qp qt,c⟩).1.phase = .backQuery at R
      rw [R]
      decide

theorem HitTrace.exec {source ready : State} {v : List Bool} {cost : Nat}
    (h : HitTrace source ready v cost) :
    execute tick cost source = (ready,frame v) := by
  obtain ⟨a,b,pre,bk,rfl,_,P,D,R,_,_⟩ := h
  rw [Nat.add_assoc,execute_add,P]
  change ((execute tick (1+bk) a).1, v.map some ++ (execute tick (1+bk) a).2) = _
  rw [show 1+bk=bk+1 by omega,execute.eq_2,D]
  change ((execute tick bk b).1,v.map some ++ ([none] ++ (execute tick bk b).2)) = _
  rw [R]
  simp [frame]

private theorem HitTrace.prepend {source middle ready : State} {v : List Bool}
    {headTime time : Nat} (P : execute tick headTime source = (middle,[]))
    (h : HitTrace middle ready v time) :
    HitTrace source ready v (headTime+time) := by
  obtain ⟨a,b,pre,bk,rfl,hbk,H,Q,R,rf,S⟩ := h
  refine ⟨a,b,headTime+pre,bk,by omega,hbk,?_,Q,R,rf,S⟩
  rw [execute_add,P]
  simp [H]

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

private theorem lookup_trace (encode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (v : V) (qt : List Cell) (p : List Frag)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (found : (lookup (cmpCost width) k s).1 = some v) :
    HitTrace (readyPrefix (keyBits k) qt p (pack encode s))
      (ready (keyBits k) qt (cells p.reverse ++ pack encode s)) (encode v)
      ((lookup (cmpCost width) k s).2 + readCost encode k v + p.length) := by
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
      rw [ht]
      simpa [List.append_assoc] using read_split (keyBits k) (encode v) qt (pack encode xs) p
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
      rw [ht']
      have hx := (ih (f.reverse ++ p) hpre hnext).prepend
        (passRun (keyBits k) (keyBits j) (encode w) qt (pack encode xs) p hd)
      simpa [f,record_cells,cells,List.append_assoc] using hx

theorem request_hit_trace (encode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (v : V) (qt : List Cell)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (found : (lookup (cmpCost width) k s).1 = some v) :
    let m := ready (keyBits k) qt (pack encode s)
    HitTrace m m (encode v) ((lookup (cmpCost width) k s).2 + readCost encode k v) := by
  simpa [ready,readyPrefix,cells] using lookup_trace encode width k s v qt [] width_ok found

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
  exact ⟨rfl,rfl,rfl,rfl,(request_hit_trace encode width k s v qt width_ok found).exec⟩

/-- A miss stops with the query ready, but with cache head *on* the
original sentinel. The move to its right is a separate handoff tick. -/
def missSentinel (x : List Bool) (qt c : List Cell) : State :=
  ⟨.missBack,query [] x qt,back [] c⟩

private theorem missBackRun (p : List Frag) (t : List Cell) (q : Head) :
    execute tick p.length ⟨.missBack,q,back p t⟩ =
      (⟨.missBack,q,back [] (cells p.reverse ++ t)⟩,[]) := by
  induction p generalizing t with
  | nil => rfl
  | cons f fs ih =>
    have H : tick ⟨.missBack,q,back (f::fs) t⟩ =
        (⟨.missBack,q,back fs (.data f :: t)⟩,[]) := by cases fs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [cells,List.append_assoc]

private theorem lookup_miss_prefix (encode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (qt : List Cell) (p : List Frag)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (absent : k ∉ s.map Prod.fst) :
    execute tick ((lookup (cmpCost width) k s).2 + p.length)
      (readyPrefix (keyBits k) qt p (pack encode s)) =
      (missSentinel (keyBits k) qt (cells p.reverse ++ pack encode s),[]) := by
  induction s generalizing p with
  | nil =>
    have H : tick (readyPrefix (keyBits k) qt p []) =
        (⟨.missBack,query [] (keyBits k) qt,back p []⟩,[]) := by cases p <;> rfl
    simp only [lookup,pack,List.append_nil]
    rw [Nat.add_comm,next H,missBackRun]
    simp [missSentinel]
  | cons a xs ih =>
    rcases a with ⟨j,w⟩
    have ne : k ≠ j ∧ k ∉ xs.map Prod.fst := by simpa using absent
    have hkw : width j = (encode w).length := width_ok (j,w) (by simp)
    have hd : keyBits k ≠ keyBits j := fun h => ne.1 (keyBits_inj h)
    have hpre : ∀ a ∈ xs, width a.1 = (encode a.2).length :=
      fun a ha => width_ok a (List.mem_cons_of_mem _ ha)
    let f := frags (keyBits j) (encode w)
    have ht : cmpCost width k j =
        passTime (keyBits k) (keyBits j) (encode w) + f.length := by
      simp [cmpCost,ne.1,passTime,f,frags,bits,hkw]; omega
    have ht' : cmpCost width k j + (lookup (cmpCost width) k xs).2 + p.length =
        passTime (keyBits k) (keyBits j) (encode w) +
        ((lookup (cmpCost width) k xs).2+(f.reverse ++ p).length) := by
      simp only [List.length_append,List.length_reverse]
      omega
    simp only [lookup,ne.1,↓reduceIte,pack]
    rw [ht',execute_add,passRun _ _ _ _ _ p hd]
    have hx := ih (f.reverse ++ p) hpre ne.2
    change ((execute tick _ (readyPrefix (keyBits k) qt (f.reverse ++ p) (pack encode xs))).1,
      [] ++ (execute tick _ (readyPrefix (keyBits k) qt (f.reverse ++ p) (pack encode xs))).2) = _
    rw [hx]
    simp [f,record_cells,cells,List.append_assoc]

/-- Every mismatching record is crossed twice. The single remaining tick
detects the blank at the end and changes direction. No separate abstract
lookup or free original-head restoration appears in this exact count. -/
theorem lookup_miss_exec (encode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (qt : List Cell)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (absent : k ∉ s.map Prod.fst) :
    execute tick (lookup (cmpCost width) k s).2
      (ready (keyBits k) qt (pack encode s)) =
      (missSentinel (keyBits k) qt (pack encode s),[]) := by
  simpa [ready,readyPrefix,cells] using lookup_miss_prefix encode width k s qt [] width_ok absent

/-- Finite stage tag over the same physical query, source and cache heads.
The source is idle during lookup; the query is idle during insertion. -/
inductive Workflow where
  | searching (s : State) (source : Head)
  | inserting (s : InsertTape.State) (query : Head)
  deriving DecidableEq

/-- The transition recognizing the original cache sentinel simultaneously moves
that head right and switches control to insertion. No list conversion or
second cache initialization occurs in this handoff. -/
def workflowTick : Workflow → Workflow × List (Option Bool)
  | .searching s source =>
    let r := tick s
    if r.1.phase = .missReady then (.inserting ⟨.scan,source,r.1.cache⟩ r.1.query,r.2)
    else (.searching r.1 source,r.2)
  | .inserting s q =>
    let r := InsertTape.tick s
    (.inserting r.1 q,r.2)

private theorem ready_stutters {s : State} (h : s.phase = .missReady) (t : Nat) :
    execute tick t s = (s,[]) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [execute,tick,h,ih]

private theorem lift_search {s z : State} {out : List (Option Bool)} {t : Nat}
    (source : Head) (H : execute tick t s = (z,out)) (hn : z.phase ≠ .missReady) :
    execute workflowTick t (.searching s source) = (.searching z source,out) := by
  induction t generalizing s z out with
  | zero =>
    change (s, []) = (z,out) at H
    cases H
    rfl
  | succ n ih =>
    cases ha : tick s with
    | mk a u =>
      rw [execute.eq_2,ha] at H
      cases hb : execute tick n a with
      | mk b v =>
        change ((execute tick n a).1,u ++ (execute tick n a).2) = _ at H
        rw [hb] at H
        change (b,u ++ v) = (z,out) at H
        have ⟨hz,ho⟩ := Prod.mk.inj H
        have hno : a.phase ≠ .missReady := by
          intro h
          rw [ready_stutters h n] at hb
          have hab : a = b := (Prod.mk.inj hb).1
          apply hn
          rwa [← hz,← hab]
        have h1 : workflowTick (.searching s source) = (.searching a source,u) := by
          simp [workflowTick,ha,hno]
        have hbno : b.phase ≠ .missReady := hz ▸ hn
        have h2 := ih hb hbno
        rw [execute.eq_2,h1]
        change ((execute workflowTick n (.searching a source)).1,
          u ++ (execute workflowTick n (.searching a source)).2) = _
        rw [h2,hz,ho]

private theorem lift_insert (s : InsertTape.State) (q : Head) (t : Nat) :
    execute workflowTick t (.inserting s q) =
      let r := execute InsertTape.tick t s
      (.inserting r.1 q,r.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : InsertTape.tick s with
    | mk a u =>
      have h1 : workflowTick (.inserting s q) = (.inserting a q,u) := by
        simp [workflowTick,h]
      rw [execute.eq_2,execute.eq_2,h1,h]
      change ((execute workflowTick n (.inserting a q)).1,
        u ++ (execute workflowTick n (.inserting a q)).2) = _
      rw [ih]

def workflowStart (k v : List Bool) (qt sourceSuffix old : List Cell) : Workflow :=
  .searching (ready k qt old) (InsertTape.start k v sourceSuffix old).source

def workflowStop (k v : List Bool) (qt sourceSuffix old : List Cell) : Workflow :=
  .inserting (InsertTape.finish k v sourceSuffix old) (ready k qt old).query

/-- A physically continuous miss, insertion, and readback. The exact
transition count is the official access tariff plus one explicit handoff
tick. Construction and external encoding of the authentic mounted source
record are separate; they are not executed or credited here. -/
theorem request_miss_exec (encode : V → List Bool) (width : Nat → Nat)
    (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V)) (qt sourceSuffix : List Cell)
    (width_ok : ∀ a ∈ s, width a.1 = (encode a.2).length)
    (absent : k ∉ s.map Prod.fst) :
    let r := request (cmpCost width) (InsertTape.readCost encode) (InsertTape.storeCost encode) build k s
    let v := (build k).1
    r.value = v ∧ r.cache = (k,v)::s ∧ r.installed = [k] ∧
    r.cost.construction = (build k).2 ∧
    execute workflowTick (r.cost.accesses+1)
      (workflowStart (keyBits k) (encode v) qt sourceSuffix (pack encode s)) =
      (workflowStop (keyBits k) (encode v) qt sourceSuffix (pack encode s),frame (encode v)) := by
  rw [show request (cmpCost width) (InsertTape.readCost encode)
      (InsertTape.storeCost encode) build k s = _ from
      request_miss (cmpCost width) (InsertTape.readCost encode) (InsertTape.storeCost encode) build k s absent]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  let x := keyBits k
  let v := encode (build k).1
  let old := pack encode s
  let is := InsertTape.start x v sourceSuffix old
  let q := (ready x qt old).query
  let l := (lookup (cmpCost width) k s).2
  let t := InsertTape.writeTime x v + FrontHitTape.hitTime x v
  change execute workflowTick (((l + InsertTape.writeTime x v) + FrontHitTape.hitTime x v)+1)
    (.searching (ready x qt old) is.source) =
    (.inserting (InsertTape.finish x v sourceSuffix old) q,frame v)
  have ht : ((l + InsertTape.writeTime x v) + FrontHitTape.hitTime x v)+1 = l + (1+t) := by
    dsimp [t]; omega
  have hs : execute workflowTick l (.searching (ready x qt old) is.source) =
      (.searching (missSentinel x qt old) is.source,[]) :=
    lift_search is.source (lookup_miss_exec encode width k s qt width_ok absent) (by simp [missSentinel])
  have hw : execute workflowTick 1 (.searching (missSentinel x qt old) is.source) =
      (.inserting is q,[]) := rfl
  have hi : execute workflowTick t (.inserting is q) =
      (.inserting (InsertTape.finish x v sourceSuffix old) q,frame v) := by
    rw [lift_insert,InsertTape.insert_and_read]
  rw [ht,execute_add,hs]
  change ((execute workflowTick (1+t) (.searching (missSentinel x qt old) is.source)).1,
    [] ++ (execute workflowTick (1+t) (.searching (missSentinel x qt old) is.source)).2) = _
  rw [execute_add,hw]
  simp [hi]

end PrimeFieldSetupLedger.SearchTape
