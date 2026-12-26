import PrimeFieldFactorization.SetupSearchTape
import PrimeFieldFactorization.ConductorIndexJoin

namespace PrimeFieldSetupLedger.ConductorCaller
open PrimeFieldTapeLedger
open FrontHitTape (Frag Cell cells bits frame record pack keyBits hitTime)
open InsertTape (Tape)
open ConductorFlagTape (In Record encode)
open ConductorIndexJoin (Controller control)

inductive Out where
  | flag (b : Bool)
  | payload (b : Option Bool)
  deriving DecidableEq

/-- All modes use the same mounted cache tape. Unused cursors are dead
from that stage onward; forgetting a cursor does not erase its tape. -/
inductive State where
  | find (s : SearchTape.State) (atoms : List In)
  | produce (s : Controller) (query cache : Tape)
  | key (query : Tape) (payload : List UnaryIndexTape.Cell) (source cache : Tape)
  | digits (unread : List UnaryIndexTape.Cell) (source cache : Tape)
  | rewind (source cache : Tape)
  | insert (s : InsertTape.State)
  | bad (cache : Tape)

private def atHit : Controller → Bool
  | .count c => decide (c.mode = .hit)
  | _ => false

def blank : Tape := ⟨[],[]⟩

/-- Consume the actual conductor work-tape cells, not a decoded integer or
a fabricated framed source. The hit transition initializes one marker,
the writer copies one key/value cell at a time, and the same write tape
is physically rewound and passed directly to insertion. -/
def tick : State → State × List Out
  | .find s atoms =>
    let z := SearchTape.tick s
    if z.1.phase = .missReady then (.produce (.boot atoms) z.1.query z.1.cache, z.2.map .payload)
    else (.find z.1 atoms,z.2.map .payload)
  | .produce s q c =>
    match s with
    | .count h =>
      if h.mode = .hit then (.key q h.right (blank.writeR .mark) c,[])
      else let z := control s; (.produce z.1 q c,z.2.map .flag)
    | _ => let z := control s; (.produce z.1 q c,z.2.map .flag)
  | .key q v src c =>
    match q.cur with
    | some (.data (.bit b)) => (.key q.goR v (src.writeR (.data (.bit b))) c,[])
    | some (.data .sep) => (.digits v (src.writeR (.data .sep)) c,[])
    | _ => (.bad c,[])
  | .digits v src c =>
    match v with
    | .bit b :: vs => (.digits vs (src.writeR (.data (.bit b))) c,[])
    | [] => (.rewind (src.writeL (.data .stop)) c,[])
    | _ => (.bad c,[])
  | .rewind src c =>
    match src.cur with
    | some (.data _) => (.rewind src.goL c,[])
    | some .mark => (.insert ⟨.scan,src.goR,c⟩,[])
    | _ => (.bad c,[])
  | .insert s =>
    let z := InsertTape.tick s
    (.insert z.1,z.2.map .payload)
  | .bad c => (.bad c,[])

private theorem next {s z : State} {u : List Out} (h : tick s = (z,u)) (n : Nat) :
    execute tick (n+1) s = ((execute tick n z).1,u ++ (execute tick n z).2) := by
  rw [execute.eq_2,h]

private def cell (f : Frag) : Option Cell := some (.data f)
private def data (xs : List Frag) : List (Option Cell) := (cells xs).map some
private def view (past : List Frag) (right : List (Option Cell)) : Tape :=
  ⟨data past ++ [some .mark],right⟩
private def back (past : List Frag) (right : List (Option Cell)) : Tape :=
  match past with
  | [] => ⟨[],some .mark::right⟩
  | f::fs => view fs (cell f::right)

private theorem key_run (k : List Bool) (v : List UnaryIndexTape.Cell)
    (tail : List (Option Cell)) (a b : List Frag) (c : Tape) :
    execute tick (k.length+1)
      (.key (view a (data (bits k) ++ cell .sep::tail)) v (view b []) c) =
      (.digits v (view (.sep :: (bits k).reverse ++ b) []) c,[]) := by
  induction k generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    have H : tick (.key (view a (data (bits (x::xs)) ++ cell .sep::tail)) v (view b []) c) =
        (.key (view (.bit x::a) (data (bits xs) ++ cell .sep::tail)) v (view (.bit x::b) []) c,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [bits,List.append_assoc]

private theorem digits_run (v : List Bool) (a : List Frag) (c : Tape) :
    execute tick (v.length+1)
      (.digits (UnaryIndexTape.cells v) (view a []) c) =
      (.rewind (back ((bits v).reverse ++ a) [cell .stop]) c,[]) := by
  induction v generalizing a with
  | nil => cases a <;> rfl
  | cons x xs ih =>
    have H : tick (.digits (UnaryIndexTape.cells (x::xs)) (view a []) c) =
        (.digits (UnaryIndexTape.cells xs) (view (.bit x::a) []) c,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [bits,List.append_assoc]

private theorem rewind_run (p : List Frag) (r : List (Option Cell)) (c : Tape) :
    execute tick (p.length+1) (.rewind (back p r) c) =
      (.insert ⟨.scan,view [] (data p.reverse ++ r),c⟩,[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons x xs ih =>
    have H : tick (.rewind (back (x::xs) r) c) =
        (.rewind (back xs (cell x::r)) c,[]) := by cases xs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [data,cells,cell,List.append_assoc]

def frameTime (k v : List Bool) := 2*k.length+2*v.length+5

private theorem frame_run (k v : List Bool) (qt old : List Cell) :
    execute tick (frameTime k v)
      (.produce (.count (UnaryIndexTape.hit [] v))
        (SearchTape.ready k qt old).query (SearchTape.ready k qt old).cache) =
      (.insert (InsertTape.start k v [] old),[]) := by
  let c := (SearchTape.ready k qt old).cache
  let q := (SearchTape.ready k qt old).query
  let p := Frag.sep :: (bits k).reverse
  let w := (bits v).reverse ++ p
  have H : tick (.produce (.count (UnaryIndexTape.hit [] v)) q c) =
      (.key q (UnaryIndexTape.cells v) (view [] []) c,[]) := rfl
  have ht : frameTime k v = (((k.length+1)+(v.length+1))+(w.length+1))+1 := by
    simp [frameTime,w,p,bits]; omega
  have hq : q = view [] (data (bits k) ++ cell .sep :: qt.map some) := by
    change (⟨[some .mark], (cells (bits k) ++ .data .sep::qt).map some⟩ : Tape) = _
    simp [view,data,cell,cells]
  rw [ht,next H]
  have hk : execute tick (k.length+1) (.key q (UnaryIndexTape.cells v) (view [] []) c) =
      (.digits (UnaryIndexTape.cells v) (view p []) c,[]) := by
    rw [hq]
    simpa [p] using key_run k (UnaryIndexTape.cells v) (qt.map some) [] [] c
  rw [execute_add,execute_add,hk]
  simp only [digits_run,List.nil_append]
  change ((execute tick (w.length+1) (.rewind (back w [cell .stop]) c)).1,
    (execute tick (w.length+1) (.rewind (back w [cell .stop]) c)).2) = _
  rw [rewind_run]
  simp [w,p,c,data,cells,record,cell,List.append_assoc,InsertTape.start,SearchTape.ready,view] <;> constructor <;> rfl

private theorem count_stutters {s : Controller} (h : atHit s = true) (n : Nat) :
    execute control n s = (s,[]) := by
  cases s with
  | count c =>
    have h' : c.mode = .hit := by simpa [atHit] using h
    obtain ⟨m,fl,l,r⟩ := c
    change m = .hit at h'
    subst m
    simp [ConductorIndexJoin.count_trace,UnaryIndexTape.hit_stutters]
  | boot _ | parse _ | rewind _ _ _ => simp [atHit] at h

private theorem produce_lift (s : Controller) (q c : Tape) (n : Nat)
    (fresh : ∀ i < n, atHit (execute control i s).1 = false) :
    execute tick n (.produce s q c) =
      let z := execute control n s
      (.produce z.1 q c,z.2.map .flag) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hf : atHit s = false := fresh 0 (Nat.zero_lt_succ n)
    have hstep : tick (.produce s q c) = (.produce (control s).1 q c,(control s).2.map .flag) := by
      cases s with
      | boot _ | parse _ | rewind _ _ _ => rfl
      | count z =>
        have hz : z.mode ≠ .hit := by simpa [atHit] using hf
        simp [tick,hz]
    have hnext : ∀ i < n, atHit (execute control i (control s).1).1 = false := by
      intro i hi
      have h := fresh (1+i) (by omega)
      rw [execute_add] at h
      exact h
    rw [next hstep,ih _ hnext,execute.eq_2]
    simp [List.map_append]

private theorem lift_insert (s : InsertTape.State) (n : Nat) :
    execute tick n (.insert s) =
      let z := execute InsertTape.tick n s
      (.insert z.1,z.2.map .payload) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hstep : tick (.insert s) = (.insert (InsertTape.tick s).1,(InsertTape.tick s).2.map .payload) := rfl
    rw [next hstep,ih,execute.eq_2]
    simp [List.map_append]

private theorem find_ready_stutters (s : SearchTape.State) (h : s.phase = .missReady) (n : Nat) :
    execute SearchTape.tick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,SearchTape.tick,h,ih]

private theorem find_lift {s z : SearchTape.State} {out : List (Option Bool)} {t : Nat}
    (atoms : List In) (H : execute SearchTape.tick t s = (z,out)) (hn : z.phase ≠ .missReady) :
    execute tick t (.find s atoms) = (.find z atoms,out.map .payload) := by
  induction t generalizing s z out with
  | zero =>
    change (s, []) = (z,out) at H
    cases H
    rfl
  | succ n ih =>
    cases ha : SearchTape.tick s with
    | mk a u =>
      rw [execute.eq_2,ha] at H
      cases hb : execute SearchTape.tick n a with
      | mk b v =>
        change ((execute SearchTape.tick n a).1,u ++ (execute SearchTape.tick n a).2) = _ at H
        rw [hb] at H
        change (b,u ++ v) = (z,out) at H
        have ⟨hz,ho⟩ := Prod.mk.inj H
        have hno : a.phase ≠ .missReady := by
          intro h
          rw [find_ready_stutters a h n] at hb
          have hab : a = b := (Prod.mk.inj hb).1
          apply hn
          rwa [← hz,← hab]
        have h1 : tick (.find s atoms) = (.find a atoms,u.map .payload) := by simp [tick,ha,hno]
        have hbno : b.phase ≠ .missReady := hz ▸ hn
        have h2 := ih hb hbno
        rw [next h1,h2,hz,← ho]
        simp [List.map_append]

private theorem find_handoff (x : List Bool) (qt old : List Cell) (atoms : List In) :
    tick (.find (SearchTape.missSentinel x qt old) atoms) =
      (.produce (.boot atoms) (SearchTape.ready x qt old).query
        (SearchTape.ready x qt old).cache,[]) := rfl

private theorem start_producer (valEncode : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (qt : List Cell) (atoms : List In)
    (width_ok : ∀ a ∈ s, width a.1 = (valEncode a.2).length)
    (absent : k ∉ s.map Prod.fst) :
    let mount := SearchTape.ready (keyBits k) qt (pack valEncode s)
    execute tick ((lookup (SearchTape.cmpCost width) k s).2+1) (.find mount atoms) =
      (.produce (.boot atoms) mount.query mount.cache,[]) := by
  dsimp only
  have H := find_lift atoms (SearchTape.lookup_miss_exec valEncode width k s qt width_ok absent)
    (by simp [SearchTape.missSentinel])
  rw [execute_add,H]
  simp [execute,find_handoff]

private theorem earliest_hit {s : Controller} (t : Nat)
    (hit : atHit (execute control t s).1 = true) :
    ∃ n ≤ t, atHit (execute control n s).1 = true ∧
      ∀ j < n, atHit (execute control j s).1 = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j < t, atHit (execute control j s).1 = true
    · obtain ⟨j,hj,h⟩ := earlier
      obtain ⟨n,hn,hs,hf⟩ := ih j hj h
      exact ⟨n,Nat.le_trans hn (Nat.le_of_lt hj),hs,hf⟩
    · refine ⟨t,Nat.le_refl _,hit,?_⟩
      intro j hj
      cases h : atHit (execute control j s).1
      · rfl
      · exact (earlier ⟨j,hj,h⟩).elim

private theorem producer_recovery (rs : List Record) (r : Record) (tail : List In) (q c : Tape)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ (digits : List Bool), UnaryIndexTape.value digits = rs.length+2 ∧
      ChargedSegment tick (.produce (.boot (encode (rs++[r])++tail)) q c)
        (.produce (.count (UnaryIndexTape.hit [] digits)) q c)
        ((List.replicate rs.length false ++ [true]).map .flag) (10*rs.length+17) := by
  obtain ⟨digits,flags,hv,hflags,t,ht,H⟩ := ConductorIndexJoin.joined_recovery rs r tail fail pass
  let src := Controller.boot (encode (rs++[r])++tail)
  have he : atHit (execute control t src).1 = true := by
    change atHit (execute control t (.boot (encode (rs++[r])++tail))).1 = true
    rw [H]
    rfl
  obtain ⟨n,hn,hr,hf⟩ := earliest_hit t he
  have hsame : execute control t src = execute control n src := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd,execute_add]
    let z := execute control n src
    change ((execute control d z.1).1,z.2 ++ (execute control d z.1).2) = z
    have heq : execute control d z.1 = (z.1,[]) := count_stutters hr d
    rw [heq]
    simp
  have L := produce_lift src q c n hf
  rw [← hsame] at L
  have H' : execute control t src = (.count (UnaryIndexTape.hit [] digits),flags) := H
  rw [H',hflags] at L
  exact ⟨digits,hv,n,Nat.le_trans hn ht,L⟩

/-- Continue with the original selected-index producer and its actual cache store/readback.
The query and cache here are precisely the ready owners returned by the miss handoff. -/
theorem build_insert_from_produce (k : Nat) (old qt : List Cell) (rs : List Record) (r : Record)
    (tail : List In) (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ (digits : List Bool), UnaryIndexTape.value digits = rs.length+2 ∧
      ChargedSegment tick
        (.produce (.boot (encode (rs++[r])++tail))
          (SearchTape.ready (keyBits k) qt old).query (SearchTape.ready (keyBits k) qt old).cache)
        (.insert (InsertTape.finish (keyBits k) digits [] old))
        (((List.replicate rs.length false ++ [true]).map .flag) ++ (frame digits).map .payload)
        ((10*rs.length+17)+frameTime (keyBits k) digits+
          (InsertTape.storeCost id k digits+InsertTape.readCost id k digits)) := by
  let x := keyBits k
  let m := SearchTape.ready x qt old
  obtain ⟨digits,hv,P⟩ := producer_recovery rs r tail m.query m.cache fail pass
  have F : ChargedSegment tick (.produce (.count (UnaryIndexTape.hit [] digits)) m.query m.cache)
      (.insert (InsertTape.start x digits [] old)) [] (frameTime x digits) :=
    ⟨_,Nat.le_refl _,frame_run x digits qt old⟩
  have I : ChargedSegment tick (.insert (InsertTape.start x digits [] old))
      (.insert (InsertTape.finish x digits [] old)) ((frame digits).map .payload)
      (InsertTape.storeCost id k digits+InsertTape.readCost id k digits) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    rw [lift_insert,show InsertTape.storeCost id k digits+InsertTape.readCost id k digits =
      InsertTape.writeTime x digits+hitTime x digits from rfl,InsertTape.insert_and_read]
  exact ⟨digits,hv,by simpa using (P.join F).join I⟩

/-- All four stages are one trace: physical cache miss and handoff, the
bounded existing conductor caller, framing its *actual* binary output,
and physical cache insertion/readback. The final cache is the old cache
with one fresh leading record and the emitted payload is the first passing
candidate. The predicate data words themselves are authenticated input. -/
theorem miss_build_insert (k : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (rs : List Record) (r : Record) (tail : List In)
    (width_ok : ∀ a ∈ s, width a.1 = a.2.length)
    (absent : k ∉ s.map Prod.fst)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ (digits : List Bool), UnaryIndexTape.value digits = rs.length+2 ∧
      ChargedSegment tick
        (.find (SearchTape.ready (keyBits k) qt (pack id s)) (encode (rs++[r])++tail))
        (.insert (InsertTape.finish (keyBits k) digits [] (pack id s)))
        (((List.replicate rs.length false ++ [true]).map .flag) ++ (frame digits).map .payload)
        ((lookup (SearchTape.cmpCost width) k s).2+1+
          (10*rs.length+17)+frameTime (keyBits k) digits+
          (InsertTape.storeCost id k digits+InsertTape.readCost id k digits)) := by
  let x := keyBits k
  let old := pack id s
  let atoms := encode (rs++[r])++tail
  let m := SearchTape.ready x qt old
  let l := (lookup (SearchTape.cmpCost width) k s).2+1
  have L : ChargedSegment tick (.find m atoms) (.produce (.boot atoms) m.query m.cache) [] l :=
    ⟨l,Nat.le_refl _,start_producer id width k s qt atoms width_ok absent⟩
  obtain ⟨digits,hv,T⟩ := build_insert_from_produce k old qt rs r tail fail pass
  exact ⟨digits,hv,by simpa [l,Nat.add_assoc] using L.join T⟩

/-- Specialization to the existing executable short-circuit caller. The
condition on the tape records follows from its exact Boolean callbacks,
and the recovered natural index agrees with their first passing input.
This does not synthesize or price the callbacks or their serialization. -/
theorem observed_miss_build_insert
    (d : PrimeFieldFactorization.ConductorScan.Data) (pb sb : Nat → Bool)
    (ob : Nat → Nat → Bool) (k n : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (tail : List In)
    (width_ok : ∀ a ∈ s, width a.1 = a.2.length) (absent : k ∉ s.map Prod.fst)
    (fail : ∀ j ∈ List.range' 2 n, PrimeFieldFactorization.ConductorScan.test d pb sb ob j = false)
    (pass : PrimeFieldFactorization.ConductorScan.test d pb sb ob (n+2) = true) :
    let rs := (List.range' 2 n).map (ConductorFlagTape.observe d pb sb ob)
    let r := ConductorFlagTape.observe d pb sb ob (n+2)
    ∃ (digits : List Bool), UnaryIndexTape.value digits = n+2 ∧
      ChargedSegment tick
        (.find (SearchTape.ready (keyBits k) qt (pack id s)) (encode (rs++[r])++tail))
        (.insert (InsertTape.finish (keyBits k) digits [] (pack id s)))
        (((List.replicate n false ++ [true]).map .flag) ++ (frame digits).map .payload)
        ((lookup (SearchTape.cmpCost width) k s).2+1+
          (10*n+17)+frameTime (keyBits k) digits+
          (InsertTape.storeCost id k digits+InsertTape.readCost id k digits)) := by
  let f := ConductorFlagTape.observe d pb sb ob
  have h : ∀ a ∈ (List.range' 2 n).map f, a.accepts = false := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (ConductorFlagTape.observe_agrees d pb sb ob j).trans (fail j hj)
  simpa using miss_build_insert k s width qt ((List.range' 2 n).map f) (f (n+2)) tail
    width_ok absent h ((ConductorFlagTape.observe_agrees d pb sb ob (n+2)).trans pass)

private theorem controller_exhausted (rs : List Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) :
    ∃ z : ConductorFlagTape.Heads, z.mode = .exhausted ∧
      execute control (4*rs.length+2) (.boot (encode rs ++ .stop::tail)) =
        (.parse z,List.replicate rs.length false) := by
  let src : List In := encode rs ++ .stop::tail
  let h : ConductorFlagTape.Heads := ⟨.boundary,[],src,[]⟩
  let n := 4*rs.length+1
  let z := (execute ConductorFlagTape.Heads.tick n h).1
  have E : execute ConductorFlagTape.step n h.view =
      ((.exhausted,tail),List.replicate rs.length false) := by
    change execute ConductorFlagTape.step (4*rs.length+1) (.boundary,encode rs ++ .stop::tail) = _
    rw [ConductorFlagTape.exhausted rs tail fail,ConductorIndexJoin.unary_failures rs fail]
  have H := (ConductorFlagTape.Heads.execute_refines n h).1
  rw [E] at H
  have hz : z.mode = .exhausted := congrArg (fun r : ConductorFlagTape.Config × List Bool => r.1.1) H
  have ho : (execute ConductorFlagTape.Heads.tick n h).2 = List.replicate rs.length false :=
    congrArg Prod.snd H
  have fresh : ∀ j < n, (execute ConductorFlagTape.Heads.tick j h).1.mode ≠ .hit := by
    intro j hj he
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
    let w := (execute ConductorFlagTape.Heads.tick j h).1
    have ht : w.mode.terminal = true := by
      change ((execute ConductorFlagTape.Heads.tick j h).1.mode).terminal = true
      rw [he]; rfl
    have eq : z = w := by
      change (execute ConductorFlagTape.Heads.tick n h).1 = w
      rw [hd,execute_add]
      have hs := ConductorIndexJoin.scanner_terminal_stutters w ht d
      change (execute ConductorFlagTape.Heads.tick d w).1 = w
      rw [hs]
    rw [eq] at hz
    change (execute ConductorFlagTape.Heads.tick j h).1.mode = .exhausted at hz
    rw [he] at hz
    cases hz
  have hp := ConductorIndexJoin.parse_until h n fresh
  rw [ho] at hp
  refine ⟨z,hz,?_⟩
  have hab : 4*rs.length+2 = 1+n := by dsimp [n]; omega
  rw [hab,execute_add]
  change ((execute control n (.parse h)).1,(execute control n (.parse h)).2) = _
  rw [hp]

private theorem produce_terminal (z : ConductorFlagTape.Heads) (hz : z.mode = .exhausted)
    (q c : Tape) (n : Nat) :
    execute tick n (.produce (.parse z) q c) = (.produce (.parse z) q c,[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H : tick (.produce (.parse z) q c) = (.produce (.parse z) q c,[]) := by
      have HC : ConductorIndexJoin.control (.parse z) = (.parse z,[]) := by
        simp [ConductorIndexJoin.control,hz,ConductorFlagTape.Heads.tick,ConductorFlagTape.Mode.terminal]
      simp [tick,HC]
    rw [next H,ih]
    rfl

/-- Exhaustion, including zero candidates, never writes the cache or
launches installation, even if extra clock steps are supplied. -/
theorem exhausted_untouched (k : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (rs : List Record) (tail : List In)
    (width_ok : ∀ a ∈ s, width a.1 = a.2.length) (absent : k ∉ s.map Prod.fst)
    (fail : ∀ a ∈ rs, a.accepts = false) :
    let m := SearchTape.ready (keyBits k) qt (pack id s)
    ∃ z : ConductorFlagTape.Heads, z.mode = .exhausted ∧ ∀ extra,
      execute tick (((lookup (SearchTape.cmpCost width) k s).2+1)+(4*rs.length+2)+extra)
        (.find m (encode rs ++ .stop::tail)) =
        (.produce (.parse z) m.query m.cache,(List.replicate rs.length false).map .flag) := by
  let m := SearchTape.ready (keyBits k) qt (pack id s)
  let src : List In := encode rs ++ .stop::tail
  let n := 4*rs.length+2
  obtain ⟨z,hz,H⟩ := controller_exhausted rs tail fail
  have E : execute control n (.boot src) = (.parse z,List.replicate rs.length false) := H
  have fresh : ∀ i < n, atHit (execute control i (.boot src)).1 = false := by
    intro i hi
    cases hi' : atHit (execute control i (.boot src)).1
    · rfl
    · let q := execute control i (.boot src)
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
      have same : (execute control n (.boot src)).1 = q.1 := by
        rw [hd,execute_add]
        change (execute control d q.1).1 = q.1
        rw [count_stutters hi' d]
      have h := congrArg atHit same
      rw [E] at h
      change false = atHit q.1 at h
      exact (Bool.false_ne_true (h.trans hi')).elim
  have P := produce_lift (.boot src) m.query m.cache n fresh
  rw [E] at P
  refine ⟨z,hz,?_⟩
  intro extra
  rw [execute_add,execute_add,start_producer id width k s qt src width_ok absent]
  let mid := execute tick n (.produce (.boot src) m.query m.cache)
  change ((execute tick extra mid.1).1,mid.2 ++ (execute tick extra mid.1).2) = _
  have M : mid = (.produce (.parse z) m.query m.cache,(List.replicate rs.length false).map .flag) := P
  rw [M]
  simp [produce_terminal _ hz,m]

end PrimeFieldSetupLedger.ConductorCaller
