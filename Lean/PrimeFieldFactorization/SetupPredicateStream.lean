import PrimeFieldFactorization.SetupConductorCaller

namespace PrimeFieldSetupLedger.PredicateStream
open PrimeFieldTapeLedger
open ConductorFlagTape (In Record encode observe)
open FrontHitTape (Cell pack keyBits frame)
open ConductorCaller (Out)
open PrimeFieldFactorization.ConductorScan (Data test arithmeticGate)

/-- Only predicates that the public short-circuit caller would ask for
appear on this upstream response stream. This is a specification of the
already authenticated callback input, not a physical callback compiler. -/
def short (r : Record) : List In :=
  .bit r.gate :: (if r.gate then .bit r.prime ::
    (if r.prime then .bit r.split :: (if r.split then [.bit r.symbol] else []) else []) else [])

def normalize (r : Record) : Record :=
  if r.gate then
    if r.prime then if r.split then r else ⟨true,true,false,false⟩
    else ⟨true,false,false,false⟩
  else ⟨false,false,false,false⟩

def responses : List Record → List In
  | [] => []
  | r :: rs => short r ++ responses rs

theorem observed_normalized (d : Data) (pb sb : Nat → Bool)
    (ob : Nat → Nat → Bool) (ell : Nat) :
    normalize (observe d pb sb ob ell) = observe d pb sb ob ell := by
  by_cases hg : arithmeticGate d ell
  · cases hp : pb ell <;> cases hs : sb ell <;> simp [observe,normalize,hg,hp,hs]
  · simp [observe,normalize,hg]

inductive Mode where
  | boot | gate | prime | split | symbol | pad3 | pad2 | pad1
  | rewind | onMark | ready | malformed
  deriving DecidableEq

structure Stream where
  mode : Mode
  unread : List In
  past : List In
  right : List In
  deriving DecidableEq

/-- Two physical cursors. The source cursor only advances on a real
response. The destination writes one symbol per forward tick. Boot
writes the permanent left marker and advances to the first blank. The
marker is distinct from the stream alphabet and is exposed by onMark;
rewind changes only physical head position, no application-level copy. -/
def delta (s : Stream) : Stream :=
  let pad (m : Mode) : Stream := {s with mode := m, past := .bit false :: s.past}
  let expect (yes no : Mode) : Stream :=
    match s.unread with
    | .bit b :: tail => ⟨if b then yes else no,tail,.bit b :: s.past,s.right⟩
    | _ => {s with mode := .malformed}
  match s.mode with
  | .boot => {s with mode := .gate}
  | .gate =>
    match s.unread with
    | .stop :: tail => ⟨.rewind,tail,.stop::s.past,s.right⟩
    | _ => expect .prime .pad3
  | .prime => expect .split .pad2
  | .split => expect .symbol .pad1
  | .symbol => expect .rewind .gate
  | .pad3 => pad .pad2
  | .pad2 => pad .pad1
  | .pad1 => pad .gate
  | .rewind =>
    match s.past with
    | [] => {s with mode := .onMark}
    | b::bs => ⟨.rewind,s.unread,bs,b::s.right⟩
  | .onMark => {s with mode := .ready}
  | .ready | .malformed => s

def streamTick (s : Stream) : Stream × List Out := (delta s,[])

private theorem next {s z : Stream} (h : delta s = z) (n : Nat) :
    execute streamTick (n+1) s = execute streamTick n z := by
  simp only [execute.eq_2,streamTick,h,List.nil_append]

private theorem write_one (r : Record) (tail l : List In) :
    execute streamTick 4 ⟨.gate,short r ++ tail,l,[]⟩ =
      (⟨if r.accepts then .rewind else .gate,tail,(normalize r).encode.reverse ++ l,[]⟩,[]) := by
  rcases r with ⟨g,p,s,b⟩
  cases g <;> cases p <;> cases s <;> cases b <;> rfl

private theorem responses_append (rs qs : List Record) :
    responses (rs ++ qs) = responses rs ++ responses qs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [responses,ih,List.append_assoc]

private theorem records_append (rs qs : List Record) :
    encode (rs ++ qs) = encode rs ++ encode qs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ConductorFlagTape.encode,ih,List.append_assoc]

private theorem write_rejects (rs : List Record) (tail l : List In)
    (norm : ∀ r ∈ rs, normalize r = r) (fail : ∀ r ∈ rs, r.accepts = false) :
    execute streamTick (4*rs.length) ⟨.gate,responses rs ++ tail,l,[]⟩ =
      (⟨.gate,tail,(encode rs).reverse ++ l,[]⟩,[]) := by
  induction rs generalizing l with
  | nil => rfl
  | cons r rs ih =>
    have h := fail r (by simp)
    have hn := norm r (by simp)
    have nf : ∀ a ∈ rs, normalize a = a := fun a ha => norm a (by simp [ha])
    have hf : ∀ a ∈ rs, a.accepts = false := fun a ha => fail a (by simp [ha])
    have ht : 4*(r::rs).length = 4+4*rs.length := by simp; omega
    rw [ht,execute_add]
    simp only [responses,List.append_assoc,write_one,h,hn,Bool.false_eq_true,↓reduceIte,
      List.nil_append,ih _ nf hf,ConductorFlagTape.encode,List.reverse_append]

private theorem rewind_to_mark (tail l r : List In) :
    execute streamTick (l.length+1) ⟨.rewind,tail,l,r⟩ =
      (⟨.onMark,tail,[],l.reverse ++ r⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have h : delta ⟨.rewind,tail,b::bs,r⟩ = ⟨.rewind,tail,bs,b::r⟩ := rfl
    rw [List.length_cons,next h,ih]
    simp [List.append_assoc]

def start (raw : List In) : Stream := ⟨.boot,raw,[],[]⟩

private theorem write_pass (rs : List Record) (r : Record) (tail : List In)
    (norm : ∀ a ∈ rs++[r], normalize a = a)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    execute streamTick (1+(4*rs.length+4)) (start (responses (rs++[r])++tail)) =
      (⟨.rewind,tail,(encode (rs++[r])).reverse,[]⟩,[]) := by
  have ht : delta (start (responses (rs++[r])++tail)) =
      ⟨.gate,responses (rs++[r])++tail,[],[]⟩ := rfl
  rw [Nat.add_comm 1,next ht,execute_add,responses_append]
  have hn : ∀ a ∈ rs, normalize a = a := fun a h => norm a (by simp [h])
  have hr := norm r (by simp)
  simp [List.append_assoc,responses,write_rejects _ _ [] hn fail,write_one,pass,hr,records_append,
    ConductorFlagTape.encode]

private theorem encode_length (rs : List Record) : (encode rs).length = 4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ConductorFlagTape.encode,Record.encode,ih]; omega

private theorem hit_mark (rs : List Record) (r : Record) (tail : List In)
    (norm : ∀ a ∈ rs++[r], normalize a = a)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    execute streamTick (2*(4*(rs.length+1))+2)
      (start (responses (rs++[r])++tail)) =
      (⟨.onMark,tail,[],encode (rs++[r])⟩,[]) := by
  have hlen : (encode (rs++[r])).reverse.length = 4*rs.length+4 := by
    simp [encode_length]; omega
  have h : 2*(4*(rs.length+1))+2 =
      (1+(4*rs.length+4)) + ((encode (rs++[r])).reverse.length+1) := by
    rw [hlen]; omega
  rw [h,execute_add,write_pass rs r tail norm fail pass]
  simp only [rewind_to_mark,List.reverse_reverse,List.append_nil]

/-- Every produced bit and the physical rewind are charged. Later raw
callback responses are not inspected after an accepting record. -/
theorem first_frame (rs : List Record) (r : Record) (tail : List In)
    (norm : ∀ a ∈ rs++[r], normalize a = a)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    execute streamTick (2*(4*(rs.length+1))+3)
      (start (responses (rs++[r])++tail)) =
      (⟨.ready,tail,[],encode (rs++[r])⟩,[]) := by
  rw [show 2*(4*(rs.length+1))+3 = (2*(4*(rs.length+1))+2)+1 by omega,
    execute_add,hit_mark rs r tail norm fail pass]
  rfl

private theorem exhausted_mark (rs : List Record) (tail : List In)
    (norm : ∀ a ∈ rs, normalize a = a) (fail : ∀ a ∈ rs, a.accepts = false) :
    execute streamTick (8*rs.length+4)
      (start (responses rs ++ .stop::tail)) =
      (⟨.onMark,tail,[],encode rs ++ [.stop]⟩,[]) := by
  have ht : delta (start (responses rs ++ .stop::tail)) =
      ⟨.gate,responses rs ++ .stop::tail,[],[]⟩ := rfl
  have hm : delta ⟨.gate,.stop::tail,(encode rs).reverse,[]⟩ =
      ⟨.rewind,tail,.stop::(encode rs).reverse,[]⟩ := rfl
  have hlen : (In.stop::(encode rs).reverse).length = 4*rs.length+1 := by simp [encode_length]
  have h : 8*rs.length+4 =
      ((4*rs.length+1)+1) + ((In.stop::(encode rs).reverse).length+1) := by rw [hlen]; omega
  rw [h,execute_add,next ht,execute_add,write_rejects rs (.stop::tail) [] norm fail]
  have H : execute streamTick 1
      ⟨.gate,.stop::tail,(encode rs).reverse,[]⟩ =
      (⟨.rewind,tail,.stop::(encode rs).reverse,[]⟩,[]) := by
    rw [show (1:Nat) = 0+1 by rfl,next hm]
    rfl
  simp only [H,rewind_to_mark,List.reverse_cons,List.reverse_reverse,List.append_nil]

/-- An empty or entirely rejecting input writes an explicit stop cell.
The unread suffix after that stop is preserved. -/
theorem exhausted_frame (rs : List Record) (tail : List In)
    (norm : ∀ a ∈ rs, normalize a = a) (fail : ∀ a ∈ rs, a.accepts = false) :
    execute streamTick (8*rs.length+5)
      (start (responses rs ++ .stop::tail)) =
      (⟨.ready,tail,[],encode rs ++ [.stop]⟩,[]) := by
  rw [show 8*rs.length+5 = (8*rs.length+4)+1 by omega,execute_add,
    exhausted_mark rs tail norm fail]
  rfl

inductive Workflow where
  | preparing (s : Stream) (cache : SearchTape.State)
  | caller (s : ConductorCaller.State)
  | lookup (s : SearchTape.State) (park : Stream)
  | warmReturn (s : SearchTape.State) (park : Stream)
  | coldPrep (s : Stream) (query cache : SearchTape.Head)
  | coldCaller (s : ConductorCaller.State) (unread : List In)
  | warmDone (query cache : SearchTape.Head) (park : Stream)
  | lookupBad (s : SearchTape.State) (park : Stream)

private def prepareTick (busy done : Stream → Workflow) (s : Stream) : Workflow × List Out :=
  let z := delta s
  (if z.mode = .ready then done z else busy z,[])

/-- Moving right from the marker passes the same ready physical tape to
the verified caller. There is no map, reverse, or copy in this handoff. -/
def tick : Workflow → Workflow × List Out
  | .preparing s c =>
    prepareTick (fun z => .preparing z c) (fun z => .caller (.find c z.right)) s
  | .caller s =>
    let z := ConductorCaller.tick s
    (.caller z.1,z.2)
  | .lookup s park =>
    let z := SearchTape.tick s
    let out := z.2.map Out.payload
    if z.1.phase = .missReady then
      (.coldPrep park z.1.query z.1.cache,out)
    else if z.1.phase = .reject then
      (.lookupBad z.1 park,out)
    else if z.2 = [none] then
      (.warmReturn z.1 park,out)
    else (.lookup z.1 park,out)
  | .warmReturn s park =>
    let z := SearchTape.tick s
    let out := z.2.map Out.payload
    if z.1.phase = .cmp true then (.warmDone z.1.query z.1.cache park,out)
    else if z.1.phase = .reject then (.lookupBad z.1 park,out)
    else (.warmReturn z.1 park,out)
  | .coldPrep s q c =>
    prepareTick (fun z => .coldPrep z q c)
      (fun z => .coldCaller (.produce (.boot z.right) q c) z.unread) s
  | .coldCaller s unread =>
    let z := ConductorCaller.tick s
    (.coldCaller z.1 unread,z.2)
  | s@(.warmDone _ _ _) | s@(.lookupBad _ _) => (s,[])

/-- Execute one lookup on the original ready heads before opening callback input. -/
def lookupFirst (s : SearchTape.State) (park : Stream) : Workflow :=
  .lookup s park

private theorem ready_stutters {s : Stream} (h : s.mode = .ready) (n : Nat) :
    execute streamTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,streamTick,delta,h,ih]

private theorem lift_prepare {s z : Stream} {n : Nat} (busy done : Stream → Workflow)
    (T : ∀ s, tick (busy s) = prepareTick busy done s) (H : execute streamTick n s = (z,[])) (nz : z.mode ≠ .ready) :
    execute tick n (busy s) = (busy z,[]) := by
  induction n generalizing s z with
  | zero =>
    change (s,[]) = (z,[]) at H
    cases H
    rfl
  | succ n ih =>
    rw [next (rfl : delta s = delta s)] at H
    have nd : (delta s).mode ≠ .ready := by
      intro h
      rw [ready_stutters h n] at H
      exact nz ((Prod.mk.inj H).1 ▸ h)
    have hstep : tick (busy s) = (busy (delta s),[]) := by simp [T,prepareTick,nd]
    rw [execute.eq_2,hstep]
    simp [ih H nz]

private theorem lift_preparing {s z : Stream} {n : Nat} (c : SearchTape.State)
    (H : execute streamTick n s = (z,[])) (nz : z.mode ≠ .ready) :
    execute tick n (.preparing s c) = (.preparing z c,[]) :=
  lift_prepare (fun w => .preparing w c) (fun w => .caller (.find c w.right)) (fun _ => rfl) H nz

private theorem move_to_caller {s : Stream} (c : SearchTape.State) (unread out : List In) (n : Nat)
    (H : execute streamTick n s = (⟨.onMark,unread,[],out⟩,[])) :
    execute tick (n+1) (.preparing s c) = (.caller (.find c out),[]) := by
  rw [execute_add,lift_preparing c H (by simp)]
  rfl

private theorem lift_owned_caller (hold : ConductorCaller.State → Workflow)
    (T : ∀ s, tick (hold s) = let z := ConductorCaller.tick s; (hold z.1,z.2))
    (s : ConductorCaller.State) (n : Nat) :
    execute tick n (hold s) =
      let z := execute ConductorCaller.tick n s
      (hold z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [T,ih]

private theorem lift_caller (s : ConductorCaller.State) (n : Nat) :
    execute tick n (.caller s) =
      let z := execute ConductorCaller.tick n s
      (.caller z.1,z.2) :=
  lift_owned_caller .caller (fun _ => rfl) s n

/-- End to end from the executable callbacks' authenticated response
words to a written cache record. The callback words enter in their raw
short-circuit format, not a prewritten conductor tape. The unread raw
suffix is never inspected after success; both the translation and the
original producer costs appear in the bound. -/
theorem observed_stream_insert
    (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (k n : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (tail : List In)
    (width_ok : ∀ a ∈ s, width a.1 = a.2.length) (absent : k ∉ s.map Prod.fst)
    (fail : ∀ j ∈ List.range' 2 n, test d pb sb ob j = false)
    (pass : test d pb sb ob (n+2) = true) :
    let rs := (List.range' 2 n).map (observe d pb sb ob)
    let r := observe d pb sb ob (n+2)
    ∃ (digits : List Bool), UnaryIndexTape.value digits = n+2 ∧
      ChargedSegment tick
        (.preparing (start (responses (rs++[r])++tail)) (SearchTape.ready (keyBits k) qt (pack id s)))
        (.caller (.insert (InsertTape.finish (keyBits k) digits [] (pack id s))))
        (((List.replicate n false ++ [true]).map .flag) ++ (frame digits).map .payload)
        ((8*(n+1)+3) + ((lookup (SearchTape.cmpCost width) k s).2+1+
          (10*n+17)+ConductorCaller.frameTime (keyBits k) digits+
          (InsertTape.storeCost id k digits+InsertTape.readCost id k digits))) := by
  let f := observe d pb sb ob
  let rs := (List.range' 2 n).map f
  let r := f (n+2)
  let c := SearchTape.ready (keyBits k) qt (pack id s)
  have hn : ∀ a ∈ rs++[r], normalize a = a := by
    intro a ha
    have h' : a ∈ rs ∨ a = r := by simpa using ha
    rcases h' with ha | rfl
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact observed_normalized d pb sb ob j
    · exact observed_normalized d pb sb ob (n+2)
  have hf : ∀ a ∈ rs, a.accepts = false := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (ConductorFlagTape.observe_agrees d pb sb ob j).trans (fail j hj)
  have hp : r.accepts = true := (ConductorFlagTape.observe_agrees d pb sb ob (n+2)).trans pass
  have H := move_to_caller c tail _ _ (hit_mark rs r tail hn hf hp)
  have P : ChargedSegment tick (.preparing (start (responses (rs++[r])++tail)) c)
      (.caller (.find c (encode (rs++[r])))) [] (8*(n+1)+3) := by
    have hlen : rs.length = n := by simp [rs]
    rw [← hlen]
    have N : 8*(rs.length+1)+3 = (2*(4*(rs.length+1))+2)+1 := by omega
    rw [N]
    exact ⟨_,Nat.le_refl _,H⟩
  obtain ⟨digits,hv,t,ht,F⟩ := ConductorCaller.observed_miss_build_insert d pb sb ob k n s width qt []
    width_ok absent fail pass
  have F' := lift_caller (.find c (encode (rs++[r])++[])) t
  change execute ConductorCaller.tick t (.find c (encode (rs++[r])++[])) = _ at F
  rw [F] at F'
  rw [List.append_nil] at F'
  exact ⟨digits,hv,by simpa using P.join ⟨t,ht,F'⟩⟩

/-- At end of input, the same observed predicate tape is passed onwards
with a literal stop. The caller reaches exhaustion without changing the
mounted cache, and extra transitions still cannot install anything. -/
theorem stream_exhausted_untouched (k : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (rs : List Record) (tail : List In)
    (width_ok : ∀ a ∈ s, width a.1 = a.2.length) (absent : k ∉ s.map Prod.fst)
    (norm : ∀ r ∈ rs, normalize r = r) (fail : ∀ r ∈ rs, r.accepts = false) :
    let c := SearchTape.ready (keyBits k) qt (pack id s)
    ∃ z : ConductorFlagTape.Heads, z.mode = .exhausted ∧ ∀ extra,
      execute tick ((8*rs.length+5)+
          (((lookup (SearchTape.cmpCost width) k s).2+1)+(4*rs.length+2)+extra))
        (.preparing (start (responses rs ++ .stop::tail)) c) =
        (.caller (.produce (.parse z) c.query c.cache),(List.replicate rs.length false).map .flag) := by
  let c := SearchTape.ready (keyBits k) qt (pack id s)
  obtain ⟨z,hz,H⟩ := ConductorCaller.exhausted_untouched k s width qt rs [] width_ok absent fail
  refine ⟨z,hz,?_⟩
  intro extra
  have hp := move_to_caller c tail _ _ (exhausted_mark rs tail norm fail)
  change execute tick (8*rs.length+5) _ = _ at hp
  rw [execute_add,hp]
  have C := lift_caller (.find c (encode rs ++ [.stop]))
    (((lookup (SearchTape.cmpCost width) k s).2+1)+(4*rs.length+2)+extra)
  have E := H extra
  change execute ConductorCaller.tick _ (.find c (encode rs ++ [.stop])) = _ at E
  rw [E] at C
  simp [C]

private theorem search_stuck (s : SearchTape.State)
    (h : s.phase = .missReady ∨ s.phase = .reject) (n : Nat) :
    execute SearchTape.tick n s = (s,[]) := by
  have H : SearchTape.tick s = (s,[]) := by
    rcases h with e|e <;> simp [SearchTape.tick, e]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

private theorem lookup_silent {s z : SearchTape.State} {n : Nat} {out : List (Option Bool)}
    (park : Stream) (H : execute SearchTape.tick n s = (z,out))
    (hQuiet : none ∉ out) (zm : z.phase ≠ .missReady) (zr : z.phase ≠ .reject) :
    execute tick n (.lookup s park) = (.lookup z park,out.map Out.payload) := by
  induction n generalizing s z out with
  | zero =>
    change (s,[]) = (z,out) at H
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
        have ⟨hz,ho⟩ : b = z ∧ u ++ v = out := Prod.mk.inj H
        have hun : none ∉ u := fun h => hQuiet (ho ▸ List.mem_append_left v h)
        have hvn : none ∉ v := fun h => hQuiet (ho ▸ List.mem_append_right u h)
        have hk : u ≠ [none] := by
          intro h
          apply hun
          simp [h]
        have hno : a.phase ≠ .missReady ∧ a.phase ≠ .reject := by
          constructor
          · intro h
            rw [search_stuck a (Or.inl h) n] at hb
            exact zm ((Prod.mk.inj hb).1.trans hz ▸ h)
          · intro h
            rw [search_stuck a (Or.inr h) n] at hb
            exact zr ((Prod.mk.inj hb).1.trans hz ▸ h)
        have h1 : tick (.lookup s park) = (.lookup a park,u.map Out.payload) := by
          simp [tick,ha,hno.1,hno.2,hk]
        have h2 := ih hb hvn (fun h => zm (hz ▸ h)) (fun h => zr (hz ▸ h))
        rw [execute.eq_2,h1]
        change ((execute tick n (.lookup a park)).1,
          u.map Out.payload ++ (execute tick n (.lookup a park)).2) = _
        rw [h2,hz,← ho]
        simp [List.map_append]


private theorem warm_lift (park : Stream) {s z : SearchTape.State} (n : Nat)
    (pos : 0 < n) (H : execute SearchTape.tick n s = (z,[])) (fin : z.phase = .cmp true)
    (first : ∀ i < n, (execute SearchTape.tick i s).1.phase ≠ .cmp true) :
    execute tick n (.warmReturn s park) = (.warmDone z.query z.cache park,[]) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases ha : SearchTape.tick s with
    | mk a u =>
      rw [execute.eq_2,ha] at H
      cases hb : execute SearchTape.tick n a with
      | mk b v =>
        change ((execute SearchTape.tick n a).1,u ++ (execute SearchTape.tick n a).2) = _ at H
        rw [hb] at H
        have ⟨hz,ho⟩ : b = z ∧ u ++ v = [] := Prod.mk.inj H
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp ho
        cases n with
        | zero =>
          change (a,[]) = (b,[]) at hb
          cases hb
          cases hz
          simp [execute,tick,ha,fin]
        | succ n =>
          have hn : a.phase ≠ .cmp true := by
            have hh := first 1 (by omega)
            simpa [execute,ha] using hh
          have hr : a.phase ≠ .reject := by
            intro hp
            rw [search_stuck a (Or.inr hp) (n+1)] at hb
            have q : z.phase = .reject := (Prod.mk.inj hb).1.trans hz ▸ hp
            rw [fin] at q
            cases q
          have f : ∀ i < n+1, (execute SearchTape.tick i a).1.phase ≠ .cmp true := by
            intro i hi
            simpa [execute.eq_2,ha,List.nil_append] using first (i+1) (by omega)
          have h1 : tick (.warmReturn s park) = (.warmReturn a park,[]) := by simp [tick,ha,hn,hr]
          have h2 := ih (by omega) (hz ▸ hb) f
          rw [execute.eq_2,h1]
          change ((execute tick (n+1) (.warmReturn a park)).1,
            [] ++ (execute tick (n+1) (.warmReturn a park)).2) = _
          rw [h2]
          rfl

/-- A warm hit uses the original exact search tariff, rewinds both original heads,
and leaves the candidate stream parked in its identical state. -/
theorem lookupFirst_hit (enc : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (v : V) (qt : List Cell) (park : Stream)
    (hw : ∀ a ∈ s, width a.1 = (enc a.2).length)
    (found : (lookup (SearchTape.cmpCost width) k s).1 = some v) :
    let m := SearchTape.ready (keyBits k) qt (pack enc s)
    execute tick ((lookup (SearchTape.cmpCost width) k s).2+SearchTape.readCost enc k v)
      (lookupFirst m park) = (.warmDone m.query m.cache park,(frame (enc v)).map Out.payload) := by
  let m := SearchTape.ready (keyBits k) qt (pack enc s)
  obtain ⟨a,b,pre,bk,ht,hbk,P,D,R,F,E⟩ := SearchTape.request_hit_trace enc width k s v qt hw found
  have asafe : a.phase ≠ .missReady ∧ a.phase ≠ .reject := by
    constructor <;> intro he
    · have h := search_stuck a (Or.inl he) 1
      simp only [execute.eq_2,D,execute.eq_1,List.append_nil] at h
      cases (Prod.mk.inj h).2
    · have h := search_stuck a (Or.inr he) 1
      simp only [execute.eq_2,D,execute.eq_1,List.append_nil] at h
      cases (Prod.mk.inj h).2
  have bsafe : b.phase ≠ .missReady ∧ b.phase ≠ .reject := by
    constructor <;> intro he
    · have h := search_stuck b (Or.inl he) bk
      rw [R] at h
      have eq : b = m := (Prod.mk.inj h).1.symm
      have g : m.phase = .missReady := eq ▸ he
      rw [F] at g
      cases g
    · have h := search_stuck b (Or.inr he) bk
      rw [R] at h
      have eq : b = m := (Prod.mk.inj h).1.symm
      have g : m.phase = .reject := eq ▸ he
      rw [F] at g
      cases g
  have Q := lookup_silent park P (by simp) asafe.1 asafe.2
  have H : tick (.lookup a park) = (.warmReturn b park,[Out.payload none]) := by
    simp [tick,D,bsafe.1,bsafe.2]
  have L := warm_lift park bk hbk R F E
  dsimp only [lookupFirst]
  rw [ht,Nat.add_assoc,execute_add,Q]
  change ((execute tick (1+bk) (.lookup a park)).1,
    ((enc v).map some).map Out.payload ++ (execute tick (1+bk) (.lookup a park)).2) = _
  rw [show 1+bk=bk+1 by omega,execute.eq_2,H]
  change ((execute tick bk (.warmReturn b park)).1,
    ((enc v).map some).map Out.payload ++ ([Out.payload none] ++ (execute tick bk (.warmReturn b park)).2)) = _
  rw [L]
  simp [frame]

theorem lookupFirst_miss (enc : V → List Bool) (width : Nat → Nat)
    (k : Nat) (s : List (Nat × V)) (qt : List Cell) (park : Stream)
    (hw : ∀ a ∈ s, width a.1 = (enc a.2).length) (hm : k ∉ s.map Prod.fst) :
    let m := SearchTape.ready (keyBits k) qt (pack enc s)
    execute tick ((lookup (SearchTape.cmpCost width) k s).2+1) (lookupFirst m park) =
      (.coldPrep park m.query m.cache,[]) := by
  have H := SearchTape.lookup_miss_exec enc width k s qt hw hm
  have Q := lookup_silent park H (by simp) (by simp [SearchTape.missSentinel])
    (by simp [SearchTape.missSentinel])
  dsimp only [lookupFirst]
  rw [execute_add,Q]
  rfl


private theorem prepare_after_miss (q c : SearchTape.Head)
    (rs : List Record) (r : Record) (tail : List In)
    (norm : ∀ a ∈ rs++[r], normalize a = a)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    execute tick (8*(rs.length+1)+3) (.coldPrep (start (responses (rs++[r])++tail)) q c) =
      (.coldCaller (.produce (.boot (encode (rs++[r]))) q c) tail,[]) := by
  let busy : Stream → Workflow := fun w => .coldPrep w q c
  let done : Stream → Workflow := fun w => .coldCaller (.produce (.boot w.right) q c) w.unread
  have H := lift_prepare busy done (fun _ => rfl) (hit_mark rs r tail norm fail pass) (by simp)
  have he : 8*(rs.length+1)+3 = (2*(4*(rs.length+1))+2)+1 := by omega
  rw [he,execute_add]
  change ((execute tick 1 (execute tick _ (busy _)).1).1,
    (execute tick _ (busy _)).2 ++ (execute tick 1 (execute tick _ (busy _)).1).2) = _
  rw [H]
  rfl

/-- After one physical miss, run the original preparation and producer with no second search. -/
theorem lookupFirst_cold (k : Nat) (s : List (Nat × List Bool)) (width : Nat → Nat)
    (qt : List Cell) (rs : List Record) (r : Record) (tail : List In)
    (hw : ∀ a ∈ s, width a.1 = a.2.length) (hm : k ∉ s.map Prod.fst)
    (norm : ∀ a ∈ rs++[r], normalize a = a)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    let m := SearchTape.ready (keyBits k) qt (pack id s)
    ∃ (digits : List Bool), UnaryIndexTape.value digits = rs.length+2 ∧
      ChargedSegment tick (lookupFirst m (start (responses (rs++[r])++tail)))
        (.coldCaller (.insert (InsertTape.finish (keyBits k) digits [] (pack id s))) tail)
        (((List.replicate rs.length false ++ [true]).map .flag) ++ (frame digits).map .payload)
        ((lookup (SearchTape.cmpCost width) k s).2+1+(8*(rs.length+1)+3)+
          ((10*rs.length+17)+ConductorCaller.frameTime (keyBits k) digits+
          (InsertTape.storeCost id k digits+InsertTape.readCost id k digits))) := by
  let m := SearchTape.ready (keyBits k) qt (pack id s)
  let a := start (responses (rs++[r])++tail)
  let l := (lookup (SearchTape.cmpCost width) k s).2+1
  let n := 8*(rs.length+1)+3
  have A : ChargedSegment tick (lookupFirst m a) (.coldPrep a m.query m.cache) [] l :=
    ⟨l,Nat.le_refl _,lookupFirst_miss id width k s qt a hw hm⟩
  have B : ChargedSegment tick (.coldPrep a m.query m.cache)
      (.coldCaller (.produce (.boot (encode (rs++[r]))) m.query m.cache) tail) [] n :=
    ⟨n,Nat.le_refl _,prepare_after_miss m.query m.cache rs r tail norm fail pass⟩
  obtain ⟨ds,hv,t,ht,F⟩ := ConductorCaller.build_insert_from_produce k (pack id s) qt rs r []
    fail pass
  rw [List.append_nil] at F
  have G := lift_owned_caller (fun z => .coldCaller z tail) (fun _ => rfl)
    (.produce (.boot (encode (rs++[r]))) m.query m.cache) t
  change execute ConductorCaller.tick t (.produce (.boot (encode (rs++[r]))) m.query m.cache) = _ at F
  rw [F] at G
  exact ⟨ds,hv,by simpa [l,n] using (A.join B).join ⟨t,ht,G⟩⟩

namespace LookupDraftSmoke
private def old : List (Nat × List Bool) := [(2,[false,true]),(3,[true,true])]
private def ready (k : Nat) := SearchTape.ready (keyBits k) [.mark] (pack id old)
private def tail : List In := [.stop,.bit false]
private def reject : Record := ⟨false,false,false,false⟩
private def accept : Record := ⟨true,true,true,true⟩
private def request := start (responses [reject,accept] ++ tail)

example : execute tick 32 (lookupFirst (ready 3) request) =
    (.warmDone (ready 3).query (ready 3).cache request,[.payload (some true),.payload (some true),.payload none]) := by rfl
example : execute tick 33 (lookupFirst (ready 3) request) =
    (.warmDone (ready 3).query (ready 3).cache request,[.payload (some true),.payload (some true),.payload none]) := by rfl
set_option maxRecDepth 4096 in
example : execute tick 124 (lookupFirst (ready 4) request) =
    (.coldCaller (.insert (InsertTape.finish (keyBits 4) [true,true] [] (pack id old))) tail,
     [.flag false,.flag true,.payload (some true),.payload (some true),.payload none]) := by rfl
end LookupDraftSmoke

end PrimeFieldSetupLedger.PredicateStream
