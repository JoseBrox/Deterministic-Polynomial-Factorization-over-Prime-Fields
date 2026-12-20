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

/-- Moving right from the marker passes the same ready physical tape to
the verified caller. There is no map, reverse, or copy in this handoff. -/
def tick : Workflow → Workflow × List Out
  | .preparing s c =>
    let z := delta s
    if z.mode = .ready then (.caller (.find c z.right),[]) else (.preparing z c,[])
  | .caller s =>
    let z := ConductorCaller.tick s
    (.caller z.1,z.2)

private theorem ready_stutters {s : Stream} (h : s.mode = .ready) (n : Nat) :
    execute streamTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,streamTick,delta,h,ih]

private theorem lift_preparing {s z : Stream} {n : Nat} (c : SearchTape.State)
    (H : execute streamTick n s = (z,[])) (nz : z.mode ≠ .ready) :
    execute tick n (.preparing s c) = (.preparing z c,[]) := by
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
    have hstep : tick (.preparing s c) = (.preparing (delta s) c,[]) := by simp [tick,nd]
    rw [execute.eq_2,hstep]
    simp [ih H nz]

private theorem move_to_caller {s : Stream} (c : SearchTape.State) (unread out : List In) (n : Nat)
    (H : execute streamTick n s = (⟨.onMark,unread,[],out⟩,[])) :
    execute tick (n+1) (.preparing s c) = (.caller (.find c out),[]) := by
  rw [execute_add,lift_preparing c H (by simp)]
  rfl

private theorem lift_caller (s : ConductorCaller.State) (n : Nat) :
    execute tick n (.caller s) =
      let z := execute ConductorCaller.tick n s
      (.caller z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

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

end PrimeFieldSetupLedger.PredicateStream
