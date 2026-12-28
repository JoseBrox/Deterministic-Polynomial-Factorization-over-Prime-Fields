import FactorizationAlgebra.PublicPrimeKeyPulse
import FactorizationAlgebra.PublicSerialIngress
import PrimeFieldFactorization.SetupPredicateStream
import PrimeFieldFactorization.SetupSharedSiteEndpoint
import PrimeFieldFactorization.SetupRawCandidateFirstComposite
import PrimeFieldFactorization.SetupSharedSiteEulerSeat
import PrimeFieldFactorization.ConductorPowerReclaim
import FactorizationAlgebra.SharedCMWitness

/-!
Private source-only candidate; not elaborated. The query has one
fixed, independent blank lane at serial startup. The measured gate
at the original large regular entrance loans the same modulus and
guide, then uses the existing lookup on the returned query. The
first cold or warm boundary stops this work: no CM payload, cold
builder, odd-prime scheduler, or cache consumer is implemented.

Base dependency for the exact key-pulse leaf:
a799b5bc5e290d5f5586586c084beb56bcdf86b32a277ecfa026ac3815c95b50
-/

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup

open PrimeFieldSetupLedger
open PublicHigherNormalizeRows (Row Fixed)
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicSerialIngress (HigherState serialShapeStart serialShapeTick)

abbrev Serial (C k : ℕ) := HigherState (PublicHigherDerivativeShapeJoin.State C k) k
abbrev Event := Sum Bool ConductorCaller.Out

/-- Already-owned lanes, not a decoded cache result. With no request,
the old serial controller continues and never opens the spare query. -/
structure Request where
  cache : SearchTape.Head
  park : PredicateStream.Stream

/-- Everything at the original gate except the two heads loaned to
the pulse. In particular there is no second copy of the modulus or
guide in the parked row. The real stride output is not the query. -/
structure Held (k : ℕ) where
  wire : WordHead
  strideOut : PackedHead
  live : Lanes
  degreeWidth : UnaryIndexTape.State
  modulusWidth : UnaryIndexTape.State
  board : WiredSchoolbookState k (Fin 6)
  roles : TapeRoles
  tapes : ThreeTapes
  multiplier : WordHead
  here : List Cell
  master : WordHead
  input : PackedHead
  output : PackedHead
  fixed : Fixed

private def hold {k : ℕ} (wire : WordHead) (r : Row)
    (out : PackedHead) (live : Lanes) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) : Held k :=
  ⟨wire,out,live,d,w,z,r.frame.roles,r.frame.tapes,r.frame.multiplier,r.frame.here,
    r.master,r.input,r.output,r.fixed⟩

private def originalGate {C k : ℕ} (h : Held k) (p : WordHead) (guide : List Cell) :
    Serial C k :=
  let r : Row := ⟨⟨h.roles,h.tapes,p,h.multiplier,guide,h.here⟩,
    h.master,h.input,h.output,h.fixed⟩
  let large : PublicHigherDerivativeRoute.State C k :=
    .large (.regular r h.strideOut) h.degreeWidth h.modulusWidth h.board
  .running h.wire (.prior (.prior (.prior (.prior large))) h.live)

/-- The next old row would advance the existing stride join.
Intercept only the measured large regular state, not the small
regular state or any symbolic recomputation of the cutoff. -/
private def take {C k : ℕ} : Serial C k → Option (Held k × WordHead × List Cell)
  | .running wire (.prior (.prior (.prior (.prior (.large (.regular r out) d w z)))) live) =>
      some (hold wire r out live d w z,r.frame.modulus,r.frame.left)
  | _ => none

inductive State (C k : ℕ) where
  | prior (s : Serial C k) (query : SearchTape.Head) (request : Option Request)
  | pulse (s : Held k) (request : Request) (work : PublicPrimeKeyPulse.State)
  | lookup (resume : Serial C k) (workflow : PredicateStream.Workflow)

/-- The only virgin query mount. No later mode clears or allocates it.
The optional Request carries an already-mounted dictionary and input
park, not a record claiming valid selected-site data. -/
def start {C k : ℕ} (wire : List Bool) (a b : BaseBitPair)
    (w : PublicHigherCutoffOperands.Work k) (request : Option Request := none) : State C k :=
  .prior (serialShapeStart wire a b w) ⟨[],[]⟩ request

def tick {C k : ℕ} (live : Lanes) : State C k → State C k × List Event
  | .prior s query none =>
      let q := serialShapeTick live s
      (.prior q.1 query none,q.2.map Sum.inl)
  | .prior s query (some request) =>
      match take s with
      | none =>
          let q := serialShapeTick live s
          (.prior q.1 query (some request),q.2.map Sum.inl)
      | some (held,p,guide) =>
          (.pulse held request ⟨.first,p,guide,query⟩,[])
  | .pulse held request work =>
      match work.mode with
      | .done =>
          let old : Serial C k := originalGate held work.source work.guide
          let search : SearchTape.State := ⟨.cmp true,work.query,request.cache⟩
          (.lookup old (PredicateStream.lookupFirst search request.park),[])
      | _ =>
          let a := PublicPrimeKeyPulse.tick work
          (.pulse held request a.1,a.2.map Sum.inl)
  | s@(.lookup old workflow) =>
      match workflow with
      | .lookup _ _ | .warmReturn _ _ =>
          let a := PredicateStream.tick workflow
          (.lookup old a.1,a.2.map Sum.inr)
      | _ => (s,[])

/-!
Checking/ownership plan:

* No-request projection is definitionally one old step with the
  same events in the left sum. Induct with execute.eq_1/eq_2 and
  List.map_append. A small or not-yet-classified requested state also
  delegates without reading the spare lanes.
* Use the exact serialShapeStart/serialShapeTick startup and the
  literal matched tag. The old guard/stride/rows shape maps .prior
  through four layers. The physical cutoff-to-stride theorem already
  supplies Origin, modulus word, and one existing stride admission row.
  Recover the pre-admission fence by cutting there (before_switch
  or a local one-row splice), not by running the measured cutoff again.
  Holding and returning the two pulse heads reconstructs originalGate
  exactly; the old stride admission row can still be paid once.
* Because the original Row is absent from Held while the source and
  guide are out on loan, the restoration uses actual returned heads.
  The prime identity comes from origin_reads and originRow, plus
  PublicPrimeKeyPulse.native_prime. Starting the lookup takes the
  literally returned query and original cache, not SearchTape.ready,
  keyBits, pack, or a duplicate source mount. The two explicit new
  switch rows add 2 to the native pulse clock 2L+4; no lookup tariff
  is included in that sum.
* In the lookup phase stop at the very first coldPrep, warmDone,
  or lookupBad. For warm use lookupFirst_hit (a cold/bad state cannot
  re-enter a warm path); for miss transport lookup_miss_exec's silent
  single comparison/read-free sweep to missSentinel and the existing
  one row into coldPrep, as in lookupFirst_miss. Do not copy
  prepare_after_miss or continue the per-r index producer. Under the
  original mounted dictionary hypotheses the warm clock is the
  existing comparison plus readCost; the miss is comparison plus 1.
  The warm frame is only a tagged event, not authenticated (a,u,t).
  ColdPrep merely returns untouched park and rewound q/cache.
  Resume is a parked old serial state in either case, not an
  execution of the old continuation or a new main driver result.
* This is eager on the measured large route when an actual Request
  is present. Deferring to the first accepted firstComputedSplit
  would avoid a query when all semantic jobs are singletons; there is
  no checked mounted DDF/accepted-F odd-CM demand edge at present.
  Do not invent that event or charge this as installation.
-/

open PublicNonmonicLinearOutput (wordCost)

variable {C k : ℕ}

/-- An absent request keeps the old driver and its ordered emissions, with
no query reads, writes or added selector rows. -/
theorem no_request_exact (live : Lanes) (n : ℕ) (s : Serial C k)
    (q : SearchTape.Head) :
    execute (tick live) n (.prior s q none) =
      let a := execute (serialShapeTick live) n s
      (.prior a.1 q none,a.2.map Sum.inl) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,tick,ih,List.map_append]

/-- The literal measured large inlet immediately before the old stride
admission, with its normalizer's actual row and all other owners. -/
def measuredGate (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) : Serial C k :=
  .running wire (.prior (.prior (.prior (.prior (.large (.regular r out) d w z)))) owner)

private theorem join_empty {S E : Type*} (step : S → S × List E)
    {a b c : S} {i j : ℕ} {es : List E}
    (A : execute step i a = (b,[])) (B : execute step j b = (c,es)) :
    execute step (i+j) a = (c,es) := by
  simp only [execute_add,A,B,List.nil_append]

private theorem restore_measuredGate (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) :
    originalGate (hold wire r out owner d w z) r.frame.modulus r.frame.left =
      measuredGate (C := C) wire r out owner d w z := by
  rcases r with ⟨⟨roles,tapes,p,mul,left,here⟩,master,input,output,fixed⟩
  rfl

/-- Proof-only remaining clock. It counts the saved pending bit and the
real separator row before rewind. In particular a successful pulse cannot
have been at its absorbing `.done` one tick early. -/
private def pulseLeft (s : PublicPrimeKeyPulse.State) : ℕ :=
  match s.mode with
  | .first | .copy _ => 2*s.source.rest.length+s.guide.length+1
  | .back => s.guide.length
  | .done | .bad => 0

private theorem pulse_bad_idle (s : PublicPrimeKeyPulse.State)
    (bad : s.mode = .bad) (n : ℕ) :
    execute PublicPrimeKeyPulse.tick n s = (s,[]) := by
  have E : PublicPrimeKeyPulse.tick s = (s,[]) := by
    simp only [PublicPrimeKeyPulse.tick,bad]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem pulse_left_step (s : PublicPrimeKeyPulse.State) (done : s.mode ≠ .done)
    (good : (PublicPrimeKeyPulse.tick s).1.mode ≠ .bad) :
    pulseLeft s = pulseLeft (PublicPrimeKeyPulse.tick s).1 + 1 := by
  rcases s with ⟨mode,⟨ps,rs⟩,guide,q⟩
  cases mode with
  | done => exact (done rfl).elim
  | bad => exact (good rfl).elim
  | first =>
    cases rs with
    | nil => cases E : q.cur <;> simp_all [PublicPrimeKeyPulse.tick]
    | cons b bs =>
      cases E : q.cur <;>
        simp_all [PublicPrimeKeyPulse.tick,pulseLeft,WordHead.advance]
      omega
  | copy pending =>
    cases rs with
    | nil =>
      cases E : q.cur <;> cases pending <;>
        simp_all [PublicPrimeKeyPulse.tick,pulseLeft]
    | cons b bs =>
      cases E : q.cur <;>
        simp_all [PublicPrimeKeyPulse.tick,pulseLeft,WordHead.advance]
      omega
  | back =>
    cases guide with
    | nil => exact (good rfl).elim
    | cons c cs =>
      cases c <;> cases cs <;> cases ps <;>
        simp_all [PublicPrimeKeyPulse.tick,pulseLeft]

private theorem pulse_live_step (live : Lanes) (holdRow : Held k) (req : Request)
    (s : PublicPrimeKeyPulse.State) (done : s.mode ≠ .done) :
    tick (C := C) live (.pulse holdRow req s) =
      let a := PublicPrimeKeyPulse.tick s
      (.pulse holdRow req a.1,a.2.map Sum.inl) := by
  cases h : s.mode <;> first | exact (done h).elim | simp only [tick,h]

private theorem pulse_lift (live : Lanes) (holdRow : Held k) (req : Request)
    {s z : PublicPrimeKeyPulse.State} {n : ℕ}
    (H : execute PublicPrimeKeyPulse.tick n s = (z,[])) (good : z.mode ≠ .bad)
    (cap : n ≤ pulseLeft s) :
    execute (tick (C := C) live) n (.pulse holdRow req s) = (.pulse holdRow req z,[]) := by
  induction n generalizing s with
  | zero =>
    have E : s = z := (Prod.mk.inj H).1
    subst s
    rfl
  | succ n ih =>
    have nd : s.mode ≠ .done := by
      intro hd
      simp only [pulseLeft,hd] at cap; omega
    cases T : PublicPrimeKeyPulse.tick s with
    | mk a u =>
      cases Q : execute PublicPrimeKeyPulse.tick n a with
      | mk b v =>
        have E : (b,u ++ v) = (z,([] : List Bool)) := by
          simpa only [execute.eq_2,T,Q] using H
        obtain ⟨hb,hu⟩ := Prod.mk.inj E
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hu
        subst b
        have na : a.mode ≠ .bad := by
          intro ba
          rw [pulse_bad_idle a ba n] at Q
          exact good ((Prod.mk.inj Q).1 ▸ ba)
        have drop : pulseLeft s = pulseLeft a + 1 := by
          have ha : (PublicPrimeKeyPulse.tick s).1.mode ≠ .bad := by
            simpa only [T] using na
          simpa only [T] using pulse_left_step s nd ha
        have R := ih Q (by omega)
        have step : tick (C := C) live (.pulse holdRow req s) = (.pulse holdRow req a,[]) := by
          simpa only [T,List.map_nil] using pulse_live_step (C := C) live holdRow req s nd
        simp only [execute.eq_2,step,R,List.nil_append]

/-- Native pulse plus the actual request admission and lookup-entry rows.
No lookup tick is included. -/
def primeGateCost (p : ℕ) : ℕ :=
  1+wordCost (PublicNonmonicPowerIngress.mountedWidth p)+1

/-- Uses the original normalized row's modulus and left guide. The request
already owns its cache and parked stream; neither is prepared by this
segment. The literal returned query, not a reconstruction, enters lookup. -/
theorem mounted_prime_lookup_start {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (live owner : Lanes) (wire : WordHead) (r : Row) (out : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (H : PublicHigherDerivativeRoute.Origin pre lead e r)
    (req : Request) (old : List FrontHitTape.Cell) :
    let s := measuredGate (C := C) wire r out owner d w z
    let m := SearchTape.ready (FrontHitTape.keyBits p) [] old
    execute (tick live) (primeGateCost p) (.prior s ⟨[],[]⟩ (some req)) =
      (.lookup s (PredicateStream.lookupFirst ⟨.cmp true,m.query,req.cache⟩ req.park),[]) := by
  intro s m
  let holdRow := hold wire r out owner d w z
  let a : PublicPrimeKeyPulse.State := ⟨.first,r.frame.modulus,r.frame.left,⟨[],[]⟩⟩
  let b : PublicPrimeKeyPulse.State := ⟨.done,r.frame.modulus,r.frame.left,m.query⟩
  let t := wordCost (PublicNonmonicPowerIngress.mountedWidth p)
  have hm := (PublicHigherDerivativeRoute.origin_reads pre lead e r H).1
  have guide : r.frame.left = [.start] := by
    obtain ⟨l,last,master,rfl,_,_,_⟩ := H
    rfl
  have E : execute PublicPrimeKeyPulse.tick t a = (b,[]) := by
    simpa only [t,a,b,m,hm,guide] using PublicPrimeKeyPulse.native_prime p hp old
  have cap : t ≤ pulseLeft a := by
    simp only [t,a,hm,guide,pulseLeft,canonicalBits_length,wordCost,List.length_cons,
      List.length_nil]
    omega
  have A : execute (tick live) 1 (.prior s ⟨[],[]⟩ (some req)) =
      (.pulse holdRow req a,[]) := rfl
  have B := pulse_lift (C := C) live holdRow req E
    (by intro bad; cases bad) cap
  have restore : originalGate (C := C) holdRow r.frame.modulus r.frame.left = s :=
    restore_measuredGate wire r out owner d w z
  have D : execute (tick live) 1 (.pulse holdRow req b) =
      (.lookup s (PredicateStream.lookupFirst ⟨.cmp true,m.query,req.cache⟩ req.park),[]) := by
    change (State.lookup (originalGate (C := C) holdRow r.frame.modulus r.frame.left)
      (PredicateStream.lookupFirst ⟨.cmp true,m.query,req.cache⟩ req.park),[]) = _
    rw [restore]
  change execute (tick live) ((1+t)+1) _ = _
  exact join_empty _ (join_empty _ A B) D

/-- The autonomous preparation and caller families cannot enter the
lookup family. The gate clamps the actual miss at cold entry. -/
private def uncold : PredicateStream.Workflow → Prop
  | .preparing _ _ | .caller _ | .coldPrep _ _ _ | .coldCaller _ _ => False
  | _ => True

private theorem uncold_predecessor (a : PredicateStream.Workflow)
    (h : uncold (PredicateStream.tick a).1) : uncold a := by
  cases a with
  | preparing s c =>
    let z := PredicateStream.delta s
    change uncold
      ((if z.mode = .ready then
          PredicateStream.Workflow.caller (.find c z.right)
        else .preparing z c),([] : List ConductorCaller.Out)).1 at h
    split at h <;> exact h
  | caller s => exact h
  | coldPrep s q c =>
    let z := PredicateStream.delta s
    change uncold
      ((if z.mode = .ready then
          PredicateStream.Workflow.coldCaller (.produce (.boot z.right) q c) z.unread
        else .coldPrep z q c),([] : List ConductorCaller.Out)).1 at h
    split at h <;> exact h
  | coldCaller s tail => exact h
  | _ => trivial

private theorem lookup_noncold_step (live : Lanes) (old : Serial C k)
    (a : PredicateStream.Workflow) (h : uncold a) :
    tick live (.lookup old a) =
      let b := PredicateStream.tick a
      (.lookup old b.1,b.2.map Sum.inr) := by
  cases a <;> first | exact h.elim | rfl

private theorem lookup_noncold_run (live : Lanes) (old : Serial C k)
    {a b : PredicateStream.Workflow} {n : ℕ} {es : List ConductorCaller.Out}
    (E : execute PredicateStream.tick n a = (b,es)) (hb : uncold b) :
    execute (tick live) n (.lookup old a) = (.lookup old b,es.map Sum.inr) := by
  induction n generalizing a es with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
    rfl
  | succ n ih =>
    cases T : PredicateStream.tick a with
    | mk c u =>
      cases Q : execute PredicateStream.tick n c with
      | mk d v =>
        have E' : (d,u ++ v) = (b,es) := by
          simpa only [execute.eq_2,T,Q] using E
        obtain ⟨hd,hes⟩ := Prod.mk.inj E'
        subst d
        have hc : uncold c := by
          have backwards (s : PredicateStream.Workflow) (j : ℕ) :
              uncold (execute PredicateStream.tick j s).1 → uncold s := by
            induction j generalizing s with
            | zero => exact fun h => h
            | succ j ih =>
              exact fun h => uncold_predecessor s (ih (PredicateStream.tick s).1 h)
          apply backwards c n
          simpa only [Q] using hb
        have ha : uncold a := uncold_predecessor a (by simpa only [T] using hc)
        have S : tick live (.lookup old a) = (.lookup old c,u.map Sum.inr) := by
          simpa only [T] using lookup_noncold_step live old a ha
        rw [execute.eq_2,S]
        change ((execute (tick live) n (.lookup old c)).1,
          u.map Sum.inr ++ (execute (tick live) n (.lookup old c)).2) = _
        rw [ih Q,← hes,List.map_append]

private theorem search_stopped (s : SearchTape.State)
    (h : s.phase = .missReady ∨ s.phase = .reject) (n : ℕ) :
    execute SearchTape.tick n s = (s,[]) := by
  have E : SearchTape.tick s = (s,[]) := by
    rcases h with e|e <;> simp only [SearchTape.tick,e]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

/-- Embed the existing silent miss prefix, ending *on* the actual cache
sentinel. No warm/cold handoff can have happened within that prefix:
the two absorbing search phases are excluded by its exact endpoint. -/
private theorem quiet_lookup_run (live : Lanes) (old : Serial C k)
    (park : PredicateStream.Stream) {a b : SearchTape.State} {n : ℕ}
    (E : execute SearchTape.tick n a = (b,[]))
    (bm : b.phase ≠ .missReady) (br : b.phase ≠ .reject) :
    execute (tick live) n (.lookup old (.lookup a park)) =
      (.lookup old (.lookup b park),[]) := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := (Prod.mk.inj E).1
    subst a
    rfl
  | succ n ih =>
    cases T : SearchTape.tick a with
    | mk c u =>
      cases Q : execute SearchTape.tick n c with
      | mk d v =>
        have E' : (d,u ++ v) = (b,([] : List (Option Bool))) := by
          simpa only [execute.eq_2,T,Q] using E
        obtain ⟨hd,hu⟩ := Prod.mk.inj E'
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hu
        subst d
        have safe (h : c.phase = .missReady ∨ c.phase = .reject) : False := by
          rw [search_stopped c h n] at Q
          rcases h with h|h
          · exact bm ((Prod.mk.inj Q).1 ▸ h)
          · exact br ((Prod.mk.inj Q).1 ▸ h)
        have S : tick live (.lookup old (.lookup a park)) = (.lookup old (.lookup c park),[]) := by
          have cm : c.phase ≠ .missReady := fun h => safe (Or.inl h)
          have cr : c.phase ≠ .reject := fun h => safe (Or.inr h)
          simp [tick,PredicateStream.tick,T,cm,cr]
        simp only [execute.eq_2,S,ih Q,List.nil_append]

variable {V : Type*}

/-- Paid lookup followed by the real warm return. The installed record
and its width are existing authenticated data, not outputs of setup. -/
theorem mounted_prime_lookup_hit {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (live owner : Lanes) (wire : WordHead) (r : Row) (out : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (H : PublicHigherDerivativeRoute.Origin pre lead e r)
    (req : Request) (enc : V → List Bool) (width : ℕ → ℕ)
    (records : List (ℕ × V)) (v : V)
    (hw : ∀ a ∈ records, width a.1 = (enc a.2).length)
    (found : (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).1 = some v)
    (mounted : req.cache =
      (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).cache) :
    let s := measuredGate (C := C) wire r out owner d w z
    let m := SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)
    let t := (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).2 +
      SearchTape.readCost enc p v
    execute (tick live) (primeGateCost p+t) (.prior s ⟨[],[]⟩ (some req)) =
      (.lookup s (.warmDone m.query req.cache req.park),
        ((FrontHitTape.frame (enc v)).map ConductorCaller.Out.payload).map Sum.inr) := by
  intro s m t
  have A := mounted_prime_lookup_start (C := C) hp live owner wire r out d w z
    pre lead e H req (FrontHitTape.pack enc records)
  change req.cache = m.cache at mounted
  have ready : (⟨.cmp true,m.query,req.cache⟩ : SearchTape.State) = m := by
    simp only [mounted, m, SearchTape.ready]
  change execute (tick live) (primeGateCost p) (.prior s ⟨[],[]⟩ (some req)) =
    (.lookup s (PredicateStream.lookupFirst ⟨.cmp true,m.query,req.cache⟩ req.park),[]) at A
  rw [ready] at A
  have B := PredicateStream.lookupFirst_hit enc width p records v [] req.park hw found
  have lift := lookup_noncold_run live s B (by trivial)
  change execute (tick live) t (.lookup s (PredicateStream.lookupFirst m req.park)) =
    (.lookup s (.warmDone m.query m.cache req.park),
      ((FrontHitTape.frame (enc v)).map ConductorCaller.Out.payload).map Sum.inr) at lift
  simpa only [mounted] using join_empty _ A lift

/-- The charged miss stops before any read of the parked predicate stream.
The one terminal row steps right of the original cache sentinel. -/
theorem mounted_prime_lookup_miss {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (live owner : Lanes) (wire : WordHead) (r : Row) (out : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (H : PublicHigherDerivativeRoute.Origin pre lead e r)
    (req : Request) (enc : V → List Bool) (width : ℕ → ℕ)
    (records : List (ℕ × V))
    (hw : ∀ a ∈ records, width a.1 = (enc a.2).length)
    (absent : p ∉ records.map Prod.fst)
    (mounted : req.cache =
      (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).cache) :
    let s := measuredGate (C := C) wire r out owner d w z
    let m := SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)
    let t := (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).2
    execute (tick live) ((primeGateCost p+t)+1) (.prior s ⟨[],[]⟩ (some req)) =
      (.lookup s (.coldPrep req.park m.query req.cache),[]) := by
  intro s m t
  let miss := SearchTape.missSentinel (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)
  have A := mounted_prime_lookup_start (C := C) hp live owner wire r out d w z
    pre lead e H req (FrontHitTape.pack enc records)
  change req.cache = m.cache at mounted
  have ready : (⟨.cmp true,m.query,req.cache⟩ : SearchTape.State) = m := by
    simp only [mounted, m, SearchTape.ready]
  change execute (tick live) (primeGateCost p) (.prior s ⟨[],[]⟩ (some req)) =
    (.lookup s (PredicateStream.lookupFirst ⟨.cmp true,m.query,req.cache⟩ req.park),[]) at A
  rw [ready] at A
  have B : execute SearchTape.tick t m = (miss,[]) :=
    SearchTape.lookup_miss_exec enc width p records [] hw absent
  have Q := quiet_lookup_run live s req.park B
    (by change SearchTape.Phase.missBack ≠ .missReady; decide)
    (by change SearchTape.Phase.missBack ≠ .reject; decide)
  have D : execute (tick live) 1 (.lookup s (.lookup miss req.park)) =
      (.lookup s (.coldPrep req.park m.query m.cache),[]) := rfl
  change execute (tick live) ((primeGateCost p+t)+1) _ = _
  simpa only [mounted] using join_empty _ (join_empty _ A Q) D

/-- Logical coverage needed for the eventual first-hit theorem, not an
assumption of the tape writer. The proof from the retained Dirichlet-GRH
estimate must select a fixed k and discharge this for admitted p. -/
def SharedWindowAvailable (k p : Nat) : Prop :=
  ∃ a : Nat, 4 ≤ a ∧
    a ≤ 2^(k+3)*(PublicNonmonicPowerIngress.mountedWidth p)^2 ∧
    PrimeFieldFactorization.SharedCMWitness.eligible p a

/-- Only the counter/endpoint/trial writer phase is new. The sole live
width cursor stays in the original serial continuation; no destination
or computed endpoint is extracted from the still unopened reply park. -/
structure ColdEndpoint (C k k₀ : Nat) where
  old : Serial C k
  replyPark : PredicateStream.Stream
  query : SearchTape.Head
  cache : SearchTape.Head
  work : SharedSiteEndpoint.Job k₀

/-- An optional cold-only admission to use as one real selector row.
The blank hardware comes from the original startup reservation, not
from this selector. All other states return none and keep old behavior. -/
def beginColdEndpoint {C k k₀ : Nat} (s : State C k) (dst : SharedSiteEndpoint.Blank) :
    Option (ColdEndpoint C k k₀) :=
  match s with
  | .lookup old (.coldPrep park q c) =>
    match take old with
    | some _ => some ⟨old,park,q,c,.boot dst⟩
    | none => none
  | _ => none

/-- The selected original width slot is moved by the same local tick.
Reconstructing the other fields does not mount a different width head
or run any serial, lookup, response, trial or Euler step. -/
def coldEndpointTick {C k k₀ : Nat} (s : ColdEndpoint C k k₀) :
    ColdEndpoint C k k₀ × List Bool :=
  match take s.old with
  | none => (s,[])
  | some (h,p,g) =>
    let z := SharedSiteEndpoint.tick ⟨h.modulusWidth,s.work⟩
    (⟨originalGate {h with modulusWidth := z.1.width} p g,
      s.replyPark,s.query,s.cache,z.1.job⟩,z.2)

variable {k₀ : Nat}

/-- Literal post-miss admission. Its width and p are those of the old
serialized measured gate, and the two already-rewound dictionary
heads and response park are exactly the ones at that fence. -/
theorem begin_measured_miss (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q c : SearchTape.Head) (dst : SharedSiteEndpoint.Blank) :
    let old := measuredGate (C := C) wire r out owner d w z
    beginColdEndpoint (.lookup old (.coldPrep park q c)) dst =
      some (⟨old,park,q,c,.boot dst⟩ : ColdEndpoint C k k₀) := by
  rfl

private theorem cold_step_on_measured (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q c : SearchTape.Head) (job : SharedSiteEndpoint.Job k₀) :
    coldEndpointTick (⟨measuredGate wire r out owner d w z,park,q,c,job⟩ : ColdEndpoint C k k₀) =
      let a := SharedSiteEndpoint.tick ⟨w,job⟩
      (⟨measuredGate wire r out owner d a.1.width z,park,q,c,a.1.job⟩,a.2) := by
  rcases r with ⟨⟨roles,tapes,p,mul,left,here⟩,master,input,output,fixed⟩
  rfl

private theorem cold_run_on_measured (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q c : SearchTape.Head) (job : SharedSiteEndpoint.Job k₀)
    (n : Nat) :
    execute coldEndpointTick n
      (⟨measuredGate wire r out owner d w z,park,q,c,job⟩ : ColdEndpoint C k k₀) =
      let a := execute SharedSiteEndpoint.tick n ⟨w,job⟩
      (⟨measuredGate wire r out owner d a.1.width z,park,q,c,a.1.job⟩,a.2) := by
  induction n generalizing w job with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,cold_step_on_measured,ih]

/-- From the existing measured miss, perform only the endpoint writer.
The original serial state, query, cache and predicate park are literal
unchanged owners at the old width cursor. This is not a trial launch,
a choice of site, or a full-interval execution. -/
theorem cold_measured_endpoint (wire : WordHead) (r : Row) (out : PackedHead)
    (owner : Lanes) (d : UnaryIndexTape.State) (bs : List Bool) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q c : SearchTape.Head) (dst : SharedSiteEndpoint.Blank) :
    let old := measuredGate (C := C) wire r out owner d (UnaryIndexTape.ready [] bs) z
    let size := SharedSiteEndpoint.span k₀ bs.length
    let bound := SharedSiteEndpoint.bound k₀ bs.length
    execute coldEndpointTick (3*bs.length+k₀+8)
      (⟨old,park,q,c,.boot dst⟩ : ColdEndpoint C k k₀) =
      (⟨old,park,q,c,.ready
        (RawCandidateCounter.amount size 4 (bound+1) dst.counterSuffix [])
        (RawCandidateTrial.DivisorPorts.two size dst.trialSuffix)⟩,[]) := by
  intro old size bound
  change execute coldEndpointTick (3*bs.length+k₀+8)
    (⟨measuredGate wire r out owner d (UnaryIndexTape.ready [] bs) z,park,q,c,.boot dst⟩ :
      ColdEndpoint C k k₀) = _
  rw [cold_run_on_measured,SharedSiteEndpoint.mounted_endpoint]

/-- Everything outside the one candidate loop is parked at the actual
large miss; in particular this is not a second predicate writer. -/
private structure FirstRetryHeld (C k : Nat) where
  old : Serial C k
  replyPark : PredicateStream.Stream
  query : SearchTape.Head
  cache : SearchTape.Head

private def ColdEndpoint.retryHeld (s : ColdEndpoint C k k₀) : FirstRetryHeld C k :=
  ⟨s.old, s.replyPark, s.query, s.cache⟩

private structure FirstRetryPorts where
  lower : EraseHead Bool
  opposed : EraseHead Bool
  divisor : RawCandidateTrial.DivisorPorts

private inductive FirstRetryVisit where
  | first | next

/-- Only the original trial on 4 is driven here. After the one genuine
reclaim the second word is driven all the way to its original trial
inlet, then kept unopened. A general false loop would need to restore
the trial divisor to 2, not just reset its residue columns. -/
private inductive FirstRetryWork (C k k₀ : Nat) where
  | author (s : ColdEndpoint C k k₀) (lower opposed : EraseHead Bool)
  | form (h : FirstRetryHeld C k) (s : RawCandidateCounter.State)
      (ports : FirstRetryPorts) (visit : FirstRetryVisit)
  | rewind (h : FirstRetryHeld C k) (s : RawCandidateCounter.State)
      (ports : FirstRetryPorts) (visit : FirstRetryVisit)
  | checking (h : FirstRetryHeld C k) (i : RawCandidateFirstComposite.Inc)
      (s : RawCandidateTrial.State)
  | reclaim (h : FirstRetryHeld C k) (s : RawCandidateFirstComposite.State)
  | nextTrial (h : FirstRetryHeld C k) (i : RawCandidateFirstComposite.Inc)
      (s : RawCandidateTrial.State)

private def firstRetryWorkTick : FirstRetryWork C k k₀ → FirstRetryWork C k k₀
  | .author s lower opposed =>
    match s.work with
    | .ready writer divisor =>
      .form s.retryHeld writer ⟨lower, opposed, divisor⟩ .first
    | _ => .author (coldEndpointTick s).1 lower opposed
  | .form h (.increment pending written) ports visit =>
    .rewind h (.outputBack pending written []) ports visit
  | .form h s ports visit => .form h (RawCandidateCounter.tick s).1 ports visit
  | a@(.rewind h (.ready pending packet) ports visit) =>
    match pending.mode, ports.lower, ports.opposed with
    | .scan true true, ⟨.ready, [], []⟩, ⟨.ready, [], []⟩ =>
      let t : RawCandidateTrial.State :=
        .fanout (.loading ⟨[], packet⟩ ports.lower.past []) ⟨ports.opposed.rest⟩ ports.divisor
      match visit with
      | .first => .checking h pending t
      | .next => .nextTrial h pending t
    | _, _, _ => a
  | .rewind h s ports visit => .rewind h (RawCandidateCounter.tick s).1 ports visit
  | .checking h pending s =>
    match s with
    | .testing _ _ (.done false _ _ _ _) =>
      .reclaim h (RawCandidateFirstComposite.tick (.rejected pending s)).1
    | _ => .checking h pending (RawCandidateTrial.tick s).1
  | .reclaim h s =>
    match (RawCandidateFirstComposite.tick s).1 with
    | .next port => .form h port.writer ⟨port.lower, port.opposed, port.divisor⟩ .next
    | r => .reclaim h r
  | a@(.nextTrial _ _ _) => a

/-- Opt-in caller over the original serial gate. No query or cold head is
re-mounted when the lookup finishes. These logical work heads are
independent startup reservations, not extra serialized input fields. -/
inductive FirstRetryState (C k k₀ : Nat) where
  | prior (s : State C k) (dst : SharedSiteEndpoint.Blank)
      (lower opposed : EraseHead Bool)
  | active (s : FirstRetryWork C k k₀)
  | resume (h : FirstRetryHeld C k) (i : RawCandidateCounter.Inc)
      (s : RawCandidateTrial.State)

/-- A live retry request can only lend the already rewound framed trial
from the actual held ready state. The original controller charges the
subsequent resume row; this selection writes no tape. -/
def requestHeldRetry : FirstRetryState C k k₀ → Option (FirstRetryState C k k₀)
  | .active (.nextTrial h i s) => some (.resume h i s)
  | _ => none

/-- Reserve the two trial fan-out lanes at the original ingress, not
during either trial admission. The endpoint reservation also owns the
original blank raw frame lane. -/
def startFirstRetry (wire : List Bool) (a b : BaseBitPair)
    (w : PublicHigherCutoffOperands.Work k) (request : Option Request)
    (dst : SharedSiteEndpoint.Blank) : FirstRetryState C k k₀ :=
  .prior (start wire a b w request) dst ⟨.ready, [], []⟩ ⟨.ready, [], []⟩

/-- At the actual cold owner only, open the original endpoint author.
Before that fence the old serial/lookup controller and external events
are unchanged. The trial's own lower flag is internal control data,
not a public factor or conductor reply. -/
def firstRetryTick (live : Lanes) : FirstRetryState C k k₀ → FirstRetryState C k k₀ × List Event
  | .prior s dst lower opposed =>
    match beginColdEndpoint s dst with
    | some e => (.active (.author e lower opposed), [])
    | none =>
      let z := tick live s
      (.prior z.1 dst lower opposed, z.2)
  | .active s => (.active (firstRetryWorkTick s), [])
  | .resume h i s => (.active (.checking h i s), [])

/-- One selector/the original physical transition, never a proof-side
state replacement. -/
private theorem retry_one (live : Lanes) {s z : FirstRetryState C k k₀}
    (E : firstRetryTick live s = (z, [])) :
    ChargedSegment (firstRetryTick live) s z [] 1 :=
  ⟨1, Nat.le_refl _, by simp only [execute.eq_2, E, execute.eq_1, List.nil_append]⟩

/-- Follow just to the old absorbing boundary, before taking its new
selector. The proof uses the real local steps, not an equality after
the selector or a padded clock. -/
private theorem retry_before {S E W F : Type} (step : W → W × List F) (f : S → S × List E)
    (ready : S → Bool) (wrap : S → W)
    (idle : ∀ s, ready s = true → (f s).1 = s)
    (go : ∀ s, ready s = false → step (wrap s) = (wrap (f s).1, []))
    (s z : S) (n : Nat) (R : (execute f n s).1 = z) :
    ChargedSegment step (wrap s) (wrap z) [] n := by
  induction n generalizing s with
  | zero =>
    change s = z at R
    subst z
    exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    cases K : ready s with
    | true =>
      have stay (j : Nat) : (execute f j s).1 = s := by
        induction j with
        | zero => rfl
        | succ j ih' => simpa only [execute.eq_2, idle s K] using ih'
      rw [stay] at R
      subst z
      exact ⟨0, Nat.zero_le _, rfl⟩
    | false =>
      change (execute f n (f s).1).1 = z at R
      obtain ⟨j, hj, J⟩ := ih _ R
      exact ⟨j+1, by omega, by simp only [execute.eq_2, go s K, J, List.nil_append]⟩

private def retryBlank : EraseHead Bool := ⟨.ready, [], []⟩
private def retryPorts (d : RawCandidateTrial.DivisorPorts) : FirstRetryPorts :=
  ⟨retryBlank, retryBlank, d⟩

private def retryPending (w a b : Nat) (tail : List Cell) : RawCandidateCounter.Inc :=
  ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w b)
    [.start] (RawCandidateCounter.rowsAt w a tail)

private def retryTrial (w a : Nat) (d : RawCandidateTrial.DivisorPorts) : RawCandidateTrial.State :=
  RawCandidateTrial.start ⟨[], RawCandidateLower.frame (canonicalBits w a)⟩ [] d

private def retryAdmitted (h : FirstRetryHeld C k) (v : FirstRetryVisit)
    (i : RawCandidateCounter.Inc) (t : RawCandidateTrial.State) : FirstRetryWork C k k₀ :=
  match v with
  | .first => .checking h i t
  | .next => .nextTrial h i t

private def retryFrameCost (w : Nat) : Nat := (2*w+2)+1+(w+3)+1
private def retryTrialCost (w : Nat) : Nat :=
  ((2*w+4)+(w+1))+(ConductorRemainderTape.cost w w+1)
private def retryRestoreCost (w : Nat) : Nat := 1+((2*w+2)+1)
def sameOwnerFirstRetryCost (w : Nat) : Nat :=
  ((retryFrameCost w + retryTrialCost w) + retryRestoreCost w) + retryFrameCost w

private theorem retry_frame (live : Lanes) (h : FirstRetryHeld C k) (v : FirstRetryVisit)
    (w a b : Nat) (tail : List Cell) (d : RawCandidateTrial.DivisorPorts) :
    ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.active (.form h (RawCandidateCounter.amount w a b tail []) (retryPorts d) v))
      (.active (retryAdmitted h v (retryPending w a b tail) (retryTrial w a d)))
      [] (retryFrameCost w) := by
  let step := firstRetryTick (C := C) (k := k) (k₀ := k₀) live
  let i := retryPending w a b tail
  let f := RawCandidateLower.frame (canonicalBits w a)
  let d' := retryPorts d
  let form (s : RawCandidateCounter.State) : FirstRetryState C k k₀ := .active (.form h s d' v)
  let rewind (s : RawCandidateCounter.State) : FirstRetryState C k k₀ := .active (.rewind h s d' v)
  have A : ChargedSegment step (form (RawCandidateCounter.amount w a b tail []))
      (form (.increment i f.reverse)) [] (2*w+2) :=
    ⟨_, Nat.le_refl _, by
      simpa only [retryPending, i, f, List.append_nil] using
        RawCandidateCounter.one_frame_lift step form (by intros; rfl) (by intros; rfl) w a b tail []⟩
  have B : ChargedSegment step (form (.increment i f.reverse))
      (rewind (.outputBack i f.reverse [])) [] 1 := retry_one live rfl
  have W : f.length = w+2 := by simp [f, RawCandidateLower.frame, canonicalBits, encode_length]
  have C' : ChargedSegment step (rewind (.outputBack i f.reverse []))
      (rewind (.ready i f)) [] (w+3) :=
    ⟨_, Nat.le_refl _, by
      simpa only [List.length_reverse, W, List.reverse_reverse, List.append_nil] using
        RawCandidateCounter.output_rewind_lift step rewind (by intros; rfl) i f.reverse []⟩
  have D : ChargedSegment step (rewind (.ready i f))
      (.active (retryAdmitted h v i (retryTrial w a d))) [] 1 :=
    retry_one live (by cases v <;> rfl)
  simpa only [retryFrameCost, List.nil_append] using ((A.join B).join C').join D

private def trialFalse : RawCandidateTrial.State → Bool
  | .testing _ _ (.done false _ _ _ _) => true
  | _ => false

private theorem trial_false_idle (s : RawCandidateTrial.State) (H : trialFalse s = true) :
    (RawCandidateTrial.tick s).1 = s := by
  cases s with
  | testing g c t =>
    cases t with
    | done => rfl
    | division | increment => cases H
  | fanout | lower | refused | malformed => cases H

private theorem retry_check_step (live : Lanes) (h : FirstRetryHeld C k)
    (i : RawCandidateCounter.Inc) (s : RawCandidateTrial.State) (H : trialFalse s = false) :
    firstRetryTick live (.active (.checking h i s) : FirstRetryState C k k₀) =
      (.active (.checking h i (RawCandidateTrial.tick s).1), []) := by
  cases s with
  | testing g c t =>
    cases t with
    | done b qp qr l r => cases b <;> first | rfl | cases H
    | division | increment => rfl
  | fanout | lower | refused | malformed => rfl

private def retryReclaimView (h : FirstRetryHeld C k) :
    RawCandidateFirstComposite.State → FirstRetryState C k k₀
  | .next port => .active (.form h port.writer ⟨port.lower, port.opposed, port.divisor⟩ .next)
  | r => .active (.reclaim h r)

private def retryReclaimed : RawCandidateFirstComposite.State → Bool
  | .next _ => true
  | _ => false

/-- Consume exactly one realised false trial with its literal spent
heads. The physical caller's old frame writer is paid only for a+1. -/
private theorem retry_checking_false (live : Lanes) (h : FirstRetryHeld C k)
    (w a b : Nat) (counterTail trialTail : List Cell) (rows : List Digit)
    (W : 2≤w) (size : rows.length=w) (hb : a+1<b) (fit : b<2^w) (cost : Nat)
    (trial : ChargedSegment RawCandidateTrial.tick
      (retryTrial w a (RawCandidateTrial.DivisorPorts.two w trialTail))
      (RawCandidateFirstComposite.falseAt w a rows trialTail) [.lower true] cost) :
    ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.active (.checking h (retryPending w a b counterTail)
        (retryTrial w a (RawCandidateTrial.DivisorPorts.two w trialTail))))
      (.active (.nextTrial h (retryPending w (a+1) b counterTail)
        (retryTrial w (a+1) (RawCandidateTrial.DivisorPorts.two w trialTail))))
      [] ((cost+retryRestoreCost w)+retryFrameCost w) := by
  let d := RawCandidateTrial.DivisorPorts.two w trialTail
  let i := retryPending w a b counterTail
  let z := RawCandidateFirstComposite.falseAt w a rows trialTail
  obtain ⟨j,jFit,reached⟩ := trial
  have reached' : (execute RawCandidateTrial.tick j (retryTrial w a d)).1=z :=
    congrArg Prod.fst reached
  have J := retry_before (firstRetryTick live) RawCandidateTrial.tick trialFalse
    (fun s => (.active (.checking h i s) : FirstRetryState C k k₀))
    trial_false_idle (retry_check_step live h i) _ _ _ reached'
  obtain ⟨j',j'Fit,tested⟩ := J
  have B : ChargedSegment (firstRetryTick live)
      (.active (.checking h i (retryTrial w a d))) (.active (.checking h i z)) [] cost :=
    ⟨j',Nat.le_trans j'Fit jFit,tested⟩
  let rejected := RawCandidateFirstComposite.State.rejected i z
  let entered := (RawCandidateFirstComposite.tick rejected).1
  let port := RawCandidateFirstComposite.nextPort w (a+1) b counterTail trialTail
  have release : ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.active (.checking h i z)) (retryReclaimView h entered) [] 1 :=
    retry_one live rfl
  have old := RawCandidateFirstComposite.reuse_false_on_next w a b counterTail trialTail rows
    size W hb fit
  have finish : (execute RawCandidateFirstComposite.tick ((2*w+2)+1) entered).1 = .next port :=
    congrArg Prod.fst old
  have oneReclaim (s : RawCandidateFirstComposite.State) :
      firstRetryTick (k₀ := k₀) live (.active (.reclaim h s)) =
        (retryReclaimView h (RawCandidateFirstComposite.tick s).1, []) := by
    change (FirstRetryState.active (C := C) (k := k) (k₀ := k₀)
      (match (RawCandidateFirstComposite.tick s).1 with
      | .next q => .form h q.writer ⟨q.lower, q.opposed, q.divisor⟩ .next
      | r => .reclaim h r), []) = _
    cases (RawCandidateFirstComposite.tick s).1 <;> rfl
  have R := retry_before (firstRetryTick (k₀ := k₀) live)
    RawCandidateFirstComposite.tick retryReclaimed (retryReclaimView h)
    (by intro s H; cases s <;> first | rfl | cases H)
    (by intro s H; cases s <;> first | exact oneReclaim _ | cases H)
    _ _ _ finish
  have C' : ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.active (.checking h i z))
      (.active (.form h (RawCandidateCounter.amount w (a+1) b counterTail []) (retryPorts d) .next))
      [] (retryRestoreCost w) := by
    simpa only [retryRestoreCost,retryReclaimView,port,RawCandidateFirstComposite.nextPort,
      retryPorts,retryBlank,d,List.nil_append] using release.join R
  have D := retry_frame (k₀ := k₀) live h .next w (a+1) b counterTail d
  change ChargedSegment (firstRetryTick live) _ (.active (.nextTrial h _ _)) [] _ at D
  simpa only [List.nil_append] using (B.join C').join D

private theorem retry_mounted (live : Lanes) (h : FirstRetryHeld C k)
    (w b : Nat) (counterTail trialTail : List Cell)
    (W : 2 ≤ w) (hb : 5 < b) (fit : b < 2^w) :
    ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.active (.form h (RawCandidateCounter.amount w 4 b counterTail [])
        (retryPorts (RawCandidateTrial.DivisorPorts.two w trialTail)) .first))
      (.active (.nextTrial h (retryPending w 5 b counterTail)
        (retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w trialTail))))
      [] (sameOwnerFirstRetryCost w) := by
  let d := RawCandidateTrial.DivisorPorts.two w trialTail
  have A := retry_frame (k₀ := k₀) live h .first w 4 b counterTail d
  obtain ⟨rows,size,_,H⟩ := RawCandidateTrial.loaded_four_false w trialTail (by omega)
  have B := retry_checking_false (k₀ := k₀) live h w 4 b counterTail trialTail rows W size hb fit
    (retryTrialCost w) H
  simpa only [sameOwnerFirstRetryCost,List.nil_append,Nat.add_assoc] using A.join B

/-- Exact cap from the previous held, unopened trial inlet, with the
one actual resume row. It does not pay for that frame a second time. -/
def heldCompositeRetryCost (w a : Nat) : Nat :=
  1+(((((2*w+4)+(w+1))+ConductorTrialPrimeTape.budget w a)+retryRestoreCost w)+retryFrameCost w)

/-- One requested retry on an already held composite candidate;
its returned divisor-two inlet is for the true successor, on the
same old owner. A prime trial and the equality stop are outside
this false/nonterminal receipt. -/
theorem mounted_held_composite_retry (live : Lanes) (h : FirstRetryHeld C k)
    (w a b : Nat) (counterTail trialTail : List Cell)
    (W : 2≤w) (big : 2<a) (next : a+1<b) (fit : b<2^w)
    (composite : ∃ d : Nat, 2≤d ∧ d<a ∧ a%d=0) :
    let d := RawCandidateTrial.DivisorPorts.two w trialTail
    let i := retryPending w a b counterTail
    let trial := retryTrial w a d
    let old : FirstRetryState C k k₀ := .active (.nextTrial h i trial)
    let requested : FirstRetryState C k k₀ := .resume h i trial
    requestHeldRetry old=some requested ∧
      ChargedSegment (firstRetryTick live) requested
        (.active (.nextTrial h (retryPending w (a+1) b counterTail) (retryTrial w (a+1) d)))
        [] (heldCompositeRetryCost w a) := by
  intro d i trial old requested
  refine ⟨rfl,?_⟩
  obtain ⟨rows,size,R⟩ := RawCandidateTrial.loaded_composite w a trialTail (by omega) big composite
  have S : ChargedSegment (firstRetryTick live) requested (.active (.checking h i trial)) [] 1 :=
    retry_one live rfl
  have T := retry_checking_false (k₀ := k₀) live h w a b counterTail trialTail rows W size next fit
    (((2*w+4)+(w+1))+ConductorTrialPrimeTape.budget w a) R
  simpa only [heldCompositeRetryCost,List.nil_append] using S.join T

private def endpointWritten {k₀ : Nat} (s : SharedSiteEndpoint.State k₀) : Bool :=
  match s.job with
  | .ready _ _ => true
  | _ => false

/-- Bounded same-machine receipt on the original measured miss:
author once, execute candidate 4 and its genuine composite restore,
then stop at the untouched next trial inlet. The original serial,
query, dictionary and unused reply park are exactly the same h. -/
theorem mounted_cold_first_retry (live : Lanes) (wire : WordHead) (r : Row)
    (out : PackedHead) (owner : Lanes) (d : UnaryIndexTape.State) (bs : List Bool)
    (z : WiredSchoolbookState k (Fin 6)) (park : PredicateStream.Stream)
    (q c : SearchTape.Head) (dst : SharedSiteEndpoint.Blank) :
    let ws := UnaryIndexTape.ready [] bs
    let old := measuredGate (C := C) wire r out owner d ws z
    let w := SharedSiteEndpoint.span k₀ bs.length
    let b := SharedSiteEndpoint.bound k₀ bs.length + 1
    let h : FirstRetryHeld C k := ⟨old, park, q, c⟩
    ChargedSegment (firstRetryTick (k₀ := k₀) live)
      (.prior (.lookup old (.coldPrep park q c)) dst retryBlank retryBlank)
      (.active (.nextTrial h (retryPending w 5 b dst.counterSuffix)
        (retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix))))
      [] ((1 + (3*bs.length+k₀+8) + 1) + sameOwnerFirstRetryCost w) := by
  intro ws old w b h
  let wrap (s : SharedSiteEndpoint.State k₀) : FirstRetryState C k k₀ :=
    .active (.author ⟨measuredGate wire r out owner d s.width z, park, q, c, s.job⟩
      retryBlank retryBlank)
  let cold : SharedSiteEndpoint.State k₀ := ⟨ws, .boot dst⟩
  let ds := RawCandidateTrial.DivisorPorts.two w dst.trialSuffix
  let g := RawCandidateCounter.amount w 4 b dst.counterSuffix []
  let done : SharedSiteEndpoint.State k₀ := ⟨ws, .ready g ds⟩
  have P : ChargedSegment (firstRetryTick live)
      (.prior (.lookup old (.coldPrep park q c)) dst retryBlank retryBlank) (wrap cold) [] 1 :=
    retry_one live rfl
  have idle (s : SharedSiteEndpoint.State k₀) (H : endpointWritten s = true) :
      (SharedSiteEndpoint.tick s).1 = s := by
    rcases s with ⟨u,j⟩
    cases j <;> first | rfl | cases H
  have go (s : SharedSiteEndpoint.State k₀) (H : endpointWritten s = false) :
      firstRetryTick live (wrap s) = (wrap (SharedSiteEndpoint.tick s).1, []) := by
    rcases s with ⟨u,j⟩
    cases j with
    | ready a b => cases H
    | boot | writing | bad =>
      simp only [wrap, firstRetryTick, firstRetryWorkTick, cold_step_on_measured]
  have author : (execute SharedSiteEndpoint.tick (3*bs.length+k₀+8) cold).1 = done :=
    congrArg Prod.fst (SharedSiteEndpoint.mounted_endpoint k₀ bs dst)
  have A := retry_before (firstRetryTick live) SharedSiteEndpoint.tick endpointWritten wrap idle go _ _ _ author
  have B : ChargedSegment (firstRetryTick live) (wrap done)
      (.active (.form h g (retryPorts ds) .first)) [] 1 := retry_one live rfl
  have wFit : 2 ≤ w := by dsimp [w, SharedSiteEndpoint.span]; omega
  have power : 8 ≤ SharedSiteEndpoint.bound k₀ bs.length := by
    unfold SharedSiteEndpoint.bound
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3 ≤ k₀ + 2*bs.length + 3)
  have bFit : 5 < b := by dsimp [b]; omega
  have bwFit : b < 2^w := by
    change SharedSiteEndpoint.bound k₀ bs.length + 1 < 2^(k₀+2*bs.length+3+1)
    rw [Nat.pow_succ]
    change SharedSiteEndpoint.bound k₀ bs.length + 1 < SharedSiteEndpoint.bound k₀ bs.length * 2
    omega
  have F := retry_mounted (k₀ := k₀) live h w b dst.counterSuffix dst.trialSuffix wFit bFit bwFit
  simpa only [List.nil_append] using ((P.join A).join B).join F

/-- Fixed spare tracks at the original startup, not returned cache data.
The seven word heads are independent of the trial bank, the original
modulus/guide, and the residue destination. -/
structure FirstEulerReserve where
  ports : EulerInit.Ports
  residue : SharedSiteEulerSeat.BlankLeft

def FirstEulerReserve.boot : FirstEulerReserve :=
  ⟨EulerInit.ports .abc [] [] [] [] [] [] [] [], ⟨[]⟩⟩

/-- Only the off-loan part of the old measured caller. The modulus and
guide are absent until they are returned by the seat. -/
structure FirstEulerHeld (k : Nat) where
  serial : Held k
  replyPark : PredicateStream.Stream
  query : SearchTape.Head
  cache : SearchTape.Head

inductive FirstEulerState (C k k₀ : Nat) where
  | retry (state : FirstRetryState C k k₀) (reserve : FirstEulerReserve)
  | seating (hold : FirstEulerHeld k) (state : SharedSiteEulerSeat.State)

def startFirstEuler (wire : List Bool) (a b : BaseBitPair)
    (w : PublicHigherCutoffOperands.Work k) (request : Option Request)
    (dst : SharedSiteEndpoint.Blank) : FirstEulerState C k k₀ :=
  .retry (startFirstRetry wire a b w request dst) FirstEulerReserve.boot

/-- Merely chooses the old paid resume row, on the same unopened frame. -/
def requestFirstEuler : FirstEulerState C k k₀ → Option (FirstEulerState C k k₀)
  | .retry s u => (requestHeldRetry s).map (fun q => .retry q u)
  | .seating _ _ => none

private def firstEulerAdmission (s : FirstRetryState C k k₀) (u : FirstEulerReserve) :
    Option (FirstEulerHeld k × SharedSiteEulerSeat.State) :=
  match s with
  | .active (.checking h i q@(.testing _ _ (.done true [] _ _ _))) =>
      match take h.old with
      | some (owner,p,g) => some (⟨owner,h.replyPark,h.query,h.cache⟩,
          .inlet p g i q u.ports u.residue)
      | none => none
  | _ => none

/-- Do not park an extra inlet selector. The positive completion row is
the seat's existing inlet move, taking the original opposed dividend and
loaning the original p and guide. Other rows keep the original events. -/
def firstEulerTick (live : Lanes) : FirstEulerState C k k₀ → FirstEulerState C k k₀ × List Event
  | .retry s u =>
    match firstEulerAdmission s u with
    | none =>
      let q := firstRetryTick live s
      (.retry q.1 u,q.2)
    | some (h,seat) => (.seating h (SharedSiteEulerSeat.tick seat).1,[])
  | .seating h s => (.seating h (SharedSiteEulerSeat.tick s).1,[])

private def firstEulerPositive : FirstRetryState C k k₀ → Bool
  | .active (.checking _ _ (.testing _ _ (.done true [] _ _ _))) => true
  | _ => false

private theorem firstEuler_fence (live : Lanes) (u : FirstEulerReserve)
    (s : FirstRetryState C k k₀) :
    (firstEulerPositive s = true → firstRetryTick live s = (s,[])) ∧
    (firstEulerPositive s = false → firstEulerAdmission s u = none) := by
  cases s with
  | active work =>
    cases work with
    | checking h i t =>
      cases t with
      | testing g c trial =>
        cases trial with
        | done b qp qr l r =>
          cases b <;> cases qp <;> constructor <;> intro H <;> first | rfl | cases H
        | division | increment =>
          constructor <;> intro H <;> first | rfl | cases H
      | fanout | lower | refused | malformed =>
        constructor <;> intro H <;> first | rfl | cases H
    | author | form | rewind | reclaim | nextTrial =>
      constructor <;> intro H <;> first | rfl | cases H
  | prior | resume =>
    constructor <;> intro H <;> first | rfl | cases H

/-- Preserve the exact old prefix and event order up to any nonpositive
fence, including the measured miss and its returned unopened trial.
The old true stop is absorbing, so it cannot hide earlier in this run. -/
theorem firstEuler_prefix_exact (live : Lanes) (u : FirstEulerReserve)
    (s : FirstRetryState C k k₀) (n : Nat)
    (H : firstEulerPositive (execute (firstRetryTick live) n s).1 = false) :
    execute (firstEulerTick live) n (.retry s u) =
      let q := execute (firstRetryTick live) n s
      (.retry q.1 u,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : firstEulerPositive s with
    | false =>
      have A := (firstEuler_fence live u s).2 e
      change firstEulerPositive
        (execute (firstRetryTick live) n (firstRetryTick live s).1).1 = false at H
      simp only [execute.eq_2,firstEulerTick,A,ih _ H]
    | true =>
      have A := (firstEuler_fence live u s).1 e
      have stay (j : Nat) : execute (firstRetryTick live) j s = (s,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,A,ih',List.nil_append]
      rw [stay,e] at H
      cases H

theorem firstEuler_positive_row (live : Lanes) (u : FirstEulerReserve)
    (h : FirstRetryHeld C k) (owner : Held k) (p : WordHead) (g : List Cell)
    (i : RawCandidateCounter.Inc) (old : ConductorGateTape.State)
    (raw : RawCandidateLower.Cursor) (msb : List Bool) (l r : List Cell)
    (H : take h.old = some (owner,p,g)) :
    firstEulerTick live (.retry (.active (.checking h i (.testing old raw
      (.done true [] msb l r)))) u : FirstEulerState C k k₀) =
      (.seating ⟨owner,h.replyPark,h.query,h.cache⟩
        (.seek p g ⟨i,old,raw,l,r⟩ msb u.ports u.residue),[]) := by
  simp only [firstEulerTick,firstEulerAdmission,H,SharedSiteEulerSeat.tick]

private def trialTerminal : RawCandidateTrial.State → Bool
  | .testing _ _ (.done _ _ _ _ _) => true
  | _ => false

private theorem terminal_idle (s : RawCandidateTrial.State) (H : trialTerminal s = true) :
    (RawCandidateTrial.tick s).1 = s := by
  cases s with
  | testing g c t =>
    cases t with
    | done => rfl
    | division | increment => cases H
  | fanout | lower | refused | malformed => cases H

private theorem firstEuler_check_step (live : Lanes) (u : FirstEulerReserve)
    (h : FirstRetryHeld C k) (i : RawCandidateCounter.Inc) (s : RawCandidateTrial.State)
    (H : trialTerminal s = false) :
    firstEulerTick live (.retry (.active (.checking h i s)) u : FirstEulerState C k k₀) =
      (.retry (.active (.checking h i (RawCandidateTrial.tick s).1)) u,[]) := by
  cases s with
  | testing g c t =>
    cases t with
    | done => cases H
    | division | increment => rfl
  | fanout | lower | refused | malformed => rfl

/-- Use the already-authored unopened prime frame (in particular the
literal 5 returned by mounted_cold_first_retry). The old resume, original
trial and old seat inlet each occur just once. The endpoint is the seek
state, not an Euler bit or an assertion about whether it rejects. -/
theorem mounted_held_prime_seat (live : Lanes) (u : FirstEulerReserve)
    (h : FirstRetryHeld C k) (owner : Held k) (p : WordHead) (g : List Cell)
    (view : take h.old = some (owner,p,g))
    (w a b : Nat) (counterTail trialTail : List Cell) (fit : a<2^w) (big : 2<a)
    (valid : ConductorTrialPrimeTape.nondivisors a 2) :
    let i := retryPending w a b counterTail
    let t := retryTrial w a (RawCandidateTrial.DivisorPorts.two w trialTail)
    let bs := canonicalBits w a
    let raw := RawCandidateLower.installed bs [] []
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bs.reverse,[]⟩]
    let rs := (encode w 0 0 a).map .raw ++ .stop :: trialTail
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let opened : FirstEulerState C k k₀ := .retry (.resume h i t) u
    requestFirstEuler (.retry (.active (.nextTrial h i t)) u) = some opened ∧
      ChargedSegment (firstEulerTick live) opened
        (.seating ⟨owner,h.replyPark,h.query,h.cache⟩
          (.seek p g ⟨i,gate,raw,[.start],rs⟩ msb u.ports u.residue)) []
        (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a)+1) := by
  intro i t bs raw gate rs msb opened
  refine ⟨rfl,?_⟩
  let z : RawCandidateTrial.State := .testing gate raw (.done true [] msb [.start] rs)
  let wrap (s : RawCandidateTrial.State) : FirstEulerState C k k₀ :=
    .retry (.active (.checking h i s)) u
  have P : ChargedSegment (firstEulerTick live) opened (wrap t) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have R : ChargedSegment RawCandidateTrial.tick t z [.lower true]
      ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a) := by
    have H := RawCandidateTrial.loaded_prime w a trialTail [] [] [] fit big valid
    simp only [List.append_nil] at H
    change ChargedSegment RawCandidateTrial.tick t z [.lower true]
      ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a) at H
    exact H
  obtain ⟨n,hn,E⟩ := R
  have T := retry_before (firstEulerTick live) RawCandidateTrial.tick trialTerminal wrap
    terminal_idle (firstEuler_check_step live u h i) t z n (congrArg Prod.fst E)
  obtain ⟨j,hj,J⟩ := T
  have Q : ChargedSegment (firstEulerTick live) (wrap t) (wrap z) []
      ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a) :=
    ⟨j,Nat.le_trans hj hn,J⟩
  have U : ChargedSegment (firstEulerTick live) (wrap z)
      (.seating ⟨owner,h.replyPark,h.query,h.cache⟩
        (.seek p g ⟨i,gate,raw,[.start],rs⟩ msb u.ports u.residue)) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp only [wrap,z,execute.eq_2,firstEuler_positive_row live u h owner p g i gate raw msb
      [.start] rs view,execute.eq_1,List.nil_append]
  simpa only [List.nil_append] using (P.join Q).join U

private theorem firstEuler_seating_projection (live : Lanes) (held : FirstEulerHeld k)
    (s : SharedSiteEulerSeat.State) (t : Nat) :
    execute (firstEulerTick live) t (.seating held s : FirstEulerState C k k₀) =
      (.seating held (execute SharedSiteEulerSeat.tick t s).1,[]) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,firstEulerTick,ih,List.nil_append]

/-- On the same reached nonzero Euler stop, retain the odd-exponent
history when p is 3 modulo 4. It describes the actual terminal frame;
there is no history read, operand write, or public reply. -/
private theorem mounted_positive_euler_from_seek_with_odd_prefix_and_spare (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hpOdd : p%2=1) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    ∃ (rows : List Digit) (frame : CycleFrame) (out : List Bool) (clock : Nat),
      let z : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],canonicalBits n (p-a%p)⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held z,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (z,out++[ok]) ∧
      (p%4=3 → EulerExponent.OddPrefixFrame n p a [] frame ∧
        ResultReissue.EulerSpareFrame n frame) := by
  intro prime boot msb s e ok
  let N := (n+1)+(n+1)
  let r : EulerExponent.State :=
    .old (.reduction (ConductorRemainderTape.start n w a p []) boot.ports)
  let inlet : SharedSiteEulerSeat.State :=
    .inlet prime [.start] park.counter
      (.testing park.gate park.raw (.done true [] msb park.trialLeft park.trialRight))
      boot.ports boot.residue
  have P : execute SharedSiteEulerSeat.tick 1 inlet = (s,[]) := by
    cases park
    rfl
  have A : execute SharedSiteEulerSeat.tick (1+N) inlet = (.run prime [.start] park r,[]) := by
    have H := SharedSiteEulerSeat.mounted_from_trial n w p a ps park.counter park.gate park.raw
      park.trialLeft park.trialRight [] boot.ports
    have E : (⟨park.counter,park.gate,park.raw,park.trialLeft,park.trialRight⟩ :
        SharedSiteEulerSeat.Park) = park := by cases park; rfl
    change execute SharedSiteEulerSeat.tick (1+N) inlet =
      (.run prime [.start] ⟨park.counter,park.gate,park.raw,park.trialLeft,park.trialRight⟩ r,[]) at H
    rw [E] at H
    exact H
  have S : execute SharedSiteEulerSeat.tick N s = (.run prime [.start] park r,[]) := by
    rw [execute_add,P] at A
    change execute SharedSiteEulerSeat.tick N s = _ at A
    exact A
  obtain ⟨rows,frame,out,hist,t,ht,F⟩ := EulerExponent.live_euler_with_odd_prefix_and_spare .abc n w p a
    [] [] [] [] [] [] [] [] hpFit hpBig hpOdd haFit hNZ
  let done : EulerExponent.State :=
    .running (.done ok frame ⟨[],canonicalBits n (p-a%p)⟩ ⟨e.reverse++[],[]⟩)
      [.start] (rows.map .raw ++ [.stop])
  change execute EulerExponent.control t r = (done,out++[ok]) at F
  let z : SharedSiteEulerSeat.State := .run prime [.start] park done
  have R : execute SharedSiteEulerSeat.tick t (.run prime [.start] park r) =
      (z,out++[ok]) := by
    rw [SharedSiteEulerSeat.run_exact,F]
  have E : execute SharedSiteEulerSeat.tick (N+t) s = (z,out++[ok]) := by
    rw [execute_add,S]
    change execute SharedSiteEulerSeat.tick t (.run prime [.start] park r) = _
    exact R
  refine ⟨rows,frame,out,N+t,Nat.add_le_add_left ht N,?_,E,hist⟩
  rw [firstEuler_seating_projection,E]

/-- The original public odd-prefix receipt on the same terminal frame. -/
theorem mounted_positive_euler_from_seek_with_odd_prefix (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hpOdd : p%2=1) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    ∃ (rows : List Digit) (frame : CycleFrame) (out : List Bool) (clock : Nat),
      let z : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],canonicalBits n (p-a%p)⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held z,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (z,out++[ok]) ∧
      (p%4=3 → EulerExponent.OddPrefixFrame n p a [] frame) := by
  obtain ⟨rows,frame,out,clock,hc,hgate,hseat,hist⟩ :=
    mounted_positive_euler_from_seek_with_odd_prefix_and_spare (C:=C) (k₀:=k₀) live held park ps n w p a
      hpFit hpBig hpOdd haFit hNZ
  exact ⟨rows,frame,out,clock,hc,hgate,hseat,fun h => (hist h).1⟩

/-- From the literal seek endpoint, compute the internal Euler bit on
the nonzero-residue arm. The already paid inlet row is not repeated.
A false bit is distinct from the silent zero-residue refusal. The
outer driver emits no public reply and does not retain the spent
opposed dividend. -/
theorem mounted_positive_euler_from_seek (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hpOdd : p%2=1) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    ∃ (rows : List Digit) (frame : CycleFrame) (out : List Bool) (clock : Nat),
      let z : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],canonicalBits n (p-a%p)⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held z,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (z,out++[ok]) := by
  obtain ⟨rows,frame,out,clock,hc,hgate,hseat,_⟩ :=
    mounted_positive_euler_from_seek_with_odd_prefix live held park ps n w p a
      hpFit hpBig hpOdd haFit hNZ
  exact ⟨rows,frame,out,clock,hc,hgate,hseat⟩


/-- Opt-in continuation of the old Euler gate. A fence is only a
physical cursor boundary; the odd-prefix interpretation is proved
below for the admitted modulus. -/
inductive FirstEulerWidthState (C k k₀ : Nat) where
  | working (old : FirstEulerState C k k₀)
  | fence (old : FirstEulerState C k k₀)
  | malformed (old : FirstEulerState C k k₀)

private def eulerWidthSeatAt (p base exp : WordHead) (gs l r : List Cell)
    (park : SharedSiteEulerSeat.Park) (ok : Bool) (f : CycleFrame) :
    SharedSiteEulerSeat.State :=
  .run p gs park (.running (.done ok f base exp) l r)

private def eulerWidthHeads (f : CycleFrame) (q k : WordHead) : CycleFrame :=
  { f with modulus := q, multiplier := k }

private theorem eulerWidthHeads_self (f : CycleFrame) :
    eulerWidthHeads f f.modulus f.multiplier = f := by
  cases f
  rfl

/-- At the original Euler stop, move the inner modulus right and the
same multiplier left. The first pair moves on the first new row;
exhausting the live ruler takes one separate stationary fence row. -/
def firstEulerWidthTick (live : Lanes) :
    FirstEulerWidthState C k k₀ → FirstEulerWidthState C k k₀ × List Event
  | .working (s@(.seating hold (.run p gs park (.running (.done ok f base exp) l r)))) =>
    match f.modulus.rest with
    | [] => (.fence s,[])
    | q::qs =>
      match f.multiplier.past with
      | [] => (.malformed s,[])
      | b::bs =>
        let f' := eulerWidthHeads f (f.modulus.advance q qs) ⟨bs,b::f.multiplier.rest⟩
        (.working (.seating hold (eulerWidthSeatAt p base exp gs l r park ok f')),[])
  | .working s =>
    let z := firstEulerTick live s
    (.working z.1,z.2)
  | s@(.fence _) => (s,[])
  | s@(.malformed _) => (s,[])

private def eulerWidthReady : SharedSiteEulerSeat.State → Bool
  | .run _ _ _ (.running (.done _ _ _ _) _ _) => true
  | _ => false

private theorem firstEulerWidth_cut (live : Lanes) (held : FirstEulerHeld k)
    (s : SharedSiteEulerSeat.State) :
    (eulerWidthReady s = true → (SharedSiteEulerSeat.tick s).1 = s) ∧
    (eulerWidthReady s = false →
      firstEulerWidthTick live (.working (.seating held s) : FirstEulerWidthState C k k₀) =
        (.working (.seating held (SharedSiteEulerSeat.tick s).1),[])) := by
  cases s with
  | run p gs park e =>
    cases e with
    | running e l r =>
      cases e <;> constructor <;> intro H <;> first | rfl | cases H
    | old | forming =>
      constructor <;> intro H <;> first | rfl | cases H
  | inlet | seek | filling | bad =>
    constructor <;> intro H <;> first | rfl | cases H

private theorem firstEulerWidth_moves (live : Lanes) (held : FirstEulerHeld k)
    (p base exp : WordHead) (gs l r : List Cell)
    (park : SharedSiteEulerSeat.Park) (ok : Bool) (f : CycleFrame)
    (qs moved qp deep rest : List Bool) (len : moved.length = qs.length) :
    let entry := fun f' => (.working (.seating held (eulerWidthSeatAt p base exp gs l r park ok f')) :
      FirstEulerWidthState C k k₀)
    execute (firstEulerWidthTick live) qs.length (entry (eulerWidthHeads f ⟨qp,qs⟩ ⟨moved++deep,rest⟩)) =
      (entry (eulerWidthHeads f ⟨qs.reverse++qp,[]⟩ ⟨deep,moved.reverse++rest⟩),[]) := by
  intro entry
  induction qs generalizing moved qp rest with
  | nil =>
    have H : moved = [] := List.length_eq_zero_iff.mp len
    subst moved
    rfl
  | cons q qs ih =>
    cases moved with
    | nil =>
      simp only [List.length_nil,List.length_cons] at len
      omega
    | cons b bs =>
      have len' : bs.length = qs.length := by
        simp only [List.length_cons] at len
        omega
      have K :
          firstEulerWidthTick live (entry (eulerWidthHeads f ⟨qp,q::qs⟩ ⟨(b::bs)++deep,rest⟩)) =
            (entry (eulerWidthHeads f ⟨q::qp,qs⟩ ⟨bs++deep,b::rest⟩),[]) := rfl
      rw [List.length_cons,execute.eq_2,K]
      change execute (firstEulerWidthTick live) qs.length
        (entry (eulerWidthHeads f ⟨q::qp,qs⟩ ⟨bs++deep,b::rest⟩)) = _
      rw [ih bs (q::qp) (b::rest) len']
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- From the existing seek endpoint, follow the old clock to the actual
Euler stop and retreat across one record on that same frame. The old
clock can bound the prefix even if it includes idle stops. The tail has
exactly n paired moves and one fence probe; it does not extract the
earlier word, compute a root, test the congruence, or emit a reply. -/
private theorem mounted_first_euler_width_retreat_from_seek_with_result_and_spare (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n (p-a%p)
    let priorBits := canonicalBits n ((p-a%p)^(p/4)%p)
    ∃ (rows : List Digit) (frame : CycleFrame) (out earlier : List Bool) (clock before : Nat),
      let old : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let moved : CycleFrame :=
        { frame with modulus := ⟨qBits.reverse,[]⟩, multiplier := ⟨priorBits.reverse++earlier,baseBits⟩ }
      let final : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok moved ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let entry : FirstEulerWidthState C k k₀ := .working (.seating held s)
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      before ≤ clock ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held old,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (old,out++[ok]) ∧
      frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩ ∧
      frame.modulus = ⟨[],qBits⟩ ∧
      (selectRoles frame.roles frame.tapes).t0.rest = [] ∧
      ResultReissue.EulerSpareFrame n frame ∧
      execute (firstEulerWidthTick live) before entry = (.working (.seating held old),[]) ∧
      execute (firstEulerWidthTick live) (n+1) (.working (.seating held old) : FirstEulerWidthState C k k₀) =
        (.fence (.seating held final),[]) ∧
      execute (firstEulerWidthTick live) (before+(n+1)) entry = (.fence (.seating held final),[]) := by
  intro prime boot msb s e ok qBits baseBits priorBits
  have hpOdd : p%2=1 := by omega
  obtain ⟨rows,frame,out,clock,hc,hgate,hseat,hist⟩ :=
    mounted_positive_euler_from_seek_with_odd_prefix_and_spare (C:=C) (k₀:=k₀) live held park ps n w p a
      hpFit hpBig hpOdd haFit hNZ
  let base : WordHead := ⟨[],baseBits⟩
  let exp : WordHead := ⟨e.reverse++[],[]⟩
  let r : List Cell := rows.map .raw ++ [.stop]
  let old := eulerWidthSeatAt prime base exp [.start] [.start] r park ok frame
  change execute SharedSiteEulerSeat.tick clock s = (old,out++[ok]) at hseat
  obtain ⟨before,hbefore,B⟩ :=
    retry_before (firstEulerWidthTick live) SharedSiteEulerSeat.tick eulerWidthReady
      (fun z => (.working (.seating held z) : FirstEulerWidthState C k k₀))
      (fun z => (firstEulerWidth_cut (C:=C) (k₀:=k₀) live held z).1)
      (fun z => (firstEulerWidth_cut (C:=C) (k₀:=k₀) live held z).2)
      s old clock (congrArg Prod.fst hseat)
  obtain ⟨receipt,S⟩ := hist hp4
  change (∃ earlier : List Bool,
    frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩ ∧
    frame.modulus = ⟨[],qBits⟩ ∧
    (selectRoles frame.roles frame.tapes).t0.rest = []) at receipt
  obtain ⟨earlier,M,Q,Z⟩ := receipt
  have Hq : qBits.length = n := by simp only [qBits,List.length_map,encode_length]
  have Hb : baseBits.reverse.length = qBits.length := by
    rw [List.length_reverse,Hq]
    exact canonicalBits_length n _
  have inlet : eulerWidthHeads frame ⟨[],qBits⟩
      ⟨baseBits.reverse++(priorBits.reverse++earlier),[]⟩ = frame := by
    simpa only [Q,M,List.append_assoc] using eulerWidthHeads_self frame
  let moved := eulerWidthHeads frame ⟨qBits.reverse,[]⟩ ⟨priorBits.reverse++earlier,baseBits⟩
  let final := eulerWidthSeatAt prime base exp [.start] [.start] r park ok moved
  let entry : FirstEulerWidthState C k k₀ := .working (.seating held s)
  let center : FirstEulerWidthState C k k₀ := .working (.seating held old)
  let turned : FirstEulerWidthState C k k₀ := .working (.seating held final)
  have Moves : execute (firstEulerWidthTick live) n center = (turned,[]) := by
    have H := firstEulerWidth_moves (C:=C) (k₀:=k₀) live held prime base exp [.start] [.start] r park ok
      frame qBits baseBits.reverse [] (priorBits.reverse++earlier) [] Hb
    dsimp only at H
    rw [Hq,inlet] at H
    simpa only [List.reverse_reverse,List.append_nil] using H
  have Fence : firstEulerWidthTick live turned = (.fence (.seating held final),[]) := rfl
  have Tail : execute (firstEulerWidthTick live) (n+1) center = (.fence (.seating held final),[]) := by
    rw [execute_add,Moves]
    change execute (firstEulerWidthTick live) 1 turned = _
    simp only [execute.eq_2,Fence,execute.eq_1,List.nil_append]
  have Both : execute (firstEulerWidthTick live) (before+(n+1)) entry = (.fence (.seating held final),[]) := by
    rw [execute_add,B]
    change execute (firstEulerWidthTick live) (n+1) center = _
    exact Tail
  exact ⟨rows,frame,out,earlier,clock,before,hc,hbefore,hgate,hseat,M,Q,Z,S,B,Tail,Both⟩

/-- From the existing seek endpoint, follow the old clock to the actual
Euler stop and retreat across one record on that same frame. The old
clock can bound the prefix even if it includes idle stops. The tail has
exactly n paired moves and one fence probe; it does not extract the
earlier word, compute a root, test the congruence, or emit a reply. -/
theorem mounted_first_euler_width_retreat_from_seek_with_result_fence (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n (p-a%p)
    let priorBits := canonicalBits n ((p-a%p)^(p/4)%p)
    ∃ (rows : List Digit) (frame : CycleFrame) (out earlier : List Bool) (clock before : Nat),
      let old : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let moved : CycleFrame :=
        { frame with modulus := ⟨qBits.reverse,[]⟩, multiplier := ⟨priorBits.reverse++earlier,baseBits⟩ }
      let final : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok moved ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let entry : FirstEulerWidthState C k k₀ := .working (.seating held s)
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      before ≤ clock ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held old,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (old,out++[ok]) ∧
      frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩ ∧
      frame.modulus = ⟨[],qBits⟩ ∧
      (selectRoles frame.roles frame.tapes).t0.rest = [] ∧
      execute (firstEulerWidthTick live) before entry = (.working (.seating held old),[]) ∧
      execute (firstEulerWidthTick live) (n+1) (.working (.seating held old) : FirstEulerWidthState C k k₀) =
        (.fence (.seating held final),[]) ∧
      execute (firstEulerWidthTick live) (before+(n+1)) entry = (.fence (.seating held final),[]) := by
  obtain ⟨rows,frame,out,earlier,clock,before,hc,hbefore,hgate,hseat,M,Q,Z,_,B,Tail,Both⟩ :=
    mounted_first_euler_width_retreat_from_seek_with_result_and_spare (C:=C) (k₀:=k₀) live held park ps n w p a
      hpFit hpBig hp4 haFit hNZ
  exact ⟨rows,frame,out,earlier,clock,before,hc,hbefore,hgate,hseat,M,Q,Z,B,Tail,Both⟩

theorem mounted_first_euler_width_retreat_from_seek (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n (p-a%p)
    let priorBits := canonicalBits n ((p-a%p)^(p/4)%p)
    ∃ (rows : List Digit) (frame : CycleFrame) (out earlier : List Bool) (clock before : Nat),
      let old : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok frame ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let moved : CycleFrame :=
        { frame with modulus := ⟨qBits.reverse,[]⟩, multiplier := ⟨priorBits.reverse++earlier,baseBits⟩ }
      let final : SharedSiteEulerSeat.State := .run prime [.start] park
        (.running (.done ok moved ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩)
          [.start] (rows.map .raw ++ [.stop]))
      let entry : FirstEulerWidthState C k k₀ := .working (.seating held s)
      clock ≤ ((n+1)+(n+1))+
        (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(EulerExponent.cost n+1))+(ResultReissue.powerBudget n e+(n+2))) ∧
      before ≤ clock ∧
      execute (firstEulerTick live) clock (.seating held s : FirstEulerState C k k₀) =
        (.seating held old,[]) ∧
      execute SharedSiteEulerSeat.tick clock s = (old,out++[ok]) ∧
      frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩ ∧
      frame.modulus = ⟨[],qBits⟩ ∧
      execute (firstEulerWidthTick live) before entry = (.working (.seating held old),[]) ∧
      execute (firstEulerWidthTick live) (n+1) (.working (.seating held old) : FirstEulerWidthState C k k₀) =
        (.fence (.seating held final),[]) ∧
      execute (firstEulerWidthTick live) (before+(n+1)) entry = (.fence (.seating held final),[]) := by
  obtain ⟨rows,frame,out,earlier,clock,before,hc,hbefore,hgate,hseat,M,Q,_,B,Tail,Both⟩ :=
    mounted_first_euler_width_retreat_from_seek_with_result_fence live held park ps n w p a
      hpFit hpBig hp4 haFit hNZ
  exact ⟨rows,frame,out,earlier,clock,before,hc,hbefore,hgate,hseat,M,Q,B,Tail,Both⟩


private inductive EulerPrefixMode where
  | back | copy | rewind | ready | malformed

private structure EulerPrefixWork where
  mode : EulerPrefixMode
  ruler : WordHead
  history : WordHead
  target : WordHead

private def eulerPrefixWorkTick (s : EulerPrefixWork) : EulerPrefixWork × List Event :=
  match s.mode with
  | .back =>
    match s.ruler.past with
    | [] => ({s with mode := .copy},[])
    | q::qp =>
      match s.history.past with
      | [] => ({s with mode := .malformed},[])
      | b::bp => (⟨.back,⟨qp,q::s.ruler.rest⟩,⟨bp,b::s.history.rest⟩,s.target⟩,[])
  | .copy =>
    match s.ruler.rest with
    | [] => ({s with mode := .rewind},[])
    | q::qs =>
      match s.history.rest,s.target.rest with
      | b::bs,[] =>
        (⟨.copy,s.ruler.advance q qs,s.history.advance b bs,⟨b::s.target.past,[]⟩⟩,[])
      | _,_ => ({s with mode := .malformed},[])
  | .rewind =>
    match s.ruler.past with
    | [] => ({s with mode := .ready},[])
    | q::qp =>
      match s.target.past with
      | [] => ({s with mode := .malformed},[])
      | b::bp => (⟨.rewind,⟨qp,q::s.ruler.rest⟩,s.history,⟨bp,b::s.target.rest⟩⟩,[])
  | .ready | .malformed => (s,[])

/-- Only heads not worked on by the three local passes are parked. -/
private structure EulerPrefixPark (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  park : SharedSiteEulerSeat.Park
  ok : Bool
  base : WordHead
  exp : WordHead
  sourceLeft : List Cell
  sourceRight : List Cell
  roles : TapeRoles
  other1 : WordHead
  other2 : WordHead
  left : List Cell
  here : List Cell

private def eulerPrefixPark (held : FirstEulerHeld k) (p base exp : WordHead)
    (gs l r : List Cell) (park : SharedSiteEulerSeat.Park) (ok : Bool) (f : CycleFrame) :
    EulerPrefixPark k :=
  let t := selectRoles f.roles f.tapes
  ⟨held,p,gs,park,ok,base,exp,l,r,f.roles,t.t1,t.t2,f.left,f.here⟩

private def EulerPrefixPark.put (h : EulerPrefixPark k) (s : EulerPrefixWork) :
    FirstEulerState C k k₀ :=
  let f : CycleFrame :=
    ⟨h.roles,issuePhysical h.roles ⟨s.target,h.other1,h.other2⟩,s.ruler,s.history,h.left,h.here⟩
  .seating h.held (eulerWidthSeatAt h.prime h.base h.exp h.guide h.sourceLeft h.sourceRight h.park h.ok f)

private def eulerPrefixMount (f : CycleFrame) : EulerPrefixWork :=
  ⟨.back,f.modulus,f.multiplier,(selectRoles f.roles f.tapes).t0⟩

inductive FirstEulerPrefixState (C k k₀ : Nat) where
  | prior (old : FirstEulerWidthState C k k₀)
  | active (held : EulerPrefixPark k) (work : EulerPrefixWork)
  | ready (old : FirstEulerState C k k₀)
  | malformed (old : FirstEulerState C k k₀)

private def eulerPrefixAt (held : EulerPrefixPark k) (s : EulerPrefixWork) :
    FirstEulerPrefixState C k k₀ :=
  match s.mode with
  | .ready => .ready (held.put s)
  | .malformed => .malformed (held.put s)
  | .back | .copy | .rewind => .active held s

/-- Borrow the literal width-fence heads. The first extraction row
already moves the two live heads; no inlet, remount or setup row is
inserted. Keep the old base, exponent, result past and external owners. -/
def firstEulerPrefixTick (live : Lanes) :
    FirstEulerPrefixState C k k₀ → FirstEulerPrefixState C k k₀ × List Event
  | .prior (.fence (.seating held (.run p gs park (.running (.done ok f base exp) l r)))) =>
    let z := eulerPrefixWorkTick (eulerPrefixMount f)
    (eulerPrefixAt (eulerPrefixPark held p base exp gs l r park ok f) z.1,z.2)
  | .prior s =>
    let z := firstEulerWidthTick live s
    (.prior z.1,z.2)
  | .active held s =>
    let z := eulerPrefixWorkTick s
    (eulerPrefixAt held z.1,z.2)
  | s@(.ready _) => (s,[])
  | s@(.malformed _) => (s,[])

private theorem eulerPrefix_at_step (live : Lanes) (held : EulerPrefixPark k) (s : EulerPrefixWork) :
    firstEulerPrefixTick live (eulerPrefixAt held s : FirstEulerPrefixState C k k₀) =
      let z := eulerPrefixWorkTick s
      (eulerPrefixAt held z.1,z.2) := by
  cases h : s.mode <;> simp only [eulerPrefixAt,h,firstEulerPrefixTick,eulerPrefixWorkTick]

private theorem eulerPrefix_at_run (live : Lanes) (held : EulerPrefixPark k) (s : EulerPrefixWork) (j : Nat) :
    execute (firstEulerPrefixTick live) j (eulerPrefixAt held s : FirstEulerPrefixState C k k₀) =
      let z := execute eulerPrefixWorkTick j s
      (eulerPrefixAt held z.1,z.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    cases K : eulerPrefixWorkTick s with
    | mk next out =>
      simp only [execute.eq_2,eulerPrefix_at_step,K,ih]

private theorem eulerPrefix_fence_lift (live : Lanes) (held : FirstEulerHeld k)
    (p base exp : WordHead) (gs l r : List Cell) (park : SharedSiteEulerSeat.Park)
    (ok : Bool) (f : CycleFrame) (j : Nat) :
    let old := eulerWidthSeatAt p base exp gs l r park ok f
    let h := eulerPrefixPark held p base exp gs l r park ok f
    execute (firstEulerPrefixTick live) (j+1) (.prior (.fence (.seating held old)) : FirstEulerPrefixState C k k₀) =
      let z := execute eulerPrefixWorkTick (j+1) (eulerPrefixMount f)
      (eulerPrefixAt h z.1,z.2) := by
  intro old h
  cases K : eulerPrefixWorkTick (eulerPrefixMount f) with
  | mk next out =>
    simp only [old,h,eulerWidthSeatAt,execute.eq_2,firstEulerPrefixTick,K,eulerPrefix_at_run]

private def eulerPrefixLeftAt : Bool → WordHead → WordHead → WordHead → EulerPrefixWork
  | false,q,walk,parked => ⟨.back,q,walk,parked⟩
  | true,q,walk,parked => ⟨.rewind,q,parked,walk⟩

private theorem eulerPrefix_left (rewind : Bool) (qs bs qp qr bp br : List Bool) (parked : WordHead)
    (len : bs.length = qs.length) :
    execute eulerPrefixWorkTick qs.length
      (eulerPrefixLeftAt rewind ⟨qs++qp,qr⟩ ⟨bs++bp,br⟩ parked) =
      (eulerPrefixLeftAt rewind ⟨qp,qs.reverse++qr⟩ ⟨bp,bs.reverse++br⟩ parked,[]) := by
  induction qs generalizing bs qr br with
  | nil =>
    have H : bs = [] := List.length_eq_zero_iff.mp len
    subst bs
    rfl
  | cons q qs ih =>
    cases bs with
    | nil =>
      simp only [List.length_nil,List.length_cons] at len
      omega
    | cons b bs =>
      have len' : bs.length = qs.length := by
        simp only [List.length_cons] at len
        omega
      have K : eulerPrefixWorkTick
          (eulerPrefixLeftAt rewind ⟨(q::qs)++qp,qr⟩ ⟨(b::bs)++bp,br⟩ parked) =
          (eulerPrefixLeftAt rewind ⟨qs++qp,q::qr⟩ ⟨bs++bp,b::br⟩ parked,[]) := by
        cases rewind <;> rfl
      rw [List.length_cons,execute.eq_2,K]
      change execute eulerPrefixWorkTick qs.length
        (eulerPrefixLeftAt rewind ⟨qs++qp,q::qr⟩ ⟨bs++bp,b::br⟩ parked) = _
      rw [ih bs (q::qr) (b::br) len']
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem eulerPrefix_copy (qs bs qp bp br dp : List Bool)
    (len : bs.length = qs.length) :
    execute eulerPrefixWorkTick qs.length ⟨.copy,⟨qp,qs⟩,⟨bp,bs++br⟩,⟨dp,[]⟩⟩ =
      (⟨.copy,⟨qs.reverse++qp,[]⟩,⟨bs.reverse++bp,br⟩,⟨bs.reverse++dp,[]⟩⟩,[]) := by
  induction qs generalizing bs qp bp dp with
  | nil =>
    have H : bs = [] := List.length_eq_zero_iff.mp len
    subst bs
    rfl
  | cons q qs ih =>
    cases bs with
    | nil =>
      simp only [List.length_nil,List.length_cons] at len
      omega
    | cons b bs =>
      have len' : bs.length = qs.length := by
        simp only [List.length_cons] at len
        omega
      have K : eulerPrefixWorkTick ⟨.copy,⟨qp,q::qs⟩,⟨bp,(b::bs)++br⟩,⟨dp,[]⟩⟩ =
          (⟨.copy,⟨q::qp,qs⟩,⟨b::bp,bs++br⟩,⟨b::dp,[]⟩⟩,[]) := rfl
      rw [List.length_cons,execute.eq_2,K]
      change execute eulerPrefixWorkTick qs.length
        ⟨.copy,⟨q::qp,qs⟩,⟨b::bp,bs++br⟩,⟨b::dp,[]⟩⟩ = _
      rw [ih bs (q::qp) (b::bp) (b::dp) len']
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem eulerPrefix_join {s t u : EulerPrefixWork} {i j : Nat}
    (A : execute eulerPrefixWorkTick i s = (t,[]))
    (B : execute eulerPrefixWorkTick j t = (u,[])) :
    execute eulerPrefixWorkTick (i+j) s = (u,[]) := by
  simp only [execute_add,A,B,List.nil_append]

private theorem eulerPrefix_work_exact (qBits prefixBits earlier baseBits oldPast : List Bool)
    (n : Nat) (hq : qBits.length=n) (hb : prefixBits.length=n) :
    execute eulerPrefixWorkTick (3*n+3)
      ⟨.back,⟨qBits.reverse,[]⟩,⟨prefixBits.reverse++earlier,baseBits⟩,⟨oldPast,[]⟩⟩ =
      (⟨.ready,⟨[],qBits⟩,⟨prefixBits.reverse++earlier,baseBits⟩,⟨oldPast,prefixBits⟩⟩,[]) := by
  have fit : prefixBits.length=qBits.length := hb.trans hq.symm
  have revFit : prefixBits.reverse.length=qBits.reverse.length := by
    simpa only [List.length_reverse] using fit
  let behind : WordHead := ⟨earlier,prefixBits++baseBits⟩
  let boundary : WordHead := ⟨prefixBits.reverse++earlier,baseBits⟩
  let dst : WordHead := ⟨oldPast,[]⟩
  let copied : WordHead := ⟨prefixBits.reverse++oldPast,[]⟩
  let qlow : WordHead := ⟨[],qBits⟩
  let qhigh : WordHead := ⟨qBits.reverse,[]⟩
  have A : execute eulerPrefixWorkTick n ⟨.back,qhigh,boundary,dst⟩ =
      (⟨.back,qlow,behind,dst⟩,[]) := by
    simpa only [eulerPrefixLeftAt,List.length_reverse,hq,
      List.append_nil,List.reverse_reverse] using
      eulerPrefix_left false qBits.reverse prefixBits.reverse [] [] earlier baseBits dst revFit
  have A' : execute eulerPrefixWorkTick 1 ⟨.back,qlow,behind,dst⟩ =
      (⟨.copy,qlow,behind,dst⟩,[]) := rfl
  have B : execute eulerPrefixWorkTick n ⟨.copy,qlow,behind,dst⟩ =
      (⟨.copy,qhigh,boundary,copied⟩,[]) := by
    simpa only [hq,List.append_nil] using eulerPrefix_copy qBits prefixBits [] earlier baseBits oldPast fit
  have B' : execute eulerPrefixWorkTick 1 ⟨.copy,qhigh,boundary,copied⟩ =
      (⟨.rewind,qhigh,boundary,copied⟩,[]) := rfl
  have C : execute eulerPrefixWorkTick n ⟨.rewind,qhigh,boundary,copied⟩ =
      (⟨.rewind,qlow,boundary,⟨oldPast,prefixBits⟩⟩,[]) := by
    simpa only [eulerPrefixLeftAt,List.length_reverse,hq,List.append_nil,List.reverse_reverse] using
      eulerPrefix_left true qBits.reverse prefixBits.reverse [] [] oldPast [] boundary revFit
  have C' : execute eulerPrefixWorkTick 1 ⟨.rewind,qlow,boundary,⟨oldPast,prefixBits⟩⟩ =
      (⟨.ready,qlow,boundary,⟨oldPast,prefixBits⟩⟩,[]) := rfl
  have total : n+(1+(n+(1+(n+1)))) = 3*n+3 := by omega
  simpa only [total] using eulerPrefix_join A (eulerPrefix_join A'
    (eulerPrefix_join B (eulerPrefix_join B' (eulerPrefix_join C C'))))

private theorem eulerPrefix_right_blank (h : WordHead) (blank : h.rest = []) :
    h = ⟨h.past,[]⟩ := by
  cases h
  cases blank
  rfl

/-- Exact suffix at the reached width fence. The three width passes
use only the original inner modulus, history and selected result
head. Only the fresh right suffix of that result head is written;
its old result remains in precisely the same past. -/
theorem mounted_first_euler_prefix_at_fence (live : Lanes) (held : FirstEulerHeld k)
    (p base exp : WordHead) (gs l r : List Cell) (park : SharedSiteEulerSeat.Park)
    (ok : Bool) (f : CycleFrame) (qBits prefixBits earlier baseBits : List Bool) (n : Nat)
    (hq : qBits.length=n) (hb : prefixBits.length=n)
    (Q : f.modulus = ⟨qBits.reverse,[]⟩)
    (M : f.multiplier = ⟨prefixBits.reverse++earlier,baseBits⟩)
    (Z : (selectRoles f.roles f.tapes).t0.rest = []) :
    let t := selectRoles f.roles f.tapes
    let final : CycleFrame :=
      ⟨f.roles,issuePhysical f.roles ⟨⟨t.t0.past,prefixBits⟩,t.t1,t.t2⟩,
        ⟨[],qBits⟩,f.multiplier,f.left,f.here⟩
    execute (firstEulerPrefixTick live) (3*n+3)
      (.prior (.fence (.seating held (eulerWidthSeatAt p base exp gs l r park ok f))) :
        FirstEulerPrefixState C k k₀) =
      (.ready (.seating held (eulerWidthSeatAt p base exp gs l r park ok final)),[]) := by
  intro t final
  have D : (selectRoles f.roles f.tapes).t0 = ⟨t.t0.past,[]⟩ :=
    eulerPrefix_right_blank _ Z
  have H : eulerPrefixMount f =
      ⟨.back,⟨qBits.reverse,[]⟩,⟨prefixBits.reverse++earlier,baseBits⟩,⟨t.t0.past,[]⟩⟩ := by
    simp only [eulerPrefixMount,Q,M,D]
  have F := eulerPrefix_work_exact qBits prefixBits earlier baseBits t.t0.past n hq hb
  have J := eulerPrefix_fence_lift (C:=C) (k₀:=k₀) live held p base exp gs l r park ok f (3*n+2)
  have size : 3*n+2+1 = 3*n+3 := by omega
  dsimp only at J
  rw [size,H,F] at J
  simpa only [eulerPrefixAt,EulerPrefixPark.put,eulerPrefixPark,final,t,M] using J

/-- The admitted original Euler path supplies both the recorded prefix
and the right-fenced selected result head used at the next inlet.
These are adjacent physical boundaries; the suffix is the one
charged extraction and performs no modular multiplication. -/
theorem mounted_first_euler_prefix_extract_from_width_with_spare (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n (p-a%p)
    let priorBits := canonicalBits n ((p-a%p)^(p/4)%p)
    ∃ (rows : List Digit) (frame : CycleFrame) (earlier : List Bool) (before : Nat),
      let moved : CycleFrame :=
        ⟨frame.roles,frame.tapes,⟨qBits.reverse,[]⟩,⟨priorBits.reverse++earlier,baseBits⟩,
          frame.left,frame.here⟩
      let t := selectRoles frame.roles frame.tapes
      let loaded : CycleFrame :=
        ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
          ⟨[],qBits⟩,moved.multiplier,frame.left,frame.here⟩
      let seatAt := fun f =>
        eulerWidthSeatAt prime ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩ [.start] [.start]
          (rows.map .raw ++ [.stop]) park ok f
      let fence : FirstEulerWidthState C k k₀ := .fence (.seating held (seatAt moved))
      execute (firstEulerWidthTick live) (before+(n+1)) (.working (.seating held s)) = (fence,[]) ∧
      execute (firstEulerPrefixTick live) (3*n+3) (.prior fence) =
        (.ready (.seating held (seatAt loaded)),[]) ∧
      ResultReissue.EulerSpareFrame n loaded := by
  intro prime boot msb s e ok qBits baseBits priorBits
  obtain ⟨rows,frame,_,earlier,_,before,_,_,_,_,_,_,Z,S,_,_,B⟩ :=
    mounted_first_euler_width_retreat_from_seek_with_result_and_spare (C:=C) (k₀:=k₀) live held park ps n w p a
      hpFit hpBig hp4 haFit hNZ
  let moved : CycleFrame :=
    ⟨frame.roles,frame.tapes,⟨qBits.reverse,[]⟩,⟨priorBits.reverse++earlier,baseBits⟩,
      frame.left,frame.here⟩
  have Hq : qBits.length=n := by simp only [qBits,List.length_map,encode_length]
  have Hb : priorBits.length=n := canonicalBits_length n _
  have J := mounted_first_euler_prefix_at_fence (C:=C) (k₀:=k₀) live held prime ⟨[],baseBits⟩
    ⟨e.reverse++[],[]⟩ [.start] [.start] (rows.map .raw ++ [.stop]) park ok
    moved qBits priorBits earlier baseBits n Hq Hb rfl rfl Z
  let t := selectRoles frame.roles frame.tapes
  let loaded : CycleFrame :=
    ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
      ⟨[],qBits⟩,moved.multiplier,frame.left,frame.here⟩
  have K : ResultReissue.EulerSpareFrame n loaded := by
    simpa only [loaded,ResultReissue.EulerSpareFrame,select_issue,t] using S
  exact ⟨rows,frame,earlier,before,B,J,K⟩

/-- The original width-to-extraction receipt on the same execution. -/
theorem mounted_first_euler_prefix_extract_from_width (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let ok := decide ((p-a%p)^((p-1)/2)%p=1)
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n (p-a%p)
    let priorBits := canonicalBits n ((p-a%p)^(p/4)%p)
    ∃ (rows : List Digit) (frame : CycleFrame) (earlier : List Bool) (before : Nat),
      let moved : CycleFrame :=
        ⟨frame.roles,frame.tapes,⟨qBits.reverse,[]⟩,⟨priorBits.reverse++earlier,baseBits⟩,
          frame.left,frame.here⟩
      let t := selectRoles frame.roles frame.tapes
      let loaded : CycleFrame :=
        ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
          ⟨[],qBits⟩,moved.multiplier,frame.left,frame.here⟩
      let seatAt := fun f =>
        eulerWidthSeatAt prime ⟨[],baseBits⟩ ⟨e.reverse++[],[]⟩ [.start] [.start]
          (rows.map .raw ++ [.stop]) park ok f
      let fence : FirstEulerWidthState C k k₀ := .fence (.seating held (seatAt moved))
      execute (firstEulerWidthTick live) (before+(n+1)) (.working (.seating held s)) = (fence,[]) ∧
      execute (firstEulerPrefixTick live) (3*n+3) (.prior fence) =
        (.ready (.seating held (seatAt loaded)),[]) := by
  obtain ⟨rows,frame,earlier,before,B,J,_⟩ :=
    mounted_first_euler_prefix_extract_from_width_with_spare (C:=C) (k₀:=k₀) live held park ps n w p a
      hpFit hpBig hp4 haFit hNZ
  exact ⟨rows,frame,earlier,before,B,J⟩


private abbrev EulerRootSweep := ConductorPowerReclaim.Sweep.Work

private structure EulerRootOuter (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  park : SharedSiteEulerSeat.Park
  base : WordHead
  exponent : WordHead
  sourceLeft : List Cell
  sourceRight : List Cell

private structure EulerRootSeedHold (k : Nat) where
  outer : EulerRootOuter k
  roles : TapeRoles
  factor : WordHead
  modulus : WordHead
  multiplier : WordHead

private def eulerRootSeedStart (f : CycleFrame) : EulerRootSweep :=
  let t := selectRoles f.roles f.tapes
  ⟨.forward,.retire t.t1 false,t.t2,f.left,f.here⟩

private def eulerRootSeedHold (outer : EulerRootOuter k) (f : CycleFrame) : EulerRootSeedHold k :=
  ⟨outer,f.roles,(selectRoles f.roles f.tapes).t0,f.modulus,f.multiplier⟩

private def eulerRootIssue (park : EulerRootSeedHold k) (old : WordHead) (z : EulerRootSweep) : CycleFrame :=
  ⟨park.roles.next,issuePhysical park.roles ⟨park.factor,old,z.dest⟩,
    park.modulus,park.multiplier,z.left,z.here⟩

inductive FirstEulerRootState (C k k₀ : Nat) where
  | prior (old : FirstEulerPrefixState C k k₀)
  | seeding (held : EulerRootSeedHold k) (work : EulerRootSweep)
  | product (held : EulerRootOuter k) (work : MultiplierState)
  | ready (held : EulerRootOuter k) (frame : CycleFrame)

/-- Opt-in direct product, only from the actual true Euler outcome.
Use the already mounted prefix and history read head. The first new
row is the old Sweep's first row on the companion and blank append
head; the old modulus, base and exponent are never remounted. -/
def firstEulerRootTick (live : Lanes) :
    FirstEulerRootState C k k₀ → FirstEulerRootState C k k₀ × List Event
  | .prior (.ready (.seating outer (.run p gs park (.running (.done true f base exp) l r)))) =>
      let hold := eulerRootSeedHold ⟨outer,p,gs,park,base,exp,l,r⟩ f
      (.seeding hold (ConductorPowerReclaim.Sweep.tick (eulerRootSeedStart f)).1,[])
  | .prior s =>
      let z := firstEulerPrefixTick live s
      (.prior z.1,z.2)
  | .seeding held s =>
      if s.mode = .ready then
        match s.source with
        | .retire old false => (.product held.outer (.boundary (eulerRootIssue held old s)),[])
        | _ => (.seeding held s,[])
      else (.seeding held (ConductorPowerReclaim.Sweep.tick s).1,[])
  | .product held (.halted f) => (.ready held f,[])
  | .product held s => (.product held (multiplierTick s).1,[])
  | s@(.ready _ _) => (s,[])

private def eulerRootMulDone : MultiplierState → Bool
  | .halted _ => true
  | _ => false

private theorem eulerRootZeroCol (n p : Nat) :
    (encode n 0 0 p).map Digit.x = canonicalBits n 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [encode,canonicalBits,List.map_cons,Nat.zero_div,List.cons.injEq,true_and]
    exact ih _

/-- Proof-only view for the existing attached_product theorem.
Its unused Lane.power field is not a mounted input. -/
private def eulerRootProofLane (roles : TapeRoles) (zero old factor modulus reader base exp : WordHead) :
    ConductorFixedScalarTape.Lane :=
  ⟨roles.next,zero.past,factor.past,old.past,modulus.past,reader.past,
    ⟨roles,factor.past,old.past,zero.past,modulus.past,reader.past,base.past,exp.past⟩⟩

private theorem eulerRootInlet_eq (roles : TapeRoles) (n p : Nat)
    (zero old factor modulus reader base exp : WordHead) (pm : List Bool)
    (Q : modulus = ⟨pm,(encode n 0 0 p).map Digit.p⟩) (Z : zero.rest = canonicalBits n 0)
    (R : old.rest = []) :
    let l := eulerRootProofLane roles zero old factor modulus reader base exp
    ConductorFixedScalarTape.issueProduct (ConductorFixedScalarTape.productShell l n p) reader factor =
      ⟨roles.next,issuePhysical roles ⟨factor,old,zero⟩,modulus,reader,[.start],[]⟩ := by
  intro l
  let z : ThreeTapes := ⟨⟨zero.past,(encode n 0 0 p).map Digit.x⟩,
    ⟨[],(encode n 0 0 p).map Digit.y⟩,⟨old.past,[]⟩⟩
  let k := roles.next
  have B : ConductorFixedScalarTape.productShell l n p =
      ⟨k,issuePhysical k {z with t1 := ⟨[],[]⟩},⟨modulus.past,(encode n 0 0 p).map Digit.p⟩,
        ⟨[],[]⟩,[.start],[]⟩ := by
    change (⟨k,issuePhysical k {selectRoles k (issuePhysical k z) with t1 := ⟨[],[]⟩},
      ⟨modulus.past,(encode n 0 0 p).map Digit.p⟩,⟨[],[]⟩,[.start],[]⟩ : CycleFrame) = _
    rw [select_issue]
  have z0 : z.t0 = zero := by
    change (⟨zero.past,(encode n 0 0 p).map Digit.x⟩ : WordHead) = zero
    cases zero with
    | mk pa rest => rw [eulerRootZeroCol,← Z]
  have z2 : z.t2 = old := by
    change (⟨old.past,[]⟩ : WordHead) = old
    cases old with
    | mk pa rest => rw [← R]
  have mod0 : (⟨modulus.past,(encode n 0 0 p).map Digit.p⟩ : WordHead) = modulus := by rw [Q]
  rw [B]
  simp only [ConductorFixedScalarTape.issueProduct,ConductorFixedScalarTape.putRoot,select_issue]
  change (⟨roles.next,issuePhysical roles.next ⟨z.t0,factor,z.t2⟩,
    ⟨modulus.past,(encode n 0 0 p).map Digit.p⟩,reader,[.start],[]⟩ : CycleFrame) = _
  rw [z0,z2,mod0]
  exact congrArg (fun t => (⟨roles.next,t,modulus,reader,[.start],[]⟩ : CycleFrame))
    (rotate_issue roles ⟨factor,old,zero⟩)

private theorem eulerRoot_word_square (p y : Nat) (hp4 : p%4=3) (hy : y<p)
    (ok : y^((p-1)/2)%p=1) : (((y*(y^(p/4)%p))%p)^2)%p=y := by
  have H : (p/4+1)*2=(p-1)/2+1 := by omega
  calc
    (((y*(y^(p/4)%p))%p)^2)%p = ((y*y^(p/4))^2)%p := by
      rw [Nat.mul_mod_mod,← Nat.pow_mod]
    _ = y^((p-1)/2+1)%p := by
      rw [Nat.mul_comm y (y^(p/4)),← Nat.pow_succ,← Nat.pow_mul,H]
    _ = y := by
      rw [Nat.pow_succ,← Nat.mod_mul_mod (y^((p-1)/2)) y p,ok,Nat.one_mul,Nat.mod_eq_of_lt hy]

private theorem eulerRoot_at_extracted (live : Lanes) (outer : EulerRootOuter k) (f : CycleFrame)
    (n p y h : Nat) (hq : p<2^n) (hy : y<p) (hh : h<p)
    (S : ResultReissue.EulerSpareFrame n f)
    (Q : f.modulus = ⟨[],(encode n 0 0 p).map Digit.p⟩)
    (X : f.multiplier.rest = canonicalBits n y)
    (Y : (selectRoles f.roles f.tapes).t0.rest = canonicalBits n h) :
    let inlet : FirstEulerState C k k₀ :=
      .seating outer.held (eulerWidthSeatAt outer.prime outer.base outer.exponent
        outer.guide outer.sourceLeft outer.sourceRight outer.park true f)
    ∃ (g : CycleFrame) (time : Nat),
      (selectRoles g.roles g.tapes).t0.rest = canonicalBits n ((y*h)%p) ∧
      time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
      execute (firstEulerRootTick live) time (.prior (.ready inlet)) = (.ready outer g,[]) := by
  intro inlet
  let t := selectRoles f.roles f.tapes
  change t.t1.rest.length=n ∧ t.t2.rest=[] ∧ f.left=[.start] ∧ f.here=[] at S
  obtain ⟨W,Z2,L,R⟩ := S
  let hold := eulerRootSeedHold outer f
  let old : WordHead := ⟨t.t1.rest.reverse++t.t1.past,[]⟩
  let zero : WordHead := ⟨t.t2.past,canonicalBits n 0⟩
  let z : EulerRootSweep := ⟨.ready,.retire old false,zero,[.start],[]⟩
  let init : FirstEulerRootState C k k₀ := .prior (.ready inlet)
  let first := (ConductorPowerReclaim.Sweep.tick (eulerRootSeedStart f)).1
  let next := eulerRootIssue hold old z
  have blank : t.t2 = ⟨t.t2.past,[]⟩ := eulerPrefix_right_blank t.t2 Z2
  have U : execute ConductorPowerReclaim.Sweep.tick ((2*n+1)+1) (eulerRootSeedStart f) = (z,[]) := by
    have H := ConductorPowerReclaim.Sweep.seed_zero t.t1 n t.t2.past W
    change execute ConductorPowerReclaim.Sweep.tick ((2*n+1)+1)
      ⟨.forward,.retire t.t1 false,t.t2,f.left,f.here⟩ = _
    rw [blank,L,R]
    simpa only [ConductorPowerReclaim.Sweep.cost,show (n+1)+(n+1) = (2*n+1)+1 by omega] using H
  have U' : (execute ConductorPowerReclaim.Sweep.tick (2*n+1) first).1 = z := by
    rw [execute.eq_2] at U
    exact congrArg Prod.fst U
  have Start : firstEulerRootTick live init = (.seeding hold first,[]) := rfl
  obtain ⟨j,hj,A⟩ :=
    retry_before (firstEulerRootTick live) ConductorPowerReclaim.Sweep.tick
      (fun a => decide (a.mode = .ready))
      (fun a => (.seeding hold a : FirstEulerRootState C k k₀))
      (by intro a H; simp only [ConductorPowerReclaim.Sweep.tick,of_decide_eq_true H])
      (by intro a H; simp only [firstEulerRootTick,of_decide_eq_false H,ite_false])
      first z (2*n+1) U'
  have Seed : ChargedSegment (firstEulerRootTick live) init (.seeding hold z) [] (2*n+2) :=
    ⟨j+1,by omega,by simp only [execute.eq_2,Start,A,List.nil_append]⟩
  have Issue : ChargedSegment (firstEulerRootTick (C := C) (k₀ := k₀) live) (.seeding hold z)
      (.product outer (.boundary next)) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  let lane := eulerRootProofLane f.roles zero old t.t0 f.modulus f.multiplier outer.base outer.exponent
  obtain ⟨g,G,_,_,elapsed,helapsed,_,E⟩ :=
    ConductorFixedScalarTape.attached_product lane n p y h f.multiplier t.t0 hq hy hh X Y
  have inlet_eq :
      ConductorFixedScalarTape.issueProduct (ConductorFixedScalarTape.productShell lane n p)
        f.multiplier t.t0 = next :=
    eulerRootInlet_eq f.roles n p zero old t.t0 f.modulus f.multiplier outer.base outer.exponent [] Q rfl rfl
  rw [inlet_eq] at E
  have P := retry_before (firstEulerRootTick live) multiplierTick eulerRootMulDone
    (fun s => (.product outer s : FirstEulerRootState C k k₀))
    (by intro s H; cases s <;> first | rfl | cases H)
    (by intro s H; cases s <;> first | rfl | cases H)
    (.boundary next) (.halted g) elapsed (congrArg Prod.fst E)
  have Stop : ChargedSegment (firstEulerRootTick (C := C) (k₀ := k₀) live) (.product outer (.halted g))
      (.ready outer g) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨time,ht,T⟩ := Seed.join (Issue.join (P.join Stop))
  exact ⟨g,time,G,by omega,T⟩

/-- On the admitted literal true Euler outcome, the actual extraction
feeds one same-bank modular product and returns a word squaring to the
nonzero negative site residue. The original Euler run is not repeated. -/
theorem mounted_first_euler_root_from_extraction (live : Lanes) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p a : Nat)
    (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3) (haFit : a<2^w) (hNZ : a%p≠0)
    (positive : (p-a%p)^((p-1)/2)%p=1) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let boot := FirstEulerReserve.boot
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let s : SharedSiteEulerSeat.State := .seek prime [.start] park msb boot.ports boot.residue
    let e := (canonicalBits n (p/2)).reverse
    let y := p-a%p
    let h := y^(p/4)%p
    let qBits := (encode n 0 0 p).map Digit.p
    let baseBits := canonicalBits n y
    let priorBits := canonicalBits n h
    let u := (y*h)%p
    ∃ (rows : List Digit) (frame : CycleFrame) (earlier : List Bool) (before : Nat)
        (root : CycleFrame) (time : Nat),
      let moved : CycleFrame :=
        ⟨frame.roles,frame.tapes,⟨qBits.reverse,[]⟩,⟨priorBits.reverse++earlier,baseBits⟩,
          frame.left,frame.here⟩
      let t := selectRoles frame.roles frame.tapes
      let loaded : CycleFrame :=
        ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
          ⟨[],qBits⟩,moved.multiplier,frame.left,frame.here⟩
      let r : List Cell := rows.map .raw ++ [.stop]
      let outer : EulerRootOuter k :=
        ⟨held,prime,[.start],park,⟨[],baseBits⟩,⟨e.reverse++[],[]⟩,[.start],r⟩
      let seatAt := fun f => eulerWidthSeatAt prime outer.base outer.exponent [.start] [.start] r park true f
      let fence : FirstEulerWidthState C k k₀ := .fence (.seating held (seatAt moved))
      let extracted : FirstEulerPrefixState C k k₀ := .ready (.seating held (seatAt loaded))
      execute (firstEulerWidthTick live) (before+(n+1)) (.working (.seating held s)) = (fence,[]) ∧
      execute (firstEulerPrefixTick live) (3*n+3) (.prior fence) = (extracted,[]) ∧
      execute (firstEulerRootTick live) time (.prior extracted) = (.ready outer root,[]) ∧
      time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
      (selectRoles root.roles root.tapes).t0.rest = canonicalBits n u ∧ u^2%p=y := by
  intro prime boot msb s e y h qBits baseBits priorBits u
  obtain ⟨rows,frame,earlier,before,W,E,S⟩ :=
    mounted_first_euler_prefix_extract_from_width_with_spare (C:=C) (k₀:=k₀)
      live held park ps n w p a hpFit hpBig hp4 haFit hNZ
  let r : List Cell := rows.map .raw ++ [.stop]
  let outer : EulerRootOuter k :=
    ⟨held,prime,[.start],park,⟨[],baseBits⟩,⟨e.reverse++[],[]⟩,[.start],r⟩
  let t := selectRoles frame.roles frame.tapes
  let loaded : CycleFrame :=
    ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
      ⟨[],qBits⟩,⟨priorBits.reverse++earlier,baseBits⟩,frame.left,frame.here⟩
  have hy : y<p := by dsimp [y]; omega
  have hh : h<p := Nat.mod_lt _ (by omega)
  have Y : (selectRoles loaded.roles loaded.tapes).t0.rest = canonicalBits n h := by
    simp only [loaded,select_issue,priorBits]
  obtain ⟨root,time,P,ht,T⟩ :=
    eulerRoot_at_extracted (C:=C) (k₀:=k₀) live outer loaded n p y h hpFit hy hh S rfl rfl Y
  have ok : decide ((p-a%p)^((p-1)/2)%p=1) = true := decide_eq_true positive
  have sq : u^2%p=y := eulerRoot_word_square p y hp4 hy positive
  exact ⟨rows,frame,earlier,before,root,time,by simpa only [ok] using W,
    by simpa only [ok] using E,T,ht,P,sq⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup
