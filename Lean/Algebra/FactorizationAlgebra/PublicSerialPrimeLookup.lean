import FactorizationAlgebra.PublicPrimeKeyPulse
import FactorizationAlgebra.PublicSerialIngress
import PrimeFieldFactorization.SetupPredicateStream
import PrimeFieldFactorization.SetupSharedSiteEndpoint
import PrimeFieldFactorization.SetupRawCandidateFirstComposite
import PrimeFieldFactorization.SetupSharedSiteEulerSeat
import PrimeFieldFactorization.SetupSharedSiteSmallEuler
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

/-- The divider advances only the old opposed head on this one row.
The added list is its missing left side, not a second recording tape. -/
private def carryEulerOpposed (s : FirstEulerState C k k₀) (past : List Bool) : List Bool :=
  match s with
  | .seating _ (.run _ _ _ (.old (.reduction ⟨.ready _, b::_, _, _⟩ _))) => b::past
  | _ => past

private inductive EulerRejectedBank where
  | untouched (ports : EulerInit.Ports)
  | occupied (frame : CycleFrame) (base exponent : WordHead)

/-- No parked copy of the old `Park`: its actual five trial owners have
moved to the old restoring product. The independently owned residue and
Euler banks are still occupied where the original stop left them. -/
private structure EulerRejectedInlet (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  trial : RawCandidateFirstComposite.State
  residue : EraseHead Cell
  bank : EulerRejectedBank

private def eulerRejectedInlet (held : FirstEulerHeld k) (p : WordHead) (g : List Cell)
    (park : SharedSiteEulerSeat.Park) (past : List Bool) (l r : List Cell)
    (bank : EulerRejectedBank) : Option (EulerRejectedInlet k) :=
  match park.gate,park.raw.rest,past with
  | .finished true [] [.lower ⟨.done true,lp,[]⟩],[],b::bs =>
    some ⟨held,p,g,
      .restoring ⟨⟨.gather,park.raw.past,[]⟩,⟨.gather,lp,[]⟩,⟨.gather,b::bs,[]⟩,
        ConductorUniformSignedIngress.Reset.startTwo park.trialLeft park.trialRight,park.counter⟩,
      ⟨.gather,l,r⟩,bank⟩
  | _,_,_ => none

/-- Only both original rejecting terminal shapes qualify. In particular
a zero residue is not represented by a false Euler-power reply. -/
private def getEulerRejected (s : FirstEulerState C k k₀) (past : List Bool) :
    Option (EulerRejectedInlet k) :=
  match s with
  | .seating h (.run p g park (.old (.refused ⟨.done .zero,[],l,r⟩ ports))) =>
    eulerRejectedInlet h p g park past l r (.untouched ports)
  | .seating h (.run p g park (.running (.done false f base e) l r)) =>
    eulerRejectedInlet h p g park past l r (.occupied f base e)
  | _ => none

private inductive FirstEulerWithSpent (C k k₀ : Nat) where
  | watching (old : FirstEulerState C k k₀) (opposedPast : List Bool)
  | reclaimInlet (owned : EulerRejectedInlet k)

private def startFirstEulerWithSpent (wire : List Bool) (a b : BaseBitPair)
    (work : PublicHigherCutoffOperands.Work k) (req : Option Request)
    (dst : SharedSiteEndpoint.Blank) : FirstEulerWithSpent C k k₀ :=
  .watching (startFirstEuler wire a b work req dst) []

private def requestFirstEulerWithSpent : FirstEulerWithSpent C k k₀ → Option (FirstEulerWithSpent C k k₀)
  | .watching s [] => (requestFirstEuler s).map (fun r => .watching r [])
  | _ => none

/-- One old tick, including the actual last rejecting row. On that same
row surrender the reached trial/residue/Euler owners to the inlet, with
no extra read, false trial, or fabricated blank. This version stops
there; cleaning and releasing the next trial is a separate caller. -/
private def firstEulerWithSpentTick (live : Lanes) :
    FirstEulerWithSpent C k k₀ → FirstEulerWithSpent C k k₀ × List Event
  | .watching s past =>
    let z := firstEulerTick live s
    let past' := carryEulerOpposed s past
    let next : FirstEulerWithSpent C k k₀ :=
      match getEulerRejected z.1 past' with
      | some r => .reclaimInlet r
      | none => .watching z.1 past'
    (next,z.2)
  | s@(.reclaimInlet _) => (s,[])

/-- The native bit read consumes the very same right side and keeps
its bit at the front of the same opposed head's left side. -/
private theorem firstEulerWithSpent_remainder_bit (live : Lanes) (h : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park)
    (u : EulerInit.Ports) (cl : ConductorRemainderTape.Class)
    (b : Bool) (bs past : List Bool) (l r : List Cell) :
    firstEulerWithSpentTick live
        (.watching (.seating h (.run p g park (.old (.reduction ⟨.ready cl,b::bs,l,r⟩ u))))
          past : FirstEulerWithSpent C k k₀) =
      (.watching (.seating h (.run p g park (.old (.reduction ⟨.scan b false,bs,l,r⟩ u))))
        (b::past),[]) := rfl

/-- The old zero-refusal row itself hands the reached residue, untouched
Euler ports and occupied restoring product to the new caller. -/
private theorem firstEulerWithSpent_zero_release (live : Lanes) (h : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park)
    (u : EulerInit.Ports) (past : List Bool) (l r : List Cell) (port : EulerRejectedInlet k)
    (ready : eulerRejectedInlet h p g park past l r (.untouched u) = some port) :
    firstEulerWithSpentTick live
        (.watching (.seating h (.run p g park (.old (.reduction ⟨.done .zero,[],l,r⟩ u))))
          past : FirstEulerWithSpent C k k₀) = (.reclaimInlet port,[]) := by
  change ((match eulerRejectedInlet h p g park past l r (.untouched u) with
    | some i => (.reclaimInlet i : FirstEulerWithSpent C k k₀)
    | none => .watching (.seating h (.run p g park (.old (.refused ⟨.done .zero,[],l,r⟩ u)))) past),
    []) = (.reclaimInlet port,[])
  rw [ready]

private inductive EulerBankReclaim where
  | unused (ports : EulerInit.Ports)
  | wiping (words : Fin 7 → EraseHead Bool) (ruler : EraseHead Cell)

private def beginEulerBankReclaim : EulerRejectedBank → EulerBankReclaim
  | .untouched u => .unused u
  | .occupied f base e =>
    let toErase (h : WordHead) : EraseHead Bool := ⟨.gather,h.past,h.rest⟩
    .wiping (fun i =>
      match i.val with
      | 0 => toErase f.tapes.t0
      | 1 => toErase f.tapes.t1
      | 2 => toErase f.tapes.t2
      | 3 => toErase f.modulus
      | 4 => toErase f.multiplier
      | 5 => toErase base
      | _ => toErase e) ⟨.gather,f.left,f.here⟩

private def eulerBankReclaimTick : EulerBankReclaim → EulerBankReclaim × List Event
  | s@(.unused _) => (s,[])
  | .wiping words ruler =>
    (.wiping (fun i => (eraseHeadTick (words i)).1) (eraseHeadTick ruler).1,[])

private def eulerClearedWord (s : EraseHead Bool) : Option WordHead :=
  match s with
  | ⟨.ready,[],[]⟩ => some ⟨s.past,s.rest⟩
  | _ => none

/-- Return the actual seven cleared physical heads. The finite selector
returns to abc only after all three physical operand tapes are blank.
The separately generated ruler must also have been erased. -/
private def eulerBankReclaimed : EulerBankReclaim → Option EulerInit.Ports
  | .unused u => some u
  | .wiping words ⟨.ready,[],[]⟩ => do
    let a ← eulerClearedWord (words 0)
    let z ← eulerClearedWord (words 1)
    let append ← eulerClearedWord (words 2)
    let p ← eulerClearedWord (words 3)
    let bit ← eulerClearedWord (words 4)
    let base ← eulerClearedWord (words 5)
    let e ← eulerClearedWord (words 6)
    pure ⟨.abc,⟨base,p,a,z⟩,append,bit,e⟩
  | _ => none

private theorem eulerBankReclaim_run (words : Fin 7 → EraseHead Bool) (ruler : EraseHead Cell) (j : Nat) :
    execute eulerBankReclaimTick j (.wiping words ruler) =
      (.wiping (fun i => (execute eraseHeadTick j (words i)).1) (execute eraseHeadTick j ruler).1,[]) := by
  induction j generalizing words ruler with
  | zero => rfl
  | succ j ih => exact ih _ _

/-- An on-run clock for the simultaneous word and ruler erasers. Each
hypothesis refers to an actual returned head extent, including history. -/
private theorem eulerBankReclaimed_at (words : Fin 7 → EraseHead Bool) (l r : List Cell) (j : Nat)
    (W : ∀ i, ∃ a b, words i = ⟨.gather,a,b⟩ ∧ eraseCost a b ≤ j)
    (R : eraseCost l r ≤ j) :
    eulerBankReclaimed
      (execute eulerBankReclaimTick j (.wiping words ⟨.gather,l,r⟩)).1 =
      some FirstEulerReserve.boot.ports := by
  have E (i : Fin 7) : (execute eraseHeadTick j (words i)).1 = ⟨.ready,[],[]⟩ := by
    obtain ⟨a,b,H,K⟩ := W i
    rw [H]
    exact congrArg Prod.fst (eraseHeadAtCap a b j K)
  have w : (fun i => (execute eraseHeadTick j (words i)).1) =
      fun _ => (⟨.ready,[],[]⟩ : EraseHead Bool) := funext E
  have z := congrArg Prod.fst (eraseHeadAtCap l r j R)
  rw [eulerBankReclaim_run,w,z]
  rfl

private structure EulerReclaimWork (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  trial : RawCandidateFirstComposite.State
  residue : EraseHead Cell
  bank : EulerBankReclaim

private def EulerRejectedInlet.beginReclaim (s : EulerRejectedInlet k) : EulerReclaimWork k :=
  ⟨s.held,s.prime,s.guide,s.trial,s.residue,beginEulerBankReclaim s.bank⟩

/-- The trial reset, residue wipe and extra Euler erasers run in one
fixed product. None touches the loaned original modulus or guide. -/
private def eulerReclaimProduct (s : EulerReclaimWork k) : EulerReclaimWork k × List Event :=
  (⟨s.held,s.prime,s.guide,(RawCandidateFirstComposite.tick s.trial).1,
    (eraseHeadTick s.residue).1,(eulerBankReclaimTick s.bank).1⟩,[])

private theorem eulerReclaimProduct_run (s : EulerReclaimWork k) (j : Nat) :
    execute eulerReclaimProduct j s =
      (⟨s.held,s.prime,s.guide,(execute RawCandidateFirstComposite.tick j s.trial).1,
        (execute eraseHeadTick j s.residue).1,(execute eulerBankReclaimTick j s.bank).1⟩,[]) := by
  induction j generalizing s with
  | zero => cases s; rfl
  | succ j ih => exact ih (eulerReclaimProduct s).1

private def eulerReclaimReserve (s : EulerReclaimWork k) : Option FirstEulerReserve :=
  match s.residue with
  | ⟨.ready,[],[]⟩ => (eulerBankReclaimed s.bank).map (fun u => ⟨u,⟨s.residue.rest⟩⟩)
  | _ => none

/-- The existing trial controller only issues .next on ready false.
An equal exclusive endpoint has actual ready true, with no writer. -/
private def eulerTrialExhausted : RawCandidateFirstComposite.Work → Bool
  | ⟨⟨.ready,[],[]⟩,⟨.ready,[],[]⟩,⟨.ready,[],[]⟩,
      .original ⟨.ready,_,_⟩,⟨.ready true,_,_,_,_⟩⟩ => true
  | _ => false

private inductive FirstEulerRearming (C k k₀ : Nat) where
  | following (s : FirstEulerWithSpent C k k₀)
  | cleaning (s : EulerReclaimWork k)
  | exhausted (held : FirstEulerHeld k) (p : WordHead) (g : List Cell)
      (trial : RawCandidateFirstComposite.Work) (reserve : FirstEulerReserve)

private def eulerReclaimReturn (s : EulerReclaimWork k) : Option (FirstEulerRearming C k k₀) := do
  let u ← eulerReclaimReserve s
  match s.trial with
  | .next port =>
    let h : FirstRetryHeld C k := ⟨originalGate s.held.serial s.prime s.guide,
      s.held.replyPark,s.held.query,s.held.cache⟩
    some (.following (.watching (.retry (.active (.form h port.writer
      ⟨port.lower,port.opposed,port.divisor⟩ .next)) u) []))
  | .restoring t =>
    if eulerTrialExhausted t then some (.exhausted s.held s.prime s.guide t u) else none
  | .rejected _ _ => none

private def eulerRearmWorkTick (s : EulerReclaimWork k) :
    FirstEulerRearming C k k₀ × List Event :=
  match eulerReclaimReturn s with
  | some z => (z,[])
  | none => (.cleaning (eulerReclaimProduct s).1,[])

private def startFirstEulerRearming (wire : List Bool) (a b : BaseBitPair)
    (work : PublicHigherCutoffOperands.Work k) (req : Option Request)
    (dst : SharedSiteEndpoint.Blank) : FirstEulerRearming C k k₀ :=
  .following (startFirstEulerWithSpent wire a b work req dst)

private def requestFirstEulerRearming : FirstEulerRearming C k k₀ → Option (FirstEulerRearming C k k₀)
  | .following s => (requestFirstEulerWithSpent s).map FirstEulerRearming.following
  | _ => none

/-- The first row from reclaimInlet is the first actual cleanup row, not
an adapter tick. The ready output is the old charged writing path, or
an explicit exclusive-endpoint stop. No reset writes the original
modulus, predicate park, query or cache, and no global coordinate is
asserted for either erased left-growing tape. -/
private def firstEulerRearmingTick (live : Lanes) :
    FirstEulerRearming C k k₀ → FirstEulerRearming C k k₀ × List Event
  | .following (.reclaimInlet s) => eulerRearmWorkTick s.beginReclaim
  | .following s =>
    let z := firstEulerWithSpentTick live s
    (.following z.1,z.2)
  | .cleaning s => eulerRearmWorkTick s
  | s@(.exhausted _ _ _ _ _) => (s,[])

namespace CorrectedSmallRefusal

private abbrev Native := SharedSiteEulerSeat.SmallReciprocityEuler.State
private abbrev NativePark := SharedSiteEulerSeat.SmallReciprocityEuler.Parked

/-- Only the trial reset owns the actual saved residue columns. The
large residue destination stays virgin. The original p and its outer
guide do not join either Euler eraser. -/
private structure Work (k : Nat) where
  outer : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  unused : SharedSiteEulerSeat.BlankLeft
  trial : RawCandidateFirstComposite.State
  bank : EulerBankReclaim
  mark : EraseHead EulerExponent.Mark

private def atFalse (outer : FirstEulerHeld k) (p : NativePark) (lp : List Bool)
    (ml mr : List EulerExponent.Mark) (f : CycleFrame) (base exp : WordHead)
    (l r : List Cell) : Work k :=
  ⟨outer,p.prime,p.guide,p.unused,
    .restoring ⟨⟨.gather,p.raw.past,[]⟩,⟨.gather,lp,[]⟩,⟨.gather,[],p.aMSB⟩,
      ConductorUniformSignedIngress.Reset.startTwo l r,p.counter⟩,
    beginEulerBankReclaim (.occupied f base exp),⟨.gather,ml,mr⟩⟩

private def inlet (outer : FirstEulerHeld k) : Native → Option (Work k)
  | .ready p false ml mr f base exp l r =>
    match p.gate,p.raw.rest with
    | .finished true [] [.lower ⟨.done true,lp,[]⟩],[] =>
      some (atFalse outer p lp ml mr f base exp l r)
    | _,_ => none
  | _ => none

private def product (s : Work k) : Work k :=
  { s with
    trial := (RawCandidateFirstComposite.tick s.trial).1
    bank := (eulerBankReclaimTick s.bank).1
    mark := (eraseHeadTick s.mark).1 }

private inductive State (k : Nat) where
  | native (outer : FirstEulerHeld k) (s : Native)
  | cleaning (s : Work k)

private def view (outer : FirstEulerHeld k) (s : Native) : State k :=
  match inlet outer s with
  | some w => .cleaning w
  | none => .native outer s

/-- Retag the actual corrected terminal row, not a second comparison.
The following row already does parallel work on disjoint owners. -/
private def step : State k → State k × List Event
  | .native outer s =>
    (view outer (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1,[])
  | .cleaning w => (.cleaning (product w),[])

private theorem ready_idle (outer : FirstEulerHeld k) (s : Native)
    (K : (inlet outer s).isSome = true) :
    (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1 = s := by
  cases s with
  | ready => rfl
  | inlet | high | native | zero | bad => simp [inlet] at K

private theorem to_small_row (outer : FirstEulerHeld k) (s : Native)
    (K : (inlet outer s).isSome = false) :
    step (view outer s) =
      (view outer (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1,[]) := by
  cases H : inlet outer s with
  | none => simp only [view,H,step]
  | some w => simp [H] at K

/-- Consume the checked local negative verdict on its literal returned
frame. The same row installs the actual restoring head, and the next
row is the first paid parallel reset. No repeated arithmetic or read. -/
private theorem mounted_corrected_false_reclaim (outer : FirstEulerHeld k)
    (start : Native) (p : NativePark) (lp : List Bool)
    (ml mr : List EulerExponent.Mark) (f : CycleFrame) (base exp : WordHead)
    (l r : List Cell) (B : Nat)
    (gate : p.gate = .finished true [] [.lower ⟨.done true,lp,[]⟩])
    (raw : p.raw.rest = [])
    (trace : ChargedSegment SharedSiteEulerSeat.SmallReciprocityEuler.tick start
      (.ready p false ml mr f base exp l r) [] B) :
    let w := atFalse outer p lp ml mr f base exp l r
    ChargedSegment step (view outer start) (.cleaning w) [] B ∧
      ChargedSegment step (view outer start) (.cleaning (product w)) [] (B+1) := by
  intro w
  obtain ⟨n,nb,E⟩ := trace
  let endState : Native := .ready p false ml mr f base exp l r
  have E' : (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n start).1 = endState :=
    congrArg Prod.fst E
  have ret : view outer endState = .cleaning w := by
    simp [view,inlet,endState,gate,raw,w]
  have lift := retry_before step SharedSiteEulerSeat.SmallReciprocityEuler.tick
    (fun s => (inlet outer s).isSome) (view outer)
    (ready_idle outer) (to_small_row outer) start endState n E'
  rw [ret] at lift
  obtain ⟨j,jb,L⟩ := lift
  have A : ChargedSegment step (view outer start) (.cleaning w) [] B :=
    ⟨j,jb.trans nb,L⟩
  have D : ChargedSegment step (.cleaning w) (.cleaning (product w)) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  exact ⟨A,A.join D⟩

/-- Read the actual independent cleanup clocks at one common cap.
No additional residue owner is introduced. -/
private def cleanedAt (n : Nat) (s : Work k) : Work k :=
  { s with
    trial := (execute RawCandidateFirstComposite.tick n s.trial).1
    bank := (execute eulerBankReclaimTick n s.bank).1
    mark := (execute eraseHeadTick n s.mark).1 }

private theorem cleaning_run (s : Work k) (n : Nat) :
    execute step n (.cleaning s) = (.cleaning (cleanedAt n s),[]) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2,step]
    change execute step n (.cleaning (product s)) = _
    rw [ih]
    cases s
    rfl

private theorem next_idle (port : RawCandidateFirstComposite.Next) (n : Nat) :
    execute RawCandidateFirstComposite.tick n (.next port) = (.next port,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,RawCandidateFirstComposite.tick,ih,List.nil_append]

private theorem raw_next_at_cap (trial : RawCandidateFirstComposite.State)
    (port : RawCandidateFirstComposite.Next) (n cap : Nat) (N : n ≤ cap)
    (E : execute RawCandidateFirstComposite.tick n trial = (.next port,[])) :
    execute RawCandidateFirstComposite.tick cap trial = (.next port,[]) := by
  rw [show cap = n+(cap-n) by omega,execute_add,E]
  exact next_idle port (cap-n)

/-- Complete the authenticated corrected-false cleanup on the very
same lanes. This exposes the real raw successor port and all cleared
Euler owners, not a free release into the outer next writer. -/
private theorem mounted_corrected_cleanup_to_next (outer : FirstEulerHeld k)
    (p : NativePark) (lp : List Bool) (ml mr : List EulerExponent.Mark)
    (f : CycleFrame) (base exp : WordHead) (l r : List Cell)
    (w a endpoint cap : Nat) (counterTail trialTail : List Cell) (rows : List Digit)
    (words : Fin 7 → EraseHead Bool)
    (rawIn : (atFalse outer p lp ml mr f base exp l r).trial =
      .restoring (RawCandidateFirstComposite.restoringAt w a endpoint counterTail trialTail rows []
        (ConductorTrialPrimeTape.candidate w a).reverse))
    (bankIn : (atFalse outer p lp ml mr f base exp l r).bank =
      .wiping words ⟨.gather,f.left,f.here⟩)
    (width : 2 ≤ w) (W : rows.length = w) (next : a+1 < endpoint) (fit : endpoint < 2^w)
    (rawCap : 2*w+2+1 ≤ cap)
    (wordCap : ∀ i, ∃ x y, words i = ⟨.gather,x,y⟩ ∧ eraseCost x y ≤ cap)
    (rulerCap : eraseCost f.left f.here ≤ cap)
    (markCap : eraseCost ml mr ≤ cap) :
    let init := atFalse outer p lp ml mr f base exp l r
    let out := cleanedAt cap init
    execute step cap (.cleaning init) = (.cleaning out,[]) ∧
      out.trial = .next (RawCandidateFirstComposite.nextPort w (a+1) endpoint counterTail trialTail) ∧
      eulerBankReclaimed out.bank = some FirstEulerReserve.boot.ports ∧
      out.mark = ⟨.ready,[],[]⟩ ∧
      out.outer = outer ∧ out.prime = p.prime ∧ out.guide = p.guide ∧ out.unused = p.unused := by
  intro init out
  have Q : execute RawCandidateFirstComposite.tick (2*w+2+1) init.trial =
      (.next (RawCandidateFirstComposite.nextPort w (a+1) endpoint counterTail trialTail),[]) := by
    change execute RawCandidateFirstComposite.tick (2*w+2+1)
      (atFalse outer p lp ml mr f base exp l r).trial = _
    rw [rawIn]
    exact RawCandidateFirstComposite.reuse_unspent_on_next w a endpoint counterTail trialTail
      rows W width next fit
  have T : out.trial =
      .next (RawCandidateFirstComposite.nextPort w (a+1) endpoint counterTail trialTail) :=
    congrArg Prod.fst (raw_next_at_cap init.trial _ _ cap rawCap Q)
  have EB : eulerBankReclaimed out.bank = some FirstEulerReserve.boot.ports := by
    change eulerBankReclaimed
      (execute eulerBankReclaimTick cap (atFalse outer p lp ml mr f base exp l r).bank).1 = _
    rw [bankIn]
    exact eulerBankReclaimed_at words f.left f.here cap wordCap rulerCap
  have EM : out.mark = ⟨.ready,[],[]⟩ :=
    congrArg Prod.fst (eraseHeadAtCap ml mr cap markCap)
  exact ⟨cleaning_run init cap,T,EB,EM,rfl,rfl,rfl,rfl⟩

/-- The returned blank exponent marker remains a real parked lane.
The old retry constructor does not have a field for it. -/
private inductive SuccessorFeed (C k k₀ : Nat) where
  | release (w : Work k)
  | retry (mark : EraseHead EulerExponent.Mark) (u : FirstEulerReserve)
      (s : FirstRetryState C k k₀)
  | feed (mark : EraseHead EulerExponent.Mark) (outer : FirstEulerHeld k)
      (s : SharedSiteEulerSeat.SmallReciprocityFeed.State)

private def successorHeld (s : Work k) : FirstRetryHeld C k :=
  ⟨originalGate s.outer.serial s.prime s.guide,
    s.outer.replyPark,s.outer.query,s.outer.cache⟩

private def successorRelease (s : Work k) : Option (SuccessorFeed C k k₀) := do
  let ports ← eulerBankReclaimed s.bank
  match s.trial,s.mark with
  | .next port,⟨.ready,[],[]⟩ =>
    some (.retry s.mark ⟨ports,s.unused⟩ (.active (.form (successorHeld s)
      port.writer ⟨port.lower,port.opposed,port.divisor⟩ .next)))
  | _,_ => none

private def successorRequest : SuccessorFeed C k k₀ → Option (SuccessorFeed C k k₀)
  | .retry m u s => (requestHeldRetry s).map (fun q => .retry m u q)
  | _ => none

/-- Only the already-cleaned local branch reaches this release. The
first true seat row becomes the new feed inlet, not an old Euler
continuation. All recorded events of this local branch are internal. -/
private def successorStep (live : Lanes) :
    SuccessorFeed C k k₀ → SuccessorFeed C k k₀ × List Event
  | a@(.release s) =>
    match successorRelease s with
    | some q => (q,[])
    | none => (a,[])
  | .retry m u s =>
    match (firstEulerTick live (.retry s u)).1 with
    | .retry q v => (.retry m v q,[])
    | .seating h seat => (.feed m h (.seeking seat),[])
  | .feed m h s =>
    (.feed m h (SharedSiteEulerSeat.SmallReciprocityFeed.tick s).1,[])

private theorem successor_before_positive (live : Lanes) (m : EraseHead EulerExponent.Mark)
    (u : FirstEulerReserve) (s : FirstRetryState C k k₀) (H : firstEulerPositive s = false) :
    successorStep live (.retry m u s) = (.retry m u (firstRetryTick live s).1,[]) := by
  simp only [successorStep,firstEulerTick,(firstEuler_fence live u s).2 H]

private theorem successor_check_step (live : Lanes) (m : EraseHead EulerExponent.Mark)
    (u : FirstEulerReserve) (h : FirstRetryHeld C k) (i : RawCandidateCounter.Inc)
    (s : RawCandidateTrial.State) (H : trialTerminal s = false) :
    successorStep live (.retry m u (.active (.checking h i s)) : SuccessorFeed C k k₀) =
      (.retry m u (.active (.checking h i (RawCandidateTrial.tick s).1)),[]) := by
  simp only [successorStep,firstEuler_check_step live u h i s H]

/-- The suffix already used by the successor path, starting after
its resume row. A caller that owns the actual checking inlet must not
pay for, or execute, another resume. -/
private theorem successor_already_checking_true_seek {C k k₀ : Nat}
    (live : Lanes) (m : EraseHead EulerExponent.Mark) (u : FirstEulerReserve)
    (h : FirstRetryHeld C k) (owner : Held k) (p : WordHead) (guide : List Cell)
    (i : RawCandidateCounter.Inc) (w a : Nat) (tail : List Cell)
    (view : take h.old = some (owner,p,guide))
    (fit : a<2^w) (big : 2<a) (valid : ConductorTrialPrimeTape.nondivisors a 2) :
    let t := retryTrial w a (RawCandidateTrial.DivisorPorts.two w tail)
    let bs := canonicalBits w a
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bs.reverse,[]⟩]
    let raw := RawCandidateLower.installed bs [] []
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let rs := (encode w 0 0 a).map .raw ++ .stop::tail
    ChargedSegment (successorStep (C:=C) (k₀:=k₀) live)
      (.retry m u (.active (.checking h i t)))
      (.feed m ⟨owner,h.replyPark,h.query,h.cache⟩
        (.seeking (.seek p guide ⟨i,gate,raw,[.start],rs⟩ msb u.ports u.residue))) []
      (((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a)+1) := by
  intro t bs gate raw msb rs
  let z : RawCandidateTrial.State := .testing gate raw (.done true [] msb [.start] rs)
  let checking (q : RawCandidateTrial.State) : SuccessorFeed C k k₀ :=
    .retry m u (.active (.checking h i q))
  have N : ChargedSegment RawCandidateTrial.tick t z [.lower true]
      ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a) := by
    have H := RawCandidateTrial.loaded_prime w a tail [] [] [] fit big valid
    simp only [List.append_nil] at H
    exact H
  obtain ⟨n,nc,K⟩ := N
  obtain ⟨j,jc,G⟩ := retry_before (successorStep live) RawCandidateTrial.tick trialTerminal
    checking terminal_idle (successor_check_step live m u h i) t z n (congrArg Prod.fst K)
  have D : ChargedSegment (successorStep live) (checking t) (checking z) []
      ((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a) :=
    ⟨j,jc.trans nc,G⟩
  let seat : SharedSiteEulerSeat.State := .seek p guide ⟨i,gate,raw,[.start],rs⟩ msb u.ports u.residue
  let outer : FirstEulerHeld k := ⟨owner,h.replyPark,h.query,h.cache⟩
  have row := firstEuler_positive_row (k₀:=k₀) live u h owner p guide
    i gate raw msb [.start] rs view
  have F : successorStep live (checking z) = (.feed m outer (.seeking seat),[]) := by
    change
      ((match (firstEulerTick (C:=C) (k₀:=k₀) live (.retry (.active (.checking h i z)) u)).1 with
        | .retry q v => (.retry m v q,[])
        | .seating owner q => (.feed m owner (.seeking q),[])) :
        SuccessorFeed C k k₀ × List Event) = _
    change firstEulerTick live (.retry (.active (.checking h i z)) u) = _ at row
    rw [row]
  have H : ChargedSegment (successorStep live) (checking z)
      (.feed m outer (.seeking seat)) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,F,execute.eq_1,List.nil_append]⟩
  exact D.join H

private theorem successor_feed_execute {C k k₀ : Nat} (live : Lanes)
    (m : EraseHead EulerExponent.Mark) (outer : FirstEulerHeld k)
    (s : SharedSiteEulerSeat.SmallReciprocityFeed.State) (n : Nat) :
    execute (successorStep (C:=C) (k₀:=k₀) live) n (.feed m outer s) =
      (.feed m outer (execute SharedSiteEulerSeat.SmallReciprocityFeed.tick n s).1,[]) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,successorStep,ih,List.nil_append]

/-- Keep the observed terminal bit of the already-owned checking run.
Only its actual true stop launches the old seat row and the small feed.
The prime and guide are taken from the same measured owner; Mark and
the Euler reserve are not opened by this suffix. -/
private theorem successor_observed_true_loaded_feed {C k k₀ : Nat}
    (live : Lanes) (m : EraseHead EulerExponent.Mark) (u : FirstEulerReserve)
    (h : FirstRetryHeld C k) (owner : Held k) (i : RawCandidateCounter.Inc)
    (ps : List Bool) (nu w p a : Nat) (tail : List Cell)
    (view : take h.old = some (owner,⟨ps,canonicalBits nu p⟩,[.start]))
    (pFit : p<2^nu) (fit : a<2^w) (big : 2<a) :
    let prime : WordHead := ⟨ps,canonicalBits nu p⟩
    let bs := canonicalBits w a
    let trial := retryTrial w a (RawCandidateTrial.DivisorPorts.two w tail)
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bs.reverse,[]⟩]
    let raw := RawCandidateLower.installed bs [] []
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let divRows : List Cell := (encode w 0 0 a).map .raw ++ .stop :: tail
    let outer : FirstEulerHeld k := ⟨owner,h.replyPark,h.query,h.cache⟩
    let park : SharedSiteEulerSeat.Park := ⟨i,gate,raw,[.start],divRows⟩
    let keep := SharedSiteEulerSeat.SmallReciprocityFeed.carried park msb u.ports u.residue
    let checking (q : RawCandidateTrial.State) : SuccessorFeed C k k₀ :=
      .retry m u (.active (.checking h i q))
    let trialCap := (2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a
    let feedCap := nu+ConductorRemainderTape.cost w nu
    let cls := ConductorRemainderTape.classify (p%a)
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors a 2) ∧
      ChargedSegment (successorStep live) (checking trial)
        (checking (.testing gate raw (.done b qp qr l r))) [] trialCap ∧
      (b=true → ∃ rows : List Digit, rows.length=w ∧ represented Digit.p rows=a ∧
        represented Digit.x rows=p%a ∧
        ChargedSegment (successorStep live) (checking trial)
          (.feed m outer (.work keep
            ⟨prime,[.start],⟨.done cls,[],[.start],rows.map .raw ++ .stop :: tail⟩⟩))
          [] ((trialCap+1)+feedCap)) := by
  intro prime bs trial gate raw msb divRows outer park keep checking trialCap feedCap cls
  obtain ⟨b,qp,qr,l,r,B,heads,R⟩ :=
    RawCandidateTrial.loaded_trial_heads_with_true_stop w a tail [] [] [] fit big
  let stop : RawCandidateTrial.State := .testing gate raw (.done b qp qr l r)
  have oldRun : ChargedSegment RawCandidateTrial.tick trial stop [.lower true] trialCap := by
    simp only [List.append_nil] at R
    exact R
  obtain ⟨n,nb,E⟩ := oldRun
  obtain ⟨j,jb,J⟩ := retry_before (successorStep live) RawCandidateTrial.tick trialTerminal
    checking terminal_idle (successor_check_step live m u h i) trial stop n (congrArg Prod.fst E)
  have Prefix : ChargedSegment (successorStep live) (checking trial) (checking stop) [] trialCap :=
    ⟨j,jb.trans nb,J⟩
  refine ⟨b,qp,qr,l,r,B,Prefix,?_⟩
  intro yes
  obtain ⟨QP,QR,DL,DR⟩ := heads yes
  let trueStop : RawCandidateTrial.State := .testing gate raw (.done true [] msb [.start] divRows)
  have Stop : stop = trueStop := by
    change (.testing gate raw (.done b qp qr l r) : RawCandidateTrial.State) =
      .testing gate raw (.done true [] (ConductorTrialPrimeTape.candidate w a).reverse
        [.start] ((encode w 0 0 a).map .raw ++ .stop :: tail))
    rw [yes,QP,QR,DL,DR]
  let seek : SharedSiteEulerSeat.State := .seek prime [.start] park msb u.ports u.residue
  have Erow : successorStep live (checking stop) = (.feed m outer (.seeking seek),[]) := by
    rw [Stop]
    have row := firstEuler_positive_row (k₀:=k₀) live u h owner prime [.start]
      i gate raw msb [.start] divRows view
    change
      ((match (firstEulerTick (C:=C) (k₀:=k₀) live (.retry (.active (.checking h i trueStop)) u)).1 with
        | .retry q v => (.retry m v q,[])
        | .seating owner q => (.feed m owner (.seeking q),[])) :
        SuccessorFeed C k k₀ × List Event) = _
    change firstEulerTick live (.retry (.active (.checking h i trueStop)) u) = _ at row
    rw [row]
  have Dispatch : ChargedSegment (successorStep live) (checking stop)
      (.feed m outer (.seeking seek)) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,Erow,execute.eq_1,List.nil_append]⟩
  obtain ⟨rows,wl,mv,rv,F⟩ :=
    SharedSiteEulerSeat.SmallReciprocityFeed.mounted_from_true_seek nu w p a ps i gate raw
      tail u.ports u.residue pFit fit (by omega)
  let done := SharedSiteEulerSeat.SmallReciprocityFeed.State.work keep
    ⟨prime,[.start],⟨.done cls,[],[.start],rows.map .raw ++ .stop :: tail⟩⟩
  have Feed : ChargedSegment (successorStep (C:=C) (k₀:=k₀) live)
      (.feed m outer (.seeking seek))
      (.feed m outer done) [] feedCap := by
    have Run : execute SharedSiteEulerSeat.SmallReciprocityFeed.tick feedCap (.seeking seek) =
        (done,[cls]) := F
    refine ⟨_,Nat.le_refl _,?_⟩
    rw [successor_feed_execute,Run]
  exact ⟨rows,wl,mv,rv,(Prefix.join Dispatch).join Feed⟩

/-- From the literal cleared successor port, take one real release,
write and rewind the original next frame, then run its true trial and
lend the returned seek into small Feed. The old selector is exposed,
as in mounted_held_prime_seat; its resume is counted. -/
private theorem mounted_successor_true_small_feed (live : Lanes) (s : Work k)
    (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (port : s.trial =
      .next (RawCandidateFirstComposite.nextPort w a endpoint counterTail trialTail))
    (bank : eulerBankReclaimed s.bank = some FirstEulerReserve.boot.ports)
    (mark : s.mark = ⟨.ready,[],[]⟩)
    (fit : a<2^w) (big : 2<a) (valid : ConductorTrialPrimeTape.nondivisors a 2) :
    let h := successorHeld (C:=C) s
    let u : FirstEulerReserve := ⟨FirstEulerReserve.boot.ports,s.unused⟩
    let d := RawCandidateTrial.DivisorPorts.two w trialTail
    let i := retryPending w a endpoint counterTail
    let t := retryTrial w a d
    let unopened : SuccessorFeed C k k₀ := .retry s.mark u (.active (.nextTrial h i t))
    let opened : SuccessorFeed C k k₀ := .retry s.mark u (.resume h i t)
    let bs := canonicalBits w a
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bs.reverse,[]⟩]
    let raw := RawCandidateLower.installed bs [] []
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let rs := (encode w 0 0 a).map .raw++ .stop::trialTail
    let seat : SharedSiteEulerSeat.State :=
      .seek s.prime s.guide ⟨i,gate,raw,[.start],rs⟩ msb u.ports u.residue
    ChargedSegment (successorStep live) (.release s) unopened [] (1+retryFrameCost w) ∧
      successorRequest unopened = some opened ∧
      ChargedSegment (successorStep live) opened (.feed s.mark s.outer (.seeking seat)) []
        (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a)+1) := by
  intro h u d i t unopened opened bs gate raw msb rs seat
  let wrap (q : FirstRetryState C k k₀) : SuccessorFeed C k k₀ := .retry s.mark u q
  let old : FirstRetryState C k k₀ :=
    .active (.form h (RawCandidateCounter.amount w a endpoint counterTail []) (retryPorts d) .next)
  let written : FirstRetryState C k k₀ := .active (.nextTrial h i t)
  have rel : successorStep live (.release s) = (wrap old,[]) := by
    simp [successorStep,successorRelease,port,bank,mark,wrap,old,u,d,h,
      RawCandidateFirstComposite.nextPort,retryPorts,retryBlank]
  have A : ChargedSegment (successorStep live) (.release s) (wrap old) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,rel,execute.eq_1,List.nil_append]⟩
  have B : ChargedSegment (firstRetryTick live) old written [] (retryFrameCost w) :=
    retry_frame (k₀:=k₀) live h .next w a endpoint counterTail d
  obtain ⟨n,nb,E⟩ := B
  obtain ⟨j,jb,J⟩ := retry_before (successorStep live) (firstRetryTick live)
    firstEulerPositive wrap (fun q H => congrArg Prod.fst ((firstEuler_fence live u q).1 H))
    (successor_before_positive live s.mark u) old written n (congrArg Prod.fst E)
  have B' : ChargedSegment (successorStep live) (wrap old) unopened [] (retryFrameCost w) :=
    ⟨j,jb.trans nb,J⟩
  refine ⟨A.join B',rfl,?_⟩
  have Cstep : ChargedSegment (successorStep live) opened (wrap (.active (.checking h i t))) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have ownerEq : (⟨s.outer.serial,h.replyPark,h.query,h.cache⟩ : FirstEulerHeld k) = s.outer := by
    change (⟨s.outer.serial,s.outer.replyPark,s.outer.query,s.outer.cache⟩ : FirstEulerHeld k) = s.outer
    cases s.outer
    rfl
  have D : ChargedSegment (successorStep live) (wrap (.active (.checking h i t)))
      (.feed s.mark ⟨s.outer.serial,h.replyPark,h.query,h.cache⟩ (.seeking seat)) []
      (((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w a)+1) :=
    successor_already_checking_true_seek (k₀:=k₀) live s.mark u h
      s.outer.serial s.prime s.guide i w a trialTail rfl fit big valid
  rw [ownerEq] at D
  simpa only [Nat.add_assoc,List.nil_append] using Cstep.join D

namespace SuccessorMarkLoan

private inductive LoanState (C k k₀ : Nat) where
  | following (old : SuccessorFeed C k k₀)
  | waiting (outer : FirstEulerHeld k) (mark : EraseHead EulerExponent.Mark) (s : Native)
  | issued (outer : FirstEulerHeld k) (s : Native)

private def follow (s : SuccessorFeed C k k₀) : LoanState C k k₀ :=
  match s with
  | .feed mark outer next@(.work _ w) =>
    match w.small.mode with
    | .done _ => .waiting outer mark (.inlet next)
    | _ => .following s
  | _ => .following s

/-- Only at the existing arm row are the real marker sides loaned to
forming. The issued state has no second parked marker. -/
private def armedBoot (p : NativePark) (flip : Bool) (mark : EraseHead EulerExponent.Mark)
    (f : CycleFrame) (base exp : WordHead) (l r : List Cell) : Native :=
  .native p flip .pending
    (.forming ⟨.boot,f.modulus,exp,mark.past,mark.rest⟩ (EulerExponent.takeFrame f base l r))

private def loanStep (live : Lanes) : LoanState C k k₀ → LoanState C k k₀ × List Event
  | .following s =>
    let z := successorStep live s
    (follow z.1,z.2)
  | .waiting outer mark
      (.native p flip .pending (.old (s@(.evaluation (.power (.scan f base exp)) l r)))) =>
    match exp.rest with
    | [] => (.issued outer (armedBoot p flip mark f base exp l r),[])
    | _::_ => (.waiting outer mark (.native p flip .pending (.old (EulerInit.control s).1)),[])
  | .waiting outer mark s =>
    (.waiting outer mark (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1,[])
  | .issued outer s =>
    (.issued outer (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1,[])

private def initializing (outer : FirstEulerHeld k) (mark : EraseHead EulerExponent.Mark)
    (p : NativePark) (flip : Bool) (u : EulerInit.Inactive) (s : EulerInit.Work) :
    LoanState C k k₀ :=
  .waiting outer mark (.native p flip .pending (.old (.initialization s u)))

private theorem initializer_row (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (p : NativePark) (flip : Bool)
    (u : EulerInit.Inactive) (s : EulerInit.Work) :
    loanStep live (initializing outer mark p flip u s : LoanState C k k₀) =
      (.waiting outer mark (.native p flip .pending (.old (EulerInit.control (.initialization s u)).1)),[]) :=
  rfl

private theorem init_idle (s : EulerInit.Work) (h : decide (s.m = .ready) = true) :
    (EulerInit.tick s).1 = s := by
  have E : s.m = .ready := of_decide_eq_true h
  simp only [EulerInit.tick,E]

private theorem initializer_active (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (p : NativePark) (flip : Bool)
    (u : EulerInit.Inactive) (s : EulerInit.Work) (h : decide (s.m = .ready) = false) :
    loanStep live (initializing outer mark p flip u s : LoanState C k k₀) =
      (initializing outer mark p flip u (EulerInit.tick s).1,[]) := by
  have E : s.m ≠ .ready := by
    intro E
    simp [E] at h
  rw [initializer_row]
  simp only [EulerInit.control,E,ite_false,initializing]

/-- From the literal nonzero saved feed board, keep the restored Mark
through the existing initializer. The last row is the actual exponent
arm; no Euler powers or extra marker writes have run. -/
private theorem mounted_saved_marked_boot (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held)
    (role : TapeRoles) (cls : SharedSiteEulerSeat.SmallReciprocityFeed.Class)
    (w a rho : Nat) (past : List Bool) (b c : Bool) (bs : List Bool) (guide : List Cell)
    (d e : Digit) (es : List Digit) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (ports : h.ports = EulerInit.ports role pa py po pm seen bp ep [])
    (nz : cls ≠ .zero) (W : (d::e::es).length = w)
    (M : represented Digit.p (d::e::es) = a) (R : represented Digit.x (d::e::es) = rho)
    (big : 1<a) (fit : a<2^w) (lo : 0<rho) (hi : rho<a) :
    let prime : WordHead := ⟨past,b::c::bs⟩
    let s := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime guide (d::e::es) tail
    let p := SharedSiteEulerSeat.SmallReciprocityEuler.parked h prime guide
    let flip := c || e.p
    let f := cycleFrameAt role w 1 0 a pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits w (a-rho)⟩
    let exp : WordHead := ⟨ep,[]⟩
    let r := (d::e::es).map .raw++ .stop::tail
    ChargedSegment (loanStep (C:=C) (k₀:=k₀) live)
      (follow (.feed mark outer (.work h s)))
      (.issued outer (armedBoot p flip mark f base exp [.start] r)) []
      (((2+EulerInit.remountCost w)+1)+1) ∧
    (mark = ⟨.ready,[],[]⟩ →
      armedBoot p flip mark f base exp [.start] r =
        (SharedSiteEulerSeat.SmallReciprocityEuler.tick
          (.native p flip .pending (.old (.evaluation (.power (.scan f base exp)) [.start] r)))).1) := by
  intro prime s p flip f base exp r
  let u := EulerInit.ports role pa py po pm seen bp ep []
  let wrap (z : EulerInit.Work) : LoanState C k k₀ := initializing outer mark p flip u.inactive z
  let start := EulerInit.start (d::e::es) tail bp pm pa py
  have T : execute (loanStep (C:=C) (k₀:=k₀) live) 2 (follow (.feed mark outer (.work h s))) =
      (initializing outer mark p flip h.ports.inactive (EulerInit.residueEntry s.small h.ports),[]) := by
    cases cls with
    | zero => exact (nz rfl).elim
    | one | other => rfl
  rw [ports] at T
  have A : ChargedSegment (loanStep live) (follow (.feed mark outer (.work h s))) (wrap start) [] 2 :=
    ⟨2,Nat.le_refl _,T⟩
  obtain ⟨z,H,Z,L,RR,N,I⟩ := EulerInit.mount_from_residue role (d::e::es) w a rho tail
    bp pm pa py po seen W M R big fit lo hi
  obtain ⟨j,jb,J⟩ := retry_before (loanStep live) EulerInit.tick
    (fun s => decide (s.m = .ready)) wrap init_idle
    (initializer_active live outer mark p flip u.inactive)
    start z (EulerInit.remountCost w) (congrArg Prod.fst H)
  have B : ChargedSegment (loanStep live) (wrap start) (wrap z) [] (EulerInit.remountCost w) :=
    ⟨j,jb,J⟩
  let armed : Native := .native p flip .pending (.old (.evaluation (.power (.scan f base exp)) [.start] r))
  have eval : EulerInit.readyEntry z u.inactive = .power (.scan f base exp) := by
    simp [EulerInit.readyEntry,u,EulerInit.ports,EulerInit.Ports.inactive,N,I,f,base,exp]
  have Cstep : loanStep live (wrap z) = (.waiting outer mark armed,[]) := by
    change loanStep live (initializing outer mark p flip u.inactive z) = _
    rw [initializer_row]
    simp only [EulerInit.control,Z,ite_true,eval,L,RR,armed,r]
  have Cseg : ChargedSegment (loanStep live) (wrap z) (.waiting outer mark armed) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,Cstep,execute.eq_1,List.nil_append]⟩
  have D : ChargedSegment (loanStep (C:=C) (k₀:=k₀) live) (.waiting outer mark armed)
      (.issued outer (armedBoot p flip mark f base exp [.start] r)) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  refine ⟨((A.join B).join Cseg).join D,?_⟩
  intro blank
  subst mark; rfl

/-- Relate a loaned run to the original native clock. The parked branch
retains the actual guide; the issued branch has no second copy. -/
private def tracks (outer : FirstEulerHeld k) (mark : EraseHead EulerExponent.Mark)
    (q : LoanState C k k₀) (s : Native) : Prop :=
  q = .waiting outer mark s ∨ q = .issued outer s

private theorem tracks_step (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (blank : mark = ⟨.ready,[],[]⟩)
    (q : LoanState C k k₀) (s : Native) (H : tracks outer mark q s) :
    tracks outer mark (loanStep live q).1
      (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1 := by
  rcases H with rfl | rfl
  · subst mark
    cases s with
    | inlet | high | ready | zero | bad => exact Or.inl rfl
    | native p f m s =>
      cases m with
      | stored => exact Or.inl rfl
      | pending =>
        cases s with
        | forming | running => exact Or.inl rfl
        | old s =>
          cases s with
          | reduction | initialization | refused => exact Or.inl rfl
          | evaluation s l r =>
            cases s with
            | low | high | done => exact Or.inl rfl
            | power t =>
              cases t with
              | prepare | multiply | done => exact Or.inl rfl
              | scan frame base exp =>
                cases exp with
                | mk ep rest =>
                  cases rest with
                  | nil => exact Or.inr rfl
                  | cons => exact Or.inl rfl
  · exact Or.inr rfl

private theorem tracks_run (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (blank : mark = ⟨.ready,[],[]⟩)
    (q : LoanState C k k₀) (s : Native) (n : Nat) (H : tracks outer mark q s) :
    tracks outer mark (execute (loanStep live) n q).1
      (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n s).1 := by
  induction n generalizing q s with
  | zero => exact H
  | succ n ih =>
    change tracks outer mark (execute (loanStep live) n (loanStep live q).1).1
      (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n
        (SharedSiteEulerSeat.SmallReciprocityEuler.tick s).1).1
    exact ih _ _ (tracks_step live outer mark blank q s H)

private theorem issued_run (live : Lanes) (outer : FirstEulerHeld k) (s : Native) (n : Nat) :
    execute (loanStep (C:=C) (k₀:=k₀) live) n (.issued outer s) =
      (.issued outer (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n s).1,[]) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,loanStep,ih,List.nil_append]

/-- Strip the already performed marked-boot prefix from the exact old
nonzero native verdict. The first marker write and the returned
corrected verdict are on the same path, with the old total clock cap. -/
private theorem mounted_saved_marked_verdict (live : Lanes) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held)
    (role : TapeRoles) (w p a : Nat) (past : List Bool) (b c : Bool) (bs : List Bool)
    (guide : List Cell) (d e : Digit) (es : List Digit) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (ports : h.ports = EulerInit.ports role pa py po pm seen bp ep [])
    (blank : mark = ⟨.ready,[],[]⟩)
    (W : (d::e::es).length = w) (M : represented Digit.p (d::e::es) = a)
    (R : represented Digit.x (d::e::es) = p%a)
    (fit : a<2^w) (big : 2<a) (odd : a%2=1) (nz : p%a≠0) :
    let prime : WordHead := ⟨past,b::c::bs⟩
    let cls := ConductorRemainderTape.classify (p%a)
    let s := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime guide (d::e::es) tail
    let keep := SharedSiteEulerSeat.SmallReciprocityEuler.parked h prime guide
    let flip := c || e.p
    let f := cycleFrameAt role w 1 0 a pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits w (a-p%a)⟩
    let exp : WordHead := ⟨ep,[]⟩
    let r := (d::e::es).map .raw++ .stop::tail
    let boot := armedBoot keep flip mark f base exp [.start] r
    let first : Native := .native keep flip .pending
      (.forming ⟨.first,f.modulus,exp,[.start],[]⟩ (EulerExponent.takeFrame f base [.start] r))
    let start : LoanState C k k₀ := follow (.feed mark outer (.work h s))
    ∃ (before after : Nat) (ml mr : List EulerExponent.Mark) (g : CycleFrame),
      let ready : Native := .ready keep
        (SharedSiteEulerSeat.SmallReciprocityEuler.corrected flip (decide ((a-p%a)^((a-1)/2)%a=1)))
        ml mr g base ⟨canonicalBits w (a/2)++ep,[]⟩ [.start] r
      before+1+after ≤ SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w a ∧
      execute (loanStep live) before start = (.issued outer boot,[]) ∧
      execute (loanStep (C:=C) (k₀:=k₀) live) 1 (.issued outer boot) = (.issued outer first,[]) ∧
      execute (loanStep (C:=C) (k₀:=k₀) live) after (.issued outer first) = (.issued outer ready,[]) := by
  intro prime cls s keep flip f base exp r boot first start
  let oldStart : Native := .inlet (.work h s)
  have noZero : cls ≠ .zero := fun q => nz ((ConductorRemainderTape.classify_zero _).mp q)
  obtain ⟨Prefix,_⟩ := mounted_saved_marked_boot (C:=C) (k₀:=k₀) live outer mark h role cls
    w a (p%a) past b c bs guide d e es tail pa py po pm seen bp ep
    ports noZero W M R (by omega) fit (Nat.pos_of_ne_zero nz) (Nat.mod_lt _ (by omega))
  obtain ⟨n,_,P⟩ := Prefix
  have P' : execute (loanStep live) n start = (.issued outer boot,[]) := P
  have track := tracks_run live outer mark blank (start : LoanState C k k₀) oldStart n (Or.inl rfl)
  rw [P'] at track
  have pre : (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n oldStart).1 = boot := by
    rcases track with X | X
    · cases X
    · have Y := congrArg (fun q : LoanState C k k₀ =>
          match q with
          | .issued _ x => some x
          | _ => none) X
      exact (Option.some.inj Y).symm
  obtain ⟨ml,mr,g,Whole⟩ :=
    SharedSiteEulerSeat.SmallReciprocityEuler.mounted_saved_nonzero h role w p a
      past b c bs guide d e es tail pa py po pm seen bp ep ports W M R fit big odd nz
  let ready : Native := .ready keep
    (SharedSiteEulerSeat.SmallReciprocityEuler.corrected flip (decide ((a-p%a)^((a-1)/2)%a=1)))
    ml mr g base ⟨canonicalBits w (a/2)++ep,[]⟩ [.start] r
  have W' : ChargedSegment SharedSiteEulerSeat.SmallReciprocityEuler.tick oldStart ready []
      (SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w a) := Whole
  obtain ⟨m,mb,E⟩ := W'
  have idle (j : Nat) :
      execute SharedSiteEulerSeat.SmallReciprocityEuler.tick j ready = (ready,[]) := by
    have row : SharedSiteEulerSeat.SmallReciprocityEuler.tick ready = (ready,[]) := rfl
    induction j with
    | zero => rfl
    | succ j ih => simp only [execute.eq_2,row,ih,List.nil_append]
  have lt : n<m := by
    by_contra hn
    have F : (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n oldStart).1 = ready := by
      rw [show n=m+(n-m) by omega,execute_add,E]
      exact congrArg Prod.fst (idle (n-m))
    have impossible : boot = ready := pre.symm.trans F
    have clash := congrArg (fun s : Native =>
      match s with
      | .ready _ _ _ _ _ _ _ _ _ => true
      | _ => false) impossible
    change false = true at clash
    cases clash
  have wrote : (SharedSiteEulerSeat.SmallReciprocityEuler.tick boot).1 = first := by
    subst mark
    rfl
  have firstRow : execute (loanStep (C:=C) (k₀:=k₀) live) 1 (.issued outer boot) =
      (.issued outer first,[]) := by
    have once := issued_run (C:=C) (k₀:=k₀) live outer boot 1
    change execute (loanStep (C:=C) (k₀:=k₀) live) 1 (.issued outer boot) =
      (.issued outer (SharedSiteEulerSeat.SmallReciprocityEuler.tick boot).1,[]) at once
    rw [wrote] at once
    exact once
  have preFirst :
      (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick (n+1) oldStart).1 = first := by
    rw [execute_add]
    change (SharedSiteEulerSeat.SmallReciprocityEuler.tick
      (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick n oldStart).1).1 = _
    rw [pre]
    exact wrote
  have finish : (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick (m-(n+1)) first).1 = ready := by
    have Q := congrArg Prod.fst E
    rw [show m=(n+1)+(m-(n+1)) by omega,execute_add] at Q
    change (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick (m-(n+1))
      (execute SharedSiteEulerSeat.SmallReciprocityEuler.tick (n+1) oldStart).1).1 = ready at Q
    rw [preFirst] at Q
    exact Q
  have last := issued_run (C:=C) (k₀:=k₀) live outer first (m-(n+1))
  rw [finish] at last
  exact ⟨n,m-(n+1),ml,mr,g,by omega,P',firstRow,last⟩

/-- The selected native terminal owns the real small arithmetic words
and the returned Mark. A tag probe still owns all of these until the
congruence branch is selected. -/
private structure WinnerSnapshot (k : Nat) where
  held : FirstEulerHeld k
  keep : NativePark
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark
  frame : CycleFrame
  base : WordHead
  exponent : WordHead
  sourceLeft : List Cell
  sourceRight : List Cell

private def WinnerSnapshot.verdict (s : WinnerSnapshot k) : LoanState C k k₀ :=
  .issued s.held (.ready s.keep true s.markLeft s.markRight s.frame s.base s.exponent
    s.sourceLeft s.sourceRight)

private structure WinnerPark (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  trial : SharedSiteEulerSeat.Park
  msb : List Bool
  unused : SharedSiteEulerSeat.BlankLeft

private def WinnerSnapshot.park (s : WinnerSnapshot k) : WinnerPark k :=
  ⟨s.held,s.keep.prime,s.keep.guide,
    ⟨s.keep.counter,s.keep.gate,s.keep.raw,s.sourceLeft,s.sourceRight⟩,
    s.keep.aMSB,s.keep.unused⟩

private structure WinnerCleanup where
  bank : EulerBankReclaim
  mark : EraseHead EulerExponent.Mark

private def WinnerSnapshot.clean (s : WinnerSnapshot k) : WinnerCleanup :=
  ⟨beginEulerBankReclaim (.occupied s.frame s.base s.exponent),
    ⟨.gather,s.markLeft,s.markRight⟩⟩

private def WinnerPark.seek (s : WinnerPark k) (ports : EulerInit.Ports) :
    FirstEulerState C k k₀ :=
  .seating s.held (.seek s.prime s.guide s.trial s.msb ports s.unused)

private def winnerCleanTick (s : WinnerCleanup) : WinnerCleanup × List Event :=
  (⟨(eulerBankReclaimTick s.bank).1,(eraseHeadTick s.mark).1⟩,[])

private def winnerPorts (s : WinnerCleanup) : Option EulerInit.Ports :=
  match s.bank,s.mark with
  | b@(.wiping _ _),⟨.ready,[],[]⟩ => eulerBankReclaimed b
  | _,_ => none

private inductive WinnerState (C k k₀ : Nat) where
  | prior (s : LoanState C k k₀)
  | readHigh (s : WinnerSnapshot k)
  | wiping (park : WinnerPark k) (s : WinnerCleanup)
  | unsupported (s : LoanState C k k₀)
  | seated (s : FirstEulerState C k k₀) (mark : EraseHead EulerExponent.Mark)

/-- Probe the original p word in two physical rows. The high-tag row
restores the p head before any cleanup. Only the supported winner
reclaims the arithmetic bank and its actual Mark; the occupied small
residue remains in the retained Park. The returned state stops before
the original full-width seat's first seek row. -/
private def winnerTick (live : Lanes) : WinnerState C k k₀ → WinnerState C k k₀ × List Event
  | .prior (old@(.issued h (.ready p true ml mr f base exponent l r))) =>
    match p.prime.rest with
    | true::rs =>
      (.readHigh ⟨h,{p with prime := p.prime.advance true rs},ml,mr,f,base,exponent,l,r⟩,[])
    | _ => (.unsupported old,[])
  | .prior old =>
    let z := loanStep live old
    (.prior z.1,z.2)
  | .readHigh s =>
    match s.keep.prime.past with
    | [] => (.unsupported s.verdict,[])
    | b::bp =>
      let restored := {s with keep := {s.keep with prime := ⟨bp,b::s.keep.prime.rest⟩}}
      match s.keep.prime.rest with
      | true::_ => (.wiping restored.park restored.clean,[])
      | _ => (.unsupported restored.verdict,[])
  | .wiping parked s =>
    match winnerPorts s with
    | some ports => (.seated (parked.seek ports) s.mark,[])
    | none => (.wiping parked (winnerCleanTick s).1,[])
  | s@(.unsupported _) => (s,[])
  | s@(.seated _ _) => (s,[])

private theorem winnerClearWord_choice (s : EraseHead Bool) :
    eulerClearedWord s = none ∨
      (s = ⟨.ready,[],[]⟩ ∧ eulerClearedWord s = some ⟨[],[]⟩) := by
  rcases s with ⟨m,l,r⟩
  cases m <;> cases l <;> cases r <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩

private theorem winnerWiped (words : Fin 7 → EraseHead Bool) (ruler : EraseHead Cell)
    (ports : EulerInit.Ports) (E : eulerBankReclaimed (.wiping words ruler) = some ports) :
    words = (fun _ => ⟨.ready,[],[]⟩) ∧ ruler = ⟨.ready,[],[]⟩ ∧
      ports = FirstEulerReserve.boot.ports := by
  rcases ruler with ⟨m,l,r⟩
  cases m <;> cases l <;> cases r <;> simp only [eulerBankReclaimed] at E <;> try contradiction
  rcases winnerClearWord_choice (words 0) with z0|⟨w0,z0⟩ <;> simp [z0] at E
  rcases winnerClearWord_choice (words 1) with z1|⟨w1,z1⟩ <;> simp [z1] at E
  rcases winnerClearWord_choice (words 2) with z2|⟨w2,z2⟩ <;> simp [z2] at E
  rcases winnerClearWord_choice (words 3) with z3|⟨w3,z3⟩ <;> simp [z3] at E
  rcases winnerClearWord_choice (words 4) with z4|⟨w4,z4⟩ <;> simp [z4] at E
  rcases winnerClearWord_choice (words 5) with z5|⟨w5,z5⟩ <;> simp [z5] at E
  rcases winnerClearWord_choice (words 6) with z6|⟨w6,z6⟩ <;> simp [z6] at E
  refine ⟨funext (fun i => ?_),rfl,?_⟩
  · have hi := i.isLt
    have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 := by omega
    rcases H with h|h|h|h|h|h|h
    · exact (congrArg words (Fin.ext (b:=0) h)).trans w0
    · exact (congrArg words (Fin.ext (b:=1) h)).trans w1
    · exact (congrArg words (Fin.ext (b:=2) h)).trans w2
    · exact (congrArg words (Fin.ext (b:=3) h)).trans w3
    · exact (congrArg words (Fin.ext (b:=4) h)).trans w4
    · exact (congrArg words (Fin.ext (b:=5) h)).trans w5
    · exact (congrArg words (Fin.ext (b:=6) h)).trans w6
  · exact E.symm

private theorem winnerCleanReady (s : WinnerCleanup) (u : EulerInit.Ports)
    (H : winnerPorts s = some u) :
    (winnerCleanTick s).1 = s ∧ s.mark = ⟨.ready,[],[]⟩ ∧ u = FirstEulerReserve.boot.ports := by
  rcases s with ⟨s,⟨m,ml,mr⟩⟩
  cases s with
  | unused _ => simp [winnerPorts] at H
  | wiping words ruler =>
    cases m <;> cases ml <;> cases mr <;> simp only [winnerPorts] at H <;> try contradiction
    obtain ⟨W,R,U⟩ := winnerWiped words ruler u H
    subst words
    subst ruler
    exact ⟨rfl,rfl,U⟩

private def winnerCleanAt (n : Nat) (s : WinnerCleanup) : WinnerCleanup :=
  ⟨(execute eulerBankReclaimTick n s.bank).1,(execute eraseHeadTick n s.mark).1⟩

private theorem winnerClean_run (s : WinnerCleanup) (n : Nat) :
    execute winnerCleanTick n s = (winnerCleanAt n s,[]) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2]
    change execute winnerCleanTick n (winnerCleanTick s).1 = _
    rw [ih]
    cases s
    rfl

private theorem winnerPrime_low_tags (n p : Nat) (fit : p<2^n) (three : p%4=3) :
    ∃ bits, canonicalBits n p = true::true::bits := by
  have two : 2≤n := by
    by_contra small
    have H : n=0 ∨ n=1 := by omega
    rcases H with rfl | rfl <;> norm_num at fit <;> omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le two
  have N : n=v+2 := by omega
  have A : low p = true := decide_eq_true (by omega)
  have B : low (p/2) = true := decide_eq_true (by omega)
  rw [N]
  refine ⟨canonicalBits v (p/2/2),?_⟩
  change low p :: low (p/2) :: _ = _
  rw [A,B]
  simp only [Nat.zero_div,canonicalBits]

private theorem winnerProbe (live : Lanes) (s : WinnerSnapshot k) (bits : List Bool)
    (tag : s.keep.prime.rest = true::true::bits) :
    execute (winnerTick (C:=C) (k₀:=k₀) live) 2 (.prior s.verdict) =
      (.wiping s.park s.clean,[]) := by
  rcases s with ⟨held,⟨counter,gate,raw,msb,unused,⟨past,rest⟩,guide⟩,ml,mr,f,base,exp,l,r⟩
  change rest = true::true::bits at tag
  subst rest
  rfl

private theorem winnerProbe_one_mod_four (live : Lanes) (s : WinnerSnapshot k) (bits : List Bool)
    (tag : s.keep.prime.rest = true::false::bits) :
    execute (winnerTick (C:=C) (k₀:=k₀) live) 2 (.prior s.verdict) =
      (.unsupported s.verdict,[]) := by
  rcases s with ⟨held,⟨counter,gate,raw,msb,unused,⟨past,rest⟩,guide⟩,ml,mr,f,base,exp,l,r⟩
  change rest = true::false::bits at tag
  subst rest
  rfl

/-- From the existing corrected true receipt, probe the literal p tag,
erase only the actual small bank and its Mark in parallel, and release
the same parked p, guide and unspent candidate to the original positive
seek. No trial, small feed or full-width Euler row is repeated here.
The supplied cap is on the actual reached head extents. -/
private theorem mounted_saved_winner_seek (live : Lanes) (s : WinnerSnapshot k)
    (n p cap : Nat) (pHead : s.keep.prime.rest = canonicalBits n p)
    (fit : p<2^n) (three : p%4=3) (words : Fin 7 → EraseHead Bool)
    (bankIn : s.clean.bank = .wiping words ⟨.gather,s.frame.left,s.frame.here⟩)
    (wordCap : ∀ i, ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap)
    (rulerCap : eraseCost s.frame.left s.frame.here ≤ cap)
    (markCap : eraseCost s.markLeft s.markRight ≤ cap) :
    ChargedSegment (winnerTick (C:=C) (k₀:=k₀) live) (.prior s.verdict)
      (.seated (s.park.seek FirstEulerReserve.boot.ports) ⟨.ready,[],[]⟩) [] ((2+cap)+1) := by
  obtain ⟨bits,tag⟩ := winnerPrime_low_tags n p fit three
  let wrap (w : WinnerCleanup) : WinnerState C k k₀ := .wiping s.park w
  have A : ChargedSegment (winnerTick live) (.prior s.verdict) (wrap s.clean) [] 2 :=
    ⟨2,Nat.le_refl _,winnerProbe live s bits (pHead.trans tag)⟩
  let out := winnerCleanAt cap s.clean
  have W : execute winnerCleanTick cap s.clean = (out,[]) := winnerClean_run _ _
  have K : eulerBankReclaimed out.bank = some FirstEulerReserve.boot.ports := by
    change eulerBankReclaimed (execute eulerBankReclaimTick cap s.clean.bank).1 = _
    rw [bankIn]
    exact eulerBankReclaimed_at words s.frame.left s.frame.here cap wordCap rulerCap
  have B : ∃ ws rr, out.bank = .wiping ws rr := by
    change ∃ ws rr, (execute eulerBankReclaimTick cap s.clean.bank).1 = .wiping ws rr
    rw [bankIn,eulerBankReclaim_run]
    exact ⟨_,_,rfl⟩
  have M : out.mark = ⟨.ready,[],[]⟩ :=
    congrArg Prod.fst (eraseHeadAtCap s.markLeft s.markRight cap markCap)
  have R : winnerPorts out = some FirstEulerReserve.boot.ports := by
    obtain ⟨ws,rr,E⟩ := B
    simpa only [winnerPorts,E,M] using K
  have idle (w : WinnerCleanup) (H : (winnerPorts w).isSome = true) :
      (winnerCleanTick w).1 = w := by
    cases E : winnerPorts w with
    | none => simp [E] at H
    | some u => exact (winnerCleanReady w u E).1
  have go (w : WinnerCleanup) (H : (winnerPorts w).isSome = false) :
      winnerTick live (wrap w) = (wrap (winnerCleanTick w).1,[]) := by
    cases E : winnerPorts w with
    | none => simp only [wrap,winnerTick,E]
    | some _ => simp [E] at H
  have S : ChargedSegment (winnerTick live) (wrap s.clean) (wrap out) [] cap :=
    retry_before (winnerTick live) winnerCleanTick (fun w => (winnerPorts w).isSome)
      wrap idle go s.clean out cap (congrArg Prod.fst W)
  have T : ChargedSegment (winnerTick live) (wrap out)
      (.seated (s.park.seek FirstEulerReserve.boot.ports) ⟨.ready,[],[]⟩) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,wrap,winnerTick,R,M,execute.eq_1,List.nil_append]⟩
  exact (A.join S).join T

end SuccessorMarkLoan

end CorrectedSmallRefusal

/-- The old trial suffix expressed on its actual restoring inlet.
The compatibility false state is used only in this proof's rewrite;
it is not passed to either executable controller. -/
private theorem eulerReclaim_trial_suffix (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (W : rows.length=w) (width : 2≤w)
    (next : a+1<endpoint) (bound : endpoint<2^w) :
    let bs := canonicalBits w a
    let trial : RawCandidateFirstComposite.Work :=
      ⟨⟨.gather,(RawCandidateLower.frame bs).reverse,[]⟩,⟨.gather,bs.reverse,[]⟩,
        ⟨.gather,ConductorTrialPrimeTape.candidate w a,[]⟩,
        ConductorUniformSignedIngress.Reset.startTwo [.start] (rows.map .raw ++ .stop::trialTail),
        RawCandidateFirstComposite.parkedAt w a endpoint counterTail⟩
    execute RawCandidateFirstComposite.tick ((2*w+2)+1) (.restoring trial) =
      (.next (RawCandidateFirstComposite.nextPort w (a+1) endpoint counterTail trialTail),[]) := by
  intro bs trial
  have edge : RawCandidateFirstComposite.tick
      (.rejected (RawCandidateFirstComposite.parkedAt w a endpoint counterTail)
        (RawCandidateFirstComposite.falseAt w a rows trialTail)) = (.restoring trial,[]) := by
    simp [RawCandidateFirstComposite.tick,RawCandidateFirstComposite.falseAt,RawCandidateLower.installed,trial,bs]
  have H := RawCandidateFirstComposite.reuse_false_on_next w a endpoint counterTail trialTail
    rows W width next bound
  rw [show RawCandidateFirstComposite.reuseCost w = ((2*w+2)+1)+1 by
    simp [RawCandidateFirstComposite.reuseCost],execute.eq_2,edge] at H
  simpa only [List.nil_append] using H

/-- The wrapper clocks the real product only until its first ready row. -/
private theorem eulerRearm_before_ready (live : Lanes) (s : EulerReclaimWork k) (j : Nat)
    (fresh : ∀ i<j, eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct i s).1 = none) :
    execute (firstEulerRearmingTick (C:=C) (k₀:=k₀) live) j (.cleaning s) =
      (.cleaning (execute eulerReclaimProduct j s).1,[]) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have first : eulerReclaimReturn (C:=C) (k₀:=k₀) s = none :=
      fresh 0 (Nat.zero_lt_succ _)
    have rest (i : Nat) (hi : i<j) :
        eulerReclaimReturn (C:=C) (k₀:=k₀)
          (execute eulerReclaimProduct i (eulerReclaimProduct s).1).1 = none :=
      fresh (i+1) (by omega)
    have row : firstEulerRearmingTick (C:=C) (k₀:=k₀) live (.cleaning s) =
        (.cleaning (eulerReclaimProduct s).1,[]) := by
      change eulerRearmWorkTick s = _
      unfold eulerRearmWorkTick
      rw [first]
    rw [execute.eq_2,row]
    exact congrArg (fun q : FirstEulerRearming C k k₀ × List Event => (q.1,[] ++ q.2))
      (ih (eulerReclaimProduct s).1 rest)

/-- A common physical component cap is only a bound. The actual elapsed
clock ends at the first qualifying state plus its real release row;
it does not idle through the remaining part of that component cap. -/
private theorem eulerRearm_charged_at (live : Lanes) (s : EulerReclaimWork k) (cap : Nat)
    (ready : (eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct cap s).1).isSome = true) :
    ∃ (j : Nat), j≤cap ∧ ∃ (z : FirstEulerRearming C k k₀),
      eulerReclaimReturn (execute eulerReclaimProduct j s).1 = some z ∧
        execute (firstEulerRearmingTick live) (j+1) (.cleaning s) = (z,[]) := by
  let good (i : Nat) :=
    (eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct i s).1).isSome = true
  have E : ∃ i, good i := ⟨cap,ready⟩
  let j := Nat.find E
  have J : j≤cap := Nat.find_min' E ready
  have G : good j := Nat.find_spec E
  have old (i : Nat) (hi : i<j) :
      eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct i s).1 = none := by
    cases F : eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct i s).1 with
    | none => rfl
    | some z =>
      have K : good i := congrArg Option.isSome F
      have L : j ≤ i := Nat.find_min' E K
      omega
  cases F : eulerReclaimReturn (C:=C) (k₀:=k₀) (execute eulerReclaimProduct j s).1 with
  | none =>
    have bad : false = true := (congrArg Option.isSome F).symm.trans G
    cases bad
  | some z =>
    refine ⟨j,J,z,F,?_⟩
    have H := eulerRearm_before_ready (C:=C) (k₀:=k₀) live s j old
    have row : firstEulerRearmingTick (C:=C) (k₀:=k₀) live
        (.cleaning (execute eulerReclaimProduct j s).1) = (z,[]) := by
      change eulerRearmWorkTick (execute eulerReclaimProduct j s).1 = _
      unfold eulerRearmWorkTick
      rw [F]
    have release : execute (firstEulerRearmingTick (C:=C) (k₀:=k₀) live) 1
        (.cleaning (execute eulerReclaimProduct j s).1) = (z,[]) := by
      rw [execute.eq_2,row]
      rfl
    exact join_empty _ H release

private theorem eulerRearm_inlet_clock (live : Lanes) (s : EulerRejectedInlet k) (j : Nat) :
    execute (firstEulerRearmingTick (C:=C) (k₀:=k₀) live) (j+1) (.following (.reclaimInlet s)) =
      execute (firstEulerRearmingTick live) (j+1) (.cleaning s.beginReclaim) := rfl

private theorem firstEuler_seating_projection (live : Lanes) (held : FirstEulerHeld k)
    (s : SharedSiteEulerSeat.State) (t : Nat) :
    execute (firstEulerTick live) t (.seating held s : FirstEulerState C k k₀) =
      (.seating held (execute SharedSiteEulerSeat.tick t s).1,[]) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,firstEulerTick,ih,List.nil_append]

/-- The reduction inlet which the original seat actually reaches.
This is a view of its owners, not another reducer or input mount. -/
private def eulerReductionAt (held : FirstEulerHeld k) (p : WordHead) (g : List Cell)
    (park : SharedSiteEulerSeat.Park) (u : EulerInit.Ports) (s : ConductorRemainderTape.State) :
    FirstEulerState C k k₀ :=
  .seating held (.run p g park (.old (.reduction s u)))

private theorem eulerWithSpent_reduction_step (live : Lanes) (held : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park) (u : EulerInit.Ports)
    (s : ConductorRemainderTape.State) (past : List Bool)
    (openRow : ∀ c, s.mode ≠ .done c) :
    let inlet := eulerReductionAt (C:=C) (k₀:=k₀) held p g park u s
    firstEulerWithSpentTick live (.watching inlet past) =
      (.watching (eulerReductionAt held p g park u (ConductorRemainderTape.tick s).1)
        (carryEulerOpposed inlet past),[]) := by
  intro inlet
  rcases s with ⟨m,bs,l,r⟩
  cases m with
  | done c => exact (openRow c rfl).elim
  | ready | scan | back | bad => rfl

/-- Only the existing remainder bit-read changes the two sides of the
owned dividend. This is the same prefix relation as the trial reducer,
now on the literal Euler wrapper carry and its existing reduction row. -/
private theorem eulerWithSpent_opposed_frame (held : FirstEulerHeld k) (p : WordHead)
    (g : List Cell) (park : SharedSiteEulerSeat.Park) (u : EulerInit.Ports)
    (s : ConductorRemainderTape.State) (past : List Bool) :
    (carryEulerOpposed (eulerReductionAt (C:=C) (k₀:=k₀) held p g park u s) past).reverse ++
      (ConductorRemainderTape.tick s).1.input = past.reverse ++ s.input := by
  rcases s with ⟨m,bs,l,r⟩
  cases m with
  | ready =>
    cases bs <;> simp [eulerReductionAt,carryEulerOpposed,ConductorRemainderTape.tick,
      List.reverse_cons,List.append_assoc]
  | done | bad => rfl
  | scan =>
    cases r with
    | nil => rfl
    | cons a r => cases a <;> first | rfl | cases l <;> rfl
  | back =>
    cases r with
    | nil => rfl
    | cons a r => cases a <;> first | rfl | cases l <;> rfl

/-- Lift the old compute equation to the same charged wrapper, stopping
at the reached reducer boundary rather than padding across its transfer
row. No additional division or dividend construction is performed. -/
private theorem eulerWithSpent_reduction_prefix (live : Lanes) (held : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park) (u : EulerInit.Ports)
    (n : Nat) (s z : ConductorRemainderTape.State) (past : List Bool)
    (R : (execute ConductorRemainderTape.tick n s).1 = z) :
    ∃ (j : Nat), j ≤ n ∧ ∃ (spent : List Bool),
      execute (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live) j
          (.watching (eulerReductionAt held p g park u s) past) =
        (.watching (eulerReductionAt held p g park u z) spent,[]) ∧
      spent.reverse ++ z.input = past.reverse ++ s.input := by
  induction n generalizing s past with
  | zero =>
    change s = z at R
    subst z
    exact ⟨0,Nat.zero_le _,past,rfl,rfl⟩
  | succ n ih =>
    by_cases D : ∃ c, s.mode = .done c
    · obtain ⟨c,H⟩ := D
      have frozen : ConductorRemainderTape.tick s = (s,[]) := by
        rcases s with ⟨m,bs,l,r⟩
        change m = .done c at H
        subst m
        rfl
      have stay (j : Nat) : (execute ConductorRemainderTape.tick j s).1 = s := by
        induction j with
        | zero => rfl
        | succ j ih' => simpa only [execute.eq_2,frozen] using ih'
      have Q : s = z := (stay (n+1)).symm.trans R
      rw [← Q]
      exact ⟨0,Nat.zero_le _,past,rfl,rfl⟩
    · let cur := eulerReductionAt (C:=C) (k₀:=k₀) held p g park u s
      let f := (ConductorRemainderTape.tick s).1
      let nextPast := carryEulerOpposed cur past
      have S : (execute ConductorRemainderTape.tick n f).1 = z := R
      obtain ⟨j,hj,spent,K,F⟩ := ih f nextPast S
      have Step : firstEulerWithSpentTick live (.watching cur past) =
          (.watching (eulerReductionAt held p g park u f) nextPast,[]) :=
        eulerWithSpent_reduction_step live held p g park u s past (fun c H => D ⟨c,H⟩)
      have Frame : nextPast.reverse ++ f.input = past.reverse ++ s.input :=
        eulerWithSpent_opposed_frame (C:=C) (k₀:=k₀) held p g park u s past
      refine ⟨j+1,Nat.succ_le_succ hj,spent,?_,F.trans Frame⟩
      change execute (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live) (j+1) (.watching cur past) = _
      rw [execute.eq_2,Step]
      exact congrArg (fun q : FirstEulerWithSpent C k k₀ × List Event => (q.1,[] ++ q.2)) K

/-- From the literal `mounted_from_trial` reduction endpoint, the
existing zero computation and its original refusal row reach the real
Euler rejection inlet. The counter, trial rails, both residue markers,
original p and untouched Euler ports are all on this same run. -/
private theorem mounted_zero_reclaim_inlet (live : Lanes) (held : FirstEulerHeld k)
    (ps : List Bool) (n w p a endpoint : Nat) (counterTail trialTail : List Cell)
    (hpFit : p<2^n) (hp : 0<p) (haFit : a<2^w) (ha : 2<a) (zero : a%p=0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let bits := canonicalBits w a
    let i := retryPending w a endpoint counterTail
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits.reverse,[]⟩]
    let tr := (encode w 0 0 a).map .raw ++ .stop::trialTail
    let park : SharedSiteEulerSeat.Park :=
      ⟨i,gate,RawCandidateLower.installed bits [] [],[.start],tr⟩
    let u := FirstEulerReserve.boot.ports
    let s := ConductorRemainderTape.start n w a p []
    let cand := ConductorTrialPrimeTape.candidate w a
    ∃ (rows : List Digit), rows.length=n ∧ represented Digit.p rows=p ∧ represented Digit.x rows=0 ∧
      let rr := rows.map .raw ++ [.stop]
      let trial : RawCandidateFirstComposite.State :=
        .restoring ⟨⟨.gather,(RawCandidateLower.frame bits).reverse,[]⟩,
          ⟨.gather,bits.reverse,[]⟩,⟨.gather,cand,[]⟩,
          ConductorUniformSignedIngress.Reset.startTwo [.start] tr,i⟩
      let port : EulerRejectedInlet k := ⟨held,prime,[.start],trial,⟨.gather,[.start],rr⟩,.untouched u⟩
      ChargedSegment (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live)
        (.watching (eulerReductionAt held prime [.start] park u s) [])
        (.reclaimInlet port) [] (ConductorRemainderTape.cost n w+1) := by
  intro prime bits i gate tr park u s cand
  obtain ⟨rows,wl,mv,rv,E⟩ := ConductorRemainderTape.compute n w a p [] haFit hpFit hp
  have Z : ConductorRemainderTape.classify (a%p) = .zero :=
    (ConductorRemainderTape.classify_zero _).2 zero
  rw [Z] at E
  let rr := rows.map Cell.raw ++ [.stop]
  let z : ConductorRemainderTape.State := ⟨.done .zero,[],[.start],rr⟩
  have R : (execute ConductorRemainderTape.tick (ConductorRemainderTape.cost n w) s).1 = z :=
    congrArg Prod.fst E
  obtain ⟨j,hj,spent,Run,F⟩ :=
    eulerWithSpent_reduction_prefix (C:=C) (k₀:=k₀) live held prime [.start] park u
      (ConductorRemainderTape.cost n w) s z [] R
  change spent.reverse ++ [] = cand.reverse at F
  have S : spent = cand := List.reverse_inj.mp (by simpa only [List.append_nil] using F)
  rw [S] at Run
  let trial : RawCandidateFirstComposite.State :=
    .restoring ⟨⟨.gather,(RawCandidateLower.frame bits).reverse,[]⟩,
      ⟨.gather,bits.reverse,[]⟩,⟨.gather,cand,[]⟩,
      ConductorUniformSignedIngress.Reset.startTwo [.start] tr,i⟩
  let port : EulerRejectedInlet k := ⟨held,prime,[.start],trial,⟨.gather,[.start],rr⟩,.untouched u⟩
  have N : cand ≠ [] := by
    intro hd
    have H : w = 0 := by
      simpa only [cand,ConductorTrialPrimeTape.candidate,List.length_map,encode_length,List.length_nil]
        using congrArg List.length hd
    have bad : a < 1 := by simpa only [H,pow_zero] using haFit
    omega
  have portReady : eulerRejectedInlet held prime [.start] park cand [.start] rr (.untouched u) =
      some port := by
    cases Cw : cand with
    | nil => exact (N Cw).elim
    | cons b bs =>
      simp only [eulerRejectedInlet,park,gate,RawCandidateLower.installed,port,trial,Cw,List.append_nil]
  have Step : firstEulerWithSpentTick (C:=C) (k₀:=k₀) live
        (.watching (eulerReductionAt held prime [.start] park u z) cand) = (.reclaimInlet port,[]) :=
    firstEulerWithSpent_zero_release (C:=C) (k₀:=k₀) live held prime [.start] park u
      cand [.start] rr port portReady
  have Finish : execute (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live) 1
        (.watching (eulerReductionAt held prime [.start] park u z) cand) = (.reclaimInlet port,[]) := by
    rw [execute.eq_2,Step]
    rfl
  exact ⟨rows,wl,mv,rv.trans zero,j+1,Nat.succ_le_succ hj,join_empty _ Run Finish⟩

/-- The saved-residue suffix never returns to the opposed divider.
The caller already owns its spent left side. -/
private def eulerSpentPost : EulerExponent.State → Prop
  | .old (.reduction _ _) => False
  | .old (.refused _ _) => False
  | _ => True

private theorem eulerSpentPost_step (s : EulerExponent.State) (H : eulerSpentPost s) :
    eulerSpentPost (EulerExponent.control s).1 := by
  cases s with
  | old s =>
    cases s with
    | reduction s u => exact False.elim H
    | refused s u => exact False.elim H
    | initialization s u =>
      change eulerSpentPost (.old (EulerInit.control (.initialization s u)).1)
      simp only [EulerInit.control]
      split <;> exact True.intro
    | evaluation s l r =>
      cases s with
      | power s =>
        cases s with
        | scan f base exp =>
          simp only [EulerExponent.control]
          split <;> exact True.intro
        | prepare | multiply | done => exact True.intro
      | low | high | done => exact True.intro
  | forming w c =>
    simp only [EulerExponent.control]
    split <;> exact True.intro
  | running => exact True.intro

private theorem eulerSpent_carry_post (held : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park)
    (s : EulerExponent.State) (past : List Bool) (H : eulerSpentPost s) :
    carryEulerOpposed
      (.seating held (.run p g park s) : FirstEulerState C k k₀) past = past := by
  cases s with
  | old s =>
    cases s with
    | reduction s u => exact False.elim H
    | initialization | evaluation | refused => rfl
  | forming | running => rfl

private theorem eulerSpent_rejected_idle (held : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park)
    (s : EulerExponent.State) (past : List Bool) (q : EulerRejectedInlet k)
    (found : getEulerRejected
      (.seating held (.run p g park s) : FirstEulerState C k k₀) past = some q) :
    EulerExponent.control s = (s,[]) := by
  cases s with
  | old s =>
    cases s with
    | refused => rfl
    | reduction | initialization | evaluation => cases found
  | forming => cases found
  | running s l r =>
    cases s with
    | done => rfl
    | power | low | high => cases found

/-- Lift the already checked suffix to its first stored false snapshot.
The old false stop is absorbing; only the row that actually reaches it
changes ownership. Neither power bits nor the final bit are public. -/
private theorem eulerWithSpent_saved_false_prefix (live : Lanes) (held : FirstEulerHeld k)
    (p : WordHead) (g : List Cell) (park : SharedSiteEulerSeat.Park)
    (past : List Bool) (f : CycleFrame) (base exp : WordHead) (l r : List Cell)
    (port : EulerRejectedInlet k)
    (ready : eulerRejectedInlet held p g park past l r (.occupied f base exp) = some port)
    (n : Nat) (s : EulerExponent.State) (post : eulerSpentPost s)
    (fresh : getEulerRejected
      (.seating held (.run p g park s) : FirstEulerState C k k₀) past = none)
    (R : (execute EulerExponent.control n s).1 = .running (.done false f base exp) l r) :
    ∃ j ≤ n, execute (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live) j
        (.watching (.seating held (.run p g park s)) past) = (.reclaimInlet port,[]) := by
  let atRun (u : EulerExponent.State) : FirstEulerState C k k₀ :=
    .seating held (.run p g park u)
  let done : EulerExponent.State := .running (.done false f base exp) l r
  have endReady : getEulerRejected (atRun done) past = some port := ready
  change getEulerRejected (atRun s) past = none at fresh
  change (execute EulerExponent.control n s).1 = done at R
  change ∃ j ≤ n, execute (firstEulerWithSpentTick live) j
    (.watching (atRun s) past) = (.reclaimInlet port,[])
  induction n generalizing s with
  | zero =>
    change s = done at R
    rw [R,endReady] at fresh
    cases fresh
  | succ n ih =>
    let next := (EulerExponent.control s).1
    have finish : (execute EulerExponent.control n next).1 = done := R
    have step : firstEulerTick live (atRun s) = (atRun next,[]) := rfl
    have carry : carryEulerOpposed (atRun s) past = past :=
      eulerSpent_carry_post (C:=C) (k₀:=k₀) held p g park s past post
    cases G : getEulerRejected (atRun next) past with
    | none =>
      have row : firstEulerWithSpentTick live (.watching (atRun s) past) =
          (.watching (atRun next) past,[]) := by
        simp only [firstEulerWithSpentTick,step,carry,G]
      obtain ⟨j,hj,E⟩ := ih next (eulerSpentPost_step s post) G finish
      refine ⟨j+1,Nat.succ_le_succ hj,?_⟩
      rw [execute.eq_2,row]
      exact congrArg (fun q : FirstEulerWithSpent C k k₀ × List Event =>
        (q.1,[]++q.2)) E
    | some q =>
      have idle : EulerExponent.control next = (next,[]) :=
        eulerSpent_rejected_idle (C:=C) (k₀:=k₀) held p g park next past q G
      have still (i : Nat) : (execute EulerExponent.control i next).1 = next := by
        induction i with
        | zero => rfl
        | succ i ih' => simpa only [execute.eq_2,idle] using ih'
      have N : next = done := (still n).symm.trans finish
      have E : getEulerRejected (atRun next) past = some port := by rw [N,endReady]
      have row : firstEulerWithSpentTick live (.watching (atRun s) past) =
          (.reclaimInlet port,[]) := by
        simp only [firstEulerWithSpentTick,step,carry,E]
      exact ⟨1,Nat.succ_le_succ (Nat.zero_le n),by
        simp only [execute.eq_2,row,execute.eq_1,List.nil_append]⟩

/-- At the original seated nonzero trial, a false Euler test transfers
the seven actual word heads and both actual residue sides on the same
charged run. The old counter, all parked rails, and the original p and
guide remain owned; no arithmetic is repeated and no bank is cleared. -/
private theorem mounted_nonzero_false_reclaim_inlet (live : Lanes) (held : FirstEulerHeld k)
    (ps : List Bool) (n w p a endpoint : Nat) (counterTail trialTail : List Cell)
    (hpFit : p<2^n) (hpBig : 2<p) (hpOdd : p%2=1)
    (haFit : a<2^w) (ha : 2<a) (hNZ : a%p≠0)
    (rejected : (p-a%p)^((p-1)/2)%p ≠ 1) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let bits := canonicalBits w a
    let i := retryPending w a endpoint counterTail
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits.reverse,[]⟩]
    let tr := (encode w 0 0 a).map .raw ++ .stop::trialTail
    let park : SharedSiteEulerSeat.Park :=
      ⟨i,gate,RawCandidateLower.installed bits [] [],[.start],tr⟩
    let u := FirstEulerReserve.boot.ports
    let s := ConductorRemainderTape.start n w a p []
    let cand := ConductorTrialPrimeTape.candidate w a
    let e := (canonicalBits n (p/2)).reverse
    let base : WordHead := ⟨[],canonicalBits n (p-a%p)⟩
    let exp : WordHead := ⟨e.reverse++[],[]⟩
    ∃ (rows : List Digit) (frame : CycleFrame),
      rows.length=n ∧ represented Digit.p rows=p ∧ represented Digit.x rows=a%p ∧
      let rr := rows.map .raw ++ [.stop]
      let trial : RawCandidateFirstComposite.State :=
        .restoring ⟨⟨.gather,(RawCandidateLower.frame bits).reverse,[]⟩,
          ⟨.gather,bits.reverse,[]⟩,⟨.gather,cand,[]⟩,
          ConductorUniformSignedIngress.Reset.startTwo [.start] tr,i⟩
      let port : EulerRejectedInlet k :=
        ⟨held,prime,[.start],trial,⟨.gather,[.start],rr⟩,.occupied frame base exp⟩
      ChargedSegment (firstEulerWithSpentTick (C:=C) (k₀:=k₀) live)
        (.watching (eulerReductionAt held prime [.start] park u s) [])
        (.reclaimInlet port) []
        ((ConductorRemainderTape.cost n w+1)+
          ((EulerInit.remountCost n+1)+(1+(EulerExponent.cost n+1))+
            (ResultReissue.powerBudget n e+(n+2)))) := by
  intro prime bits i gate tr park u s cand e base exp
  obtain ⟨rows,wl,mv,rv,E⟩ :=
    ConductorRemainderTape.compute n w a p [] haFit hpFit (by omega)
  let cl := ConductorRemainderTape.classify (a%p)
  let rr := rows.map Cell.raw ++ [.stop]
  let z : ConductorRemainderTape.State := ⟨.done cl,[],[.start],rr⟩
  have R : (execute ConductorRemainderTape.tick (ConductorRemainderTape.cost n w) s).1 = z :=
    congrArg Prod.fst E
  obtain ⟨j,hj,spent,Run,F⟩ :=
    eulerWithSpent_reduction_prefix (C:=C) (k₀:=k₀) live held prime [.start] park u
      (ConductorRemainderTape.cost n w) s z [] R
  change spent.reverse ++ [] = cand.reverse at F
  have S : spent = cand := List.reverse_inj.mp (by simpa only [List.append_nil] using F)
  rw [S] at Run
  let init : EulerExponent.State := .old (.initialization (EulerInit.start rows [] [] [] [] []) u.inactive)
  let atRun (v : EulerExponent.State) : FirstEulerState C k k₀ :=
    .seating held (.run prime [.start] park v)
  have handoff : firstEulerWithSpentTick live
        (.watching (eulerReductionAt (C:=C) (k₀:=k₀) held prime [.start] park u z) cand) =
      (.watching (atRun init) cand,[]) := by
    have nz : cl ≠ .zero := fun h =>
      hNZ ((ConductorRemainderTape.classify_zero _).mp h)
    dsimp only [z]
    cases Cw : cl with
    | zero => exact (nz Cw).elim
    | one | other => rfl
  have One : execute (firstEulerWithSpentTick live) 1
        (.watching (eulerReductionAt (C:=C) (k₀:=k₀) held prime [.start] park u z) cand) =
      (.watching (atRun init) cand,[]) := by
    simp only [execute.eq_2,handoff,execute.eq_1,List.nil_append]
  obtain ⟨frame,out,t,ht,F⟩ := EulerExponent.live_saved_residue .abc n p a rows
    [] [] [] [] [] [] [] [] wl mv rv hpFit hpBig hpOdd hNZ
  have B : decide ((p-a%p)^((p-1)/2)%p=1) = false := decide_eq_false rejected
  have D : execute EulerExponent.control t init =
      (.running (.done (decide ((p-a%p)^((p-1)/2)%p=1)) frame base exp) [.start] rr,
        out++[decide ((p-a%p)^((p-1)/2)%p=1)]) := F
  rw [B] at D
  let trial : RawCandidateFirstComposite.State :=
    .restoring ⟨⟨.gather,(RawCandidateLower.frame bits).reverse,[]⟩,
      ⟨.gather,bits.reverse,[]⟩,⟨.gather,cand,[]⟩,
      ConductorUniformSignedIngress.Reset.startTwo [.start] tr,i⟩
  let port : EulerRejectedInlet k :=
    ⟨held,prime,[.start],trial,⟨.gather,[.start],rr⟩,.occupied frame base exp⟩
  have N : cand ≠ [] := by
    intro hd
    have W : w = 0 := by
      simpa only [cand,ConductorTrialPrimeTape.candidate,List.length_map,encode_length,List.length_nil]
        using congrArg List.length hd
    have bad : a < 1 := by simpa only [W,pow_zero] using haFit
    omega
  have ready : eulerRejectedInlet held prime [.start] park cand [.start] rr
      (.occupied frame base exp) = some port := by
    cases Cw : cand with
    | nil => exact (N Cw).elim
    | cons b bs =>
      simp only [eulerRejectedInlet,park,gate,RawCandidateLower.installed,port,trial,Cw,List.append_nil]
  obtain ⟨v,hv,End⟩ := eulerWithSpent_saved_false_prefix (C:=C) (k₀:=k₀)
    live held prime [.start] park cand frame base exp [.start] rr port ready t init
    True.intro rfl (congrArg Prod.fst D)
  refine ⟨rows,frame,wl,mv,rv,j+(1+v),?_,join_empty _ Run (join_empty _ One End)⟩
  change t ≤ (EulerInit.remountCost n+1)+(1+(EulerExponent.cost n+1))+
    (ResultReissue.powerBudget n e+(n+2)) at ht
  omega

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

/-- Retreat from an already observed record. The original Euler run is
not an input to this physical suffix. -/
private theorem firstEulerWidth_from_populated (live : Lanes) (held : FirstEulerHeld k)
    (prime base exp : WordHead) (gs l r : List Cell) (park : SharedSiteEulerSeat.Park)
    (ok : Bool) (frame : CycleFrame) (n : Nat) (qBits baseBits priorBits earlier : List Bool)
    (Hq : qBits.length=n) (Hb : baseBits.length=n)
    (M : frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩)
    (Q : frame.modulus = ⟨[],qBits⟩) :
    let center : FirstEulerWidthState C k k₀ :=
      .working (.seating held (eulerWidthSeatAt prime base exp gs l r park ok frame))
    let moved := eulerWidthHeads frame ⟨qBits.reverse,[]⟩ ⟨priorBits.reverse++earlier,baseBits⟩
    let final := eulerWidthSeatAt prime base exp gs l r park ok moved
    execute (firstEulerWidthTick live) (n+1) center = (.fence (.seating held final),[]) := by
  intro center moved final
  have Hlen : baseBits.reverse.length = qBits.length := by
    rw [List.length_reverse,Hq,Hb]
  have inlet : eulerWidthHeads frame ⟨[],qBits⟩
      ⟨baseBits.reverse++(priorBits.reverse++earlier),[]⟩ = frame := by
    simpa only [Q,M,List.append_assoc] using eulerWidthHeads_self frame
  let turned : FirstEulerWidthState C k k₀ := .working (.seating held final)
  have Moves : execute (firstEulerWidthTick live) n center = (turned,[]) := by
    have H := firstEulerWidth_moves (C:=C) (k₀:=k₀) live held prime base exp gs l r park ok
      frame qBits baseBits.reverse [] (priorBits.reverse++earlier) [] Hlen
    dsimp only at H
    rw [Hq,inlet] at H
    simpa only [List.reverse_reverse,List.append_nil] using H
  have Fence : firstEulerWidthTick live turned = (.fence (.seating held final),[]) := rfl
  rw [execute_add,Moves]
  change execute (firstEulerWidthTick live) 1 turned = _
  simp only [execute.eq_2,Fence,execute.eq_1,List.nil_append]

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
  let moved := eulerWidthHeads frame ⟨qBits.reverse,[]⟩ ⟨priorBits.reverse++earlier,baseBits⟩
  let final := eulerWidthSeatAt prime base exp [.start] [.start] r park ok moved
  let entry : FirstEulerWidthState C k k₀ := .working (.seating held s)
  let center : FirstEulerWidthState C k k₀ := .working (.seating held old)
  have Hq : qBits.length=n := by simp only [qBits,List.length_map,encode_length]
  have Tail : execute (firstEulerWidthTick live) (n+1) center = (.fence (.seating held final),[]) :=
    firstEulerWidth_from_populated (C:=C) (k₀:=k₀) live held prime base exp [.start] [.start] r
      park ok frame n qBits baseBits priorBits earlier Hq (canonicalBits_length n _) M Q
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
      execute (firstEulerRootTick live) time (.prior (.ready inlet)) = (.ready outer g,[]) ∧
      g.left = [.start] ∧ g.here = [] := by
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
  obtain ⟨g,G,_,_,elapsed,helapsed,_,E,RL,RR⟩ :=
    ConductorFixedScalarTape.attached_product_with_ruler lane n p y h f.multiplier t.t0 hq hy hh X Y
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
  exact ⟨g,time,G,by omega,T,RL,RR⟩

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
  obtain ⟨root,time,P,ht,T,_⟩ :=
    eulerRoot_at_extracted (C:=C) (k₀:=k₀) live outer loaded n p y h hpFit hy hh S rfl rfl Y
  have ok : decide ((p-a%p)^((p-1)/2)%p=1) = true := decide_eq_true positive
  have sq : u^2%p=y := eulerRoot_word_square p y hp4 hy positive
  exact ⟨rows,frame,earlier,before,root,time,by simpa only [ok] using W,
    by simpa only [ok] using E,T,ht,P,sq⟩

/-- Loaned words remain fields of the real product frame: no duplicate owner. -/
private inductive EulerOrientScan where
  | first (traceOne : Bool)
  | even (borrow less : Bool)
  | odd (borrow negate carry highSeen : Bool)

private inductive EulerOrientEnd where
  | even (original : Bool)
  | odd (clearLow : Bool)

private inductive EulerOrientOutput where
  | original | appended

private inductive EulerOrientPhase where
  | aLow
  | aHigh (b : Bool)
  | aBackHigh (b : Bool)
  | aBackLow (b : Bool)
  | scan (s : EulerOrientScan)
  | back (e : EulerOrientEnd)
  | ready (lane : EulerOrientOutput)
  | bad

private structure EulerOrientState (k : Nat) where
  phase : EulerOrientPhase
  outer : EulerRootOuter k
  frame : CycleFrame

private def eulerOrientWord (s : EulerOrientState k) : WordHead :=
  (selectRoles s.frame.roles s.frame.tapes).t0

private def eulerOrientCounter (s : EulerOrientState k) (m : EulerOrientPhase)
    (i : SharedSiteEulerSeat.Counter) : EulerOrientState k :=
  {s with phase := m, outer := {s.outer with park := {s.outer.park with counter := i}}}

private def eulerOrientAt (s : EulerOrientState k) (m : EulerOrientPhase)
    (p x out : WordHead) (guide : List Cell) : EulerOrientState k :=
  let f := s.frame
  let o := {s.outer with prime := p, guide := guide}
  let t := selectRoles f.roles f.tapes
  let ts := issuePhysical f.roles {t with t0 := x}
  ⟨m,o,{f with tapes := ts, multiplier := out}⟩

/-- Paired physical column: the subtrahend is the actual root digit,
not an encoded replacement. Odd trace needs no low output bit. -/
private def eulerOrientColumn (m : EulerOrientScan) (p x : Bool) :
    Option (EulerOrientScan × Option Bool) :=
  match m with
  | .first t =>
    if p then
      let d := xor3 p x false
      let b := borrowOut p x false
      if t then some (.odd b (!x) true false,none)
      else some (.even b (borrowOut x d false),some d)
    else none
  | .even borrow less =>
    let d := xor3 p x borrow
    some (.even (borrowOut p x borrow) (borrowOut x d less),some d)
  | .odd borrow negate carry high =>
    let d := xor3 p x borrow
    let a := if negate then d else x
    some (.odd (borrowOut p x borrow) negate (a && carry) (high || a),some (Bool.xor a carry))

private def eulerOrientSeal (m : EulerOrientScan) :
    Option (EulerOrientEnd × Option Bool) :=
  match m with
  | .even false lt => some (.even lt,none)
  | .odd false _ false high => some (.odd (!high),some false)
  | _ => none

private def eulerOrientWrite (dst : WordHead) (b : Option Bool) : WordHead :=
  match b with
  | none => dst
  | some b => ⟨b::dst.past,[]⟩

private def eulerOrientLeft (w : WordHead) : Option WordHead :=
  match w.past with
  | b::bs => some ⟨bs,b::w.rest⟩
  | [] => none

private def eulerOrientTick (s : EulerOrientState k) : EulerOrientState k × List Event :=
  let i := s.outer.park.counter
  let p := s.outer.prime
  let x := eulerOrientWord s
  let z := s.frame.multiplier
  let g := s.outer.guide
  let bad := ({s with phase := .bad},[])
  match s.phase with
  | .aLow =>
    match i.right,z.rest,g with
    | .raw d::ds,[],[.start] =>
      (eulerOrientCounter s (.aHigh d.p) {i with left := .raw d::i.left, right := ds},[])
    | _,_,_ => bad
  | .aHigh b =>
    match i.right with
    | .raw d::ds =>
      (eulerOrientCounter s (.aBackHigh (b && d.p)) {i with left := .raw d::i.left, right := ds},[])
    | _ => bad
  | .aBackHigh b =>
    match i.left with
    | .raw d::ds =>
      (eulerOrientCounter s (.aBackLow b) {i with left := ds, right := .raw d::i.right},[])
    | _ => bad
  | .aBackLow b =>
    match i.left with
    | .raw d::ds =>
      (eulerOrientCounter s (.scan (.first b)) {i with left := ds, right := .raw d::i.right},[])
    | _ => bad
  | .scan m =>
    match p.rest,x.rest,z.rest with
    | pb::ps,xb::xs,[] =>
      match eulerOrientColumn m pb xb with
      | some (m',b) =>
        (eulerOrientAt s (.scan m') (p.advance pb ps) (x.advance xb xs)
          (eulerOrientWrite z b) (.stop::g),[])
      | none => bad
    | [],[],[] =>
      match eulerOrientSeal m with
      | some (e,b) => (eulerOrientAt s (.back e) p x (eulerOrientWrite z b) g,[])
      | none => bad
    | _,_,_ => bad
  | .back e =>
    match g with
    | .stop::gs =>
      match eulerOrientLeft p,eulerOrientLeft x,eulerOrientLeft z with
      | some p',some x',some z' => (eulerOrientAt s (.back e) p' x' z' gs,[])
      | _,_,_ => bad
    | [.start] =>
      match e with
      | .even b => ({s with phase := .ready (if b then .original else .appended)},[])
      | .odd false => ({s with phase := .ready .appended},[])
      | .odd true =>
        match z.rest with
        | true::rest => (eulerOrientAt s (.ready .appended) p x ⟨z.past,false::rest⟩ g,[])
        | _ => bad
    | _ => bad
  | .ready _ | .bad => (s,[])

/-- The optional extra controller begins with the genuine first counter
read. The unchanged product/running/negative paths are delegated. -/
private inductive FirstEulerOrientState (C k k₀ : Nat) where
  | prior (s : FirstEulerRootState C k k₀)
  | orient (s : EulerOrientState k)

private def firstEulerOrientTick (live : Lanes) :
    FirstEulerOrientState C k k₀ → FirstEulerOrientState C k k₀ × List Event
  | .prior (.ready a f) =>
    let z := eulerOrientTick ⟨.aLow,a,f⟩
    (.orient z.1,z.2)
  | .prior s =>
    let z := firstEulerRootTick live s
    (.prior z.1,z.2)
  | .orient s =>
    let z := eulerOrientTick s
    (.orient z.1,z.2)

/-- The single proof-side scan invariant. keep is the same suspended
physical owner; the scanned/unchecked column lists occur only here.
After T=true's first cell the one-bit deficit in out is intentional. -/
private def EulerOrientScanView (keep s : EulerOrientState k) (m : EulerOrientScan)
    (seen unread : List (Bool × Bool)) (out : List Bool) : Prop :=
  s = eulerOrientAt keep (.scan m)
    ⟨(seen.map Prod.fst).reverse++keep.outer.prime.past,unread.map Prod.fst⟩
    ⟨(seen.map Prod.snd).reverse++(eulerOrientWord keep).past,unread.map Prod.snd⟩
    ⟨out.reverse++keep.frame.multiplier.past,[]⟩
    (List.replicate seen.length .stop++keep.outer.guide)

/-- The result boundary; all three saved heads, both untouched data
heads and the entire off-loan park remain in the values of keep. -/
private def EulerOrientReturn (keep s : EulerOrientState k)
    (lane : EulerOrientOutput) (out : List Bool) : Prop :=
  s = ⟨.ready lane,keep.outer,{keep.frame with multiplier := ⟨keep.frame.multiplier.past,out⟩}⟩

private theorem eulerOrient_return_heads (keep s : EulerOrientState k)
    (lane : EulerOrientOutput) (out : List Bool) (R : EulerOrientReturn keep s lane out) :
    s.outer.prime = keep.outer.prime ∧ s.outer.park.counter = keep.outer.park.counter ∧
    eulerOrientWord s = eulerOrientWord keep ∧ s.outer.guide = keep.outer.guide ∧
    s.frame.multiplier = ⟨keep.frame.multiplier.past,out⟩ := by
  unfold EulerOrientReturn at R
  subst s
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem eulerOrientAt_at (s : EulerOrientState k) (m m' : EulerOrientPhase)
    (p x z p' x' z' : WordHead) (g g' : List Cell) :
    eulerOrientAt (eulerOrientAt s m p x z g) m' p' x' z' g' =
      eulerOrientAt s m' p' x' z' g' := by
  simp only [eulerOrientAt,select_issue]

private theorem eulerOrientAt_restore (s : EulerOrientState k)
    (phase : EulerOrientPhase) (out : WordHead) :
    eulerOrientAt s phase s.outer.prime (eulerOrientWord s) out s.outer.guide =
      ⟨phase,s.outer,{s.frame with multiplier := out}⟩ := by
  rcases s with ⟨m,o,⟨q,t,p,r,l,h⟩⟩
  cases o
  cases q <;> cases t <;> rfl

private theorem eulerOrient_scan_column (keep s : EulerOrientState k)
    (m m' : EulerOrientScan) (pb xb : Bool) (out : Option Bool)
    (seen unread : List (Bool × Bool)) (bits : List Bool)
    (V : EulerOrientScanView keep s m seen ((pb,xb)::unread) bits)
    (F : eulerOrientColumn m pb xb = some (m',out)) :
    ∃ z, eulerOrientTick s = (z,[]) ∧
      EulerOrientScanView keep z m' (seen++[(pb,xb)]) unread (bits++out.toList) := by
  unfold EulerOrientScanView at V
  subst s
  refine ⟨eulerOrientAt keep (.scan m')
    ⟨pb::(seen.map Prod.fst).reverse++keep.outer.prime.past,unread.map Prod.fst⟩
    ⟨xb::(seen.map Prod.snd).reverse++(eulerOrientWord keep).past,unread.map Prod.snd⟩
    (eulerOrientWrite ⟨bits.reverse++keep.frame.multiplier.past,[]⟩ out)
    (.stop::List.replicate seen.length .stop++keep.outer.guide),?_,?_⟩
  · simp only [eulerOrientTick,eulerOrientAt,eulerOrientWord,select_issue,List.map_cons,
      F,WordHead.advance,List.cons_append]
  · cases out <;> simp [EulerOrientScanView,eulerOrientWrite,List.replicate_succ]

/-- Arithmetic fiber of the mounted paired scan. The complement d is a
proof word unless the trace-zero branch actually authored it. The odd
equation includes the false digit from the separately charged seal. -/
private def EulerOrientTailSpec (i z : EulerOrientScan)
    (cols : List (Bool × Bool)) (d out : List Bool) : Prop :=
  let P := cols.map Prod.fst
  let X := cols.map Prod.snd
  let N := (2 : Nat)^cols.length
  let sub := fun (b b' : Bool) => represented id d + represented id X + bitN b =
    represented id P + N*bitN b'
  d.length = cols.length ∧ out.length = cols.length ∧
  match i,z with
  | .even b l,.even b' l' =>
      sub b b' ∧ out = d ∧ l' = PublicHigherCutoffOrder.leBits X d l
  | .odd b neg c hi,.odd b' neg' c' hi' =>
      let S := if neg then d else X
      sub b b' ∧ neg' = neg ∧
      represented id (out ++ [false]) + N*bitN c' = represented id S + bitN c ∧
      (hi' = true ↔ hi = true ∨ represented id S ≠ 0)
  | _,_ => False

/-- After the already-taken first paired column, follow the very same
resident scan for the existing occupied suffix. No proof word is mounted. -/
private theorem eulerOrient_scan_tail (keep s : EulerOrientState k) (i : EulerOrientScan)
    (seen cols : List (Bool × Bool)) (authored : List Bool)
    (nonFirst : match i with | .first _ => False | _ => True)
    (view : EulerOrientScanView keep s i seen cols authored) :
    ∃ (q : EulerOrientState k) (z : EulerOrientScan) (d out : List Bool),
      execute eulerOrientTick cols.length s = (q,[]) ∧
      EulerOrientScanView keep q z (seen ++ cols) [] (authored ++ out) ∧
      EulerOrientTailSpec i z cols d out := by
  have powStep (n : Nat) (b : Bool) :
      (2 : Nat)^(n+1)*bitN b = 2*((2 : Nat)^n*bitN b) := by
    rw [Nat.pow_succ]
    ac_rfl
  have minus (p x b : Bool) :
      bitN (xor3 p x b) + bitN x + bitN b = bitN p + 2*bitN (borrowOut p x b) := by
    simpa [addColumn,xor3] using (column_sub ⟨p,false,x⟩ false b)
  induction cols generalizing s i seen authored with
  | nil =>
    cases i with
    | first => exact False.elim nonFirst
    | even b l =>
      refine ⟨s,.even b l,[],[],rfl,?_,?_⟩
      · simpa only [List.append_nil] using view
      · simp [EulerOrientTailSpec,represented,PublicHigherCutoffOrder.leBits]
    | odd b neg c hi =>
      refine ⟨s,.odd b neg c hi,[],[],rfl,?_,?_⟩
      · simpa only [List.append_nil] using view
      · simp [EulerOrientTailSpec,represented,bitN]
  | cons pair cols ih =>
    obtain ⟨pb,xb⟩ := pair
    cases i with
    | first => exact False.elim nonFirst
    | even b l =>
      let d0 := xor3 pb xb b
      let b1 := borrowOut pb xb b
      let l1 := borrowOut xb d0 l
      obtain ⟨mid,L,M⟩ := eulerOrient_scan_column keep s (.even b l) (.even b1 l1)
        pb xb (some d0) seen cols authored view rfl
      obtain ⟨q,z,d,out,E,V,H⟩ := ih (s:=mid) (i:=.even b1 l1)
        (seen:=seen++[(pb,xb)]) (authored:=authored++[d0]) True.intro
        (by simpa only [Option.toList_some] using M)
      have R : execute eulerOrientTick ((pb,xb)::cols).length s = (q,[]) := by
        simp only [List.length_cons,execute.eq_2,L,E,List.nil_append]
      have W : EulerOrientScanView keep q z (seen++((pb,xb)::cols)) [] (authored++(d0::out)) := by
        simpa only [List.append_assoc,List.singleton_append] using V
      cases z with
      | first t => simp [EulerOrientTailSpec] at H
      | odd b' neg' c' hi' => simp [EulerOrientTailSpec] at H
      | even b' l' =>
        simp only [EulerOrientTailSpec] at H
        obtain ⟨ld,lo,Hd,Ho,Hl⟩ := H
        change represented id d + represented id (cols.map Prod.snd) + bitN b1 =
          represented id (cols.map Prod.fst) + (2 : Nat)^cols.length*bitN b' at Hd
        have C : PublicHigherCutoffOrder.leBits (xb::cols.map Prod.snd) (d0::d) l =
            PublicHigherCutoffOrder.leBits (cols.map Prod.snd) d l1 := by
          rw [PublicHigherCutoffOrder.leBits] ; rfl
        refine ⟨q,.even b' l',d0::d,d0::out,R,W,?_⟩
        simp only [EulerOrientTailSpec]
        refine ⟨by simp only [List.length_cons,ld],by simp only [List.length_cons,lo],?_,
          congrArg (List.cons d0) Ho,Hl.trans C.symm⟩
        have D := minus pb xb b
        change bitN d0 + bitN xb + bitN b = bitN pb + 2*bitN b1 at D
        change represented id (d0::d) + represented id (xb::cols.map Prod.snd) + bitN b =
          represented id (pb::cols.map Prod.fst) + (2 : Nat)^(cols.length+1)*bitN b'
        simp only [represented,id_eq,powStep]
        omega
    | odd b neg c hi =>
      let d0 := xor3 pb xb b
      let b1 := borrowOut pb xb b
      let s0 := if neg then d0 else xb
      let v0 := Bool.xor s0 c
      let c1 := s0 && c
      let hi1 := hi || s0
      obtain ⟨mid,L,M⟩ := eulerOrient_scan_column keep s (.odd b neg c hi) (.odd b1 neg c1 hi1)
        pb xb (some v0) seen cols authored view rfl
      obtain ⟨q,z,d,out,E,V,H⟩ := ih (s:=mid) (i:=.odd b1 neg c1 hi1)
        (seen:=seen++[(pb,xb)]) (authored:=authored++[v0]) True.intro
        (by simpa only [Option.toList_some] using M)
      have R : execute eulerOrientTick ((pb,xb)::cols).length s = (q,[]) := by
        simp only [List.length_cons,execute.eq_2,L,E,List.nil_append]
      have W : EulerOrientScanView keep q z (seen++((pb,xb)::cols)) [] (authored++(v0::out)) := by
        simpa only [List.append_assoc,List.singleton_append] using V
      cases z with
      | first t => simp [EulerOrientTailSpec] at H
      | even b' l' => simp [EulerOrientTailSpec] at H
      | odd b' neg' c' hi' =>
        simp only [EulerOrientTailSpec] at H
        obtain ⟨ld,lo,Hd,Hneg,Hv,Hhi⟩ := H
        subst neg'
        let selected := if neg then d else cols.map Prod.snd
        have pick : (if neg then d0::d else xb::cols.map Prod.snd) = s0::selected := by
          cases neg <;> rfl
        have D := minus pb xb b
        change bitN d0 + bitN xb + bitN b = bitN pb + 2*bitN b1 at D
        change represented id d + represented id (cols.map Prod.snd) + bitN b1 =
          represented id (cols.map Prod.fst) + (2 : Nat)^cols.length*bitN b' at Hd
        have A : bitN v0 + 2*bitN c1 = bitN s0 + bitN c := by
          simpa [v0,c1,addColumn,xor3,carryOut,bitN] using (column_add ⟨s0,false,false⟩ c false)
        change represented id (out++[false]) + (2 : Nat)^cols.length*bitN c' =
          represented id selected + bitN c1 at Hv
        change hi' = true ↔ hi1 = true ∨ represented id selected ≠ 0 at Hhi
        refine ⟨q,.odd b' neg c' hi',d0::d,v0::out,R,W,?_⟩
        simp only [EulerOrientTailSpec]
        refine ⟨by simp only [List.length_cons,ld],by simp only [List.length_cons,lo],?_,True.intro,?_,?_⟩
        · change represented id (d0::d) + represented id (xb::cols.map Prod.snd) + bitN b =
            represented id (pb::cols.map Prod.fst) + (2 : Nat)^(cols.length+1)*bitN b'
          simp only [represented,id_eq,powStep]
          omega
        · change represented id ((v0::out)++[false]) + (2 : Nat)^(cols.length+1)*bitN c' =
            represented id (if neg then d0::d else xb::cols.map Prod.snd) + bitN c
          rw [pick]
          simp only [List.cons_append,represented,id_eq,powStep]
          omega
        · change hi' = true ↔ hi = true ∨
            represented id (if neg then d0::d else xb::cols.map Prod.snd) ≠ 0
          rw [pick,Hhi]
          change (hi || s0) = true ∨ represented id selected ≠ 0 ↔
            hi = true ∨ bitN s0+2*represented id selected ≠ 0
          cases hs : s0 <;> simp [bitN,Nat.add_eq_zero_iff]

private def eulerOrientBackAt (keep : EulerOrientState k) (e : EulerOrientEnd)
    (heads : List (Bool × Bool × Bool)) (pr xr zr : List Bool) : EulerOrientState k :=
  eulerOrientAt keep (.back e)
    ⟨(heads.map Prod.fst)++keep.outer.prime.past,pr⟩
    ⟨(heads.map (fun d => d.2.1))++(eulerOrientWord keep).past,xr⟩
    ⟨(heads.map (fun d => d.2.2))++keep.frame.multiplier.past,zr⟩
    (List.replicate heads.length .stop++keep.outer.guide)

/-- Real parallel rewind, left of exactly the occupied interval just
written. Nothing in any historical prefix is read or changed. -/
private theorem eulerOrient_back_run (keep : EulerOrientState k) (e : EulerOrientEnd)
    (heads : List (Bool × Bool × Bool)) (pr xr zr : List Bool) :
    execute eulerOrientTick heads.length (eulerOrientBackAt keep e heads pr xr zr) =
      (eulerOrientBackAt keep e []
        ((heads.map Prod.fst).reverse++pr)
        ((heads.map (fun d => d.2.1)).reverse++xr)
        ((heads.map (fun d => d.2.2)).reverse++zr),[]) := by
  induction heads generalizing pr xr zr with
  | nil => rfl
  | cons c cs ih =>
    have E : eulerOrientTick (eulerOrientBackAt keep e (c::cs) pr xr zr) =
        (eulerOrientBackAt keep e cs (c.1::pr) (c.2.1::xr) (c.2.2::zr),[]) := by
      let ps := cs.map Prod.fst ++ keep.outer.prime.past
      let xs := cs.map (fun d => d.2.1) ++ (eulerOrientWord keep).past
      let zs := cs.map (fun d => d.2.2) ++ keep.frame.multiplier.past
      let gs := List.replicate cs.length .stop ++ keep.outer.guide
      let src := eulerOrientAt keep (.back e)
        ⟨c.1::ps,pr⟩ ⟨c.2.1::xs,xr⟩ ⟨c.2.2::zs,zr⟩ (.stop::gs)
      have Src : eulerOrientBackAt keep e (c::cs) pr xr zr = src := by
        simp only [eulerOrientBackAt,List.map_cons,List.cons_append,List.length_cons,List.replicate_succ]
        rfl
      have Word : eulerOrientWord src = ⟨c.2.1::xs,xr⟩ := by
        change (selectRoles keep.frame.roles (issuePhysical keep.frame.roles
          {selectRoles keep.frame.roles keep.frame.tapes with t0 := ⟨c.2.1::xs,xr⟩})).t0 = _
        rw [select_issue]
      have Step : eulerOrientTick src =
          (eulerOrientAt src (.back e) ⟨ps,c.1::pr⟩ ⟨xs,c.2.1::xr⟩ ⟨zs,c.2.2::zr⟩ gs,[]) := by
        unfold eulerOrientTick
        rw [Word]
        rfl
      have Keep : eulerOrientAt src (.back e) ⟨ps,c.1::pr⟩ ⟨xs,c.2.1::xr⟩ ⟨zs,c.2.2::zr⟩ gs =
          eulerOrientBackAt keep e cs (c.1::pr) (c.2.1::xr) (c.2.2::zr) :=
        eulerOrientAt_at keep (.back e) (.back e)
          ⟨c.1::ps,pr⟩ ⟨c.2.1::xs,xr⟩ ⟨c.2.2::zs,zr⟩
          ⟨ps,c.1::pr⟩ ⟨xs,c.2.1::xr⟩ ⟨zs,c.2.2::zr⟩ (.stop::gs) gs
      rw [Src,Step,Keep]
    rw [List.length_cons,execute.eq_2,E]
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append]
      using ih (c.1::pr) (c.2.1::xr) (c.2.2::zr)

private def eulerOrientEndLane : EulerOrientEnd → EulerOrientOutput
  | .even pick => if pick then .original else .appended
  | .odd _ => .appended

private def eulerOrientEndBits (e : EulerOrientEnd) (out : List Bool) : List Bool :=
  match e with
  | .odd true => false::out.tail
  | _ => out

/-- This final controlled write happens after the parallel rewind. Its
word is now explicit, enabling direct use of the same return receipt. -/
private theorem eulerOrient_finish_restored (keep : EulerOrientState k)
    (e : EulerOrientEnd) (out : List Bool) (G : keep.outer.guide = [.start])
    (zero : e = .odd true → ∃ tail, out = true::tail) :
    let lane := eulerOrientEndLane e
    let bits := eulerOrientEndBits e out
    let final : EulerOrientState k :=
      ⟨.ready lane,keep.outer,{keep.frame with multiplier := ⟨keep.frame.multiplier.past,bits⟩}⟩
    eulerOrientTick (eulerOrientAt keep (.back e) keep.outer.prime (eulerOrientWord keep)
      ⟨keep.frame.multiplier.past,out⟩ keep.outer.guide) = (final,[]) ∧
    EulerOrientReturn keep final lane bits := by
  dsimp only
  refine ⟨?_,rfl⟩
  rw [eulerOrientAt_restore]
  cases e with
  | even pick =>
    simp only [eulerOrientTick,G,eulerOrientEndLane,eulerOrientEndBits]
  | odd clear =>
    cases clear with
    | false =>
      simp only [eulerOrientTick,G,eulerOrientEndLane,eulerOrientEndBits]
    | true =>
      obtain ⟨tail,rfl⟩ := zero rfl
      let src : EulerOrientState k :=
        ⟨.back (.odd true),keep.outer,{keep.frame with multiplier := ⟨keep.frame.multiplier.past,true::tail⟩}⟩
      have Step : eulerOrientTick src =
          (eulerOrientAt src (.ready .appended) src.outer.prime (eulerOrientWord src)
            ⟨src.frame.multiplier.past,false::tail⟩ src.outer.guide,[]) := by
        simp only [eulerOrientTick,src,G]
      change eulerOrientTick src = _
      rw [Step,eulerOrientAt_restore]
      rfl

/-- Exactly the original candidate after two low-bit probes, not a
second copy and not a read of the held endpoint head. -/
private theorem eulerOrient_tag_reads (outer : EulerRootOuter k) (f : CycleFrame)
    (lo hi : Digit) (tail : List Cell) (R : f.multiplier.rest = [])
    (G : outer.guide = [.start]) (A : outer.park.counter.right = .raw lo::.raw hi::tail) :
    execute eulerOrientTick 4 ⟨.aLow,outer,f⟩ =
      (⟨.scan (.first (lo.p && hi.p)),outer,f⟩,[]) := by
  rcases outer with ⟨held,prime,guide,⟨⟨mode,qp,qr,il,ir⟩,gate,raw,pl,pr⟩,base,exp,l,r⟩
  rcases f with ⟨roles,tapes,modulus,⟨past,rest⟩,fl,fr⟩
  change rest = [] at R
  change guide = [.start] at G
  change ir = .raw lo::.raw hi::tail at A
  subst rest
  subst guide
  subst ir
  rfl

/-- At the real root return the first new row consumes the actual
right-blank projection, not a projected/encoded replacement history. -/
private theorem firstEulerOrient_begins_at_return (live : Lanes) (outer : EulerRootOuter k)
    (g : CycleFrame) (d : Digit) (tail : List Cell)
    (R : g.multiplier.rest = []) (G : outer.guide = [.start])
    (A : outer.park.counter.right = .raw d::tail) :
    firstEulerOrientTick live (.prior (.ready outer g) : FirstEulerOrientState C k k₀) =
      let i := outer.park.counter
      (.orient (eulerOrientCounter ⟨.aLow,outer,g⟩ (.aHigh d.p)
        {i with left := .raw d::i.left, right := tail}),[]) := by
  simp only [firstEulerOrientTick,eulerOrientTick,R,G,A]

private def eulerOrientOldDone : FirstEulerRootState C k k₀ → Bool
  | .ready _ _ => true
  | _ => false

/-- Event-preserving lift up to, but not through, the old absorbing
ready. No universal silence assumption on unresolved old branches. -/
private theorem firstEulerOrient_lift_root (live : Lanes)
    (s z : FirstEulerRootState C k k₀) (n : Nat) (out : List Event)
    (T : execute (firstEulerRootTick live) n s = (z,out)) :
    ChargedSegment (firstEulerOrientTick live)
      (FirstEulerOrientState.prior s) (.prior z) out n := by
  induction n generalizing s z out with
  | zero =>
    change (s,[]) = (z,out) at T
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj T
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases B : eulerOrientOldDone s with
    | true =>
      have step : firstEulerRootTick live s = (s,[]) := by
        cases s <;> first | rfl | cases B
      have stay (j : Nat) : execute (firstEulerRootTick live) j s = (s,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,step,ih,List.nil_append]
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((stay (n+1)).symm.trans T)
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      let a := firstEulerRootTick live s
      let b := execute (firstEulerRootTick live) n a.1
      have W : firstEulerOrientTick live (.prior s) = (.prior a.1,a.2) := by
        cases s <;> first | rfl | cases B
      obtain ⟨j,H,J⟩ := ih a.1 b.1 b.2 rfl
      have S : (b.1,a.2++b.2) = (z,out) := by
        simpa only [a,b,execute.eq_2] using T
      refine ⟨j+1,by omega,?_⟩
      simpa only [execute.eq_2,W,J] using congrArg
        (fun v : FirstEulerRootState C k k₀ × List Event => (FirstEulerOrientState.prior v.1,v.2)) S

/-- The append blank is a consequence of the actual halt row on this
same product, not an extra premise or a second call to multiplication. -/
private def eulerOrientProductLive : FirstEulerRootState C k k₀ → Prop
  | .prior _ => False
  | .product _ (.halted g) => g.multiplier.rest = []
  | .ready _ g => g.multiplier.rest = []
  | .seeding _ _ | .product _ _ => True

private theorem eulerOrientProductLive_step (live : Lanes) (s : FirstEulerRootState C k k₀)
    (H : eulerOrientProductLive s) :
    eulerOrientProductLive (firstEulerRootTick live s).1 := by
  cases s with
  | prior old => exact False.elim H
  | ready outer g => exact H
  | seeding held work =>
    simp only [firstEulerRootTick]
    split
    · split <;> trivial
    · trivial
  | product outer work =>
    cases work with
    | halted g => exact H
    | boundary f =>
      cases E : f.multiplier.rest <;>
        simp only [firstEulerRootTick,multiplierTick,E,eulerOrientProductLive]
    | accumulate q s =>
      simp only [firstEulerRootTick,multiplierTick]
      split <;> trivial
    | accBack q s oldAcc bit =>
      simp only [firstEulerRootTick,multiplierTick]
      split <;> trivial
    | double q s acc bit =>
      simp only [firstEulerRootTick,multiplierTick]
      split <;> trivial
    | powerBack q s oldPower acc bit =>
      simp only [firstEulerRootTick,multiplierTick]
      split <;> trivial

private theorem eulerOrientProductLive_run (live : Lanes)
    (s : FirstEulerRootState C k k₀) (n : Nat) (H : eulerOrientProductLive s) :
    eulerOrientProductLive (execute (firstEulerRootTick live) n s).1 := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih =>
    rw [execute.eq_2]
    exact ih _ (eulerOrientProductLive_step live s H)

private theorem eulerOrient_ready_blank (live : Lanes) (outer : EulerRootOuter k)
    (f g : CycleFrame) (time : Nat)
    (T : execute (firstEulerRootTick (C:=C) (k₀:=k₀) live) time
      (.prior (.ready (.seating outer.held (eulerWidthSeatAt outer.prime outer.base outer.exponent
        outer.guide outer.sourceLeft outer.sourceRight outer.park true f)))) = (.ready outer g,[])) :
    g.multiplier.rest = [] := by
  let inlet : FirstEulerState C k k₀ :=
    .seating outer.held (eulerWidthSeatAt outer.prime outer.base outer.exponent
      outer.guide outer.sourceLeft outer.sourceRight outer.park true f)
  change execute (firstEulerRootTick live) time (.prior (.ready inlet)) = (.ready outer g,[]) at T
  cases time with
  | zero =>
    change (FirstEulerRootState.prior (.ready inlet),[]) = (.ready outer g,[]) at T
    cases T
  | succ time =>
    let s : FirstEulerRootState C k k₀ :=
      .seeding (eulerRootSeedHold outer f) (ConductorPowerReclaim.Sweep.tick (eulerRootSeedStart f)).1
    have First : firstEulerRootTick live (.prior (.ready inlet)) = (s,[]) := rfl
    rw [execute.eq_2,First] at T
    have A : (execute (firstEulerRootTick live) time s).1 = .ready outer g :=
      congrArg Prod.fst T
    have H := eulerOrientProductLive_run live s time (by trivial)
    rw [A] at H
    exact H

/-- Does not take a supplied blank at the top. The borrowed append lane
is justified by the actual halt guard on the run that returned g. -/
private theorem firstEulerOrient_mount_from_extracted (live : Lanes) (outer : EulerRootOuter k)
    (f : CycleFrame) (n p y h : Nat) (hq : p<2^n) (hy : y<p) (hh : h<p)
    (S : ResultReissue.EulerSpareFrame n f)
    (Q : f.modulus = ⟨[],(encode n 0 0 p).map Digit.p⟩)
    (X : f.multiplier.rest = canonicalBits n y)
    (Y : (selectRoles f.roles f.tapes).t0.rest = canonicalBits n h)
    (d : Digit) (tail : List Cell) (G : outer.guide = [.start])
    (A : outer.park.counter.right = .raw d::tail) :
    let inlet : FirstEulerState C k k₀ :=
      .seating outer.held (eulerWidthSeatAt outer.prime outer.base outer.exponent
        outer.guide outer.sourceLeft outer.sourceRight outer.park true f)
    ∃ (g : CycleFrame) (time : Nat),
      (selectRoles g.roles g.tapes).t0.rest = canonicalBits n ((y*h)%p) ∧
      time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
      let i := outer.park.counter
      execute (firstEulerOrientTick live) (time+1) (.prior (.prior (.ready inlet))) =
        (.orient (eulerOrientCounter ⟨.aLow,outer,g⟩ (.aHigh d.p)
          {i with left := .raw d::i.left, right := tail}),[]) := by
  intro inlet
  obtain ⟨g,bound,V,B,T,_⟩ := eulerRoot_at_extracted (C:=C) (k₀:=k₀)
    live outer f n p y h hq hy hh S Q X Y
  have R := eulerOrient_ready_blank (C:=C) (k₀:=k₀) live outer f g bound T
  obtain ⟨time,H,E⟩ := firstEulerOrient_lift_root live (.prior (.ready inlet))
    (.ready outer g) bound [] T
  refine ⟨g,time,V,H.trans B,?_⟩
  rw [execute_add,E]
  simp only [execute.eq_2,firstEulerOrient_begins_at_return (C:=C) (k₀:=k₀) live outer g d tail R G A,
    execute.eq_1,List.nil_append]

private def eulerOrientReadout (s : EulerOrientState k) : EulerOrientOutput → WordHead
  | .original => eulerOrientWord s
  | .appended => s.frame.multiplier

private def eulerOrientValue (traceOne : Bool) (p x : Nat) : Nat :=
  if traceOne then
    let s := if low x then x else p-x
    if s = 1 then 0 else (s+1)/2
  else min x (p-x)

/-- Full suffix on the real root board, including the first paired
column, the terminal padding cell and the actual repaired low bit.
The original modulus, root and candidate owners return verbatim. -/
private theorem eulerOrient_complete (outer : EulerRootOuter k) (f : CycleFrame)
    (n p x : Nat) (big : 2<p) (odd : p%2=1) (pfit : p<2^n) (xpos : 0<x) (xlt : x<p)
    (P : outer.prime.rest = canonicalBits n p)
    (X : (selectRoles f.roles f.tapes).t0.rest = canonicalBits n x)
    (R : f.multiplier.rest = []) (G : outer.guide = [.start])
    (lo hi : Digit) (trail : List Cell) (A : outer.park.counter.right = .raw lo::.raw hi::trail) :
    let keep : EulerOrientState k := ⟨.aLow,outer,f⟩
    ∃ (final : EulerOrientState k) (lane : EulerOrientOutput) (appendBits : List Bool),
      execute eulerOrientTick (2*n+6) keep = (final,[]) ∧
      EulerOrientReturn keep final lane appendBits ∧
      (eulerOrientReadout final lane).rest = canonicalBits n (eulerOrientValue (lo.p && hi.p) p x) := by
  intro keep
  have nz : n ≠ 0 := by
    intro N
    subst n
    simp only [Nat.pow_zero] at pfit
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
  let ps := canonicalBits m (p/2)
  let xs := canonicalBits m (x/2)
  let xb := low x
  let d0 := !xb
  let tag := lo.p && hi.p
  let pairs := List.zip ps xs
  let all := (true,xb)::pairs
  let pn := true::ps
  let xn := xb::xs
  have wp : ps.length=m := canonicalBits_length _ _
  have wx : xs.length=m := canonicalBits_length _ _
  have eqp : pairs.map Prod.fst=ps := List.map_fst_zip (wp.trans wx.symm).le
  have eqx : pairs.map Prod.snd=xs := List.map_snd_zip (wx.trans wp.symm).le
  have len : pairs.length=m := by simp only [pairs,List.length_zip,wp,wx,min_self]
  have la : all.length=m+1 := by simp only [all,List.length_cons,len]
  have Pl : low p=true := by simp only [low,odd,decide_true]
  have Pbits : canonicalBits (m+1) p=pn := by
    change low p::ps = pn
    rw [Pl]
  have Xbits : canonicalBits (m+1) x=xn := rfl
  have pNum : represented id pn=p := by
    rw [← Pbits,canonicalBits,represented_map]
    exact (encode_read (m+1) p 0 0 pfit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have xNum : represented id xn=x := by
    rw [← Xbits,canonicalBits,represented_map]
    exact (encode_read (m+1) x 0 0 (xlt.trans pfit) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have canon (bs : List Bool) (u : Nat) (L : bs.length=m+1) (V : represented id bs=u)
      (fit : u<2^(m+1)) : bs=canonicalBits (m+1) u := by
    apply sameBits (L.trans (canonicalBits_length _ _).symm)
    rw [canonicalBits,represented_map]
    exact V.trans (encode_read (m+1) u 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1.symm
  have Phead : (⟨outer.prime.past,pn⟩ : WordHead)=outer.prime := by
    rw [← Pbits,← P]
  have Xhead : (⟨(eulerOrientWord keep).past,xn⟩ : WordHead)=eulerOrientWord keep := by
    rw [← Xbits,← X]; rfl
  have Zhead : (⟨f.multiplier.past,[]⟩ : WordHead)=f.multiplier :=
    (eulerPrefix_right_blank _ R).symm
  let first : EulerOrientState k := ⟨.scan (.first tag),outer,f⟩
  have Tags : execute eulerOrientTick 4 keep = (first,[]) :=
    eulerOrient_tag_reads outer f lo hi trail R G A
  have At : EulerOrientScanView keep first (.first tag) [] all [] := by
    unfold EulerOrientScanView
    simp only [all,List.map_nil,List.reverse_nil,List.nil_append,List.map_cons,eqp,eqx,
      List.length_nil,List.replicate_zero]
    change first = eulerOrientAt keep (.scan (.first tag))
      ⟨outer.prime.past,pn⟩ ⟨(eulerOrientWord keep).past,xn⟩ ⟨f.multiplier.past,[]⟩ outer.guide
    rw [Phead,Xhead,Zhead,eulerOrientAt_restore]
  let i := if tag then EulerOrientScan.odd false (!xb) true false
    else .even false (borrowOut xb d0 false)
  let out0 : Option Bool := if tag then none else some d0
  have I : match i with | .first _ => False | _ => True := by
    by_cases HT : tag = true <;> simp [i,HT]
  have C0 : eulerOrientColumn (.first tag) true xb = some (i,out0) := by
    cases t : tag <;> cases b : xb <;> simp [eulerOrientColumn,i,out0,d0,t,b,xor3,borrowOut,carryOut]
  obtain ⟨afterFirst,F,V0⟩ := eulerOrient_scan_column keep first (.first tag) i true xb out0
    [] pairs [] At C0
  obtain ⟨atFence,z,d,out,S,V,H⟩ := eulerOrient_scan_tail keep afterFirst i
    [(true,xb)] pairs out0.toList I (by simpa only [List.nil_append] using V0)
  have last : EulerOrientScanView keep atFence z all [] (out0.toList++out) := by
    simpa only [all,List.singleton_append] using V
  have FS : execute eulerOrientTick 1 first = (afterFirst,[]) := by
    simp only [execute.eq_2,F,execute.eq_1,List.nil_append]
  have NS : execute eulerOrientTick m afterFirst = (atFence,[]) := by simpa only [len] using S
  have Front := join_empty eulerOrientTick (join_empty eulerOrientTick Tags FS) NS
  have pow2 (c : Bool) : (2 : Nat)^(m+1)*bitN c = 2*((2 : Nat)^m*bitN c) := by
    rw [Nat.pow_succ]
    ac_rfl
  have complement (bf : Bool) (ld : d.length=m)
      (D : represented id d + represented id xs =
        represented id ps +(2 : Nat)^m*bitN bf) :
      bf=false ∧ represented id (d0::d)=p-x := by
    have lowSum : bitN d0+bitN xb=1 := by cases a : xb <;> simp [d0,a,bitN]
    have E : represented id (d0::d)+x = p+(2 : Nat)^(m+1)*bitN bf := by
      rw [← xNum,← pNum,pow2]
      simp only [pn,xn,represented,id_eq,show bitN true=1 from rfl]
      omega
    have Lt := represented_lt id (d0::d)
    rw [List.length_cons,ld] at Lt
    cases bf with
    | false =>
      refine ⟨rfl,?_⟩
      simp only [show bitN false=0 from rfl,Nat.mul_zero,Nat.add_zero] at E
      omega
    | true =>
      simp only [show bitN true=1 from rfl,Nat.mul_one] at E
      omega
  have drain (s : EulerOrientScan) (authored : List Bool) (e : EulerOrientEnd) (pad : Option Bool)
      (V : EulerOrientScanView keep atFence s all [] authored)
      (SealEq : eulerOrientSeal s=some (e,pad))
      (writtenLen : (authored++pad.toList).length=m+1)
      (Fix : e = .odd true → ∃ bs, authored++pad.toList=true::bs) :
      let written := authored++pad.toList
      let lane := eulerOrientEndLane e
      let bits := eulerOrientEndBits e written
      let final : EulerOrientState k :=
        ⟨.ready lane,outer,{f with multiplier := ⟨f.multiplier.past,bits⟩}⟩
      execute eulerOrientTick (1+(m+1)+1) atFence = (final,[]) ∧
        EulerOrientReturn keep final lane bits := by
    intro written lane bits final
    have vp : all.map Prod.fst=pn := by simp only [all,List.map_cons,eqp,pn]
    have vx : all.map Prod.snd=xn := by simp only [all,List.map_cons,eqx,xn]
    have Qs : atFence = eulerOrientAt keep (.scan s)
        ⟨pn.reverse++outer.prime.past,[]⟩ ⟨xn.reverse++(eulerOrientWord keep).past,[]⟩
        ⟨authored.reverse++f.multiplier.past,[]⟩
        (List.replicate (m+1) .stop++outer.guide) := by
      simpa only [EulerOrientScanView,vp,vx,List.map_nil,la,keep] using V
    let edge := eulerOrientAt keep (.back e)
        ⟨pn.reverse++outer.prime.past,[]⟩ ⟨xn.reverse++(eulerOrientWord keep).past,[]⟩
        ⟨written.reverse++f.multiplier.past,[]⟩
        (List.replicate (m+1) .stop++outer.guide)
    have SealStep : eulerOrientTick atFence = (edge,[]) := by
      rw [Qs]
      cases pad <;>
        simp [edge,written,eulerOrientTick,eulerOrientAt,eulerOrientWord,select_issue,SealEq,
          eulerOrientWrite,List.reverse_append,keep]
    have Seal : execute eulerOrientTick 1 atFence = (edge,[]) := by
      simp only [execute.eq_2,SealStep,execute.eq_1,List.nil_append]
    let xp := List.zip xn.reverse written.reverse
    let zs := List.zip pn.reverse xp
    have Lp : pn.reverse.length=m+1 := by simp [pn,wp]
    have Lx : xn.reverse.length=m+1 := by simp [xn,wx]
    have Lw : written.reverse.length=m+1 := by simpa only [List.length_reverse] using writtenLen
    have Lxp : xp.length=m+1 := by simp only [xp,List.length_zip,Lx,Lw,min_self]
    have Lz : zs.length=m+1 := by simp only [zs,List.length_zip,Lp,Lxp,min_self]
    have Zp : zs.map Prod.fst=pn.reverse := List.map_fst_zip (Lp.trans Lxp.symm).le
    have Zq : zs.map Prod.snd=xp := List.map_snd_zip (Lxp.trans Lp.symm).le
    have Zx : zs.map (fun d => d.2.1)=xn.reverse := by
      change zs.map (Prod.fst ∘ Prod.snd)=_
      rw [← List.map_map,Zq]
      exact List.map_fst_zip (Lx.trans Lw.symm).le
    have Zw : zs.map (fun d => d.2.2)=written.reverse := by
      change zs.map (Prod.snd ∘ Prod.snd)=_
      rw [← List.map_map,Zq]
      exact List.map_snd_zip (Lw.trans Lx.symm).le
    have edgeeq : eulerOrientBackAt keep e zs [] [] [] = edge := by
      simp only [eulerOrientBackAt,Zp,Zx,Zw,Lz,keep,edge]
    let restored := eulerOrientAt keep (.back e) outer.prime (eulerOrientWord keep)
      ⟨f.multiplier.past,written⟩ outer.guide
    have Back : execute eulerOrientTick (m+1) edge = (restored,[]) := by
      have W := eulerOrient_back_run keep e zs [] [] []
      rw [Lz,edgeeq] at W
      simpa only [restored,eulerOrientBackAt,List.map_nil,List.nil_append,List.length_nil,
        List.replicate_zero,Zp,Zx,Zw,List.reverse_reverse,List.append_nil,Phead,Xhead,keep] using W
    have F := eulerOrient_finish_restored keep e written G Fix
    have Stop : execute eulerOrientTick 1 restored = (final,[]) := by
      have E : eulerOrientTick restored = (final,[]) := F.1
      simp only [execute.eq_2,E,execute.eq_1,List.nil_append]
    exact ⟨join_empty eulerOrientTick (join_empty eulerOrientTick Seal Back) Stop,F.2⟩
  have tall : (4+1+m)+(1+(m+1)+1)=2*(m+1)+6 := by omega
  cases ht : tag with
  | false =>
    have H' : EulerOrientTailSpec (.even false (borrowOut xb d0 false)) z pairs d out := by
      simpa only [i,ht,Bool.false_eq_true,ite_false] using H
    cases z with
    | first t => simp [EulerOrientTailSpec] at H'
    | odd b neg c hi => simp [EulerOrientTailSpec] at H'
    | even bf lt =>
      simp only [EulerOrientTailSpec] at H'
      obtain ⟨ld,_,Hd,Ho,Hl⟩ := H'
      subst out
      have Dl : d.length=m := ld.trans len
      obtain ⟨rfl,D⟩ := complement bf Dl (by
        simpa only [eqp,eqx,len,show bitN false=0 from rfl,Nat.add_zero] using Hd)
      have Vf : EulerOrientScanView keep atFence (.even false lt) all [] (d0::d) := by
        simpa only [out0,ht,Bool.false_eq_true,ite_false,Option.toList_some,List.singleton_append] using last
      have Dlen : (d0::d).length=m+1 := by simp only [List.length_cons,Dl]
      have Lwhole : lt=PublicHigherCutoffOrder.leBits xn (d0::d) false := by
        rw [eqx] at Hl
        refine Hl.trans ?_
        symm
        change PublicHigherCutoffOrder.leBits (xb::xs) (d0::d) false =
          PublicHigherCutoffOrder.leBits xs d (borrowOut xb d0 false)
        rw [PublicHigherCutoffOrder.leBits]; rfl
      have less : lt=true ↔ x<p-x := by
        rw [Lwhole,PublicHigherCutoffOrder.leBits_spec,xNum,D]
        simp only [show bitN false=0 from rfl,Nat.add_zero]
      have dbits := canon (d0::d) (p-x) Dlen D (by omega)
      have hit := drain (.even false lt) (d0::d) (.even lt) none Vf rfl
        (by simpa only [Option.toList_none,List.append_nil] using Dlen)
        (by intro h; cases h)
      let lane := eulerOrientEndLane (.even lt)
      let final : EulerOrientState k :=
        ⟨.ready lane,outer,{f with multiplier := ⟨f.multiplier.past,d0::d⟩}⟩
      have Qdone : execute eulerOrientTick (1+(m+1)+1) atFence = (final,[]) ∧
          EulerOrientReturn keep final lane (d0::d) := by
        simpa only [eulerOrientEndBits,Option.toList_none,List.append_nil,final,lane] using hit
      refine ⟨final,lane,d0::d,?_,Qdone.2,?_⟩
      · simpa only [tall] using join_empty eulerOrientTick Front Qdone.1
      · change (eulerOrientReadout final lane).rest=canonicalBits (m+1) (eulerOrientValue tag p x)
        have val : eulerOrientValue tag p x=min x (p-x) := by simp [eulerOrientValue,ht]
        rw [val]
        cases L : lt with
        | false =>
          have Gd : p-x≤x := Nat.le_of_not_gt (fun h => by have h' := less.mpr h; rw [L] at h'; cases h')
          rw [min_eq_right Gd]
          simpa only [final,lane,eulerOrientEndLane,L,Bool.false_eq_true,ite_false,eulerOrientReadout] using dbits
        | true =>
          rw [min_eq_left (less.mp L).le]
          simpa [final,lane,eulerOrientEndLane,L,eulerOrientReadout,eulerOrientWord,keep] using X
  | true =>
    have H' : EulerOrientTailSpec (.odd false (!xb) true false) z pairs d out := by
      simpa only [i,ht,ite_true] using H
    cases z with
    | first t => simp [EulerOrientTailSpec] at H'
    | even b l => simp [EulerOrientTailSpec] at H'
    | odd bf neg c' high =>
      simp only [EulerOrientTailSpec] at H'
      obtain ⟨ld,lo,Hd,Hneg,Hv,Hhi⟩ := H'
      subst neg
      obtain ⟨rfl,D⟩ := complement bf (ld.trans len) (by
        simpa only [eqp,eqx,len,show bitN false=0 from rfl,Nat.add_zero] using Hd)
      let selected := if !xb then d else xs
      let y := if xb then x else p-x
      let written := out++[false]
      have Sy : represented id (true::selected)=y := by
        cases Xb : xb with
        | false => simpa [selected,y,d0,Xb] using D
        | true => simpa [selected,y,xn,Xb] using xNum
      have Ys : y=1+2*represented id selected := by
        simpa only [represented,id_eq,show bitN true=1 from rfl] using Sy.symm
      have yl : y<p := by dsimp [y]; split <;> omega
      have small : represented id selected+1 < (2 : Nat)^m := by
        have E : y+1<2^(m+1) := by omega
        rw [Ys,Nat.pow_succ] at E
        omega
      have Wv : represented id written+(2 : Nat)^m*bitN c'=represented id selected+1 := by
        simpa only [written,eqx,len,selected,show bitN true=1 from rfl] using Hv
      have Hflag : high=true ↔ represented id selected≠0 := by
        simpa only [eqx,selected,Bool.false_eq_true,false_or] using Hhi
      have carryZero : c'=false := by
        cases h : c' with
        | false => rfl
        | true =>
          simp only [h,show bitN true=1 from rfl,Nat.mul_one] at Wv
          omega
      subst c'
      have WriteValue : represented id written=represented id selected+1 := by
        simpa only [show bitN false=0 from rfl,Nat.mul_zero,Nat.add_zero] using Wv
      have Wlen : written.length=m+1 := by
        simp only [written,List.length_append,lo,len,List.length_cons,List.length_nil]
      have noHigh (J : high=false) : represented id selected=0 := by
        by_contra NZ
        have Y := Hflag.mpr NZ
        rw [J] at Y
        cases Y
      have currentOne (J : high=false) : ∃ bs, written=true::bs ∧ represented id bs=0 := by
        have One : represented id written=1 := by simpa only [noHigh J,Nat.zero_add] using WriteValue
        cases Rb : written with
        | nil => simp only [Rb,represented] at One; omega
        | cons b bs =>
          cases b with
          | false =>
            simp only [Rb,represented,id_eq,show bitN false=0 from rfl,Nat.zero_add] at One
            omega
          | true =>
            refine ⟨bs,rfl,?_⟩
            simp only [Rb,represented,id_eq,show bitN true=1 from rfl] at One
            omega
      have ValForm : eulerOrientValue tag p x = if y=1 then 0 else (y+1)/2 := by
        simp only [eulerOrientValue,ht,ite_true,y,xb]
      let e := EulerOrientEnd.odd (!high)
      let bits := eulerOrientEndBits e written
      have Fix : e = .odd true → ∃ bs, out++([false] : List Bool)=true::bs := by
        intro J
        have K : high=false := by
          cases Hf : high with
          | false => rfl
          | true =>
            simp [e,Hf] at J
        obtain ⟨bs,L,_⟩ := currentOne K
        exact ⟨bs,L⟩
      have Vf : EulerOrientScanView keep atFence (.odd false (!xb) false high) all [] out := by
        simpa only [out0,ht,ite_true,Option.toList_none,List.nil_append] using last
      have run := drain (.odd false (!xb) false high) out e (some false) Vf rfl
        (by simpa only [Option.toList_some,written] using Wlen)
        (by simpa only [Option.toList_some] using Fix)
      let final : EulerOrientState k :=
        ⟨.ready .appended,outer,{f with multiplier := ⟨f.multiplier.past,bits⟩}⟩
      have Qdone : execute eulerOrientTick (1+(m+1)+1) atFence = (final,[]) ∧
          EulerOrientReturn keep final .appended bits := by
        simpa only [Option.toList_some,eulerOrientEndLane,e,bits,written,final] using run
      have Get : (eulerOrientReadout final .appended).rest=bits := rfl
      refine ⟨final,.appended,bits,?_,Qdone.2,?_⟩
      · simpa only [tall] using join_empty eulerOrientTick Front Qdone.1
      · change (eulerOrientReadout final .appended).rest=
          canonicalBits (m+1) (eulerOrientValue tag p x)
        rw [Get,ValForm]
        cases HH : high with
        | false =>
          have Z : y=1 := by rw [Ys,noHigh HH]
          obtain ⟨bs,L,Zb⟩ := currentOne HH
          have Bits : bits=false::bs := by simp [bits,e,HH,eulerOrientEndBits,L]
          rw [ite_eq_left Z]
          apply canon _ _ _ _ (Nat.two_pow_pos _)
          · rw [Bits]
            simpa only [L,List.length_cons] using Wlen
          · simp only [Bits,represented,id_eq,show bitN false=0 from rfl,Zb,Nat.mul_zero,Nat.add_zero]
        | true =>
          have Nz : represented id selected≠0 := Hflag.mp HH
          have Ne : y≠1 := by rw [Ys]; omega
          have Half : (y+1)/2=represented id selected+1 := by rw [Ys]; omega
          have Bits : bits=written := by simp [bits,e,HH,eulerOrientEndBits]
          rw [ite_eq_right Ne,Half,Bits]
          apply canon _ _ Wlen WriteValue
          have Pos := Nat.two_pow_pos m
          rw [Nat.pow_succ]
          omega

/-- The actual positive wrapper from the already reached extraction
state. It loans the literal candidate's two columns and reuses the
genuine closed-product ready head. It neither reruns Euler nor frames
a cache packet. -/
private theorem firstEulerOrient_complete_from_extracted (live : Lanes) (outer : EulerRootOuter k)
    (f : CycleFrame) (n w p a : Nat) (hq : p<2^n) (hp : 2<p) (hp4 : p%4=3)
    (ha : 3<a) (aw : a<2^w) (hNZ : a%p≠0)
    (positive : (p-a%p)^((p-1)/2)%p=1)
    (S : ResultReissue.EulerSpareFrame n f)
    (Q : f.modulus = ⟨[],(encode n 0 0 p).map Digit.p⟩)
    (X : f.multiplier.rest = canonicalBits n (p-a%p))
    (Y : (selectRoles f.roles f.tapes).t0.rest = canonicalBits n ((p-a%p)^(p/4)%p))
    (P : outer.prime.rest=canonicalBits n p) (G : outer.guide=[.start])
    (tail : List Cell) (A : outer.park.counter.right=RawCandidateCounter.rowsAt w a tail) :
    let inlet : FirstEulerState C k k₀ :=
      .seating outer.held (eulerWidthSeatAt outer.prime outer.base outer.exponent
        outer.guide outer.sourceLeft outer.sourceRight outer.park true f)
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    ∃ (g : CycleFrame) (time : Nat) (final : EulerOrientState k) (lane : EulerOrientOutput)
        (bits : List Bool),
      time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
      execute (firstEulerOrientTick live) (time+(2*n+6)) (.prior (.prior (.ready inlet))) =
        (.orient final,[]) ∧
      EulerOrientReturn ⟨.aLow,outer,g⟩ final lane bits ∧
      (eulerOrientReadout final lane).rest=canonicalBits n (eulerOrientValue (decide (a%4=3)) p x) ∧
      final.frame.left = [.start] ∧ final.frame.here = [] := by
  intro inlet y x
  have Ppos : 0<p := by omega
  have Ya : a%p<p := Nat.mod_lt _ Ppos
  have yl : y<p := by dsimp [y]; omega
  have yp : 0<y := by dsimp [y]; omega
  have hl : y^(p/4)%p<p := Nat.mod_lt _ Ppos
  have xp : x<p := Nat.mod_lt _ Ppos
  have sq : x^2%p=y := eulerRoot_word_square p y hp4 yl positive
  have xnz : 0<x := by
    by_contra H
    have B : x=0 := by omega
    rw [B] at sq
    simp only [Nat.zero_pow (by decide : 0<2),Nat.zero_mod] at sq
    omega
  have podd : p%2=1 := by omega
  have Wtwo : 2≤w := by
    by_contra H
    have B : w=0 ∨ w=1 := by omega
    rcases B with rfl | rfl <;> norm_num at aw <;> omega
  obtain ⟨v,W⟩ := Nat.exists_eq_add_of_le Wtwo
  have W' : w=v+2 := by omega
  rw [W'] at A
  let lo : Digit := ⟨false,false,low a⟩
  let hi : Digit := ⟨false,false,low (a/2)⟩
  let trail := (encode v 0 0 (a/2/2)).map Cell.raw ++ .stop::tail
  have AP : outer.park.counter.right = .raw lo::.raw hi::trail := by
    simpa only [RawCandidateCounter.rowsAt,encode,List.map_cons,List.cons_append,lo,hi,trail,
      Nat.zero_div,show low (0 : Nat)=false from rfl] using A
  have Tag : (lo.p && hi.p)=decide (a%4=3) := by
    change (low a && low (a/2))=_
    apply Bool.eq_iff_iff.mpr
    simp only [low,Bool.and_eq_true,decide_eq_true_eq]
    omega
  obtain ⟨g,bound,V,B,T,RL,RR⟩ := eulerRoot_at_extracted (C:=C) (k₀:=k₀)
    live outer f n p y (y^(p/4)%p) hq yl hl S Q X Y
  have blank := eulerOrient_ready_blank (C:=C) (k₀:=k₀) live outer f g bound T
  have RX : (selectRoles g.roles g.tapes).t0.rest=canonicalBits n x := V
  obtain ⟨final,lane,bits,E,F,K⟩ :=
    eulerOrient_complete outer g n p x hp podd hq xnz xp P RX blank G lo hi trail AP
  obtain ⟨time,H,Old⟩ := firstEulerOrient_lift_root live (.prior (.ready inlet))
    (.ready outer g) bound [] T
  have lift (j : Nat) (s : EulerOrientState k) :
      execute (firstEulerOrientTick (C:=C) (k₀:=k₀) live) j (.orient s) =
        let q := execute eulerOrientTick j s
        (.orient q.1,q.2) := by
    induction j generalizing s with
    | zero => rfl
    | succ j ih => simp only [execute.eq_2,firstEulerOrientTick,ih]
  have entered (j : Nat) :
      execute (firstEulerOrientTick (C:=C) (k₀:=k₀) live) (j+1) (.prior (.ready outer g)) =
        let q := execute eulerOrientTick (j+1) ⟨.aLow,outer,g⟩
        (.orient q.1,q.2) := by
    simp only [execute.eq_2,firstEulerOrientTick,lift]
  have En : execute (firstEulerOrientTick (C:=C) (k₀:=k₀) live) (2*n+6)
      (.prior (.ready outer g)) = (.orient final,[]) := by
    simpa only [show (2*n+5)+1=2*n+6 from by omega,E] using entered (2*n+5)
  have Ruler : final.frame.left = [.start] ∧ final.frame.here = [] := by
    have O := F
    unfold EulerOrientReturn at O
    rw [O]
    exact ⟨RL,RR⟩
  exact ⟨g,time,final,lane,bits,H.trans B,join_empty _ Old En,F,
    (by simpa only [Tag] using K),Ruler⟩

namespace CorrectedSmallRefusal.SuccessorMarkLoan

private inductive FullMark where
  | parked (mark : EraseHead EulerExponent.Mark)
  | loaned
  | returned (left right : List EulerExponent.Mark)

private def fullMarkReady : EraseHead EulerExponent.Mark := ⟨.ready,[],[]⟩

private def fullMarkFit (s : EulerExponent.State) (mark : FullMark) : Prop :=
  match s with
  | .old _ => mark = .parked fullMarkReady
  | .forming _ _ => mark = .loaned
  | .running _ _ _ => ∃ l r, mark = .returned l r

/-- Only the original Euler arm and resume transfer the Mark. The
first loans the actual erased guide into forming; the second retains
the actual spent guide before the old projection forgets it. -/
private def fullMarkStep (s : EulerExponent.State) (mark : FullMark) :
    EulerExponent.State × FullMark :=
  match s,mark with
  | .old (.evaluation (.power (.scan f base exp)) l r),.parked m =>
    match exp.rest with
    | [] =>
      (.forming ⟨.boot,f.modulus,exp,m.past,m.rest⟩ (EulerExponent.takeFrame f base l r),.loaned)
    | _::_ => ((EulerExponent.control s).1,mark)
  | .forming w _,.loaned =>
    ((EulerExponent.control s).1,if w.m = .ready then .returned w.left w.right else .loaned)
  | _,_ => ((EulerExponent.control s).1,mark)

private theorem fullMarkStep_exact (s : EulerExponent.State) (mark : FullMark)
    (H : fullMarkFit s mark) :
    (fullMarkStep s mark).1 = (EulerExponent.control s).1 ∧
      fullMarkFit (fullMarkStep s mark).1 (fullMarkStep s mark).2 := by
  cases s with
  | old s =>
    change mark = .parked fullMarkReady at H
    subst mark
    cases s with
    | reduction | initialization | refused => exact ⟨rfl,rfl⟩
    | evaluation e l r =>
      cases e with
      | low | high | done => exact ⟨rfl,rfl⟩
      | power t =>
        cases t with
        | prepare | multiply | done => exact ⟨rfl,rfl⟩
        | scan f base exp =>
          rcases exp with ⟨ep,rest⟩
          cases rest <;> exact ⟨rfl,rfl⟩
  | forming w c =>
    change mark = .loaned at H
    subst mark
    by_cases E : w.m = .ready
    · simp only [fullMarkStep,EulerExponent.control,E,ite_true,fullMarkFit];
        exact ⟨True.intro,w.left,w.right,rfl⟩
    · simp only [fullMarkStep,EulerExponent.control,E,ite_false,fullMarkFit];
        constructor <;> trivial
  | running s l r =>
    exact ⟨rfl,H⟩

private abbrev FullSeat := SharedSiteEulerSeat.State × FullMark

private def fullSeatFit (s : FullSeat) : Prop :=
  match s.1 with
  | .run _ _ _ e => fullMarkFit e s.2
  | _ => s.2 = .parked fullMarkReady

private def fullSeatTick (s : FullSeat) : FullSeat × List Event :=
  match s.1 with
  | .run p g h e =>
    let z := fullMarkStep e s.2
    ((.run p g h z.1,z.2),[])
  | z => (((SharedSiteEulerSeat.tick z).1,s.2),[])

private theorem fullSeatStep_exact (s : FullSeat) (H : fullSeatFit s) :
    (fullSeatTick s).1.1 = (SharedSiteEulerSeat.tick s.1).1 ∧
      fullSeatFit (fullSeatTick s).1 := by
  rcases s with ⟨s,m⟩
  cases s with
  | run p g h e =>
    obtain ⟨P,Q⟩ := fullMarkStep_exact e m H
    exact ⟨congrArg (SharedSiteEulerSeat.State.run p g h) P,Q⟩
  | inlet p g i trial ports fresh =>
    change m = .parked fullMarkReady at H
    subst m
    cases trial with
    | testing old raw t =>
      cases t with
      | done b bp br l r => cases b <;> cases bp <;> exact ⟨rfl,rfl⟩
      | division | increment => exact ⟨rfl,rfl⟩
    | fanout | lower | refused | malformed => exact ⟨rfl,rfl⟩
  | seek p g h msb ports dst =>
    change m = .parked fullMarkReady at H
    subst m
    cases q : p.rest <;> simp only [fullSeatTick,SharedSiteEulerSeat.tick,
      SharedSiteEulerSeat.ModulusSeat.seekRow,q,fullSeatFit] <;>
      constructor <;> trivial
  | filling p g h msb ports right =>
    change m = .parked fullMarkReady at H
    subst m
    cases g with
    | nil => exact ⟨rfl,rfl⟩
    | cons c g =>
      cases c with
      | stop =>
        cases q : p.past <;> simp only [fullSeatTick,SharedSiteEulerSeat.tick,
          SharedSiteEulerSeat.ModulusSeat.fillRow,q,fullSeatFit] <;>
          constructor <;> trivial
      | start => cases g <;> exact ⟨rfl,rfl⟩
      | raw | done => exact ⟨rfl,rfl⟩
  | bad =>
    exact ⟨rfl,H⟩

private theorem fullSeat_run (s : FullSeat) (j : Nat) (H : fullSeatFit s) :
    (execute fullSeatTick j s).1.1 = (execute SharedSiteEulerSeat.tick j s.1).1 ∧
      fullSeatFit (execute fullSeatTick j s).1 := by
  induction j generalizing s with
  | zero => exact ⟨rfl,H⟩
  | succ j ih =>
    obtain ⟨A,B⟩ := fullSeatStep_exact s H
    obtain ⟨P,Q⟩ := ih (fullSeatTick s).1 B
    refine ⟨?_,Q⟩
    change (execute fullSeatTick j (fullSeatTick s).1).1.1 =
      (execute SharedSiteEulerSeat.tick j (SharedSiteEulerSeat.tick s.1).1).1
    rw [← A]
    exact P

private theorem fullSeatStop (s : FullSeat) (H : eulerWidthReady s.1 = true) :
    (fullSeatTick s).1 = s := by
  rcases s with ⟨s,m⟩
  cases s with
  | run p g h e =>
    cases e with
    | old | forming => cases H
    | running t l r =>
      cases t <;> first | rfl | cases H
  | inlet | seek | filling | bad => cases H

private def fullOuterEntry (held : FirstEulerHeld k) (s : SharedSiteEulerSeat.State) :
    FirstEulerOrientState C k k₀ :=
  .prior (.prior (.prior (.working (.seating held s))))

private inductive WinnerOrientation (C k k₀ : Nat) where
  | prior (s : WinnerState C k k₀)
  | euler (held : FirstEulerHeld k) (s : FullSeat)
  | orient (s : FirstEulerOrientState C k k₀) (ml mr : List EulerExponent.Mark)

private def winnerOrientationIn (s : WinnerState C k k₀) : WinnerOrientation C k k₀ :=
  match s with
  | .seated (.seating held s) mark => .euler held (s,.parked mark)
  | _ => .prior s

private def winnerOrientationAt (held : FirstEulerHeld k) (s : FullSeat) :
    WinnerOrientation C k k₀ :=
  match eulerWidthReady s.1,s.2 with
  | true,.returned ml mr => .orient (fullOuterEntry held s.1) ml mr
  | _,_ => .euler held s

/-- Old winner cleanup, one full Euler, then the original orientation
suffix. Retag the actual terminal rows, with neither a dispatch tick at
the old seek nor a new tick between Euler and the width retreat. -/
private def winnerOrientationTick (live : Lanes) :
    WinnerOrientation C k k₀ → WinnerOrientation C k k₀ × List Event
  | .prior s =>
    let z := winnerTick live s
    (winnerOrientationIn z.1,z.2)
  | .euler held s => (winnerOrientationAt held (fullSeatTick s).1,[])
  | .orient s ml mr =>
    let z := firstEulerOrientTick live s
    (.orient z.1 ml mr,z.2)

private theorem winnerOrientation_run (live : Lanes) (s : FirstEulerOrientState C k k₀)
    (ml mr : List EulerExponent.Mark) (j : Nat) :
    execute (winnerOrientationTick live) j (.orient s ml mr) =
      let z := execute (firstEulerOrientTick live) j s
      (.orient z.1 ml mr,z.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [execute.eq_2,winnerOrientationTick,ih]

private theorem winnerOrientation_to_done (live : Lanes) (held : FirstEulerHeld k)
    (start stop : SharedSiteEulerSeat.State) (clock : Nat)
    (before : eulerWidthReady start = false) (after : eulerWidthReady stop = true)
    (E : (execute SharedSiteEulerSeat.tick clock start).1 = stop) :
    fullSeatFit (start,.parked fullMarkReady) →
    ∃ ml mr, ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live)
      (.euler held (start,.parked fullMarkReady))
      (.orient (fullOuterEntry held stop) ml mr) [] clock := by
  intro H
  let input : FullSeat := (start,.parked fullMarkReady)
  let done := (execute fullSeatTick clock input).1
  obtain ⟨P,Q⟩ := fullSeat_run input clock H
  have P' : done.1 = stop := P.trans E
  have re : ∃ ml mr, done.2 = .returned ml mr := by
    change fullSeatFit (done.1,done.2) at Q
    rw [P'] at Q
    cases stop with
    | run p g h e =>
      cases e with
      | running => exact Q
      | forming | old => cases after
    | inlet | seek | filling | bad => cases after
  obtain ⟨ml,mr,M⟩ := re
  let wrap (s : FullSeat) : WinnerOrientation C k k₀ := winnerOrientationAt held s
  have go (s : FullSeat) (F : eulerWidthReady s.1 = false) :
      winnerOrientationTick live (wrap s) = (wrap (fullSeatTick s).1,[]) := by
    simp only [wrap,winnerOrientationAt,F,winnerOrientationTick]
  have D : wrap done = .orient (fullOuterEntry held stop) ml mr := by
    simp only [wrap,winnerOrientationAt,P',M,after]
  have J := retry_before (winnerOrientationTick live) fullSeatTick
    (fun s => eulerWidthReady s.1) wrap fullSeatStop go input done clock rfl
  have I : wrap input = .euler held input := by
    simp only [wrap,input,winnerOrientationAt,before]
  rw [I,D] at J
  exact ⟨ml,mr,J⟩


/-- Event-preserving lift up to an old absorbing fence, not past it. -/
private theorem winnerLiftBefore {S W : Type} (f : S → S × List Event)
    (step : W → W × List Event) (wrap : S → W) (done : S → Bool)
    (idle : ∀ s, done s = true → f s = (s,[]))
    (go : ∀ s, done s = false → step (wrap s) = (wrap (f s).1,(f s).2))
    (n : Nat) (s z : S) (out : List Event)
    (T : execute f n s = (z,out)) :
    ChargedSegment step (wrap s) (wrap z) out n := by
  induction n generalizing s z out with
  | zero =>
    change (s,[]) = (z,out) at T
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj T
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases B : done s with
    | true =>
      have stay (j : Nat) : execute f j s = (s,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle s B,ih,List.nil_append]
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((stay (n+1)).symm.trans T)
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      let a := f s
      let b := execute f n a.1
      obtain ⟨j,H,J⟩ := ih a.1 b.1 b.2 rfl
      have U : (b.1,a.2++b.2) = (z,out) := by
        simpa only [a,b,execute.eq_2] using T
      refine ⟨j+1,by omega,?_⟩
      rw [execute.eq_2,go s B]
      change ((execute step j (wrap a.1)).1,a.2 ++ (execute step j (wrap a.1)).2) = _
      rw [J]
      exact congrArg (fun q : S × List Event => (wrap q.1,q.2)) U

private def winnerCleanupDone : WinnerState C k k₀ → Bool
  | .seated (.seating _ _) _ => true
  | _ => false

private theorem winnerOrientation_lift_cleanup (live : Lanes) (s z : WinnerState C k k₀)
    (cap : Nat) (T : ChargedSegment (winnerTick live) s z [] cap) :
    ChargedSegment (winnerOrientationTick live) (winnerOrientationIn s) (winnerOrientationIn z) [] cap := by
  obtain ⟨n,nb,E⟩ := T
  have I (q : WinnerState C k k₀) (H : winnerCleanupDone q = true) : winnerTick live q = (q,[]) := by
    cases q <;> first | rfl | cases H
  have G (q : WinnerState C k k₀) (H : winnerCleanupDone q = false) :
      winnerOrientationTick live (winnerOrientationIn q) =
        (winnerOrientationIn (winnerTick live q).1,(winnerTick live q).2) := by
    cases q with
    | seated s mark => cases s <;> first | rfl | cases H
    | prior | readHigh | wiping | unsupported => rfl
  obtain ⟨j,jb,J⟩ := winnerLiftBefore (winnerTick live) (winnerOrientationTick live)
    winnerOrientationIn winnerCleanupDone I G n s z [] E
  exact ⟨j,jb.trans nb,J⟩

private def widthStop : FirstEulerWidthState C k k₀ → Bool
  | .fence _ => true
  | _ => false

private theorem winnerOuter_width (live : Lanes) (s z : FirstEulerWidthState C k k₀)
    (n : Nat) (T : execute (firstEulerWidthTick live) n s = (z,[])) :
    ChargedSegment (firstEulerOrientTick live) (.prior (.prior (.prior s)))
      (.prior (.prior (.prior z))) [] n := by
  let wrap (q : FirstEulerWidthState C k k₀) : FirstEulerOrientState C k k₀ :=
    .prior (.prior (.prior q))
  exact winnerLiftBefore (firstEulerWidthTick live) (firstEulerOrientTick live) wrap widthStop
    (by intro q H; cases q <;> first | rfl | cases H)
    (by intro q H; cases q <;> first | rfl | cases H) n s z [] T

private def prefixStop : FirstEulerPrefixState C k k₀ → Bool
  | .ready _ => true
  | _ => false

private theorem winnerOuter_prefix (live : Lanes) (s z : FirstEulerPrefixState C k k₀)
    (n : Nat) (T : execute (firstEulerPrefixTick live) n s = (z,[])) :
    ChargedSegment (firstEulerOrientTick live) (.prior (.prior s)) (.prior (.prior z)) [] n := by
  let wrap (q : FirstEulerPrefixState C k k₀) : FirstEulerOrientState C k k₀ := .prior (.prior q)
  exact winnerLiftBefore (firstEulerPrefixTick live) (firstEulerOrientTick live) wrap prefixStop
    (by intro q H; cases q <;> first | rfl | cases H)
    (by intro q H; cases q <;> first | rfl | cases H) n s z [] T

private theorem winnerOrientation_lift_tail (live : Lanes) (s z : FirstEulerOrientState C k k₀)
    (ml mr : List EulerExponent.Mark) (cap : Nat)
    (T : ChargedSegment (firstEulerOrientTick live) s z [] cap) :
    ChargedSegment (winnerOrientationTick live) (.orient s ml mr) (.orient z ml mr) [] cap := by
  obtain ⟨j,jb,E⟩ := T
  exact ⟨j,jb,by rw [winnerOrientation_run,E]⟩

private theorem winnerPositive_from_eligible (p a : Nat) [Fact p.Prime] (three : p%4=3)
    (H : PrimeFieldFactorization.SharedCMWitness.eligible p a) :
    a%p ≠ 0 ∧ (p-a%p)^((p-1)/2)%p = 1 := by
  have hp := H.1
  have A : (a : ZMod p) ≠ 0 := H.2.2.2.1
  have R : a%p ≠ 0 := by
    intro e
    apply A
    simpa only [ZMod.natCast_mod,Nat.cast_zero] using congrArg (fun q : Nat => (q : ZMod p)) e
  have L : a%p<p := Nat.mod_lt _ (by omega)
  have Y : ((p-a%p : Nat) : ZMod p) = -(a : ZMod p) := by
    simp only [Nat.cast_sub (Nat.le_of_lt L),ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  have C : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have Q := (PrimeFieldFactorization.SharedCMWitness.character_iff_square p hp A).mp H.2.2.2.2
  have F := (FiniteField.isSquare_iff C (neg_ne_zero.mpr A)).mp Q
  rw [ZMod.card] at F
  have B : (((p-a%p)^((p-1)/2) : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by
    rw [Nat.cast_pow,Y,Nat.cast_one,show (p-1)/2=p/2 by omega]
    exact F
  have E := (ZMod.natCast_eq_natCast_iff' ((p-a%p)^((p-1)/2)) 1 p).mp B
  exact ⟨R,by simpa only [Nat.mod_eq_of_lt (by omega : 1<p)] using E⟩

/-- Everything on the exact winner board except the one full residue rail
being erased. The private small residue in park is not lent. -/
private structure WinnerResidueKeep (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  park : SharedSiteEulerSeat.Park
  base : WordHead
  exponent : WordHead
  frame : CycleFrame
  lane : EulerOrientOutput
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark

private def winnerResidueKeep (f : EulerOrientState k) (lane : EulerOrientOutput)
    (ml mr : List EulerExponent.Mark) : WinnerResidueKeep k :=
  ⟨f.outer.held,f.outer.prime,f.outer.guide,f.outer.park,f.outer.base,f.outer.exponent,
    f.frame,lane,ml,mr⟩

private inductive WinnerResidueRelease (C k k₀ : Nat) where
  | prior (s : WinnerOrientation C k k₀)
  | erasing (keep : WinnerResidueKeep k) (rail : EraseHead Cell)

private def winnerResidueFence : WinnerOrientation C k k₀ → Bool
  | .orient (.orient ⟨.ready _,_,_⟩) _ _ => true
  | _ => false

private def winnerResidueTick (live : Lanes) :
    WinnerResidueRelease C k k₀ → WinnerResidueRelease C k k₀ × List Event
  | .prior (.orient (.orient f@⟨.ready lane,_,_⟩) ml mr) =>
      (.erasing (winnerResidueKeep f lane ml mr)
        ⟨.gather,f.outer.sourceLeft,f.outer.sourceRight⟩,[])
  | .prior s =>
      let z := winnerOrientationTick live s
      (.prior z.1,z.2)
  | .erasing h r => (.erasing h (eraseHeadTick r).1,[])

private theorem winnerResidueFence_idle (live : Lanes)
    (s : WinnerOrientation C k k₀) (h : winnerResidueFence s = true) :
    winnerOrientationTick live s = (s,[]) := by
  cases s with
  | prior _ => cases h
  | euler _ _ => cases h
  | orient s ml mr =>
    cases s with
    | prior _ => cases h
    | orient f =>
      rcases f with ⟨phase,o,g⟩
      cases phase <;> first | rfl | cases h

private theorem winnerResidueFence_go (live : Lanes)
    (s : WinnerOrientation C k k₀) (h : winnerResidueFence s = false) :
    winnerResidueTick live (.prior s) =
      (.prior (winnerOrientationTick live s).1,(winnerOrientationTick live s).2) := by
  cases s with
  | prior _ => rfl
  | euler _ _ => rfl
  | orient s ml mr =>
    cases s with
    | prior _ => rfl
    | orient f =>
      rcases f with ⟨phase,o,g⟩
      cases phase <;> first | rfl | cases h

private theorem winnerResidueErase_run (live : Lanes) (h : WinnerResidueKeep k)
    (s : EraseHead Cell) (j : Nat) :
    execute (winnerResidueTick (C:=C) (k₀:=k₀) live) j (.erasing h s) =
      (.erasing h (execute eraseHeadTick j s).1,[]) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [execute.eq_2,winnerResidueTick,ih,List.nil_append]

private theorem winnerResidue_after (live : Lanes)
    (start : WinnerOrientation C k k₀) (final : EulerOrientState k)
    (lane : EulerOrientOutput) (ml mr : List EulerExponent.Mark)
    (h : final.phase = .ready lane) (cap : Nat)
    (H : ChargedSegment (winnerOrientationTick live) start
      (.orient (.orient final) ml mr) [] cap) :
    ChargedSegment (winnerResidueTick (C:=C) (k₀:=k₀) live) (.prior start)
      (.erasing (winnerResidueKeep final lane ml mr) ⟨.ready,[],[]⟩) []
      ((cap+1)+eraseCost final.outer.sourceLeft final.outer.sourceRight) := by
  let held := winnerResidueKeep final lane ml mr
  let rail : EraseHead Cell := ⟨.gather,final.outer.sourceLeft,final.outer.sourceRight⟩
  obtain ⟨n,hn,E⟩ := H
  have lifted := winnerLiftBefore (winnerOrientationTick live) (winnerResidueTick live)
    WinnerResidueRelease.prior winnerResidueFence
    (winnerResidueFence_idle live) (winnerResidueFence_go live) n start _ [] E
  have before : ChargedSegment (winnerResidueTick live) (.prior start)
      (.prior (.orient (.orient final) ml mr)) [] cap := by
    obtain ⟨j,hj,J⟩ := lifted
    exact ⟨j,hj.trans hn,J⟩
  have arm : winnerResidueTick (C:=C) (k₀:=k₀) live
      (.prior (.orient (.orient final) ml mr)) = (.erasing held rail,[]) := by
    rcases final with ⟨phase,o,g⟩
    change phase = .ready lane at h
    subst phase
    rfl
  have one : ChargedSegment (winnerResidueTick (C:=C) (k₀:=k₀) live)
      (.prior (.orient (.orient final) ml mr)) (.erasing held rail) [] 1 :=
    ⟨1,le_rfl,by simp [execute,arm]⟩
  have wipe : ChargedSegment (winnerResidueTick (C:=C) (k₀:=k₀) live)
      (.erasing held rail) (.erasing held ⟨.ready,[],[]⟩) []
      (eraseCost final.outer.sourceLeft final.outer.sourceRight) := by
    refine ⟨_,le_rfl,?_⟩
    rw [winnerResidueErase_run,show rail =
      ⟨.gather,final.outer.sourceLeft,final.outer.sourceRight⟩ from rfl,eraseHeadRun]
  exact (before.join one).join wipe

private inductive WinnerDPhase where
  | low | high (bit : Bool) | seek (tau : Bool)
  | hiZero (second : Bool) | back (tau : Bool) | loZero (second : Bool)
  | seal (tau : Bool) | done (tau : Bool) | bad

private structure WinnerDWork (k : Nat) where
  phase : WinnerDPhase
  keep : WinnerResidueKeep k
  rail : EraseHead Cell

private def winnerDCursor (h : WinnerResidueKeep k) (l r gs : List Cell) :
    WinnerResidueKeep k :=
  {h with guide := gs, park := {h.park with counter :=
    {h.park.counter with left := l, right := r}}}

private theorem winnerDCursor_self (h : WinnerResidueKeep k) :
    winnerDCursor h h.park.counter.left h.park.counter.right h.guide = h := by
  rcases h with ⟨held,p,g,park,base,exp,f,lane,ml,mr⟩
  rcases park with ⟨c,gt,raw,tl,tr⟩
  cases c
  rfl

@[simp] private theorem winnerDCursor_twice (h : WinnerResidueKeep k)
    (l r gs l' r' gs' : List Cell) :
    winnerDCursor (winnerDCursor h l r gs) l' r' gs' =
      winnerDCursor h l' r' gs' := rfl

private def winnerDCol (b : Bool) : Cell := .raw ⟨false,false,b⟩

/-- During writing, the list is the material strictly to the right of
the current blank, as in SharedSiteEulerSeat.filling. A write moves left.
The seal writes the start and settles right in a separate row. -/
private def winnerDWrite (v : EraseHead Cell) (c : Cell) : EraseHead Cell :=
  {v with rest := c::v.rest}

private def winnerDForward (h : WinnerResidueKeep k) (d : Digit) (tail : List Cell) :
    WinnerResidueKeep k :=
  winnerDCursor h (.raw d::h.park.counter.left) tail (.stop::h.guide)

private def winnerDWorkTick (s : WinnerDWork k) : WinnerDWork k × List Event :=
  let h := s.keep
  let c := h.park.counter
  let bad := ({s with phase := .bad},[])
  match s.phase with
  | .low =>
    match c.right with
    | .raw d::r => (⟨.high d.p,winnerDForward h d r,s.rail⟩,[])
    | _ => bad
  | .high b =>
    match c.right with
    | .raw d::r => (⟨.seek (b && d.p),winnerDForward h d r,s.rail⟩,[])
    | _ => bad
  | .seek tau =>
    match c.right with
    | .raw d::r => (⟨.seek tau,winnerDForward h d r,s.rail⟩,[])
    | .stop::_ =>
      (⟨if tau then .hiZero false else .back false,h,winnerDWrite s.rail .stop⟩,[])
    | _ => bad
  | .hiZero second =>
    (⟨if second then .back true else .hiZero true,h,winnerDWrite s.rail (winnerDCol false)⟩,[])
  | .back tau =>
    match h.guide with
    | .stop::gs =>
      match c.left with
      | .raw d::l =>
        (⟨.back tau,winnerDCursor h l (.raw d::c.right) gs,
          winnerDWrite s.rail (winnerDCol d.p)⟩,[])
      | _ => bad
    | [.start] => ({s with phase := if tau then .seal true else .loZero false},[])
    | _ => bad
  | .loZero second =>
    (⟨if second then .seal false else .loZero true,h,winnerDWrite s.rail (winnerDCol false)⟩,[])
  | .seal tau => (⟨.done tau,h,⟨.ready,[.start],s.rail.rest⟩⟩,[])
  | .done _ | .bad => (s,[])

/-- New logic opens only the actual old erase halt. No arbitrary words
are supplied to the D writer, and the same rail field moves into work. -/
private inductive WinnerDState (C k k₀ : Nat) where
  | prior (s : WinnerResidueRelease C k k₀)
  | work (s : WinnerDWork k)

private def winnerDTick (live : Lanes) :
    WinnerDState C k k₀ → WinnerDState C k k₀ × List Event
  | .prior (.erasing h r@⟨.ready,[],[]⟩) => (.work ⟨.low,h,r⟩,[])
  | .prior s =>
    let z := winnerResidueTick live s
    (.prior z.1,z.2)
  | .work s =>
    let z := winnerDWorkTick s
    (.work z.1,z.2)

private def winnerDBits (tau : Bool) (bs : List Bool) : List Bool :=
  if tau then bs++[false,false] else [false,false]++bs

private def winnerDFinal (tau : Bool) (bs : List Bool) : EraseHead Cell :=
  ⟨.ready,[.start],(winnerDBits tau bs).map winnerDCol ++ [.stop]⟩

private theorem winnerD_seek (tau : Bool) (h : WinnerResidueKeep k) (ds : List Digit)
    (l r gs : List Cell) (v : EraseHead Cell) :
    execute winnerDWorkTick ds.length
      ⟨.seek tau,winnerDCursor h l (ds.map Cell.raw++r) gs,v⟩ =
      (⟨.seek tau,winnerDCursor h (ds.reverse.map Cell.raw++l) r
          (List.replicate ds.length .stop++gs),v⟩,[]) := by
  induction ds generalizing l gs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,execute.eq_2]
    have first : winnerDWorkTick
        ⟨.seek tau,winnerDCursor h l ((d::ds).map Cell.raw++r) gs,v⟩ =
        (⟨.seek tau,winnerDCursor h (.raw d::l) (ds.map Cell.raw++r) (.stop::gs),v⟩,[]) :=
      rfl
    simp only [first,ih,List.nil_append]
    simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private theorem winnerD_back (tau : Bool) (h : WinnerResidueKeep k) (ds : List Digit)
    (l r gs out : List Cell) :
    execute winnerDWorkTick ds.length
      ⟨.back tau,winnerDCursor h (ds.map Cell.raw++l) r
        (List.replicate ds.length .stop++gs),⟨.ready,[],out⟩⟩ =
      (⟨.back tau,winnerDCursor h l (ds.reverse.map Cell.raw++r) gs,
        ⟨.ready,[],ds.reverse.map (fun d => winnerDCol d.p)++out⟩⟩,[]) := by
  induction ds generalizing r out with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,execute.eq_2]
    have first : winnerDWorkTick
        ⟨.back tau,winnerDCursor h ((d::ds).map Cell.raw++l) r
          (List.replicate (ds.length+1) .stop++gs),⟨.ready,[],out⟩⟩ =
        (⟨.back tau,winnerDCursor h (ds.map Cell.raw++l) (.raw d::r)
          (List.replicate ds.length .stop++gs),⟨.ready,[],winnerDCol d.p::out⟩⟩,[]) :=
      rfl
    simp only [first,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem winnerD_rows (h : WinnerResidueKeep k) (d e : Digit)
    (es : List Digit) (tail : List Cell)
    (A : h.park.counter.right = (d::e::es).map Cell.raw++ .stop::tail)
    (G : h.guide = [.start]) :
    execute winnerDWorkTick (2*(d::e::es).length+5) ⟨.low,h,⟨.ready,[],[]⟩⟩ =
      (⟨.done (d.p && e.p),h,winnerDFinal (d.p && e.p) ((d::e::es).map Digit.p)⟩,[]) := by
  let ds := d::e::es
  let r := Cell.stop::tail
  let l := h.park.counter.left
  let tau := d.p && e.p
  let v : EraseHead Cell := ⟨.ready,[],[]⟩
  let c := winnerDCursor h (ds.reverse.map Cell.raw++l) r
    (List.replicate ds.length .stop++[.start])
  have In : winnerDCursor h l (ds.map Cell.raw++r) [.start] = h := by
    change winnerDCursor h l ((d::e::es).map Cell.raw++ .stop::tail) [.start] = h
    rw [← A,← G,winnerDCursor_self]
  have first : execute winnerDWorkTick 2
      ⟨.low,winnerDCursor h l (ds.map Cell.raw++r) [.start],v⟩ =
      (⟨.seek tau,winnerDCursor h (.raw e::.raw d::l)
        (es.map Cell.raw++r) [.stop,.stop,.start],v⟩,[]) := rfl
  rw [In] at first
  have rest := winnerD_seek tau h es (.raw e::.raw d::l) r [.stop,.stop,.start] v
  have scan : execute winnerDWorkTick (2+es.length) ⟨.low,h,v⟩ =
      (⟨.seek tau,c,v⟩,[]) := by
    simpa [c,ds,List.reverse_cons,List.replicate_succ',List.append_assoc] using
      join_empty winnerDWorkTick first rest
  have back (t : Bool) (out : List Cell) :
      execute winnerDWorkTick ds.length ⟨.back t,c,⟨.ready,[],out⟩⟩ =
        (⟨.back t,h,⟨.ready,[],ds.map (fun d => winnerDCol d.p)++out⟩⟩,[]) := by
    have B := winnerD_back t h ds.reverse l r [.start] out
    rw [List.length_reverse] at B
    simpa only [c,List.reverse_reverse,In] using B
  cases t : tau with
  | false =>
    let out : List Cell := [.stop]
    have seat : execute winnerDWorkTick 1 ⟨.seek tau,c,v⟩ =
        (⟨.back false,c,⟨.ready,[],out⟩⟩,[]) := by
      simpa only [t] using (show execute winnerDWorkTick 1 ⟨.seek false,c,v⟩ =
        (⟨.back false,c,⟨.ready,[],out⟩⟩,[]) from rfl)
    have sealed : execute winnerDWorkTick 4
        ⟨.back false,h,⟨.ready,[],ds.map (fun d => winnerDCol d.p)++out⟩⟩ =
        (⟨.done tau,h,winnerDFinal tau (ds.map Digit.p)⟩,[]) := by
      simp [execute,winnerDWorkTick,G,t,winnerDWrite,winnerDFinal,winnerDBits,out,
        List.map_map,Function.comp_def]
    have J := join_empty winnerDWorkTick
      (join_empty winnerDWorkTick (join_empty winnerDWorkTick scan seat) (back false out)) sealed
    have N : ((2+es.length)+1)+ds.length+4 = 2*ds.length+5 := by
      simp only [ds,List.length_cons]
      omega
    rw [N] at J
    exact J
  | true =>
    let out := [winnerDCol false,winnerDCol false,Cell.stop]
    have seat : execute winnerDWorkTick 3 ⟨.seek tau,c,v⟩ =
        (⟨.back true,c,⟨.ready,[],out⟩⟩,[]) := by
      simpa only [t] using (show execute winnerDWorkTick 3 ⟨.seek true,c,v⟩ =
        (⟨.back true,c,⟨.ready,[],out⟩⟩,[]) from rfl)
    have sealed : execute winnerDWorkTick 2
        ⟨.back true,h,⟨.ready,[],ds.map (fun d => winnerDCol d.p)++out⟩⟩ =
        (⟨.done tau,h,winnerDFinal tau (ds.map Digit.p)⟩,[]) := by
      simp [execute,winnerDWorkTick,G,t,winnerDFinal,winnerDBits,out,
        List.map_map,Function.comp_def,List.append_assoc]
    have J := join_empty winnerDWorkTick
      (join_empty winnerDWorkTick (join_empty winnerDWorkTick scan seat) (back true out)) sealed
    have N : ((2+es.length)+3)+ds.length+2 = 2*ds.length+5 := by
      simp only [ds,List.length_cons]
      omega
    rw [N] at J
    exact J

private def winnerDValue (a : Nat) : Nat := if a%4=3 then a else 4*a

private def winnerDAt (w a : Nat) : EraseHead Cell :=
  ⟨.ready,[.start],(canonicalBits (w+2) (winnerDValue a)).map winnerDCol++[.stop]⟩

private theorem winnerD_append_zeros (s : List Bool) :
    represented id (s++[false,false]) = represented id s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [represented,ih]

private theorem winnerD_actual (h : WinnerResidueKeep k) (w a : Nat) (tail : List Cell)
    (A : h.park.counter.right = RawCandidateCounter.rowsAt w a tail)
    (G : h.guide = [.start]) (fit : a<2^w) (big : 3<a) :
    execute winnerDWorkTick (2*w+5) ⟨.low,h,⟨.ready,[],[]⟩⟩ =
      (⟨.done (decide (a%4=3)),h,winnerDAt w a⟩,[]) := by
  have two : 2≤w := by
    by_contra H
    have K : w=0 ∨ w=1 := by omega
    rcases K with rfl | rfl <;> norm_num at fit <;> omega
  obtain ⟨v,V⟩ := Nat.exists_eq_add_of_le two
  have W : w=v+2 := by omega
  let d : Digit := ⟨false,false,low a⟩
  let e : Digit := ⟨false,false,low (a/2)⟩
  let es := encode v 0 0 (a/2/2)
  have Rows : encode w 0 0 a = d::e::es := by
    rw [W]
    simp only [d,e,es,encode,Nat.zero_div,show low (0 : Nat)=false from rfl]
  have Tag : (d.p && e.p) = decide (a%4=3) := by
    change (low a && low (a/2)) = _
    apply Bool.eq_iff_iff.mpr
    simp only [low,Bool.and_eq_true,decide_eq_true_eq]
    omega
  let bs := (encode w 0 0 a).map Digit.p
  let tau := decide (a%4=3)
  have Length : bs.length=w := by simp only [bs,List.length_map,encode_length]
  have Vbs : represented id bs=a := by
    simpa only [bs,represented_map,id_eq] using
      (encode_read w 0 0 a (Nat.two_pow_pos _) (Nat.two_pow_pos _) fit).2.2
  have Width : (winnerDBits tau bs).length=w+2 := by
    cases tau with
    | false =>
      simp [winnerDBits,Length,Nat.add_comm]
      omega
    | true => simp [winnerDBits,Length]
  have Value : represented id (winnerDBits tau bs)=winnerDValue a := by
    by_cases H : a%4=3
    · simp [winnerDBits,winnerDValue,tau,H,winnerD_append_zeros,Vbs]
    · simp [winnerDBits,winnerDValue,tau,H,represented,bitN,Vbs]
      omega
  have FitD : winnerDValue a<2^(w+2) := by
    rw [pow_add]
    change winnerDValue a < 2^w*4
    unfold winnerDValue
    split <;> omega
  have Bits : winnerDBits tau bs=canonicalBits (w+2) (winnerDValue a) := by
    apply sameBits
    · rw [Width,canonicalBits_length]
    · rw [Value]
      symm
      simpa only [canonicalBits,represented_map,id_eq] using
        (encode_read (w+2) (winnerDValue a) 0 0 FitD (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have A' : h.park.counter.right = (d::e::es).map Cell.raw++ .stop::tail := by
    simpa only [RawCandidateCounter.rowsAt,Rows] using A
  have L : (d::e::es).length=w := by rw [← Rows,encode_length]
  have R := winnerD_rows h d e es tail A' G
  rw [L,Tag,← Rows] at R
  change execute winnerDWorkTick (2*w+5) ⟨.low,h,⟨.ready,[],[]⟩⟩ =
    (⟨.done tau,h,winnerDFinal tau bs⟩,[]) at R
  rw [winnerDFinal,Bits] at R
  exact R

private def winnerDFence : WinnerResidueRelease C k k₀ → Bool
  | .erasing _ ⟨.ready,[],[]⟩ => true
  | _ => false

private theorem winnerDFence_idle (live : Lanes)
    (s : WinnerResidueRelease C k k₀) (h : winnerDFence s = true) :
    winnerResidueTick live s = (s,[]) := by
  cases s with
  | prior _ => cases h
  | erasing keeper r =>
    rcases r with ⟨phase,l,r⟩
    cases phase <;> cases l <;> cases r <;> first | rfl | cases h

private theorem winnerDFence_go (live : Lanes)
    (s : WinnerResidueRelease C k k₀) (h : winnerDFence s = false) :
    winnerDTick live (.prior s) =
      (.prior (winnerResidueTick live s).1,(winnerResidueTick live s).2) := by
  cases s with
  | prior _ => rfl
  | erasing keeper r =>
    rcases r with ⟨phase,l,r⟩
    cases phase <;> cases l <;> cases r <;> first | rfl | cases h

private theorem winnerDWork_run (live : Lanes) (s : WinnerDWork k) (n : Nat) :
    execute (winnerDTick (C:=C) (k₀:=k₀) live) n (.work s) =
      let z := execute winnerDWorkTick n s
      (.work z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,winnerDTick,ih]

private theorem winnerD_after (live : Lanes)
    (s : WinnerResidueRelease C k k₀) (h : WinnerResidueKeep k)
    (w a : Nat) (tail : List Cell)
    (A : h.park.counter.right=RawCandidateCounter.rowsAt w a tail)
    (G : h.guide=[.start]) (fit : a<2^w) (big : 3<a) (cap : Nat)
    (H : ChargedSegment (winnerResidueTick live) s
      (.erasing h ⟨.ready,[],[]⟩) [] cap) :
    ChargedSegment (winnerDTick (C:=C) (k₀:=k₀) live) (.prior s)
      (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩) [] ((cap+1)+(2*w+5)) := by
  obtain ⟨n,hn,E⟩ := H
  have lifted := winnerLiftBefore (winnerResidueTick live) (winnerDTick live)
    WinnerDState.prior winnerDFence (winnerDFence_idle live) (winnerDFence_go live)
    n s _ [] E
  have before : ChargedSegment (winnerDTick live) (.prior s)
      (.prior (.erasing h ⟨.ready,[],[]⟩)) [] cap := by
    obtain ⟨j,hj,J⟩ := lifted
    exact ⟨j,hj.trans hn,J⟩
  have arm : ChargedSegment (winnerDTick (C:=C) (k₀:=k₀) live)
      (.prior (.erasing h ⟨.ready,[],[]⟩)) (.work ⟨.low,h,⟨.ready,[],[]⟩⟩) [] 1 :=
    ⟨1,le_rfl,rfl⟩
  have write : ChargedSegment (winnerDTick (C:=C) (k₀:=k₀) live)
      (.work ⟨.low,h,⟨.ready,[],[]⟩⟩)
      (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩) [] (2*w+5) := by
    refine ⟨_,le_rfl,?_⟩
    rw [winnerDWork_run,winnerD_actual h w a tail A G fit big]
  exact (before.join arm).join write

/- Source-only add-only insertion for public 88ac3a7af5d2fb4e90eb5680129876035c73a1f3,
   Gate blob bfd261eebc9855243abfde39b7b7616466d93f45. Insert in
   CorrectedSmallRefusal.SuccessorMarkLoan after winnerD_after, before winnerFullCap.
   No imports or public changes. This draft has not been run through Lean. -/

private inductive WinnerFormPhase where
  | low (tau : Bool) | high (tau : Bool)
  | emit (tau first carry : Bool) | back | ready | bad

private structure WinnerFormWork (k : Nat) where
  phase : WinnerFormPhase
  keep : WinnerResidueKeep k
  d : EraseHead Cell
  out : EraseHead Cell

private inductive WinnerFormState (C k k₀ : Nat) where
  | prior (s : WinnerDState C k k₀) (reserve : EraseHead Cell)
  | work (s : WinnerFormWork k)

private def winnerFormR (r : EraseHead Cell) (c : Cell) (tail : List Cell) : EraseHead Cell :=
  ⟨.ready,c::r.past,tail⟩

private def winnerFormL : EraseHead Cell → Option (EraseHead Cell)
  | ⟨_,c::p,r⟩ => some ⟨.ready,p,c::r⟩
  | _ => none

private def winnerFormDigit (tau first carry b : Bool) : Digit :=
  ⟨first,first && tau,Bool.xor b carry⟩

private def winnerFormSign : Digit := ⟨false,false,false⟩

/-- Only the two actual form heads move. In particular, keep is never rebuilt
from p, a, u, a cache hit, or any of the earlier verdict data. -/
private def winnerFormWorkTick (s : WinnerFormWork k) : WinnerFormWork k × List Event :=
  let bad := ({s with phase := .bad},[])
  match s.phase with
  | .low tau =>
    match s.d.rest,s.out.past,s.out.rest with
    | .raw ⟨false,false,b⟩::tail,[],[] =>
      if b = tau then
        (⟨.high tau,s.keep,winnerFormR s.d (winnerDCol b) tail,winnerFormR s.out .start []⟩,[])
      else bad
    | _,_,_ => bad
  | .high tau =>
    match s.d.rest,s.out.rest with
    | .raw ⟨false,false,b⟩::tail,[] =>
      if b = tau then
        (⟨.emit tau true tau,s.keep,winnerFormR s.d (winnerDCol b) tail,
          winnerFormR s.out (.raw winnerFormSign) []⟩,[])
      else bad
    | _,_ => bad
  | .emit tau first carry =>
    match s.d.rest,s.out.rest with
    | .raw ⟨false,false,b⟩::tail,[] =>
      (⟨.emit tau false (b && carry),s.keep,winnerFormR s.d (winnerDCol b) tail,
        winnerFormR s.out (.raw (winnerFormDigit tau first carry b)) []⟩,[])
    | .stop::_,[] =>
      if !first && !carry then
        match winnerFormL s.d,winnerFormL {s.out with rest := [.stop]} with
        | some d,some out => (⟨.back,s.keep,d,out⟩,[])
        | _,_ => bad
      else bad
    | _,_ => bad
  | .back =>
    match s.out.rest with
    | .start::tail => (⟨.ready,s.keep,s.d,winnerFormR s.out .start tail⟩,[])
    | .raw _::_ =>
      match winnerFormL s.d,winnerFormL s.out with
      | some d,some out => (⟨.back,s.keep,d,out⟩,[])
      | _,_ => bad
    | _ => bad
  | .ready | .bad => (s,[])

/-- The extra rail is parked throughout prior, not allocated at D-done.
The first low-bit read is also the admission row. -/
private def winnerFormTick (live : Lanes) : WinnerFormState C k k₀ →
    WinnerFormState C k k₀ × List Event
  | .prior (.work ⟨.done tau,h,d⟩) reserve@⟨.ready,[],[]⟩ =>
    let z := winnerFormWorkTick ⟨.low tau,h,d,reserve⟩
    (.work z.1,z.2)
  | .prior s reserve =>
    let z := winnerDTick live s
    (.prior z.1 reserve,z.2)
  | .work s =>
    let z := winnerFormWorkTick s
    (.work z.1,z.2)

private def winnerFormCols (tau : Bool) : Bool → Bool → List Bool → List Digit × Bool
  | _,c,[] => ([],c)
  | first,c,b::bs =>
    let z := winnerFormCols tau false (b && c) bs
    (winnerFormDigit tau first c b::z.1,z.2)

private theorem winnerFormCols_exact (tau first c : Bool) (bs : List Bool) :
    let z := winnerFormCols tau first c bs
    z.1.length = bs.length ∧
      represented Digit.x z.1 = (if bs = [] then 0 else bitN first) ∧
      represented Digit.y z.1 = (if bs = [] then 0 else bitN (first && tau)) ∧
      represented Digit.p z.1 + 2^bs.length * bitN z.2 = represented id bs + bitN c := by
  induction bs generalizing first c with
  | nil => simp [winnerFormCols,represented]
  | cons b bs ih =>
    have H := ih false (b && c)
    dsimp only at H
    rcases H with ⟨L,A,B,Q⟩
    have A₀ : represented Digit.x (winnerFormCols tau false (b && c) bs).1 = 0 := by
      rw [A]
      split <;> rfl
    have B₀ : represented Digit.y (winnerFormCols tau false (b && c) bs).1 = 0 := by
      rw [B]
      split <;> rfl
    have U : bitN (Bool.xor b c)+2*bitN (b && c)=bitN b+bitN c := by
      cases b <;> cases c <;> decide
    refine ⟨congrArg (fun n => n+1) L,?_,?_,?_⟩
    · simp only [winnerFormCols,winnerFormDigit,represented,A₀,List.cons_ne_nil,
        ite_false,Nat.mul_zero,Nat.add_zero]
    · simp only [winnerFormCols,winnerFormDigit,represented,B₀,List.cons_ne_nil,
        ite_false,Nat.mul_zero,Nat.add_zero]
    · simp only [winnerFormCols,winnerFormDigit,represented,List.length_cons,id_eq]
      rw [pow_succ,Nat.mul_comm (2^bs.length) 2,Nat.mul_assoc]
      omega

private theorem winnerForm_emit (live : Lanes) (h : WinnerResidueKeep k)
    (tau first c : Bool) (bs : List Bool) (dp op tail : List Cell) :
    let z := winnerFormCols tau first c bs
    execute (winnerFormTick (C:=C) (k₀:=k₀) live) bs.length
      (.work ⟨.emit tau first c,h,⟨.ready,dp,bs.map winnerDCol++tail⟩,⟨.ready,op,[]⟩⟩) =
      (.work ⟨.emit tau (if bs=[] then first else false) z.2,h,
        ⟨.ready,bs.reverse.map winnerDCol++dp,tail⟩,
        ⟨.ready,z.1.reverse.map Cell.raw++op,[]⟩⟩,[]) := by
  induction bs generalizing first c dp op with
  | nil => rfl
  | cons b bs ih =>
    have T : winnerFormTick (C:=C) (k₀:=k₀) live
        (.work ⟨.emit tau first c,h,⟨.ready,dp,winnerDCol b::(bs.map winnerDCol++tail)⟩,
          ⟨.ready,op,[]⟩⟩) =
        (.work ⟨.emit tau false (b && c),h,
          ⟨.ready,winnerDCol b::dp,bs.map winnerDCol++tail⟩,
          ⟨.ready,.raw (winnerFormDigit tau first c b)::op,[]⟩⟩,[]) := rfl
    simp only [List.length_cons,List.map_cons,List.cons_append,execute.eq_2,T,
      ih,List.nil_append,winnerFormCols,List.cons_ne_nil,ite_false,ite_self,
      List.reverse_cons,List.map_append,List.map_nil,List.append_assoc]

private theorem winnerForm_back (live : Lanes) (h : WinnerResidueKeep k)
    (xs : List Bool) (ys : List Digit) (L : xs.length = ys.length)
    (dp op dr rr : List Cell) (x : Bool) (y : Digit) :
    execute (winnerFormTick (C:=C) (k₀:=k₀) live) xs.length
      (.work ⟨.back,h,⟨.ready,xs.map winnerDCol++dp,winnerDCol x::dr⟩,
        ⟨.ready,ys.map Cell.raw++op,.raw y::rr⟩⟩) =
      (.work ⟨.back,h,⟨.ready,dp,xs.reverse.map winnerDCol++winnerDCol x::dr⟩,
        ⟨.ready,op,ys.reverse.map Cell.raw++ .raw y::rr⟩⟩,[]) := by
  induction xs generalizing ys x y dr rr with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp at L
  | cons b xs ih =>
    cases ys with
    | nil => simp at L
    | cons d ys =>
      have LL : xs.length = ys.length := by simpa using L
      have T : winnerFormTick (C:=C) (k₀:=k₀) live
          (.work ⟨.back,h,
            ⟨.ready,winnerDCol b::(xs.map winnerDCol++dp),winnerDCol x::dr⟩,
            ⟨.ready,.raw d::(ys.map Cell.raw++op),.raw y::rr⟩⟩) =
          (.work ⟨.back,h,⟨.ready,xs.map winnerDCol++dp,winnerDCol b::winnerDCol x::dr⟩,
            ⟨.ready,ys.map Cell.raw++op,.raw d:: .raw y::rr⟩⟩,[]) := rfl
      simp only [List.length_cons,List.map_cons,List.cons_append,execute.eq_2,T,
        ih ys LL,List.nil_append,List.reverse_cons,List.map_append,List.map_nil,List.append_assoc]

private def winnerFormHi (w a : Nat) : List Bool :=
  canonicalBits w (winnerDValue a/4)

private def winnerFormRow (w a : Nat) : List Digit :=
  (winnerFormCols (decide (a%4=3)) true (decide (a%4=3)) (winnerFormHi w a)).1

private def winnerFormAt (w a : Nat) : EraseHead Cell :=
  ⟨.ready,[.start],.raw winnerFormSign :: (winnerFormRow w a).map Cell.raw ++ [.stop]⟩

private theorem winnerFormNum (w a : Nat) (fit : a<2^w) :
    let tau := decide (a%4=3)
    let D := winnerDValue a
    D%4 = 3*bitN tau ∧ D/4+bitN tau < 2^w ∧
    D/4+bitN tau = (D+bitN tau)/4 := by
  dsimp only
  by_cases H : a%4=3
  · have DD : winnerDValue a = a := by simp [winnerDValue,H]
    have Bt : bitN (decide (a%4=3)) = 1 := by simp [bitN,H]
    rw [DD,Bt]
    exact ⟨H,by omega,by omega⟩
  · have DD : winnerDValue a = 4*a := by simp [winnerDValue,H]
    have Bt : bitN (decide (a%4=3)) = 0 := by simp [bitN,H]
    rw [DD,Bt]
    exact ⟨by omega,by omega,by omega⟩

private theorem winnerFormHi_read (w a : Nat) (fit : a<2^w) :
    represented id (winnerFormHi w a) = winnerDValue a/4 := by
  have H : winnerDValue a/4 + bitN (decide (a%4=3)) < 2^w :=
    (winnerFormNum w a fit).2.1
  have F : winnerDValue a/4 < 2^w := by omega
  simpa only [winnerFormHi,canonicalBits,represented_map,id_eq] using
    (encode_read w (winnerDValue a/4) 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem winnerFormD_shape (w a : Nat) (fit : a<2^w) :
    let tau := decide (a%4=3)
    winnerDAt w a = ⟨.ready,[.start],winnerDCol tau::winnerDCol tau::
      ((winnerFormHi w a).map winnerDCol++[.stop])⟩ := by
  intro tau
  let D := winnerDValue a
  have F : D < 2^(w+2) := by
    rw [pow_add]
    change winnerDValue a < 2^w*4
    unfold winnerDValue
    split <;> omega
  have V : represented id (canonicalBits (w+2) D) = D := by
    simpa only [canonicalBits,represented_map,id_eq] using
      (encode_read (w+2) D 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have M : D%4 = 3*bitN tau := (winnerFormNum w a fit).1
  have S : canonicalBits (w+2) D = tau::tau::winnerFormHi w a := by
    apply sameBits
    · simp only [winnerFormHi,canonicalBits_length,List.length_cons]
    · rw [V]
      simp only [represented,id_eq,winnerFormHi_read w a fit]
      change D = bitN tau + 2*(bitN tau + 2*(D/4))
      omega
  change (⟨.ready,[.start],(canonicalBits (w+2) D).map winnerDCol++[.stop]⟩ :
    EraseHead Cell) = _
  simp only [S,List.map_cons,List.cons_append]

private theorem winnerFormRows_exact (w a : Nat) (fit : a<2^w) (big : 3<a) :
    let tau := decide (a%4=3)
    let D := winnerDValue a
    let row := winnerFormRow w a
    row.length = w ∧ represented Digit.x row = 1 ∧ represented Digit.y row = bitN tau ∧
    represented Digit.p row = (D+bitN tau)/4 ∧
    (winnerFormCols tau true tau (winnerFormHi w a)).2 = false := by
  intro tau D row
  have W : 0<w := by
    by_contra H
    have Z : w=0 := by omega
    subst w
    simp at fit
    omega
  have L : (winnerFormHi w a).length=w := canonicalBits_length _ _
  have N : winnerFormHi w a ≠ [] := by intro E; rw [E] at L; simp at L; omega
  have H := winnerFormCols_exact tau true tau (winnerFormHi w a)
  dsimp only at H
  rcases H with ⟨Hlen,A,B,Q⟩
  rw [ite_eq_right N] at A B
  rw [L,winnerFormHi_read w a fit] at Q
  have HS : D/4+bitN tau <2^w := (winnerFormNum w a fit).2.1
  have EQ : D/4+bitN tau = (D+bitN tau)/4 := (winnerFormNum w a fit).2.2
  have Z : (winnerFormCols tau true tau (winnerFormHi w a)).2 = false := by
    cases E : (winnerFormCols tau true tau (winnerFormHi w a)).2 with
    | false => rfl
    | true =>
      simp only [E,show bitN true=1 from rfl,Nat.mul_one] at Q
      omega
  rw [Z] at Q
  change represented Digit.p row + 2^w * bitN false = D/4+bitN tau at Q
  have P : represented Digit.p row = D/4+bitN tau := by
    simpa only [show bitN false=0 from rfl,Nat.mul_zero,Nat.add_zero] using Q
  exact ⟨Hlen.trans L,A,B,P.trans EQ,Z⟩

set_option maxHeartbeats 800000 in
private theorem winnerForm_on_D (live : Lanes) (h : WinnerResidueKeep k)
    (w a : Nat) (fit : a<2^w) (big : 3<a) :
    execute (winnerFormTick (C:=C) (k₀:=k₀) live) (2*w+5)
      (.prior (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩) ⟨.ready,[],[]⟩) =
      (.work ⟨.ready,h,winnerDAt w a,winnerFormAt w a⟩,[]) := by
  let tau := decide (a%4=3)
  let hi := winnerFormHi w a
  let row := winnerFormRow w a
  let dp := [winnerDCol tau,winnerDCol tau,.start]
  let op : List Cell := [.raw winnerFormSign,.start]
  let src : EraseHead Cell := ⟨.ready,[.start],winnerDCol tau::winnerDCol tau::
    (hi.map winnerDCol++[.stop])⟩
  have Src : winnerDAt w a = src := winnerFormD_shape w a fit
  have HL : hi.length=w := canonicalBits_length _ _
  obtain ⟨RL,_,_,_,Carry⟩ := winnerFormRows_exact w a fit big
  change row.length=w at RL
  change (winnerFormCols tau true tau hi).2=false at Carry
  have W : 0<w := by
    refine Nat.pos_of_ne_zero ?_
    intro Z
    have A : a<1 := by simpa only [Z,pow_zero] using fit
    omega
  have N : hi ≠ [] := by intro E; rw [E] at HL; simp at HL; omega
  let mid : WinnerFormState C k k₀ := .work ⟨.emit tau true tau,h,
    ⟨.ready,dp,hi.map winnerDCol++[.stop]⟩,⟨.ready,op,[]⟩⟩
  let stop : WinnerFormState C k k₀ := .work ⟨.emit tau false false,h,
    ⟨.ready,hi.reverse.map winnerDCol++dp,[.stop]⟩,
    ⟨.ready,row.reverse.map Cell.raw++op,[]⟩⟩
  have First : execute (winnerFormTick live) 2
      (.prior (.work ⟨.done tau,h,src⟩) ⟨.ready,[],[]⟩) = (mid,[]) := by
    simp [execute,winnerFormTick,winnerFormWorkTick,winnerFormR,winnerDCol,src,mid,dp,op]
  have Fwd : execute (winnerFormTick live) w mid = (stop,[]) := by
    have E := winnerForm_emit (C:=C) (k₀:=k₀) live h tau true tau hi dp op [.stop]
    dsimp only at E
    rw [HL,ite_eq_right N,Carry] at E
    exact E
  cases E : hi.reverse with
  | nil =>
    have L := congrArg List.length E
    simp only [List.length_reverse,HL,List.length_nil] at L
    omega
  | cons x xs =>
    cases R : row.reverse with
    | nil =>
      have L := congrArg List.length R
      simp only [List.length_reverse,RL,List.length_nil] at L
      omega
    | cons y ys =>
      have X : xs.length+1=w := by
        have L := congrArg List.length E
        simpa only [List.length_reverse,HL,List.length_cons] using L.symm
      have Y : ys.length+1=w := by
        have L := congrArg List.length R
        simpa only [List.length_reverse,RL,List.length_cons] using L.symm
      let aligned : WinnerFormState C k k₀ := .work ⟨.back,h,
        ⟨.ready,xs.map winnerDCol++dp,winnerDCol x::[.stop]⟩,
        ⟨.ready,ys.map Cell.raw++op,.raw y::[.stop]⟩⟩
      have Seal : execute (winnerFormTick live) 1 stop = (aligned,[]) := by
        simp only [stop,E,R,List.map_cons,List.cons_append,aligned]
        rfl
      have DE : xs.reverse.map winnerDCol++winnerDCol x::[.stop] =
          hi.map winnerDCol++[.stop] := by
        have J := congrArg List.reverse E
        simp only [List.reverse_reverse,List.reverse_cons] at J
        rw [J,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
      have RE : ys.reverse.map Cell.raw++ .raw y::[.stop] =
          row.map Cell.raw++[.stop] := by
        have J := congrArg List.reverse R
        simp only [List.reverse_reverse,List.reverse_cons] at J
        rw [J,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
      let tail : WinnerFormState C k k₀ := .work ⟨.back,h,
        ⟨.ready,dp,hi.map winnerDCol++[.stop]⟩,
        ⟨.ready,op,row.map Cell.raw++[.stop]⟩⟩
      have Back : execute (winnerFormTick live) xs.length aligned = (tail,[]) := by
        have J := winnerForm_back (C:=C) (k₀:=k₀) live h xs ys (by omega)
          dp op [.stop] [.stop] x y
        rw [DE,RE] at J
        exact J
      have Last : execute (winnerFormTick live) 3 tail =
          (.work ⟨.ready,h,src,winnerFormAt w a⟩,[]) := by
        have Nrow : row ≠ [] := by
          intro Z
          have ZW : 0=w := by simpa only [Z,List.length_nil] using RL
          omega
        obtain ⟨y',ys',Erow⟩ := List.exists_cons_of_ne_nil Nrow
        have O : winnerFormAt w a =
            ⟨.ready,[Cell.start],Cell.raw winnerFormSign::((y'::ys').map Cell.raw++[Cell.stop])⟩ := by
          change (⟨.ready,[Cell.start],Cell.raw winnerFormSign::(row.map Cell.raw++[Cell.stop])⟩ :
            EraseHead Cell) = _
          rw [Erow]
        simp only [tail,O,Erow]
        rfl
      have J₀ := join_empty (winnerFormTick live) First Fwd
      have J₁ := join_empty (winnerFormTick live) J₀ Seal
      have J₂ := join_empty (winnerFormTick live) J₁ Back
      have J₃ := join_empty (winnerFormTick live) J₂ Last
      have T : 2+w+1+xs.length+3=2*w+5 := by omega
      rw [T,← Src] at J₃
      exact J₃

private def winnerFormDFinished : WinnerDState C k k₀ → Bool
  | .work ⟨.done _,_,_⟩ => true
  | _ => false

/-- Lift the literal winning segment with its virgin rail parked from start;
the sole new segment opens the completed D on the same board. -/
private theorem winnerForm_after (live : Lanes) (start : WinnerDState C k k₀)
    (h : WinnerResidueKeep k) (w a cap : Nat) (fit : a<2^w) (big : 3<a)
    (T : ChargedSegment (winnerDTick live) start
      (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩) [] cap) :
    ChargedSegment (winnerFormTick live) (.prior start ⟨.ready,[],[]⟩)
      (.work ⟨.ready,h,winnerDAt w a,winnerFormAt w a⟩) [] (cap+(2*w+5)) := by
  let wrap (s : WinnerDState C k k₀) : WinnerFormState C k k₀ := .prior s ⟨.ready,[],[]⟩
  have idle (s : WinnerDState C k k₀) (H : winnerFormDFinished s=true) :
      winnerDTick live s = (s,[]) := by
    cases s with
    | prior _ => cases H
    | work s =>
      rcases s with ⟨m,h,d⟩
      cases m <;> first | rfl | cases H
  have go (s : WinnerDState C k k₀) (H : winnerFormDFinished s=false) :
      winnerFormTick live (wrap s) = (wrap (winnerDTick live s).1,(winnerDTick live s).2) := by
    cases s with
    | prior _ => rfl
    | work s =>
      rcases s with ⟨m,h,d⟩
      cases m <;> first | rfl | cases H
  obtain ⟨n,L,E⟩ := T
  obtain ⟨j,J,U⟩ := winnerLiftBefore (winnerDTick live) (winnerFormTick live)
    wrap winnerFormDFinished idle go n start _ [] E
  have A : ChargedSegment (winnerFormTick live) (wrap start)
      (wrap (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩)) [] cap :=
    ⟨j,J.trans L,U⟩
  have B : ChargedSegment (winnerFormTick live)
      (wrap (.work ⟨.done (decide (a%4=3)),h,winnerDAt w a⟩))
      (.work ⟨.ready,h,winnerDAt w a,winnerFormAt w a⟩) [] (2*w+5) :=
    ⟨_,le_rfl,winnerForm_on_D live h w a fit big⟩
  exact A.join B

private def winnerOrientationTailCap (n : Nat) : Nat :=
  (n+1)+(3*n+3)+(((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6))

/-- The selected word from the actual true Euler stop. The same terminal
frame supplies the ruler, saved operand and initially blank spare.
This suffix has no Euler or residue input execution. -/
private theorem winnerOrientation_from_populated {C k k₀ : Nat} (live : Lanes) (outer : EulerRootOuter k)
    (frame : CycleFrame) (n w p a : Nat) (fit : p<2^n) (hp : 2<p) (three : p%4=3)
    (big : 3<a) (afit : a<2^w) (nz : a%p≠0)
    (positive : (p-a%p)^((p-1)/2)%p=1)
    (history : EulerExponent.OddPrefixFrame n p a [] frame)
    (spare : ResultReissue.EulerSpareFrame n frame)
    (P : outer.prime.rest = canonicalBits n p) (G : outer.guide = [.start])
    (counterTail : List Cell) (counter : outer.park.counter.right = RawCandidateCounter.rowsAt w a counterTail) :
    let seatAt := fun f => eulerWidthSeatAt outer.prime outer.base outer.exponent
      outer.guide outer.sourceLeft outer.sourceRight outer.park true f
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    ∃ (g : CycleFrame) (final : EulerOrientState k) (lane : EulerOrientOutput)
        (bits : List Bool),
      ChargedSegment (firstEulerOrientTick (C:=C) (k₀:=k₀) live) (fullOuterEntry outer.held (seatAt frame))
        (.orient final) [] (winnerOrientationTailCap n) ∧
      EulerOrientReturn ⟨.aLow,outer,g⟩ final lane bits ∧
      (eulerOrientReadout final lane).rest=canonicalBits n (eulerOrientValue (decide (a%4=3)) p x) ∧
      final.frame.left = [.start] ∧ final.frame.here = [] := by
  intro seatAt y x
  let baseBits := canonicalBits n y
  let qBits := (encode n 0 0 p).map Digit.p
  let priorBits := canonicalBits n (y^(p/4)%p)
  change (∃ earlier : List Bool,
    frame.multiplier = ⟨baseBits.reverse++priorBits.reverse++earlier,[]⟩ ∧
    frame.modulus = ⟨[],qBits⟩ ∧
    (selectRoles frame.roles frame.tapes).t0.rest = []) at history
  obtain ⟨earlier,M,Q,Z⟩ := history
  let moved := eulerWidthHeads frame ⟨qBits.reverse,[]⟩ ⟨priorBits.reverse++earlier,baseBits⟩
  let Start : FirstEulerWidthState C k k₀ := .working (.seating outer.held (seatAt frame))
  let Fence : FirstEulerWidthState C k k₀ := .fence (.seating outer.held (seatAt moved))
  have Hq : qBits.length=n := by simp only [qBits,List.length_map,encode_length]
  have Hb : baseBits.length=n := canonicalBits_length n _
  have D : execute (firstEulerWidthTick live) (n+1) Start = (Fence,[]) :=
    firstEulerWidth_from_populated (C:=C) (k₀:=k₀) live outer.held outer.prime outer.base outer.exponent
      outer.guide outer.sourceLeft outer.sourceRight outer.park true frame n
      qBits baseBits priorBits earlier Hq Hb M Q
  have W := winnerOuter_width live Start Fence (n+1) D
  let t := selectRoles frame.roles frame.tapes
  let loaded : CycleFrame :=
    ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
      ⟨[],qBits⟩,moved.multiplier,frame.left,frame.here⟩
  let Extracted : FirstEulerPrefixState C k k₀ := .ready (.seating outer.held (seatAt loaded))
  have E : execute (firstEulerPrefixTick live) (3*n+3) (.prior Fence) = (Extracted,[]) :=
    mounted_first_euler_prefix_at_fence live outer.held outer.prime outer.base outer.exponent outer.guide
      outer.sourceLeft outer.sourceRight outer.park true moved qBits priorBits earlier baseBits n
      Hq (canonicalBits_length n _) rfl rfl Z
  have F := winnerOuter_prefix live (.prior Fence) Extracted (3*n+3) E
  have J : ResultReissue.EulerSpareFrame n loaded := by
    simpa only [loaded,ResultReissue.EulerSpareFrame,select_issue,t] using spare
  have Y : (selectRoles loaded.roles loaded.tapes).t0.rest = priorBits := by
    simp only [loaded,select_issue]
  obtain ⟨g,time,final,lane,bits,timeCap,T,Return,Read,RL,RR⟩ :=
    firstEulerOrient_complete_from_extracted (C:=C) (k₀:=k₀) live outer loaded n w p a
      fit hp three big afit nz positive J rfl rfl Y P G counterTail counter
  have Tail : ChargedSegment (firstEulerOrientTick live) (.prior (.prior Extracted))
      (.orient final) [] (((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6)) :=
    ⟨_,Nat.add_le_add_right timeCap _,T⟩
  exact ⟨g,final,lane,bits,(W.join F).join Tail,Return,Read,RL,RR⟩

private def winnerFullCap (n w p : Nat) : Nat :=
  ((n+1)+(n+1))+
    (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
      (1+(EulerExponent.cost n+1))+
      (ResultReissue.powerBudget n (canonicalBits n (p/2)).reverse+(n+2)))

/-- The measured p≡3 winner pays one full Euler on the actual p/a
heads, with its reclaimed Mark lent and returned, then the original
width/extract/product/orientation. The arithmetic premise is the
semantic eligibility of this reached winner, not a supplied work
state, readback or arithmetic result. -/
private theorem mounted_saved_winner_orientation_with_discriminant (live : Lanes) (s : WinnerSnapshot k)
    (n w p a cap : Nat) [Fact p.Prime]
    (pHead : s.keep.prime.rest = canonicalBits n p)
    (guide : s.keep.guide = [.start])
    (aMSB : s.keep.aMSB = (ConductorTrialPrimeTape.candidate w a).reverse)
    (unused : s.keep.unused = FirstEulerReserve.boot.residue)
    (counterTail : List Cell) (counter : s.keep.counter.right = RawCandidateCounter.rowsAt w a counterTail)
    (pFit : p<2^n) (three : p%4=3) (aFit : a<2^w)
    (eligible : PrimeFieldFactorization.SharedCMWitness.eligible p a)
    (words : Fin 7 → EraseHead Bool)
    (bankIn : s.clean.bank = .wiping words ⟨.gather,s.frame.left,s.frame.here⟩)
    (wordCap : ∀ i, ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap)
    (rulerCap : eraseCost s.frame.left s.frame.here ≤ cap)
    (markCap : eraseCost s.markLeft s.markRight ≤ cap) :
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    let originalClock := (((2+cap)+1)+
      (winnerFullCap n w p+(n+1)+(3*n+3)+
        (((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6))))
    ∃ (final : EulerOrientState k) (lane : EulerOrientOutput) (ml mr : List EulerExponent.Mark),
      ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior s.verdict))
        (.orient (.orient final) ml mr) []
        originalClock ∧
      final.phase = .ready lane ∧ final.outer.held = s.held ∧
      final.outer.prime = s.keep.prime ∧ final.outer.park = s.park.trial ∧
      final.outer.guide = s.keep.guide ∧
      (eulerOrientReadout final lane).rest = canonicalBits n (eulerOrientValue (decide (a%4=3)) p x)
       ∧ ∃ rows : List Digit,
         final.outer.sourceLeft = [.start] ∧
         final.outer.sourceRight = rows.map Cell.raw ++ [.stop] ∧
         ChargedSegment (winnerResidueTick (C:=C) (k₀:=k₀) live)
           (.prior (.prior (.prior s.verdict)))
           (.erasing (winnerResidueKeep final lane ml mr) ⟨.ready,[],[]⟩) []
           ((originalClock+1)+(2*rows.length+5)) ∧
          ChargedSegment (winnerDTick (C:=C) (k₀:=k₀) live)
            (.prior (.prior (.prior (.prior s.verdict))))
            (.work ⟨.done (decide (a%4=3)),winnerResidueKeep final lane ml mr,winnerDAt w a⟩) []
            ((((originalClock+1)+(2*rows.length+5))+1)+(2*w+5)) ∧
          ChargedSegment (winnerFormTick (C:=C) (k₀:=k₀) live)
            (.prior (.prior (.prior (.prior (.prior s.verdict)))) ⟨.ready,[],[]⟩)
            (.work ⟨.ready,winnerResidueKeep final lane ml mr,winnerDAt w a,winnerFormAt w a⟩) []
            (((((originalClock+1)+(2*rows.length+5))+1)+(2*w+5))+(2*w+5)) ∧
          (winnerResidueKeep final lane ml mr).frame.left = [.start] ∧
          (winnerResidueKeep final lane ml mr).frame.here = [] := by
  intro y x originalClock
  obtain ⟨nz,positive⟩ := winnerPositive_from_eligible p a three eligible
  let prime : WordHead := ⟨s.keep.prime.past,canonicalBits n p⟩
  have Prime : s.keep.prime = prime := by
    change s.keep.prime = ⟨s.keep.prime.past,canonicalBits n p⟩
    rw [← pHead]
  let park := s.park.trial
  let inlet : SharedSiteEulerSeat.State :=
    .seek prime [.start] park (ConductorTrialPrimeTape.candidate w a).reverse
      FirstEulerReserve.boot.ports FirstEulerReserve.boot.residue
  have Clean := mounted_saved_winner_seek (C:=C) (k₀:=k₀) live s n p cap pHead pFit three words
    bankIn wordCap rulerCap markCap
  have L := winnerOrientation_lift_cleanup (C:=C) (k₀:=k₀) live _ _ _ Clean
  have A : ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior s.verdict))
      (.euler s.held (inlet,.parked fullMarkReady)) [] ((2+cap)+1) := by
    change ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior s.verdict))
      (.euler s.held (.seek s.keep.prime s.keep.guide park s.keep.aMSB
        FirstEulerReserve.boot.ports s.keep.unused,.parked fullMarkReady)) [] ((2+cap)+1) at L
    rw [Prime,guide,aMSB,unused] at L
    exact L
  obtain ⟨rows,frame,out,earlier,clock,_,clockCap,_,_,run,M,Q,Z,S,_,_,_⟩ :=
    mounted_first_euler_width_retreat_from_seek_with_result_and_spare (C:=C) (k₀:=k₀)
      live s.held park s.keep.prime.past n w p a pFit eligible.1 three aFit nz
  let baseBits := canonicalBits n y
  let base : WordHead := ⟨[],baseBits⟩
  let e := (canonicalBits n (p/2)).reverse
  let exp : WordHead := ⟨e.reverse++[],[]⟩
  let source : List Cell := rows.map .raw ++ [.stop]
  let seatAt := fun b f => eulerWidthSeatAt prime base exp [.start] [.start] source park b f
  have ok : decide ((p-a%p)^((p-1)/2)%p=1) = true := decide_eq_true positive
  have R : (execute SharedSiteEulerSeat.tick clock inlet).1 = seatAt true frame := by
    simpa only [inlet,seatAt,eulerWidthSeatAt,prime,base,exp,e,source,baseBits,y,ok] using
      congrArg Prod.fst run
  obtain ⟨ml,mr,B⟩ := winnerOrientation_to_done (C:=C) (k₀:=k₀) live s.held inlet
    (seatAt true frame) clock rfl rfl R rfl
  let outer : EulerRootOuter k := ⟨s.held,prime,[.start],park,base,exp,[.start],source⟩
  have hist : EulerExponent.OddPrefixFrame n p a [] frame := ⟨earlier,M,Q,Z⟩
  obtain ⟨_,final,lane,_,T,Return,Read,RL,RR⟩ :=
    winnerOrientation_from_populated (C:=C) (k₀:=k₀) live outer frame n w p a
      pFit eligible.1 three eligible.2.1 aFit nz positive hist S rfl rfl counterTail counter
  have Tail := winnerOrientation_lift_tail live _ _ ml mr _ T
  have Native := B.join Tail
  obtain ⟨ticks,H,Trace⟩ := A.join Native
  dsimp only [winnerOrientationTailCap] at H
  have Cap : clock ≤ winnerFullCap n w p := clockCap
  have Own : final.phase = .ready lane ∧ final.outer.held = s.held ∧
      final.outer.prime = s.keep.prime ∧ final.outer.park = s.park.trial ∧
      final.outer.guide = s.keep.guide := by
    unfold EulerOrientReturn at Return
    rw [Return]
    exact ⟨rfl,rfl,Prime.symm,rfl,guide.symm⟩
  have Source : final.outer.sourceLeft = [.start] ∧
      final.outer.sourceRight = rows.map Cell.raw ++ [.stop] := by
    unfold EulerOrientReturn at Return
    rw [Return]
    exact ⟨rfl,rfl⟩
  have J₀ : ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live)
      (.prior (.prior s.verdict)) (.orient (.orient final) ml mr) [] originalClock :=
    ⟨ticks,by dsimp only [originalClock]; omega,Trace⟩
  have J₁ := winnerResidue_after (C:=C) (k₀:=k₀) live
    (.prior (.prior s.verdict)) final lane ml mr Own.1 originalClock J₀
  have Cost : eraseCost final.outer.sourceLeft final.outer.sourceRight = 2*rows.length+5 := by
    rw [Source.1,Source.2]
    simp only [eraseCost,List.length_cons,List.length_nil,List.length_append,List.length_map]
    omega
  rw [Cost] at J₁
  have Counter : (winnerResidueKeep final lane ml mr).park.counter.right =
      RawCandidateCounter.rowsAt w a counterTail := by
    change final.outer.park.counter.right = _
    rw [Own.2.2.2.1]
    exact counter
  have Guide : (winnerResidueKeep final lane ml mr).guide=[.start] :=
    Own.2.2.2.2.trans guide
  have J₂ := winnerD_after (C:=C) (k₀:=k₀) live
    (.prior (.prior (.prior s.verdict))) (winnerResidueKeep final lane ml mr)
    w a counterTail Counter Guide aFit eligible.2.1 _ J₁
  have J₃ := winnerForm_after (C:=C) (k₀:=k₀) live _ _ w a _ aFit eligible.2.1 J₂
  exact ⟨final,lane,ml,mr,J₀,Own.1,Own.2.1,Own.2.2.1,Own.2.2.2.1,Own.2.2.2.2,
    Read,rows,Source.1,Source.2,J₁,J₂,J₃,RL,RR⟩

/-- The unchanged erase-only receipt is the same witness with the optional
D transition forgotten. -/
private theorem mounted_saved_winner_orientation_with_residue_release (live : Lanes) (s : WinnerSnapshot k)
    (n w p a cap : Nat) [Fact p.Prime]
    (pHead : s.keep.prime.rest = canonicalBits n p)
    (guide : s.keep.guide = [.start])
    (aMSB : s.keep.aMSB = (ConductorTrialPrimeTape.candidate w a).reverse)
    (unused : s.keep.unused = FirstEulerReserve.boot.residue)
    (counterTail : List Cell) (counter : s.keep.counter.right = RawCandidateCounter.rowsAt w a counterTail)
    (pFit : p<2^n) (three : p%4=3) (aFit : a<2^w)
    (eligible : PrimeFieldFactorization.SharedCMWitness.eligible p a)
    (words : Fin 7 → EraseHead Bool)
    (bankIn : s.clean.bank = .wiping words ⟨.gather,s.frame.left,s.frame.here⟩)
    (wordCap : ∀ i, ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap)
    (rulerCap : eraseCost s.frame.left s.frame.here ≤ cap)
    (markCap : eraseCost s.markLeft s.markRight ≤ cap) :
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    let originalClock := (((2+cap)+1)+
      (winnerFullCap n w p+(n+1)+(3*n+3)+
        (((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6))))
    ∃ (final : EulerOrientState k) (lane : EulerOrientOutput) (ml mr : List EulerExponent.Mark),
      ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior s.verdict))
        (.orient (.orient final) ml mr) []
        originalClock ∧
      final.phase = .ready lane ∧ final.outer.held = s.held ∧
      final.outer.prime = s.keep.prime ∧ final.outer.park = s.park.trial ∧
      final.outer.guide = s.keep.guide ∧
      (eulerOrientReadout final lane).rest = canonicalBits n (eulerOrientValue (decide (a%4=3)) p x)
       ∧ ∃ rows : List Digit,
         final.outer.sourceLeft = [.start] ∧
         final.outer.sourceRight = rows.map Cell.raw ++ [.stop] ∧
         ChargedSegment (winnerResidueTick (C:=C) (k₀:=k₀) live)
           (.prior (.prior (.prior s.verdict)))
           (.erasing (winnerResidueKeep final lane ml mr) ⟨.ready,[],[]⟩) []
           ((originalClock+1)+(2*rows.length+5)) := by
  intro y x originalClock
  obtain ⟨final,lane,ml,mr,run,phase,held,prime,park,guid,readout,rows,left,right,release,_⟩ :=
    mounted_saved_winner_orientation_with_discriminant (C:=C) (k₀:=k₀)
      live s n w p a cap pHead guide aMSB unused counterTail counter pFit three aFit
      eligible words bankIn wordCap rulerCap markCap
  exact ⟨final,lane,ml,mr,run,phase,held,prime,park,guid,readout,rows,left,right,release⟩

/-- The original same-winner receipt, projected from the same execution
and witness. The optional rail release is forgotten here. -/
private theorem mounted_saved_winner_orientation (live : Lanes) (s : WinnerSnapshot k)
    (n w p a cap : Nat) [Fact p.Prime]
    (pHead : s.keep.prime.rest = canonicalBits n p)
    (guide : s.keep.guide = [.start])
    (aMSB : s.keep.aMSB = (ConductorTrialPrimeTape.candidate w a).reverse)
    (unused : s.keep.unused = FirstEulerReserve.boot.residue)
    (counterTail : List Cell) (counter : s.keep.counter.right = RawCandidateCounter.rowsAt w a counterTail)
    (pFit : p<2^n) (three : p%4=3) (aFit : a<2^w)
    (eligible : PrimeFieldFactorization.SharedCMWitness.eligible p a)
    (words : Fin 7 → EraseHead Bool)
    (bankIn : s.clean.bank = .wiping words ⟨.gather,s.frame.left,s.frame.here⟩)
    (wordCap : ∀ i, ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap)
    (rulerCap : eraseCost s.frame.left s.frame.here ≤ cap)
    (markCap : eraseCost s.markLeft s.markRight ≤ cap) :
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    ∃ (final : EulerOrientState k) (lane : EulerOrientOutput) (ml mr : List EulerExponent.Mark),
      ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior s.verdict))
        (.orient (.orient final) ml mr) []
        (((2+cap)+1)+
          (winnerFullCap n w p+(n+1)+(3*n+3)+
            (((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6)))) ∧
      final.phase = .ready lane ∧ final.outer.held = s.held ∧
      final.outer.prime = s.keep.prime ∧ final.outer.park = s.park.trial ∧
      final.outer.guide = s.keep.guide ∧
      (eulerOrientReadout final lane).rest = canonicalBits n (eulerOrientValue (decide (a%4=3)) p x) := by
  intro y x
  obtain ⟨final,lane,ml,mr,run,phase,held,prime,park,guid,readout,_⟩ :=
    mounted_saved_winner_orientation_with_residue_release (C:=C) (k₀:=k₀)
      live s n w p a cap pHead guide aMSB unused counterTail counter pFit three aFit
      eligible words bankIn wordCap rulerCap markCap
  exact ⟨final,lane,ml,mr,run,phase,held,prime,park,guid,readout⟩

/-- From the literal `serial_shape_launch` return, retain the actual raw
width through the large gate, the original cache miss and the first retry.
No stride row, second author, or second query is taken. -/
theorem mounted_raw_large_first_retry
    {C k k₀ p : Nat} {V : Type*} [Fact p.Prime] (live : Lanes)
    (hp : 2 < p) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (large : PrimeFieldFactorization.PublicDispatcher.small C p pre.length = false)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (req : Request) (enc : V → List Bool) (width : Nat → Nat)
    (records : List (Nat × V)) (hw : ∀ v ∈ records, width v.1 = (enc v.2).length)
    (absent : p ∉ records.map Prod.fst)
    (mounted : req.cache =
      (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).cache)
    (dst : SharedSiteEndpoint.Blank) :
    let raw := (PublicHigherLeadingCapture.words pre lead).flatten
    let ps := canonicalBits (PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p+1) p
    let wire : WordHead := ⟨[],PublicSerialIngress.wire ps raw⟩
    let query := (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).query
    let missCost := (primeGateCost p +
      (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).2) + 1
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)),
      let ws := UnaryIndexTape.ready [] ys
      let old := measuredGate (C := C) wire r ⟨[],[]⟩ live (UnaryIndexTape.ready [] xs) ws z
      let held : FirstRetryHeld C k := ⟨old,req.park,query,req.cache⟩
      let w := SharedSiteEndpoint.span k₀ ys.length
      let stop := SharedSiteEndpoint.bound k₀ ys.length + 1
      let m := PublicNonmonicPowerIngress.mountedWidth p
      PublicHigherDerivativeRoute.Origin pre lead e r ∧
      (UnaryIndexTape.value ys = m ∧ m < 2^ys.length ∧ 2^ys.length ≤ 2*m) ∧
      ChargedSegment (firstRetryTick (C := C) (k₀ := k₀) live)
        (.prior (.prior
          (.running wire (PublicSerialIngress.shapeRawStart C p raw a b work live))
          ⟨[],[]⟩ (some req)) dst retryBlank retryBlank)
        (.active (.nextTrial held (retryPending w 5 stop dst.counterSuffix)
          (retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix))))
        (events.map Sum.inl)
        (((PublicHigherDerivativeRoute.routeBudget pre lead e C xs ys+1)+missCost) +
          ((1+(3*ys.length+k₀+8)+1)+sameOwnerFirstRetryCost w)) := by
  intro raw ps wire query missCost
  obtain ⟨e,r,events,xs,ys,z,origin,_,_,rawRun,_,_,short⟩ :=
    PublicHigherDerivativeRoute.raw_derivative_route_short C hC pre lead h hl a b work X Y B
  let d := UnaryIndexTape.ready [] xs
  let ws := UnaryIndexTape.ready [] ys
  let old := measuredGate (C := C) wire r ⟨[],[]⟩ live d ws z
  let largeRow : PublicHigherDerivativeRoute.State C k := .large (.regular r ⟨[],[]⟩) d ws z
  let startRow := PublicHigherDerivativeRoute.fromRaw C p raw a b work
  have reached : ChargedSegment PublicHigherDerivativeRoute.tick startRow largeRow events
      (PublicHigherDerivativeRoute.routeBudget pre lead e C xs ys+1) := by
    simpa only [large,PublicHigherDerivativeRoute.reached,Bool.false_eq_true,ite_false,Nat.add_zero,
      startRow,largeRow,d,ws] using rawRun
  let wrap (s : PublicSerialPrimeLookup.State C k) : FirstRetryState C k k₀ :=
    .prior s dst retryBlank retryBlank
  let lane (s : PublicHigherDerivativeRoute.State C k) : PublicSerialPrimeLookup.State C k :=
    .prior (.running wire (.prior (.prior (.prior (.prior s))) live)) ⟨[],[]⟩ (some req)
  let derivativeEvent (s : PublicHigherDerivativeRoute.State C k) :
      PublicHigherDerivativeRoute.State C k × List Event :=
    let next := PublicHigherDerivativeRoute.tick s
    (next.1,next.2.map Sum.inl)
  let derivativeStop : PublicHigherDerivativeRoute.State C k → Bool
    | .large _ _ _ _ | .small (.ready _ _) _ _ _ _ => true
    | _ => false
  have derivativeIdle (s : PublicHigherDerivativeRoute.State C k) (H : derivativeStop s = true) :
      derivativeEvent s = (s,[]) := by
    cases s with
    | prior _ => cases H
    | large _ _ _ _ => rfl
    | small s _ _ _ _ => cases s <;> first | rfl | cases H
  have derivativeGo (s : PublicHigherDerivativeRoute.State C k) (H : derivativeStop s = false) :
      firstRetryTick live (wrap (lane s)) =
        (wrap (lane (derivativeEvent s).1),(derivativeEvent s).2) := by
    cases s with
    | prior _ => rfl
    | large _ _ _ _ => cases H
    | small s _ _ _ _ => cases s <;> first | rfl | cases H
  have mapRun (j : Nat) (s : PublicHigherDerivativeRoute.State C k) :
      execute derivativeEvent j s =
        ((execute PublicHigherDerivativeRoute.tick j s).1,
          (execute PublicHigherDerivativeRoute.tick j s).2.map Sum.inl) := by
    induction j generalizing s with
    | zero => rfl
    | succ j ih => simp only [execute.eq_2,derivativeEvent,ih,List.map_append]
  obtain ⟨j,hj,J⟩ := reached
  have E : execute derivativeEvent j startRow = (largeRow,events.map Sum.inl) := by
    rw [mapRun,J]
  obtain ⟨i,hi,P⟩ := winnerLiftBefore derivativeEvent (firstRetryTick live)
    (fun s => wrap (lane s)) derivativeStop derivativeIdle derivativeGo j startRow largeRow _ E
  have Dprefix : ChargedSegment (firstRetryTick live) (wrap (lane startRow))
      (wrap (.prior old ⟨[],[]⟩ (some req))) (events.map Sum.inl)
      (PublicHigherDerivativeRoute.routeBudget pre lead e C xs ys+1) :=
    ⟨i,hi.trans hj,P⟩
  let coldStop : PublicSerialPrimeLookup.State C k → Bool
    | .lookup _ (.coldPrep _ _ _) => true
    | _ => false
  have coldIdle (s : PublicSerialPrimeLookup.State C k) (H : coldStop s = true) : tick live s = (s,[]) := by
    cases s with
    | prior | pulse => cases H
    | lookup old a => cases a <;> first | rfl | cases H
  have coldGo (s : PublicSerialPrimeLookup.State C k) (H : coldStop s = false) :
      firstRetryTick live (wrap s) = (wrap (tick live s).1,(tick live s).2) := by
    cases s with
    | prior | pulse => rfl
    | lookup old a => cases a <;> first | rfl | cases H
  have miss := mounted_prime_lookup_miss (C := C) hp live live wire r ⟨[],[]⟩ d ws z
    pre lead e origin req enc width records hw absent mounted
  have Q : ChargedSegment (firstRetryTick live) (wrap (.prior old ⟨[],[]⟩ (some req)))
      (wrap (.lookup old (.coldPrep req.park query req.cache))) [] missCost :=
    winnerLiftBefore (tick live) (firstRetryTick live) wrap coldStop coldIdle coldGo
      missCost _ _ [] miss
  have A := mounted_cold_first_retry (C := C) (k₀ := k₀) live wire r ⟨[],[]⟩ live d ys z
    req.park query req.cache dst
  refine ⟨e,r,events,xs,ys,z,origin,short,?_⟩
  simpa only [List.append_nil,wrap,lane,startRow,PublicSerialIngress.shapeRawStart,
    PublicHigherDerivativeStrideJoin.fromRaw] using (Dprefix.join Q).join A

/-- Prewrap the raw run in its existing Euler reserve and open the very
same first retry's prime-5 frame. The receiver is only the native seek
inlet: neither the Euler verdict nor a shared site has been selected. -/
theorem mounted_raw_large_first_prime_seat
    {C k k₀ p : Nat} {V : Type*} [Fact p.Prime] (live : Lanes)
    (hp : 2 < p) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (large : PrimeFieldFactorization.PublicDispatcher.small C p pre.length = false)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (req : Request) (enc : V → List Bool) (width : Nat → Nat)
    (records : List (Nat × V)) (hw : ∀ v ∈ records, width v.1 = (enc v.2).length)
    (absent : p ∉ records.map Prod.fst)
    (mounted : req.cache =
      (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).cache)
    (dst : SharedSiteEndpoint.Blank) :
    let raw := (PublicHigherLeadingCapture.words pre lead).flatten
    let ps := canonicalBits (PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p+1) p
    let wire : WordHead := ⟨[],PublicSerialIngress.wire ps raw⟩
    let query := (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).query
    let missCost := (primeGateCost p +
      (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).2) + 1
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)),
      let d := UnaryIndexTape.ready [] xs
      let ws := UnaryIndexTape.ready [] ys
      let old := measuredGate (C := C) wire r ⟨[],[]⟩ live d ws z
      let held : FirstRetryHeld C k := ⟨old,req.park,query,req.cache⟩
      let serial := hold wire r ⟨[],[]⟩ live d ws z
      let w := SharedSiteEndpoint.span k₀ ys.length
      let stop := SharedSiteEndpoint.bound k₀ ys.length + 1
      let m := PublicNonmonicPowerIngress.mountedWidth p
      let boot := FirstEulerReserve.boot
      let i := retryPending w 5 stop dst.counterSuffix
      let t := retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix)
      let next : FirstRetryState C k k₀ := .active (.nextTrial held i t)
      let opened : FirstEulerState C k k₀ := .retry (.resume held i t) boot
      let bits := canonicalBits w 5
      let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits.reverse,[]⟩]
      let park : SharedSiteEulerSeat.Park :=
        ⟨i,gate,RawCandidateLower.installed bits [] [],[.start],
          (encode w 0 0 5).map .raw ++ .stop :: dst.trialSuffix⟩
      let seek : FirstEulerState C k k₀ :=
        .seating ⟨serial,req.park,query,req.cache⟩
          (.seek r.frame.modulus r.frame.left park (ConductorTrialPrimeTape.candidate w 5).reverse
            boot.ports boot.residue)
      PublicHigherDerivativeRoute.Origin pre lead e r ∧
      (UnaryIndexTape.value ys = m ∧ m < 2^ys.length ∧ 2^ys.length ≤ 2*m) ∧
      ChargedSegment (firstEulerTick live)
        (.retry (.prior (.prior
          (.running wire (PublicSerialIngress.shapeRawStart C p raw a b work live))
          ⟨[],[]⟩ (some req)) dst retryBlank retryBlank) boot) (.retry next boot)
        (events.map Sum.inl)
        (((PublicHigherDerivativeRoute.routeBudget pre lead e C xs ys+1)+missCost) +
          ((1+(3*ys.length+k₀+8)+1)+sameOwnerFirstRetryCost w)) ∧
      requestFirstEuler (.retry next boot) = some opened ∧
      ChargedSegment (firstEulerTick live) opened seek []
        (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 5)+1) := by
  intro raw ps wire query missCost
  obtain ⟨e,r,events,xs,ys,z,origin,short,T⟩ :=
    mounted_raw_large_first_retry (C := C) (k₀ := k₀) live
      hp hC pre lead h hl large a b work X Y B req enc width records hw absent mounted dst
  let d := UnaryIndexTape.ready [] xs
  let ws := UnaryIndexTape.ready [] ys
  let old := measuredGate (C := C) wire r ⟨[],[]⟩ live d ws z
  let held : FirstRetryHeld C k := ⟨old,req.park,query,req.cache⟩
  let serial := hold wire r ⟨[],[]⟩ live d ws z
  let w := SharedSiteEndpoint.span k₀ ys.length
  let stop := SharedSiteEndpoint.bound k₀ ys.length + 1
  let boot := FirstEulerReserve.boot
  let i := retryPending w 5 stop dst.counterSuffix
  let t := retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix)
  let next : FirstRetryState C k k₀ := .active (.nextTrial held i t)
  let start : FirstRetryState C k k₀ :=
    .prior (.prior (.running wire (PublicSerialIngress.shapeRawStart C p raw a b work live))
      ⟨[],[]⟩ (some req)) dst retryBlank retryBlank
  obtain ⟨j,hj,J⟩ := T
  have E : execute (firstRetryTick live) j start = (next,events.map Sum.inl) := J
  have noPositive : firstEulerPositive (execute (firstRetryTick live) j start).1 = false :=
    (congrArg (fun res => firstEulerPositive res.1) E).trans
      (show firstEulerPositive next = false from rfl)
  have prefixRun := firstEuler_prefix_exact live boot start j noPositive
  have fit : 5 < 2^w := by
    exact lt_of_lt_of_le (by decide : 5 < (2 : Nat)^4)
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by
        change 4 ≤ k₀+2*ys.length+4
        omega))
  have valid : ConductorTrialPrimeTape.nondivisors 5 2 := by
    intro q hq hq'
    have V : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases V with rfl | rfl | rfl <;> decide
  have view : take held.old = some (serial,r.frame.modulus,r.frame.left) := rfl
  obtain ⟨request,seat⟩ := mounted_held_prime_seat (C := C) (k₀ := k₀) live boot held serial
    r.frame.modulus r.frame.left view w 5 stop dst.counterSuffix dst.trialSuffix fit (by decide) valid
  refine ⟨e,r,events,xs,ys,z,origin,short,⟨j,hj,?_⟩,request,seat⟩
  simpa only [E] using prefixRun

/-- Test the actual prime-5 seek once. Return its live verdict before
retreating; only its true branch inherits the existing orientation
suffix. This does not select a child conductor or build a field. -/
theorem mounted_raw_large_first_true_site
    {C k k₀ p : Nat} {V : Type*} [Fact p.Prime] (live : Lanes)
    (hp : 2 < p) (three : p%4=3) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (large : PrimeFieldFactorization.PublicDispatcher.small C p pre.length = false)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (req : Request) (enc : V → List Bool) (width : Nat → Nat)
    (records : List (Nat × V)) (hw : ∀ v ∈ records, width v.1 = (enc v.2).length)
    (absent : p ∉ records.map Prod.fst)
    (mounted : req.cache =
      (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).cache)
    (dst : SharedSiteEndpoint.Blank) :
    let raw := (PublicHigherLeadingCapture.words pre lead).flatten
    let ps := canonicalBits (PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p+1) p
    let wire : WordHead := ⟨[],PublicSerialIngress.wire ps raw⟩
    let query := (SearchTape.ready (FrontHitTape.keyBits p) [] (FrontHitTape.pack enc records)).query
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let missCost := (primeGateCost p +
      (PrimeFieldSetupLedger.lookup (SearchTape.cmpCost width) p records).2) + 1
    ∃ (e : List Bool) (r : Row) (events xs ys : List Bool)
      (z : WiredSchoolbookState k (Fin 6)),
      let d := UnaryIndexTape.ready [] xs
      let ws := UnaryIndexTape.ready [] ys
      let old := measuredGate (C := C) wire r ⟨[],[]⟩ live d ws z
      let held : FirstRetryHeld C k := ⟨old,req.park,query,req.cache⟩
      let serial := hold wire r ⟨[],[]⟩ live d ws z
      let w := SharedSiteEndpoint.span k₀ ys.length
      let stop := SharedSiteEndpoint.bound k₀ ys.length + 1
      let m := PublicNonmonicPowerIngress.mountedWidth p
      let boot := FirstEulerReserve.boot
      let i := retryPending w 5 stop dst.counterSuffix
      let t := retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix)
      let next : FirstRetryState C k k₀ := .active (.nextTrial held i t)
      let opened : FirstEulerState C k k₀ := .retry (.resume held i t) boot
      let bits := canonicalBits w 5
      let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits.reverse,[]⟩]
      let park : SharedSiteEulerSeat.Park :=
        ⟨i,gate,RawCandidateLower.installed bits [] [],[.start],
          (encode w 0 0 5).map .raw ++ .stop :: dst.trialSuffix⟩
      let keep : FirstEulerHeld k := ⟨serial,req.park,query,req.cache⟩
      let seek : FirstEulerState C k k₀ :=
        .seating keep
          (.seek r.frame.modulus r.frame.left park (ConductorTrialPrimeTape.candidate w 5).reverse
            boot.ports boot.residue)
      PublicHigherDerivativeRoute.Origin pre lead e r ∧
      (UnaryIndexTape.value ys = m ∧ m < 2^ys.length ∧ 2^ys.length ≤ 2*m) ∧
      ChargedSegment (firstEulerTick live)
        (.retry (.prior (.prior
          (.running wire (PublicSerialIngress.shapeRawStart C p raw a b work live))
          ⟨[],[]⟩ (some req)) dst retryBlank retryBlank) boot) (.retry next boot)
        (events.map Sum.inl)
        (((PublicHigherDerivativeRoute.routeBudget pre lead e C xs ys+1)+missCost) +
          ((1+(3*ys.length+k₀+8)+1)+sameOwnerFirstRetryCost w)) ∧
      requestFirstEuler (.retry next boot) = some opened ∧
      ChargedSegment (firstEulerTick live) opened seek []
        (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 5)+1) ∧
      ∃ (rows : List Digit) (frame : CycleFrame) (before : Nat),
        let y := p-5%p
        let ok := decide (y^((p-1)/2)%p=1)
        let base : WordHead := ⟨[],canonicalBits n y⟩
        let exp : WordHead := ⟨canonicalBits n (p/2)++[],[]⟩
        let cols := rows.map .raw ++ [.stop]
        let stopped := fun f => (.seating keep
          (eulerWidthSeatAt r.frame.modulus base exp r.frame.left [.start] cols park ok f) :
            FirstEulerState C k k₀)
        let atBit := FirstEulerWidthState.working (stopped frame)
        before ≤ winnerFullCap n w p ∧
        execute (firstEulerWidthTick live) before (.working seek) = (atBit,[]) ∧
        (ok = true →
          ∃ (fence : FirstEulerWidthState C k k₀) (inlet : FirstEulerState C k k₀)
            (time : Nat) (final : EulerOrientState k) (lane : EulerOrientOutput),
          let x := (y*(y^(p/4)%p))%p
          let u := min x (p-x)
          execute (firstEulerWidthTick live) (n+1) atBit = (fence,[]) ∧
          execute (firstEulerPrefixTick live) (3*n+3) (.prior fence) = (.ready inlet,[]) ∧
          time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
          execute (firstEulerOrientTick live) (time+(2*n+6)) (.prior (.prior (.ready inlet))) =
            (.orient final,[]) ∧
          final.phase = .ready lane ∧ final.outer.held = keep ∧
          final.outer.held.serial.modulusWidth = ws ∧
          final.outer.prime = r.frame.modulus ∧ final.outer.park = park ∧
          final.outer.guide = r.frame.left ∧
          (eulerOrientReadout final lane).rest = canonicalBits n u ∧
          PrimeFieldFactorization.SharedCMWitness.eligible p 5 ∧
          u<p ∧ (u : ZMod p)^2 = -((5 : Nat) : ZMod p) ∧ 2*(u : ZMod p) ≠ 0) := by
  intro raw ps wire query n missCost
  obtain ⟨e,r,events,xs,ys,z,origin,short,rawRun,opened,seat⟩ :=
    mounted_raw_large_first_prime_seat (C := C) (k₀ := k₀) live
      hp hC pre lead h hl large a b work X Y B req enc width records hw absent mounted dst
  let d := UnaryIndexTape.ready [] xs
  let ws := UnaryIndexTape.ready [] ys
  let w := SharedSiteEndpoint.span k₀ ys.length
  let keep : FirstEulerHeld k := ⟨hold wire r ⟨[],[]⟩ live d ws z,req.park,query,req.cache⟩
  let bits := canonicalBits w 5
  let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits.reverse,[]⟩]
  let park : SharedSiteEulerSeat.Park :=
    ⟨retryPending w 5 (SharedSiteEndpoint.bound k₀ ys.length+1) dst.counterSuffix,
      gate,RawCandidateLower.installed bits [] [],[.start],
      (encode w 0 0 5).map .raw ++ .stop :: dst.trialSuffix⟩
  have P : r.frame.modulus = ⟨[],canonicalBits n p⟩ :=
    (PublicHigherDerivativeRoute.origin_reads pre lead e r origin).1
  have G : r.frame.left=[.start] := by
    obtain ⟨layout,last,master,rfl,_,_,_⟩ := origin
    rfl
  have fit : p < 2^n := PublicNonmonicPowerIngress.mountedWidth_fits p
  have afit : 5 < 2^w := by
    exact lt_of_lt_of_le (by decide : 5 < (2 : Nat)^4)
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by
        change 4 ≤ k₀+2*ys.length+4
        omega))
  have nz : 5%p ≠ 0 := by
    intro N
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (Nat.dvd_iff_mod_eq_zero.mpr N) with H | H
    · omega
    · omega
  obtain ⟨rows,frame,_,earlier,clock,before,hc,hbefore,_,_,_,_,Z,S,Before,Tail,_⟩ :=
    mounted_first_euler_width_retreat_from_seek_with_result_and_spare (C := C) (k₀ := k₀)
      live keep park [] n w p 5 fit hp three afit nz
  rw [List.reverse_reverse] at Before Tail
  refine ⟨e,r,events,xs,ys,z,origin,short,rawRun,opened,seat,
    rows,frame,before,hbefore.trans hc,?_,?_⟩
  · simpa only [P,G,eulerWidthSeatAt] using Before
  intro accepted
  let prime : WordHead := ⟨[],canonicalBits n p⟩
  let y := p-5%p
  let ok := decide (y^((p-1)/2)%p=1)
  have yes : ok=true := accepted
  have positive : y^((p-1)/2)%p=1 := of_decide_eq_true yes
  let qBits := (encode n 0 0 p).map Digit.p
  let baseBits := canonicalBits n y
  let priorBits := canonicalBits n (y^(p/4)%p)
  let cols : List Cell := rows.map .raw ++ [.stop]
  let base : WordHead := ⟨[],baseBits⟩
  let exp : WordHead := ⟨canonicalBits n (p/2)++[],[]⟩
  let f : CycleFrame :=
    ⟨frame.roles,frame.tapes,⟨qBits.reverse,[]⟩,⟨priorBits.reverse++earlier,baseBits⟩,
      frame.left,frame.here⟩
  let t := selectRoles frame.roles frame.tapes
  let loaded : CycleFrame :=
    ⟨frame.roles,issuePhysical frame.roles ⟨⟨t.t0.past,priorBits⟩,t.t1,t.t2⟩,
      ⟨[],qBits⟩,⟨priorBits.reverse++earlier,baseBits⟩,frame.left,frame.here⟩
  let outer : EulerRootOuter k := ⟨keep,prime,[.start],park,base,exp,[.start],cols⟩
  let seatAt := fun g => eulerWidthSeatAt prime base exp [.start] [.start] cols park ok g
  let fence : FirstEulerWidthState C k k₀ := .fence (.seating keep (seatAt f))
  let inlet : FirstEulerState C k k₀ := .seating keep (seatAt loaded)
  have hq : qBits.length=n := by simp only [qBits,List.length_map,encode_length]
  have hb : priorBits.length=n := canonicalBits_length n _
  have extract : execute (firstEulerPrefixTick live) (3*n+3) (.prior fence)
      = (.ready inlet,[]) :=
    mounted_first_euler_prefix_at_fence live keep prime base exp [.start] [.start] cols park ok f
      qBits priorBits earlier baseBits n hq hb rfl rfl Z
  have spare : ResultReissue.EulerSpareFrame n loaded := by
    simpa only [loaded,ResultReissue.EulerSpareFrame,select_issue,t] using S
  have Yread : (selectRoles loaded.roles loaded.tapes).t0.rest = priorBits := by
    simp only [loaded,select_issue]
  have cells : outer.park.counter.right = RawCandidateCounter.rowsAt w 5 dst.counterSuffix := rfl
  obtain ⟨_,time,final,lane,_,clockCap,Orient,Ret,Read,_,_⟩ :=
    firstEulerOrient_complete_from_extracted (C := C) (k₀ := k₀) live outer loaded n w p 5
      fit hp three (by decide) afit nz positive spare rfl rfl Yread rfl rfl dst.counterSuffix cells
  have oriented : execute (firstEulerOrientTick live) (time+(2*n+6))
      (.prior (.prior (.ready inlet))) = (.orient final,[]) := by
    simpa only [inlet,seatAt,yes] using Orient
  have own : final.phase = .ready lane ∧ final.outer.held = keep ∧
      final.outer.held.serial.modulusWidth = ws ∧ final.outer.prime = r.frame.modulus ∧
      final.outer.park = park ∧ final.outer.guide = r.frame.left := by
    unfold EulerOrientReturn at Ret
    rw [Ret,P,G]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨phase,hKeep,hWidth,hPrime,hPark,hGuide⟩ := own
  refine ⟨fence,inlet,time,final,lane,?_,extract,clockCap,oriented,
    phase,hKeep,hWidth,hPrime,hPark,hGuide,Read,?_⟩
  · simpa only [P,G,fence,seatAt,eulerWidthSeatAt] using Tail
  let x := (y*(y^(p/4)%p))%p
  let u := min x (p-x)
  have pp : 0<p := by omega
  have hm := Nat.mod_lt 5 pp
  have hy : y<p := by dsimp [y]; omega
  have h5 : ((5 : Nat) : ZMod p) ≠ 0 := by
    intro H
    apply nz
    simpa only [Nat.zero_mod] using
      (ZMod.natCast_eq_natCast_iff' 5 0 p).mp (by simpa only [Nat.cast_zero] using H)
  have yCast : (y : ZMod p) = -((5 : Nat) : ZMod p) := by
    simp only [y,Nat.cast_sub (Nat.le_of_lt hm),ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  have sq : x^2%p=y := eulerRoot_word_square p y three hy positive
  have xSq : (x : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [ZMod.natCast_mod,Nat.cast_pow,yCast] using congrArg (fun q : Nat => (q : ZMod p)) sq
  have xp : x<p := Nat.mod_lt _ pp
  have negSq : ((p-x : Nat) : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [Nat.cast_sub xp.le,ZMod.natCast_self,zero_sub,pow_two,neg_mul_neg] using xSq
  have usq : (u : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    by_cases H : x≤p-x
    · simpa only [u,min_eq_left H] using xSq
    · simpa only [u,min_eq_right (by omega : p-x≤x)] using negSq
  have neTwo : (2 : ZMod p) ≠ 0 := by
    intro H
    have H' := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using H)
    rw [Nat.mod_eq_of_lt hp,Nat.zero_mod] at H'
    omega
  have neU : (u : ZMod p) ≠ 0 := by
    intro H
    rw [H,zero_pow (by decide : (2 : Nat) ≠ 0)] at usq
    exact h5 (neg_eq_zero.mp usq.symm)
  exact ⟨⟨hp,by decide,by decide,h5,
    (PrimeFieldFactorization.SharedCMWitness.character_iff_square p hp h5).2
      ⟨u,by simpa only [pow_two] using usq.symm⟩⟩,
    lt_of_le_of_lt (min_le_left _ _) xp,usq,mul_ne_zero neTwo neU⟩

end CorrectedSmallRefusal.SuccessorMarkLoan

/-- The measured miss that rejected literal composite `4`, opened its actual
successor `5`, and returned a positive oriented root on the same board.
The explicit old request selector is between two charged native segments;
the mathematical reference selectors are not run by this receipt. -/
theorem mounted_cold_five_first_orientation (live : Lanes) (wire : WordHead) (r : Row)
    (out : PackedHead) (owner : Lanes) (d : UnaryIndexTape.State) (bs ps : List Bool)
    (z : WiredSchoolbookState k (Fin 6)) (reply : PredicateStream.Stream)
    (q cache : SearchTape.Head) (dst : SharedSiteEndpoint.Blank)
    (n p : Nat) [Fact p.Prime] (hpFit : p<2^n) (hpBig : 2<p) (hp4 : p%4=3)
    (hNZ : 5%p≠0) (positive : (p-5%p)^((p-1)/2)%p=1)
    (hpHead : r.frame.modulus = ⟨ps,canonicalBits n p⟩) (hGuide : r.frame.left=[.start]) :
    let ws := UnaryIndexTape.ready [] bs
    let old := measuredGate (C := C) wire r out owner d ws z
    let B := SharedSiteEndpoint.bound k₀ bs.length
    let w := SharedSiteEndpoint.span k₀ bs.length
    let h : FirstRetryHeld C k := ⟨old,reply,q,cache⟩
    let cold : FirstRetryState C k k₀ :=
      .prior (.lookup old (.coldPrep reply q cache)) dst retryBlank retryBlank
    let i := retryPending w 5 (B+1) dst.counterSuffix
    let t := retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w dst.trialSuffix)
    let next : FirstRetryState C k k₀ := .active (.nextTrial h i t)
    let boot := FirstEulerReserve.boot
    let opened : FirstEulerState C k k₀ := .retry (.resume h i t) boot
    let held : FirstEulerHeld k := ⟨hold wire r out owner d ws z,reply,q,cache⟩
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let bits5 := canonicalBits w 5
    let gate : ConductorGateTape.State := .finished true [] [.lower ⟨.done true,bits5.reverse,[]⟩]
    let park : SharedSiteEulerSeat.Park :=
      ⟨i,gate,RawCandidateLower.installed bits5 [] [],[.start],
        (encode w 0 0 5).map .raw ++ .stop :: dst.trialSuffix⟩
    let seek : FirstEulerState C k k₀ :=
      .seating held (.seek prime [.start] park (ConductorTrialPrimeTape.candidate w 5).reverse
        boot.ports boot.residue)
    let y := p-5%p
    let x := (y*(y^(p/4)%p))%p
    let u := min x (p-x)
    ChargedSegment (firstEulerTick live) (.retry cold boot) (.retry next boot) []
      ((1+(3*bs.length+k₀+8)+1)+sameOwnerFirstRetryCost w) ∧
    requestFirstEuler (.retry next boot) = some opened ∧
    ChargedSegment (firstEulerTick live) opened seek []
      (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 5)+1) ∧
    ∃ (before time : Nat) (fence : FirstEulerWidthState C k k₀)
        (inlet : FirstEulerState C k k₀) (final : EulerOrientState k) (lane : EulerOrientOutput),
      execute (firstEulerWidthTick live) (before+(n+1)) (.working seek) = (fence,[]) ∧
      execute (firstEulerPrefixTick live) (3*n+3) (.prior fence) = (.ready inlet,[]) ∧
      time ≤ (2*n+3)+(ConductorFixedScalarTape.affineCost n+1) ∧
      execute (firstEulerOrientTick live) (time+(2*n+6)) (.prior (.prior (.ready inlet))) =
        (.orient final,[]) ∧
      final.phase = .ready lane ∧ final.outer.held = held ∧ final.outer.prime = prime ∧
      final.outer.park = park ∧ final.outer.guide = [.start] ∧
      (eulerOrientReadout final lane).rest = canonicalBits n u ∧
      (∀ j, 4 ≤ j → j < 5 → ¬ PrimeFieldFactorization.SharedCMWitness.eligible p j) ∧
      PrimeFieldFactorization.SharedCMWitness.search (fun j => decide (Nat.Prime j)) p B = some 5 ∧
      u<p ∧ (u : ZMod p)^2 = -((5 : Nat) : ZMod p) ∧
      2*(u : ZMod p) ≠ 0 ∧
      ∀ v < u, (v : ZMod p)^2 ≠ -((5 : Nat) : ZMod p) := by
  intro ws old B w h cold i t next boot opened held prime bits5 gate park seek y x u
  obtain ⟨cf,hcf,F⟩ := mounted_cold_first_retry (C:=C) (k₀:=k₀)
    live wire r out owner d bs z reply q cache dst
  have E : execute (firstRetryTick live) cf cold = (next,[]) := F
  have N : firstEulerPositive (execute (firstRetryTick live) cf cold).1 = false := by
    exact (congrArg (fun res => firstEulerPositive res.1) E).trans
      (show firstEulerPositive next = false from rfl)
  have J := firstEuler_prefix_exact live boot cold cf N
  refine ⟨⟨cf,hcf,?_⟩,?_⟩
  · simpa only [E] using J
  have bh : 8 ≤ B := by
    dsimp [B,SharedSiteEndpoint.bound]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3 ≤ k₀+2*bs.length+3)
  have bw : 5 < 2^w := by
    change 5 < 2^(k₀+2*bs.length+3+1)
    rw [Nat.pow_succ]
    change 5 < B*2
    omega
  have valid : ConductorTrialPrimeTape.nondivisors 5 2 := by
    intro j hj hj'
    have V : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases V with rfl | rfl | rfl <;> decide
  have view : take h.old = some (held.serial,prime,[.start]) := by
    change some (hold wire r out owner d ws z,r.frame.modulus,r.frame.left) =
      some (hold wire r out owner d ws z,prime,[.start])
    rw [hpHead,hGuide]
  obtain ⟨Request,Seat⟩ := mounted_held_prime_seat live boot h held.serial prime [.start] view
    w 5 (B+1) dst.counterSuffix dst.trialSuffix bw (by decide) valid
  refine ⟨Request,Seat,?_⟩
  obtain ⟨rows,frame,earlier,before,W,U,S⟩ :=
    mounted_first_euler_prefix_extract_from_width_with_spare (C:=C) (k₀:=k₀)
      live held park ps n w p 5 hpFit hpBig hp4 bw hNZ
  let baseBits := canonicalBits n y
  let priorBits := canonicalBits n (y^(p/4)%p)
  let qBits := (encode n 0 0 p).map Digit.p
  let e := (canonicalBits n (p/2)).reverse
  let s := selectRoles frame.roles frame.tapes
  let loaded : CycleFrame :=
    ⟨frame.roles,issuePhysical frame.roles ⟨⟨s.t0.past,priorBits⟩,s.t1,s.t2⟩,
      ⟨[],qBits⟩,⟨priorBits.reverse++earlier,baseBits⟩,frame.left,frame.here⟩
  let outer : EulerRootOuter k :=
    ⟨held,prime,[.start],park,⟨[],baseBits⟩,⟨e.reverse++[],[]⟩,[.start],rows.map .raw ++ [.stop]⟩
  have Y : (selectRoles loaded.roles loaded.tapes).t0.rest = priorBits := by
    simp only [loaded,select_issue]
  have ok : decide ((p-5%p)^((p-1)/2)%p=1) = true := decide_eq_true positive
  have A : outer.park.counter.right = RawCandidateCounter.rowsAt w 5 dst.counterSuffix := rfl
  obtain ⟨_,time,final,lane,_,T,V,Ret,R,_⟩ :=
    firstEulerOrient_complete_from_extracted (C:=C) (k₀:=k₀) live outer loaded n w p 5
      hpFit hpBig hp4 (by decide) bw hNZ positive S rfl rfl Y rfl rfl dst.counterSuffix A
  rw [ok] at W U
  refine ⟨before,time,_,_,final,lane,W,U,T,?_,?_⟩
  · exact V
  have Vread : (eulerOrientReadout final lane).rest = canonicalBits n u := R
  unfold EulerOrientReturn at Ret
  have Hfinal : final.phase = .ready lane ∧ final.outer.held = held ∧
      final.outer.prime = prime ∧ final.outer.park = park ∧ final.outer.guide = [.start] := by
    rw [Ret]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨Fphase,Fheld,Fprime,Fpark,Fguide⟩ := Hfinal
  refine ⟨Fphase,Fheld,Fprime,Fpark,Fguide,Vread,?_⟩
  have reject : ∀ j, 4 ≤ j → j < 5 → ¬ PrimeFieldFactorization.SharedCMWitness.eligible p j := by
    intro j l r H
    have eq : j=4 := by omega
    subst j
    exact (by decide : ¬Nat.Prime 4) H.2.2.1
  have pp : 0<p := by omega
  have hm : 5%p<p := Nat.mod_lt _ pp
  have h5 : ((5 : Nat) : ZMod p) ≠ 0 := by
    intro H
    apply hNZ
    simpa only [Nat.zero_mod] using
      (ZMod.natCast_eq_natCast_iff' 5 0 p).mp (by simpa only [Nat.cast_zero] using H)
  have hy : y<p := by dsimp [y]; omega
  have yCast : (y : ZMod p) = -((5 : Nat) : ZMod p) := by
    simp only [y,Nat.cast_sub (Nat.le_of_lt hm),ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  have sq : x^2%p=y := eulerRoot_word_square p y hp4 hy positive
  have xSq : (x : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [ZMod.natCast_mod,Nat.cast_pow,yCast] using congrArg (fun a : Nat => (a : ZMod p)) sq
  have elig : PrimeFieldFactorization.SharedCMWitness.eligible p 5 :=
    ⟨hpBig,by decide,by decide,h5,(PrimeFieldFactorization.SharedCMWitness.character_iff_square p hpBig h5).2
      ⟨(x : ZMod p),by simpa only [pow_two] using xSq.symm⟩⟩
  have probe (j : Nat) :
      (PrimeFieldFactorization.SharedCMWitness.probe (fun j => decide (Nat.Prime j)) p (PrimeFieldFactorization.SharedCMWitness.target p) j).1 =
        true ↔ PrimeFieldFactorization.SharedCMWitness.eligible p j :=
    PrimeFieldFactorization.SharedCMWitness.probe_correct _ p j (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)
  refine ⟨reject,?_,?_⟩
  · change (List.range' 4 (B-3)).find?
        (fun j => (PrimeFieldFactorization.SharedCMWitness.probe (fun j => decide (Nat.Prime j)) p
          (PrimeFieldFactorization.SharedCMWitness.target p) j).1) = some 5
    apply List.find?_range'_eq_some.mpr
    refine ⟨(probe 5).2 elig,(PrimeFieldFactorization.SharedCMWitness.mem_candidates B 5).2 ⟨by decide,by omega⟩,?_⟩
    intro j l r
    cases Cj : (PrimeFieldFactorization.SharedCMWitness.probe (fun j => decide (Nat.Prime j)) p
        (PrimeFieldFactorization.SharedCMWitness.target p) j).1 with
    | false => rfl
    | true => exact (reject j l r ((probe j).1 Cj)).elim
  have xp : x<p := Nat.mod_lt _ pp
  have xn : 0<x := by
    by_contra H
    have he : x=0 := by omega
    rw [he,Nat.cast_zero,zero_pow (by decide : (2 : Nat) ≠ 0)] at xSq
    exact h5 (neg_eq_zero.mp xSq.symm)
  have xr : p-x<p := by omega
  have nxCast : ((p-x : Nat) : ZMod p) = -(x : ZMod p) := by
    simp only [Nat.cast_sub xp.le,ZMod.natCast_self,zero_sub]
  have negSq : ((p-x : Nat) : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [nxCast,pow_two,neg_mul_neg] using xSq
  have ul : u≤x := min_le_left _ _
  have ur : u≤p-x := min_le_right _ _
  have up : u<p := lt_of_le_of_lt ul xp
  have usq : (u : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    by_cases H : x≤p-x
    · simpa only [u,min_eq_left H] using xSq
    · simpa only [u,min_eq_right (by omega : p-x≤x)] using negSq
  have nz2 : (2 : ZMod p) ≠ 0 := by
    intro H
    have he := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using H)
    rw [Nat.mod_eq_of_lt hpBig,Nat.zero_mod] at he
    omega
  refine ⟨up,usq,?_,?_⟩
  · intro H
    have nzU : (u : ZMod p) ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : (2 : Nat) ≠ 0)] at usq
      exact h5 (neg_eq_zero.mp usq.symm)
    exact nzU ((mul_eq_zero.mp H).resolve_left nz2)
  · intro v hv vSq
    have vp : v<p := lt_trans hv up
    have prod : ((v : ZMod p)-(x : ZMod p))*((v : ZMod p)+(x : ZMod p))=0 := by
      calc
        _ = (v : ZMod p)^2-(x : ZMod p)^2 := by ring
        _ = 0 := by rw [vSq,xSq,sub_self]
    have refl {j : Nat} (jp : j<p) (E : (v : ZMod p) = (j : ZMod p)) : v=j := by
      simpa only [Nat.mod_eq_of_lt vp,Nat.mod_eq_of_lt jp] using
        (ZMod.natCast_eq_natCast_iff' v j p).mp E
    rcases mul_eq_zero.mp prod with L | R'
    · have eq := refl xp (sub_eq_zero.mp L)
      omega
    · have eq := refl xr ((eq_neg_of_add_eq_zero_left R').trans nxCast.symm)
      omega

namespace CorrectedSmallRefusal.SuccessorMarkLoan

private abbrev markedDecision (p a : Nat) (pTag aTag : Bool) : Bool :=
  SharedSiteEulerSeat.SmallReciprocityEuler.corrected (pTag || aTag)
    (decide ((a-p%a)^((a-1)/2)%a=1))

/-- The arithmetic interpretation of the one observed small verdict on
the supported congruence branch. This is a proof input to the receiver,
not a callback or test executed by the tape controller. -/
abbrev P3WinnerMeaning : Prop :=
  ∀ (p a : Nat) (aTag : Bool),
    Nat.Prime p → Nat.Prime a → 2<p → 3<a → p%4=3 → p%a≠0 →
    SharedSiteEulerSeat.SmallReciprocityEuler.corrected (true || aTag)
      (decide ((a-p%a)^((a-1)/2)%a=1)) = true →
    PrimeFieldFactorization.SharedCMWitness.eligible p a

private def markedWinnerDone : LoanState C k k₀ → Bool
  | .issued _ (.ready _ true _ _ _ _ _ _ _) => true
  | _ => false

private theorem winnerOrientation_lift_marked (live : Lanes) (s z : LoanState C k k₀)
    (cap : Nat) (T : ChargedSegment (loanStep live) s z [] cap) :
    ChargedSegment (winnerOrientationTick live) (.prior (.prior s)) (.prior (.prior z)) [] cap := by
  obtain ⟨n,nb,E⟩ := T
  let wrap (q : LoanState C k k₀) : WinnerOrientation C k k₀ := .prior (.prior q)
  have idle (q : LoanState C k k₀) (H : markedWinnerDone q = true) :
      loanStep live q = (q,[]) := by
    cases q with
    | following | waiting => cases H
    | issued outer native =>
      cases native with
      | ready => rfl
      | inlet | high | native | zero | bad => cases H
  have go (q : LoanState C k k₀) (H : markedWinnerDone q = false) :
      winnerOrientationTick live (wrap q) = (wrap (loanStep live q).1,(loanStep live q).2) := by
    cases q with
    | following | waiting => rfl
    | issued outer native =>
      cases native with
      | ready p ok ml mr f base exp l r =>
        cases ok <;> first | rfl | cases H
      | inlet | high | native | zero | bad => rfl
  obtain ⟨j,jb,J⟩ :=
    winnerLiftBefore (loanStep live) (winnerOrientationTick live) wrap markedWinnerDone idle go n s z [] E
  exact ⟨j,jb.trans nb,J⟩

/-- Continue the exact current marked winner on the same controller.
The prefixRun is the already charged marked-verdict receipt; its literal
Boolean, not a second candidate test, is the input to the proof-only
meaning. No earlier rejection or firstness is asserted. -/
theorem mounted_marked_winner_orientation_using (meaning : P3WinnerMeaning)
    {C k k₀ : Nat} (live : Lanes) (start : LoanState C k k₀) (s : WinnerSnapshot k)
    (n w p a prefixCap cap : Nat) [Fact p.Prime]
    (b c aTag : Bool) (bits : List Bool)
    (pCells : s.keep.prime.rest = b::c::bits)
    (pHead : s.keep.prime.rest = canonicalBits n p)
    (pFit : p<2^n) (hp : 2<p) (three : p%4=3)
    (aFit : a<2^w) (ha : 3<a) (admitted : ConductorTrialPrimeTape.nondivisors a 2)
    (nz : p%a≠0)
    (prefixRun : ChargedSegment (loanStep (C:=C) (k₀:=k₀) live) start
      (.issued s.held (.ready s.keep (markedDecision p a c aTag)
        s.markLeft s.markRight s.frame s.base s.exponent s.sourceLeft s.sourceRight)) [] prefixCap)
    (observed : markedDecision p a c aTag = true)
    (guide : s.keep.guide = [.start])
    (aMSB : s.keep.aMSB = (ConductorTrialPrimeTape.candidate w a).reverse)
    (unused : s.keep.unused = FirstEulerReserve.boot.residue)
    (counterTail : List Cell) (counter : s.keep.counter.right = RawCandidateCounter.rowsAt w a counterTail)
    (words : Fin 7 → EraseHead Bool)
    (bankIn : s.clean.bank = .wiping words ⟨.gather,s.frame.left,s.frame.here⟩)
    (wordCap : ∀ i, ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap)
    (rulerCap : eraseCost s.frame.left s.frame.here ≤ cap)
    (markCap : eraseCost s.markLeft s.markRight ≤ cap) :
    let y := p-a%p
    let x := (y*(y^(p/4)%p))%p
    PrimeFieldFactorization.SharedCMWitness.eligible p a ∧
    ∃ (final : EulerOrientState k) (lane : EulerOrientOutput) (ml mr : List EulerExponent.Mark),
      ChargedSegment (winnerOrientationTick (C:=C) (k₀:=k₀) live) (.prior (.prior start))
        (.orient (.orient final) ml mr) []
        (prefixCap+(((2+cap)+1)+
          (winnerFullCap n w p+(n+1)+(3*n+3)+
            (((2*n+3)+(ConductorFixedScalarTape.affineCost n+1))+(2*n+6))))) ∧
      final.phase = .ready lane ∧ final.outer.held = s.held ∧
      final.outer.prime = s.keep.prime ∧ final.outer.park = s.park.trial ∧
      final.outer.guide = s.keep.guide ∧
      (eulerOrientReadout final lane).rest = canonicalBits n (eulerOrientValue (decide (a%4=3)) p x) := by
  intro y x
  obtain ⟨tail,tag⟩ := winnerPrime_low_tags n p pFit three
  have E : b::c::bits = true::true::tail := pCells.symm.trans (pHead.trans tag)
  have high : c = true := (List.cons.inj (List.cons.inj E).2).1
  have ap : Nat.Prime a := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega,?_⟩
    intro m lo hi dvd
    exact admitted m lo hi (Nat.dvd_iff_mod_eq_zero.mp dvd)
  have accepted : markedDecision p a true aTag = true := by
    simpa only [high] using observed
  have eligible := meaning p a aTag (Fact.out : Nat.Prime p) ap hp ha three nz accepted
  have A : ChargedSegment (loanStep (C:=C) (k₀:=k₀) live) start s.verdict [] prefixCap := by
    rw [observed] at prefixRun
    exact prefixRun
  have B := winnerOrientation_lift_marked (C:=C) (k₀:=k₀) live start s.verdict prefixCap A
  obtain ⟨final,lane,ml,mr,F,Own⟩ :=
    mounted_saved_winner_orientation (C:=C) (k₀:=k₀) live s n w p a cap pHead guide aMSB unused
      counterTail counter pFit three aFit eligible words bankIn wordCap rulerCap markCap
  exact ⟨eligible,final,lane,ml,mr,B.join F,Own⟩

end CorrectedSmallRefusal.SuccessorMarkLoan

/-- The scan owns only its separately reserved endpoint workspace.
The old CM reservation and the unused physical four rows stay parked. -/
private structure BinaryNonsquareHold (C k : Nat) where
  held : FirstRetryHeld C k
  site : SharedSiteEndpoint.Blank
  four : RawCandidateTrial.DivisorPorts

private inductive BinaryNonsquareAdmission (C k k₀ : Nat) where
  | prior (s : State C k) (site binary : SharedSiteEndpoint.Blank)
  | author (site : SharedSiteEndpoint.Blank) (s : ColdEndpoint C k k₀)
  | writing (held : BinaryNonsquareHold C k) (s : RawCandidateCounter.State)
  | issued (held : BinaryNonsquareHold C k) (counter : RawCandidateCounter.Inc)
      (frame : List RawCandidateCounter.Token)

private def binaryNonsquareAuthorAt (site : SharedSiteEndpoint.Blank) (s : ColdEndpoint C k k₀) :
    BinaryNonsquareAdmission C k k₀ :=
  match s.work with
  | .ready (.write l r endpoint out) two =>
    .writing ⟨s.retryHeld,site,⟨l,r⟩⟩ (.write two.left two.right endpoint out)
  | _ => .author site s

private def binaryNonsquareFrameAt (held : BinaryNonsquareHold C k) (s : RawCandidateCounter.State) :
    BinaryNonsquareAdmission C k k₀ :=
  match s with
  | .increment i frame => .issued held i frame
  | _ => .writing held s

/-- Use the old endpoint author on the measured cold width. Its
separately written two rows become the binary counter on the actual
ready row; transfer the immutable endpoint rather than copying it.
The existing writer stops before increment or any residue test. -/
private def binaryNonsquareAdmissionTick :
    BinaryNonsquareAdmission C k k₀ → BinaryNonsquareAdmission C k k₀ × List Bool
  | .prior s site binary =>
    match beginColdEndpoint s binary with
    | some a => (.author site a,[])
    | none => (.prior s site binary,[])
  | .author site s =>
    let z := coldEndpointTick s
    (binaryNonsquareAuthorAt site z.1,z.2)
  | .writing held s =>
    (binaryNonsquareFrameAt held (RawCandidateCounter.tick s).1,[])
  | s@(.issued _ _ _) => (s,[])

private def binaryNonsquareEndpointDone (s : SharedSiteEndpoint.State k₀) : Bool :=
  match s.job with
  | .ready _ _ => true
  | _ => false

/-- First literal binary candidate frame on the same cold measured
prime, before any probe, test, or increment. This uses a distinct
binary reservation, and the original site reservation remains virgin.
In particular it does not depend on a previously rejected candidate
or on the congruence branch the later site will use. -/
private theorem mounted_binary_nonsquare_first_frame (wire : WordHead) (r : Row)
    (out : PackedHead) (owner : Lanes) (degree : UnaryIndexTape.State) (bits : List Bool)
    (z : WiredSchoolbookState k (Fin 6)) (park : PredicateStream.Stream)
    (q cache : SearchTape.Head) (site binary : SharedSiteEndpoint.Blank) :
    let old := measuredGate (C:=C) wire r out owner degree (UnaryIndexTape.ready [] bits) z
    let width := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let held : BinaryNonsquareHold C k :=
      ⟨⟨old,park,q,cache⟩,site,⟨[.start],RawCandidateCounter.rowsAt width 4 binary.counterSuffix⟩⟩
    let counter := ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate width stop)
      [.start] (RawCandidateCounter.rowsAt width 2 binary.trialSuffix)
    ChargedSegment (binaryNonsquareAdmissionTick (C:=C) (k₀:=k₀))
      (.prior (.lookup old (.coldPrep park q cache)) site binary)
      (.issued held counter (RawCandidateLower.frame (canonicalBits width 2)).reverse) []
      ((1+(3*bits.length+k₀+8))+(2*width+2)) := by
  intro old width stop held counter
  let w := UnaryIndexTape.ready [] bits
  let a : SharedSiteEndpoint.State k₀ := ⟨w,.boot binary⟩
  let b : SharedSiteEndpoint.State k₀ :=
    ⟨w,.ready (RawCandidateCounter.amount width 4 stop binary.counterSuffix [])
      (RawCandidateTrial.DivisorPorts.two width binary.trialSuffix)⟩
  let author (s : SharedSiteEndpoint.State k₀) : ColdEndpoint C k k₀ :=
    ⟨measuredGate wire r out owner degree s.width z,park,q,cache,s.job⟩
  let wrap (s : SharedSiteEndpoint.State k₀) : BinaryNonsquareAdmission C k k₀ :=
    binaryNonsquareAuthorAt site (author s)
  have idle (s : SharedSiteEndpoint.State k₀) (H : binaryNonsquareEndpointDone s = true) :
      (SharedSiteEndpoint.tick s).1 = s := by
    rcases s with ⟨ws,job⟩
    cases job <;> first | rfl | cases H
  have before (s : SharedSiteEndpoint.State k₀) (H : binaryNonsquareEndpointDone s = false) :
      wrap s = .author site (author s) := by
    rcases s with ⟨ws,job⟩
    cases job <;> first | rfl | cases H
  have go (s : SharedSiteEndpoint.State k₀) (H : binaryNonsquareEndpointDone s = false) :
      binaryNonsquareAdmissionTick (wrap s) = (wrap (SharedSiteEndpoint.tick s).1,[]) := by
    rw [before s H]
    change (let t := coldEndpointTick (author s)
      (binaryNonsquareAuthorAt site t.1,t.2)) = _
    rcases s with ⟨ws,job⟩
    simp only [author,cold_step_on_measured,wrap]; rfl
  have E : execute SharedSiteEndpoint.tick (3*bits.length+k₀+8) a = (b,[]) :=
    SharedSiteEndpoint.mounted_endpoint k₀ bits binary
  have A : ChargedSegment binaryNonsquareAdmissionTick
      (.prior (.lookup old (.coldPrep park q cache)) site binary) (wrap a) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have B : ChargedSegment binaryNonsquareAdmissionTick (wrap a) (wrap b) [] (3*bits.length+k₀+8) :=
    retry_before binaryNonsquareAdmissionTick SharedSiteEndpoint.tick binaryNonsquareEndpointDone
      wrap idle go a b _ (congrArg Prod.fst E)
  let embed (s : RawCandidateCounter.State) : BinaryNonsquareAdmission C k k₀ :=
    binaryNonsquareFrameAt held s
  have F := RawCandidateCounter.one_frame_lift binaryNonsquareAdmissionTick embed
    (by intro l r e o; rfl) (by intro l r e o; rfl) width 2 stop binary.trialSuffix []
  have Start : wrap b = embed (RawCandidateCounter.amount width 2 stop binary.trialSuffix []) := by
    rfl
  have Stop : embed (.increment counter (RawCandidateLower.frame (canonicalBits width 2)).reverse) =
      .issued held counter (RawCandidateLower.frame (canonicalBits width 2)).reverse := rfl
  have D : ChargedSegment binaryNonsquareAdmissionTick (wrap b)
      (.issued held counter (RawCandidateLower.frame (canonicalBits width 2)).reverse) [] (2*width+2) := by
    refine ⟨2*width+2,Nat.le_refl _,?_⟩
    rw [Start,← Stop]
    simpa only [List.append_nil,counter] using F
  exact (A.join B).join D

/-- While the original modulus is out on loan, the held row does not
contain a second prime head. The existing counter (including the
exclusive endpoint), candidate frame, and all other owners stay parked. -/
private structure BinaryTwoPark (k : Nat) where
  row : Held k
  guide : List Cell
  replyPark : PredicateStream.Stream
  query : SearchTape.Head
  cache : SearchTape.Head
  site : SharedSiteEndpoint.Blank
  four : RawCandidateTrial.DivisorPorts
  counter : RawCandidateCounter.Inc
  frame : List RawCandidateCounter.Token

private def BinaryTwoPark.restore (s : BinaryTwoPark k) (p : WordHead) :
    BinaryNonsquareAdmission C k k₀ :=
  .issued ⟨⟨originalGate s.row p s.guide,s.replyPark,s.query,s.cache⟩,s.site,s.four⟩
    s.counter s.frame

private abbrev BinaryTwoReclaim :=
  RawCandidateCounter.Inc × EraseHead RawCandidateCounter.Token

private def binaryTwoReclaimTick (s : BinaryTwoReclaim) : BinaryTwoReclaim × List Bool :=
  (⟨(ConductorTrialPrimeTape.Increment.tick s.1).1,(eraseHeadTick s.2).1⟩,[])

private def binaryTwoReclaimDone (s : BinaryTwoReclaim) : Bool :=
  match s.1.mode,s.2 with
  | .ready _,⟨.ready,[],[]⟩ => true
  | _,_ => false

private inductive BinaryTwoProbe (C k k₀ : Nat) where
  | start (s : BinaryNonsquareAdmission C k k₀)
  | middle (park : BinaryTwoPark k) (p : WordHead)
  | high (park : BinaryTwoPark k) (p : WordHead) (mid : Bool)
  | back (park : BinaryTwoPark k) (p : WordHead) (verdict : Bool)
  | ready (s : BinaryNonsquareAdmission C k k₀) (verdict : Bool)
  | badStart (s : BinaryNonsquareAdmission C k k₀)
  | badMoved (park : BinaryTwoPark k) (p : WordHead)
  | retry (held : BinaryNonsquareHold C k) (s : BinaryTwoReclaim)
  | nextWrite (held : BinaryNonsquareHold C k) (s : RawCandidateCounter.State)
  | nextFrame (s : BinaryNonsquareAdmission C k k₀)
  | nextStopped (held : BinaryNonsquareHold C k) (s : RawCandidateCounter.State)

private def binaryTwoNextAt (h : BinaryNonsquareHold C k) :
    RawCandidateCounter.State → BinaryTwoProbe C k k₀
  | .increment i frame => .nextFrame (.issued h i frame)
  | s@(.write _ _ _ _) => .nextWrite h s
  | s@(.counterBack _ _ _ _) => .nextWrite h s
  | s => .nextStopped h s

/-- On the reached candidate-2 frame, read p0/p1 with two right
moves, sample occupied p2 on the first left move, and take one last
left move. This first verdict opens no arithmetic or output lane. -/
private def binaryTwoProbeTick :
    BinaryTwoProbe C k k₀ → BinaryTwoProbe C k k₀ × List Bool
  | .start (old@(.issued h i frame)) =>
    match take h.held.old with
    | some (row,p,guide) =>
      match p.rest with
      | true::rs =>
        (.middle ⟨row,guide,h.held.replyPark,h.held.query,h.held.cache,h.site,h.four,i,frame⟩
          (p.advance true rs),[])
      | _ => (.badStart old,[])
    | none => (.badStart old,[])
  | .start old => (.badStart old,[])
  | .middle park p =>
    match p.rest with
    | b::bs => (.high park (p.advance b bs) b,[])
    | [] => (.badMoved park p,[])
  | .high park p mid =>
    match p.past,p.rest with
    | b::bp,c::_ => (.back park ⟨bp,b::p.rest⟩ (Bool.xor mid c),[])
    | _,_ => (.badMoved park p,[])
  | .back park p verdict =>
    match p.past with
    | b::bp => (.ready (park.restore ⟨bp,b::p.rest⟩) verdict,[])
    | [] => (.badMoved park p,[])
  | .ready (.issued h i frame) false =>
    (.retry h (binaryTwoReclaimTick ⟨i,⟨.gather,frame,[]⟩⟩).1,[])
  | .retry h s =>
    match binaryTwoReclaimDone s with
    | true => (binaryTwoNextAt h (RawCandidateCounter.after s.1 []),[])
    | false => (.retry h (binaryTwoReclaimTick s).1,[])
  | .nextWrite h s => (binaryTwoNextAt h (RawCandidateCounter.tick s).1,[])
  | s@(.nextFrame _) => (s,[])
  | s@(.nextStopped _ _) => (s,[])
  | s@(.ready _ _) => (s,[])
  | s@(.badStart _) => (s,[])
  | s@(.badMoved _ _) => (s,[])

private theorem binaryTwo_probe_exact (s : BinaryNonsquareHold C k)
    (counter : RawCandidateCounter.Inc) (frame : List RawCandidateCounter.Token)
    (row : Held k) (guide : List Cell) (past : List Bool) (b c : Bool) (tail : List Bool)
    (get : take s.held.old = some (row,⟨past,true::b::c::tail⟩,guide))
    (put : originalGate (C:=C) row ⟨past,true::b::c::tail⟩ guide = s.held.old) :
    execute (binaryTwoProbeTick (C:=C) (k₀:=k₀)) 4 (.start (.issued s counter frame)) =
      (.ready (.issued s counter frame) (Bool.xor b c),[]) := by
  rcases s with ⟨⟨old,reply,q,cache⟩,site,four⟩
  change take old = _ at get
  change originalGate row ⟨past,true::b::c::tail⟩ guide = old at put
  simp only [execute.eq_2,execute.eq_1,binaryTwoProbeTick,get,WordHead.advance,
    BinaryTwoPark.restore,put,List.nil_append]

def BinaryTwoMeaning : Prop :=
  ∀ p : Nat, p.Prime → 2<p →
    ((p%8=3 ∨ p%8=5) ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 2)

private theorem binaryTwo_low_meaning (p : Nat) (odd : p%2=1) :
    Bool.xor (low (p/2)) (low (p/2/2)) = decide (p%8=3 ∨ p%8=5) := by
  have E : (p%8=3 ∨ p%8=5) ↔
      ((p/2)%2=1 ∧ ¬ (p/2/2)%2=1) ∨ (¬ (p/2)%2=1 ∧ (p/2/2)%2=1) := by omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,E]
  by_cases b : (p/2)%2=1 <;> by_cases c : (p/2/2)%2=1 <;> simp [low,b,c]

/-- At the original prime-owning large miss, the existing paid author
and writer reach their literal first frame. The new leaf reads only
the original p and restores that same frame in exactly four silent
rows. The arithmetic meaning is proof-only, not a second query. -/
theorem mounted_binary_nonsquare_two_using (meaning : BinaryTwoMeaning)
    {C k k₀ p : Nat} [Fact p.Prime] (hp : 2<p)
    (wire : WordHead) (r : Row) (out : PackedHead) (owner : Lanes)
    (degree : UnaryIndexTape.State) (bits : List Bool) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q cache : SearchTape.Head) (site binary : SharedSiteEndpoint.Blank)
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (H : PublicHigherDerivativeRoute.Origin pre lead e r) :
    let old := measuredGate (C:=C) wire r out owner degree (UnaryIndexTape.ready [] bits) z
    let width := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let held : BinaryNonsquareHold C k :=
      ⟨⟨old,park,q,cache⟩,site,⟨[.start],RawCandidateCounter.rowsAt width 4 binary.counterSuffix⟩⟩
    let counter := ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate width stop)
      [.start] (RawCandidateCounter.rowsAt width 2 binary.trialSuffix)
    let inlet : BinaryNonsquareAdmission C k k₀ :=
      .issued held counter (RawCandidateLower.frame (canonicalBits width 2)).reverse
    ChargedSegment binaryNonsquareAdmissionTick
      (.prior (.lookup old (.coldPrep park q cache)) site binary) inlet []
      ((1+(3*bits.length+k₀+8))+(2*width+2)) ∧
    ∃ hit : Bool, execute binaryTwoProbeTick 4 (.start inlet) = (.ready inlet hit,[]) ∧
      (hit = true ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 2) := by
  intro old width stop held counter inlet
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let hrow := hold wire r out owner degree (UnaryIndexTape.ready [] bits) z
  have pp : p.Prime := Fact.out
  have odd : p%2=1 := pp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have size : 3≤n := by
    have W : 1 < Nat.clog 2 p :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2 : Nat))).mpr (by simpa only [pow_one] using hp)
    change 3 ≤ Nat.clog 2 p + 1
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le size
  have N : n=v+3 := by omega
  let tail := canonicalBits v (p/2/2/2)
  have word : canonicalBits n p = true::low (p/2)::low (p/2/2)::tail := by
    rw [N]
    change low p :: low (p/2) :: low (p/2/2) :: _ = _
    simp only [show low p = true from decide_eq_true odd, Nat.zero_div,canonicalBits,tail]
  have physical : r.frame.modulus = (⟨[],true::low (p/2)::low (p/2/2)::tail⟩ : WordHead) := by
    rw [(PublicHigherDerivativeRoute.origin_reads pre lead e r H).1]
    exact congrArg (WordHead.mk []) word
  have get : take (C:=C) old =
      some (hrow,⟨[],true::low (p/2)::low (p/2/2)::tail⟩,r.frame.left) := by
    change some (hrow,r.frame.modulus,r.frame.left) = _
    rw [physical]
  have put : originalGate (C:=C) hrow ⟨[],true::low (p/2)::low (p/2/2)::tail⟩ r.frame.left = old := by
    rw [← physical]
    exact restore_measuredGate wire r out owner degree (UnaryIndexTape.ready [] bits) z
  refine ⟨mounted_binary_nonsquare_first_frame (C:=C) (k₀:=k₀) wire r out owner degree bits z park q cache
    site binary,Bool.xor (low (p/2)) (low (p/2/2)),?_,?_⟩
  · exact binaryTwo_probe_exact (k₀:=k₀) held counter
      (RawCandidateLower.frame (canonicalBits width 2)).reverse hrow r.frame.left []
      (low (p/2)) (low (p/2/2)) tail get put
  · rw [binaryTwo_low_meaning p odd,decide_eq_true_eq]
    exact meaning p pp hp

private theorem binaryTwoReclaim_idle (s : BinaryTwoReclaim)
    (H : binaryTwoReclaimDone s = true) : (binaryTwoReclaimTick s).1 = s := by
  rcases s with ⟨⟨mode,qp,qr,l,r⟩,⟨phase,past,rest⟩⟩
  cases mode <;> cases phase <;> cases past <;> cases rest <;> first | rfl | cases H

private theorem binaryTwoReclaim_run (n : Nat) (s : BinaryTwoReclaim) :
    execute binaryTwoReclaimTick n s =
      (⟨(execute ConductorTrialPrimeTape.Increment.tick n s.1).1,
        (execute eraseHeadTick n s.2).1⟩,[]) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2]
    change execute binaryTwoReclaimTick n (binaryTwoReclaimTick s).1 = _
    rw [ih]
    cases s
    rfl

/-- Starting at the actual restored false reply for candidate 2,
reclaim its occupied raw frame while advancing the same live counter
against the same endpoint. The original writer emits the literal next
frame in the now-clear slot. No p read or test of 3 is included. -/
theorem mounted_binary_nonsquare_two_false_to_three {C k k₀ : Nat}
    (h : BinaryNonsquareHold C k) (bits : List Bool) (tail : List Cell) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let f₂ := RawCandidateLower.frame (canonicalBits w 2)
    let f₃ := RawCandidateLower.frame (canonicalBits w 3)
    let s : BinaryNonsquareAdmission C k k₀ := .issued h (retryPending w 2 stop tail) f₂.reverse
    let t : BinaryNonsquareAdmission C k k₀ := .issued h (retryPending w 3 stop tail) f₃.reverse
    ChargedSegment binaryTwoProbeTick (.ready s false) (.nextFrame t) []
      (((2*w+2)+1)+(2*w+2)) := by
  intro w stop f₂ f₃ s t
  let i₃ : RawCandidateCounter.Inc :=
    ⟨.ready false,[],(ConductorTrialPrimeTape.candidate w stop).reverse,[.start],
      RawCandidateCounter.rowsAt w 3 tail⟩
  let a : BinaryTwoReclaim := ⟨retryPending w 2 stop tail,⟨.gather,f₂.reverse,[]⟩⟩
  let b : BinaryTwoReclaim := ⟨i₃,⟨.ready,[],[]⟩⟩
  let wrap (q : BinaryTwoReclaim) : BinaryTwoProbe C k k₀ := .retry h q
  let writer (q : RawCandidateCounter.State) : BinaryTwoProbe C k k₀ := binaryTwoNextAt h q
  have W : 2≤w := by dsimp [w,SharedSiteEndpoint.span]; omega
  have B : 8 ≤ SharedSiteEndpoint.bound k₀ bits.length := by
    unfold SharedSiteEndpoint.bound
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3≤k₀+2*bits.length+3)
  have st : 3<stop := by dsimp [stop]; omega
  have fit : stop<2^w := by
    change SharedSiteEndpoint.bound k₀ bits.length+1 < 2^(k₀+2*bits.length+3+1)
    rw [Nat.pow_succ]
    change SharedSiteEndpoint.bound k₀ bits.length+1 < SharedSiteEndpoint.bound k₀ bits.length*2
    omega
  have v : represented Digit.p (encode w 0 0 2) = 2 :=
    (encode_read w 0 0 2 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by omega)).2.2
  have ne : 2+1≠stop := by omega
  have Count : execute ConductorTrialPrimeTape.Increment.tick (2*w+2) a.1 = (i₃,[]) := by
    change execute ConductorTrialPrimeTape.Increment.tick (2*w+2) (retryPending w 2 stop tail) = _
    simpa only [retryPending,i₃,ConductorTrialPrimeTape.Increment.cost,RawCandidateCounter.rowsAt,
      ne,decide_false] using
      ConductorTrialPrimeTape.Increment.run w stop 2 (encode w 0 0 2) tail
        (encode_length _ _ _ _) v fit (by omega)
  have Clear : execute eraseHeadTick (2*w+2) a.2 = (b.2,[]) := by
    change execute eraseHeadTick (2*w+2) ⟨.gather,f₂.reverse,[]⟩ = (⟨.ready,[],[]⟩,[])
    apply eraseHeadAtCap
    simp only [eraseCost,f₂,RawCandidateLower.frame,canonicalBits_length,List.length_reverse,
      List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega
  have P : execute binaryTwoReclaimTick (2*w+2) a = (b,[]) := by
    rw [binaryTwoReclaim_run,Count,Clear]
  have follow (q : BinaryTwoReclaim) (N : binaryTwoReclaimDone q = false) :
      binaryTwoProbeTick (wrap q) = (wrap (binaryTwoReclaimTick q).1,[]) := by
    simp only [wrap,binaryTwoProbeTick,N]
  have J := retry_before binaryTwoProbeTick binaryTwoReclaimTick binaryTwoReclaimDone
    wrap binaryTwoReclaim_idle follow a b _ (congrArg Prod.fst P)
  have enter : binaryTwoProbeTick (.ready s false) = binaryTwoProbeTick (wrap a) := rfl
  have A : ChargedSegment binaryTwoProbeTick (.ready s false) (wrap b) [] (2*w+2) := by
    obtain ⟨j,hj,E⟩ := J
    cases j with
    | zero =>
      have Q : wrap a = wrap b := congrArg Prod.fst E
      have no : (false : Bool) = true :=
        congrArg (fun u => match u with
          | .retry _ q => binaryTwoReclaimDone q
          | _ => false) Q
      cases no
    | succ j =>
      refine ⟨j+1,hj,?_⟩
      rw [execute.eq_2,enter]
      exact E
  have release : ChargedSegment binaryTwoProbeTick (wrap b)
      (writer (RawCandidateCounter.amount w 3 stop tail [])) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have writeFrame : ChargedSegment binaryTwoProbeTick (writer (RawCandidateCounter.amount w 3 stop tail []))
      (.nextFrame t) [] (2*w+2) := by
    refine ⟨2*w+2,Nat.le_refl _,?_⟩
    change execute binaryTwoProbeTick (2*w+2) (writer (RawCandidateCounter.amount w 3 stop tail [])) =
      (writer (.increment (retryPending w 3 stop tail) f₃.reverse),[])
    simpa only [retryPending,f₃,List.append_nil] using
      RawCandidateCounter.one_frame_lift binaryTwoProbeTick writer
        (by intros; rfl) (by intros; rfl) w 3 stop tail []
  exact (A.join release).join writeFrame

/-- These independent heads are reserved at the original serial start,
not by the first trial. The trial divisor is still the separate rail
written by the binary author, and is not part of this blank reserve. -/
private structure BinaryOddReserve where
  lower : EraseHead Bool
  opposed : EraseHead Bool
  euler : FirstEulerReserve
  mark : EraseHead EulerExponent.Mark

private def binaryOddBoot : BinaryOddReserve :=
  ⟨retryBlank,retryBlank,FirstEulerReserve.boot,⟨.ready,[],[]⟩⟩

private abbrev BinaryOddReset := ConductorUniformSignedIngress.Reset.ReseedState
private abbrev BinaryOddPair := RawCandidateCounter.State × BinaryOddReset

private def binaryOddPairTick (s : BinaryOddPair) : BinaryOddPair × List Bool :=
  (⟨(RawCandidateCounter.tick s.1).1,
    (ConductorUniformSignedIngress.Reset.reseedTwoTick s.2).1⟩,[])

private def binaryOddPairView (s : BinaryOddPair) :
    Option (RawCandidateCounter.Inc × List RawCandidateCounter.Token × RawCandidateTrial.DivisorPorts) :=
  match s with
  | (.ready i frame,.original ⟨.ready,l,r⟩) => some (i,frame,⟨l,r⟩)
  | _ => none

private inductive BinaryOddAdmission (C k k₀ : Nat) where
  | dispatch (s : State C k) (site binary : SharedSiteEndpoint.Blank) (u : BinaryOddReserve)
  | framing (s : BinaryNonsquareAdmission C k k₀) (u : BinaryOddReserve)
  | watch (s : BinaryTwoProbe C k k₀) (u : BinaryOddReserve)
  | preTrial (h : FirstRetryHeld C k) (site : SharedSiteEndpoint.Blank)
      (u : BinaryOddReserve) (s : BinaryOddPair)
  | admitted (site : SharedSiteEndpoint.Blank) (s : CorrectedSmallRefusal.SuccessorFeed C k k₀)

private def startBinaryOddAdmission (wire : List Bool) (a b : BaseBitPair)
    (w : PublicHigherCutoffOperands.Work k) (req : Option Request)
    (site binary : SharedSiteEndpoint.Blank) : BinaryOddAdmission C k k₀ :=
  .dispatch (start wire a b w req) site binary binaryOddBoot

/-- Only the measured cold gate opens the original binary author.
At the reached next frame, rewind its actual raw cursor while
reseedTwo restores the separate authored-four rails. The last row
is the old rewind-to-checking row, not another frame producer. -/
private def binaryOddAdmissionTick (live : Lanes) :
    BinaryOddAdmission C k k₀ → BinaryOddAdmission C k k₀ × List Event
  | .dispatch s site binary u =>
    match beginColdEndpoint s binary with
    | some a => (.framing (.author site a) u,[])
    | none =>
      let z := tick live s
      (.dispatch z.1 site binary u,z.2)
  | .framing s u =>
    match (binaryNonsquareAdmissionTick s).1 with
    | q@(.issued _ _ _) => (.watch (.start q) u,[])
    | q => (.framing q u,[])
  | .watch (.nextFrame (.issued h i frame)) u =>
    let q := (binaryOddPairTick ⟨.outputBack i frame [],
      ConductorUniformSignedIngress.Reset.startTwo h.four.left h.four.right⟩).1
    (.preTrial h.held h.site u q,[])
  | .watch s u => (.watch (binaryTwoProbeTick s).1 u,[])
  | s@(.preTrial h site u work) =>
    match binaryOddPairView work with
    | none => (.preTrial h site u (binaryOddPairTick work).1,[])
    | some (i,frame,d) =>
      match firstRetryWorkTick (C:=C) (k₀:=k₀)
          (.rewind h (.ready i frame) ⟨u.lower,u.opposed,d⟩ .first) with
      | q@(.checking _ _ _) => (.admitted site (.retry u.mark u.euler (.active q)),[])
      | _ => (s,[])
  | .admitted site s =>
    let z := CorrectedSmallRefusal.successorStep live s
    (.admitted site z.1,z.2)

private theorem binaryOddPair_run (n : Nat) (s : BinaryOddPair) :
    execute binaryOddPairTick n s =
      (⟨(execute RawCandidateCounter.tick n s.1).1,
        (execute ConductorUniformSignedIngress.Reset.reseedTwoTick n s.2).1⟩,[]) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2]
    change execute binaryOddPairTick n (binaryOddPairTick s).1 = _
    rw [ih]
    cases s
    rfl

private theorem binaryOddPair_idle (s : BinaryOddPair) (H : (binaryOddPairView s).isSome = true) :
    (binaryOddPairTick s).1 = s := by
  rcases s with ⟨q,d⟩
  cases q with
  | ready i frame =>
    cases d with
    | writing => cases H
    | original t =>
      rcases t with ⟨m,l,r⟩
      cases m <;> first | rfl | cases H
  | write | counterBack | increment | lastTag | outputBack | bad | badIncrement =>
    cases d <;> cases H

private def binaryOddFrameFence : BinaryTwoProbe C k k₀ → Bool
  | .nextFrame _ => true
  | _ => false

/-- The same restored false reply of 2 reaches its original next
frame, then enters the existing trial checking controller on the
simultaneously restored raw cursor and divisor. The auxiliary heads
in both start views are the still-unused serial startup reserve.
The local cap does not include a trial or any later verdict. -/
theorem mounted_binary_first_odd_admission {C k k₀ : Nat}
    (live : Lanes) (held : FirstRetryHeld C k) (site binary : SharedSiteEndpoint.Blank)
    (bits : List Bool) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let f₂ := RawCandidateLower.frame (canonicalBits w 2)
    let f₃ := RawCandidateLower.frame (canonicalBits w 3)
    let i := retryPending w 3 stop binary.trialSuffix
    let s : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix) f₂.reverse
    let frame : BinaryNonsquareAdmission C k k₀ := .issued h i f₃.reverse
    let d := RawCandidateTrial.DivisorPorts.two w binary.counterSuffix
    let trial := RawCandidateTrial.start ⟨[],f₃⟩ [] d
    let endState : BinaryOddAdmission C k k₀ := .admitted site
      (.retry binaryOddBoot.mark binaryOddBoot.euler (.active (.checking held i trial)))
    ChargedSegment (binaryOddAdmissionTick live) (.watch (.nextFrame frame) binaryOddBoot)
        endState [] ((2*w+2)+1) ∧
    ChargedSegment (binaryOddAdmissionTick live) (.watch (.ready s false) binaryOddBoot)
        endState [] ((((2*w+2)+1)+(2*w+2))+((2*w+2)+1)) := by
  intro w stop h f₂ f₃ i s frame d trial endState
  let step := binaryOddAdmissionTick (C:=C) (k:=k) (k₀:=k₀) live
  let a : BinaryOddPair := ⟨.outputBack i f₃.reverse [],
    ConductorUniformSignedIngress.Reset.startTwo h.four.left h.four.right⟩
  let b : BinaryOddPair := ⟨.ready i f₃,.original ⟨.ready,d.left,d.right⟩⟩
  let wrap (q : BinaryOddPair) : BinaryOddAdmission C k k₀ := .preTrial held site binaryOddBoot q
  have W : 2≤w := by dsimp [w,SharedSiteEndpoint.span]; omega
  have F : f₃.length=w+2 := by simp [f₃,RawCandidateLower.frame,canonicalBits_length]
  have rewind : execute RawCandidateCounter.tick (w+3) a.1 = (b.1,[]) := by
    simpa only [a,b,F,List.length_reverse,List.reverse_reverse,List.append_nil] using
      RawCandidateCounter.output_rewind i f₃.reverse []
  have readyIdle (n : Nat) : execute RawCandidateCounter.tick n b.1 = (b.1,[]) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have row : RawCandidateCounter.tick b.1 = (b.1,[]) := rfl
      simp only [execute.eq_2,row,ih,List.nil_append]
  have R : execute RawCandidateCounter.tick (2*w+2) a.1 = (b.1,[]) := by
    rw [show 2*w+2=(w+3)+(2*w+2-(w+3)) by omega,execute_add,rewind]
    simp only [readyIdle,List.nil_append]
  have D : execute ConductorUniformSignedIngress.Reset.reseedTwoTick (2*w+2) a.2 = (b.2,[]) :=
    ConductorUniformSignedIngress.Reset.reuseTwo w (encode w 0 0 4) binary.counterSuffix
      (encode_length _ _ _ _) W
  have P : execute binaryOddPairTick (2*w+2) a = (b,[]) := by
    rw [binaryOddPair_run,R,D]
  have follow (q : BinaryOddPair) (H : (binaryOddPairView q).isSome = false) :
      step (wrap q) = (wrap (binaryOddPairTick q).1,[]) := by
    cases E : binaryOddPairView q with
    | none => simp only [step,wrap,binaryOddAdmissionTick,E]
    | some p =>
      have bad : (true : Bool) = false := (congrArg Option.isSome E).symm.trans H
      cases bad
  have U := retry_before step binaryOddPairTick (fun q => (binaryOddPairView q).isSome)
    wrap binaryOddPair_idle follow a b _ (congrArg Prod.fst P)
  have enter : step (.watch (.nextFrame frame) binaryOddBoot) = step (wrap a) := rfl
  have A : ChargedSegment step (.watch (.nextFrame frame) binaryOddBoot) (wrap b) [] (2*w+2) := by
    obtain ⟨j,hj,E⟩ := U
    cases j with
    | zero =>
      have Q : wrap a = wrap b := congrArg Prod.fst E
      have impossible : (false : Bool) = true :=
        congrArg (fun z => match z with
          | .preTrial _ _ _ q => (binaryOddPairView q).isSome
          | _ => false) Q
      cases impossible
    | succ j =>
      refine ⟨j+1,hj,?_⟩
      rw [execute.eq_2,enter]
      exact E
  have B : ChargedSegment step (wrap b) endState [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have localRun := A.join B
  let probe (q : BinaryTwoProbe C k k₀) : BinaryOddAdmission C k k₀ := .watch q binaryOddBoot
  have idle (q : BinaryTwoProbe C k k₀) (H : binaryOddFrameFence q = true) :
      (binaryTwoProbeTick q).1 = q := by
    cases q <;> first | rfl | cases H
  have advance (q : BinaryTwoProbe C k k₀) (H : binaryOddFrameFence q = false) :
      step (probe q) = (probe (binaryTwoProbeTick q).1,[]) := by
    cases q <;> first | rfl | cases H
  obtain ⟨n,nb,E⟩ :=
    mounted_binary_nonsquare_two_false_to_three (k₀:=k₀) h bits binary.trialSuffix
  have old : (execute binaryTwoProbeTick n (.ready s false)).1 = .nextFrame frame :=
    congrArg Prod.fst E
  obtain ⟨j,jb,J⟩ := retry_before step binaryTwoProbeTick binaryOddFrameFence probe idle advance
    (.ready s false) (.nextFrame frame) n old
  have C' : ChargedSegment step (probe (.ready s false)) (probe (.nextFrame frame)) []
      (((2*w+2)+1)+(2*w+2)) := ⟨j,jb.trans nb,J⟩
  exact ⟨localRun,C'.join localRun⟩

private theorem binaryOdd_admitted_run {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (s : CorrectedSmallRefusal.SuccessorFeed C k k₀) (n : Nat) :
    execute (binaryOddAdmissionTick live) n (.admitted site s) =
      let z := execute (CorrectedSmallRefusal.successorStep live) n s
      (.admitted site z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,binaryOddAdmissionTick,ih]

/-- Consume the literal first odd checking state already returned by
the binary admission theorem. The general trial certifies 3 in
place, then the existing small feed borrows and restores the same p
while retaining the actual a-MSB and the untouched Euler reserve. -/
theorem mounted_binary_first_odd_residue {C k k₀ : Nat}
    (live : Lanes) (held : FirstRetryHeld C k) (site binary : SharedSiteEndpoint.Blank)
    (bits : List Bool) (owner : Held k) (ps : List Bool) (nu p : Nat) (pFit : p<2^nu)
    (view : take held.old = some (owner,⟨ps,canonicalBits nu p⟩,[.start])) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let aFrame := RawCandidateLower.frame (canonicalBits w 3)
    let i := retryPending w 3 stop binary.trialSuffix
    let rejected : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix)
        (RawCandidateLower.frame (canonicalBits w 2)).reverse
    let trial := RawCandidateTrial.start ⟨[],aFrame⟩ [] (RawCandidateTrial.DivisorPorts.two w binary.counterSuffix)
    let inlet : BinaryOddAdmission C k k₀ := .admitted site
      (.retry binaryOddBoot.mark binaryOddBoot.euler (.active (.checking held i trial)))
    let prime : WordHead := ⟨ps,canonicalBits nu p⟩
    let outer : FirstEulerHeld k := ⟨owner,held.replyPark,held.query,held.cache⟩
    let aPark : SharedSiteEulerSeat.Park :=
      ⟨i,.finished true [] [.lower ⟨.done true,(canonicalBits w 3).reverse,[]⟩],
        RawCandidateLower.installed (canonicalBits w 3) [] [],[.start],
        (encode w 0 0 3).map .raw++ .stop::binary.counterSuffix⟩
    let keep := SharedSiteEulerSeat.SmallReciprocityFeed.carried aPark
      (ConductorTrialPrimeTape.candidate w 3).reverse binaryOddBoot.euler.ports binaryOddBoot.euler.residue
    let cls := ConductorRemainderTape.classify (p%3)
    let body := (((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 3)+1)+
      (nu+ConductorRemainderTape.cost w nu)
    ∃ (rows : List Digit), rows.length=w ∧ represented Digit.p rows=3 ∧ represented Digit.x rows=p%3 ∧
      let out : BinaryOddAdmission C k k₀ := .admitted site
        (.feed binaryOddBoot.mark outer (.work keep
          ⟨prime,[.start],⟨.done cls,[],[.start],rows.map .raw++ .stop::binary.counterSuffix⟩⟩))
      ChargedSegment (binaryOddAdmissionTick live) inlet out [] body ∧
      ChargedSegment (binaryOddAdmissionTick live) (.watch (.ready rejected false) binaryOddBoot)
        out [] (((((2*w+2)+1)+(2*w+2))+((2*w+2)+1))+body) := by
  intro w stop h aFrame i rejected trial inlet prime outer aPark keep cls body
  have W : 3≤w := by dsimp [w,SharedSiteEndpoint.span]; omega
  have bound : 8≤(2:Nat)^w := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) W
  have fit : 3<2^w := by omega
  have valid : ConductorTrialPrimeTape.nondivisors 3 2 := by
    intro j lo hi
    have J : j=2 := by omega
    subst j
    decide
  let u := binaryOddBoot.euler
  let m := binaryOddBoot.mark
  let feedState (rows : List Digit) : CorrectedSmallRefusal.SuccessorFeed C k k₀ :=
    .feed m outer (.work keep
      ⟨prime,[.start],⟨.done cls,[],[.start],rows.map .raw++ .stop::binary.counterSuffix⟩⟩)
  let startTrial : CorrectedSmallRefusal.SuccessorFeed C k k₀ := .retry m u (.active (.checking held i trial))
  obtain ⟨_,_,_,_,_,B,_,Next⟩ :=
    CorrectedSmallRefusal.successor_observed_true_loaded_feed (k₀:=k₀) live m u held
      owner i ps nu w p 3 binary.counterSuffix view pFit fit (by decide)
  obtain ⟨rows,L,modulus,residue,joined⟩ := Next (B.mpr valid)
  have Run : ChargedSegment (CorrectedSmallRefusal.successorStep live) startTrial
      (feedState rows) [] body := joined
  obtain ⟨n,nb,E⟩ := Run
  have On : ChargedSegment (binaryOddAdmissionTick live) inlet (.admitted site (feedState rows)) [] body := by
    refine ⟨n,nb,?_⟩
    change execute (binaryOddAdmissionTick live) n (.admitted site startTrial) = _
    simp only [binaryOdd_admitted_run,E]
  have Prior := (mounted_binary_first_odd_admission (k₀:=k₀) live held site binary bits).2
  exact ⟨rows,L,modulus,residue,On,Prior.join On⟩

namespace CorrectedSmallRefusal.SuccessorMarkLoan

/-- An opt-in consumer of an actual saved small residue. The original
admitted controller remains unchanged; the site never joins the loan. -/
private inductive BinaryParityLoan (C k k₀ : Nat) where
  | prior (s : BinaryOddAdmission C k k₀)
  | running (site : SharedSiteEndpoint.Blank) (tag : Option Bool) (s : LoanState C k k₀)

private def binaryParityView :
    BinaryOddAdmission C k k₀ → Option (SharedSiteEndpoint.Blank × LoanState C k k₀)
  | .admitted site old@(.feed _ _ (.work _ w)) =>
    match w.small.mode,w.small.input with
    | .done _,[] => some (site,follow old)
    | _,_ => none
  | _ => none

/-- This is the symbol the old high row already reads at the current
p head. Retain it only on a successful entry to native initialization;
later rows cannot replace the saved tag. -/
private def binaryParityTag (tag : Option Bool) (old next : LoanState C k k₀) : Option Bool :=
  match tag with
  | some _ => tag
  | none =>
    match old,next with
    | .waiting _ _ (.high _ w),.waiting _ _ (.native _ _ _ _) => w.prime.rest.head?
    | _,_ => none

private def binaryParityTick (live : Lanes) :
    BinaryParityLoan C k k₀ → BinaryParityLoan C k k₀ × List Event
  | .prior s =>
    match binaryParityView s with
    | some (site,old) =>
      let z := loanStep live old
      (.running site none z.1,z.2)
    | none =>
      let z := binaryOddAdmissionTick live s
      (.prior z.1,z.2)
  | .running site tag s =>
    let z := loanStep live s
    (.running site (binaryParityTag tag s z.1) z.1,z.2)

private theorem binaryParity_old_idle (s : BinaryOddAdmission C k k₀) (live : Lanes)
    (H : (binaryParityView s).isSome = true) : binaryOddAdmissionTick live s = (s,[]) := by
  cases s with
  | admitted site old =>
    cases old with
    | feed m outer feed =>
      cases feed with
      | work h w =>
        rcases w with ⟨p,g,⟨mode,ins,l,r⟩⟩
        cases mode <;> cases ins <;> first | rfl | cases H
      | seeking => cases H
    | release | retry => cases H
  | dispatch | framing | watch | preTrial => cases H

private def binaryParityIssued : LoanState C k k₀ → Bool
  | .issued _ _ => true
  | _ => false

private theorem binaryParity_capture {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (m : EraseHead EulerExponent.Mark) (outer : FirstEulerHeld k)
    (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held) (cls : SharedSiteEulerSeat.SmallReciprocityFeed.Class)
    (past : List Bool) (b c : Bool) (bs : List Bool) (d e : Digit) (es : List Digit)
    (tail : List Cell) (noZero : cls ≠ .zero) :
    let s := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls ⟨past,b::c::bs⟩ [.start] (d::e::es) tail
    let feed : SuccessorFeed C k k₀ := .feed m outer (.work h s)
    let native := follow feed
    let mid := (execute (loanStep live) 2 native).1
    execute (binaryParityTick live) 2 (.prior (.admitted site feed)) = (.running site (some c) mid,[]) ∧
    execute (loanStep live) 2 native = (mid,[]) ∧
    binaryParityIssued native = false ∧ binaryParityIssued (loanStep live native).1 = false := by
  intro s feed native mid
  cases cls with
  | zero => exact (noZero rfl).elim
  | one | other => exact ⟨rfl,rfl,rfl,rfl⟩

private theorem binaryParity_latched_run (live : Lanes) (site : SharedSiteEndpoint.Blank)
    (b : Bool) (s : LoanState C k k₀) (n : Nat) :
    execute (binaryParityTick live) n (.running site (some b) s) =
      let z := execute (loanStep live) n s
      (.running site (some b) z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,binaryParityTick,binaryParityTag,ih]

private theorem binaryParity_lift_binary {C k k₀ : Nat} (live : Lanes)
    {inlet stop : BinaryOddAdmission C k k₀} {cap : Nat}
    (T : ChargedSegment (binaryOddAdmissionTick live) inlet stop [] cap) :
    ChargedSegment (binaryParityTick live) (.prior inlet) (.prior stop) [] cap := by
  let step := binaryParityTick (C:=C) (k:=k) (k₀:=k₀) live
  have lead (q : BinaryOddAdmission C k k₀) (H : (binaryParityView q).isSome = false) :
      step (.prior q) = (.prior (binaryOddAdmissionTick live q).1,(binaryOddAdmissionTick live q).2) := by
    cases E : binaryParityView q with
    | none => simp only [step,binaryParityTick,E]
    | some v =>
      have bad : (true : Bool) = false := (congrArg Option.isSome E).symm.trans H
      cases bad
  obtain ⟨n,nb,E⟩ := T
  obtain ⟨j,jb,J⟩ := winnerLiftBefore (binaryOddAdmissionTick live) step
    BinaryParityLoan.prior (fun q => (binaryParityView q).isSome)
    (fun q H => binaryParity_old_idle q live H) lead n inlet stop [] E
  exact ⟨j,jb.trans nb,J⟩

private theorem binaryParity_lift_issued {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (m : EraseHead EulerExponent.Mark) (outer : FirstEulerHeld k)
    (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held) (cls : SharedSiteEulerSeat.SmallReciprocityFeed.Class)
    (past : List Bool) (b c : Bool) (bs : List Bool) (d e : Digit) (es : List Digit)
    (tail : List Cell) (target : Native) (cap : Nat) (noZero : cls ≠ .zero)
    (T : ChargedSegment (loanStep (C:=C) (k₀:=k₀) live)
      (follow (.feed m outer (.work h
        (SharedSiteEulerSeat.SmallReciprocityEuler.saved cls ⟨past,b::c::bs⟩ [.start] (d::e::es) tail))))
      (.issued outer target) [] cap) :
    let s := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls ⟨past,b::c::bs⟩ [.start] (d::e::es) tail
    ChargedSegment (binaryParityTick (C:=C) (k₀:=k₀) live) (.prior (.admitted site (.feed m outer (.work h s))))
      (.running site (some c) (.issued outer target)) [] cap := by
  intro s
  let start : LoanState C k k₀ := follow (.feed m outer (.work h s))
  let mid := (execute (loanStep live) 2 start).1
  let step := binaryParityTick (C:=C) (k:=k) (k₀:=k₀) live
  obtain ⟨first,oldTwo,before,one⟩ :=
    binaryParity_capture (C:=C) (k₀:=k₀) live site m outer h cls past b c bs d e es tail noZero
  obtain ⟨q,qb,Q⟩ := T
  have Q' : execute (loanStep live) q start = (.issued outer target,[]) := Q
  have enough : 2≤q := by
    by_contra less
    have short : q=0 ∨ q=1 := by omega
    rcases short with rfl | rfl
    · have clash : binaryParityIssued start = true :=
        congrArg (fun z => binaryParityIssued z.1) Q'
      exact Bool.false_ne_true (before.symm.trans clash)
    · have clash : binaryParityIssued (loanStep live start).1 = true :=
        congrArg (fun z => binaryParityIssued z.1) Q'
      exact Bool.false_ne_true (one.symm.trans clash)
  have rest : execute (loanStep live) (q-2) mid = (.issued outer target,[]) := by
    rw [show q=2+(q-2) by omega,execute_add,oldTwo] at Q'
    simpa only [List.nil_append] using Q'
  refine ⟨2+(q-2),by omega,?_⟩
  have L := binaryParity_latched_run (C:=C) (k₀:=k₀) live site c mid (q-2)
  rw [rest] at L
  exact join_empty step first L

/-- Consume the actual saved-work result of the running binary path,
not a new residue input. This is the receipt shape of the existing
candidate-three feed theorem, with the old generic nonzero arm.
The tag is sampled in the original high row, and the same existing
initializer and Mark arm run to their literal boot. -/
theorem mounted_binary_live_residue_marked_prefix {C k k₀ : Nat}
    (live : Lanes) (inlet : BinaryOddAdmission C k k₀) (site : SharedSiteEndpoint.Blank)
    (m : EraseHead EulerExponent.Mark) (outer : FirstEulerHeld k)
    (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held) (role : TapeRoles)
    (w p a cap : Nat) (past : List Bool) (b c : Bool) (bs : List Bool) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (ports : h.ports = EulerInit.ports role pa py po pm seen bp ep [])
    (big : 2<a) (fit : a<2^w) (nz : p%a≠0)
    (receipt : ∃ rows : List Digit, rows.length=w ∧ represented Digit.p rows=a ∧
      represented Digit.x rows=p%a ∧
      let prime : WordHead := ⟨past,b::c::bs⟩
      let saved := SharedSiteEulerSeat.SmallReciprocityEuler.saved
        (ConductorRemainderTape.classify (p%a)) prime [.start] rows tail
      ChargedSegment (binaryOddAdmissionTick live) inlet (.admitted site (.feed m outer (.work h saved))) [] cap) :
    ∃ (d e : Digit) (es : List Digit),
      (d::e::es).length=w ∧ represented Digit.p (d::e::es)=a ∧
      represented Digit.x (d::e::es)=p%a ∧
      let prime : WordHead := ⟨past,b::c::bs⟩
      let parked := SharedSiteEulerSeat.SmallReciprocityEuler.parked h prime [.start]
      let f := cycleFrameAt role w 1 0 a pa py po pm seen []
      let base : WordHead := ⟨bp,canonicalBits w (a-p%a)⟩
      let exp : WordHead := ⟨ep,[]⟩
      let r := (d::e::es).map .raw++ .stop::tail
      ChargedSegment (binaryParityTick live) (.prior inlet)
        (.running site (some c) (.issued outer (armedBoot parked (c || e.p) m f base exp [.start] r))) []
        (cap+(((2+EulerInit.remountCost w)+1)+1)) := by
  obtain ⟨rows,W,M,R,T⟩ := receipt
  have two : 2≤w := by
    by_contra no
    have H : w=0 ∨ w=1 := by omega
    rcases H with rfl | rfl <;> norm_num at fit <;> omega
  obtain ⟨d,e,es,J⟩ : ∃ d e es, rows=d::e::es := by
    cases rows with
    | nil => simp at W; omega
    | cons d ds =>
      cases ds with
      | nil => simp at W; omega
      | cons e es => exact ⟨d,e,es,rfl⟩
  subst rows
  refine ⟨d,e,es,W,M,R,?_⟩
  dsimp only
  let prime : WordHead := ⟨past,b::c::bs⟩
  let cls := ConductorRemainderTape.classify (p%a)
  let s := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime [.start] (d::e::es) tail
  let stop : BinaryOddAdmission C k k₀ := .admitted site (.feed m outer (.work h s))
  let pkeep := SharedSiteEulerSeat.SmallReciprocityEuler.parked h prime [.start]
  let f := cycleFrameAt role w 1 0 a pa py po pm seen []
  let boot := armedBoot pkeep (c || e.p) m f ⟨bp,canonicalBits w (a-p%a)⟩ ⟨ep,[]⟩
    [.start] ((d::e::es).map .raw++ .stop::tail)
  have noZero : cls ≠ .zero := fun H => nz ((ConductorRemainderTape.classify_zero _).mp H)
  have oldPrefix : ChargedSegment (binaryOddAdmissionTick live) inlet stop [] cap := T
  have A := binaryParity_lift_binary live oldPrefix
  obtain ⟨old,_⟩ := mounted_saved_marked_boot (C:=C) (k₀:=k₀) live outer m h role cls
    w a (p%a) past b c bs [.start] d e es tail pa py po pm seen bp ep ports noZero W M R
    (by omega) fit (Nat.pos_of_ne_zero nz) (Nat.mod_lt _ (by omega))
  have B := binaryParity_lift_issued live site m outer h cls past b c bs d e es tail boot _ noZero old
  exact A.join B

/-- A real zero refusal is not a nonzero sign with a missing tag. -/
private inductive BinaryParityAnswer where
  | zero
  | nonzero (verdict : Bool)

private def binaryParityAnswer : BinaryParityLoan C k k₀ → Option BinaryParityAnswer
  | .running _ _ (.waiting _ _ (.zero _ _)) => some .zero
  | .running _ (some pTag) (.issued _ (.ready _ siteBit _ _ _ _ _ _ _)) =>
    some (.nonzero (if pTag then siteBit else !siteBit))
  | _ => none

/-- Only consume the two checked segments *after* the actual marked
boot: the original first marker write and its original suffix. The
preexisting parity latch is never resampled or replaced. -/
theorem mounted_binary_parity_after_boot {C k k₀ : Nat}
    (live : Lanes) (site : SharedSiteEndpoint.Blank) (outer : FirstEulerHeld k)
    (mark : EraseHead EulerExponent.Mark) (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held)
    (role : TapeRoles) (w p a : Nat) (past : List Bool) (b c : Bool) (bs : List Bool)
    (guide : List Cell) (d e : Digit) (es : List Digit) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (ports : h.ports = EulerInit.ports role pa py po pm seen bp ep [])
    (blank : mark = ⟨.ready,[],[]⟩)
    (W : (d::e::es).length = w) (M : represented Digit.p (d::e::es) = a)
    (R : represented Digit.x (d::e::es) = p%a)
    (fit : a<2^w) (big : 2<a) (odd : a%2=1) (nz : p%a≠0) :
    let keep := SharedSiteEulerSeat.SmallReciprocityEuler.parked h ⟨past,b::c::bs⟩ guide
    let flip := c || e.p
    let f := cycleFrameAt role w 1 0 a pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits w (a-p%a)⟩
    let exp : WordHead := ⟨ep,[]⟩
    let r := (d::e::es).map .raw++ .stop::tail
    let boot := armedBoot keep flip mark f base exp [.start] r
    let siteBit := SharedSiteEulerSeat.SmallReciprocityEuler.corrected flip
      (decide ((a-p%a)^((a-1)/2)%a=1))
    ∃ (before after : Nat) (ml mr : List EulerExponent.Mark) (g : CycleFrame),
      let ready : Native := .ready keep siteBit ml mr g base ⟨canonicalBits w (a/2)++ep,[]⟩ [.start] r
      let out : BinaryParityLoan C k k₀ := .running site (some c) (.issued outer ready)
      before+1+after ≤ SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w a ∧
      execute (binaryParityTick live) (1+after) (.running site (some c) (.issued outer boot)) = (out,[]) ∧
      binaryParityAnswer out = some (.nonzero (if c then siteBit else !siteBit)) := by
  intro keep flip f base exp r boot siteBit
  obtain ⟨before,after,ml,mr,g,B,_,first,last⟩ :=
    mounted_saved_marked_verdict (C:=C) (k₀:=k₀) live outer mark h role w p a past b c bs
      guide d e es tail pa py po pm seen bp ep ports blank W M R fit big odd nz
  let ready : Native := .ready keep siteBit ml mr g base ⟨canonicalBits w (a/2)++ep,[]⟩ [.start] r
  have E : execute (loanStep (C:=C) (k₀:=k₀) live) (1+after) (.issued outer boot) =
      (.issued outer ready,[]) :=
    join_empty (loanStep (C:=C) (k₀:=k₀) live) first last
  refine ⟨before,after,ml,mr,g,B,?_,rfl⟩
  have L := binaryParity_latched_run (C:=C) (k₀:=k₀) live site c (.issued outer boot) (1+after)
  rw [E] at L
  exact L

/-- Zero has never loaned its Euler words or Mark. Its saved small
rows are exactly the trial divisor being reclaimed. -/
private def binaryZeroRestore (outer : FirstEulerHeld k) (m : EraseHead EulerExponent.Mark)
    (h : SharedSiteEulerSeat.SmallReciprocityFeed.Held)
    (s : SharedSiteEulerSeat.SmallReciprocityFeed.Work) (lp : List Bool) : Work k :=
  ⟨outer,s.prime,s.guide,h.unused,
    .restoring ⟨⟨.gather,h.raw.past,[]⟩,⟨.gather,lp,[]⟩,⟨.gather,[],h.aMSB⟩,
      ConductorUniformSignedIngress.Reset.startTwo s.small.left s.small.right,h.counter⟩,
    .unused h.ports,m⟩

private def binaryRefusalIn : BinaryParityLoan C k k₀ → Option (SharedSiteEndpoint.Blank × Work k)
  | .running site (some P) (.issued outer (.ready h b ml mr f base exp l r)) =>
    if (if P then b else !b) then none else
    match h.gate,h.raw.rest with
    | .finished true [] [.lower ⟨.done true,lp,[]⟩],[] =>
      some (site,atFalse outer h lp ml mr f base exp l r)
    | _,_ => none
  | .running site _ (.waiting outer m (.zero h s)) =>
    match h.gate,h.raw.rest with
    | .finished true [] [.lower ⟨.done true,lp,[]⟩],[] =>
      some (site,binaryZeroRestore outer m h s lp)
    | _,_ => none
  | _ => none

private def binaryRefusalRelease :
    CorrectedSmallRefusal.State k → Option (SuccessorFeed C k k₀)
  | .cleaning w => successorRelease w
  | _ => none

private inductive BinaryRefusalNext (C k k₀ : Nat) where
  | terminal (s : BinaryParityLoan C k k₀)
  | reclaim (site : SharedSiteEndpoint.Blank) (s : CorrectedSmallRefusal.State k)
  | next (site : SharedSiteEndpoint.Blank) (s : SuccessorFeed C k k₀)

private def binaryRefusalFirstVisit : SuccessorFeed C k k₀ → SuccessorFeed C k k₀
  | .retry mark reserve (.active (.form h writer ports .next)) =>
    .retry mark reserve (.active (.form h writer ports .first))
  | port => port

private def binaryRefusalAdvance (site : SharedSiteEndpoint.Blank)
    (s : CorrectedSmallRefusal.State k) : BinaryRefusalNext C k k₀ × List Event :=
  match binaryRefusalRelease s with
  | some port => (.next site (binaryRefusalFirstVisit port),[])
  | none => (.reclaim site (CorrectedSmallRefusal.step s).1,[])

/-- Reuse the old simultaneous reclaim and its real release. The same
release row selects the existing checking path for the first new frame;
the successor's trial remains unopened. A non-refusal stays on the old path. -/
private def binaryRefusalTick (live : Lanes) :
    BinaryRefusalNext C k k₀ → BinaryRefusalNext C k k₀ × List Event
  | .terminal q =>
    match binaryRefusalIn q with
    | some (site,s) => binaryRefusalAdvance site (.cleaning s)
    | none =>
      let z := binaryParityTick live q
      (.terminal z.1,z.2)
  | .reclaim site s => binaryRefusalAdvance site s
  | .next site (.retry mark reserve (.active q)) =>
    (.next site (.retry mark reserve (.active (firstRetryWorkTick q))),[])
  | s@(.next _ _) => (s,[])

private theorem binaryRefusalRelease_idle {C k k₀ : Nat} (s : CorrectedSmallRefusal.State k)
    (H : (binaryRefusalRelease (C:=C) (k₀:=k₀) s).isSome = true) :
    (CorrectedSmallRefusal.step s).1 = s := by
  cases s with
  | native => cases H
  | cleaning w =>
    cases B : eulerBankReclaimed w.bank with
    | none => simp [binaryRefusalRelease,successorRelease,B] at H
    | some ports =>
      cases T : w.trial with
      | rejected | restoring => simp [binaryRefusalRelease,successorRelease,B,T] at H
      | next port =>
        cases M : w.mark with
        | mk phase left right =>
          cases phase <;> cases left <;> cases right <;>
            simp [binaryRefusalRelease,successorRelease,B,T,M] at H
          have trialIdle : (RawCandidateFirstComposite.tick w.trial).1 = w.trial := by
            rw [T]; rfl
          have markIdle : (eraseHeadTick w.mark).1 = w.mark := by
            rw [M]; rfl
          have bankIdle : (eulerBankReclaimTick w.bank).1 = w.bank := by
            cases Q : w.bank with
            | unused => rfl
            | wiping words ruler =>
              rw [Q] at B
              obtain ⟨W,R,_⟩ := winnerWiped words ruler ports B
              rw [W,R]; rfl
          change CorrectedSmallRefusal.State.cleaning (product w) = _
          simp only [product,trialIdle,markIdle,bankIdle]

private theorem binaryRefusal_to_release {C k k₀ : Nat} (live : Lanes)
    (inlet : BinaryParityLoan C k k₀) (site : SharedSiteEndpoint.Blank) (s : Work k)
    (cap : Nat) (port : SuccessorFeed C k k₀)
    (I : binaryRefusalIn inlet = some (site,s))
    (R : binaryRefusalRelease (.cleaning (cleanedAt cap s)) = some port) :
    ChargedSegment (binaryRefusalTick live) (.terminal inlet)
      (.next site (binaryRefusalFirstVisit port)) [] (cap+1) := by
  let step := binaryRefusalTick (C:=C) (k:=k) (k₀:=k₀) live
  let wrap (q : CorrectedSmallRefusal.State k) : BinaryRefusalNext C k k₀ := .reclaim site q
  have go (q : CorrectedSmallRefusal.State k)
      (H : (binaryRefusalRelease (C:=C) (k₀:=k₀) q).isSome = false) :
      step (wrap q) = (wrap (CorrectedSmallRefusal.step q).1,[]) := by
    cases Q : binaryRefusalRelease (C:=C) (k₀:=k₀) q with
    | none => simp only [step,wrap,binaryRefusalTick,binaryRefusalAdvance,Q]
    | some _ => simp [Q] at H
  obtain ⟨j,J,E⟩ := retry_before step CorrectedSmallRefusal.step
    (fun q => (binaryRefusalRelease (C:=C) (k₀:=k₀) q).isSome)
    wrap (binaryRefusalRelease_idle (C:=C) (k₀:=k₀)) go
    (.cleaning s) (.cleaning (cleanedAt cap s)) cap (congrArg Prod.fst (cleaning_run s cap))
  have final : execute step 1 (wrap (.cleaning (cleanedAt cap s))) =
      (.next site (binaryRefusalFirstVisit port),[]) := by
    simp only [execute.eq_2,execute.eq_1,step,wrap,binaryRefusalTick,binaryRefusalAdvance,R,List.nil_append]
  have first : step (.terminal inlet) = step (wrap (.cleaning s)) := by
    simp only [step,wrap,binaryRefusalTick,I]
  refine ⟨j+1,Nat.succ_le_succ J,?_⟩
  change execute step (j+1) (.terminal inlet) = _
  rw [execute.eq_2,first]
  simpa only [execute.eq_2] using join_empty step E final

private def binaryRefusalScratch (s : Work k) : Prop :=
  (match s.bank with
    | .unused ports => ports = FirstEulerReserve.boot.ports
    | .wiping words ruler => ruler.phase = .gather ∧ ∀ i, (words i).phase = .gather) ∧
  (s.mark = ⟨.ready,[],[]⟩ ∨ s.mark.phase = .gather)

private def binaryRefusalHeadCost {α : Type} (s : EraseHead α) : Nat := eraseCost s.past s.rest

private def binaryRefusalCap (w : Nat) (s : Work k) : Nat :=
  max (2*w+2+1) (max (binaryRefusalHeadCost s.mark)
    (match s.bank with
      | .unused _ => 0
      | .wiping words ruler => max (binaryRefusalHeadCost ruler)
          (Finset.univ.sup (fun i => binaryRefusalHeadCost (words i)))))

private theorem binaryRefusalGather {α : Type} (s : EraseHead α) (H : s.phase = .gather) :
    s = ⟨.gather,s.past,s.rest⟩ := by
  cases s
  cases H
  rfl

private def binaryRefusalAuthor (s : Work k) (port : RawCandidateFirstComposite.Next) :
    SuccessorFeed C k k₀ :=
  .retry ⟨.ready,[],[]⟩ ⟨FirstEulerReserve.boot.ports,s.unused⟩
    (.active (.form (successorHeld s) port.writer ⟨port.lower,port.opposed,port.divisor⟩ .next))

private theorem binaryRefusalRelease_at {C k k₀ : Nat} (s : Work k)
    (w a stop : Nat) (ct tt : List Cell) (rows : List Digit)
    (L : rows.length=w) (width : 2≤w) (next : a+1<stop) (fit : stop<2^w)
    (T : s.trial = .restoring (RawCandidateFirstComposite.restoringAt w a stop ct tt rows []
      (ConductorTrialPrimeTape.candidate w a).reverse))
    (S : binaryRefusalScratch s) :
    let port := RawCandidateFirstComposite.nextPort w (a+1) stop ct tt
    binaryRefusalRelease (.cleaning (cleanedAt (binaryRefusalCap w s) s)) =
      some (binaryRefusalAuthor (C:=C) (k₀:=k₀) s port) := by
  intro port
  let cap := binaryRefusalCap w s
  let out := cleanedAt cap s
  have rawCap : 2*w+2+1≤cap := le_max_left _ _
  have W : execute RawCandidateFirstComposite.tick (2*w+2+1) s.trial = (.next port,[]) := by
    rw [T]
    exact RawCandidateFirstComposite.reuse_unspent_on_next w a stop ct tt rows L width next fit
  have raw : out.trial = .next port :=
    congrArg Prod.fst (raw_next_at_cap s.trial port (2*w+2+1) cap rawCap W)
  have mark : out.mark = ⟨.ready,[],[]⟩ := by
    change (execute eraseHeadTick cap s.mark).1 = _
    rcases S.2 with M | M
    · have stay (n : Nat) : (execute eraseHeadTick n (⟨.ready,[],[]⟩ :
          EraseHead EulerExponent.Mark)).1 = ⟨.ready,[],[]⟩ := by
        induction n with
        | zero => rfl
        | succ n ih => simpa only [execute.eq_2,eraseHeadTick] using ih
      rw [M]
      exact stay cap
    · have markCap : eraseCost s.mark.past s.mark.rest ≤ cap :=
        (le_max_left _ _).trans (le_max_right _ _)
      have A := congrArg Prod.fst (eraseHeadAtCap s.mark.past s.mark.rest cap markCap)
      rw [← binaryRefusalGather s.mark M] at A
      exact A
  have bank : eulerBankReclaimed out.bank = some FirstEulerReserve.boot.ports := by
    change eulerBankReclaimed (execute eulerBankReclaimTick cap s.bank).1 = _
    have S₀ := S.1
    cases E : s.bank with
    | unused ports =>
      have P : ports = FirstEulerReserve.boot.ports := by simpa only [E] using S₀
      have stay (n : Nat) : (execute eulerBankReclaimTick n (.unused ports)).1 = .unused ports := by
        induction n with
        | zero => rfl
        | succ n ih => simpa only [execute.eq_2,eulerBankReclaimTick] using ih
      rw [stay,eulerBankReclaimed,P]
    | wiping words ruler =>
      have G : ruler.phase = .gather ∧ ∀ i, (words i).phase = .gather := by
        simpa only [E] using S₀
      have V : max (binaryRefusalHeadCost ruler)
          (Finset.univ.sup (fun i => binaryRefusalHeadCost (words i))) ≤ cap := by
        simp only [cap,binaryRefusalCap,E]
        exact (le_max_right _ _).trans (le_max_right _ _)
      have L₁ : eraseCost ruler.past ruler.rest ≤ cap := (le_max_left _ _).trans V
      have L₂ (i : Fin 7) : eraseCost (words i).past (words i).rest ≤ cap :=
        (Finset.le_sup (f:=fun i => binaryRefusalHeadCost (words i)) (Finset.mem_univ i)).trans
          ((le_max_right _ _).trans V)
      have W₁ (i : Fin 7) : ∃ l r, words i = ⟨.gather,l,r⟩ ∧ eraseCost l r ≤ cap :=
        ⟨_,_,binaryRefusalGather _ (G.2 i), L₂ i⟩
      have A := eulerBankReclaimed_at words ruler.past ruler.rest cap W₁ L₁
      rw [← binaryRefusalGather ruler G.1] at A
      exact A
  change successorRelease out = _
  unfold successorRelease
  rw [bank,raw,mark]; rfl

private def BinaryRefusalReceipt (live : Lanes) (out : BinaryParityLoan C k k₀)
    (site : SharedSiteEndpoint.Blank) (outer : FirstEulerHeld k) (p : WordHead)
    (unused : SharedSiteEulerSeat.BlankLeft) (w stop : Nat) (ct tt : List Cell) (zero : Bool) : Prop :=
  ∃ s : Work k, binaryRefusalIn out = some (site,s) ∧
    s.outer = outer ∧ s.prime = p ∧ s.guide = [.start] ∧ s.unused = unused ∧
    (zero=true → s.bank = .unused FirstEulerReserve.boot.ports ∧ s.mark = ⟨.ready,[],[]⟩) ∧
    ChargedSegment (binaryRefusalTick live) (.terminal out)
      (.next site (binaryRefusalFirstVisit
        (binaryRefusalAuthor s (RawCandidateFirstComposite.nextPort w 4 stop ct tt)))) []
      (binaryRefusalCap w s+1)

/-- From the actual refused-3 stop, open literal 4 on the restored
binary frame, reject it, and stop with literal 5 still unopened.
The original serial and restored prime/guide stay parked throughout. -/
theorem mounted_binary_refusal_unopened_five {C k k₀ : Nat} (live : Lanes)
    (out : BinaryParityLoan C k k₀) (site binary : SharedSiteEndpoint.Blank)
    (outer : FirstEulerHeld k) (p : WordHead) (unused : SharedSiteEulerSeat.BlankLeft)
    (bits : List Bool) (zero : Bool)
    (H : BinaryRefusalReceipt live out site outer p unused
      (SharedSiteEndpoint.span k₀ bits.length) (SharedSiteEndpoint.bound k₀ bits.length+1)
      binary.trialSuffix binary.counterSuffix zero) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let ct := binary.trialSuffix
    let tt := binary.counterSuffix
    let h : FirstRetryHeld C k :=
      ⟨originalGate outer.serial p [.start],outer.replyPark,outer.query,outer.cache⟩
    ∃ s : Work k, binaryRefusalIn out = some (site,s) ∧
      ChargedSegment (binaryRefusalTick live) (.terminal out)
        (.next site (.retry ⟨.ready,[],[]⟩ ⟨FirstEulerReserve.boot.ports,unused⟩
          (.active (.nextTrial h (retryPending w 5 stop ct)
            (retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w tt)))))) []
        ((if zero then 2*w+4 else binaryRefusalCap w s+1)+sameOwnerFirstRetryCost w) := by
  intro w stop ct tt h
  obtain ⟨s,In,Owner,Prime,Guide,Unused,Scratch,Release⟩ := H
  let step := binaryRefusalTick (C:=C) (k:=k) (k₀:=k₀) live
  let keep := successorHeld (C:=C) s
  let d := RawCandidateTrial.DivisorPorts.two w tt
  let wrap (q : FirstRetryWork C k k₀) : BinaryRefusalNext C k k₀ :=
    .next site (.retry ⟨.ready,[],[]⟩ ⟨FirstEulerReserve.boot.ports,s.unused⟩ (.active q))
  let form : FirstRetryWork C k k₀ :=
    .form keep (RawCandidateCounter.amount w 4 stop ct []) (retryPorts d) .first
  let unopened : FirstRetryWork C k k₀ := .nextTrial keep (retryPending w 5 stop ct) (retryTrial w 5 d)
  have Follow (j : Nat) (q : FirstRetryWork C k k₀) :
      ∃ v, execute (firstRetryTick live) j (.active q) = (.active v,[]) ∧
        execute step j (wrap q) = (wrap v,[]) := by
    induction j generalizing q with
    | zero => exact ⟨q,rfl,rfl⟩
    | succ j ih =>
      obtain ⟨v,P,Q⟩ := ih (firstRetryWorkTick q)
      have Old : firstRetryTick live (.active q) = (.active (firstRetryWorkTick q),[]) := rfl
      have Next : step (wrap q) = (wrap (firstRetryWorkTick q),[]) := rfl
      exact ⟨v,by simp only [execute.eq_2,Old,P,List.nil_append],
        by simp only [execute.eq_2,Next,Q,List.nil_append]⟩
  have width : 2 ≤ w := by dsimp [w,SharedSiteEndpoint.span]; omega
  have limit : 8 ≤ SharedSiteEndpoint.bound k₀ bits.length := by
    unfold SharedSiteEndpoint.bound
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3 ≤ k₀+2*bits.length+3)
  have next : 5 < stop := by dsimp [stop]; omega
  have fit : stop < 2^w := by
    change SharedSiteEndpoint.bound k₀ bits.length + 1 < 2^(k₀+2*bits.length+3+1)
    rw [Nat.pow_succ]
    change SharedSiteEndpoint.bound k₀ bits.length + 1 < SharedSiteEndpoint.bound k₀ bits.length * 2
    omega
  have Course : ChargedSegment (firstRetryTick live) (.active form) (.active unopened) []
      (sameOwnerFirstRetryCost w) :=
    retry_mounted (k₀:=k₀) live keep w stop ct tt width next fit
  obtain ⟨j,J,E⟩ := Course
  obtain ⟨v,P,Q⟩ := Follow j form
  have V : v=unopened := FirstRetryState.active.inj (congrArg Prod.fst (P.symm.trans E))
  subst v
  have Run : ChargedSegment step
      (.next site (binaryRefusalFirstVisit
        (binaryRefusalAuthor s (RawCandidateFirstComposite.nextPort w 4 stop ct tt))))
      (wrap unopened) [] (sameOwnerFirstRetryCost w) := ⟨j,J,Q⟩
  obtain ⟨i,I,Trace⟩ := Release.join Run
  refine ⟨s,In,i,?_,?_⟩
  · change i ≤ (binaryRefusalCap w s+1)+sameOwnerFirstRetryCost w at I
    apply I.trans
    by_cases Z : zero=true
    · obtain ⟨Bank,Mark⟩ := Scratch Z
      have Cap : binaryRefusalCap w s=2*w+3 := by
        rw [binaryRefusalCap,Bank,Mark]
        change max (2*w+2+1) (max 2 0)=_
        rw [show max (2 : Nat) 0=2 by decide]
        exact (max_eq_left (show 2≤2*w+2+1 by omega)).trans (by omega)
      simpa only [ite_eq_left Z,Cap] using
        (show (2*w+3+1)+sameOwnerFirstRetryCost w ≤ (2*w+4)+sameOwnerFirstRetryCost w from by omega)
    · simpa only [ite_eq_right Z] using
        (Nat.le_refl ((binaryRefusalCap w s+1)+sameOwnerFirstRetryCost w))
  · have K : keep = h := by simp only [keep,successorHeld,h,Owner,Prime,Guide]
    simpa only [wrap,unopened,d,K,Unused,List.nil_append] using Trace

/-- The optional same-board continuation. The site reservation and the
returned Mark remain parked while the old held trial enters its seat. -/
private inductive BinaryFiveForward (C k k₀ : Nat) where
  | prior (s : BinaryRefusalNext C k k₀)
  | seated (site : SharedSiteEndpoint.Blank) (mark : EraseHead EulerExponent.Mark)
      (s : FirstEulerState C k k₀)

private def binaryFiveRequest (s : BinaryRefusalNext C k k₀) :
    Option (SharedSiteEndpoint.Blank × EraseHead EulerExponent.Mark × FirstEulerState C k k₀) :=
  match s with
  | .next site (.retry mark u (.active (.nextTrial held i q))) =>
      (requestFirstEuler (.retry (.active (.nextTrial held i q)) u)).map
        (fun s => (site,mark,s))
  | _ => none

private def binaryFiveAt (s : BinaryRefusalNext C k k₀) : BinaryFiveForward C k k₀ :=
  match binaryFiveRequest s with
  | none => .prior s
  | some (site,mark,q) => .seated site mark q

/-- Retag the reached unopened trial, not the query or the owner.
The following transition is the original paid resume row. -/
private def binaryFiveForwardTick (live : Lanes) :
    BinaryFiveForward C k k₀ → BinaryFiveForward C k k₀ × List Event
  | .prior s =>
      let z := binaryRefusalTick live s
      (binaryFiveAt z.1,z.2)
  | .seated site mark s =>
      let z := firstEulerTick live s
      (.seated site mark z.1,z.2)

private theorem binaryFiveRequest_idle (live : Lanes) (s : BinaryRefusalNext C k k₀)
    (H : (binaryFiveRequest s).isSome = true) : binaryRefusalTick live s = (s,[]) := by
  cases s with
  | terminal | reclaim => cases H
  | next site s =>
    cases s with
    | release | feed => cases H
    | retry mark u s =>
      cases s with
      | prior | resume => cases H
      | active s => cases s <;> first | rfl | cases H

private theorem binaryFive_lift_prior (live : Lanes) (s t : BinaryRefusalNext C k k₀)
    (cap : Nat) (T : ChargedSegment (binaryRefusalTick live) s t [] cap) :
    ChargedSegment (binaryFiveForwardTick live) (binaryFiveAt s) (binaryFiveAt t) [] cap := by
  obtain ⟨j,hj,E⟩ := T
  have Go (q : BinaryRefusalNext C k k₀) (H : (binaryFiveRequest q).isSome = false) :
      binaryFiveForwardTick live (binaryFiveAt q) =
        (binaryFiveAt (binaryRefusalTick live q).1,(binaryRefusalTick live q).2) := by
    cases Q : binaryFiveRequest q with
    | none => simp only [binaryFiveAt,Q,binaryFiveForwardTick]
    | some q =>
      have bad : (true : Bool) = false := (congrArg Option.isSome Q).symm.trans H
      cases bad
  obtain ⟨i,hi,R⟩ := winnerLiftBefore (binaryRefusalTick live) (binaryFiveForwardTick live)
    binaryFiveAt (fun q => (binaryFiveRequest q).isSome) (binaryFiveRequest_idle live)
    Go j s t [] E
  exact ⟨i,hi.trans hj,R⟩

private theorem binaryFive_lift_seat (live : Lanes) (site : SharedSiteEndpoint.Blank)
    (mark : EraseHead EulerExponent.Mark) (s : FirstEulerState C k k₀) (j : Nat) :
    execute (binaryFiveForwardTick live) j (.seated site mark s) =
      let z := execute (firstEulerTick live) j s
      (.seated site mark z.1,z.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [execute.eq_2,binaryFiveForwardTick,ih]

/-- Open the real candidate five on the original binary refusal owner,
then reach the existing full-prime seek. Not the measured raw miss path:
neither the lookup, endpoint author, trial four, nor the resume row is
repeated. This supplies no full-prime verdict or orientation. -/
theorem mounted_binary_refusal_five_forward {C k k₀ : Nat} (live : Lanes)
    (out : BinaryParityLoan C k k₀) (site binary : SharedSiteEndpoint.Blank)
    (outer : FirstEulerHeld k) (p : WordHead) (unused : SharedSiteEulerSeat.BlankLeft)
    (bits : List Bool) (zero : Bool)
    (H : BinaryRefusalReceipt live out site outer p unused
      (SharedSiteEndpoint.span k₀ bits.length) (SharedSiteEndpoint.bound k₀ bits.length+1)
      binary.trialSuffix binary.counterSuffix zero) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let counter := retryPending w 5 stop binary.trialSuffix
    let b := canonicalBits w 5
    let park : SharedSiteEulerSeat.Park :=
      ⟨counter,.finished true [] [.lower ⟨.done true,b.reverse,[]⟩],
        RawCandidateLower.installed b [] [],[.start],
        (encode w 0 0 5).map .raw ++ .stop :: binary.counterSuffix⟩
    ∃ s : Work k, binaryRefusalIn out = some (site,s) ∧
      ChargedSegment (binaryFiveForwardTick live) (.prior (.terminal out))
        (.seated site ⟨.ready,[],[]⟩ (.seating outer
          (.seek p [.start] park (ConductorTrialPrimeTape.candidate w 5).reverse
            FirstEulerReserve.boot.ports unused))) []
        (((if zero then 2*w+4 else binaryRefusalCap w s+1)+sameOwnerFirstRetryCost w)+
          (1+((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 5)+1)) := by
  intro w stop counter b park
  obtain ⟨s,I,A⟩ := mounted_binary_refusal_unopened_five (C:=C) (k₀:=k₀)
    live out site binary outer p unused bits zero H
  let held : FirstRetryHeld C k :=
    ⟨originalGate outer.serial p [.start],outer.replyPark,outer.query,outer.cache⟩
  let u : FirstEulerReserve := ⟨FirstEulerReserve.boot.ports,unused⟩
  have view : take held.old = some (outer.serial,p,[.start]) := by
    rcases outer with ⟨serial,reply,query,cache⟩
    cases serial
    rfl
  have fit : 5<2^w := by
    exact lt_of_lt_of_le (by decide : 5<(2:Nat)^4)
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by
        change 4≤k₀+2*bits.length+4
        omega))
  have valid : ConductorTrialPrimeTape.nondivisors 5 2 := by
    intro q hq hq'
    have V : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases V with rfl | rfl | rfl <;> decide
  obtain ⟨_,B⟩ := mounted_held_prime_seat (C:=C) (k₀:=k₀) live u held outer.serial
    p [.start] view w 5 stop binary.trialSuffix binary.counterSuffix fit (by decide) valid
  have L := binaryFive_lift_prior live _ _ _ A
  obtain ⟨j,hj,E⟩ := B
  let opened : FirstEulerState C k k₀ := .retry
    (.resume held counter (retryTrial w 5 (RawCandidateTrial.DivisorPorts.two w binary.counterSuffix))) u
  let seek : FirstEulerState C k k₀ := .seating outer
    (.seek p [.start] park (ConductorTrialPrimeTape.candidate w 5).reverse u.ports u.residue)
  have Trace : execute (firstEulerTick live) j opened = (seek,[]) := E
  have R := binaryFive_lift_seat live site ⟨.ready,[],[]⟩ opened j
  rw [Trace] at R
  exact ⟨s,I,L.join ⟨j,hj,R⟩⟩

/-- The site and serial owner stay parked. The native seat alone may
borrow the actual Mark, and its stopped form holds that Mark's return. -/
private structure BinaryFiveNative (k : Nat) where
  site : SharedSiteEndpoint.Blank
  held : FirstEulerHeld k
  seat : FullSeat

private def binaryFiveNativeIn (s : BinaryFiveForward C k k₀) : Option (BinaryFiveNative k) :=
  match s with
  | .seated site mark (.seating held q@(.seek _ _ _ _ _ _)) =>
    some ⟨site,held,(q,.parked mark)⟩
  | _ => none

private def binaryFiveNativeTick (s : BinaryFiveNative k) : BinaryFiveNative k × List Event :=
  ({s with seat := (fullSeatTick s.seat).1},[])

private def binaryFiveNativeVerdict (s : BinaryFiveNative k) : Option Bool :=
  match s.seat with
  | (.run _ _ _ (.running (.done b _ _ _) _ _),.returned _ _) => some b
  | _ => none

/-- From the literal full-prime seek returned by the binary forwarder,
execute the old nonzero Euler call once with the actual retained Mark.
Both Boolean outcomes stop; no conditional root rows are executed.
On the admitted 3-mod-4 prime the same stop retains its odd prefix
and the actual spare lanes for the separate true continuation. -/
theorem mounted_binary_five_native_verdict_from_seek {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p : Nat)
    (fit : p<2^n) (hp : 2<p) (odd : p%2=1) (afit : 5<2^w) (nz : 5%p≠0) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let seek : SharedSiteEulerSeat.State := .seek prime [.start] park
      (ConductorTrialPrimeTape.candidate w 5).reverse
      FirstEulerReserve.boot.ports FirstEulerReserve.boot.residue
    let old : BinaryFiveForward C k k₀ := .seated site fullMarkReady (.seating held seek)
    let input : BinaryFiveNative k := ⟨site,held,(seek,.parked fullMarkReady)⟩
    let ok := decide ((p-5%p)^((p-1)/2)%p=1)
    binaryFiveNativeIn old = some input ∧
      ∃ (rows : List Digit) (frame : CycleFrame) (ml mr : List EulerExponent.Mark),
        let stop := eulerWidthSeatAt prime ⟨[],canonicalBits n (p-5%p)⟩
          ⟨canonicalBits n (p/2)++[],[]⟩ [.start] [.start] (rows.map .raw ++ [.stop]) park ok frame
        let final : BinaryFiveNative k := ⟨site,held,(stop,.returned ml mr)⟩
        ChargedSegment binaryFiveNativeTick input final [] (winnerFullCap n w p) ∧
        binaryFiveNativeVerdict final = some ok ∧ binaryFiveNativeTick final = (final,[]) ∧
        (p%4=3 → EulerExponent.OddPrefixFrame n p 5 [] frame ∧
          ResultReissue.EulerSpareFrame n frame) := by
  intro prime seek old input ok
  obtain ⟨rows,frame,out,clock,cap,_,E,hist⟩ :=
    mounted_positive_euler_from_seek_with_odd_prefix_and_spare (C:=C) (k₀:=k₀) live
      held park ps n w p 5 fit hp odd afit nz
  let stop := eulerWidthSeatAt prime ⟨[],canonicalBits n (p-5%p)⟩
    ⟨canonicalBits n (p/2)++[],[]⟩ [.start] [.start] (rows.map .raw ++ [.stop]) park ok frame
  have E' : (execute SharedSiteEulerSeat.tick clock seek).1 = stop := by
    simpa only [stop,eulerWidthSeatAt,List.reverse_reverse] using (congrArg Prod.fst E)
  let a : FullSeat := (seek,.parked fullMarkReady)
  let d := (execute fullSeatTick clock a).1
  obtain ⟨P,F⟩ := fullSeat_run a clock (by rfl)
  have reached : d.1 = stop := P.trans E'
  have Q : fullSeatFit (d.1,d.2) := F
  rw [reached] at Q
  obtain ⟨ml,mr,M⟩ : ∃ ml mr, d.2 = .returned ml mr := Q
  have D : d = (stop,.returned ml mr) := Prod.ext reached M
  let wrap (q : FullSeat) : BinaryFiveNative k := ⟨site,held,q⟩
  have Run : ChargedSegment binaryFiveNativeTick (wrap a) (wrap d) [] clock :=
    retry_before binaryFiveNativeTick fullSeatTick (fun q => eulerWidthReady q.1)
      wrap fullSeatStop (by intros; rfl) a d clock rfl
  rw [D] at Run
  obtain ⟨j,hj,T⟩ := Run
  refine ⟨rfl,rows,frame,ml,mr,⟨j,hj.trans cap,T⟩,rfl,?_,hist⟩
  have idle := fullSeatStop (stop,.returned ml mr) rfl
  change (⟨site,held,(fullSeatTick (stop,.returned ml mr)).1⟩,[]) =
    ((⟨site,held,(stop,.returned ml mr)⟩ : BinaryFiveNative k),[])
  rw [idle]

private inductive BinaryFiveRoot (C k k₀ : Nat) where
  | low (s : BinaryFiveNative k)
  | high (s : BinaryFiveNative k)
  | declined (s : BinaryFiveNative k)
  | orient (site : SharedSiteEndpoint.Blank) (s : FirstEulerOrientState C k k₀)
      (ml mr : List EulerExponent.Mark)

/-- On a true native stop only, inspect the original prime's low two
bits, returning its head to the old fence on the second row. The site
and spent Mark are not used by the already mounted root suffix. -/
private def binaryFiveRootTick (live : Lanes) :
    BinaryFiveRoot C k k₀ → BinaryFiveRoot C k k₀ × List Event
  | .low s =>
    match s.seat with
    | (.run prime gs park e@(.running (.done true _ _ _) _ _),m@(.returned _ _)) =>
      match prime.rest with
      | true::rs => (.high {s with seat := (.run (prime.advance true rs) gs park e,m)},[])
      | _ => (.declined s,[])
    | _ => (.declined s,[])
  | .high s =>
    match s.seat with
    | (.run prime gs park e@(.running (.done true _ _ _) _ _),m@(.returned ml mr)) =>
      match prime.past with
      | b::bp =>
        let q : SharedSiteEulerSeat.State := .run ⟨bp,b::prime.rest⟩ gs park e
        match b,prime.rest with
        | true,true::_ => (.orient s.site (fullOuterEntry s.held q) ml mr,[])
        | _,_ => (.declined {s with seat := (q,m)},[])
      | [] => (.declined s,[])
    | _ => (.declined s,[])
  | s@(.declined _) => (s,[])
  | .orient site s ml mr =>
    let z := firstEulerOrientTick live s
    (.orient site z.1 ml mr,z.2)

private theorem binaryFiveRoot_run (live : Lanes) (site : SharedSiteEndpoint.Blank)
    (s : FirstEulerOrientState C k k₀) (ml mr : List EulerExponent.Mark) (j : Nat) :
    execute (binaryFiveRootTick live) j (.orient site s ml mr) =
      let z := execute (firstEulerOrientTick live) j s
      (.orient site z.1 ml mr,z.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [execute.eq_2,binaryFiveRootTick,ih]

/-- Orient only the physical true verdict already returned on this
binary board. Two prime-tag rows and the existing populated suffix
are charged; the native Euler test is not part of this clock. -/
theorem mounted_binary_five_true_orientation {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (held : FirstEulerHeld k)
    (park : SharedSiteEulerSeat.Park) (ps : List Bool) (n w p : Nat) [Fact p.Prime]
    (fit : p<2^n) (hp : 2<p) (three : p%4=3) (afit : 5<2^w) (nz : 5%p≠0)
    (rows : List Digit) (frame : CycleFrame) (ml mr : List EulerExponent.Mark)
    (history : EulerExponent.OddPrefixFrame n p 5 [] frame)
    (spare : ResultReissue.EulerSpareFrame n frame)
    (tail : List Cell) (counter : park.counter.right = RawCandidateCounter.rowsAt w 5 tail) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    let y := p-5%p
    let outer : EulerRootOuter k := ⟨held,prime,[.start],park,⟨[],canonicalBits n y⟩,
      ⟨canonicalBits n (p/2)++[],[]⟩,[.start],rows.map .raw++[.stop]⟩
    let atStop := fun b => eulerWidthSeatAt prime outer.base outer.exponent
      outer.guide outer.sourceLeft outer.sourceRight park b frame
    let input : BinaryFiveNative k := ⟨site,held,
      (atStop (decide (y^((p-1)/2)%p=1)),.returned ml mr)⟩
    let x := (y*(y^(p/4)%p))%p
    let u := min x (p-x)
    binaryFiveNativeVerdict input = some true →
      ∃ (final : EulerOrientState k) (lane : EulerOrientOutput),
        ChargedSegment (binaryFiveRootTick (C:=C) (k₀:=k₀) live) (.low input)
          (.orient site (.orient final) ml mr) [] (2+winnerOrientationTailCap n) ∧
        final.phase = .ready lane ∧ final.outer = outer ∧
        final.frame.left = [.start] ∧ final.frame.here = [] ∧
        (eulerOrientReadout final lane).rest = canonicalBits n u ∧ u<p ∧
        (u : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
  intro prime y outer atStop input x u accepted
  have yes : decide (y^((p-1)/2)%p=1) = true := Option.some.inj accepted
  have positive : y^((p-1)/2)%p=1 := of_decide_eq_true yes
  let stop := atStop true
  let trueInput : BinaryFiveNative k := ⟨site,held,(stop,.returned ml mr)⟩
  have Hit : input = trueInput := by simp only [input,trueInput,stop,yes]
  obtain ⟨tag,Tag⟩ := winnerPrime_low_tags n p fit three
  have Into : execute (binaryFiveRootTick (C:=C) (k₀:=k₀) live) 2 (.low input) =
      (.orient site (fullOuterEntry held stop) ml mr,[]) := by
    rw [Hit]
    simp only [trueInput,stop,atStop,eulerWidthSeatAt,prime,Tag,execute.eq_2,
      binaryFiveRootTick,WordHead.advance,execute.eq_1,List.nil_append]
  obtain ⟨_,final,lane,_,T,Return,Read,RL,RR⟩ :=
    winnerOrientation_from_populated (C:=C) (k₀:=k₀) live outer frame n w p 5
      fit hp three (by decide) afit nz positive history spare rfl rfl tail counter
  obtain ⟨j,hj,E⟩ := T
  have Run : execute (binaryFiveRootTick (C:=C) (k₀:=k₀) live) j
      (.orient site (fullOuterEntry held stop) ml mr) = (.orient site (.orient final) ml mr,[]) := by
    rw [binaryFiveRoot_run]
    exact congrArg (fun z : FirstEulerOrientState C k k₀ × List Event =>
      (BinaryFiveRoot.orient site z.1 ml mr,z.2)) E
  have own : final.phase = .ready lane ∧ final.outer = outer := by
    unfold EulerOrientReturn at Return
    rw [Return]
    exact ⟨rfl,rfl⟩
  have read : (eulerOrientReadout final lane).rest = canonicalBits n u := by
    simpa only [eulerOrientValue,show decide ((5:Nat)%4=3)=false from rfl,Bool.false_eq_true,ite_false] using Read
  have pp : 0<p := by omega
  have hm := Nat.mod_lt 5 pp
  have hy : y<p := by dsimp [y]; omega
  have Y : (y : ZMod p) = -((5 : Nat) : ZMod p) := by
    simp only [y,Nat.cast_sub (Nat.le_of_lt hm),ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  have sq : x^2%p=y := eulerRoot_word_square p y three hy positive
  have xSq : (x : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Y] using congrArg (fun q : Nat => (q : ZMod p)) sq
  have xp : x<p := Nat.mod_lt _ pp
  have negSq : ((p-x : Nat) : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    simpa only [Nat.cast_sub xp.le,ZMod.natCast_self,zero_sub,pow_two,neg_mul_neg] using xSq
  have usq : (u : ZMod p)^2 = -((5 : Nat) : ZMod p) := by
    by_cases H : x≤p-x
    · simpa only [u,min_eq_left H] using xSq
    · simpa only [u,min_eq_right (by omega : p-x≤x)] using negSq
  exact ⟨final,lane,⟨2+j,Nat.add_le_add_left hj 2,join_empty _ Into Run⟩,
    own.1,own.2,RL,RR,read,lt_of_le_of_lt (min_le_left _ _) xp,usq⟩

/-- Five retained Boolean heads, but no owned multiplier ruler. The
ruler moves into the Form destination in the very first row. -/
private structure BinaryFiveMetaHold (k : Nat) where
  held : FirstEulerHeld k
  prime : WordHead
  guide : List Cell
  park : SharedSiteEulerSeat.Park
  base : WordHead
  exponent : WordHead
  roles : TapeRoles
  operands : ThreeTapes
  modulus : WordHead
  multiplier : WordHead
  lane : EulerOrientOutput
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark

private def binaryFiveMetaHold (h : WinnerResidueKeep k) : BinaryFiveMetaHold k :=
  ⟨h.held,h.prime,h.guide,h.park,h.base,h.exponent,h.frame.roles,h.frame.tapes,
    h.frame.modulus,h.frame.multiplier,h.lane,h.markLeft,h.markRight⟩

/-- Transient computational view of the old authors. Neither reads the
omitted ruler, and this view is not stored in the new controller. -/
private def BinaryFiveMetaHold.view (h : BinaryFiveMetaHold k) : WinnerResidueKeep k :=
  ⟨h.held,h.prime,h.guide,h.park,h.base,h.exponent,
    ⟨h.roles,h.operands,h.modulus,h.multiplier,[],[]⟩,h.lane,h.markLeft,h.markRight⟩

private def binaryFiveMetaReadout (h : BinaryFiveMetaHold k) : WordHead :=
  match h.lane with
  | .original => (selectRoles h.roles h.operands).t0
  | .appended => h.multiplier

private theorem binaryFiveMetaHold_view (h : WinnerResidueKeep k)
    (L : h.frame.left = []) (R : h.frame.here = []) : (binaryFiveMetaHold h).view = h := by
  rcases h with ⟨held,p,g,park,b,e,f,lane,ml,mr⟩
  rcases f with ⟨roles,tapes,q,m,l,r⟩
  change l=[] at L
  change r=[] at R
  subst l
  subst r
  rfl

private abbrev BinaryFiveMetaPair := EraseHead Cell × EraseHead Cell

private def binaryFiveMetaPairTick (s : BinaryFiveMetaPair) : BinaryFiveMetaPair × List Bool :=
  (((eraseHeadTick s.1).1,(eraseHeadTick s.2).1),[])

private def binaryFiveMetaPairReady : BinaryFiveMetaPair → Bool
  | (⟨.ready,[],[]⟩,⟨.ready,[],[]⟩) => true
  | _ => false

private theorem binaryFiveMetaPair_run (s : BinaryFiveMetaPair) (j : Nat) :
    execute binaryFiveMetaPairTick j s =
      (((execute eraseHeadTick j s.1).1,(execute eraseHeadTick j s.2).1),[]) := by
  induction j generalizing s with
  | zero => cases s; rfl
  | succ j ih =>
    rw [execute.eq_2]
    simp only [binaryFiveMetaPairTick,ih,execute.eq_2,List.nil_append]

private inductive BinaryFiveMeta (k : Nat) where
  | root (site : SharedSiteEndpoint.Blank) (f : EulerOrientState k) (ml mr : List EulerExponent.Mark)
  | wipe (site : SharedSiteEndpoint.Blank) (h : BinaryFiveMetaHold k) (s : BinaryFiveMetaPair)
  | d (site : SharedSiteEndpoint.Blank) (h : BinaryFiveMetaHold k)
      (phase : WinnerDPhase) (rail reserve : EraseHead Cell)
  | form (site : SharedSiteEndpoint.Blank) (h : BinaryFiveMetaHold k)
      (phase : WinnerFormPhase) (d out : EraseHead Cell)
  | bad (site : SharedSiteEndpoint.Blank)

private def binaryFiveMetaIn {C k k₀ : Nat} :
    BinaryFiveRoot C k k₀ → Option (BinaryFiveMeta k)
  | .orient site (.orient f@⟨.ready _,_,_⟩) ml mr => some (.root site f ml mr)
  | _ => none

private def binaryFiveMetaEmbed (site : SharedSiteEndpoint.Blank) :
    WinnerFormState C k k₀ → BinaryFiveMeta k
  | .prior (.work d) reserve => .d site (binaryFiveMetaHold d.keep) d.phase d.rail reserve
  | .work s => .form site (binaryFiveMetaHold s.keep) s.phase s.d s.out
  | .prior (.prior _) _ => .bad site

private def binaryFiveMetaFollow (live : Lanes) (site : SharedSiteEndpoint.Blank)
    (s : WinnerFormState C k k₀) : BinaryFiveMeta k × List Event :=
  let z := winnerFormTick live s
  (binaryFiveMetaEmbed site z.1,z.2)

private def binaryFiveMetaTick (live : Lanes) : BinaryFiveMeta k → BinaryFiveMeta k × List Event
  | .root site f@⟨.ready lane,_,_⟩ ml mr =>
    (.wipe site (binaryFiveMetaHold (winnerResidueKeep f lane ml mr))
      (⟨.gather,f.outer.sourceLeft,f.outer.sourceRight⟩,
       ⟨.gather,f.frame.left,f.frame.here⟩),[])
  | s@(.root _ _ _ _) => (s,[])
  | .wipe site h s =>
    if binaryFiveMetaPairReady s then (.d site h .low s.1 s.2,[])
    else (.wipe site h (binaryFiveMetaPairTick s).1,[])
  | .d site h phase rail reserve =>
    binaryFiveMetaFollow live site
      (.prior (.work ⟨phase,h.view,rail⟩) reserve : WinnerFormState 0 k 0)
  | .form site h phase d out =>
    binaryFiveMetaFollow live site (.work ⟨phase,h.view,d,out⟩ : WinnerFormState 0 k 0)
  | s@(.bad _) => (s,[])

private def binaryFiveMetaGood : WinnerFormState C k k₀ → Prop
  | .prior (.work d) _ => d.keep.frame.left=[] ∧ d.keep.frame.here=[]
  | .work s => s.keep.frame.left=[] ∧ s.keep.frame.here=[]
  | .prior (.prior _) _ => False

private theorem binaryFiveMetaDFrame (s : WinnerDWork k) :
    (winnerDWorkTick s).1.keep.frame = s.keep.frame := by
  cases mode : s.phase <;> simp only [winnerDWorkTick,mode] <;> repeat' first | rfl | split

private theorem binaryFiveMetaFormKeep (s : WinnerFormWork k) :
    (winnerFormWorkTick s).1.keep = s.keep := by
  unfold winnerFormWorkTick
  repeat' first | rfl | split

private theorem binaryFiveMetaGood_step (live : Lanes) (s : WinnerFormState C k k₀)
    (H : binaryFiveMetaGood s) : binaryFiveMetaGood (winnerFormTick live s).1 := by
  cases s with
  | work s => simpa only [winnerFormTick,binaryFiveMetaGood,binaryFiveMetaFormKeep] using H
  | prior s reserve =>
    cases s with
    | prior => cases H
    | work s =>
      rcases s with ⟨phase,h,d⟩
      cases phase with
      | done tau =>
        rcases reserve with ⟨m,l,r⟩
        cases m <;> cases l <;> cases r <;>
          first
          | exact H
          | simpa only [winnerFormTick,binaryFiveMetaGood,binaryFiveMetaFormKeep] using H
      | low | high | seek | hiZero | back | loZero | «seal» | bad =>
        simpa only [winnerFormTick,winnerDTick,binaryFiveMetaGood,binaryFiveMetaDFrame] using H

private theorem binaryFiveMetaLift (live : Lanes) (site : SharedSiteEndpoint.Blank)
    (s : WinnerFormState 0 k 0) (j : Nat) (H : binaryFiveMetaGood s) :
    execute (binaryFiveMetaTick live) j (binaryFiveMetaEmbed site s) =
      let z := execute (winnerFormTick live) j s
      (binaryFiveMetaEmbed site z.1,z.2) := by
  have Go (q : WinnerFormState 0 k 0) (I : binaryFiveMetaGood q) :
      binaryFiveMetaTick live (binaryFiveMetaEmbed site q) = binaryFiveMetaFollow live site q := by
    cases q with
    | work q =>
      rcases q with ⟨phase,h,d,out⟩
      change h.frame.left=[] ∧ h.frame.here=[] at I
      simp only [binaryFiveMetaEmbed,binaryFiveMetaTick,binaryFiveMetaHold_view h I.1 I.2]
    | prior q r =>
      cases q with
      | prior => cases I
      | work q =>
        rcases q with ⟨phase,h,d⟩
        change h.frame.left=[] ∧ h.frame.here=[] at I
        simp only [binaryFiveMetaEmbed,binaryFiveMetaTick,binaryFiveMetaHold_view h I.1 I.2]
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [execute.eq_2,Go s H]
    simp only [binaryFiveMetaFollow,ih _ (binaryFiveMetaGood_step live s H),execute.eq_2]

/-- Earlier root-ready replaces its spent residue and multiplier ruler
by the actual D and Form rails. Neither the old prime nor u is read by
these authors. The old frame's ruler is no longer available. -/
theorem mounted_binary_five_metadata_after_root {C k k₀ : Nat} (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (f : EulerOrientState k) (lane : EulerOrientOutput)
    (ml mr : List EulerExponent.Mark) (phase : f.phase = .ready lane)
    (L : f.frame.left = [.start]) (R : f.frame.here = [])
    (source : f.outer.sourceLeft = [.start]) (guide : f.outer.guide = [.start])
    (w : Nat) (tail : List Cell) (counter : f.outer.park.counter.right = RawCandidateCounter.rowsAt w 5 tail)
    (fit : 5<2^w) :
    let root : BinaryFiveRoot C k k₀ := .orient site (.orient f) ml mr
    let h := binaryFiveMetaHold (winnerResidueKeep f lane ml mr)
    let cap := eraseCost f.outer.sourceLeft f.outer.sourceRight
    binaryFiveMetaIn root = some (.root site f ml mr) ∧
    h.base = f.outer.base ∧ binaryFiveMetaReadout h = eulerOrientReadout f lane ∧
    ChargedSegment (binaryFiveMetaTick live) (.root site f ml mr)
      (.form site h .ready (winnerDAt w 5) (winnerFormAt w 5)) []
      (((1+cap)+1)+((2*w+5)+(2*w+5))) := by
  intro root h cap
  let a : BinaryFiveMetaPair :=
    (⟨.gather,f.outer.sourceLeft,f.outer.sourceRight⟩,⟨.gather,f.frame.left,f.frame.here⟩)
  let b : BinaryFiveMetaPair := (⟨.ready,[],[]⟩,⟨.ready,[],[]⟩)
  have entry : binaryFiveMetaIn root = some (.root site f ml mr) := by
    rcases f with ⟨p,o,b⟩
    change p = .ready lane at phase
    subst p
    rfl
  have arm : ChargedSegment (binaryFiveMetaTick live) (.root site f ml mr) (.wipe site h a) [] 1 := by
    rcases f with ⟨p,o,b⟩
    change p = .ready lane at phase
    subst p
    exact ⟨1,le_rfl,rfl⟩
  have ruler : eraseCost f.frame.left f.frame.here ≤ cap := by
    dsimp only [cap]
    rw [L,R,source]
    simp only [eraseCost,List.length_cons,List.length_nil,Nat.mul_zero]
    omega
  have cleared : execute binaryFiveMetaPairTick cap a = (b,[]) := by
    rw [binaryFiveMetaPair_run]
    change (((execute eraseHeadTick cap ⟨.gather,f.outer.sourceLeft,f.outer.sourceRight⟩).1,
      (execute eraseHeadTick cap ⟨.gather,f.frame.left,f.frame.here⟩).1),[]) = _
    rw [eraseHeadAtCap _ _ _ (show eraseCost f.outer.sourceLeft f.outer.sourceRight≤cap from le_rfl),
      eraseHeadAtCap _ _ _ ruler]
  have idle (s : BinaryFiveMetaPair) (H : binaryFiveMetaPairReady s = true) :
      (binaryFiveMetaPairTick s).1=s := by
    rcases s with ⟨⟨m,l,r⟩,⟨m',l',r'⟩⟩
    cases m <;> cases l <;> cases r <;> cases m' <;> cases l' <;> cases r' <;>
      first | rfl | cases H
  have wipe : ChargedSegment (binaryFiveMetaTick live) (.wipe site h a) (.wipe site h b) [] cap :=
    retry_before (binaryFiveMetaTick live) binaryFiveMetaPairTick binaryFiveMetaPairReady
      (.wipe site h) idle (by intro s E; simp only [binaryFiveMetaTick,E,Bool.false_eq_true,ite_false])
      a b cap (congrArg Prod.fst cleared)
  let blank : EraseHead Cell := ⟨.ready,[],[]⟩
  let start : WinnerDState 0 k 0 := .work ⟨.low,h.view,blank⟩
  have take : ChargedSegment (binaryFiveMetaTick live) (.wipe site h b)
      (binaryFiveMetaEmbed site (.prior start blank)) [] 1 :=
    ⟨1,le_rfl,rfl⟩
  have D : ChargedSegment (winnerDTick live) start
      (.work ⟨.done (decide ((5:Nat)%4=3)),h.view,winnerDAt w 5⟩) [] (2*w+5) := by
    refine ⟨_,le_rfl,?_⟩
    rw [winnerDWork_run,winnerD_actual h.view w 5 tail counter guide fit (by decide)]
  obtain ⟨j,hj,E⟩ := winnerForm_after live start h.view w 5 _ fit (by decide) D
  have F := binaryFiveMetaLift live site (.prior start blank) j (by exact ⟨rfl,rfl⟩)
  rw [E] at F
  have endRun : ChargedSegment (binaryFiveMetaTick live) (binaryFiveMetaEmbed site (.prior start blank))
      (.form site h .ready (winnerDAt w 5) (winnerFormAt w 5)) [] ((2*w+5)+(2*w+5)) :=
    ⟨j,hj,F⟩
  have read : binaryFiveMetaReadout h = eulerOrientReadout f lane := by
    cases lane <;> rfl
  exact ⟨entry,rfl,read,((arm.join wipe).join take).join endRun⟩

private def schoolbookAccumulationDone : SchoolbookProductState → Bool
  | .choose _ right _ _ _ _ => right.rest.isEmpty
  | _ => false

private def schoolbookAccumulationTick (s : SchoolbookProductState) :
    SchoolbookProductState × List Bool :=
  if schoolbookAccumulationDone s then (s,[]) else schoolbookProductTick s

private theorem schoolbookAccumulationIdle (s : SchoolbookProductState)
    (H : schoolbookAccumulationDone s = true) : schoolbookAccumulationTick s = (s,[]) := by
  simp only [schoolbookAccumulationTick,H,ite_true]

/-- Seed, multiply, and retired tail are successive phases. In particular
the old empty-right choice cannot leave for copy and later return to choose. -/
private def binaryFiveSchoolbookRank : SchoolbookProductState → Nat
  | .seed _ _ _ => 0
  | .choose _ _ _ _ _ _ | .add _ _ _ _ _ | .delay _ _ _ _ _ _ => 1
  | .copy _ _ _ _ | .wipe _ _ _ | .ready _ => 2

private theorem binaryFiveSchoolbookRank_step (s : SchoolbookProductState) :
    binaryFiveSchoolbookRank s ≤ binaryFiveSchoolbookRank (schoolbookProductTick s).1 := by
  cases s with
  | seed => exact Nat.zero_le _
  | choose left right acc ruler delay product =>
    rcases right with ⟨past,rest⟩
    cases rest with
    | nil => exact (by decide : (1 : Nat) ≤ 2)
    | cons b bs => exact Nat.le_refl 1
  | add b a right ruler product =>
    rcases a with ⟨phase,acc,delay,sample⟩
    cases phase <;> exact Nat.le_refl 1
  | delay d left right acc ruler product =>
    rcases d with ⟨phase,shift⟩
    cases phase <;> exact Nat.le_refl 1
  | copy q left right delay =>
    rcases q with ⟨phase,word,width,chunk⟩
    cases phase <;> exact Nat.le_refl 2
  | wipe =>
    simp only [schoolbookProductTick]
    split <;> exact Nat.le_refl 2
  | ready => exact Nat.le_refl 2

private theorem binaryFiveSchoolbookRank_run (j : Nat) (s : SchoolbookProductState) :
    binaryFiveSchoolbookRank s ≤ binaryFiveSchoolbookRank (execute schoolbookProductTick j s).1 := by
  induction j generalizing s with
  | zero => exact Nat.le_refl _
  | succ j ih => exact (binaryFiveSchoolbookRank_step s).trans (ih (schoolbookProductTick s).1)

/-- Proof-only view of the same multiply rows on the actual right history
and parked outer ruler. The active shift ruler inside delay is untouched. -/
private def binaryFiveSchoolbookFrame (history : List Bool) (park : WordHead) :
    SchoolbookProductState → SchoolbookProductState
  | .choose left right acc _ shift product =>
    .choose left ⟨right.past++history,right.rest⟩ acc park shift product
  | .add b a right _ product =>
    .add b a ⟨right.past++history,right.rest⟩ park product
  | .delay d left right acc _ product =>
    .delay d left ⟨right.past++history,right.rest⟩ acc park product
  | s => s

private theorem binaryFiveSchoolbookFrame_step (history : List Bool) (park : WordHead)
    (s : SchoolbookProductState) (H : binaryFiveSchoolbookRank s=1)
    (N : binaryFiveSchoolbookRank (schoolbookProductTick s).1=1) :
    schoolbookAccumulationTick (binaryFiveSchoolbookFrame history park s) =
      let q := schoolbookProductTick s
      (binaryFiveSchoolbookFrame history park q.1,q.2) := by
  cases s with
  | choose left right acc ruler shift product =>
    rcases right with ⟨past,rest⟩
    cases rest with
    | nil =>
      change (2 : Nat)=1 at N
      omega
    | cons b bs => rfl
  | add b a right ruler product =>
    rcases a with ⟨phase,acc,delay,sample⟩
    cases phase <;> rfl
  | delay d left right acc ruler product =>
    rcases d with ⟨phase,shift⟩
    cases phase <;> rfl
  | seed =>
    change (0 : Nat)=1 at H
    omega
  | copy | wipe | ready =>
    change (2 : Nat)=1 at H
    omega

private theorem binaryFiveSchoolbookFrame_run (history : List Bool) (park : WordHead)
    (j : Nat) (s : SchoolbookProductState) (H : binaryFiveSchoolbookRank s=1)
    (T : binaryFiveSchoolbookRank (execute schoolbookProductTick j s).1=1) :
    execute schoolbookAccumulationTick j (binaryFiveSchoolbookFrame history park s) =
      let q := execute schoolbookProductTick j s
      (binaryFiveSchoolbookFrame history park q.1,q.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    let q := schoolbookProductTick s
    have HR : binaryFiveSchoolbookRank (execute schoolbookProductTick j q.1).1=1 := T
    have Lo : 1 ≤ binaryFiveSchoolbookRank q.1 := by
      simpa only [H] using binaryFiveSchoolbookRank_step s
    have Hi : binaryFiveSchoolbookRank q.1 ≤ 1 := by
      simpa only [HR] using binaryFiveSchoolbookRank_run j q.1
    have Mid : binaryFiveSchoolbookRank q.1=1 := Nat.le_antisymm Hi Lo
    have Row := binaryFiveSchoolbookFrame_step history park s H Mid
    change schoolbookAccumulationTick (binaryFiveSchoolbookFrame history park s) =
      (binaryFiveSchoolbookFrame history park q.1,q.2) at Row
    rw [execute.eq_2,Row]
    change ((execute schoolbookAccumulationTick j (binaryFiveSchoolbookFrame history park q.1)).1,
      q.2++(execute schoolbookAccumulationTick j (binaryFiveSchoolbookFrame history park q.1)).2) =
      (binaryFiveSchoolbookFrame history park (execute schoolbookProductTick j q.1).1,
        q.2++(execute schoolbookProductTick j q.1).2)
    rw [ih q.1 Mid HR]

private def binaryFiveSchoolbookReference (xs pre todo : List Bool) (Y : Nat)
    (product : WordHead) : SchoolbookProductState :=
  .choose ⟨[],xs⟩ ⟨pre.reverse,todo⟩
    ⟨[],canonicalBits (xs.length+Y+1) (represented id xs*represented id pre)⟩
    ⟨[],List.replicate (xs.length+Y) true⟩ ⟨[],List.replicate pre.length true⟩ product

/-- Literal public one-row receipt, joined without exposing the private
Base helper. These are proof views, never a mounted reference program. -/
private theorem binaryFiveSchoolbookReferenceRows (xs pre todo : List Bool) (Y : Nat)
    (product : WordHead) (len : pre.length+todo.length=Y) :
    ChargedSegment schoolbookProductTick (binaryFiveSchoolbookReference xs pre todo Y product)
      (binaryFiveSchoolbookReference xs (pre++todo) [] Y product) []
      (todo.length*(2*(xs.length+Y)+2*Y+10)) := by
  induction todo generalizing pre with
  | nil => exact ⟨0,Nat.zero_le _,by simp [execute]⟩
  | cons b todo ih =>
    have A : ChargedSegment schoolbookProductTick
        (binaryFiveSchoolbookReference xs pre (b::todo) Y product)
        (binaryFiveSchoolbookReference xs (pre++[b]) todo Y product) []
        (2*(xs.length+Y)+2*pre.length+10) :=
      mountedSchoolbookRow xs pre todo b Y product len
    have L : (pre++[b]).length+todo.length=Y := by simp at len ⊢; omega
    obtain ⟨j,hj,J⟩ := A.join (ih (pre++[b]) L)
    refine ⟨j,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      have P : pre.length ≤ Y := by simp at len; omega
      omega
    · simpa only [List.append_assoc,List.singleton_append,List.nil_append] using J

private theorem binaryFiveSchoolbookZero (n : Nat) :
    canonicalBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: canonicalBits n 0 = List.replicate (n+1) false
    rw [List.replicate_succ,ih]

/-- The witness time is the original one-row loop's exact elapsed time;
there is no copy, output rotation or reinitialization of the parked words. -/
private theorem mountedSchoolbookAccumulation (xs ys history : List Bool) (parkA parkB : WordHead) :
    let n := xs.length+ys.length
    ChargedSegment schoolbookAccumulationTick
      (.choose ⟨[],xs⟩ ⟨history,ys⟩ ⟨[],List.replicate (n+1) false⟩ parkA
        ⟨[],[]⟩ parkB)
      (.choose ⟨[],xs⟩ ⟨ys.reverse++history,[]⟩
        ⟨[],canonicalBits (n+1) (represented id xs*represented id ys)⟩ parkA
        ⟨[],List.replicate ys.length true⟩ parkB)
      [] (ys.length*(2*n+2*ys.length+10)) := by
  intro n
  let src := binaryFiveSchoolbookReference xs [] ys ys.length parkB
  let dst := binaryFiveSchoolbookReference xs ys [] ys.length parkB
  obtain ⟨j,hj,R⟩ := binaryFiveSchoolbookReferenceRows xs [] ys ys.length parkB (by simp)
  have E : execute schoolbookProductTick j src = (dst,[]) := by
    simpa only [src,dst,List.nil_append] using R
  have T : binaryFiveSchoolbookRank (execute schoolbookProductTick j src).1=1 := by
    rw [E]
    rfl
  have Run := binaryFiveSchoolbookFrame_run history parkA j src rfl T
  rw [E] at Run
  refine ⟨j,hj,?_⟩
  simpa only [src,dst,binaryFiveSchoolbookReference,binaryFiveSchoolbookFrame,List.reverse_nil,
    List.nil_append,List.length_nil,List.replicate_zero,represented,Nat.mul_zero,
    binaryFiveSchoolbookZero,n] using Run

/-- Only fields still needed after the first canonical root. The released
Euler exponent and logical operands t1/t2 are not copied into the park. -/
private structure BinaryFiveSquarePark (k : Nat) where
  site : SharedSiteEndpoint.Blank
  held : FirstEulerHeld k
  prime : WordHead
  trial : SharedSiteEulerSeat.Park
  roles : TapeRoles
  lane : EulerOrientOutput
  other : WordHead
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark
  disc : EraseHead Cell
  form : EraseHead Cell

private def binaryFiveSquarePark (site : SharedSiteEndpoint.Blank) (h : BinaryFiveMetaHold k)
    (d f : EraseHead Cell) : BinaryFiveSquarePark k :=
  let other := match h.lane with
    | .original => h.multiplier
    | .appended => (selectRoles h.roles h.operands).t0
  ⟨site,h.held,h.prime,h.park,h.roles,h.lane,other,h.markLeft,h.markRight,d,f⟩

private abbrev BinaryFiveSquareWipe :=
  EraseHead Bool × EraseHead Bool × EraseHead Bool

private def binaryFiveWordReclaim (w : WordHead) : EraseHead Bool := ⟨.gather,w.past,w.rest⟩

private def binaryFiveSquareWipeIn (h : BinaryFiveMetaHold k) : BinaryFiveSquareWipe :=
  let ts := selectRoles h.roles h.operands
  (binaryFiveWordReclaim ts.t1,binaryFiveWordReclaim ts.t2,binaryFiveWordReclaim h.exponent)

private def binaryFiveSquareWipeTick (s : BinaryFiveSquareWipe) : BinaryFiveSquareWipe × List Bool :=
  (((eraseHeadTick s.1).1,(eraseHeadTick s.2.1).1,(eraseHeadTick s.2.2).1),[])

private def binaryFiveWordClean : EraseHead Bool → Bool
  | ⟨.ready,[],[]⟩ => true
  | _ => false

private def binaryFiveSquareWiped (s : BinaryFiveSquareWipe) : Bool :=
  (binaryFiveWordClean s.1 && binaryFiveWordClean s.2.1) && binaryFiveWordClean s.2.2

private inductive BinaryFiveSquareSeedPhase where
  | scan | extra | signBack | back | extraBack | ready

private structure BinaryFiveSquareSeed where
  phase : BinaryFiveSquareSeedPhase
  root : WordHead
  sample : WordHead
  delay : WordHead
  acc : WordHead
  guide : List Cell

private def binaryFiveWordLeft (h : WordHead) : WordHead :=
  match h.past with
  | b::bs => ⟨bs,b::h.rest⟩
  | [] => h

private def binaryFiveBlankWrite (h : WordHead) (b : Bool) : WordHead :=
  ⟨b::h.past,[]⟩

private def binaryFiveSquareSeedTick (s : BinaryFiveSquareSeed) :
    BinaryFiveSquareSeed × List Bool :=
  ((match s.phase with
    | .scan =>
      match s.root.rest,s.sample.rest,s.acc.rest with
      | b::bs,[],[] =>
        {s with phase := .extra,root := s.root.advance b bs,sample := binaryFiveBlankWrite s.sample b,acc := binaryFiveBlankWrite s.acc false,guide := .stop::s.guide}
      | [],[],[] => {s with phase := .signBack,acc := binaryFiveBlankWrite s.acc false}
      | _,_,_ => s
    | .extra =>
      match s.acc.rest with
      | [] => {s with phase := .scan,acc := binaryFiveBlankWrite s.acc false}
      | _::_ => s
    | .signBack => {s with phase := .back,acc := binaryFiveWordLeft s.acc}
    | .back =>
      match s.guide,s.root.past,s.sample.past,s.acc.past with
      | .stop::gs,_::_,_::_,_::_ =>
        {s with phase := .extraBack,root := binaryFiveWordLeft s.root,sample := binaryFiveWordLeft s.sample,acc := binaryFiveWordLeft s.acc,guide := gs}
      | [.start],_,_,_ => {s with phase := .ready}
      | _,_,_,_ => s
    | .extraBack => {s with phase := .back,acc := binaryFiveWordLeft s.acc}
    | .ready => s),[])

private def binaryFiveSquareSeedReady (s : BinaryFiveSquareSeed) : Bool :=
  match s.phase with | .ready => true | _ => false

private structure BinaryFiveSquareReturn where
  root : WordHead
  sample : WordHead
  delay : WordHead
  acc : WordHead
  modulus : WordHead
  base : WordHead

private def binaryFiveSquareReturnTick (s : BinaryFiveSquareReturn) :
    BinaryFiveSquareReturn × List Bool :=
  match s.delay.rest,s.root.past with
  | true::ds,_::_ =>
    ({s with root := binaryFiveWordLeft s.root,delay := s.delay.advance true ds},[])
  | _,_ => (s,[])

private def binaryFiveSquareReturnReady (s : BinaryFiveSquareReturn) : Bool :=
  s.delay.rest.isEmpty

private abbrev BinaryFiveSquareClear := EraseHead Bool × EraseHead Bool

private def binaryFiveSquareClearTick (s : BinaryFiveSquareClear) : BinaryFiveSquareClear × List Bool :=
  (((eraseHeadTick s.1).1,(eraseHeadTick s.2).1),[])

private def binaryFiveSquareCleared (s : BinaryFiveSquareClear) : Bool :=
  binaryFiveWordClean s.1 && binaryFiveWordClean s.2

private inductive BinaryFiveSquare (k : Nat) where
  | prior (s : BinaryFiveMeta k)
  | wiping (park : BinaryFiveSquarePark k) (p base root : WordHead) (guide : List Cell)
      (w : BinaryFiveSquareWipe)
  | seeding (park : BinaryFiveSquarePark k) (p base : WordHead) (s : BinaryFiveSquareSeed)
  | running (park : BinaryFiveSquarePark k) (guide : List Cell) (s : SchoolbookProductState)
  | returning (park : BinaryFiveSquarePark k) (guide : List Cell) (s : BinaryFiveSquareReturn)
  | cleaning (park : BinaryFiveSquarePark k) (guide : List Cell) (p base root acc : WordHead)
      (work : BinaryFiveSquareClear)
  | ready (park : BinaryFiveSquarePark k) (guide : List Cell) (p base root acc : WordHead)
      (sample delay : WordHead)

/-- On the reached metadata row only, recycle the old Euler t1/t2 and
exponent as sample/delay/accumulator. During multiplication, p and base
sit in the two dormant reference ports; the pre-copy stop never opens them. -/
private def binaryFiveSquareTick (live : Lanes) :
    BinaryFiveSquare k → BinaryFiveSquare k × List Event
  | .prior (.form site h .ready d f) =>
    (.wiping (binaryFiveSquarePark site h d f) h.modulus h.base (binaryFiveMetaReadout h)
      h.guide (binaryFiveSquareWipeIn h),[])
  | .prior s =>
    let z := binaryFiveMetaTick live s
    (.prior z.1,z.2)
  | .wiping park p base root guide w =>
    if binaryFiveSquareWiped w then
      (.seeding park p base ⟨.scan,root,⟨w.1.past,w.1.rest⟩,
        ⟨w.2.1.past,w.2.1.rest⟩,⟨w.2.2.past,w.2.2.rest⟩,guide⟩,[])
    else (.wiping park p base root guide (binaryFiveSquareWipeTick w).1,[])
  | .seeding park p base s =>
    if binaryFiveSquareSeedReady s then
      (.running park s.guide (.choose s.sample s.root s.acc p s.delay base),[])
    else (.seeding park p base (binaryFiveSquareSeedTick s).1,[])
  | .running park guide s =>
    if schoolbookAccumulationDone s then
      match s with
      | .choose sample root acc p delay base =>
        (.returning park guide ⟨root,sample,delay,acc,p,base⟩,[])
      | _ => (.running park guide s,[])
    else (.running park guide (schoolbookAccumulationTick s).1,[])
  | .returning park guide s =>
    if binaryFiveSquareReturnReady s then
      (.cleaning park guide s.modulus s.base s.root s.acc
        (binaryFiveWordReclaim s.sample,binaryFiveWordReclaim s.delay),[])
    else (.returning park guide (binaryFiveSquareReturnTick s).1,[])
  | .cleaning park guide p base root acc w =>
    if binaryFiveSquareCleared w then
      (.ready park guide p base root acc ⟨w.1.past,w.1.rest⟩ ⟨w.2.past,w.2.rest⟩,[])
    else (.cleaning park guide p base root acc (binaryFiveSquareClearTick w).1,[])
  | s@(.ready _ _ _ _ _ _ _ _) => (s,[])

private theorem binaryFiveSquareWipe_run (s : BinaryFiveSquareWipe) (i : Nat) :
    execute binaryFiveSquareWipeTick i s =
      (((execute eraseHeadTick i s.1).1,(execute eraseHeadTick i s.2.1).1,
        (execute eraseHeadTick i s.2.2).1),[]) := by
  induction i generalizing s with
  | zero => cases s; rfl
  | succ i ih => simp only [execute.eq_2,binaryFiveSquareWipeTick,ih,List.nil_append]

private theorem binaryFiveSquareClear_run (s : BinaryFiveSquareClear) (i : Nat) :
    execute binaryFiveSquareClearTick i s =
      (((execute eraseHeadTick i s.1).1,(execute eraseHeadTick i s.2).1),[]) := by
  induction i generalizing s with
  | zero => cases s; rfl
  | succ i ih => simp only [execute.eq_2,binaryFiveSquareClearTick,ih,List.nil_append]

private def binaryFiveSquareWipeCost (h : BinaryFiveMetaHold k) : Nat :=
  let t := selectRoles h.roles h.operands
  max (eraseCost t.t1.past t.t1.rest)
    (max (eraseCost t.t2.past t.t2.rest) (eraseCost h.exponent.past h.exponent.rest))

private def binaryFiveSquareClearCost (xs : List Bool) : Nat :=
  max (eraseCost ([] : List Bool) xs) (eraseCost (List.replicate xs.length true) [])

private theorem binaryFiveSquareSeed_forward
    (xs rp sp ap : List Bool) (delay : WordHead) (guide : List Cell) :
    execute binaryFiveSquareSeedTick (2*xs.length+2)
      ⟨.scan,⟨rp,xs⟩,⟨sp,[]⟩,delay,⟨ap,[]⟩,guide⟩ =
      (⟨.back,⟨xs.reverse++rp,[]⟩,⟨xs.reverse++sp,[]⟩,delay,
        ⟨List.replicate (2*xs.length) false++ap,[false]⟩,
        List.replicate xs.length .stop++guide⟩,[]) := by
  induction xs generalizing rp sp ap guide with
  | nil => rfl
  | cons b bs ih =>
    let s : BinaryFiveSquareSeed := ⟨.scan,⟨rp,b::bs⟩,⟨sp,[]⟩,delay,⟨ap,[]⟩,guide⟩
    let t : BinaryFiveSquareSeed := ⟨.scan,⟨b::rp,bs⟩,⟨b::sp,[]⟩,delay,
      ⟨false::false::ap,[]⟩,.stop::guide⟩
    have H : execute binaryFiveSquareSeedTick 2 s = (t,[]) := rfl
    change execute binaryFiveSquareSeedTick (2*(b::bs).length+2) s = _
    rw [show 2*(b::bs).length+2 = 2+(2*bs.length+2) by simp; omega,execute_add,H]
    simp only [List.nil_append,t,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    have Z : List.replicate (2*(bs.length+1)) false =
        List.replicate (2*bs.length) false++[false,false] := by
      rw [show 2*(bs.length+1) = 2*bs.length+2 by omega,List.replicate_add]
      rfl
    simp [Z,List.replicate_succ',List.append_assoc]

private theorem binaryFiveSquareSeed_back
    (bs rp sp ap r s a : List Bool) (delay : WordHead) :
    execute binaryFiveSquareSeedTick (2*bs.length+1)
      ⟨.back,⟨bs++rp,r⟩,⟨bs++sp,s⟩,delay,⟨List.replicate (2*bs.length) false++ap,a⟩,
        List.replicate bs.length .stop++[.start]⟩ =
      (⟨.ready,⟨rp,bs.reverse++r⟩,⟨sp,bs.reverse++s⟩,delay,
        ⟨ap,List.replicate (2*bs.length) false++a⟩,[.start]⟩,[]) := by
  induction bs generalizing r s a with
  | nil => rfl
  | cons b bs ih =>
    let u : BinaryFiveSquareSeed :=
      ⟨.back,⟨(b::bs)++rp,r⟩,⟨(b::bs)++sp,s⟩,delay,
        ⟨List.replicate (2*(b::bs).length) false++ap,a⟩,
        List.replicate (b::bs).length .stop++[.start]⟩
    let v : BinaryFiveSquareSeed :=
      ⟨.back,⟨bs++rp,b::r⟩,⟨bs++sp,b::s⟩,delay,⟨List.replicate (2*bs.length) false++ap,
        false::false::a⟩,List.replicate bs.length .stop++[.start]⟩
    have H : execute binaryFiveSquareSeedTick 2 u = (v,[]) := by
      have Q : List.replicate (2*(b::bs).length) false =
          false::false::List.replicate (2*bs.length) false := by
        rw [show 2*(b::bs).length = 2*bs.length+2 by simp; omega]
        rfl
      unfold u
      rw [Q]
      rfl
    change execute binaryFiveSquareSeedTick (2*(b::bs).length+1) u = _
    rw [show 2*(b::bs).length+1 = 2+(2*bs.length+1) by simp; omega,execute_add,H]
    simp only [List.nil_append,v,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    rw [show 2*(bs.length+1) = 2*bs.length+2 by omega,List.replicate_add]
    simp only [List.append_assoc]
    rw [show List.replicate 2 false ++ a = false::false::a from rfl]

private theorem binaryFiveSquareSeed_exact (bits past : List Bool) :
    execute binaryFiveSquareSeedTick (4*bits.length+3)
      ⟨.scan,⟨past,bits⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,[.start]⟩ =
      (⟨.ready,⟨past,bits⟩,⟨[],bits⟩,⟨[],[]⟩,⟨[],List.replicate (2*bits.length+1) false⟩,
        [.start]⟩,[]) := by
  rw [show 4*bits.length+3 = (2*bits.length+2)+(2*bits.length+1) by omega,execute_add,
    binaryFiveSquareSeed_forward]
  have B := binaryFiveSquareSeed_back bits.reverse past [] [] [] [] [false] ⟨[],[]⟩
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B ⊢
  rw [← List.replicate_succ'] at B
  simpa only [List.nil_append] using B

private theorem binaryFiveSquareReturn_run
    (bs past unread dp : List Bool) (sample acc p base : WordHead) :
    execute binaryFiveSquareReturnTick bs.length
      ⟨⟨bs++past,unread⟩,sample,⟨dp,List.replicate bs.length true⟩,acc,p,base⟩ =
      (⟨⟨past,bs.reverse++unread⟩,sample,⟨List.replicate bs.length true++dp,[]⟩,acc,p,base⟩,[]) := by
  induction bs generalizing unread dp with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    have Mark : List.replicate bs.length true++true::dp = true::(List.replicate bs.length true++dp) := by
      change List.replicate bs.length true++([true]++dp) = _
      rw [← List.append_assoc,← List.replicate_succ',List.replicate_succ]
      rfl
    simp only [List.cons_append,List.replicate_succ,binaryFiveSquareReturnTick,binaryFiveWordLeft,
      WordHead.advance,List.nil_append,ih,List.reverse_cons,List.append_assoc,Mark]

private theorem binaryFiveWordClean_eq (s : EraseHead Bool) (H : binaryFiveWordClean s = true) :
    s = ⟨.ready,[],[]⟩ := by
  rcases s with ⟨m,l,r⟩
  cases m <;> cases l <;> cases r <;> first | rfl | cases H

private theorem binaryFiveSquareWipe_idle (s : BinaryFiveSquareWipe)
    (H : binaryFiveSquareWiped s = true) : (binaryFiveSquareWipeTick s).1 = s := by
  rcases s with ⟨a,b,c⟩
  simp only [binaryFiveSquareWiped,Bool.and_eq_true] at H
  rw [binaryFiveWordClean_eq a H.1.1,binaryFiveWordClean_eq b H.1.2,binaryFiveWordClean_eq c H.2]
  rfl

private theorem binaryFiveSquareClear_idle (s : BinaryFiveSquareClear)
    (H : binaryFiveSquareCleared s = true) : (binaryFiveSquareClearTick s).1 = s := by
  rcases s with ⟨a,b⟩
  simp only [binaryFiveSquareCleared,Bool.and_eq_true] at H
  rw [binaryFiveWordClean_eq a H.1,binaryFiveWordClean_eq b H.2]
  rfl

private theorem binaryFiveSquareSeed_idle (s : BinaryFiveSquareSeed)
    (H : binaryFiveSquareSeedReady s = true) : (binaryFiveSquareSeedTick s).1 = s := by
  cases s with
  | mk phase r l d a g => cases phase <;> first | rfl | cases H

private theorem binaryFiveSquareReturn_idle (s : BinaryFiveSquareReturn)
    (H : binaryFiveSquareReturnReady s = true) : (binaryFiveSquareReturnTick s).1 = s := by
  cases R : s.delay.rest with
  | nil => simp only [binaryFiveSquareReturnTick,R]
  | cons b bs => simp only [binaryFiveSquareReturnReady,R,List.isEmpty_cons,Bool.false_eq_true] at H

/-- From the literal formed board, this borrows only the three spent
Euler owners. The selected root and companion return untouched, and the
actual old exponent lane now holds the unsigned square with its high
zero. No additional product lane, reread of p, or old output-copy row. -/
theorem mounted_binary_five_square_after_metadata (live : Lanes)
    (site : SharedSiteEndpoint.Blank) (h : BinaryFiveMetaHold k) (d f : EraseHead Cell)
    (guide : h.guide = [.start]) :
    let root := binaryFiveMetaReadout h
    let bits := root.rest
    let n := bits.length
    let sq := canonicalBits (2*n+1) (represented id bits*represented id bits)
    ChargedSegment (binaryFiveSquareTick live) (.prior (.form site h .ready d f))
      (.ready (binaryFiveSquarePark site h d f) [.start] h.modulus h.base root ⟨[],sq⟩
        ⟨[],[]⟩ ⟨[],[]⟩) []
      (((1+binaryFiveSquareWipeCost h)+1)+(4*n+3)+1+
        n*(6*n+10)+1+n+1+binaryFiveSquareClearCost bits+1) := by
  intro root bits n sq
  let park := binaryFiveSquarePark site h d f
  let tick := binaryFiveSquareTick (k:=k) live
  let cell : EraseHead Bool := ⟨.ready,[],[]⟩
  let blank : WordHead := ⟨[],[]⟩
  let w := binaryFiveSquareWipeIn h
  let cap := binaryFiveSquareWipeCost h
  let q := selectRoles h.roles h.operands
  let wiping := fun v : BinaryFiveSquareWipe => BinaryFiveSquare.wiping park h.modulus h.base root h.guide v
  let seeding := fun v : BinaryFiveSquareSeed => BinaryFiveSquare.seeding park h.modulus h.base v
  let running := fun v : SchoolbookProductState => BinaryFiveSquare.running park [.start] v
  let returning := fun v : BinaryFiveSquareReturn => BinaryFiveSquare.returning park [.start] v
  let cleaning := fun v : BinaryFiveSquareClear =>
    BinaryFiveSquare.cleaning park [.start] h.modulus h.base root ⟨[],sq⟩ v
  have W : execute binaryFiveSquareWipeTick cap w = ((cell,cell,cell),[]) := by
    rw [binaryFiveSquareWipe_run]
    change (((execute eraseHeadTick cap ⟨.gather,q.t1.past,q.t1.rest⟩).1,
      (execute eraseHeadTick cap ⟨.gather,q.t2.past,q.t2.rest⟩).1,
      (execute eraseHeadTick cap ⟨.gather,h.exponent.past,h.exponent.rest⟩).1),[]) = _
    rw [eraseHeadAtCap _ _ _ (show eraseCost q.t1.past q.t1.rest ≤ cap from le_max_left _ _),
      eraseHeadAtCap _ _ _ (show eraseCost q.t2.past q.t2.rest ≤ cap from
        (le_max_left _ _).trans (le_max_right _ _)),
      eraseHeadAtCap _ _ _ (show eraseCost h.exponent.past h.exponent.rest ≤ cap from
        (le_max_right _ _).trans (le_max_right _ _))]
  have A : ChargedSegment tick (.prior (.form site h .ready d f)) (wiping w) [] 1 :=
    ⟨1,le_rfl,rfl⟩
  have B := retry_before tick binaryFiveSquareWipeTick binaryFiveSquareWiped wiping
    binaryFiveSquareWipe_idle
    (by intro s E; simp only [tick,wiping,binaryFiveSquareTick,E,Bool.false_eq_true,ite_false])
    w (cell,cell,cell) cap (congrArg Prod.fst W)
  let seed : BinaryFiveSquareSeed := ⟨.scan,root,blank,blank,blank,[.start]⟩
  let seeded : BinaryFiveSquareSeed :=
    ⟨.ready,root,⟨[],bits⟩,blank,⟨[],List.replicate (2*n+1) false⟩,[.start]⟩
  have C : ChargedSegment tick (wiping (cell,cell,cell)) (seeding seed) [] 1 := by
    refine ⟨1,le_rfl,?_⟩
    change (seeding ⟨.scan,root,blank,blank,blank,h.guide⟩,[]) = _
    rw [guide]
  have eta (v : WordHead) : (⟨v.past,v.rest⟩ : WordHead) = v := by
    cases v
    rfl
  have head : (⟨root.past,bits⟩ : WordHead) = root := eta root
  have S : execute binaryFiveSquareSeedTick (4*n+3) seed = (seeded,[]) := by
    simpa only [seed,seeded,blank,n,head] using binaryFiveSquareSeed_exact bits root.past
  have D := retry_before tick binaryFiveSquareSeedTick binaryFiveSquareSeedReady seeding
    binaryFiveSquareSeed_idle
    (by intro s E; simp only [tick,seeding,binaryFiveSquareTick,E,Bool.false_eq_true,ite_false])
    seed seeded (4*n+3) (congrArg Prod.fst S)
  let inlet : SchoolbookProductState := .choose ⟨[],bits⟩ root
    ⟨[],List.replicate (2*n+1) false⟩ h.modulus blank h.base
  let stopped : SchoolbookProductState := .choose ⟨[],bits⟩ ⟨bits.reverse++root.past,[]⟩
    ⟨[],sq⟩ h.modulus ⟨[],List.replicate n true⟩ h.base
  have E : ChargedSegment tick (seeding seeded) (running inlet) [] 1 := ⟨1,le_rfl,rfl⟩
  have T : ChargedSegment schoolbookAccumulationTick inlet stopped [] (n*(6*n+10)) := by
    simpa only [inlet,stopped,sq,n,blank,head,
      show bits.length+bits.length = 2*bits.length by omega,
      show 2*(2*bits.length)+2*bits.length+10 = 6*bits.length+10 by omega]
      using mountedSchoolbookAccumulation bits bits root.past h.modulus h.base
  obtain ⟨i,hi,U⟩ := T
  have F : ChargedSegment tick (running inlet) (running stopped) [] (n*(6*n+10)) := by
    obtain ⟨j,hj,V⟩ := retry_before tick schoolbookAccumulationTick schoolbookAccumulationDone running
      (fun s H => congrArg Prod.fst (schoolbookAccumulationIdle s H))
      (by intro s H; simp only [tick,running,binaryFiveSquareTick,H,Bool.false_eq_true,ite_false])
      inlet stopped i (congrArg Prod.fst U)
    exact ⟨j,hj.trans hi,V⟩
  let beginRet : BinaryFiveSquareReturn :=
    ⟨⟨bits.reverse++root.past,[]⟩,⟨[],bits⟩,⟨[],List.replicate n true⟩,⟨[],sq⟩,h.modulus,h.base⟩
  let endRet : BinaryFiveSquareReturn :=
    ⟨root,⟨[],bits⟩,⟨List.replicate n true,[]⟩,⟨[],sq⟩,h.modulus,h.base⟩
  have G : ChargedSegment tick (running stopped) (returning beginRet) [] 1 := ⟨1,le_rfl,rfl⟩
  have R : execute binaryFiveSquareReturnTick n beginRet = (endRet,[]) := by
    simpa only [beginRet,endRet,n,head,List.reverse_reverse,List.length_reverse,List.append_nil]
      using binaryFiveSquareReturn_run bits.reverse root.past [] [] ⟨[],bits⟩ ⟨[],sq⟩ h.modulus h.base
  have H := retry_before tick binaryFiveSquareReturnTick binaryFiveSquareReturnReady returning
    binaryFiveSquareReturn_idle
    (by intro s V; simp only [tick,returning,binaryFiveSquareTick,V,Bool.false_eq_true,ite_false])
    beginRet endRet n (congrArg Prod.fst R)
  let clear : BinaryFiveSquareClear :=
    (binaryFiveWordReclaim ⟨[],bits⟩,binaryFiveWordReclaim ⟨List.replicate n true,[]⟩)
  let c := binaryFiveSquareClearCost bits
  have I : ChargedSegment tick (returning endRet) (cleaning clear) [] 1 := ⟨1,le_rfl,rfl⟩
  have Z : execute binaryFiveSquareClearTick c clear = ((cell,cell),[]) := by
    rw [binaryFiveSquareClear_run]
    change (((execute eraseHeadTick c ⟨.gather,[],bits⟩).1,
      (execute eraseHeadTick c ⟨.gather,List.replicate n true,[]⟩).1),[]) = _
    rw [eraseHeadAtCap _ _ _ (show eraseCost ([] : List Bool) bits ≤ c from le_max_left _ _),
      eraseHeadAtCap _ _ _ (show eraseCost (List.replicate n true) [] ≤ c from le_max_right _ _)]
  have J := retry_before tick binaryFiveSquareClearTick binaryFiveSquareCleared cleaning
    binaryFiveSquareClear_idle
    (by intro s V; simp only [tick,cleaning,binaryFiveSquareTick,V,Bool.false_eq_true,ite_false])
    clear (cell,cell) c (congrArg Prod.fst Z)
  have K : ChargedSegment tick (cleaning (cell,cell))
      (.ready park [.start] h.modulus h.base root ⟨[],sq⟩ blank blank) [] 1 := ⟨1,le_rfl,rfl⟩
  exact (((((((((A.join B).join C).join D).join E).join F).join G).join H).join I).join J).join K

private def binaryFiveNumeratorCarry : FixedSignedCarry (5 : Int) := ⟨11,by decide⟩

private inductive BinaryFiveNumeratorPhase where
  | scan (carry : FixedSignedCarry (5 : Int))
  | fence
  | bad

private structure BinaryFiveNumeratorSeek where
  phase : BinaryFiveNumeratorPhase
  acc : WordHead
  guide : List Cell

/-- Add five on the already necessary seek to the dividend's high
fence. Each occupied cell is overwritten on its original tape; the
restored guide records only the positions actually traversed. -/
private def binaryFiveNumeratorSeekTick (s : BinaryFiveNumeratorSeek) :
    BinaryFiveNumeratorSeek × List Bool :=
  ((match s.phase with
    | .scan carry =>
      match s.acc.rest with
      | a::as =>
        let z := fixedSignedColumn carry a false
        ⟨.scan z.2,⟨z.1::s.acc.past,as⟩,.stop::s.guide⟩
      | [] =>
        {s with phase := if fixedCarryValue carry = 0 then .fence else .bad}
    | _ => s),[])

private theorem binaryFiveNumeratorColumn_nonneg :
    ∀ (c : FixedSignedCarry (5 : Int)) (b : Bool), 0 ≤ fixedCarryValue c →
      0 ≤ fixedCarryValue (fixedSignedColumn c b false).2 := by decide

private theorem binaryFiveNumeratorSeek_run (bs past : List Bool) (guide : List Cell)
    (carry : FixedSignedCarry (5 : Int)) :
    let z := fixedSignedScan bs [] carry
    execute binaryFiveNumeratorSeekTick bs.length ⟨.scan carry,⟨past,bs⟩,guide⟩ =
      (⟨.scan z.2,⟨z.1.reverse++past,[]⟩,List.replicate bs.length .stop++guide⟩,[]) ∧
    z.1.length=bs.length ∧ (0 ≤ fixedCarryValue carry → 0 ≤ fixedCarryValue z.2) := by
  induction bs generalizing past guide carry with
  | nil => exact ⟨rfl,rfl,fun h => h⟩
  | cons a as ih =>
    let b := fixedSignedColumn carry a false
    have row : binaryFiveNumeratorSeekTick ⟨.scan carry,⟨past,a::as⟩,guide⟩ =
        (⟨.scan b.2,⟨b.1::past,as⟩,.stop::guide⟩,[]) := rfl
    obtain ⟨R,L,N⟩ := ih (b.1::past) (.stop::guide) b.2
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_cons,execute.eq_2,row,R,List.nil_append,fixedSignedScan,
        List.headD_nil,List.tail_nil,List.reverse_cons,List.replicate_succ',List.append_assoc,
        List.singleton_append,b]
    · simpa only [fixedSignedScan,List.headD_nil,List.tail_nil,List.length_cons,b] using
        congrArg Nat.succ L
    · exact fun h => N (binaryFiveNumeratorColumn_nonneg carry a h)

private theorem binaryFiveNumeratorSeek_exact (bits : List Bool)
    (fit : represented id bits+5 < 2^bits.length) :
    let z := (fixedSignedScan bits [] binaryFiveNumeratorCarry).1
    execute binaryFiveNumeratorSeekTick (bits.length+1)
        ⟨.scan binaryFiveNumeratorCarry,⟨[],bits⟩,[.start]⟩ =
      (⟨.fence,⟨z.reverse,[]⟩,List.replicate bits.length .stop++[.start]⟩,[]) ∧
      z.length=bits.length ∧ represented id z=represented id bits+5 := by
  intro z
  let sum := fixedSignedScan bits [] binaryFiveNumeratorCarry
  let marked : List Cell := List.replicate bits.length .stop++[.start]
  obtain ⟨T,L,N⟩ := binaryFiveNumeratorSeek_run bits [] [.start] binaryFiveNumeratorCarry
  have A := fixedSignedScanValue bits [] binaryFiveNumeratorCarry
  change (represented id sum.1 : Int) + (2 : Int)^bits.length * fixedCarryValue sum.2 =
    (represented id bits : Int) + 5*(represented id (([] : List Bool).take bits.length) : Int) +
      fixedCarryValue binaryFiveNumeratorCarry at A
  simp only [List.take_nil,represented,Int.natCast_zero,mul_zero,add_zero,
    show fixedCarryValue binaryFiveNumeratorCarry=5 by decide] at A
  have M : (represented id bits : Int)+5 < (2 : Int)^bits.length := by exact_mod_cast fit
  have N₀ : 0 ≤ fixedCarryValue sum.2 := N (by decide)
  have Z : fixedCarryValue sum.2=0 := by
    by_contra C
    have H : 1 ≤ fixedCarryValue sum.2 := by omega
    have pow : 0 < (2 : Int)^bits.length := Int.pow_pos (by decide : 0 < (2 : Int))
    have P := mul_le_mul_of_nonneg_left H pow.le
    rw [mul_one] at P
    have Q : 0 ≤ (represented id sum.1 : Int) := Int.natCast_nonneg _
    omega
  have T' : execute binaryFiveNumeratorSeekTick bits.length
      ⟨.scan binaryFiveNumeratorCarry,⟨[],bits⟩,[.start]⟩ =
      (⟨.scan sum.2,⟨z.reverse,[]⟩,marked⟩,[]) := by
    simpa only [List.append_nil] using T
  have F : binaryFiveNumeratorSeekTick ⟨.scan sum.2,⟨z.reverse,[]⟩,marked⟩ =
      (⟨.fence,⟨z.reverse,[]⟩,marked⟩,[]) := by
    simp only [binaryFiveNumeratorSeekTick,Z,ite_true]
  refine ⟨?_,L,?_⟩
  · have F' : execute binaryFiveNumeratorSeekTick 1
        ⟨.scan sum.2,⟨z.reverse,[]⟩,marked⟩ =
        (⟨.fence,⟨z.reverse,[]⟩,marked⟩,[]) := by
      rw [execute.eq_2,F]
      rfl
    exact join_empty _ T' F'
  · rw [Z,mul_zero,add_zero] at A
    exact_mod_cast A

private abbrev BinaryFivePSeat := SharedSiteEulerSeat.ModulusSeat.State

/-- Only the off-loan fields. The original prime and virgin trial
suffix have physically moved to the p-seat; the other site suffix
keeps its independent address. The accumulator is owned by the phase. -/
private structure BinaryFiveDividerKeep (k : Nat) where
  counterSuffix : List Cell
  caller : FirstEulerHeld k
  trial : SharedSiteEulerSeat.Park
  roles : TapeRoles
  lane : EulerOrientOutput
  other : WordHead
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark
  disc : EraseHead Cell
  form : EraseHead Cell
  innerModulus : WordHead
  base : WordHead
  root : WordHead
  sample : WordHead
  delay : WordHead

private def binaryFiveDividerKeep (park : BinaryFiveSquarePark k)
    (inner base root sample delay : WordHead) : BinaryFiveDividerKeep k :=
  ⟨park.site.counterSuffix,park.held,park.trial,park.roles,park.lane,park.other,
    park.markLeft,park.markRight,park.disc,park.form,inner,base,root,sample,delay⟩

private inductive BinaryFiveDividerInlet (k : Nat) where
  | prior (s : BinaryFiveSquare k)
  | seating (keep : BinaryFiveDividerKeep k) (acc : WordHead) (work : BinaryFivePSeat)
  | numerator (keep : BinaryFiveDividerKeep k) (prime : WordHead)
      (divisorLeft divisorRight : List Cell) (seek : BinaryFiveNumeratorSeek)

/-- The first p-seat row follows the original square and the first
numerator row follows the original p-seat. The same guide is handed
back before its next use; neither arm inserts an idle transition. -/
private def binaryFiveDividerInletTick (live : Lanes) :
    BinaryFiveDividerInlet k → BinaryFiveDividerInlet k × List Event
  | .prior (.ready park guide inner base root acc sample delay) =>
    (.seating (binaryFiveDividerKeep park inner base root sample delay) acc
      (SharedSiteEulerSeat.ModulusSeat.tick
        (.seek park.prime guide ⟨park.site.trialSuffix⟩)).1,[])
  | .prior s =>
    let z := binaryFiveSquareTick live s
    (.prior z.1,z.2)
  | .seating keep acc (.ready prime guide left right) =>
    (.numerator keep prime left right
      (binaryFiveNumeratorSeekTick ⟨.scan binaryFiveNumeratorCarry,acc,guide⟩).1,[])
  | .seating keep acc s => (.seating keep acc (SharedSiteEulerSeat.ModulusSeat.tick s).1,[])
  | .numerator keep prime left right seek =>
    (.numerator keep prime left right (binaryFiveNumeratorSeekTick seek).1,[])

private theorem binaryFiveDividerNumerator_lift (live : Lanes) (keep : BinaryFiveDividerKeep k)
    (prime : WordHead) (left right : List Cell) (s : BinaryFiveNumeratorSeek) (j : Nat) :
    execute (binaryFiveDividerInletTick live) j (.numerator keep prime left right s) =
      (.numerator keep prime left right (execute binaryFiveNumeratorSeekTick j s).1,[]) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [execute.eq_2,binaryFiveDividerInletTick,ih,List.nil_append]

/-- At the unchanged actual square return, seat just the authenticated
prime into its virgin divisor track and restore its head and guide.
Then spend that same guide on the original fused numerator seek.
Both quotient outputs and the selected root stay physically parked.
This is the actual divider inlet, not a division receipt. -/
theorem mounted_binary_five_divider_inlet (live : Lanes) (park : BinaryFiveSquarePark k)
    (inner base root sample delay : WordHead) (bits : List Bool) (n p : Nat)
    (P : park.prime.rest=canonicalBits n p) (fit : represented id bits+5 < 2^bits.length) :
    let z := (fixedSignedScan bits [] binaryFiveNumeratorCarry).1
    let keep := binaryFiveDividerKeep park inner base root sample delay
    let rows := (encode n 0 0 p).map Cell.raw++ .stop::park.site.trialSuffix
    z.length=bits.length ∧ represented id z=represented id bits+5 ∧
    execute (binaryFiveDividerInletTick live) (((n+1)+(n+1))+(bits.length+1))
      (.prior (.ready park [.start] inner base root ⟨[],bits⟩ sample delay)) =
      (.numerator keep park.prime [.start] rows
        ⟨.fence,⟨z.reverse,[]⟩,List.replicate bits.length .stop++[.start]⟩,[]) := by
  intro z keep rows
  let tick := binaryFiveDividerInletTick (k:=k) live
  let acc : WordHead := ⟨[],bits⟩
  let wrap := fun s : BinaryFivePSeat => BinaryFiveDividerInlet.seating keep acc s
  let reached : BinaryFivePSeat := .ready park.prime [.start] [.start] rows
  have eta (w : WordHead) : (⟨w.past,w.rest⟩ : WordHead) = w := by cases w; rfl
  have Prime : (⟨park.prime.past,canonicalBits n p⟩ : WordHead) = park.prime := by
    simpa only [P] using eta park.prime
  have Seat : execute tick ((n+1)+(n+1))
      (wrap (.seek park.prime [.start] ⟨park.site.trialSuffix⟩)) = (wrap reached,[]) := by
    simpa only [Prime,reached,rows] using SharedSiteEulerSeat.ModulusSeat.mounted_in
      tick wrap (by intros; rfl) (by intros; rfl) n p park.prime.past ⟨park.site.trialSuffix⟩
  have A : execute tick ((n+1)+(n+1))
      (.prior (.ready park [.start] inner base root acc sample delay)) = (wrap reached,[]) := by
    rw [show (n+1)+(n+1)=(2*n+1)+1 by omega,execute.eq_2] at Seat ⊢
    exact Seat
  obtain ⟨N,L,V⟩ := binaryFiveNumeratorSeek_exact bits fit
  have B : execute tick (bits.length+1) (wrap reached) =
      (.numerator keep park.prime [.start] rows
        ⟨.fence,⟨z.reverse,[]⟩,List.replicate bits.length .stop++[.start]⟩,[]) := by
    rw [execute.eq_2] at N ⊢
    simp only [tick,wrap,reached,binaryFiveDividerInletTick,binaryFiveDividerNumerator_lift,
      List.nil_append]
    exact congrArg (fun q : BinaryFiveNumeratorSeek × List Bool =>
      (BinaryFiveDividerInlet.numerator keep park.prime [.start] rows q.1, ([] : List Event))) N
  exact ⟨L,V,join_empty tick A B⟩

private structure BinaryFiveDivisionWork where
  mode : ConductorRemainderTape.Mode
  acc : WordHead
  guide : List Cell
  divisorLeft : List Cell
  divisorRight : List Cell
  sample : WordHead
  delay : WordHead

/-- Only ready consumes a numerator cell. The old quotient row owns all
carry/borrow, quotient writes and divisor restore steps. The accumulator's
right half is the actual spent-input prefix, not an extra output track. -/
private def binaryFiveDivisionRow (s : BinaryFiveDivisionWork) :
    BinaryFiveDivisionWork × List Bool :=
  let step := fun _ : Unit =>
    let z := ConductorRemainderTape.Quotient.drive
      ⟨⟨s.mode,[],s.divisorLeft,s.divisorRight⟩,[],s.sample.past,s.delay.past⟩
    ({s with
      mode := z.1.core.mode
      divisorLeft := z.1.core.left
      divisorRight := z.1.core.right
      sample := {s.sample with past := z.1.expLeft}
      delay := {s.delay with past := z.1.expRight}},z.2)
  match s.mode with
  | .ready _ =>
    match s.guide,s.acc.past with
    | .stop::gs,b::bs =>
      ({s with mode := .scan b false, acc := ⟨bs,b::s.acc.rest⟩, guide := gs},[])
    | [.start],[] => step ()
    | _,_ => ({s with mode := .bad},[])
  | _ => step ()

/-- Proof view only. Neither this conversion nor a list length is
executed by the physical divider. -/
private def binaryFiveDivisionView (q : ConductorRemainderTape.Quotient.Work) :
    BinaryFiveDivisionWork :=
  ⟨q.core.mode,⟨q.core.input,q.qPast⟩,List.replicate q.core.input.length .stop++[.start],
    q.core.left,q.core.right,⟨q.expLeft,[]⟩,⟨q.expRight,[]⟩⟩

private theorem binaryFiveDivisionView_step (q : ConductorRemainderTape.Quotient.Work) :
    binaryFiveDivisionRow (binaryFiveDivisionView q) =
      let z := ConductorRemainderTape.Quotient.drive q
      (binaryFiveDivisionView z.1,z.2) := by
  rcases q with ⟨⟨mode,bs,l,r⟩,low,sample,delay⟩
  cases mode with
  | ready f =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [binaryFiveDivisionView,List.length_cons,List.replicate_succ,List.cons_append]
      rfl
  | scan c b =>
    cases r with
    | nil => rfl
    | cons a r =>
      cases a with
      | stop => cases l <;> rfl
      | start | raw | done => rfl
  | back b f =>
    cases r with
    | nil => rfl
    | cons a r =>
      cases a with
      | done => cases l <;> rfl
      | start | stop | raw => rfl
  | done | bad => rfl

private theorem binaryFiveDivisionView_run (j : Nat)
    (q : ConductorRemainderTape.Quotient.Work) :
    execute binaryFiveDivisionRow j (binaryFiveDivisionView q) =
      let z := execute ConductorRemainderTape.Quotient.drive j q
      (binaryFiveDivisionView z.1,z.2) := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    simp only [execute.eq_2,binaryFiveDivisionView_step,ih]

private theorem binaryFiveDivisionBits_self (bs : List Bool) :
    canonicalBits bs.length (represented id bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    change low (bitN b+2*represented id bs) ::
      canonicalBits bs.length ((bitN b+2*represented id bs)/2) = b::bs
    have Hb : bitN b ≤ 1 := by cases b <;> decide
    have E : (bitN b+2*represented id bs)/2 = represented id bs := by omega
    have M : (bitN b+2*represented id bs)%2 = bitN b := by omega
    have B : low (bitN b+2*represented id bs) = b := by
      unfold low
      rw [M]
      cases b <;> rfl
    rw [E,B,ih]

/-- Off-loan park: selected root, original p (on the outer constructor),
and all other owners survive. There are no duplicate sample/delay fields. -/
private structure BinaryFiveDividePark (k : Nat) where
  counterSuffix : List Cell
  caller : FirstEulerHeld k
  trial : SharedSiteEulerSeat.Park
  roles : TapeRoles
  lane : EulerOrientOutput
  other : WordHead
  markLeft : List EulerExponent.Mark
  markRight : List EulerExponent.Mark
  disc : EraseHead Cell
  form : EraseHead Cell
  innerModulus : WordHead
  base : WordHead
  root : WordHead

private def binaryFiveDividePark (h : BinaryFiveDividerKeep k) : BinaryFiveDividePark k :=
  ⟨h.counterSuffix,h.caller,h.trial,h.roles,h.lane,h.other,h.markLeft,h.markRight,
    h.disc,h.form,h.innerModulus,h.base,h.root⟩

private inductive BinaryFiveDividing (k : Nat) where
  | prior (s : BinaryFiveDividerInlet k)
  | work (keep : BinaryFiveDividePark k) (prime : WordHead) (work : BinaryFiveDivisionWork)

/-- At the actual numerator fence, the next row is already the first
division row. Quotient bits are on the two owned heads; they are not
published as external scheduler/lookup events. -/
private def binaryFiveDividingTick (live : Lanes) :
    BinaryFiveDividing k → BinaryFiveDividing k × List Event
  | s@(.prior (.numerator keep prime left right ⟨.fence,acc,guide⟩)) =>
    match keep.sample.rest,keep.delay.rest with
    | [],[] =>
      let z := binaryFiveDivisionRow ⟨.ready .zero,acc,guide,left,right,keep.sample,keep.delay⟩
      (.work (binaryFiveDividePark keep) prime z.1,[])
    | _,_ => (s,[])
  | .prior s =>
    let z := binaryFiveDividerInletTick live s
    (.prior z.1,z.2)
  | .work keep prime s =>
    (.work keep prime (binaryFiveDivisionRow s).1,[])

private theorem binaryFiveDividing_work (live : Lanes) (keep : BinaryFiveDividePark k)
    (prime : WordHead) (s : BinaryFiveDivisionWork) (j : Nat) :
    execute (binaryFiveDividingTick live) j (.work keep prime s) =
      (.work keep prime (execute binaryFiveDivisionRow j s).1,[]) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [execute.eq_2,binaryFiveDividingTick,ih,List.nil_append]

/-- Exact division from the literal `mounted_binary_five_divider_inlet`
postimage. The original p and selected u stay parked. Each blank quotient
head is now at its right-blank fence with the same w padded quotient bits;
the unchanged numerator is rewound. This is not a framed quotient codec. -/
theorem mounted_binary_five_division_at_inlet (live : Lanes) (park : BinaryFiveSquarePark k)
    (inner base root : WordHead) (z : List Bool) (n p : Nat) (P : p<2^n) (pos : 0<p) :
    let w := z.length
    let m := represented id z
    let cl := ConductorRemainderTape.classify (m%p)
    let keep := binaryFiveDividerKeep park inner base root ⟨[],[]⟩ ⟨[],[]⟩
    let rows := (encode n 0 0 p).map Cell.raw++ .stop::park.site.trialSuffix
    ∃ (out : List Bool) (ds : List Digit),
      out.length=w ∧ ConductorRemainderTape.horner out 0=m/p ∧
      ds.length=n ∧ represented Digit.p ds=p ∧ represented Digit.x ds=m%p ∧
      execute (binaryFiveDividingTick live) (ConductorRemainderTape.cost n w)
        (.prior (.numerator keep park.prime [.start] rows
          ⟨.fence,⟨z.reverse,[]⟩,List.replicate w .stop++[.start]⟩)) =
        (.work (binaryFiveDividePark keep) park.prime
          ⟨.done cl,⟨[],z⟩,[.start],[.start],ds.map Cell.raw++ .stop::park.site.trialSuffix,
            ⟨out.reverse,[]⟩,⟨out.reverse,[]⟩⟩,[]) := by
  intro w m cl keep rows
  let ref : ConductorRemainderTape.Quotient.Work :=
    ⟨ConductorRemainderTape.start n w m p park.site.trialSuffix,[],[],[]⟩
  let src : BinaryFiveDivisionWork :=
    ⟨.ready .zero,⟨z.reverse,[]⟩,List.replicate w .stop++[.start],[.start],rows,⟨[],[]⟩,⟨[],[]⟩⟩
  have E : canonicalBits w m=z := binaryFiveDivisionBits_self z
  have S : binaryFiveDivisionView ref=src := by
    change (⟨.ready .zero,⟨(canonicalBits w m).reverse,[]⟩,
      List.replicate (canonicalBits w m).reverse.length .stop++[.start],
      [.start],rows,⟨[],[]⟩,⟨[],[]⟩⟩ : BinaryFiveDivisionWork) = src
    simp only [E,List.length_reverse,src,w]
  obtain ⟨out,ds,W,Q,D,M,R,F⟩ := ConductorRemainderTape.Quotient.drive_run n w m p
    park.site.trialSuffix [] [] [] (represented_lt id z) P pos
  change execute ConductorRemainderTape.Quotient.drive (ConductorRemainderTape.cost n w) ref = _ at F
  have K := binaryFiveDivisionView_run (ConductorRemainderTape.cost n w) ref
  rw [F,S] at K
  change execute binaryFiveDivisionRow (ConductorRemainderTape.cost n w) src =
    (⟨.done cl,⟨[],canonicalBits w m++[]⟩,[.start],[.start],ds.map Cell.raw++ .stop::park.site.trialSuffix,
       ⟨out.reverse++[],[]⟩,⟨out.reverse++[],[]⟩⟩,out) at K
  rw [E] at K
  simp only [List.append_nil] at K
  refine ⟨out,ds,W,Q,D,M,R,?_⟩
  let j := w*(2*n+3)
  change execute (binaryFiveDividingTick live) (j+1) _ = _
  have J : execute (binaryFiveDividingTick live) (j+1)
      (.prior (.numerator keep park.prime [.start] rows
        ⟨.fence,⟨z.reverse,[]⟩,List.replicate w .stop++[.start]⟩)) =
      (.work (binaryFiveDividePark keep) park.prime (execute binaryFiveDivisionRow (j+1) src).1,[]) := by
    rw [execute.eq_2]
    change execute (binaryFiveDividingTick live) j
        (.work (binaryFiveDividePark keep) park.prime (binaryFiveDivisionRow src).1) = _
    exact (binaryFiveDividing_work live (binaryFiveDividePark keep) park.prime
      (binaryFiveDivisionRow src).1 j).trans (by rfl)
  rw [J]
  change execute binaryFiveDivisionRow (j+1) src = _ at K
  rw [K]

/-- Complete the observed first odd probe on the actual binary run.
This states the physical corrected bit, not a second rational test.
The zero row is a separate terminal observation with Mark unspent. -/
theorem mounted_binary_first_odd_observed_with_next {C k k₀ : Nat}
    (live : Lanes) (held : FirstRetryHeld C k) (site binary : SharedSiteEndpoint.Blank)
    (bits : List Bool) (owner : Held k) (ps : List Bool) (nu p : Nat) [Fact p.Prime]
    (hp : 2<p) (pFit : p<2^nu)
    (view : take held.old = some (owner,⟨ps,canonicalBits nu p⟩,[.start])) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let rejected : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix)
        (RawCandidateLower.frame (canonicalBits w 2)).reverse
    let priorCap := ((((2*w+2)+1)+(2*w+2))+((2*w+2)+1))+
      ((((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 3)+1)+
        (nu+ConductorRemainderTape.cost w nu))
    let ok := decide ((3-p%3)^((3-1)/2)%3=1)
    ∃ (out : BinaryParityLoan C k k₀) (answer : BinaryParityAnswer),
      ChargedSegment (binaryParityTick live) (.prior (.watch (.ready rejected false) binaryOddBoot))
        out [] (priorCap+SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) ∧
      binaryParityAnswer out = some answer ∧
      (match answer with
        | .zero => p%3=0
        | .nonzero bit => p%3≠0 ∧ bit = if p%4=3 then !ok else ok) ∧
      (match answer with
        | .zero =>
          BinaryRefusalReceipt live out site ⟨owner,held.replyPark,held.query,held.cache⟩
            ⟨ps,canonicalBits nu p⟩ binaryOddBoot.euler.residue w stop
            binary.trialSuffix binary.counterSuffix true
        | .nonzero false =>
          BinaryRefusalReceipt live out site ⟨owner,held.replyPark,held.query,held.cache⟩
            ⟨ps,canonicalBits nu p⟩ binaryOddBoot.euler.residue w stop
            binary.trialSuffix binary.counterSuffix false
        | .nonzero true => True) := by
  intro w stop h rejected priorCap ok
  have resetWidth : 2≤w := by dsimp [w,SharedSiteEndpoint.span]; omega
  have endpointLarge : 8≤(2:Nat)^(k₀+2*bits.length+3) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 3≤k₀+2*bits.length+3)
  have resetNext : 3+1<stop := by
    change 3+1<2^(k₀+2*bits.length+3)+1
    omega
  have resetFit : stop<2^w := by
    change 2^(k₀+2*bits.length+3)+1<2^(k₀+2*bits.length+3+1)
    rw [Nat.pow_succ 2 (k₀+2*bits.length+3)]
    omega
  let i := retryPending w 3 stop binary.trialSuffix
  let prime : WordHead := ⟨ps,canonicalBits nu p⟩
  let outer : FirstEulerHeld k := ⟨owner,held.replyPark,held.query,held.cache⟩
  let u := binaryOddBoot.euler
  let m := binaryOddBoot.mark
  let t := binary.counterSuffix
  let park : SharedSiteEulerSeat.Park :=
    ⟨i,.finished true [] [.lower ⟨.done true,(canonicalBits w 3).reverse,[]⟩],
      RawCandidateLower.installed (canonicalBits w 3) [] [],[.start],
      (encode w 0 0 3).map .raw++ .stop::t⟩
  let keep := SharedSiteEulerSeat.SmallReciprocityFeed.carried park
    (ConductorTrialPrimeTape.candidate w 3).reverse u.ports u.residue
  have restoring (rs : List Digit) :
      RawCandidateFirstComposite.State.restoring
        ⟨⟨.gather,keep.raw.past,[]⟩,⟨.gather,(canonicalBits w 3).reverse,[]⟩,
          ⟨.gather,[],keep.aMSB⟩,
          ConductorUniformSignedIngress.Reset.startTwo [.start] (rs.map .raw++ .stop::t),
          keep.counter⟩ =
        .restoring (RawCandidateFirstComposite.restoringAt w 3 stop binary.trialSuffix t rs []
          (ConductorTrialPrimeTape.candidate w 3).reverse) := by
    have past : keep.raw.past = (RawCandidateLower.frame (canonicalBits w 3)).reverse := by
      change (RawCandidateLower.frame (canonicalBits w 3)).reverse++[] = _
      exact List.append_nil _
    rw [past]; rfl
  let cls := ConductorRemainderTape.classify (p%3)
  let saved (rows : List Digit) := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime [.start] rows t
  let feed (rows : List Digit) : SuccessorFeed C k k₀ := .feed m outer (.work keep (saved rows))
  let step := binaryParityTick (C:=C) (k:=k) (k₀:=k₀) live
  obtain ⟨rows,L,M,R,_,real⟩ :=
    mounted_binary_first_odd_residue (k₀:=k₀) live held site binary bits owner ps nu p pFit view
  have P : ChargedSegment (binaryOddAdmissionTick live) (.watch (.ready rejected false) binaryOddBoot)
      (.admitted site (feed rows)) [] priorCap := real
  have A := binaryParity_lift_binary live P
  by_cases Z : p%3=0
  · have classZero : cls = .zero := (ConductorRemainderTape.classify_zero _).mpr Z
    let out : BinaryParityLoan C k k₀ := .running site none (.waiting outer m (.zero keep (saved rows)))
    have row : step (.prior (.admitted site (feed rows))) = (out,[]) := by
      simp only [step,binaryParityTick,feed,binaryParityView,follow,saved,
        SharedSiteEulerSeat.SmallReciprocityEuler.saved,classZero,loanStep,
        SharedSiteEulerSeat.SmallReciprocityEuler.tick,out]
    have B : ChargedSegment step (.prior (.admitted site (feed rows))) out []
        (SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) :=
      ⟨1,by unfold SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget; omega,
        by simp only [execute.eq_2,row,execute.eq_1,List.nil_append]⟩
    let s := binaryZeroRestore outer m keep (saved rows) (canonicalBits w 3).reverse
    have I : binaryRefusalIn out = some (site,s) := rfl
    have T : s.trial = .restoring (RawCandidateFirstComposite.restoringAt w 3 stop
        binary.trialSuffix t rows [] (ConductorTrialPrimeTape.candidate w 3).reverse) :=
      restoring rows
    have S : binaryRefusalScratch s := ⟨rfl,Or.inl rfl⟩
    have U := binaryRefusalRelease_at (C:=C) (k₀:=k₀) s w 3 stop binary.trialSuffix t
      rows L resetWidth resetNext resetFit T S
    exact ⟨out,.zero,A.join B,rfl,Z,
      ⟨s,I,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,binaryRefusal_to_release live out site s _ _ I U⟩⟩
  · have wide : 3≤w := by dsimp [w,SharedSiteEndpoint.span]; omega
    have pow : 8≤(2:Nat)^w := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) wide
    have fit : 3<2^w := by omega
    have wideP : 2≤nu := by
      by_contra small
      have S : nu=0 ∨ nu=1 := by omega
      rcases S with rfl | rfl <;> norm_num at pFit <;> omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le wideP
    have N : nu=v+2 := by omega
    let b := low p
    let c := low (p/2)
    let bs := canonicalBits v (p/2/2)
    have word : prime = ⟨ps,b::c::bs⟩ := by
      change WordHead.mk ps (canonicalBits nu p) = _
      rw [N]
      refine congrArg (WordHead.mk ps) ?_
      change low p :: low (p/2) :: _ = _
      simp only [b,c,bs,Nat.zero_div,canonicalBits]
    have pOdd : p%2=1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    have pTag : c=decide (p%4=3) := by
      apply Bool.eq_iff_iff.mpr
      change decide ((p/2)%2=1) = true ↔ decide (p%4=3) = true
      simp only [decide_eq_true_eq]
      omega
    obtain ⟨d,e,es,J⟩ : ∃ d e es, rows=d::e::es := by
      cases rows with
      | nil => simp at L; omega
      | cons d ds =>
        cases ds with
        | nil => simp at L; omega
        | cons e es => exact ⟨d,e,es,rfl⟩
    subst rows
    have aTag : e.p = true := by
      change bitN d.p + 2*(bitN e.p + 2*represented Digit.p es) = 3 at M
      cases E : e.p with
      | true => rfl
      | false => cases D : d.p <;> simp [D,E,bitN] at M <;> omega
    have noZero : cls≠.zero := fun E => Z ((ConductorRemainderTape.classify_zero _).mp E)
    let prime' : WordHead := ⟨ps,b::c::bs⟩
    let saved' := SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime' [.start] (d::e::es) t
    let feed' : SuccessorFeed C k k₀ := .feed m outer (.work keep saved')
    have same : feed (d::e::es) = feed' := by
      change SuccessorFeed.feed m outer (.work keep
        (SharedSiteEulerSeat.SmallReciprocityEuler.saved cls prime [.start] (d::e::es) t)) = _
      rw [word]
    rw [same] at A
    have ports : keep.ports = EulerInit.ports .abc [] [] [] [] [] [] [] [] := rfl
    obtain ⟨before,after,ml,mr,g,capB,pre,first,last⟩ :=
      mounted_saved_marked_verdict (C:=C) (k₀:=k₀) live outer m keep .abc w p 3 ps b c bs [.start]
        d e es t [] [] [] [] [] [] [] ports rfl L M R fit (by decide) (by decide) Z
    let siteBit := SharedSiteEulerSeat.SmallReciprocityEuler.corrected (c || e.p) ok
    let native : Native := .ready (SharedSiteEulerSeat.SmallReciprocityEuler.parked keep prime' [.start])
      siteBit ml mr g ⟨[],canonicalBits w (3-p%3)⟩ ⟨canonicalBits w (3/2)++[],[]⟩
      [.start] ((d::e::es).map .raw++ .stop::t)
    have full : ChargedSegment (loanStep (C:=C) (k₀:=k₀) live) (follow feed')
        (.issued outer native) [] (SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) :=
      ⟨before+1+after,capB,join_empty (loanStep live) (join_empty (loanStep live) pre first) last⟩
    have B := binaryParity_lift_issued live site m outer keep cls ps b c bs d e es t native _ noZero full
    let out : BinaryParityLoan C k k₀ := .running site (some c) (.issued outer native)
    let bit := if c then siteBit else !siteBit
    have obs : bit = if p%4=3 then !ok else ok := by
      by_cases P : p%4=3 <;> simp [bit,siteBit,aTag,pTag,P,SharedSiteEulerSeat.SmallReciprocityEuler.corrected]
    refine ⟨out,.nonzero bit,A.join B,rfl,⟨Z,obs⟩,?_⟩
    cases E : bit with
    | true => trivial
    | false =>
      let s := atFalse outer (SharedSiteEulerSeat.SmallReciprocityEuler.parked keep prime' [.start])
        (canonicalBits w 3).reverse ml mr g ⟨[],canonicalBits w (3-p%3)⟩
        ⟨canonicalBits w (3/2)++[],[]⟩ [.start] ((d::e::es).map .raw++ .stop::t)
      have rejectedBit : (if c then siteBit else !siteBit) = false := E
      have I : binaryRefusalIn out = some (site,s) := by
        simp only [out,native,binaryRefusalIn,rejectedBit,Bool.false_eq_true,ite_false,
          SharedSiteEulerSeat.SmallReciprocityEuler.parked,keep,
          SharedSiteEulerSeat.SmallReciprocityFeed.carried,park,RawCandidateLower.installed,s]
      have T : s.trial = .restoring (RawCandidateFirstComposite.restoringAt w 3 stop
          binary.trialSuffix t (d::e::es) [] (ConductorTrialPrimeTape.candidate w 3).reverse) :=
        restoring (d::e::es)
      have S : binaryRefusalScratch s := by
        refine ⟨⟨rfl,?_⟩,Or.inr rfl⟩
        intro j
        fin_cases j <;> rfl
      have U := binaryRefusalRelease_at (C:=C) (k₀:=k₀) s w 3 stop binary.trialSuffix t
        (d::e::es) L resetWidth resetNext resetFit T S
      refine ⟨s,I,rfl,word.symm,rfl,rfl,?_,binaryRefusal_to_release live out site s _ _ I U⟩
      intro impossible
      cases impossible

/-- The earlier observation-only interface is a projection of the
same run, with no reset or author charged by this theorem. -/
theorem mounted_binary_first_odd_observed {C k k₀ : Nat}
    (live : Lanes) (held : FirstRetryHeld C k) (site binary : SharedSiteEndpoint.Blank)
    (bits : List Bool) (owner : Held k) (ps : List Bool) (nu p : Nat) [Fact p.Prime]
    (hp : 2<p) (pFit : p<2^nu)
    (view : take held.old = some (owner,⟨ps,canonicalBits nu p⟩,[.start])) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let rejected : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix)
        (RawCandidateLower.frame (canonicalBits w 2)).reverse
    let priorCap := ((((2*w+2)+1)+(2*w+2))+((2*w+2)+1))+
      ((((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 3)+1)+
        (nu+ConductorRemainderTape.cost w nu))
    let ok := decide ((3-p%3)^((3-1)/2)%3=1)
    ∃ (out : BinaryParityLoan C k k₀) (answer : BinaryParityAnswer),
      ChargedSegment (binaryParityTick live) (.prior (.watch (.ready rejected false) binaryOddBoot))
        out [] (priorCap+SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) ∧
      binaryParityAnswer out = some answer ∧
      (match answer with
        | .zero => p%3=0
        | .nonzero bit => p%3≠0 ∧ bit = if p%4=3 then !ok else ok) := by
  intro _ _ _ _ _ _
  obtain ⟨out,answer,trace,seen,reading,_⟩ :=
    mounted_binary_first_odd_observed_with_next (k₀:=k₀) live held site binary bits owner ps nu p
      hp pFit view
  exact ⟨out,answer,trace,seen,reading⟩

/-- Mathematical interpretation of the original odd probe's two kinds
of observed reply. The receipt and all native rows are unchanged. -/
def BinaryOddMeaning : Prop :=
  ∀ p : Nat, p.Prime → 2 < p →
    (p % 3 = 0 → p = 3 ∧ ¬ PrimeFieldFactorization.RationalNonsquare.eligible p 3) ∧
    ∀ bit : Bool, p % 3 ≠ 0 →
      bit = (if p%4=3 then !(decide ((3-p%3)^((3-1)/2)%3=1))
        else decide ((3-p%3)^((3-1)/2)%3=1)) →
      (bit = true ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 3)

/-- Attach the semantic interpretation to the already observed bit.
The zero branch remains a tagged zero and never uses a complemented bit. -/
theorem mounted_binary_first_odd_observed_using (meaning : BinaryOddMeaning) {C k k₀ : Nat}
    (live : Lanes) (held : FirstRetryHeld C k) (site binary : SharedSiteEndpoint.Blank)
    (bits : List Bool) (owner : Held k) (ps : List Bool) (nu p : Nat) [Fact p.Prime]
    (hp : 2<p) (pFit : p<2^nu)
    (view : take held.old = some (owner,⟨ps,canonicalBits nu p⟩,[.start])) :
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let rejected : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix)
        (RawCandidateLower.frame (canonicalBits w 2)).reverse
    let priorCap := ((((2*w+2)+1)+(2*w+2))+((2*w+2)+1))+
      ((((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 3)+1)+
        (nu+ConductorRemainderTape.cost w nu))
    let ok := decide ((3-p%3)^((3-1)/2)%3=1)
    ∃ (out : BinaryParityLoan C k k₀) (answer : BinaryParityAnswer),
      ChargedSegment (binaryParityTick live) (.prior (.watch (.ready rejected false) binaryOddBoot))
        out [] (priorCap+SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) ∧
      binaryParityAnswer out = some answer ∧
      (match answer with
        | .zero => p%3=0
        | .nonzero bit => p%3≠0 ∧ bit = if p%4=3 then !ok else ok) ∧
      (match answer with
        | .zero => p=3 ∧ ¬ PrimeFieldFactorization.RationalNonsquare.eligible p 3
        | .nonzero bit => bit=true ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 3) := by
  intro _ _ _ _ _ _
  obtain ⟨out,answer,trace,seen,reading⟩ :=
    mounted_binary_first_odd_observed (k₀:=k₀) live held site binary bits owner ps nu p hp pFit view
  have spec := meaning p (Fact.out : p.Prime) hp
  refine ⟨out,answer,trace,seen,reading,?_⟩
  cases answer with
  | zero => exact spec.1 reading
  | nonzero bit => exact spec.2 bit reading.1 reading.2

/-- Start at the already issued candidate-2 frame. Its actual readout
selects either the existing two-ready stop or the old false-two path
to the observed odd reply. Only the literal earlier false reply is
used for firstness; the endpoint author is outside this clock. -/
theorem mounted_binary_first_odd_firstness_using (twoMeaning : BinaryTwoMeaning)
    (oddMeaning : BinaryOddMeaning) {C k k₀ p : Nat} [Fact p.Prime] (hp : 2<p)
    (live : Lanes) (wire : WordHead) (r : Row) (out : PackedHead) (owner : Lanes)
    (degree : UnaryIndexTape.State) (bits : List Bool) (z : WiredSchoolbookState k (Fin 6))
    (park : PredicateStream.Stream) (q cache : SearchTape.Head) (site binary : SharedSiteEndpoint.Blank)
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (H : PublicHigherDerivativeRoute.Origin pre lead e r) :
    let old := measuredGate (C:=C) wire r out owner degree (UnaryIndexTape.ready [] bits) z
    let w := SharedSiteEndpoint.span k₀ bits.length
    let stop := SharedSiteEndpoint.bound k₀ bits.length+1
    let held : FirstRetryHeld C k := ⟨old,park,q,cache⟩
    let h : BinaryNonsquareHold C k :=
      ⟨held,site,⟨[.start],RawCandidateCounter.rowsAt w 4 binary.counterSuffix⟩⟩
    let inlet : BinaryNonsquareAdmission C k k₀ :=
      .issued h (retryPending w 2 stop binary.trialSuffix)
        (RawCandidateLower.frame (canonicalBits w 2)).reverse
    let start : BinaryParityLoan C k k₀ := .prior (.watch (.start inlet) binaryOddBoot)
    let nu := PublicNonmonicPowerIngress.mountedWidth p
    let priorCap := ((((2*w+2)+1)+(2*w+2))+((2*w+2)+1))+
      ((((2*w+4)+(w+1)+ConductorTrialPrimeTape.budget w 3)+1)+
        (nu+ConductorRemainderTape.cost w nu))
    ∃ hit : Bool, (hit=true ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 2) ∧
      (match hit with
        | true => ChargedSegment (binaryParityTick live) start
            (.prior (.watch (.ready inlet true) binaryOddBoot)) [] 4
        | false =>
          ∃ (outcome : BinaryParityLoan C k k₀) (answer : BinaryParityAnswer),
            ChargedSegment (binaryParityTick live) start outcome []
              (4+(priorCap+SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3)) ∧
            binaryParityAnswer outcome = some answer ∧
            3 < stop ∧
            (∀ a : Nat, 2≤a → a<3 → ¬ PrimeFieldFactorization.RationalNonsquare.eligible p a) ∧
            (match answer with
              | .zero => p=3 ∧ ¬ PrimeFieldFactorization.RationalNonsquare.eligible p 3
              | .nonzero bit => bit=true ↔ PrimeFieldFactorization.RationalNonsquare.eligible p 3)) := by
  intro old w stop held h inlet start nu priorCap
  obtain ⟨hit,E,two⟩ :=
    (mounted_binary_nonsquare_two_using (C:=C) (k₀:=k₀) twoMeaning hp wire r out owner degree
      bits z park q cache site binary pre lead e H).2
  let watch (x : BinaryTwoProbe C k k₀) : BinaryOddAdmission C k k₀ := .watch x binaryOddBoot
  let step := binaryOddAdmissionTick (C:=C) (k:=k) (k₀:=k₀) live
  have idle (x : BinaryTwoProbe C k k₀) (F : binaryOddFrameFence x = true) :
      (binaryTwoProbeTick x).1 = x := by
    cases x <;> first | rfl | cases F
  have go (x : BinaryTwoProbe C k k₀) (F : binaryOddFrameFence x = false) :
      step (watch x) = (watch (binaryTwoProbeTick x).1,[]) := by
    cases x <;> first | rfl | cases F
  have exactTwo : (execute binaryTwoProbeTick 4 (.start inlet)).1 = .ready inlet hit :=
    congrArg Prod.fst E
  have A : ChargedSegment (binaryParityTick live) start (.prior (watch (.ready inlet hit))) [] 4 :=
    binaryParity_lift_binary live (retry_before step binaryTwoProbeTick binaryOddFrameFence
      watch idle go (.start inlet) (.ready inlet hit) 4 exactTwo)
  refine ⟨hit,two,?_⟩
  cases hit with
  | true => exact A
  | false =>
    let hrow := hold wire r out owner degree (UnaryIndexTape.ready [] bits) z
    have modulus := (PublicHigherDerivativeRoute.origin_reads pre lead e r H).1
    have guide : r.frame.left = [.start] := by
      obtain ⟨lay,last,master,rfl,_,_,_⟩ := H
      rfl
    have view : take held.old = some (hrow,⟨[],canonicalBits nu p⟩,[.start]) := by
      change some (hrow,r.frame.modulus,r.frame.left) = _
      rw [modulus,guide]
    obtain ⟨outcome,answer,B,seen,_reading,meaning⟩ :=
      mounted_binary_first_odd_observed_using (k₀:=k₀) oddMeaning live held site binary bits hrow []
        nu p hp (PublicNonmonicPowerIngress.mountedWidth_fits p) view
    have R : ChargedSegment (binaryParityTick live) (.prior (watch (.ready inlet false))) outcome []
        (priorCap+SharedSiteEulerSeat.SmallReciprocityEuler.suffixBudget w 3) := B
    refine ⟨outcome,answer,A.join R,seen,?_,?_,meaning⟩
    · have pow : 4 ≤ (2:Nat)^(k₀+2*bits.length+3) :=
        Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : 2≤k₀+2*bits.length+3)
      change 3 < 2^(k₀+2*bits.length+3)+1
      omega
    · intro a lo hi accept
      have J : a=2 := by omega
      subst a
      exact Bool.false_ne_true (two.mpr accept)

end CorrectedSmallRefusal.SuccessorMarkLoan

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup
