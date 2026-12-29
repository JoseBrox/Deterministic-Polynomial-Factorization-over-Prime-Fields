import PrimeFieldFactorization.SetupSharedSiteEulerSeat

namespace PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler

open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape

/-- Only disjoint owners remain here after the Euler ports are loaned. -/
structure Parked where
  counter : Counter
  gate : ConductorGateTape.State
  raw : RawCandidateLower.Cursor
  aMSB : List Bool
  unused : BlankLeft
  prime : WordHead
  guide : List Cell

def parked (h : SmallReciprocityFeed.Held) (p : WordHead) (g : List Cell) : Parked :=
  ⟨h.counter,h.gate,h.raw,h.aMSB,h.unused,p,g⟩

def corrected (flip ok : Bool) : Bool := if flip then !ok else ok

/-- The exponentizer owns its Mark tape until the original resume row.
After that row the same tape is separately parked, not recreated. -/
inductive FormMark where
  | pending
  | stored (left right : List EulerExponent.Mark)

private def takeMark (m : FormMark) : EulerExponent.State → FormMark
  | .forming w _ => if w.m = .ready then .stored w.left w.right else m
  | _ => m

inductive State where
  | inlet (s : SmallReciprocityFeed.State)
  | high (h : SmallReciprocityFeed.Held) (s : SmallReciprocityFeed.Work)
  | native (h : Parked) (flip : Bool) (mark : FormMark) (s : EulerExponent.State)
  | ready (h : Parked) (accept : Bool) (markLeft markRight : List EulerExponent.Mark)
      (f : CycleFrame) (base exp : WordHead) (sourceLeft sourceRight : List Cell)
  | zero (h : SmallReciprocityFeed.Held) (s : SmallReciprocityFeed.Work)
  | bad (h : SmallReciprocityFeed.Held) (s : SmallReciprocityFeed.Work)

private def runAt (h : Parked) (flip : Bool) (m : FormMark) : EulerExponent.State → State
  | .running (.done ok f b e) l r =>
    match m with
    | .stored ml mr => .ready h (corrected flip ok) ml mr f b e l r
    | .pending => .native h flip m (.running (.done ok f b e) l r)
  | s => .native h flip m s

private def entered (h : SmallReciprocityFeed.Held) (r : SmallReciprocityFeed.RState) :
    EulerExponent.State :=
  .old (.initialization (EulerInit.residueEntry r h.ports) h.ports.inactive)

/-- Two nonzero local rows advance the actual p and a-column heads then
sample bit one while restoring both. Next run the original saved-residue
Euler engine. Its terminal row latches the corrected sign; its events
remain internal. Neither the old guide nor a's unspent MSB word moves. -/
def tick : State → State × List Bool
  | .inlet (.work h s) =>
    match s.small.mode with
    | .done .zero => (.zero h s,[])
    | .done _ =>
      match s.prime.rest,s.small.right with
      | b::bs,.raw d::ds =>
        let t := {s.small with left := .raw d::s.small.left, right := ds}
        (.high h ⟨s.prime.advance b bs,s.guide,t⟩,[])
      | _,_ => (.bad h s,[])
    | _ => (.bad h s,[])
  | .high h s =>
    match s.prime.past,s.prime.rest,s.small.left,s.small.right with
    | b::bp,c::cs,.raw d::l,.raw e::es =>
      let p : WordHead := ⟨bp,b::c::cs⟩
      let r := {s.small with left := l, right := .raw d::.raw e::es}
      (runAt (parked h p s.guide) (c || e.p) .pending (entered h r),[])
    | _,_,_,_ => (.bad h s,[])
  | .native h flip m s => (runAt h flip (takeMark m s) (EulerExponent.control s).1,[])
  | s => (s,[])

private theorem tick_runAt (h : Parked) (flip : Bool) (m : FormMark)
    (s : EulerExponent.State) :
    tick (runAt h flip m s) = (runAt h flip (takeMark m s) (EulerExponent.control s).1,[]) := by
  cases s with
  | old | forming => rfl
  | running s l r => cases s <;> cases m <;> rfl

private def markOwned (m : FormMark) : EulerExponent.State → Prop
  | .running _ _ _ => ∃ (l r : List EulerExponent.Mark), m = .stored l r
  | _ => True

private theorem markOwned_step (m : FormMark) (s : EulerExponent.State)
    (H : markOwned m s) : markOwned (takeMark m s) (EulerExponent.control s).1 := by
  cases s with
  | old s =>
    cases s with
    | reduction | initialization | refused => trivial
    | evaluation e l r =>
      cases e with
      | low | high | done => trivial
      | power q =>
        cases q with
        | scan f b e =>
          by_cases E : e.rest.isEmpty = true <;>
            simp [EulerExponent.control,markOwned,E]
        | prepare | multiply | done => trivial
  | forming w c =>
    by_cases E : w.m = .ready <;> simp [takeMark,EulerExponent.control,markOwned,E]
  | running e l r => exact H

private theorem runAt_execute (n : Nat) (h : Parked) (flip : Bool) (m : FormMark)
    (s : EulerExponent.State) (H : markOwned m s) :
    ∃ z, execute tick n (runAt h flip m s) =
      (runAt h flip z (execute EulerExponent.control n s).1,[]) ∧
      markOwned z (execute EulerExponent.control n s).1 := by
  induction n generalizing m s with
  | zero => exact ⟨m,rfl,H⟩
  | succ n ih =>
    obtain ⟨z,K,Own⟩ := ih (takeMark m s) (EulerExponent.control s).1 (markOwned_step m s H)
    refine ⟨z,?_,?_⟩
    · simp only [execute.eq_2,tick_runAt,K,List.nil_append]
    · rw [execute.eq_2]
      exact Own

def saved (cls : SmallReciprocityFeed.Class) (prime : WordHead) (guide : List Cell)
    (rows : List Digit) (tail : List Cell) : SmallReciprocityFeed.Work :=
  ⟨prime,guide,⟨.done cls,[],[.start],rows.map .raw++ .stop::tail⟩⟩

private theorem two_local_rows (h : SmallReciprocityFeed.Held) (cls : SmallReciprocityFeed.Class)
    (bp : List Bool) (b c : Bool) (bs : List Bool) (g : List Cell)
    (d e : Digit) (es : List Digit) (tail : List Cell) (nz : cls ≠ .zero) :
    let p : WordHead := ⟨bp,b::c::bs⟩
    let s := saved cls p g (d::e::es) tail
    execute tick 2 (.inlet (.work h s)) =
      (runAt (parked h p g) (c || e.p) .pending (entered h s.small),[]) := by
  cases cls with
  | zero => exact (nz rfl).elim
  | one | other => rfl

/-- True zero does not sample a tag or loan any arithmetic ports. -/
theorem mounted_saved_zero (h : SmallReciprocityFeed.Held) (prime : WordHead) (g : List Cell)
    (rows : List Digit) (tail : List Cell) :
    let s := saved .zero prime g rows tail
    execute tick 1 (.inlet (.work h s)) = (.zero h s,[]) := rfl

def suffixBudget (w a : Nat) : Nat :=
  2+((EulerInit.remountCost w+1)+(1+(EulerExponent.cost w+1))+
    (ResultReissue.powerBudget w (canonicalBits w (a/2)).reverse+(w+2)))

/-- The nonzero suffix consumes the actual saved rows. The supplied
content proofs are projections of the checked Feed receipt. -/
theorem mounted_saved_nonzero (h : SmallReciprocityFeed.Held) (role : TapeRoles)
    (w p a : Nat) (bp : List Bool) (b c : Bool) (bs : List Bool) (g : List Cell)
    (d e : Digit) (es : List Digit) (tail : List Cell)
    (pa py po pm seen basePast expPast : List Bool)
    (ports : h.ports = EulerInit.ports role pa py po pm seen basePast expPast [])
    (wl : (d::e::es).length=w) (mv : represented Digit.p (d::e::es)=a)
    (rv : represented Digit.x (d::e::es)=p%a)
    (aFit : a<2^w) (aBig : 2<a) (aOdd : a%2=1) (nz : p%a≠0) :
    let prime : WordHead := ⟨bp,b::c::bs⟩
    let s := saved (ConductorRemainderTape.classify (p%a)) prime g (d::e::es) tail
    let ok := decide ((a-p%a)^((a-1)/2)%a=1)
    ∃ (ml mr : List EulerExponent.Mark) (f : CycleFrame),
      ChargedSegment tick (.inlet (.work h s))
      (.ready (parked h prime g) (corrected (c || e.p) ok) ml mr f
        ⟨basePast,canonicalBits w (a-p%a)⟩
        ⟨canonicalBits w (a/2)++expPast,[]⟩
        [.start] ((d::e::es).map .raw++ .stop::tail)) [] (suffixBudget w a) := by
  intro prime s ok
  have ncls : ConductorRemainderTape.classify (p%a) ≠ .zero :=
    fun z => nz ((ConductorRemainderTape.classify_zero _).mp z)
  have A : ChargedSegment tick (.inlet (.work h s))
      (runAt (parked h prime g) (c || e.p) .pending (entered h s.small)) [] 2 :=
    ⟨2,Nat.le_refl _,two_local_rows h _ bp b c bs g d e es tail ncls⟩
  let k₀ := (EulerInit.remountCost w+1)+(1+(EulerExponent.cost w+1))+
    (ResultReissue.powerBudget w (canonicalBits w (a/2)).reverse+(w+2))
  obtain ⟨f,_,k,hk,E⟩ := EulerExponent.live_saved_residue role w a p (d::e::es) tail
    pa py po pm seen basePast expPast wl mv rv aFit aBig aOdd nz
  have inlet : entered h s.small =
      .old (.initialization (EulerInit.start (d::e::es) tail basePast pm pa py)
        (EulerInit.ports role pa py po pm seen basePast expPast []).inactive) := by
    rw [entered,ports] <;> rfl
  have endNative : (execute EulerExponent.control k (entered h s.small)).1 =
      .running (.done ok f ⟨basePast,canonicalBits w (a-p%a)⟩
        ⟨canonicalBits w (a/2)++expPast,[]⟩)
        [.start] ((d::e::es).map .raw++ .stop::tail) := by
    rw [inlet]
    simpa only [List.reverse_reverse] using congrArg Prod.fst E
  obtain ⟨mark,T,Own⟩ := runAt_execute k (parked h prime g) (c || e.p) .pending
    (entered h s.small) True.intro
  rw [endNative] at T Own
  obtain ⟨ml,mr,Q⟩ := Own
  rw [Q] at T
  have B : ChargedSegment tick (runAt (parked h prime g) (c || e.p) .pending (entered h s.small))
      (.ready (parked h prime g) (corrected (c || e.p) ok) ml mr f
        ⟨basePast,canonicalBits w (a-p%a)⟩
        ⟨canonicalBits w (a/2)++expPast,[]⟩
        [.start] ((d::e::es).map .raw++ .stop::tail)) [] k₀ :=
    ⟨k,hk,T⟩
  exact ⟨ml,mr,f,A.join B⟩

end PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler
