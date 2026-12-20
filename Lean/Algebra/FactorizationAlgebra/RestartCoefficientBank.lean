import Mathlib.Data.Fin.VecNotation
import PrimeFieldFactorization.ReusableWorkspaceSeed
import FactorizationAlgebra.TwoRawCoefficientQueries

namespace PrimeFieldTapeLedger.ReducedAddTape

private def startWord (w : WordHead) : EraseHead Bool := ⟨.gather,w.past,w.rest⟩
private def startPacket (w : PackedHead) : EraseHead PackedCell := ⟨.gather,w.past,w.rest⟩

/-- Name the actual old work heads. Slots 2 and 5 are roles for the next
query's accumulator and modulus, and slot 0 is its active binary counter.
The three physical multiplier data tapes are kept in physical order. -/
def wipeRecoveredBank (r : CoefficientRecovery) (b : RetiredCoeffBank) : WorkWipe :=
  ⟨![startWord b.counter, startWord b.seek,
      startWord b.frame.tapes.t0, startWord b.frame.tapes.t1, startWord b.frame.tapes.t2,
      startWord b.frame.modulus, startWord b.frame.multiplier, startWord b.packed.selector,
      startWord r.result],
    ![startPacket b.asc, startPacket b.desc, startPacket b.packed.streamX, startPacket b.packed.streamY],
    ⟨.gather,b.frame.left,b.frame.here⟩⟩

private def WorkWipe.putQuery (b : WorkWipe) (q : EraseHead Bool) : WorkWipe :=
  {b with words := fun i => if i = 0 then q else b.words i}

private theorem setQuery (b : WorkWipe) (q : EraseHead Bool) :
    (b.putQuery q).words 0 = q := by simp [WorkWipe.putQuery]

private theorem setQueryTwice (b : WorkWipe) (q u : EraseHead Bool) :
    (b.putQuery q).putQuery u = b.putQuery u := by
  have E : ((b.putQuery q).putQuery u).words = (b.putQuery u).words := by
    funext i
    by_cases H : i = 0 <;> simp [WorkWipe.putQuery,H]
  change WorkWipe.mk ((b.putQuery q).putQuery u).words b.packets b.work =
    WorkWipe.mk (b.putQuery u).words b.packets b.work
  rw [E]

inductive RestartPhase where
  | reset | copy | rewind | ready | exhausted

structure CoeffRestart where
  phase : RestartPhase
  workspace : WorkspaceReset
  requests : PackedHead

/-- Requests are contiguous delimiter-terminated binary words. Copy the
next word into the *old* now-erased counter slot, advancing the single
request head. Rewind only the counter, never the request input. -/
def coeffRestartTick (s : CoeffRestart) : CoeffRestart × List Bool :=
  match s.phase with
  | .reset =>
    match s.workspace.phase with
    | .ready => ({s with phase := .copy},[])
    | _ => ({s with workspace := (workspaceResetTick s.workspace).1},[])
  | .copy =>
    match s.requests.rest with
    | .data b::bs =>
      let q := s.workspace.bank.words 0
      ({s with requests := ⟨.data b::s.requests.past,bs⟩, workspace :=
        {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,b::q.past,[]⟩}},[])
    | .sep::bs => ({s with phase := .rewind,requests := ⟨.sep::s.requests.past,bs⟩},[])
    | [] => ({s with phase := .exhausted},[])
  | .rewind =>
    match (s.workspace.bank.words 0).past with
    | b::bs =>
      ({s with workspace := {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,bs,b::(s.workspace.bank.words 0).rest⟩}},[])
    | [] => ({s with phase := .ready},[])
  | .ready | .exhausted => (s,[])

private theorem loadQuery (s : CoeffRestart) (bits pre : List Bool) (qs rs : List PackedCell) :
    execute coeffRestartTick (bits.length+1)
      {s with phase := .copy,requests := ⟨qs,packet bits++rs⟩, workspace :=
        {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,pre,[]⟩}} =
      ({s with phase := .rewind,requests := ⟨(packet bits).reverse++qs,rs⟩, workspace :=
        {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,bits.reverse++pre,[]⟩}},[]) := by
  induction bits generalizing pre qs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [packet,List.map_cons,List.cons_append,coeffRestartTick,setQuery,setQueryTwice]
    have H := ih (b::pre) (PackedCell.data b::qs)
    simp only [packet] at H
    rw [H]
    simp [List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem rewindQuery (s : CoeffRestart) (ps rs : List Bool) :
    execute coeffRestartTick (ps.length+1)
      {s with phase := .rewind,workspace := {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,ps,rs⟩}} =
      ({s with phase := .ready,workspace := {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,[],ps.reverse++rs⟩}},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [coeffRestartTick,setQuery,setQueryTwice,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem readQuery (s : CoeffRestart) (bits : List Bool) (qs rs : List PackedCell) :
    execute coeffRestartTick (2*bits.length+2)
      {s with phase := .copy,requests := ⟨qs,packet bits++rs⟩, workspace :=
        {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,[],[]⟩}} =
      ({s with phase := .ready,requests := ⟨(packet bits).reverse++qs,rs⟩, workspace :=
        {s.workspace with bank := s.workspace.bank.putQuery ⟨.ready,[],bits⟩}},[]) := by
  rw [show 2*bits.length+2 = (bits.length+1)+(bits.length+1) by omega,execute_add,loadQuery]
  dsimp only
  simp only [List.append_nil]
  have H := rewindQuery {s with requests := ⟨(packet bits).reverse++qs,rs⟩} bits.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  rw [H]
  rfl

private theorem toRead (s : CoeffRestart) (k : Nat)
    (h : (execute workspaceResetTick k s.workspace).1.phase = .ready) :
    ∃ j ≤ k+1, execute coeffRestartTick j {s with phase := .reset} =
      ({s with phase := .copy,workspace := (execute workspaceResetTick k s.workspace).1},[]) := by
  induction k generalizing s with
  | zero =>
    have H : s.workspace.phase = .ready := h
    exact ⟨1,by omega,by simp [execute,coeffRestartTick,H]⟩
  | succ k ih =>
    cases e : s.workspace.phase with
    | ready =>
      have idle (i : Nat) : execute workspaceResetTick i s.workspace = (s.workspace,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,workspaceResetTick,e,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [idle]
      simp [execute,coeffRestartTick,e]
    | wiping | load | rewind =>
      have P : (execute workspaceResetTick k (workspaceResetTick s.workspace).1).1.phase = .ready := by
        rw [execute.eq_2] at h; exact h
      obtain ⟨j,hj,H⟩ := ih {s with workspace := (workspaceResetTick s.workspace).1} P
      refine ⟨j+1,by omega,?_⟩
      rw [execute.eq_2,execute.eq_2]
      simp only [coeffRestartTick,e]
      dsimp only at H
      rw [H]
      rfl

/-- Start a reset from a genuinely retired physical work bank. The shared
raw source heads, sink and request cursor are kept outside the wipe. -/
def restartFrom (r : CoefficientRecovery) (b : RetiredCoeffBank) (master : WordHead)
    (requests : PackedHead) : CoeffRestart :=
  ⟨.reset,⟨.wiping,wipeRecoveredBank r b,master,r.sourceX,r.sourceY,r.sink⟩,requests⟩

def readyAsRaw (s : CoeffRestart) : RawQueryState :=
  let w := s.workspace.bank
  .left ⟨.start,s.workspace.sourceX,⟨(w.words 5).past,(w.words 5).rest⟩,
      ⟨(w.packets 0).past,(w.packets 0).rest⟩⟩ s.workspace.sourceY
      ⟨(w.words 0).past,(w.words 0).rest⟩ ⟨(w.words 2).past,(w.words 2).rest⟩

private theorem zeroCanonical (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: canonicalBits n 0 = List.replicate (n+1) false
    rw [ih,List.replicate_succ]

private theorem initiallyBlank (src : List Bool) :
    ((WorkWipe.clean.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩).putQuery
      ⟨.ready,[],[]⟩) =
    WorkWipe.clean.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩ := by
  let w := WorkWipe.clean.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩
  have E : (w.putQuery ⟨.ready,[],[]⟩).words = w.words := by
    funext i
    by_cases e : i = 0
    · subst i; rfl
    · simp [WorkWipe.putQuery,e]
  change WorkWipe.mk (w.putQuery ⟨.ready,[],[]⟩).words w.packets w.work = _
  rw [E]

/-- Paid single-bank reuse seam. The real old heads are erased and seeded;
one real delimiter-terminated request is removed from the common query
stream and is copied into the same active binary counter. The result is
exactly the existing raw-query input, while the master, originals, and
shared output survive. No additional work bank is mounted. -/
theorem reuseCoefficientBank (r : CoefficientRecovery) (b : RetiredCoeffBank) (x y src bits : List Bool)
    (pre post : List PackedCell) (hx : r.sourceX = ⟨[],x⟩) (hy : r.sourceY = ⟨[],y⟩) :
    ∃ steps state,
      steps ≤ wipeCap (wipeRecoveredBank r b)+2*src.length+2*bits.length+6 ∧
      execute coeffRestartTick steps (restartFrom r b ⟨[],src⟩ ⟨pre,packet bits++post⟩) = (state,[]) ∧
      state.phase = .ready ∧ state.workspace.master = ⟨[],src⟩ ∧
      state.workspace.sink = r.sink ∧ state.requests = ⟨(packet bits).reverse++pre,post⟩ ∧
      readyAsRaw state = rawBinaryInput x y src bits (canonicalBits src.length 0) := by
  let s := restartFrom r b ⟨[],src⟩ ⟨pre,packet bits++post⟩
  have W (i : Fin 9) : (s.workspace.bank.words i).phase = .gather := by
    fin_cases i <;> rfl
  have P (i : Fin 4) : (s.workspace.bank.packets i).phase = .gather := by
    fin_cases i <;> rfl
  obtain ⟨j,hj,J⟩ := reuseWorkspaceRun s.workspace src rfl W P rfl
  change execute workspaceResetTick j s.workspace = _ at J
  obtain ⟨i,hi,I⟩ := toRead s j (by rw [J])
  rw [J] at I
  let seeded := WorkWipe.clean.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩
  let t := {s with workspace := {s.workspace with phase := .ready,bank := seeded}}
  change execute coeffRestartTick i s = ({t with phase := .copy},[]) at I
  have B := readQuery t bits pre post
  change execute coeffRestartTick (2*bits.length+2)
    {t with phase := .copy,requests := ⟨pre,packet bits++post⟩,workspace := {t.workspace with bank := seeded.putQuery ⟨.ready,[],[]⟩}} = _ at B
  dsimp only [seeded] at B
  rw [initiallyBlank] at B
  let z := {t with phase := .ready,requests := (⟨(packet bits).reverse++pre,post⟩ : PackedHead), workspace := {t.workspace with bank := seeded.putQuery ⟨.ready,[],bits⟩}}
  change execute coeffRestartTick (2*bits.length+2) {t with phase := .copy} = (z,[]) at B
  refine ⟨i+(2*bits.length+2),z,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · change j ≤ wipeCap (wipeRecoveredBank r b)+2*src.length+3 at hj
    omega
  · change execute coeffRestartTick _ s = _
    rw [execute_add,I]
    dsimp only
    rw [B]
    rfl
  · simp [readyAsRaw,z,t,seeded,s,restartFrom,rawBinaryInput,rawFramerInput,WorkWipe.putSeed,
      WorkWipe.putQuery,WorkWipe.clean,zeroCanonical,hx,hy]

set_option linter.unusedSimpArgs false in
/-- All 14 physical heads contribute their left length once and right
length twice to the reset receipt. Counting each live cell twice and
two control changes per head is a valid uniform upper estimate. -/
theorem wipeRecoveredUpper (r : CoefficientRecovery) (b : RetiredCoeffBank) :
    wipeCap (wipeRecoveredBank r b) ≤ 2*retiredCells b r.result+28 := by
  simp [wipeCap,wipeRecoveredBank,eraseCost,List.ofFn_succ,List.ofFn_zero,retiredCells,
    frameCells,packedFrameCells,threeCells,wordCells,packetCells,startWord,startPacket]
  omega

end PrimeFieldTapeLedger.ReducedAddTape
