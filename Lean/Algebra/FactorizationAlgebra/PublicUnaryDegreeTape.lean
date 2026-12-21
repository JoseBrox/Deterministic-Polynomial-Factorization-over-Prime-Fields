import FactorizationAlgebra.PublicFramerRangeHandoff

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicUnaryDegreeTape

open PublicPackedRangeGate (rows rowShape)
open PrimeFieldFactorization.PublicFactorInputCodec

inductive Mode where
  | scan (seen : Bool) | backPacked | backDegree | ready | bad
  deriving DecidableEq

structure CountState where
  mode : Mode
  raw : WordHead
  packed : PackedHead
  ruler : WordHead
  degree : WordHead

/-- Only one bit of live state distinguishes the first separator from
all later separators. Later separators append one actual unary cell.
The packed input and the ruler are not rewritten. -/
def countTick (s : CountState) : CountState × List Bool :=
  match s.mode with
  | .ready | .bad => (s,[])
  | .scan seen =>
    match s.packed.rest with
    | [] => ({s with mode := if seen then .backPacked else .bad},[])
    | .data b::tail => ({s with packed := ⟨.data b::s.packed.past,tail⟩},[])
    | .sep::tail =>
      match seen,s.degree.rest with
      | false,_ => (⟨.scan true,s.raw,⟨.sep::s.packed.past,tail⟩,s.ruler,s.degree⟩,[])
      | true,[] => (⟨.scan true,s.raw,⟨.sep::s.packed.past,tail⟩,s.ruler,⟨true::s.degree.past,[]⟩⟩,[])
      | true,_::_ => ({s with mode := .bad},[])
  | .backPacked =>
    match s.packed.past with
    | [] => ({s with mode := .backDegree},[])
    | c::cs => ({s with packed := ⟨cs,c::s.packed.rest⟩},[])
  | .backDegree =>
    match s.degree.past with
    | [] => ({s with mode := .ready},[])
    | c::cs => ({s with degree := ⟨cs,c::s.degree.rest⟩},[])

private theorem wordRun (w : List Bool) (seen : Bool) (raw ruler : WordHead)
    (pre post : List PackedCell) (ds : List Bool) :
    execute countTick (w.length+1) ⟨.scan seen,raw,⟨pre,packet w++post⟩,ruler,⟨ds,[]⟩⟩ =
      (⟨.scan true,raw,⟨(packet w).reverse++pre,post⟩,ruler,⟨if seen then true::ds else ds,[]⟩⟩,[]) := by
  induction w generalizing pre with
  | nil => cases seen <;> rfl
  | cons b w ih =>
    rw [List.length_cons,execute.eq_2]
    change execute countTick (w.length+1)
      ⟨.scan seen,raw,⟨.data b::pre,packet w++post⟩,ruler,⟨ds,[]⟩⟩ = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem scanRows (ws : List (List Bool)) (seen : Bool) (raw ruler : WordHead)
    (pre post : List PackedCell) (ds : List Bool) :
    execute countTick (rows ws).length ⟨.scan seen,raw,⟨pre,rows ws++post⟩,ruler,⟨ds,[]⟩⟩ =
      (⟨.scan (seen || !ws.isEmpty),raw,⟨(rows ws).reverse++pre,post⟩,ruler,
        ⟨List.replicate (if seen then ws.length else ws.length-1) true++ds,[]⟩⟩,[]) := by
  induction ws generalizing seen pre ds with
  | nil => cases seen <;> rfl
  | cons w ws ih =>
    have hcons : rows (w::ws) = packet w ++ rows ws := rfl
    have hlen : (packet w).length = w.length+1 := by simp [packet]
    rw [hcons,List.length_append,hlen,List.append_assoc,execute_add,wordRun w seen raw ruler pre (rows ws++post) ds]
    simp only [List.nil_append]
    rw [ih]
    cases seen <;> simp [List.reverse_append,List.append_assoc,List.replicate_succ']

private theorem backPackedRun (s : CountState) (ps rs : List PackedCell) :
    execute countTick (ps.length+1) {s with mode := .backPacked, packed := ⟨ps,rs⟩} =
      ({s with mode := .backDegree, packed := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [countTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem backDegreeRun (s : CountState) (ps rs : List Bool) :
    execute countTick (ps.length+1) {s with mode := .backDegree, degree := ⟨ps,rs⟩} =
      ({s with mode := .ready, degree := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [countTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- Exact clock for a lane with L packed cells and k complete words.
The copied unary cells are written concurrently with their separators. -/
def countSteps (L k : Nat) : Nat := 2*L+(k-1)+3

theorem count_ready (ws : List (List Bool)) (hne : ws ≠ []) (raw ruler : WordHead) :
    execute countTick (countSteps (rows ws).length ws.length)
      ⟨.scan false,raw,⟨[],rows ws⟩,ruler,⟨[],[]⟩⟩ =
      (⟨.ready,raw,⟨[],rows ws⟩,ruler,⟨[],List.replicate (ws.length-1) true⟩⟩,[]) := by
  let L := (rows ws).length
  let ds := List.replicate (ws.length-1) true
  have he := scanRows ws false raw ruler [] [] []
  have hseen : ws.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [List.append_nil,hseen,Bool.not_false,Bool.false_or,Bool.false_eq_true,ite_false] at he
  rw [show countSteps L ws.length = L+(((L+1)+(ds.length+1))+1) by
    simp [countSteps,ds]; omega,execute_add,he]
  simp only [List.nil_append]
  rw [execute.eq_2]
  simp only [countTick,ite_true,List.nil_append]
  rw [execute_add]
  let s : CountState := ⟨.backPacked,raw,⟨(rows ws).reverse,[]⟩,ruler,⟨ds,[]⟩⟩
  have hp := backPackedRun s (rows ws).reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hp
  rw [show execute countTick (L+1) s = (⟨.backDegree,raw,⟨[],rows ws⟩,ruler,⟨ds,[]⟩⟩,[]) from hp]
  simp only [List.nil_append]
  let t : CountState := ⟨.backDegree,raw,⟨[],rows ws⟩,ruler,⟨ds,[]⟩⟩
  have hd := backDegreeRun t ds []
  simpa only [t,ds,List.reverse_replicate,List.append_nil] using hd

/-- The extra append head is already present while framing and checking.
Switching to degree readout preserves these four actual heads. -/
inductive State where
  | preparing (s : PublicFramerRangeHandoff.State) (degree : WordHead)
  | counting (s : CountState)

def admit (s : PublicFramerRangeHandoff.State) (degree : WordHead) : Option CountState :=
  match s with
  | .validating g =>
    match g.phase with
    | .ready => some ⟨.scan false,g.raw,g.packed,g.modulus,degree⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .preparing s degree =>
    match admit s degree with
    | some c => (.counting c,[])
    | none =>
      let (r,out) := PublicFramerRangeHandoff.tick s
      (.preparing r degree,out)
  | .counting s =>
    let (r,out) := countTick s
    (.counting r,out)

private theorem admitted_idle (s : PublicFramerRangeHandoff.State) (d : WordHead)
    (c : CountState) (h : admit s d = some c) (k : Nat) :
    execute PublicFramerRangeHandoff.tick k s = (s,[]) := by
  have he : PublicFramerRangeHandoff.tick s = (s,[]) := by
    cases s with
    | framing => cases h
    | validating g =>
      unfold admit at h
      cases hg : g.phase <;> simp [hg] at h
      simp only [PublicFramerRangeHandoff.tick,PublicPackedRangeGate.tick,hg]
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,he,ih,List.nil_append]

theorem handoffBy (s : PublicFramerRangeHandoff.State) (d : WordHead)
    (c : CountState) (k : Nat) (h : admit (execute PublicFramerRangeHandoff.tick k s).1 d = some c) :
    ∃ j, 1 ≤ j ∧ j ≤ k+1 ∧ execute tick j (.preparing s d) =
      (.counting c,(execute PublicFramerRangeHandoff.tick k s).2) := by
  induction k generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by omega,by simp [execute,tick,h]⟩
  | succ k ih =>
    cases h0 : admit s d with
    | some a =>
      rw [admitted_idle s d a h0] at h ⊢
      rw [h0] at h
      cases h
      exact ⟨1,by omega,by omega,by simp [execute,tick,h0]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,hj',he⟩ := ih (PublicFramerRangeHandoff.tick s).1 h
      exact ⟨j+1,by omega,by omega,by simp only [execute.eq_2,tick,h0,he]⟩

private theorem counting_run (s : CountState) (k : Nat) :
    execute tick k (.counting s) =
      let r := execute countTick k s
      (.counting r.1,r.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,tick,ih]

private theorem finished_idle (s : CountState) (h : s.mode = .ready) (k : Nat) :
    execute tick k (.counting s) = (.counting s,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,tick,countTick,h,ih,List.nil_append]

def input (src modulus : List Bool) : State :=
  .preparing (PublicFramerRangeHandoff.input src modulus) ⟨[],[]⟩

def fromRaw (p : Nat) (src : List Bool) : State :=
  input src (canonicalBits (rawWidth p+1) p)

def budget (m n L k : Nat) : Nat :=
  PublicFramerRangeHandoff.budget m n k + 1 + countSteps L k

/-- From actual raw bits through both paid switches, the same validated
packed lane is restored and the new degree lane holds one unary cell
per separator after the first. -/
theorem raw_degree (m : Nat) (ws : List (List Bool)) (ps : List Bool)
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ w ∈ ws, w.length = m)
    (hval : ∀ w ∈ ws, represented id (w++[false]) < represented id ps)
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true) :
    execute tick (budget m ps.length (framedWords ws).length ws.length) (input ws.flatten ps) =
      (.counting ⟨.ready,⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩,
        ⟨[],List.replicate (ws.length-1) true⟩⟩,[]) := by
  let zs := ws.map fun w => w++[false]
  let k := PublicFramerRangeHandoff.budget m ps.length ws.length
  let n := countSteps (framedWords ws).length ws.length
  let s := PublicFramerRangeHandoff.input ws.flatten ps
  let c : CountState := ⟨.scan false,⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩,⟨[],[]⟩⟩
  let g : CountState := ⟨.ready,c.raw,c.packed,c.ruler,⟨[],List.replicate (ws.length-1) true⟩⟩
  have hf := PublicFramerRangeHandoff.raw_guarded m ws ps hm hp hw hval hc
  have hready : admit (execute PublicFramerRangeHandoff.tick k s).1 ⟨[],[]⟩ = some c := by
    change admit (execute PublicFramerRangeHandoff.tick
      (PublicFramerRangeHandoff.budget m ps.length ws.length)
      (PublicFramerRangeHandoff.input ws.flatten ps)).1 ⟨[],[]⟩ = _
    rw [hf]
    rfl
  obtain ⟨j,_,hj,hjrun⟩ := handoffBy s ⟨[],[]⟩ c k hready
  have hEmit : (execute PublicFramerRangeHandoff.tick k s).2 = [] := congrArg Prod.snd hf
  rw [hEmit] at hjrun
  have hrows : rows zs = framedWords ws := by
    simp only [zs,rows,framedWords,List.flatMap_map]
  have hzs : zs ≠ [] := by
    intro he
    change (rowShape .empty zs).accepts = true at hc
    rw [he] at hc
    contradiction
  have hzlen : zs.length = ws.length := List.length_map _
  have hg := count_ready zs hzs c.raw c.ruler
  rw [hrows,hzlen] at hg
  change execute countTick n c = (g,[]) at hg
  change execute tick (k+1+n) (.preparing s ⟨[],[]⟩) = (.counting g,[])
  have hab : k+1+n = (j+n)+((k+1+n)-(j+n)) := by omega
  rw [hab,execute_add,execute_add,hjrun]
  simp only [List.nil_append,counting_run,hg,finished_idle g rfl]

section Readback

open PrimeFieldFactorization Polynomial

variable {p : Nat} [Fact p.Prime]

private theorem readCoeffsAt_len (w n : Nat) (s tail : List PackedCell) (cs : List (ZMod p))
    (h : readCoeffsAt w n s = some (cs,tail)) : cs.length = n := by
  induction n generalizing s tail cs with
  | zero =>
    simp [readCoeffsAt] at h
    simp [← h.1]
  | succ n ih =>
    cases he : readScalarAt (p := p) w s with
    | none => simp [readCoeffsAt,he] at h
    | some a =>
      rcases a with ⟨c,rest⟩
      cases ht : readCoeffsAt (p := p) w n rest with
      | none => simp [readCoeffsAt,he,ht] at h
      | some b =>
        rcases b with ⟨ds,last⟩
        simp [readCoeffsAt,he,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih _ _ _ ht]

private theorem framed_length (m : Nat) (ws : List (List Bool))
    (hw : ∀ w ∈ ws, w.length = m) : (framedWords ws).length = (m+2)*ws.length := by
  induction ws with
  | nil => simp [framedWords]
  | cons w ws ih =>
    have hlen := hw w List.mem_cons_self
    have hr := ih (fun w h => hw w (List.mem_cons_of_mem _ h))
    change (packet (w++[false]) ++ framedWords ws).length = _
    simp only [List.length_append,packet,List.length_map,List.length_cons,List.length_nil,hlen,hr,Nat.mul_succ]
    omega

/-- Independently of which polynomial it reconstructs, the verified
reference reader reports exactly the physical separator count minus one. -/
theorem reference_degree (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = rawWidth p)
    {d : Nat} {f : (ZMod p)[X]} (hr : readPadded (framedWords ws) = some (d,f)) :
    d = ws.length-1 ∧ f.natDegree = d := by
  refine ⟨?_,readPadded_degree hr⟩
  have hn : (framedWords ws).length/(rawWidth p+2) = ws.length := by
    rw [framed_length _ ws hw,Nat.mul_div_cancel_left _ (by omega)]
  unfold readPadded at hr
  rw [hn] at hr
  cases he : readCoeffsAt (p := p) (rawWidth p+1) ws.length (framedWords ws) with
  | none => simp [he] at hr
  | some a =>
    rcases a with ⟨cs,rest⟩
    by_cases hc : rest = [] ∧ CanonicalDense cs
    · simp [he,hc] at hr
      rw [← hr.1, readCoeffsAt_len _ _ _ _ _ he]
    · simp [he,hc] at hr

/-- Starting from the actual raw input and the actual mounted modulus,
a successful reference read of that same framing agrees with the exact
unary word written by the combined physical controller. -/
theorem raw_degree_reference (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = rawWidth p)
    (hval : ∀ w ∈ ws, represented id (w++[false]) <
      represented id (canonicalBits (rawWidth p+1) p))
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true)
    {d : Nat} {f : (ZMod p)[X]} (hr : readPadded (framedWords ws) = some (d,f)) :
    execute tick (budget (rawWidth p) (rawWidth p+1) (framedWords ws).length ws.length)
      (fromRaw p ws.flatten) =
      (.counting ⟨.ready,⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate d true⟩⟩,[]) ∧ f.natDegree = d := by
  have hp := canonicalBits_length (rawWidth p+1) p
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have h := raw_degree (rawWidth p) ws _ hm hp hw hval hc
  obtain ⟨hd,hf⟩ := reference_degree ws hw hr
  rw [hp,← hd] at h
  exact ⟨h,hf⟩

end Readback

end PrimeFieldTapeLedger.ReducedAddTape.PublicUnaryDegreeTape
