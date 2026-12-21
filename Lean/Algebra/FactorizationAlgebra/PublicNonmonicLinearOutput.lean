import FactorizationAlgebra.PublicNonmonicNormalizedLower

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicLinearOutput

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open ConductorLiveAccumulation (Layout)
open PublicNonmonicNormalizedLower (Hold)
open PublicMonicLinearOutputTape (countCells)

inductive PulseMode where | first | copy (pending : Bool) | back | done | bad

structure Pulse where
  mode : PulseMode
  ones : Bool
  source : WordHead
  output : PackedHead
  guide : List Cell

private def badPulse (s : Pulse) : Pulse := {s with mode := .bad}

private def tailBit (ones b : Bool) : Bool := if ones then false else b
private def firstBit (ones b : Bool) : Bool := if ones then true else b

/-- A one-cell delay drops the final authenticated padding zero. All
forward and return motions are guided by real visited-cell marks on
the old multiplier ruler. No old source prefix is scanned on return.
With ones=true, only the first scalar bit is true; its exact physical
width is from the very same parked leading-coefficient lane. -/
def pulseTick (s : Pulse) : Pulse × List Bool :=
  let bad := (badPulse s,[])
  match s.mode with
  | .done | .bad => (s,[])
  | .first =>
    match s.source.rest with
    | b::bs => (⟨.copy (firstBit s.ones b),s.ones,s.source.advance b bs,s.output,.stop::s.guide⟩,[])
    | [] => bad
  | .copy pending =>
    match s.source.rest,s.output.rest with
    | b::bs,[] =>
      (⟨.copy (tailBit s.ones b),s.ones,s.source.advance b bs,⟨.data pending::s.output.past,[]⟩,.stop::s.guide⟩,[])
    | [],[] =>
      if pending then bad else ({s with mode := .back,output := ⟨.sep::s.output.past,[]⟩},[])
    | _,_ => bad
  | .back =>
    match s.guide,s.source.past with
    | .stop::gs,b::bs => ({s with source := ⟨bs,b::s.source.rest⟩,guide := gs},[])
    | [.start],_ => ({s with mode := .done},[])
    | _,_ => bad

def bitsOut (ones : Bool) (w : List Bool) : List Bool :=
  if ones then true::List.replicate (w.length-1) false else w

def wordCost (n : Nat) : Nat := 2*n+2

private theorem pulseWalk (ones : Bool) (ws : List Bool) (b : Bool)
    (ps : List Bool) (os : List PackedCell) (gs : List Cell) :
    execute pulseTick (ws.length+1)
        ⟨.copy b,ones,⟨ps,ws++[false]⟩,⟨os,[]⟩,gs⟩ =
      (⟨.copy false,ones,⟨(ws++[false]).reverse++ps,[]⟩,
        ⟨((b::ws.map (tailBit ones)).reverse.map PackedCell.data)++os,[]⟩,
        List.replicate (ws.length+1) .stop++gs⟩,[]) := by
  induction ws generalizing b ps os gs with
  | nil => cases ones <;> rfl
  | cons c ws ih =>
    rw [show (c::ws).length+1 = (ws.length+1)+1 by simp,execute.eq_2]
    change (let e := execute pulseTick (ws.length+1) ⟨.copy (tailBit ones c),ones,⟨c::ps,ws++[false]⟩,⟨.data b::os,[]⟩,.stop::gs⟩; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.reverse_append,List.map_append,List.append_assoc,List.replicate_succ']

private theorem pulseRestore (ones : Bool) (xs ps rs : List Bool) (out : PackedHead) :
    execute pulseTick (xs.length+1)
      ⟨.back,ones,⟨xs++ps,rs⟩,out,List.replicate xs.length .stop++[.start]⟩ =
      (⟨.done,ones,⟨ps,xs.reverse++rs⟩,out,[.start]⟩,[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute pulseTick (xs.length+1) ⟨.back,ones,⟨xs++ps,x::rs⟩,out,List.replicate xs.length .stop++[.start]⟩; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem virtualBits (ones : Bool) (b : Bool) (w : List Bool) :
    firstBit ones b::w.map (tailBit ones) = bitsOut ones (b::w) := by
  cases ones with
  | false =>
    change b::w.map id = b::w
    simp
  | true =>
    have h : w.map (fun _ => false) = List.replicate w.length false := by
      induction w <;> simp [List.replicate_succ, *]
    change true::w.map (fun _ => false) = true::List.replicate ((b::w).length-1) false
    simpa only [List.length_cons,Nat.add_sub_cancel] using congrArg (List.cons true) h

private theorem pulseJoin {a b c : Pulse} {x y : Nat}
    (h : execute pulseTick x a = (b,[])) (k : execute pulseTick y b = (c,[])) :
    execute pulseTick (x+y) a = (c,[]) := by simp [execute_add,h,k]

/-- Exact, shared scalar write and charged rewind; the arbitrary
historical prefix ps and all previously emitted cells stay intact. -/
theorem pulse_exact (ones : Bool) (w ps : List Bool) (os : List PackedCell) (hne : w ≠ []) :
    execute pulseTick (wordCost (w.length+1))
      ⟨.first,ones,⟨ps,w++[false]⟩,⟨os,[]⟩,[.start]⟩ =
      (⟨.done,ones,⟨ps,w++[false]⟩,⟨(packet (bitsOut ones w)).reverse++os,[]⟩,[.start]⟩,[]) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    let s : Pulse := ⟨.first,ones,⟨ps,(b::w)++[false]⟩,⟨os,[]⟩,[.start]⟩
    let m : Pulse := ⟨.copy (firstBit ones b),ones,⟨b::ps,w++[false]⟩,⟨os,[]⟩,[.stop,.start]⟩
    have H₀ : execute pulseTick 1 s = (m,[]) := rfl
    have H₁ := pulseWalk ones w (firstBit ones b) (b::ps) os [.stop,.start]
    rw [virtualBits] at H₁
    let u := ((b::w)++[false]).reverse
    let data := (bitsOut ones (b::w)).reverse.map PackedCell.data
    let guide := List.replicate u.length Cell.stop++[.start]
    have H₁' : execute pulseTick (w.length+1) m =
        (⟨.copy false,ones,⟨u++ps,[]⟩,⟨data++os,[]⟩,guide⟩,[]) := by
      simpa [u,m,data,guide,List.reverse_cons,List.reverse_append,List.replicate_succ',List.append_assoc] using H₁
    have H₂ : execute pulseTick 1 ⟨.copy false,ones,⟨u++ps,[]⟩,⟨data++os,[]⟩,guide⟩ =
        (⟨.back,ones,⟨u++ps,[]⟩,⟨.sep::data++os,[]⟩,guide⟩,[]) := rfl
    have H₃ := pulseRestore ones u ps [] ⟨.sep::data++os,[]⟩
    have hU : u.length = w.length+2 := by simp [u]
    have H₃' : execute pulseTick (u.length+1)
        ⟨.back,ones,⟨u++ps,[]⟩,⟨.sep::data++os,[]⟩,guide⟩ =
        (⟨.done,ones,⟨ps,(b::w)++[false]⟩,⟨(packet (bitsOut ones (b::w))).reverse++os,[]⟩,[.start]⟩,[]) := by
      simpa [u,data,guide,packet,List.reverse_append,List.map_reverse] using H₃
    rw [show wordCost ((b::w).length+1) = ((1+(w.length+1))+1)+(u.length+1) by
      simp only [wordCost,List.length_cons,hU]; omega]
    exact pulseJoin (pulseJoin (pulseJoin H₀ H₁') H₂) H₃'

inductive Role where | lead | lower | one

def Role.ones : Role → Bool
  | .one => true
  | _ => false

structure Fixed where
  raw : WordHead
  degree : WordHead
  packed : PackedHead
  spentExponent : WordHead
  factor : WordHead

/-- Complement of the loaned live result head; the modulus and all
unselected bank roles remain parked throughout formatting. -/
structure Rest where
  roles : TapeRoles
  other : WordHead
  append : WordHead
  modulus : WordHead
  multiplier : WordHead
  here : List Cell

def parked (r : CycleFrame) : Rest :=
  let s := selectRoles r.roles r.tapes
  ⟨r.roles,s.t1,s.t2,r.modulus,r.multiplier,r.here⟩

def restore (r : Rest) (lower : WordHead) (guide : List Cell) : CycleFrame :=
  ⟨r.roles,issuePhysical r.roles ⟨lower,r.other,r.append⟩,r.modulus,r.multiplier,guide,r.here⟩

theorem same_frame (r : CycleFrame) :
    restore (parked r) (selectRoles r.roles r.tapes).t0 r.left = r := by
  cases r with
  | mk roles tapes modulus multiplier left here =>
    cases roles <;> rfl

structure Words where
  leading : WordHead
  lower : WordHead

def Words.take (s : Words) : Role → WordHead
  | .lower => s.lower
  | _ => s.leading

def Words.put (s : Words) (role : Role) (w : WordHead) : Words :=
  match role with
  | .lower => {s with lower := w}
  | _ => {s with leading := w}

private theorem restoreSource (s : Words) (role : Role) :
    s.put role (s.take role) = s := by cases role <;> cases s <;> rfl

inductive Mode where
  | tag | scalar (role : Role) (s : Pulse) | counts (i : Fin 7)
  | rewindOut | ready | malformed

structure Format where
  mode : Mode
  fixed : Fixed
  rest : Rest
  words : Words
  output : PackedHead
  guide : List Cell

private def countCell (i : Fin 7) : PackedCell :=
  match i.val with
  | 0 | 2 | 5 => .data true
  | 1 | 3 | 6 => .sep
  | _ => .data false

/-- Source/output/guide ownership is transferred to the scalar pulse
while it is active. The stored inactive slots are blank; they cannot be
read as copies of the live heads. -/
def startPulse (s : Format) (role : Role) : Format :=
  ⟨.scalar role ⟨.first,role.ones,s.words.take role,s.output,s.guide⟩,s.fixed,s.rest,
    s.words.put role ⟨[],[]⟩,⟨[],[]⟩,[]⟩

private def collect (s : Format) (role : Role) (p : Pulse) : Format :=
  {s with words := s.words.put role p.source,output := p.output,guide := p.guide}

private def advanceRole (s : Format) : Role → Format
  | .lead => {s with mode := .counts 0}
  | .lower => startPulse s .one
  | .one => {s with mode := .rewindOut}

def formatTick (s : Format) : Format × List Bool :=
  match s.mode with
  | .ready | .malformed => (s,[])
  | .tag =>
    match s.output.rest with
    | [] => (startPulse {s with output := ⟨.data true::s.output.past,[]⟩} .lead,[])
    | _::_ => ({s with mode := .malformed},[])
  | .scalar role w =>
    match w.mode with
    | .done => (advanceRole (collect s role w) role,[])
    | _ => ({s with mode := .scalar role (pulseTick w).1},[])
  | .counts i =>
    match s.output.rest with
    | [] =>
      let a := {s with output := ⟨countCell i::s.output.past,[]⟩}
      if h : i.val+1 < 7 then ({a with mode := .counts ⟨i.val+1,h⟩},[])
      else (startPulse a .lower,[])
    | _::_ => ({s with mode := .malformed},[])
  | .rewindOut =>
    match s.output.past with
    | [] => ({s with mode := .ready},[])
    | x::xs => ({s with output := ⟨xs,x::s.output.rest⟩},[])

private theorem pulseIdle (s : Pulse) (h : s.mode = .done) (n : Nat) :
    execute pulseTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,pulseTick,h,ih,List.nil_append]

private theorem pulseSilent (s : Pulse) : (pulseTick s).2 = [] := by
  cases hm : s.mode <;> simp only [pulseTick,hm] <;> repeat' first | rfl | split

private theorem scalarUntil (s : Format) (role : Role) (a z : Pulse) (n : Nat)
    (h : execute pulseTick n a = (z,[])) (hz : z.mode = .done) :
    ChargedSegment formatTick {s with mode := .scalar role a}
      (advanceRole (collect s role z) role) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    have he : a = z := by simpa [execute] using h
    subst a
    exact ⟨1,by omega,by cases role <;> simp [execute,formatTick,hz,collect,advanceRole,startPulse]⟩
  | succ n ih =>
    by_cases e : a.mode = .done
    · have he : a = z := by simpa only [pulseIdle _ e,Prod.mk.injEq,and_true] using h
      exact ⟨1,by omega,by cases role <;> simp [execute,formatTick,he,hz,collect,advanceRole,startPulse]⟩
    · have he : formatTick {s with mode := .scalar role a} =
          ({s with mode := .scalar role (pulseTick a).1},[]) := by
        cases hh : a.mode <;> simp [formatTick,hh] at e ⊢
      rw [execute.eq_2] at h
      change (let b := execute pulseTick n (pulseTick a).1; (b.1,(pulseTick a).2++b.2)) = _ at h
      rw [pulseSilent] at h
      simp only [List.nil_append,Prod.eta] at h
      obtain ⟨j,hj,H⟩ := ih (pulseTick a).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,he,H,List.nil_append]⟩

private theorem scalarPhase (s : Format) (role : Role) (w ps : List Bool) (out : List PackedCell)
    (hs : s.words.take role = ⟨ps,w++[false]⟩) (ho : s.output = ⟨out,[]⟩)
    (hg : s.guide = [.start]) (hn : w ≠ []) :
    ChargedSegment formatTick (startPulse s role)
      (advanceRole {s with output := ⟨(packet (bitsOut role.ones w)).reverse++out,[]⟩} role)
      [] (wordCost (w.length+1)+1) := by
  let z : Pulse := ⟨.done,role.ones,⟨ps,w++[false]⟩,⟨(packet (bitsOut role.ones w)).reverse++out,[]⟩,[.start]⟩
  have H := scalarUntil (startPulse s role) role
    ⟨.first,role.ones,⟨ps,w++[false]⟩,⟨out,[]⟩,[.start]⟩ z _ (pulse_exact role.ones w ps out hn) rfl
  have hf : {startPulse s role with mode := .scalar role ⟨.first,role.ones,⟨ps,w++[false]⟩,⟨out,[]⟩,[.start]⟩} = startPulse s role := by
    simp [startPulse,hs,ho,hg]
  have hw : (s.words.put role ⟨[],[]⟩).put role ⟨ps,w++[false]⟩ = s.words := by
    rw [← hs]
    cases role <;> cases s.words <;> rfl
  have hc : collect (startPulse s role) role z =
      {s with mode := (startPulse s role).mode,output := ⟨(packet (bitsOut role.ones w)).reverse++out,[]⟩} := by
    simp [collect,startPulse,z,hg,hw]
  rw [hf,hc] at H
  cases role <;> exact H

private theorem headers (s : Format) (os : List PackedCell) :
    execute formatTick 7 {s with mode := .counts 0,output := ⟨os,[]⟩} =
      (startPulse {s with output := ⟨countCells.reverse++os,[]⟩} .lower,[]) := rfl

private theorem headersSegment (s : Format) (os : List PackedCell) :
    ChargedSegment formatTick {s with mode := .counts 0, output := ⟨os,[]⟩}
      (startPulse {s with output := ⟨countCells.reverse++os,[]⟩} .lower) [] 7 :=
  ⟨7,Nat.le_refl _,headers s os⟩

private theorem rewindOutput (g : Format) (ps rs : List PackedCell) :
    execute formatTick (ps.length+1) {g with mode := .rewindOut, output := ⟨ps,rs⟩} =
      ({g with mode := .ready,output := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [formatTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

def cells (b d : List Bool) : List PackedCell :=
  [.data true]++packet b++countCells++packet d++packet (bitsOut true b)

def formatCost (n : Nat) : Nat := 9*n+26

set_option maxHeartbeats 220000 in
/-- All three scalar pulses, tags, counts and output rewind use one
continuous clock. Every active input head and the borrowed guide are
returned to their original physical ports. -/
theorem format_exact (s : Format) (b d bp dp : List Bool) (h : d.length = b.length)
    (hb : b ≠ []) (hd : d ≠ []) :
    let a : Format := {s with mode := .tag,words := ⟨⟨bp,b++[false]⟩,⟨dp,d++[false]⟩⟩,output := ⟨[],[]⟩,guide := [.start]}
    ChargedSegment formatTick a
      {a with mode := .ready,output := ⟨[],cells b d⟩} [] (formatCost (b.length+1)) := by
  let a : Format := {s with mode := .tag,words := ⟨⟨bp,b++[false]⟩,⟨dp,d++[false]⟩⟩,output := ⟨[],[]⟩,guide := [.start]}
  let a₁ : Format := {a with output := ⟨[.data true],[]⟩}
  let a₂ : Format := {a with mode := .counts 0,output := ⟨(packet b).reverse++[.data true],[]⟩}
  let a₃ : Format := {a with output := ⟨countCells.reverse++((packet b).reverse++[.data true]),[]⟩}
  let a₄ : Format := {a with output := ⟨(packet d).reverse++(countCells.reverse++((packet b).reverse++[.data true])),[]⟩}
  let a₅ : Format := {a with mode := .rewindOut,output := ⟨(cells b d).reverse,[]⟩}
  let a₆ : Format := {a with mode := .ready,output := ⟨[],cells b d⟩}
  have z₁ : ChargedSegment formatTick a (startPulse a₁ .lead) [] 1 :=
    ⟨1,by omega,rfl⟩
  have z₂ : ChargedSegment formatTick (startPulse a₁ .lead) a₂ [] (wordCost (b.length+1)+1) :=
    scalarPhase a₁ .lead b bp [.data true] rfl rfl rfl hb
  have z₃ := headersSegment a ((packet b).reverse++[.data true])
  have z₄ : ChargedSegment formatTick (startPulse a₃ .lower) (startPulse a₄ .one)
      [] (wordCost (d.length+1)+1) :=
    scalarPhase a₃ .lower d dp _ rfl rfl rfl hd
  have z₅ : ChargedSegment formatTick (startPulse a₄ .one) a₅ [] (wordCost (b.length+1)+1) := by
    have H := scalarPhase a₄ .one b bp _ rfl rfl rfl hb
    simpa only [Role.ones,advanceRole,a₄,a₅,cells,List.reverse_append,List.reverse_singleton,List.append_assoc] using H
  have z₆ : ChargedSegment formatTick a₅ a₆ [] ((cells b d).length+1) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    simpa only [a₅,a₆,List.length_reverse,List.reverse_reverse,List.append_nil] using rewindOutput a (cells b d).reverse []
  have hL : (cells b d).length = 3*b.length+11 := by
    cases b with
    | nil => contradiction
    | cons b bs => simp [cells,packet,countCells,bitsOut,h]; omega
  have R := (((((z₁.join z₂).join z₃).join z₄).join z₅).join z₆)
  have he : 1+(wordCost (b.length+1)+1)+7+(wordCost (d.length+1)+1)+
      (wordCost (b.length+1)+1)+((cells b d).length+1) = formatCost (b.length+1) := by
    rw [h,hL]
    unfold formatCost wordCost
    omega
  simpa only [List.nil_append,he] using R

def startFormat (r : CycleFrame) (factor : WordHead) (h : Hold) : Format :=
  ⟨.tag,⟨h.carried.kept.raw,h.carried.kept.degree,h.packed,h.carried.spentExponent,factor⟩,
    parked r,⟨h.carried.leading,(selectRoles r.roles r.tapes).t0⟩,h.carried.kept.output,r.left⟩

def finished (r : CycleFrame) (factor : WordHead) (h : Hold) (out : List PackedCell) : Format :=
  {startFormat r factor h with mode := .ready,output := ⟨[],out⟩}

theorem finished_frame (r : CycleFrame) (factor : WordHead) (h : Hold) (out : List PackedCell) :
    let a := finished r factor h out
    restore a.rest a.words.lower a.guide = r := same_frame r

inductive State where
  | before (s : PublicNonmonicNormalizedLower.State)
  | formatting (s : Format)

def admission : PublicNonmonicNormalizedLower.State → Option Format
  | .multiplying (.done r factor) h => some (startFormat r factor h)
  | _ => none

def tick : State → State × List Bool
  | .before s =>
    match admission s with
    | some a => (.formatting a,[])
    | none =>
      let r := PublicNonmonicNormalizedLower.tick s
      (.before r.1,r.2)
  | .formatting s =>
    let r := formatTick s
    (.formatting r.1,r.2)

def fromRaw (p : Nat) (src : List Bool) : State :=
  .before (PublicNonmonicNormalizedLower.fromRaw p src)

private theorem priorIdle (s : PublicNonmonicNormalizedLower.State) {a : Format}
    (h : admission s = some a) (n : Nat) :
    execute PublicNonmonicNormalizedLower.tick n s = (s,[]) := by
  have he : PublicNonmonicNormalizedLower.tick s = (s,[]) := by
    cases s with
    | before => cases h
    | loading => cases h
    | multiplying q fixed =>
      cases q <;> simp [admission] at h
      rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enter (s : PublicNonmonicNormalizedLower.State) (a : Format)
    (n : Nat) (h : admission (execute PublicNonmonicNormalizedLower.tick n s).1 = some a) :
    ∃ j ≤ n+1, execute tick j (.before s) =
      (.formatting a,(execute PublicNonmonicNormalizedLower.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s with
    | some b =>
      rw [priorIdle s e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,he⟩ := ih (PublicNonmonicNormalizedLower.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,he]⟩

/-- All previously terminating routes except the actual nonmonic
normalized packet retain their old physical behavior and output. -/
theorem unopened (s : PublicNonmonicNormalizedLower.State) (n : Nat)
    (h : admission (execute PublicNonmonicNormalizedLower.tick n s).1 = none) :
    execute tick n (.before s) =
      (let r := execute PublicNonmonicNormalizedLower.tick n s; (.before r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admission s with
    | some a =>
      rw [priorIdle s e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

private theorem formatLift (s : Format) (n : Nat) :
    execute tick n (.formatting s) = (let r := execute formatTick n s; (.formatting r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

theorem throughFormat (s old : PublicNonmonicNormalizedLower.State) (a z : Format)
    (N K : Nat) (out : List Bool)
    (hOld : ChargedSegment PublicNonmonicNormalizedLower.tick s old out N)
    (hAdmit : admission old = some a) (h : ChargedSegment formatTick a z [] K) :
    ChargedSegment tick (.before s) (.formatting z) out (N+1+K) := by
  obtain ⟨n,hn,hr⟩ := hOld
  have ha : admission (execute PublicNonmonicNormalizedLower.tick n s).1 = some a := by rw [hr]; exact hAdmit
  obtain ⟨j,hj,he⟩ := enter s a n ha
  rw [hr] at he
  obtain ⟨k,hk,hz⟩ := h
  refine ⟨j+k,by omega,?_⟩
  rw [execute_add,he]
  change (let o := execute tick k (.formatting a); (o.1,out++o.2)) = _
  rw [formatLift,hz]
  simp

section Reference

variable {p : Nat} [Fact p.Prime]

noncomputable def original (c b : ZMod p) : (ZMod p)[X] := C b*X+C c

theorem readOriginal (c b : ZMod p) (hb : b ≠ 0) :
    readPadded (packet (rawWord c++[false])++packet (rawWord b++[false])) = some (1,original c b) := by
  have h : CanonicalDense [c,b] := Or.inr ⟨by simp,by simp [hb]⟩
  have hr := readPadded_padded [c,b] h
  have he : ofDense [c,b] = original c b := by
    ext j
    change ([c,b] : List (ZMod p))[j]?.getD 0 = (original c b).coeff j
    cases j with
    | zero => simp [original]
    | succ j =>
      cases j with
      | zero => simp [original]
      | succ j => simp [original]
  rw [he] at hr
  simpa [paddedCoefficients,framedWords] using hr

theorem nonmonic_width (hp : 2 < p) : width p = rawWidth p := by
  have hP := (Fact.out : p.Prime)
  have ho : p % 2 = 1 := hP.eq_two_or_odd.resolve_left (by omega)
  have hM : 0 < rawWidth p := Nat.clog_pos (by decide) hP.one_lt
  have hNe : p ≠ 2^rawWidth p := by
    intro he
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [hm,Nat.pow_succ] at he
    omega
  have hPow : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide : 1 < 2) p
  have hu : Nat.log 2 p < rawWidth p :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hP.ne_zero).2 (by omega)
  have hd : (rawWidth p).pred ≤ Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hP.ne_zero).2
      (Nat.pow_pred_clog_lt_self 2 hP.one_lt).le
  rw [Nat.pred_eq_sub_one] at hd
  unfold width
  omega

private theorem nonemptyWord (c : ZMod p) : rawWord c ≠ [] := by
  intro h
  have hl : (rawWord c).length = rawWidth p := canonicalBits_length _ _
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  rw [h] at hl
  simp at hl
  omega

private theorem synthUnit (b : ZMod p) :
    bitsOut true (rawWord b) = rawWord (1 : ZMod p) := by
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hf : 1 < 2^rawWidth p := Nat.one_lt_pow (by omega) (by decide)
  have hz (n : Nat) : represented id (List.replicate n false) = 0 := by
    induction n <;> simp [represented,bitN,List.replicate_succ, *]
  apply sameBits
  · simp [bitsOut,rawWord,canonicalBits_length]
    omega
  · simp [bitsOut,represented,hz,bitN,rawWord,ZMod.val_one,readCanonicalBits _ _ hf]

private theorem denseLinear (c : ZMod p) : dense (X+C c) = [c,1] := by
  have h := natDegree_X_add_C c
  apply List.ext_getElem
  · simp [dense,h]
  · intro j hj hk
    simp only [dense,List.getElem_ofFn]
    cases j with
    | zero => simp
    | succ j =>
      have he : j = 0 := by simp at hk; omega
      subst j
      simp

theorem literalCells (d b : ZMod p) (hp : 2 < p) :
    cells (rawWord b) (rawWord d) = emit (p := p) (some (b,[(X+C d,1)])) := by
  have hc : countCells = natFrame 1++natFrame 1++natFrame 2 := rfl
  rw [cells,synthUnit,hc]
  simp [emit,factorFrame,denseLinear,scalarFrame,nonmonic_width hp,rawWord,List.append_assoc]

theorem dispatcherCodec {Context : Type*}
    (splitter : NativeBerlekampCaller.BalancedSplitPort p Context)
    (C₀ : Nat) (hC : 1 ≤ C₀) (prep : PublicDispatcher.LargePreparation p Context splitter C₀)
    (c b : ZMod p) (hb : b ≠ 0) :
    emitPublic (PublicDispatcher.factor splitter C₀ hC prep (original c b)) =
      emit (p := p) (some (b,[(X+C (c*b⁻¹),1)])) := by
  have hl : (original c b).leadingCoeff = b := leadingCoeff_linear hb
  have h := PublicDispatcher.factor_linear splitter C₀ hC prep (original c b) (natDegree_linear hb)
  have hn : original c b * C (original c b).leadingCoeff⁻¹ = X+C (c*b⁻¹) := by
    rw [hl,original]
    calc
      (C b*X+C c)*C b⁻¹ = C b*C b⁻¹*X+C c*C b⁻¹ := by ring
      _ = X+C (c*b⁻¹) := by rw [← map_mul,← map_mul,mul_inv_cancel₀ hb,map_one,one_mul]
  rw [hl] at h
  have hn' : original c b * C b⁻¹ = X+C (c*b⁻¹) := by simpa only [hl] using hn
  rw [hn'] at h
  rw [h]
  simp [emitPublic,payload,factorPublicRecords]

def totalBudget (c b : ZMod p) (e : List Bool) : Nat :=
  PublicNonmonicNormalizedLower.budget c b e+1+formatCost (rawWidth p+1)

/-- The normalized result from the actual raw input is serialized on
the existing blank output lane. The original leading b, live lower
d, and width-correct monic 1 become the exact public packet. -/
theorem raw_nonmonic_packet
    (c b : ZMod p) (hb : b ≠ 0) (h₁ : b ≠ 1) :
    ∃ (e : List Bool) (l : Layout) (out : List Bool),
      ResultReissue.exponentFold e 0 = p-2 ∧ e.length = rawWidth p+1 ∧
      ChargedSegment tick (fromRaw p (PublicMonicLinearOutputTape.rawPair c b))
        (.formatting (finished (l.frame (rawWidth p+1) p (c*b⁻¹).val [])
          ⟨[],canonicalBits (rawWidth p+1) c.val⟩ (PublicNonmonicNormalizedLower.rawHold c b e)
          (emit (p := p) (some (b,[(X+C (c*b⁻¹),1)])))))
        out (totalBudget c b e) := by
  let d := c*b⁻¹
  let n := rawWidth p+1
  obtain ⟨e,l,out,hExp,hL,hOld⟩ := PublicNonmonicNormalizedLower.raw_normalized c b hb h₁
  let r := l.frame n p d.val []
  let factor : WordHead := ⟨[],canonicalBits n c.val⟩
  let hold := PublicNonmonicNormalizedLower.rawHold c b e
  let a := startFormat r factor hold
  have hg : a.guide = [.start] := rfl
  have hOut : a.output = ⟨[],[]⟩ := rfl
  let bp := a.words.leading.past
  let dp := a.words.lower.past
  have hl : a.words.leading.rest = rawWord b++[false] :=
    (PublicNonmonicPowerIngress.padded_word b).symm
  have hd : a.words.lower.rest = rawWord d++[false] := by
    change (selectRoles r.roles r.tapes).t0.rest = _
    rw [show r = l.frame n p d.val [] from rfl,PublicNonmonicNormalizedLower.liveWord]
    exact (PublicNonmonicPowerIngress.padded_word d).symm
  have hw : a.words = ⟨⟨bp,rawWord b++[false]⟩,⟨dp,rawWord d++[false]⟩⟩ := by
    change a.words = ⟨⟨a.words.leading.past,rawWord b++[false]⟩,⟨a.words.lower.past,rawWord d++[false]⟩⟩
    rw [← hl,← hd]
  have hTag : a.mode = .tag := rfl
  have hStart : {a with mode := .tag,words := ⟨⟨bp,rawWord b++[false]⟩,⟨dp,rawWord d++[false]⟩⟩,output := ⟨[],[]⟩,guide := [.start]} = a := by
    rw [← hTag,← hw,← hOut,← hg]
  have heq : (rawWord d).length = (rawWord b).length := by simp [rawWord,canonicalBits_length]
  have hF := format_exact a (rawWord b) (rawWord d) bp dp heq (nonemptyWord b) (nonemptyWord d)
  dsimp only at hF
  rw [hStart] at hF
  have hc := literalCells d b (PublicNonmonicPowerIngress.nonmonic_gt_two b hb h₁)
  rw [hc,show (rawWord b).length = rawWidth p from canonicalBits_length _ _,← hw,← hg] at hF
  refine ⟨e,l,out,hExp,hL,?_⟩
  exact throughFormat _ _ a _ _ _ out hOld rfl hF

/-- Same actual physical packet, now identified with the unchanged
public dispatcher output for the original supplied input polynomial. -/
theorem raw_nonmonic_output {Context : Type*}
    (splitter : NativeBerlekampCaller.BalancedSplitPort p Context)
    (C₀ : Nat) (hC : 1 ≤ C₀) (prep : PublicDispatcher.LargePreparation p Context splitter C₀)
    (c b : ZMod p) (hb : b ≠ 0) (h₁ : b ≠ 1) :
    ∃ (e : List Bool) (l : Layout) (out : List Bool),
      ResultReissue.exponentFold e 0 = p-2 ∧ e.length = rawWidth p+1 ∧
      ChargedSegment tick (fromRaw p (PublicMonicLinearOutputTape.rawPair c b))
        (.formatting (finished (l.frame (rawWidth p+1) p (c*b⁻¹).val [])
          ⟨[],canonicalBits (rawWidth p+1) c.val⟩ (PublicNonmonicNormalizedLower.rawHold c b e)
          (emitPublic (PublicDispatcher.factor splitter C₀ hC prep (original c b)))))
        out (totalBudget c b e) := by
  rw [dispatcherCodec splitter C₀ hC prep c b hb]
  exact raw_nonmonic_packet c b hb h₁

end Reference

end PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicLinearOutput
