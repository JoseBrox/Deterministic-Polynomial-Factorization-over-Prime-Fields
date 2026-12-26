import FactorizationAlgebra.PublicSquarefreeDisposition
import FactorizationAlgebra.PublicNonmonicLinearOutput

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeBlockCodec

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (bank Ports Terminal saved)
open PublicSquarefreeDisposition (Result Carry actualResult useFirst)

set_option maxHeartbeats 1500000

private theorem next {S : Type} {tick : S → S × List Bool} {a b : S}
    (h : tick a = (b, [])) (n : Nat) :
    execute tick (n+1) a = execute tick n b := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem join {S : Type} {tick : S → S × List Bool} {a b c : S} {k n : Nat}
    (h : execute tick k a=(b,[])) (g : execute tick n b=(c,[])) :
    execute tick (k+n) a=(c,[]) := by simp only [execute_add,h,g,List.nil_append]

/- At every original separator the binary counter takes real ripple
and return steps. It starts as empty (zero), grows on carry-out,
and is LSB first on its own already blank word lane. -/
namespace Counter

inductive Mode where | scan | inc | incBack | back | done

structure State where
  mode : Mode
  source : PackedHead
  count : WordHead

def tick (s : State) : State × List Bool :=
  let v := match s.mode with
  | .scan =>
    match s.source.rest with
    | .data b :: t => {s with source := ⟨.data b::s.source.past,t⟩}
    | .sep :: t => {s with mode := .inc, source := ⟨.sep::s.source.past,t⟩}
    | [] => {s with mode := .back}
  | .inc =>
    match s.count.rest with
    | true :: t => {s with count := ⟨false::s.count.past,t⟩}
    | false :: t => {s with mode := .incBack, count := ⟨true::s.count.past,t⟩}
    | [] => {s with mode := .incBack, count := ⟨true::s.count.past,[]⟩}
  | .incBack =>
    match s.count.past with
    | b::t => {s with count := ⟨t,b::s.count.rest⟩}
    | [] => {s with mode := .scan}
  | .back =>
    match s.source.past with
    | b::t => {s with source := ⟨t,b::s.source.rest⟩}
    | [] => {s with mode := .done}
  | .done => s
  (v,[])

def succBits : List Bool → List Bool
  | [] => [true]
  | false::t => true::t
  | true::t => false::succBits t

def incCost : List Bool → Nat
  | true::t => incCost t+2
  | _ => 3

private theorem inc_back (ps rs : List Bool) (x : PackedHead) :
    execute tick (ps.length+1) ⟨.incBack,x,⟨ps,rs⟩⟩ =
      (⟨.scan,x,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons h t ih =>
    rw [List.length_cons,next (show tick ⟨.incBack,x,⟨h::t,rs⟩⟩ =
      (⟨.incBack,x,⟨t,h::rs⟩⟩,[]) from rfl),ih]
    simp [List.reverse_cons,List.append_assoc]

theorem increment_exact (bs ps : List Bool) (x : PackedHead) :
    execute tick (incCost bs+ps.length) ⟨.inc,x,⟨ps,bs⟩⟩ =
      (⟨.scan,x,⟨[],ps.reverse++succBits bs⟩⟩,[]) := by
  induction bs generalizing ps with
  | nil =>
    rw [show incCost []+ps.length=((true::ps).length+1)+1 by
      simp only [incCost,List.length_cons]; omega]
    rw [next (show tick ⟨.inc,x,⟨ps,[]⟩⟩ =
      (⟨.incBack,x,⟨true::ps,[]⟩⟩,[]) from rfl),inc_back]
    simp [succBits,List.reverse_cons]
  | cons b bs ih =>
    cases b with
    | false =>
      rw [show incCost (false::bs)+ps.length=((true::ps).length+1)+1 by
        simp only [incCost,List.length_cons]; omega]
      rw [next (show tick ⟨.inc,x,⟨ps,false::bs⟩⟩ =
        (⟨.incBack,x,⟨true::ps,bs⟩⟩,[]) from rfl),inc_back]
      simp [succBits,List.reverse_cons,List.append_assoc]
    | true =>
      rw [show incCost (true::bs)+ps.length=(incCost bs+(false::ps).length)+1 by
        simp only [incCost,List.length_cons]; omega]
      rw [next (show tick ⟨.inc,x,⟨ps,true::bs⟩⟩ =
        (⟨.inc,x,⟨false::ps,bs⟩⟩,[]) from rfl),ih]
      simp [succBits,List.reverse_cons,List.append_assoc]

private theorem scan_word (bs : List Bool) (ps rs : List PackedCell) (count : List Bool) :
    execute tick (bs.length+1) ⟨.scan,⟨ps,packet bs++rs⟩,⟨[],count⟩⟩ =
      (⟨.inc,⟨(packet bs).reverse++ps,rs⟩,⟨[],count⟩⟩,[]) := by
  induction bs generalizing ps with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    have T : tick ⟨.scan,⟨ps,packet (b::bs)++rs⟩,⟨[],count⟩⟩ =
        (⟨.scan,⟨.data b::ps,packet bs++rs⟩,⟨[],count⟩⟩,[]) := rfl
    rw [next T,ih]
    simp [packet,List.reverse_append,List.map_cons,List.reverse_cons,List.append_assoc]

private theorem finish_scan (ps rs : List PackedCell) (bs : List Bool) :
    execute tick (ps.length+1) ⟨.back,⟨ps,rs⟩,⟨[],bs⟩⟩ =
      (⟨.done,⟨[],ps.reverse++rs⟩,⟨[],bs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons h t ih =>
    rw [List.length_cons,next (show tick ⟨.back,⟨h::t,rs⟩,⟨[],bs⟩⟩ =
      (⟨.back,⟨t,h::rs⟩,⟨[],bs⟩⟩,[]) from rfl),ih]
    simp [List.reverse_cons,List.append_assoc]

def tally (ws : List (List Bool)) (bs : List Bool) : List Bool :=
  ws.foldl (fun c _ => succBits c) bs

def scanCost : List (List Bool) → List Bool → Nat
  | [],_ => 0
  | w::ws,bs => (w.length+1)+(incCost bs+scanCost ws (succBits bs))

def packed (ws : List (List Bool)) : List PackedCell := ws.flatMap packet

private theorem scan_all (ws : List (List Bool)) (ps : List PackedCell) (bs : List Bool) :
    execute tick (scanCost ws bs) ⟨.scan,⟨ps,packed ws⟩,⟨[],bs⟩⟩ =
      (⟨.scan,⟨(packed ws).reverse++ps,[]⟩,⟨[],tally ws bs⟩⟩,[]) := by
  induction ws generalizing ps bs with
  | nil => rfl
  | cons w ws ih =>
    have H := scan_word w ps (packed ws) bs
    have I := increment_exact bs [] ⟨(packet w).reverse++ps,packed ws⟩
    simp only [List.length_nil,Nat.add_zero,List.reverse_nil,List.nil_append] at I
    have R := ih ((packet w).reverse++ps) (succBits bs)
    simpa [scanCost,packed,tally,Nat.add_assoc,List.reverse_append,List.append_assoc] using join H (join I R)

def cost (ws : List (List Bool)) : Nat := scanCost ws []+(1+((packed ws).length+1))

theorem count_exact (ws : List (List Bool)) :
    execute tick (cost ws) ⟨.scan,⟨[],packed ws⟩,⟨[],[]⟩⟩ =
      (⟨.done,⟨[],packed ws⟩,⟨[],tally ws []⟩⟩,[]) := by
  have H := scan_all ws [] []
  simp only [List.append_nil] at H
  have I : execute tick 1 ⟨.scan,⟨(packed ws).reverse,[]⟩,⟨[],tally ws []⟩⟩ =
      (⟨.back,⟨(packed ws).reverse,[]⟩,⟨[],tally ws []⟩⟩,[]) := rfl
  have J := finish_scan (packed ws).reverse [] (tally ws [])
  simpa only [cost,List.length_reverse,List.reverse_reverse,List.append_nil] using join H (join I J)

end Counter

namespace Counter

theorem succ_value (bs : List Bool) :
    represented id (succBits bs)=represented id bs+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [succBits,represented,bitN,ih] <;> omega

theorem tally_value (ws : List (List Bool)) (bs : List Bool) :
    represented id (tally ws bs)=represented id bs+ws.length := by
  induction ws generalizing bs with
  | nil => simp [tally]
  | cons w ws ih =>
    change represented id (tally ws (succBits bs))=represented id bs+(ws.length+1)
    rw [ih,succ_value]
    omega

private def Canonical (bs : List Bool) : Prop := ∃ ps,bs=ps++[true]

private theorem succ_canonical (bs : List Bool) (h : bs=[] ∨ Canonical bs) :
    Canonical (succBits bs) := by
  induction bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · exact ⟨[],rfl⟩
      · exact ⟨[false],rfl⟩
    | cons c cs =>
      have H : Canonical (c::cs) := by
        rcases h with E|⟨ps,E⟩
        · contradiction
        · cases ps with
          | nil => simp at E
          | cons d ds => exact ⟨ds,(List.cons.inj E).2⟩
      cases b with
      | false =>
        obtain ⟨ps,E⟩ := H
        exact ⟨true::ps,congrArg (List.cons true) E⟩
      | true =>
        obtain ⟨ps,E⟩ := ih (Or.inr H)
        exact ⟨false::ps,congrArg (List.cons false) E⟩

private theorem tally_canonical (ws : List (List Bool)) (bs : List Bool)
    (h : bs=[] ∨ Canonical bs) (ne : ws≠[]) :
    Canonical (tally ws bs) := by
  induction ws generalizing bs with
  | nil => contradiction
  | cons w ws ih =>
    change Canonical (tally ws (succBits bs))
    have C := succ_canonical bs h
    cases ws with
    | nil => exact C
    | cons c cs => exact ih _ (Or.inr C) (by simp)

private theorem lower_top (ps : List Bool) :
    2^ps.length ≤ represented id (ps++[true]) := by
  induction ps with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons,Nat.pow_succ,List.cons_append,represented]
    omega

private theorem recovers (bs : List Bool) :
    canonicalBits bs.length (represented id bs)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    let k := represented id bs
    have H : represented id (b::bs)=bitN b+2*k := rfl
    have D : (bitN b+2*k)/2=k := by
      cases b with
      | false => simp [bitN]
      | true =>
        change (1+2*k)/2=k
        omega
    have B : low (bitN b+2*k)=b := by cases b <;> simp [low,bitN]
    change low (represented id (b::bs)) ::
      canonicalBits bs.length (represented id (b::bs)/2)=b::bs
    rw [H,B,D,ih]

theorem tally_bits (ws : List (List Bool)) (ne : ws≠[]) :
    tally ws [] = canonicalBits (width ws.length) ws.length := by
  let bs := tally ws []
  have H := tally_value ws []
  simp only [represented,Nat.zero_add] at H
  change represented id bs=ws.length at H
  obtain ⟨ps,E⟩ := tally_canonical ws [] (Or.inl rfl) ne
  have lo : 2^ps.length≤ws.length := by
    have L := lower_top ps
    rw [← E,H] at L
    exact L
  have hi : ws.length < 2^(ps.length+1) := by
    have Q := represented_lt id bs
    rw [H,show bs=ps++[true] from E,List.length_append] at Q
    exact Q
  have W : width ws.length=bs.length := by
    simp [width,Nat.log_eq_of_pow_le_of_lt_pow lo hi,show bs=ps++[true] from E]
  change bs=canonicalBits (width ws.length) ws.length
  calc
    bs=canonicalBits bs.length (represented id bs) := (recovers bs).symm
    _=canonicalBits (width ws.length) ws.length := by rw [H,W]

end Counter

namespace Writer

inductive Mode where | tag | width | clear | first | pending (bit : Bool) | back | done | bad

structure State where
  mode : Mode
  source : PackedHead
  tags : PackedHead
  count : WordHead
  out : PackedHead

/-- Copy the *actual* next tag token. The true LSB counter word is
copied, framed, and erased while rewinding. The scalar serializer
holds one bit pending so the authenticated padding zero, and only
that zero, is suppressed at each separator. -/
def tickMode (keepPad : Bool) (s : State) : State × List Bool :=
  let v := match s.mode with
  | .tag =>
    match s.tags.rest,s.out.rest with
    | x::xs,[] =>
      let m := match x with | .sep => Mode.width | .data _ => .tag
      {s with mode := m,tags := ⟨x::s.tags.past,xs⟩,out := ⟨x::s.out.past,[]⟩}
    | _,_ => {s with mode := .bad}
  | .width =>
    match s.count.rest,s.out.rest with
    | b::bs,[] =>
      {s with count := ⟨b::s.count.past,bs⟩,out := ⟨.data b::s.out.past,[]⟩}
    | [],[] => {s with mode := .clear,out := ⟨.sep::s.out.past,[]⟩}
    | _,_ => {s with mode := .bad}
  | .clear =>
    match s.count.past with
    | _::bs => {s with count := ⟨bs,[]⟩}
    | [] => {s with mode := .first}
  | .first =>
    match s.source.rest with
    | .data b::bs =>
      let moved := {s with mode := .pending b,source := ⟨.data b::s.source.past,bs⟩}
      if keepPad then
        match s.out.rest with
        | [] => {moved with out := ⟨.data b::s.out.past,[]⟩}
        | _::_ => {s with mode := .bad}
      else moved
    | [] => {s with mode := .back}
    | .sep::_ => {s with mode := .bad}
  | .pending q =>
    match s.source.rest,s.out.rest with
    | .data b::bs,[] =>
      ⟨.pending b,⟨.data b::s.source.past,bs⟩,s.tags,s.count,⟨.data (if keepPad then b else q)::s.out.past,[]⟩⟩
    | .sep::bs,[] =>
      if q then {s with mode := .bad}
      else {s with mode := .first,source := ⟨.sep::s.source.past,bs⟩,out := ⟨.sep::s.out.past,[]⟩}
    | _,_ => {s with mode := .bad}
  | .back =>
    match s.source.past with
    | b::bs => {s with source := ⟨bs,b::s.source.rest⟩}
    | [] => {s with mode := .done}
  | .done | .bad => s
  (v,[])

def tick : State → State × List Bool := tickMode false

private theorem tag_word (keepPad : Bool) (bs : List Bool) (ts os : List PackedCell)
    (source : PackedHead) (count : WordHead) (unread : List PackedCell) :
    execute (tickMode keepPad) (bs.length+1) ⟨.tag,source,⟨ts,packet bs++unread⟩,count,⟨os,[]⟩⟩ =
      (⟨.width,source,⟨(packet bs).reverse++ts,unread⟩,count,
        ⟨(packet bs).reverse++os,[]⟩⟩,[]) := by
  induction bs generalizing ts os with
  | nil => rfl
  | cons b bs ih =>
    have T : tickMode keepPad ⟨.tag,source,⟨ts,packet (b::bs)++unread⟩,count,⟨os,[]⟩⟩ =
        (⟨.tag,source,⟨.data b::ts,packet bs++unread⟩,count,⟨.data b::os,[]⟩⟩,[]) := rfl
    rw [List.length_cons,next T,ih]
    simp [packet,List.reverse_append,List.map_cons,List.reverse_cons,List.append_assoc]

private theorem width_word (keepPad : Bool) (bs us : List Bool) (os : List PackedCell)
    (source tags : PackedHead) :
    execute (tickMode keepPad) (bs.length+1) ⟨.width,source,tags,⟨us,bs⟩,⟨os,[]⟩⟩ =
      (⟨.clear,source,tags,⟨bs.reverse++us,[]⟩,⟨(packet bs).reverse++os,[]⟩⟩,[]) := by
  induction bs generalizing us os with
  | nil => rfl
  | cons b bs ih =>
    have T : tickMode keepPad ⟨.width,source,tags,⟨us,b::bs⟩,⟨os,[]⟩⟩ =
        (⟨.width,source,tags,⟨b::us,bs⟩,⟨.data b::os,[]⟩⟩,[]) := rfl
    rw [List.length_cons,next T,ih]
    simp [packet,List.reverse_append,List.map_cons,List.reverse_cons,List.append_assoc]

private theorem clear_word (keepPad : Bool) (bs : List Bool) (source tags out : PackedHead) :
    execute (tickMode keepPad) (bs.length+1) ⟨.clear,source,tags,⟨bs,[]⟩,out⟩ =
      (⟨.first,source,tags,⟨[],[]⟩,out⟩,[]) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,next (show tickMode keepPad ⟨.clear,source,tags,⟨b::bs,[]⟩,out⟩ =
      (⟨.clear,source,tags,⟨bs,[]⟩,out⟩,[]) from rfl),ih]

def wireBits (keepPad : Bool) (bs : List Bool) : List Bool :=
  if keepPad then bs++[false] else bs

private def pendingBits (keepPad b : Bool) (bs : List Bool) : List Bool :=
  if keepPad then bs++[false] else b::bs

private theorem pending_word (keepPad : Bool) (b : Bool) (bs : List Bool) (ps rs os : List PackedCell)
    (tags : PackedHead) :
    execute (tickMode keepPad) (bs.length+2)
      ⟨.pending b,⟨ps,packet (bs++[false])++rs⟩,tags,⟨[],[]⟩,⟨os,[]⟩⟩ =
      (⟨.first,⟨(packet (bs++[false])).reverse++ps,rs⟩,tags,⟨[],[]⟩,
        ⟨(packet (pendingBits keepPad b bs)).reverse++os,[]⟩⟩,[]) := by
  induction bs generalizing b ps os with
  | nil => cases keepPad <;> rfl
  | cons c bs ih =>
    have T : tickMode keepPad ⟨.pending b,⟨ps,packet ((c::bs)++[false])++rs⟩,tags,⟨[],[]⟩,⟨os,[]⟩⟩ =
        (⟨.pending c,⟨.data c::ps,packet (bs++[false])++rs⟩,tags,⟨[],[]⟩,
          ⟨.data (if keepPad then c else b)::os,[]⟩⟩,[]) := rfl
    rw [show (c::bs).length+2=(bs.length+2)+1 by simp, next T,ih]
    cases keepPad <;> simp [pendingBits,packet,List.reverse_append,List.map_cons,List.reverse_cons,List.append_assoc]

private theorem scalar_word (keepPad : Bool) (bs : List Bool) (ps rs os : List PackedCell)
    (tags : PackedHead) (ne : bs≠[]) :
    execute (tickMode keepPad) (bs.length+2)
      ⟨.first,⟨ps,packet (bs++[false])++rs⟩,tags,⟨[],[]⟩,⟨os,[]⟩⟩ =
      (⟨.first,⟨(packet (bs++[false])).reverse++ps,rs⟩,tags,⟨[],[]⟩,
        ⟨(packet (wireBits keepPad bs)).reverse++os,[]⟩⟩,[]) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have T : tickMode keepPad ⟨.first,⟨ps,packet ((b::bs)++[false])++rs⟩,tags,⟨[],[]⟩,⟨os,[]⟩⟩ =
        (⟨.pending b,⟨.data b::ps,packet (bs++[false])++rs⟩,tags,⟨[],[]⟩,
          ⟨(if keepPad then [.data b] else [])++os,[]⟩⟩,[]) := by cases keepPad <;> rfl
    rw [show (b::bs).length+2=(bs.length+2)+1 by simp, next T,pending_word keepPad]
    cases keepPad <;> simp [wireBits,pendingBits,packet,List.reverse_append,List.map_cons,List.reverse_cons,List.append_assoc]

def scalarCost (ws : List (List Bool)) : Nat := (ws.map (·.length+2)).sum

def padded (ws : List (List Bool)) : List PackedCell :=
  Counter.packed (ws.map (·++[false]))

def coeffCells (keepPad : Bool) (ws : List (List Bool)) : List PackedCell :=
  if keepPad then padded ws else Counter.packed ws

private theorem coeffCells_cons (keepPad : Bool) (bs : List Bool) (ws : List (List Bool)) :
    coeffCells keepPad (bs::ws)=packet (wireBits keepPad bs)++coeffCells keepPad ws := by
  cases keepPad <;> rfl

theorem coeffCells_pad_length (ws : List (List Bool)) :
    (coeffCells true ws).length=(coeffCells false ws).length+ws.length := by
  induction ws with
  | nil => rfl
  | cons bs ws ih =>
    rw [coeffCells_cons,coeffCells_cons,List.length_append,List.length_append,ih]
    simp [wireBits,packet]
    omega

private theorem scalar_words (keepPad : Bool) (ws : List (List Bool)) (good : ∀ bs ∈ ws,bs≠[])
    (ps os : List PackedCell) (tags : PackedHead) :
    execute (tickMode keepPad) (scalarCost ws)
      ⟨.first,⟨ps,padded ws⟩,tags,⟨[],[]⟩,⟨os,[]⟩⟩ =
      (⟨.first,⟨(padded ws).reverse++ps,[]⟩,tags,⟨[],[]⟩,
        ⟨(coeffCells keepPad ws).reverse++os,[]⟩⟩,[]) := by
  induction ws generalizing ps os with
  | nil => cases keepPad <;> rfl
  | cons bs ws ih =>
    have H := scalar_word keepPad bs ps (padded ws) os tags (good _ List.mem_cons_self)
    have G := ih (fun w h => good w (List.mem_cons_of_mem _ h))
      ((packet (bs++[false])).reverse++ps) ((packet (wireBits keepPad bs)).reverse++os)
    simpa [scalarCost,padded,Counter.packed,coeffCells_cons,List.reverse_append,List.append_assoc] using join H G

private theorem back_source (keepPad : Bool) (ps rs : List PackedCell) (tags out : PackedHead) :
    execute (tickMode keepPad) (ps.length+1) ⟨.back,⟨ps,rs⟩,tags,⟨[],[]⟩,out⟩ =
      (⟨.done,⟨[],ps.reverse++rs⟩,tags,⟨[],[]⟩,out⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,next (show tickMode keepPad ⟨.back,⟨b::bs,rs⟩,tags,⟨[],[]⟩,out⟩ =
      (⟨.back,⟨bs,b::rs⟩,tags,⟨[],[]⟩,out⟩,[]) from rfl),ih]
    simp [List.reverse_cons,List.append_assoc]

def cellsMode (keepPad : Bool) (tag count : List Bool) (ws : List (List Bool)) : List PackedCell :=
  packet tag++packet count++coeffCells keepPad ws

def cells (tag count : List Bool) (ws : List (List Bool)) : List PackedCell :=
  packet tag++packet count++Counter.packed ws

def cost (tag count : List Bool) (ws : List (List Bool)) : Nat :=
  (tag.length+1)+((count.length+1)+((count.length+1)+
    (scalarCost ws+(1+((padded ws).length+1)))))

/-- The suffix after a tag already written at the right fence. Its
counter and source loans are the same ones used by the full writer. -/
def widthCost (count : List Bool) (ws : List (List Bool)) : Nat :=
  (count.length+1)+((count.length+1)+(scalarCost ws+(1+((padded ws).length+1))))

theorem write_exact_from_width (keepPad : Bool) (count : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (tags : PackedHead) (os : List PackedCell) :
    execute (tickMode keepPad) (widthCost count ws)
      ⟨.width,⟨[],padded ws⟩,tags,⟨[],count⟩,⟨os,[]⟩⟩ =
      (⟨.done,⟨[],padded ws⟩,tags,⟨[],[]⟩,
        ⟨(packet count++coeffCells keepPad ws).reverse++os,[]⟩⟩,[]) := by
  let x : PackedHead := ⟨[],padded ws⟩
  let oc := (packet count).reverse++os
  have B := width_word keepPad count [] os x tags
  simp only [List.append_nil] at B
  have C := clear_word keepPad count.reverse x tags ⟨oc,[]⟩
  simp only [List.length_reverse] at C
  have D := scalar_words keepPad ws good [] oc tags
  simp only [List.append_nil] at D
  let o : PackedHead := ⟨(coeffCells keepPad ws).reverse++oc,[]⟩
  have E : execute (tickMode keepPad) 1 ⟨.first,⟨(padded ws).reverse,[]⟩,tags,⟨[],[]⟩,o⟩ =
      (⟨.back,⟨(padded ws).reverse,[]⟩,tags,⟨[],[]⟩,o⟩,[]) := rfl
  have F := back_source keepPad (padded ws).reverse [] tags o
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at F
  simpa only [widthCost,o,oc,x,List.reverse_append,List.append_assoc] using
    join B (join C (join D (join E F)))

theorem write_exact_mode (keepPad : Bool) (tag count : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (ts rest os : List PackedCell) :
    execute (tickMode keepPad) (cost tag count ws)
      ⟨.tag,⟨[],padded ws⟩,⟨ts,packet tag++rest⟩,⟨[],count⟩,⟨os,[]⟩⟩ =
      (⟨.done,⟨[],padded ws⟩,⟨(packet tag).reverse++ts,rest⟩,⟨[],[]⟩,
        ⟨(cellsMode keepPad tag count ws).reverse++os,[]⟩⟩,[]) := by
  let x : PackedHead := ⟨[],padded ws⟩
  let t : PackedHead := ⟨(packet tag).reverse++ts,rest⟩
  have A := tag_word keepPad tag ts os x ⟨[],count⟩ rest
  have B := write_exact_from_width keepPad count ws good t ((packet tag).reverse++os)
  simpa only [cost,widthCost,cellsMode,x,t,List.reverse_append,List.append_assoc] using join A B

theorem write_exact (tag count : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (ts rest os : List PackedCell) :
    execute tick (cost tag count ws)
      ⟨.tag,⟨[],padded ws⟩,⟨ts,packet tag++rest⟩,⟨[],count⟩,⟨os,[]⟩⟩ =
      (⟨.done,⟨[],padded ws⟩,⟨(packet tag).reverse++ts,rest⟩,⟨[],[]⟩,
        ⟨(cells tag count ws).reverse++os,[]⟩⟩,[]) :=
  write_exact_mode false tag count ws good ts rest os

end Writer

open PublicHigherNormalizeRows (Row)

structure Keep where
  row : Row
  one : WordHead
  unit : PackedHead

inductive Side where
  | first (c : PackedHead)
  | last (emitOne : Bool) (z : PackedHead)

inductive State where
  | prior (r : Result)
  | count (s : Counter.State) (side : Side) (keep : Keep) (tags out : PackedHead)
  | write (s : Writer.State) (side : Side) (keep : Keep)
  | returnTags (r : Result)
  | returnOutput (r : Result)
  | ready (r : Result)
  | bad (r : Result)

def parked (r : Result) : Keep := ⟨r.carry.row,r.previousOne,r.nextC⟩

def launch (r : Result) : State :=
  let (s,k) := if r.emitOne then (r.carry.z,Side.first r.carry.nextW)
    else (r.carry.nextW,Side.last false r.carry.z)
  .count ⟨.scan,s,r.carry.spareCoefficient⟩ k (parked r) r.tags r.carry.spareDivisor

def beginWriting (s : Counter.State) (side : Side) (keep : Keep) (tags out : PackedHead) : State :=
  .write ⟨.tag,s.source,tags,s.count,out⟩ side keep

def written (s : Writer.State) (side : Side) (keep : Keep) : State :=
  match side with
  | .first c => .count ⟨.scan,c,s.count⟩ (.last true s.source) keep s.tags s.out
  | .last emitOne z => .returnTags
      ⟨emitOne,⟨keep.row,z,s.source,s.out,s.count⟩,keep.one,keep.unit,s.tags⟩

def tick : State → State × List Bool
  | .prior r =>
      if r.carry.z.past.isEmpty && r.carry.nextW.past.isEmpty && r.tags.past.isEmpty &&
          r.carry.spareDivisor.past.isEmpty && r.carry.spareDivisor.rest.isEmpty &&
          r.carry.spareCoefficient.past.isEmpty && r.carry.spareCoefficient.rest.isEmpty
      then (launch r,[]) else (.bad r,[])
  | .count s side keep tags out =>
      match s.mode with
      | .done => (beginWriting s side keep tags out,[])
      | _ => let q := Counter.tick s; (.count q.1 side keep tags out,q.2)
  | .write s side keep =>
      match s.mode with
      | .done => (written s side keep,[])
      | _ => let q := Writer.tick s; (.write q.1 side keep,q.2)
  | .returnTags r =>
      match r.tags.past with
      | c::cs => (.returnTags {r with tags := ⟨cs,c::r.tags.rest⟩},[])
      | [] => if r.tags.rest.isEmpty then (.bad r,[]) else (.returnOutput r,[])
  | .returnOutput r =>
      match r.carry.spareDivisor.past with
      | c::cs => (.returnOutput {r with carry := {r.carry with
          spareDivisor := ⟨cs,c::r.carry.spareDivisor.rest⟩}},[])
      | [] => (.ready r,[])
  | s@(.ready _) | s@(.bad _) => (s,[])

/-- Standard exact-run relay with one paid first-stop handoff. A
subphase allowed to idle after its own stop is never forced to idle
on the integrated clock. -/
private theorem relay {A B : Type} {dst : B → B × List Bool} (src : A → A × List Bool) (test : A → Bool)
    (wrap finish : A → B)
    (pass : ∀ a, test a=false → dst (wrap a)=(wrap (src a).1,(src a).2))
    (stop : ∀ a, test a=true → dst (wrap a)=(finish a,[]))
    (idle : ∀ a, test a=true → src a=(a,[]))
    (n : Nat) (a b : A) (H : execute src n a=(b,[])) (B : test b=true) :
    ChargedSegment dst (wrap a) (finish b) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    have E : a=b := congrArg Prod.fst H
    subst a
    refine ⟨1,Nat.le_refl _,?_⟩
    rw [next (stop b B) 0]
    rfl
  | succ n ih =>
    cases K : test a with
    | false =>
      have F : (src a).2 ++ (execute src n (src a).1).2 = [] := congrArg Prod.snd H
      obtain ⟨E₁,E₂⟩ := List.append_eq_nil_iff.mp F
      have W₁ : (execute src n (src a).1).1=b := congrArg Prod.fst H
      have W : execute src n (src a).1=(b,[]) := Prod.ext W₁ E₂
      obtain ⟨m,M,R⟩ := ih (src a).1 W
      refine ⟨m+1,by omega,?_⟩
      rw [next (by rw [pass a K,E₁]) m,R]
    | true =>
      have alone : ∀ m, execute src m a=(a,[]) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih' => rw [next (idle a K),ih']
      rw [alone] at H
      have E : a=b := congrArg Prod.fst H
      subst a
      exact ⟨1,by omega,by rw [next (stop b B) 0]; rfl⟩

private def counted (s : Counter.State) : Bool :=
  match s.mode with | .done => true | _ => false
private def authored (s : Writer.State) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem relay_counter (side : Side) (k : Keep) (tags out : PackedHead)
    (a b : Counter.State) (n : Nat) (H : execute Counter.tick n a=(b,[])) (B : counted b=true) :
    ChargedSegment tick (.count a side k tags out) (beginWriting b side k tags out) [] (n+1) := by
  apply relay Counter.tick counted (fun s => .count s side k tags out)
    (fun s => beginWriting s side k tags out) _ _ _ n a b H B
  all_goals intro s K; rcases s with ⟨m,_,_⟩; cases m <;> first | rfl | cases K

private theorem relay_writer (side : Side) (k : Keep) (a b : Writer.State)
    (n : Nat) (H : execute Writer.tick n a=(b,[])) (B : authored b=true) :
    ChargedSegment tick (.write a side k) (written b side k) [] (n+1) := by
  apply relay Writer.tick authored (fun s => .write s side k) (fun s => written s side k)
    _ _ _ n a b H B
  all_goals intro s K; rcases s with ⟨m,_,_,_,_⟩; cases m <;> first | rfl | cases K

def tagBits (n : Nat) : List Bool := canonicalBits (width n) n

def rowCount (ws : List (List Bool)) : List Bool := Counter.tally (ws.map (·++[false])) []

def blockCost (tag : List Bool) (ws : List (List Bool)) : Nat :=
  (Counter.cost (ws.map (·++[false]))+1)+(Writer.cost tag (rowCount ws) ws+1)

/-- The next actual word on the tag tape, the real count of the
unchanged source, and precisely the next coefficient words produce
one block. No caller-mounted count or new source is supplied. -/
theorem one_block (ws : List (List Bool)) (good : ∀ bs ∈ ws,bs≠[])
    (tag : List Bool) (ts unread os : List PackedCell) (side : Side) (keep : Keep) :
    ChargedSegment tick
      (.count ⟨.scan,⟨[],Writer.padded ws⟩,⟨[],[]⟩⟩ side keep
        ⟨ts,packet tag++unread⟩ ⟨os,[]⟩)
      (written ⟨.done,⟨[],Writer.padded ws⟩,⟨(packet tag).reverse++ts,unread⟩,
        ⟨[],[]⟩,⟨(Writer.cells tag (rowCount ws) ws).reverse++os,[]⟩⟩ side keep)
      [] (blockCost tag ws) := by
  have C := Counter.count_exact (ws.map (·++[false]))
  have A := relay_counter side keep ⟨ts,packet tag++unread⟩ ⟨os,[]⟩ _ _ _ C rfl
  have W := Writer.write_exact tag (rowCount ws) ws good ts unread os
  have B := relay_writer side keep _ _ _ W rfl
  exact A.join B

private theorem return_output (r : Result) (l t : List PackedCell) :
    execute tick (l.length+1) (.returnOutput
      {r with carry := {r.carry with spareDivisor := ⟨l,t⟩}}) =
      (.ready {r with carry := {r.carry with spareDivisor := ⟨[],l.reverse++t⟩}},[]) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have T : tick (.returnOutput {r with carry := {r.carry with spareDivisor := ⟨a::l,t⟩}}) =
      (.returnOutput {r with carry := {r.carry with spareDivisor := ⟨l,a::t⟩}},[]) := rfl
    rw [List.length_cons,next T,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem return_tags (r : Result) (l t : List PackedCell) (H : l.reverse++t≠[]) :
    execute tick (l.length+1) (.returnTags {r with tags := ⟨l,t⟩}) =
      (.returnOutput {r with tags := ⟨[],l.reverse++t⟩},[]) := by
  induction l generalizing t with
  | nil => simp [tick,execute,show t≠[] from H]
  | cons a l ih =>
    have T : tick (.returnTags {r with tags := ⟨a::l,t⟩}) =
      (.returnTags {r with tags := ⟨l,a::t⟩},[]) := rfl
    rw [List.length_cons,next T,ih (a::t) (by rw [List.reverse_cons,List.append_assoc] at H; exact H)]
    simp [List.reverse_cons,List.append_assoc]

def tapeBlock (tag : Nat) (ws : List (List Bool)) : List PackedCell :=
  Writer.cells (tagBits tag) (rowCount ws) ws

def tapeBlockMode (keepPad : Bool) (tag : Nat) (ws : List (List Bool)) : List PackedCell :=
  Writer.cellsMode keepPad (tagBits tag) (rowCount ws) ws

theorem tapeBlockMode_pad_length (tag : Nat) (ws : List (List Bool)) :
    (tapeBlockMode true tag ws).length=(tapeBlockMode false tag ws).length+ws.length := by
  simp only [tapeBlockMode,Writer.cellsMode,List.length_append,Writer.coeffCells_pad_length,Nat.add_assoc]



def blockPrefix (emitOne : Bool) (zs cs : List (List Bool)) : List PackedCell :=
  (if emitOne then tapeBlock 1 zs else []) ++ tapeBlock 2 cs

def mounted (emitOne : Bool) (k : Keep) (zs cs : List (List Bool)) : Result :=
  ⟨emitOne,⟨k.row,⟨[],Writer.padded zs⟩,⟨[],Writer.padded cs⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
    k.one,k.unit,⟨[],PublicSquarefreeDisposition.tagCells emitOne⟩⟩

def serialized (r : Result) (wire : List PackedCell) : Result :=
  {r with carry := {r.carry with spareDivisor := ⟨[],wire⟩}}

private def pendingWire (r : Result) (wire : List PackedCell) : Result :=
  {r with carry := {r.carry with spareDivisor := ⟨wire.reverse,[]⟩}}

def prefixBudget (emitOne : Bool) (zs cs : List (List Bool)) : Nat :=
  1+((if emitOne then blockCost (tagBits 1) zs else 0)+
    (blockCost (tagBits 2) cs+
      (((PublicSquarefreeDisposition.tagCells emitOne).length+1)+
        ((blockPrefix emitOne zs cs).length+1))))

/-- At the final cut every original head is restored, the reused
counter is clean, and only the old blank packed output lane differs.
No scan of the z coefficients takes place on the suppression route. -/
theorem prefix_actual (emitOne : Bool) (k : Keep) (zs cs : List (List Bool))
    (zh : ∀ bs ∈ zs,bs≠[]) (ch : ∀ bs ∈ cs,bs≠[]) :
    let r := mounted emitOne k zs cs
    let out := blockPrefix emitOne zs cs
    ChargedSegment tick (.prior r) (.ready (serialized r out)) [] (prefixBudget emitOne zs cs) := by
  dsimp only
  cases emitOne with
  | false =>
    let r := mounted false k zs cs
    let out := tapeBlock 2 cs
    let t := natFrame 2
    have I : ChargedSegment tick (.prior r)
        (.count ⟨.scan,⟨[],Writer.padded cs⟩,⟨[],[]⟩⟩ (.last false ⟨[],Writer.padded zs⟩)
          k ⟨[],packet (tagBits 2)++[]⟩ ⟨[],[]⟩) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
    have C := one_block cs ch (tagBits 2) [] [] [] (.last false ⟨[],Writer.padded zs⟩) k
    simp only [written,List.append_nil] at C
    have A := return_tags (pendingWire r out) t.reverse [] (by decide)
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at A
    have A' : ChargedSegment tick (.returnTags
        {pendingWire r out with tags := ⟨t.reverse,[]⟩})
        (.returnOutput (pendingWire r out)) [] (t.length+1) := ⟨_,Nat.le_refl _,A⟩
    have B := return_output r out.reverse []
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
    have B' : ChargedSegment tick (.returnOutput (pendingWire r out))
         (.ready (serialized r out)) [] (out.length+1) := ⟨_,Nat.le_refl _,B⟩
    have J := A'.join B'
    simpa only [prefixBudget,r,out,t,blockPrefix,ite_false,List.nil_append,Nat.zero_add,
      Bool.false_eq_true,PublicSquarefreeDisposition.tagCells] using I.join (C.join J)
  | true =>
    let r := mounted true k zs cs
    let out := tapeBlock 1 zs++tapeBlock 2 cs
    let t := natFrame 1++natFrame 2
    have I : ChargedSegment tick (.prior r)
        (.count ⟨.scan,⟨[],Writer.padded zs⟩,⟨[],[]⟩⟩ (.first ⟨[],Writer.padded cs⟩)
          k ⟨[],packet (tagBits 1)++natFrame 2⟩ ⟨[],[]⟩) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
    have Z := one_block zs zh (tagBits 1) [] (natFrame 2) [] (.first ⟨[],Writer.padded cs⟩) k
    simp only [written,List.append_nil] at Z
    have C := one_block cs ch (tagBits 2) (natFrame 1).reverse [] (tapeBlock 1 zs).reverse
      (.last true ⟨[],Writer.padded zs⟩) k
    simp only [written] at C
    have A := return_tags (pendingWire r out) t.reverse [] (by decide)
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at A
    have A' : ChargedSegment tick (.returnTags
        {pendingWire r out with tags := ⟨t.reverse,[]⟩})
        (.returnOutput (pendingWire r out)) [] (t.length+1) := ⟨_,Nat.le_refl _,A⟩
    have B := return_output r out.reverse []
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
    have B' : ChargedSegment tick (.returnOutput (pendingWire r out))
         (.ready (serialized r out)) [] (out.length+1) := ⟨_,Nat.le_refl _,B⟩
    have J := A'.join B'
    simp only [r,out,t,pendingWire,mounted,List.reverse_append] at J
    simpa only [prefixBudget,r,out,t,blockPrefix,mounted,ite_true,List.nil_append,PublicSquarefreeDisposition.tagCells] using I.join (Z.join (C.join J))

section Field
variable {p : Nat} [Fact p.Prime]

def words (cs : List (ZMod p)) : List (List Bool) := cs.map rawWord

omit [Fact p.Prime] in
private theorem padded_words (cs : List (ZMod p)) : Writer.padded (words cs)=paddedCoefficients cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change packet (rawWord a++[false])++Writer.padded (words cs)=
      packet (rawWord a++[false])++paddedCoefficients cs
    rw [ih]

private theorem words_nonempty (cs : List (ZMod p)) :
    ∀ bs∈words cs,bs≠[] := by
  intro bs H E
  obtain ⟨a,_,R⟩ := List.mem_map.mp H
  have P := (Fact.out : p.Prime).one_lt
  have B : 0<rawWidth p := Nat.clog_pos (by decide) P
  have L := canonicalBits_length (rawWidth p) a.val
  change (rawWord a).length=rawWidth p at L
  rw [R,E,List.length_nil] at L
  omega

private theorem canonical_ne (cs : List (ZMod p)) (hc : CanonicalDense cs) : cs≠[] := by
  intro H
  rw [H] at hc
  rcases hc with F|F <;> simp at F

theorem dense_ofDense (cs : List (ZMod p)) (hc : CanonicalDense cs) :
    dense (ofDense cs)=cs := by
  have N : 0<cs.length := List.length_pos_iff.mpr (canonical_ne cs hc)
  have D : (ofDense cs).natDegree+1=cs.length := by rw [ofDense_degree cs hc]; omega
  apply List.ext_getElem (by simp [dense,D])
  intro i hi hj
  have E : (dense (ofDense cs))[i]'hi = (ofDense cs).coeff i :=
    List.getElem_ofFn (f := fun j : Fin ((ofDense cs).natDegree+1) => (ofDense cs).coeff j)
      (i := i) (by simpa only [dense] using hi)
  rw [E]
  change cs[i]?.getD 0=cs[i]
  rw [List.getElem?_eq_getElem hj]
  rfl

theorem block_exact_mode (keepPad : Bool) (hw : width p=rawWidth p+keepPad.toNat)
    (tag : Nat) (cs : List (ZMod p)) (hc : CanonicalDense cs) :
    tapeBlockMode keepPad tag (words cs)=factorFrame (ofDense cs,tag) := by
  have ne : (words cs).map (·++[false])≠[] := by
    have D := canonical_ne cs hc
    cases cs <;> simp [words] at D ⊢
  have T := Counter.tally_bits ((words cs).map (·++[false])) ne
  have V : Writer.coeffCells keepPad (words cs)=cs.flatMap scalarFrame := by
    clear T ne hc tag
    induction cs with
    | nil => cases keepPad <;> rfl
    | cons a cs ih =>
      change Writer.coeffCells keepPad (rawWord a::words cs)=scalarFrame a++cs.flatMap scalarFrame
      rw [Writer.coeffCells_cons,ih]
      have S : packet (Writer.wireBits keepPad (rawWord a))=scalarFrame a := by
        cases keepPad with
        | false =>
          have h : width p=rawWidth p := by simpa using hw
          simp [Writer.wireBits,scalarFrame,rawWord,h]
        | true =>
          have h : width p=rawWidth p+1 := by exact hw
          simp [Writer.wireBits,scalarFrame,PublicNonmonicPowerIngress.padded_word,
            PublicNonmonicPowerIngress.mountedWidth,h]
      rw [S]
  change Writer.cellsMode keepPad (tagBits tag) (rowCount (words cs)) (words cs)=_
  rw [show rowCount (words cs)=canonicalBits (width cs.length) cs.length from by
    simpa only [rowCount,words,List.length_map] using T]
  simp only [Writer.cellsMode,tagBits,V,factorFrame,dense_ofDense cs hc,natFrame]

theorem block_exact (pOdd : 2<p) (tag : Nat) (cs : List (ZMod p)) (hc : CanonicalDense cs) :
    tapeBlock tag (words cs)=factorFrame (ofDense cs,tag) := by
  have ne : (words cs).map (·++[false])≠[] := by
    have D := canonical_ne cs hc
    cases cs <;> simp [words] at D ⊢
  have T := Counter.tally_bits ((words cs).map (·++[false])) ne
  have V : Counter.packed (words cs)=cs.flatMap scalarFrame := by
    clear T ne hc tag
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      change packet (rawWord a)++Counter.packed (words cs)=scalarFrame a++cs.flatMap scalarFrame
      rw [ih,rawWord,scalarFrame,PublicNonmonicLinearOutput.nonmonic_width pOdd]
  change Writer.cells (tagBits tag) (rowCount (words cs)) (words cs)=_
  rw [show rowCount (words cs)=canonicalBits (width cs.length) cs.length from by
    simpa only [rowCount,words,List.length_map] using T]
  simp only [Writer.cells,tagBits,V,factorFrame,dense_ofDense cs hc,natFrame]

namespace MountedPrimeBlock

open PublicNonmonicLinearOutput (Pulse pulseTick wordCost)
open PublicSquarefreeDisposition (UnitWriter unitTick)

/-- These phases own, in turn, the live modulus and output fence, the
real coefficient counter, and the original writer after its tag. -/
inductive State where
  | start (source : PackedHead) (modulus : WordHead) (guide : List Cell)
      (w : PublicRemainderSecond.Workspace)
  | evenTag (source tags : PackedHead) (count : WordHead) (guide : List Cell) (tag : UnitWriter)
  | oddTag (source tags : PackedHead) (count : WordHead) (tag : Pulse)
  | count (keepPad : Bool) (modulus : WordHead) (guide : List Cell)
      (tags out : PackedHead) (s : Counter.State)
  | write (keepPad : Bool) (modulus : WordHead) (guide : List Cell) (s : Writer.State)

def tick : State → State × List Bool
  | .start source p guide w =>
    if p.rest.head? == some false then
      (.evenTag source w.divisor w.coefficient guide ⟨.issue,p,w.target⟩,[])
    else (.oddTag source w.divisor w.coefficient ⟨.first,false,p,w.target,guide⟩,[])
  | .evenTag source tags count guide s =>
    match s.mode with
    | .backOutput => (.count true s.source guide tags s.lane ⟨.scan,source,count⟩,[])
    | _ => let q := unitTick s; (.evenTag source tags count guide q.1,q.2)
  | .oddTag source tags count s =>
    match s.mode with
    | .done => (.count false s.source s.guide tags s.output ⟨.scan,source,count⟩,[])
    | _ => let q := pulseTick s; (.oddTag source tags count q.1,q.2)
  | .count pad p guide tags out s =>
    match s.mode with
    | .done => (.write pad p guide ⟨.width,s.source,tags,s.count,out⟩,[])
    | _ => let q := Counter.tick s; (.count pad p guide tags out q.1,q.2)
  | .write pad p guide s =>
    let q := Writer.tickMode pad s
    (.write pad p guide q.1,q.2)

private def oddDone (s : Pulse) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem toCount (source tags : PackedHead) (count : WordHead)
    (s z : Pulse) (t : ℕ) (H : execute pulseTick t s=(z,[])) (D : oddDone z=true) :
    ChargedSegment tick (.oddTag source tags count s)
      (.count false z.source z.guide tags z.output ⟨.scan,source,count⟩) [] (t+1) := by
  refine relay pulseTick oddDone (State.oddTag source tags count)
    (fun s => .count false s.source s.guide tags s.output ⟨.scan,source,count⟩)
    ?_ ?_ ?_ t s z H D
  all_goals
    rintro ⟨m,one,src,out,g⟩ h
    cases m <;> first | rfl | simp [oddDone] at h

private theorem toWidth (pad : Bool) (p : WordHead) (g : List Cell) (tags out : PackedHead)
    (s z : Counter.State) (t : ℕ) (H : execute Counter.tick t s=(z,[])) (D : counted z=true) :
    ChargedSegment tick (.count pad p g tags out s)
      (.write pad p g ⟨.width,z.source,tags,z.count,out⟩) [] (t+1) := by
  refine relay Counter.tick counted (State.count pad p g tags out)
    (fun s => .write pad p g ⟨.width,s.source,tags,s.count,out⟩) ?_ ?_ ?_ t s z H D
  all_goals
    rintro ⟨m,src,count⟩ h
    cases m <;> first | rfl | simp [counted] at h

private theorem writeLift (pad : Bool) (p : WordHead) (g : List Cell)
    (s : Writer.State) (t : ℕ) :
    execute tick t (.write pad p g s) =
      let q := execute (Writer.tickMode pad) t s
      (.write pad p g q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

private theorem padValue (bs : List Bool) :
    represented id (bs++[false])=represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem oddModulus {p : ℕ} [Fact p.Prime] (h : 2<p) :
    tagBits p++[false]=canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p := by
  have W := PublicNonmonicLinearOutput.nonmonic_width h
  have F : p<2^width p := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  apply sameBits
  · simp [tagBits,canonicalBits_length,PublicNonmonicPowerIngress.mountedWidth,W]
  · rw [padValue,tagBits,readCanonicalBits _ _ F,
      readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p)]

def tagCost (p : ℕ) : ℕ :=
  1+((if p=2 then 6 else wordCost (PublicNonmonicPowerIngress.mountedWidth p))+1)

private theorem tag_to_count {p : ℕ} [Fact p.Prime] (source tags : PackedHead) (os : List PackedCell) :
    let mu : WordHead := ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩
    ChargedSegment tick (.start source mu [.start] ⟨⟨os,[]⟩,tags,⟨[],[]⟩⟩)
      (.count (decide (p=2)) mu [.start] tags ⟨(natFrame p).reverse++os,[]⟩
        ⟨.scan,source,⟨[],[]⟩⟩) [] (tagCost p) := by
  intro mu
  obtain P|P := (Fact.out : p.Prime).eq_two_or_odd
  · subst p
    exact ⟨8,by decide,rfl⟩
  · have ne : p≠2 := by omega
    have H : 2<p := by have H := (Fact.out : p.Prime).two_le; omega
    have bit : (mu.rest.head? == some false)=false := by
      change (some (low p)==some false)=false
      simp [low,P]
    let s : Pulse := ⟨.first,false,mu,⟨os,[]⟩,[.start]⟩
    let z : Pulse := ⟨.done,false,mu,⟨(natFrame p).reverse++os,[]⟩,[.start]⟩
    have gate : ChargedSegment tick (.start source mu [.start] ⟨⟨os,[]⟩,tags,⟨[],[]⟩⟩)
        (.oddTag source tags ⟨[],[]⟩ s) [] 1 := ⟨1,by decide,by
          simp [execute,tick,s,bit]⟩
    have nonempty : tagBits p≠[] := by
      intro E
      have K := canonicalBits_length (width p) p
      change (tagBits p).length=width p at K
      rw [E,List.length_nil] at K
      simp [width] at K
    have L : (tagBits p).length+1=PublicNonmonicPowerIngress.mountedWidth p := by
      simp [tagBits,canonicalBits_length,PublicNonmonicLinearOutput.nonmonic_width H,
        PublicNonmonicPowerIngress.mountedWidth]
    have Q : execute pulseTick (wordCost (PublicNonmonicPowerIngress.mountedWidth p)) s=(z,[]) := by
      have T := PublicNonmonicLinearOutput.pulse_exact false (tagBits p) [] os nonempty
      rw [L,oddModulus H] at T
      simpa only [s,z,mu,tagBits,natFrame,PublicNonmonicLinearOutput.bitsOut,Bool.false_eq_true,ite_false] using T
    have R := toCount source tags ⟨[],[]⟩ s z _ Q rfl
    simpa only [tagCost,ne,ite_false,decide_false,z,List.append_nil] using gate.join R

/-- The existing counter and coefficient writer, starting after the exact
tag is at the output fence. The prime controls only coefficient padding. -/
theorem mounted_from_count {p : ℕ} [Fact p.Prime] (s : ℕ) (cs : List (ZMod p))
    (can : CanonicalDense cs) (mu : WordHead) (guide : List Cell) (tags : PackedHead)
    (os : List PackedCell) :
    let pad := decide (p=2)
    let ws := words cs
    ChargedSegment tick (.count pad mu guide tags ⟨(natFrame s).reverse++os,[]⟩
      ⟨.scan,bank cs,⟨[],[]⟩⟩)
      (.write pad mu guide ⟨.done,bank cs,tags,⟨[],[]⟩,
        ⟨(factorFrame (ofDense cs,s)).reverse++os,[]⟩⟩) []
      ((Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws) := by
  intro pad ws
  let src : PackedHead := bank cs
  let out : PackedHead := ⟨(natFrame s).reverse++os,[]⟩
  let bits := rowCount ws
  have P := Counter.count_exact (ws.map (·++[false]))
  have E : execute Counter.tick (Counter.cost (ws.map (·++[false])))
      ⟨.scan,src,⟨[],[]⟩⟩=(⟨.done,src,⟨[],bits⟩⟩,[]) := by
    simpa only [src,bank,← padded_words cs,ws,Writer.padded,rowCount,bits] using P
  have C := toWidth pad mu guide tags out _ _ _ E rfl
  have hw : width p=rawWidth p+pad.toNat := by
    by_cases ep : p=2
    · subst p
      decide
    · have hp : 2<p := by have H := (Fact.out : p.Prime).two_le; omega
      simp [pad,ep,PublicNonmonicLinearOutput.nonmonic_width hp]
  have F : Writer.cellsMode pad (tagBits s) bits ws=factorFrame (ofDense cs,s) :=
    block_exact_mode pad hw s cs can
  have V := Writer.write_exact_from_width pad bits ws (words_nonempty cs) tags out.past
  have W : ChargedSegment tick (.write pad mu guide ⟨.width,src,tags,⟨[],bits⟩,out⟩)
      (.write pad mu guide ⟨.done,src,tags,⟨[],[]⟩,
        ⟨(factorFrame (ofDense cs,s)).reverse++os,[]⟩⟩) [] (Writer.widthCost bits ws) :=
    ⟨_,Nat.le_refl _,by
      rw [writeLift]
      have K : execute (Writer.tickMode pad) (Writer.widthCost bits ws)
          ⟨.width,src,tags,⟨[],bits⟩,out⟩ =
          (⟨.done,src,tags,⟨[],[]⟩,⟨(factorFrame (ofDense cs,s)).reverse++os,[]⟩⟩,[]) := by
        rw [← F]
        simpa only [src,bank,← padded_words cs,ws,out,Writer.cellsMode,tagBits,natFrame,
          List.reverse_append,List.append_assoc] using V
      rw [K]⟩
  simpa only [List.nil_append] using C.join W

/-- On the exact mounted prime ruler, emit its canonical tag and the
coefficient frame into the same right fence. No tag tape is mounted:
the original modulus and coefficient source are restored, its count is
cleared, and the unused packed lane stays parked. The output has not
been rewound. -/
theorem mounted {p : ℕ} [Fact p.Prime] (cs : List (ZMod p)) (can : CanonicalDense cs)
    (tags : PackedHead) (os : List PackedCell) :
    let mu : WordHead := ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩
    let pad := decide (p=2)
    let ws := words cs
    ChargedSegment tick (.start (bank cs) mu [.start] ⟨⟨os,[]⟩,tags,⟨[],[]⟩⟩)
      (.write pad mu [.start] ⟨.done,bank cs,tags,⟨[],[]⟩,
        ⟨(factorFrame (ofDense cs,p)).reverse++os,[]⟩⟩) []
      (tagCost p+(Counter.cost (ws.map (·++[false]))+1)+Writer.widthCost (rowCount ws) ws) := by
  intro mu pad ws
  have A := tag_to_count (p := p) (bank cs) tags os
  have B := mounted_from_count p cs can mu [.start] tags os
  simpa only [List.append_nil,Nat.add_assoc] using A.join B

end MountedPrimeBlock

def blocks (emitOne : Bool) (zs cs : List (ZMod p)) : List ((ZMod p)[X]×Nat) :=
  (if emitOne then [(ofDense zs,1)] else []) ++ [(ofDense cs,2)]

theorem prefix_encoding (pOdd : 2<p) (emitOne : Bool) (zs cs : List (ZMod p))
    (hc : CanonicalDense cs) (hz : CanonicalDense zs) :
    blockPrefix emitOne (words zs) (words cs)=(blocks emitOne zs cs).flatMap factorFrame := by
  cases emitOne <;> simp [blockPrefix,blocks,block_exact pOdd _ _ hc,block_exact pOdd _ _ hz]

/-- Consume the literal disposition return on the same banks. The
first five hypotheses specify its existing frame/ownership contract;
their exact provenance from the old controller is the following
from_actual_disposition theorem. The readFactors suffix remains
arbitrary and untouched: no public leading scalar or factor count
header is asserted. -/
theorem from_disposition (pOdd : 2<p) (r : Result) (zs cs : List (ZMod p))
    (hz : CanonicalDense zs) (hc : CanonicalDense cs)
    (Z : r.carry.z = bank zs) (C : r.carry.nextW = bank cs)
    (T : r.tags = ⟨[],PublicSquarefreeDisposition.tagCells r.emitOne⟩)
    (O : r.carry.spareDivisor = ⟨[],[]⟩) (K : r.carry.spareCoefficient=⟨[],[]⟩) :
    let bs := blocks r.emitOne zs cs
    let out := bs.flatMap factorFrame
    ChargedSegment tick (.prior r) (.ready (serialized r out)) []
      (prefixBudget r.emitOne (words zs) (words cs)) ∧
    ∀ suffix, readFactors bs.length (out++suffix) = some (bs,suffix) := by
  dsimp only
  have R : mounted r.emitOne (parked r) (words zs) (words cs)=r := by
    cases r with
    | mk e carry one unit tags =>
      cases carry with
      | mk row z c o k =>
        simp only [mounted,parked,padded_words] at *
        rw [Z,C,T,O,K]
        rfl
  have A := prefix_actual r.emitOne (parked r) (words zs) (words cs)
    (words_nonempty zs) (words_nonempty cs)
  rw [R,prefix_encoding pOdd _ _ _ hc hz] at A
  refine ⟨A,fun tail => readFactors_frames _ (fun b hb => ?_) tail⟩
  cases E : r.emitOne <;> simp [blocks,E] at hb
  · rcases hb with rfl
    exact Nat.zero_lt_succ _
  · rcases hb with rfl|rfl <;> exact Nat.zero_lt_succ _

/-- Literal earlier ready mount earns the exact block-stream return
on the same closed state. The original z/c/next-unit and parked
normalization are preserved by serialized. -/
theorem from_actual_disposition (pOdd : 2<p) (C : Ports)
    (gs zs : List (ZMod p)) (last : Terminal p) (hz : CanonicalDense zs) :
    let r := actualResult (saved C gs last) (bank zs) (useFirst zs) p
    let bs := blocks r.emitOne zs (gs++[1])
    let out := bs.flatMap factorFrame
    ChargedSegment tick (.prior r) (.ready (serialized r out)) []
      (prefixBudget r.emitOne (words zs) (words (gs++[1]))) ∧
    ∀ suffix, readFactors bs.length (out++suffix) = some (bs,suffix) := by
  exact from_disposition pOdd _ _ _ hz
    (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero) rfl rfl rfl rfl rfl

open PublicQuotientInner (Decoded)

/-- All three actual stages consume the preceding stage's return:
first exact division, split disposition, then the original factor
codec's block prefix. At the final cut the stream agrees with the
actual old inner emitted blocks; its residual is 1 on this path. -/
theorem from_saved_divisible (pOdd : 2<p) {F : (ZMod p)[X]} {hf : F.Monic}
    (C : Ports) (gs : List (ZMod p)) (old : Terminal p) (q : PackedHead)
    (d : Decoded F hf (saved C gs old) q) (hgs : gs≠[])
    (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩) (dvd : d.c ∣ d.w) :
    ∃ (last : Terminal p) (zs : List (ZMod p)) (t : Nat),
      let out := saved C gs last
      let z := bank zs
      let r := actualResult out z (useFirst zs) p
      let wire := d.inner.emitted.flatMap factorFrame
      execute PublicSquarefreeFirst.tick t (.prior (.emit (.ready (saved C gs old) q)))=
        (.divide (.emit (.ready out z)),[]) ∧
      ChargedSegment PublicSquarefreeDisposition.tick (.prior (.divide (.emit (.ready out z))))
        (.ready r) [] (PublicSquarefreeDisposition.finishBudget p (useFirst zs)) ∧
      ChargedSegment tick (.prior r) (.ready (serialized r wire)) []
        (prefixBudget (useFirst zs) (words zs) (words (gs++[1]))) ∧
      r.carry.row.output=(saved C gs old).row.output ∧
      r.carry.nextW=(saved C gs old).g ∧ d.inner.residual=1 ∧
      ∀ tail, readFactors d.inner.emitted.length (wire++tail) = some (d.inner.emitted,tail) := by
  dsimp only
  obtain ⟨last,zs,t,R,HF,HC,_,can,_,A⟩ :=
    PublicSquarefreeFirst.from_saved_divisible C gs old q d hgs hist spent dvd
  have Hgs := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  have sameC : ofDense (gs++[1])=d.c := by
    have H := readPadded_padded (gs++[1]) Hgs
    have E := d.read_c
    change readPadded (paddedCoefficients (gs++[1]))=_ at E
    rw [H] at E
    exact congrArg Prod.snd (Option.some.inj E)
  have cN : d.c≠1 := by
    intro E
    have H := congrArg Polynomial.natDegree (sameC.trans E)
    rw [ofDense_degree _ Hgs,natDegree_one] at H
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at H
    exact hgs (List.length_eq_zero_iff.mp H)
  have I := A.inner_data d
  dsimp only at I
  have K := Prod.mk.inj (PublicSquarefreeDisposition.old_unit_tail d.c d.c_monic cN)
  rw [K.1,K.2] at I
  obtain ⟨E,Z⟩ := Prod.mk.inj I
  have W := PublicSquarefreeDisposition.useFirst_iff zs can A.monic
  have matchBlocks : blocks (useFirst zs) zs (gs++[1])=d.inner.emitted := by
    rw [E]
    cases flag : useFirst zs with
    | false =>
      have H : ofDense zs=1 := by
        by_contra N
        exact Bool.noConfusion (flag.symm.trans (W.mpr N))
      simp [blocks,PublicSquarefreeFirst.firstBlock,H,sameC]
    | true => simp [blocks,PublicSquarefreeFirst.firstBlock,W.mp flag,sameC]
  obtain ⟨S,parse⟩ := from_actual_disposition pOdd C gs zs last can
  have flag : (actualResult (saved C gs last) (bank zs) (useFirst zs) p).emitOne=useFirst zs := rfl
  rw [flag,matchBlocks] at S parse
  exact ⟨last,zs,t,R,PublicSquarefreeDisposition.finish_actual C gs zs last can,S,HF,HC,Z,parse⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeBlockCodec
