import FactorizationAlgebra.PublicConstantOutputTape

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicMonicLinearOutputTape

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive WordRole where
  | leading | lower | upper

inductive After where
  | headers (keep : Bool) | finish | skip

inductive Mode where
  | skipLower | leadFirst | leadTail (ok keep : Bool)
  | leadBackSep (ok keep : Bool) | leadBack (ok keep : Bool)
  | writeTag (keep : Bool)
  | readFirst (role : WordRole) (keep : Bool)
  | copy (role : WordRole) (keep pending : Bool)
  | emitSep (role : WordRole) (keep : Bool)
  | backAll (after : After)
  | headers (keep : Bool) (i : Fin 7)
  | rewindOut | ready | nonmonic | bad

structure Port where
  mode : Mode
  raw : WordHead
  packed : PackedHead
  ruler : WordHead
  degree : WordHead
  output : PackedHead

private def bad (s : Port) : Port := {s with mode := .bad}

private def write (s : Port) (c : PackedCell) (next : Mode) : Port :=
  match s.output.rest with
  | [] => {s with mode := next, output := ⟨c::s.output.past,[]⟩}
  | _::_ => bad s

private def advance (s : Port) (c : PackedCell) (cs : List PackedCell) : Port :=
  {s with packed := ⟨c::s.packed.past,cs⟩}

private def afterWord (role : WordRole) (keep : Bool) : Mode :=
  match role with
  | .leading => .backAll (.headers keep)
  | .lower => .readFirst .upper keep
  | .upper => .backAll .finish

private def headerCell (i : Fin 7) : PackedCell :=
  match i.val with
  | 0 | 2 | 5 => .data true
  | 1 | 3 | 6 => .sep
  | _ => .data false

private def afterBack : After → Mode
  | .headers k => .headers k 0
  | .finish => .rewindOut
  | .skip => .nonmonic

/-- Recognize the original top coefficient 1 with a paired scan of its
bits and the actual ruler. Output is unopened until this test passes.
All copies are from the physical packed lane; the only synthetic words
are the three fixed public count fields following the leading scalar. -/
def nextPort (s : Port) : Port :=
  match s.mode with
  | .ready | .nonmonic | .bad => s
  | .skipLower =>
    match s.packed.rest with
    | .data b::t => advance s (.data b) t
    | .sep::t => {advance s .sep t with mode := .leadFirst}
    | [] => bad s
  | .leadFirst =>
    match s.packed.rest,s.ruler.rest with
    | .data b::t,r::u => {advance s (.data b) t with mode := .leadTail b r, ruler := s.ruler.advance r u}
    | _,_ => bad s
  | .leadTail ok keep =>
    match s.packed.rest,s.ruler.rest with
    | .data b::t,r::u => {advance s (.data b) t with mode := .leadTail (ok && !b) r, ruler := s.ruler.advance r u}
    | [.sep],[] => {advance s .sep [] with mode := .leadBackSep ok keep}
    | _,_ => bad s
  | .leadBackSep ok keep =>
    match s.packed.past with
    | .sep::t => {s with mode := .leadBack ok keep,packed := ⟨t,.sep::s.packed.rest⟩}
    | _ => bad s
  | .leadBack ok keep =>
    match s.packed.past,s.ruler.past with
    | .data b::t,r::u =>
      {s with packed := ⟨t,.data b::s.packed.rest⟩,ruler := ⟨u,r::s.ruler.rest⟩}
    | .sep::_,[] => {s with mode := if ok then .writeTag keep else .backAll .skip}
    | _,_ => bad s
  | .writeTag k => write s (.data true) (.readFirst .leading k)
  | .readFirst role k =>
    match s.packed.rest with
    | .data b::t => {advance s (.data b) t with mode := .copy role k b}
    | _ => bad s
  | .copy role k b =>
    match s.packed.rest with
    | .data c::t => write (advance s (.data c) t) (.data b) (.copy role k c)
    | .sep::t =>
      if b then bad s else
        if k then write (advance s .sep t) (.data false) (.emitSep role k)
        else write (advance s .sep t) .sep (afterWord role k)
    | [] => bad s
  | .emitSep role k => write s .sep (afterWord role k)
  | .backAll ret =>
    match s.packed.past with
    | [] => {s with mode := afterBack ret}
    | c::cs => {s with packed := ⟨cs,c::s.packed.rest⟩}
  | .headers k i =>
    write s (headerCell i)
      (if h : i.val+1 < 7 then .headers k ⟨i.val+1,h⟩ else .readFirst .lower k)
  | .rewindOut =>
    match s.output.past with
    | [] => {s with mode := .ready}
    | c::cs => {s with output := ⟨cs,c::s.output.rest⟩}

def portTick (s : Port) : Port × List Bool := (nextPort s,[])

private def padded (w : List Bool) : List PackedCell := packet (w++[false])
private def scalar (w : List Bool) (keep : Bool) : List PackedCell :=
  packet (w++if keep then [false] else [])

def countCells : List PackedCell :=
  [.data true,.sep,.data true,.sep,.data false,.data true,.sep]

def linearCells (w top : List Bool) (keep : Bool) : List PackedCell :=
  [.data true] ++ scalar top keep ++ countCells ++ scalar w keep ++ scalar top keep

def matchesOne : List Bool → Bool
  | [] => false
  | b::bs => b && !(bs.any id)

private theorem skipLower (s : Port) (w : List Bool) (ps rs : List PackedCell) :
    execute portTick (w.length+1)
      {s with mode := .skipLower,packed := ⟨ps,packet w++rs⟩} =
      ({s with mode := .leadFirst,packed := ⟨(packet w).reverse++ps,rs⟩},[]) := by
  induction w generalizing ps with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute portTick (w.length+1) {s with mode := .skipLower, packed := ⟨.data b::ps,packet w++rs⟩}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem leadTail (s : Port) (w lo : List Bool) (ok k r : Bool)
    (ps : List PackedCell) (ms : List Bool) (hlen : w.length = lo.length) :
    execute portTick (w.length+2)
      {s with mode := .leadTail ok k,packed := ⟨ps,padded w⟩,ruler := ⟨ms,lo++[r]⟩} =
      ({s with mode := .leadBackSep (ok && !(w.any id)) r, packed := ⟨(padded w).reverse++ps,[]⟩,
                ruler := ⟨(lo++[r]).reverse++ms,[]⟩},[]) := by
  induction w generalizing lo ok k ps ms with
  | nil =>
    cases lo with
    | nil => cases ok <;> rfl
    | cons h t => simp at hlen
  | cons b w ih =>
    cases lo with
    | nil => simp at hlen
    | cons r' lo =>
      have he : w.length = lo.length := by simpa using hlen
      rw [show (b::w).length+2 = (w.length+2)+1 by simp,execute.eq_2]
      change (let e := execute portTick (w.length+2) ({s with mode := .leadTail (ok && !b) r',packed := ⟨.data b::ps,padded w⟩,ruler := ⟨r'::ms,lo++[r]⟩} : Port); (e.1,[]++e.2)) = _
      rw [ih _ _ _ _ _ he]
      simp [padded,packet,List.reverse_cons,List.reverse_append,List.append_assoc,Bool.not_or,Bool.and_assoc]

private theorem leadBack (s : Port) (w lo : List Bool) (ok k : Bool)
    (ps rs : List PackedCell) (u : List Bool) (he : w.length = lo.length) :
    execute portTick (w.length+1)
      {s with mode := .leadBack ok k,packed := ⟨w.map PackedCell.data++(.sep::ps),rs⟩,ruler := ⟨lo,u⟩} =
      ({s with mode := if ok then .writeTag k else .backAll .skip,packed := ⟨.sep::ps,w.reverse.map PackedCell.data++rs⟩, ruler := ⟨[],lo.reverse++u⟩},[]) := by
  induction w generalizing lo rs u with
  | nil =>
    cases lo with
    | nil => rfl
    | cons r lo => simp at he
  | cons b w ih =>
    cases lo with
    | nil => simp at he
    | cons r lo =>
      have h : w.length = lo.length := by simpa using he
      rw [List.length_cons,execute.eq_2]
      change (let e := execute portTick (w.length+1) ({s with mode := .leadBack ok k,packed := ⟨w.map PackedCell.data++(.sep::ps),.data b::rs⟩,ruler := ⟨lo,r::u⟩} : Port); (e.1,[]++e.2)) = _
      rw [ih _ _ _ h]
      simp [List.reverse_cons,List.append_assoc]

private theorem backAll (s : Port) (p r : List PackedCell) (ret : After) :
    execute portTick (p.length+1) {s with mode := .backAll ret,packed := ⟨p,r⟩} =
      ({s with mode := afterBack ret,packed := ⟨[],p.reverse++r⟩},[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [portTick,nextPort,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem copyTail (s : Port) (role : WordRole) (k b : Bool) (w : List Bool)
    (ps rs os : List PackedCell) :
    execute portTick (w.length+2+k.toNat)
      {s with mode := .copy role k b,packed := ⟨ps,padded w++rs⟩,output := ⟨os,[]⟩} =
      ({s with mode := afterWord role k,packed := ⟨(padded w).reverse++ps,rs⟩, output := ⟨(scalar (b::w) k).reverse++os,[]⟩},[]) := by
  induction w generalizing b ps os with
  | nil => cases k <;> rfl
  | cons d w ih =>
    rw [show (d::w).length+2+k.toNat = (w.length+2+k.toNat)+1 by simp only [List.length_cons]; omega,execute.eq_2]
    change (let e := execute portTick (w.length+2+k.toNat) ({s with mode := .copy role k d,packed := ⟨.data d::ps,padded w++rs⟩,output := ⟨.data b::os,[]⟩} : Port); (e.1,[]++e.2)) = _
    rw [ih]
    simp [padded,scalar,packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem copyWord (s : Port) (role : WordRole) (k : Bool) (w : List Bool)
    (ps rs os : List PackedCell) (hn : w ≠ []) :
    execute portTick (w.length+2+k.toNat)
      {s with mode := .readFirst role k,packed := ⟨ps,padded w++rs⟩,output := ⟨os,[]⟩} =
      ({s with mode := afterWord role k,packed := ⟨(padded w).reverse++ps,rs⟩, output := ⟨(scalar w k).reverse++os,[]⟩},[]) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    rw [show (b::w).length+2+k.toNat = (w.length+2+k.toNat)+1 by simp only [List.length_cons]; omega,execute.eq_2]
    change (let e := execute portTick (w.length+2+k.toNat) ({s with mode := .copy role k b,packed := ⟨.data b::ps,padded w++rs⟩,output := ⟨os,[]⟩} : Port); (e.1,[]++e.2)) = _
    rw [copyTail]
    simp [padded,packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem headers (s : Port) (k : Bool) (os : List PackedCell) :
    execute portTick 7 {s with mode := .headers k 0,output := ⟨os,[]⟩} =
      ({s with mode := .readFirst .lower k,output := ⟨countCells.reverse++os,[]⟩},[]) := rfl

private theorem rewindOutput (g : Port) (ps rs : List PackedCell) :
    execute portTick (ps.length+1) {g with mode := .rewindOut, output := ⟨ps,rs⟩} =
      ({g with mode := .ready,output := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [portTick,nextPort,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem chain {s u v : Port} {n m : Nat}
    (hn : execute portTick n s = (u,[])) (hm : execute portTick m u = (v,[])) :
    execute portTick (n+m) s = (v,[]) := by simp [execute_add,hn,hm]

def checkSteps (w top : List Bool) : Nat := (w.length+2)+(top.length+2)+(top.length+3)
def nonmonicSteps (w top : List Bool) : Nat := checkSteps w top + (w.length+3)

private theorem checkedTop (s : Port) (w lo : List Bool) (k : Bool) (ps : List PackedCell)
    (hlen : w.length = lo.length) (hne : w ≠ []) :
    execute portTick (w.length+2) {s with mode := .leadFirst,packed := ⟨ps,padded w⟩,ruler := ⟨[],lo++[k]⟩} =
      ({s with mode := .leadBackSep (matchesOne w) k,packed := ⟨(padded w).reverse++ps,[]⟩,ruler := ⟨(lo++[k]).reverse,[]⟩},[]) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    cases lo with
    | nil => simp at hlen
    | cons r lo =>
      have h : w.length = lo.length := by simpa using hlen
      rw [show (b::w).length+2 = (w.length+2)+1 by simp,execute.eq_2]
      change (let e := execute portTick (w.length+2) ({s with mode := .leadTail b r,packed := ⟨.data b::ps,padded w⟩,ruler := ⟨[r],lo++[k]⟩} : Port); (e.1,[]++e.2)) = _
      rw [leadTail _ _ _ _ _ _ _ _ h]
      simp [padded,packet,List.reverse_cons,List.reverse_append,List.append_assoc,matchesOne]

private theorem restoreTop (s : Port) (w lo : List Bool) (ok k : Bool) (ps : List PackedCell)
    (hlen : w.length = lo.length) :
    execute portTick (w.length+3)
      {s with mode := .leadBackSep ok k,packed := ⟨(padded w).reverse++(.sep::ps),[]⟩,ruler := ⟨(lo++[k]).reverse,[]⟩} =
      ({s with mode := if ok then .writeTag k else .backAll .skip,packed := ⟨.sep::ps,padded w⟩,ruler := ⟨[],lo++[k]⟩},[]) := by
  have hr := leadBack s (w++[false]).reverse (lo++[k]).reverse ok k ps [.sep] []
    (by simpa using hlen)
  have hh : (padded w).reverse = .sep::(w++[false]).reverse.map PackedCell.data := by
    simp [padded,packet,List.reverse_append,List.map_reverse]
  rw [show w.length+3 = ((w++[false]).reverse.length+1)+1 by simp,execute.eq_2]
  rw [hh]
  change (let e := execute portTick ((w++[false]).reverse.length+1) ({s with mode := .leadBack ok k,packed := ⟨(w++[false]).reverse.map PackedCell.data++(.sep::ps),[.sep]⟩,ruler := ⟨(lo++[k]).reverse,[]⟩} : Port); (e.1,[]++e.2)) = _
  rw [hr]
  simp [padded,packet]

private theorem checkLinear (s : Port) (w top lo : List Bool) (k : Bool)
    (hlen : top.length = lo.length) (hne : top ≠ []) :
    execute portTick (checkSteps w top)
      {s with mode := .skipLower,packed := ⟨[],padded w++padded top⟩,ruler := ⟨[],lo++[k]⟩} =
      ({s with mode := if matchesOne top then .writeTag k else .backAll .skip, packed := ⟨(padded w).reverse,padded top⟩,ruler := ⟨[],lo++[k]⟩},[]) := by
  have ha := skipLower ({s with ruler := ⟨[],lo++[k]⟩} : Port) (w++[false]) [] (padded top)
  simp only [List.length_append,List.length_singleton,List.append_nil] at ha
  have hb := checkedTop s top lo k (padded w).reverse hlen hne
  have hc := restoreTop s top lo (matchesOne top) k ((w++[false]).reverse.map PackedCell.data) hlen
  have hp : (padded w).reverse = .sep::(w++[false]).reverse.map PackedCell.data := by
    simp [padded,packet,List.reverse_append,List.map_reverse]
  rw [← hp] at hc
  exact chain (chain ha hb) hc

def emitSteps (w top : List Bool) (k : Bool) : Nat :=
  let L := (padded w++padded top).length
  1+(top.length+2+k.toNat)+(L+1)+7+(w.length+2+k.toNat)+(top.length+2+k.toNat)+(L+1)+
    ((linearCells w top k).length+1)

theorem localClocks (w top : List Bool) (k : Bool) (h : w.length = top.length) :
    checkSteps w top + emitSteps w top k = 13*w.length+43+6*k.toNat ∧
    nonmonicSteps w top = 4*w.length+10 := by
  cases k <;> simp [checkSteps,emitSteps,padded,packet,linearCells,scalar,countCells,nonmonicSteps,h] <;> omega

private theorem writeLinear (s : Port) (w top : List Bool) (k : Bool)
    (hw : w ≠ []) (ht : top ≠ []) :
    execute portTick (emitSteps w top k)
      {s with mode := .writeTag k,packed := ⟨(padded w).reverse,padded top⟩,output := ⟨[],[]⟩} =
      ({s with mode := .ready,packed := ⟨[],padded w++padded top⟩,output := ⟨[],linearCells w top k⟩},[]) := by
  let L := padded w++padded top
  let a := (scalar top k).reverse++[PackedCell.data true]
  let b := countCells.reverse++a
  let c := (scalar w k).reverse++b
  let d := (scalar top k).reverse++c
  have hL : L.reverse = (padded top).reverse++(padded w).reverse := by simp [L,List.reverse_append]
  have hD : (linearCells w top k).reverse = d := by
    simp [linearCells,a,b,c,d,List.reverse_append,List.append_assoc]
  have ha := copyWord s .leading k top (padded w).reverse [] [.data true] ht
  simp only [List.append_nil,afterWord] at ha
  have hb := backAll ({s with output := ⟨a,[]⟩} : Port) L.reverse [] (.headers k)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,afterBack] at hb
  have hc := headers ({s with packed := ⟨[],L⟩} : Port) k a
  have hd := copyWord s .lower k w [] (padded top) b hw
  simp only [List.append_nil,afterWord] at hd
  have he := copyWord s .upper k top (padded w).reverse [] c ht
  simp only [List.append_nil,afterWord] at he
  have hf := backAll ({s with output := ⟨d,[]⟩} : Port) L.reverse [] .finish
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,afterBack] at hf
  have hg := rewindOutput ({s with packed := ⟨[],L⟩} : Port) (linearCells w top k).reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hg
  rw [hL] at hb hf
  rw [hD] at hg
  unfold emitSteps
  exact chain (chain (chain (chain (chain (chain (chain (show
    execute portTick 1 {s with mode := .writeTag k,packed := ⟨(padded w).reverse,padded top⟩,output := ⟨[],[]⟩} =
      ({s with mode := .readFirst .leading k,packed := ⟨(padded w).reverse,padded top⟩,output := ⟨[.data true],[]⟩},[]) from rfl)
    ha) hb) hc) hd) he) hf) hg

/-- At the actual accepted two-word size, a nonunit top word leaves the
output blank and restores every input head. No inverse is fabricated. -/
theorem nonmonicPort (s : Port) (w top lo : List Bool) (k : Bool)
    (hlen : top.length = lo.length) (ht : top ≠ []) (h : matchesOne top = false) :
    execute portTick (nonmonicSteps w top)
      {s with mode := .skipLower,packed := ⟨[],padded w++padded top⟩,ruler := ⟨[],lo++[k]⟩,output := ⟨[],[]⟩} =
      ({s with mode := .nonmonic,packed := ⟨[],padded w++padded top⟩,ruler := ⟨[],lo++[k]⟩,output := ⟨[],[]⟩},[]) := by
  have hx := checkLinear ({s with output := ⟨[],[]⟩} : Port) w top lo k hlen ht
  simp only [h,Bool.false_eq_true,ite_false] at hx
  have hr := backAll ({s with ruler := ⟨[],lo++[k]⟩,output := ⟨[],[]⟩} : Port)
    (padded w).reverse (padded top) .skip
  simp only [List.length_reverse,List.reverse_reverse,afterBack] at hr
  have hh : (padded w).length = w.length+2 := by simp [padded,packet]
  rw [hh] at hr
  exact chain hx hr

/-- Physical monic-linear success, with original heads restored and the
genuine blank output bank now holding three copied scalars and counts. -/
theorem monicPort (s : Port) (w top lo : List Bool) (k : Bool)
    (hlen : top.length = lo.length) (hw : w ≠ []) (ht : top ≠ []) (h : matchesOne top = true) :
    execute portTick (checkSteps w top+emitSteps w top k)
      {s with mode := .skipLower,packed := ⟨[],padded w++padded top⟩,ruler := ⟨[],lo++[k]⟩,output := ⟨[],[]⟩} =
      ({s with mode := .ready,packed := ⟨[],padded w++padded top⟩,ruler := ⟨[],lo++[k]⟩,output := ⟨[],linearCells w top k⟩},[]) := by
  have hx := checkLinear ({s with output := ⟨[],[]⟩} : Port) w top lo k hlen ht
  simp only [h,ite_true] at hx
  exact chain hx (writeLinear {s with ruler := ⟨[],lo++[k]⟩} w top k hw ht)

/-- Keep the existing raw zero and constant program as the actual
predecessor. Only the literal passing-linear tag can enter this phase. -/
inductive State where
  | base (s : PublicConstantOutputTape.State)
  | linear (s : Port)

def admission : PublicConstantOutputTape.State → Option Port
  | .sending g =>
    match g.mode with
    | .pass .linear => some ⟨.skipLower,g.raw,g.packed,g.ruler,g.degree,g.output⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .base s =>
    match admission s with
    | some a => (.linear a,[])
    | none =>
      let r := PublicConstantOutputTape.tick s
      (.base r.1,r.2)
  | .linear s => (.linear (nextPort s),[])

def fromRaw (p : Nat) (src : List Bool) : State :=
  .base (PublicConstantOutputTape.fromRaw p src)

private theorem admission_idle (s : PublicConstantOutputTape.State) {a : Port}
    (h : admission s = some a) (n : Nat) : execute PublicConstantOutputTape.tick n s = (s,[]) := by
  have he : PublicConstantOutputTape.tick s = (s,[]) := by
    cases s with
    | input => cases h
    | sending g =>
      unfold admission at h
      cases hg : g.mode <;> simp [hg] at h
      simp only [PublicConstantOutputTape.tick,PublicConstantOutputTape.nextPort,hg]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem switchBy (s : PublicConstantOutputTape.State) (a : Port)
    (n : Nat) (h : admission (execute PublicConstantOutputTape.tick n s).1 = some a) :
    ∃ j, 1 ≤ j ∧ j ≤ n+1 ∧ execute tick j (.base s) =
      (.linear a,(execute PublicConstantOutputTape.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s with
    | some b =>
      rw [admission_idle s e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,hj',he⟩ := ih (PublicConstantOutputTape.tick s).1 h
      exact ⟨j+1,by omega,by omega,by simp only [execute.eq_2,tick,e,he]⟩

private theorem linearLift (s : Port) (n : Nat) :
    execute tick n (.linear s) = (let r := execute portTick n s; (.linear r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,portTick,ih]

/-- Every old run that does not reach the sole admitted tag, including
the existing zero/constant output and higher pass, is unchanged. -/
theorem unchanged (s : PublicConstantOutputTape.State) (n : Nat)
    (h : admission (execute PublicConstantOutputTape.tick n s).1 = none) :
    execute tick n (.base s) =
      (let r := execute PublicConstantOutputTape.tick n s; (.base r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admission s with
    | some a =>
      rw [admission_idle s e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

theorem throughLinear (s : PublicConstantOutputTape.State) (g : PublicConstantOutputTape.Port)
    (a z : Port) (n k : Nat) (hs : execute PublicConstantOutputTape.tick n s = (.sending g,[]))
    (ha : admission (.sending g) = some a) (hz : execute portTick k a = (z,[])) :
    ∃ t, k+1 ≤ t ∧ t ≤ n+1+k ∧ execute tick t (.base s) = (.linear z,[]) := by
  have h : admission (execute PublicConstantOutputTape.tick n s).1 = some a := by rw [hs]; exact ha
  obtain ⟨j,hj,hj',hr⟩ := switchBy s a n h
  refine ⟨j+k,by omega,by omega,?_⟩
  rw [execute_add,hr,hs]
  change (let b := execute tick k (.linear a); (b.1,[]++b.2)) = _
  rw [linearLift,hz]
  rfl

private theorem padValue (bs : List Bool) : represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem anyValue (bs : List Bool) : bs.any id = false ↔ represented id bs = 0 := by
  induction bs with
  | nil => simp [represented]
  | cons b bs ih => cases b <;> simp [represented,bitN,ih]

theorem matchesOne_value (w : List Bool) : matchesOne w = true ↔ represented id w = 1 := by
  cases w with
  | nil => simp [matchesOne,represented]
  | cons b bs =>
    cases b with
    | false => simp [matchesOne,represented,bitN]
    | true =>
      cases h : bs.any id
      · have hv := (anyValue bs).1 h
        simp [matchesOne,represented,bitN,h,hv]
      · have hv : represented id bs ≠ 0 := fun he => by simpa [h] using (anyValue bs).2 he
        simp [matchesOne,represented,bitN,h]
        omega

private theorem splitLast (xs : List Bool) (h : xs ≠ []) : ∃ ys k, xs = ys++[k] := by
  cases e : xs.reverse with
  | nil => exact False.elim (h (List.reverse_eq_nil_iff.mp e))
  | cons k ys =>
    refine ⟨ys.reverse,k,?_⟩
    simpa [List.reverse_cons] using congrArg List.reverse e

section Reference

variable {p : Nat} [Fact p.Prime]

def rawPair (c a : ZMod p) : List Bool := rawWord c++rawWord a

/-- The two genuine input words decode to the same monic linear that
the public codec will record, without rewriting the physical packed lane. -/
theorem inputCodec (c : ZMod p) :
    readPadded (padded (rawWord c)++padded (rawWord (1 : ZMod p))) = some (1,X+C c) := by
  have h : CanonicalDense [c,(1 : ZMod p)] := Or.inr ⟨by simp,by simp⟩
  have hh := readPadded_padded [c,(1 : ZMod p)] h
  have hx : ofDense [c,(1 : ZMod p)] = X+C c := by
    ext j
    change ([c,(1 : ZMod p)])[j]?.getD 0 = (X+C c).coeff j
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j => simp [coeff_X]
  rw [hx] at hh
  simpa [paddedCoefficients,framedWords,padded] using hh

private theorem rawWordValue (x : ZMod p) : represented id (rawWord x) = x.val :=
  readCanonicalBits _ _ ((ZMod.val_lt x).trans_le (Nat.le_pow_clog (by decide) p))

private theorem rawWordNonempty (x : ZMod p) : rawWord x ≠ [] := by
  intro h
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hl : (rawWord x).length = rawWidth p := canonicalBits_length _ _
  rw [h] at hl
  simp at hl
  omega

set_option maxHeartbeats 750000 in
private theorem rawPairBranch (c a : ZMod p) (ha : a ≠ 0) :
    execute PublicFirstBranchTape.tick
      (PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) [rawWord c,rawWord a])
      (PublicFirstBranchTape.fromRaw p (rawPair c a)) =
      (.probing ⟨.ready .linear,⟨(rawPair c a).reverse,[]⟩,⟨[],padded (rawWord c)++padded (rawWord a)⟩,
          ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[true]⟩⟩,[]) := by
  let ps := canonicalBits (rawWidth p+1) p
  have hfit : p < 2^(rawWidth p+1) := by
    rw [Nat.pow_succ]
    have hb : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
    have := Nat.two_pow_pos (rawWidth p)
    omega
  have hw : ∀ w ∈ [rawWord c,rawWord a], w.length = rawWidth p := by
    intro w h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact canonicalBits_length _ _
  have hv : ∀ w ∈ [rawWord c,rawWord a], represented id (w++[false]) < represented id ps := by
    intro w h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rw [padValue,show represented id ps = p from readCanonicalBits _ _ hfit]
    rcases h with rfl | rfl <;> rw [rawWordValue] <;> exact ZMod.val_lt _
  have hn : PublicPackedRangeGate.seenScan (rawWord a++[false]) false = true := by
    apply Bool.eq_true_of_ne_false
    intro h
    have hz := ((PublicPackedRangeGate.seenScan_correct _ _).mp h).2
    rw [padValue,rawWordValue,ZMod.val_eq_zero] at hz
    exact ha hz
  have hc : (PublicPackedRangeGate.rowShape .empty
      ([rawWord c,rawWord a].map fun w => w++[false])).accepts = true := by
    simpa [PublicPackedRangeGate.rowShape,PublicPackedRangeGate.Shape.note,PublicPackedRangeGate.Shape.accepts]
      using hn
  have h := PublicFirstBranchTape.raw_branch (rawWidth p) [rawWord c,rawWord a] ps
    (Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt) (canonicalBits_length _ _) hw hv hc
  have hf : [rawWord c,rawWord a].flatten = rawPair c a := by simp [rawPair]
  have hp : framedWords [rawWord c,rawWord a] = padded (rawWord c)++padded (rawWord a) := by
    simp [framedWords,padded]
  rw [hf,hp,show ps.length = rawWidth p+1 from canonicalBits_length _ _] at h
  exact h

private theorem rawPairLaunch (c a : ZMod p) (ha : a ≠ 0) (k : Nat) (z : Port)
    (hz : execute portTick k
      ⟨.skipLower,⟨(rawPair c a).reverse,[]⟩,⟨[],padded (rawWord c)++padded (rawWord a)⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[true]⟩,⟨[],[]⟩⟩ = (z,[])) :
    ∃ t, k+1 ≤ t ∧ t ≤ PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1)
      [rawWord c,rawWord a]+3+k ∧ execute tick t (fromRaw p (rawPair c a)) = (.linear z,[]) := by
  let g : PublicFirstBranchTape.Probe :=
    ⟨.ready .linear,⟨(rawPair c a).reverse,[]⟩,⟨[],padded (rawWord c)++padded (rawWord a)⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[true]⟩⟩
  let u := PublicFirstBranchTape.fromRaw p (rawPair c a)
  obtain ⟨j,_,hj,hr⟩ := PublicConstantOutputTape.launchThrough u ⟨[],[]⟩ g .linear _ 1 _
    rfl (rawPairBranch c a ha) (PublicConstantOutputTape.passPort g).1
  obtain ⟨t,ht,ht',he⟩ := throughLinear (.input u ⟨[],[]⟩) _ _ z j k hr rfl hz
  exact ⟨t,ht,by omega,he⟩

private theorem scalarCodec (x : ZMod p) (k : Bool) (hw : width p = rawWidth p+k.toNat) :
    scalar (rawWord x) k = scalarFrame x := by
  have hh : rawWord x ++ (if k then [false] else []) = canonicalBits (width p) x.val := by
    apply sameBits
    · simp only [List.length_append,rawWord,canonicalBits_length,hw]
      cases k <;> rfl
    · have hfit : x.val < 2^width p := (ZMod.val_lt x).trans (Nat.lt_pow_succ_log_self (by decide) p)
      rw [readCanonicalBits _ _ hfit]
      cases k <;> simp [padValue,rawWordValue]
  rw [scalar,hh,scalarFrame]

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

theorem literalCodec (c : ZMod p) (k : Bool) (hw : width p = rawWidth p+k.toNat) :
    linearCells (rawWord c) (rawWord (1 : ZMod p)) k =
      emit (p := p) (some (1,[(X+C c,1)])) := by
  have ha : countCells = natFrame 1++natFrame 1++natFrame 2 := rfl
  simp [linearCells,scalarCodec _ _ hw,ha,emit,factorFrame,denseLinear,List.append_assoc]

theorem dispatcherCodec {Context : Type*}
    (splitter : NativeBerlekampCaller.BalancedSplitPort p Context)
    (C₀ : Nat) (hC : 1 ≤ C₀) (prep : PublicDispatcher.LargePreparation p Context splitter C₀)
    (c : ZMod p) : emitPublic (PublicDispatcher.factor splitter C₀ hC prep (X+C c)) =
        emit (p := p) (some (1,[(X+C c,1)])) := by
  have h := PublicDispatcher.factor_linear splitter C₀ hC prep (X+C c) (natDegree_X_add_C c)
  have hl : (X+C c).leadingCoeff = 1 := (monic_X_add_C c).leadingCoeff
  rw [hl] at h
  simp only [inv_one,map_one,mul_one] at h
  rw [h]
  simp [emitPublic,payload,factorPublicRecords]

omit [Fact (Nat.Prime p)] in
private theorem rulerParts :
    ∃ lo k, canonicalBits (rawWidth p+1) p = lo++[k] := by
  apply splitLast
  intro h
  have hL := congrArg List.length h
  simp [canonicalBits_length] at hL

/-- All raw monic linears over every prime field. The first coefficient
and both appearances of the leading scalar are copied from the original
two accepted packed words, and the original dispatcher codec is exact. -/
theorem raw_monic {Context : Type*}
    (splitter : NativeBerlekampCaller.BalancedSplitPort p Context)
    (C₀ : Nat) (hC : 1 ≤ C₀) (prep : PublicDispatcher.LargePreparation p Context splitter C₀)
    (c : ZMod p) :
    ∃ k t, t ≤ PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1)
      [rawWord c,rawWord (1 : ZMod p)]+3+checkSteps (rawWord c) (rawWord (1 : ZMod p))+emitSteps (rawWord c) (rawWord (1 : ZMod p)) k ∧
      execute tick t (fromRaw p (rawPair c 1)) =
      (.linear ⟨.ready,⟨(rawPair c 1).reverse,[]⟩,⟨[],padded (rawWord c)++padded (rawWord (1 : ZMod p))⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[true]⟩,
        ⟨[],emitPublic (PublicDispatcher.factor splitter C₀ hC prep (X+C c))⟩⟩,[]) := by
  let w := rawWord c
  let top := rawWord (1 : ZMod p)
  obtain ⟨lo,k,hr⟩ := rulerParts (p := p)
  obtain ⟨hl,hw⟩ := PublicConstantOutputTape.ruler_width lo k hr
  have hk : matchesOne top = true := by rw [matchesOne_value,rawWordValue,ZMod.val_one]
  let g : Port := ⟨.skipLower,⟨(rawPair c 1).reverse,[]⟩,⟨[],padded w++padded top⟩,
    ⟨[],lo++[k]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩
  have hg := monicPort g w top lo k ((canonicalBits_length _ _).trans hl.symm)
    (rawWordNonempty c) (rawWordNonempty 1) hk
  rw [← hr] at hg
  rw [literalCodec c k hw,← dispatcherCodec splitter C₀ hC prep c] at hg
  obtain ⟨t,_,ht,he⟩ := rawPairLaunch c 1 one_ne_zero _ _ hg
  exact ⟨k,t,by simpa only [w,top,Nat.add_assoc] using ht,he⟩

/-- Actual nonmonic linear raw input is returned for further work. No
factorization record is marked ready, no output cell was written. -/
theorem raw_nonmonic (c a : ZMod p) (ha : a ≠ 0) (h₁ : a ≠ 1) :
    ∃ t, t ≤ PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1)
      [rawWord c,rawWord a]+3+nonmonicSteps (rawWord c) (rawWord a) ∧
      execute tick t (fromRaw p (rawPair c a)) =
      (.linear ⟨.nonmonic,⟨(rawPair c a).reverse,[]⟩,⟨[],padded (rawWord c)++padded (rawWord a)⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,[]) := by
  let w := rawWord c
  let top := rawWord a
  obtain ⟨lo,k,hr⟩ := rulerParts (p := p)
  obtain ⟨hl,_⟩ := PublicConstantOutputTape.ruler_width lo k hr
  have hk : matchesOne top = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    rw [matchesOne_value,rawWordValue] at h
    have he : (a.val : ZMod p) = (1 : Nat) := congrArg (fun n : Nat => (n : ZMod p)) h
    simp [h₁] at he
  let g : Port := ⟨.skipLower,⟨(rawPair c a).reverse,[]⟩,⟨[],padded w++padded top⟩,
    ⟨[],lo++[k]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩
  have hg := nonmonicPort g w top lo k ((canonicalBits_length _ _).trans hl.symm) (rawWordNonempty a) hk
  rw [← hr] at hg
  obtain ⟨t,_,ht,he⟩ := rawPairLaunch c a ha _ _ hg
  exact ⟨t,ht,he⟩

end Reference

end PrimeFieldTapeLedger.ReducedAddTape.PublicMonicLinearOutputTape
