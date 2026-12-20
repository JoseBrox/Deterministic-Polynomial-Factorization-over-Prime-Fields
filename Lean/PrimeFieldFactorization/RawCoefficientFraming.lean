import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive FramingPhase where
  | start | copy | delimiter | rulerBack | outputBack | ready | bad

structure RawFramer where
  phase : FramingPhase
  input : WordHead
  ruler : WordHead
  output : PackedHead

/-- Turn delimiter-free fixed-width little-endian records into packed
records. One stationary trailing ruler cell marks the padding transition.
The width is never read as a natural; the same read-only ruler is rewound
for each record. Output gets one high zero bit then its separator. -/
def rawFramerTick (s : RawFramer) : RawFramer × List Bool :=
  match s.phase with
  | .start =>
    match s.input.rest with
    | [] => ({s with phase := .outputBack},[])
    | _::_ => ({s with phase := .copy},[])
  | .copy =>
    match s.ruler.rest with
    | [] => ({s with phase := .bad},[])
    | [_] => ({s with phase := .delimiter, output := ⟨.data false::s.output.past,[]⟩},[])
    | a::b::rs =>
      match s.input.rest with
      | [] => ({s with phase := .bad},[])
      | x::xs =>
        ({s with input := s.input.advance x xs, ruler := s.ruler.advance a (b::rs),
                 output := ⟨.data x::s.output.past,[]⟩},[])
  | .delimiter => ({s with phase := .rulerBack,output := ⟨.sep::s.output.past,[]⟩},[])
  | .rulerBack =>
    match s.ruler.past with
    | [] => ({s with phase := .start},[])
    | a::as => ({s with ruler := ⟨as,a::s.ruler.rest⟩},[])
  | .outputBack =>
    match s.output.past with
    | [] => ({s with phase := .ready},[])
    | a::as => ({s with output := ⟨as,a::s.output.rest⟩},[])
  | .ready | .bad => (s,[])

private theorem bitsWalk (xs rs ip rp : List Bool) (last : Bool) (op : List PackedCell)
    (hlen : xs.length = rs.length) (tail : List Bool) :
    execute rawFramerTick xs.length
      ⟨.copy,⟨ip,xs++tail⟩,⟨rp,rs++[last]⟩,⟨op,[]⟩⟩ =
      (⟨.copy,⟨xs.reverse++ip,tail⟩,⟨rs.reverse++rp,[last]⟩,
        ⟨(xs.map PackedCell.data).reverse++op,[]⟩⟩,[]) := by
  induction xs generalizing rs ip rp op with
  | nil =>
    cases rs with
    | nil => rfl
    | cons => simp at hlen
  | cons x xs ih =>
    cases rs with
    | nil => simp at hlen
    | cons a rs =>
      simp only [List.length_cons,Nat.succ_inj] at hlen
      rw [List.length_cons,execute.eq_2]
      cases rs with
      | nil =>
        simp only [List.cons_append,List.nil_append,rawFramerTick,WordHead.advance]
        have H := ih [] (x::ip) (a::rp) (.data x::op) hlen
        simp only [List.nil_append] at H
        rw [H]
        simp [List.reverse_cons,List.append_assoc]
      | cons b rs =>
        simp only [List.cons_append,rawFramerTick,WordHead.advance]
        have H := ih (b::rs) (x::ip) (a::rp) (.data x::op) hlen
        simp only [List.cons_append] at H
        rw [H]
        simp [List.reverse_cons,List.append_assoc]

private theorem rewindRuler (s : RawFramer) (ps rs : List Bool) :
    execute rawFramerTick (ps.length+1) {s with phase := .rulerBack,ruler := ⟨ps,rs⟩} =
      ({s with phase := .start,ruler := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [rawFramerTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindOutput (s : RawFramer) (ps rs : List PackedCell) :
    execute rawFramerTick (ps.length+1) {s with phase := .outputBack,output := ⟨ps,rs⟩} =
      ({s with phase := .ready,output := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [rawFramerTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem oneRawWord (xs r ip tail : List Bool) (last : Bool) (op : List PackedCell)
    (hlen : xs.length = r.length) (hn : 0 < xs.length) :
    execute rawFramerTick (2*xs.length+4)
      ⟨.start,⟨ip,xs++tail⟩,⟨[],r++[last]⟩,⟨op,[]⟩⟩ =
      (⟨.start,⟨xs.reverse++ip,tail⟩,⟨[],r++[last]⟩,
        ⟨(packet (xs++[false])).reverse++op,[]⟩⟩,[]) := by
  have E : rawFramerTick ⟨.start,⟨ip,xs++tail⟩,⟨[],r++[last]⟩,⟨op,[]⟩⟩ =
      (⟨.copy,⟨ip,xs++tail⟩,⟨[],r++[last]⟩,⟨op,[]⟩⟩,[]) := by
    cases xs with
    | nil => simp at hn
    | cons => rfl
  have C := bitsWalk xs r ip [] last op hlen tail
  have B := rewindRuler
    ⟨.rulerBack,⟨xs.reverse++ip,tail⟩,⟨r.reverse,[last]⟩,
      ⟨.sep::.data false::((xs.map PackedCell.data).reverse++op),[]⟩⟩ r.reverse [last]
  simp only [List.append_nil] at C
  simp only [List.length_reverse,List.reverse_reverse] at B
  rw [show 2*xs.length+4 = (xs.length+(((r.length+1)+1)+1))+1 by omega,execute.eq_2,E]
  simp only [List.nil_append]
  rw [execute_add,C]
  dsimp only
  rw [execute.eq_2]
  simp only [rawFramerTick,List.nil_append]
  rw [execute.eq_2]
  simp only [rawFramerTick,List.nil_append]
  rw [B]
  simp [packet,List.reverse_append]

/-- Specification only: these are the physically appended cells. -/
def framedWords (ws : List (List Bool)) : List PackedCell :=
  ws.flatMap (fun x => packet (x++[false]))

private theorem frameWords (m : Nat) (ws : List (List Bool)) (r ip tail : List Bool)
    (last : Bool) (op : List PackedCell) (hlen : r.length = m) (hm : 0 < m)
    (hw : ∀ bs ∈ ws, bs.length = m) :
    execute rawFramerTick ((2*m+4)*ws.length)
      ⟨.start,⟨ip,ws.flatten++tail⟩,⟨[],r++[last]⟩,⟨op,[]⟩⟩ =
      (⟨.start,⟨ws.flatten.reverse++ip,tail⟩,⟨[],r++[last]⟩,
        ⟨(framedWords ws).reverse++op,[]⟩⟩,[]) := by
  induction ws generalizing ip op with
  | nil => rfl
  | cons bs ws ih =>
    have bl := hw bs List.mem_cons_self
    have H := oneRawWord bs r ip (ws.flatten++tail) last op (bl.trans hlen.symm) (by omega)
    rw [bl] at H
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((2*m+4)*ws.length) (2*m+4),execute_add]
    simp only [List.flatten_cons,List.append_assoc,H]
    rw [ih _ _ (by intro w h; exact hw w (List.mem_cons_of_mem _ h))]
    simp [framedWords,List.reverse_append,List.append_assoc]

private theorem framedLength (m : Nat) (ws : List (List Bool)) (hw : ∀ bs ∈ ws, bs.length = m) :
    (framedWords ws).length = (m+2)*ws.length := by
  induction ws with
  | nil => rfl
  | cons bs ws ih =>
    have B := hw bs List.mem_cons_self
    have H := ih (by intro w h; exact hw w (List.mem_cons_of_mem _ h))
    simp only [framedWords,List.flatMap_cons,packet,List.length_append,List.length_map,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.mul_succ,B]
    change m+1+1+(framedWords ws).length = _
    rw [H]
    omega

/-- External initialization uses a contiguous bitstream and a read-only
word of length m+1 as ruler, for example the internal modulus word. -/
def rawFramerInput (src ruler : List Bool) : RawFramer :=
  ⟨.start,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩

/-- Exact local transition count from the raw fixed-width stream. -/
def framingSteps (m count : Nat) := (3*m+6)*count+2

/-- Uniform physical framing, with the ruler restored at the same head and
every previously unframed bit copied in order. The produced output head is
at the start; no pre-marked record boundary is used. -/
theorem rawFramingRun (m : Nat) (ws : List (List Bool)) (ruler : List Bool)
    (hm : 0 < m) (hr : ruler.length = m+1) (hw : ∀ bs ∈ ws, bs.length = m) :
    execute rawFramerTick (framingSteps m ws.length) (rawFramerInput ws.flatten ruler) =
      (⟨.ready,⟨ws.flatten.reverse,[]⟩,⟨[],ruler⟩,⟨[],framedWords ws⟩⟩,[]) := by
  have hn : ruler ≠ [] := by intro q; simp [q] at hr
  have T : ∃ r last, ruler = r++[last] :=
    ⟨ruler.dropLast,ruler.getLast hn,(List.dropLast_concat_getLast hn).symm⟩
  obtain ⟨r,last,rfl⟩ := T
  have rL : r.length = m := by simpa using hr
  have A := frameWords m ws r [] [] last [] rL hm hw
  simp only [List.append_nil] at A
  let s : RawFramer := ⟨.outputBack,⟨ws.flatten.reverse,[]⟩,⟨[],r++[last]⟩,
    ⟨(framedWords ws).reverse,[]⟩⟩
  have B := rewindOutput s (framedWords ws).reverse []
  simp only [List.reverse_reverse,List.append_nil] at B
  rw [show framingSteps m ws.length = (2*m+4)*ws.length+(((framedWords ws).reverse.length+1)+1) by
    rw [List.length_reverse,framedLength m ws hw]; unfold framingSteps
    simp only [Nat.add_mul,Nat.mul_assoc]; omega,execute_add]
  unfold rawFramerInput
  rw [A]
  dsimp only
  rw [execute.eq_2]
  simp only [rawFramerTick,List.nil_append]
  exact B

end PrimeFieldTapeLedger.ReducedAddTape
