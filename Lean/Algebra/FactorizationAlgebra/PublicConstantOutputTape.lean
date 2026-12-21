import FactorizationAlgebra.PublicFirstBranchTape

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicConstantOutputTape

open PublicFirstBranchTape (Tag Probe)
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive Mode where
  | start (tag : Tag) | load | copy (pending rulerBit : Bool)
  | scalarSep | countZero | countEnd | rewindIn | rewindOut
  | ready | pass (tag : Tag) | bad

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

private def movePair (s : Port) (b r : Bool) (x : List PackedCell) (rs : List Bool) : Port :=
  {s with packed := ⟨.data b::s.packed.past,x⟩, ruler := s.ruler.advance r rs}

/-- A one-cell delay retains the final padded bit exactly when the last
actual modulus bit is one (in particular for p=2). Only blank output
cells are written. No runtime word length, natural-number comparison,
coefficient decoding, or returned record is used by this transition. -/
def nextPort (s : Port) : Port :=
  match s.mode with
  | .ready | .pass _ | .bad => s
  | .start .zero => write s (.data false) .rewindOut
  | .start .constant => write s (.data true) .load
  | .start .linear => {s with mode := .pass .linear}
  | .start .higher => {s with mode := .pass .higher}
  | .load =>
    match s.packed.rest, s.ruler.rest with
    | .data b::x, r::rs => {movePair s b r x rs with mode := .copy b r}
    | _,_ => bad s
  | .copy b r =>
    match s.packed.rest, s.ruler.rest with
    | .data c::x, t::ts => write (movePair s c t x ts) (.data b) (.copy c t)
    | [.sep], [] =>
      if b then bad s else
        let post := {s with packed := ⟨.sep::s.packed.past,[]⟩}
        if r then write post (.data false) .scalarSep else write post .sep .countZero
    | _,_ => bad s
  | .scalarSep => write s .sep .countZero
  | .countZero => write s (.data false) .countEnd
  | .countEnd => write s .sep .rewindIn
  | .rewindIn =>
    match s.packed.past, s.ruler.past with
    | .sep::x, _ => {s with packed := ⟨x,.sep::s.packed.rest⟩}
    | .data b::x, r::rs =>
      {s with packed := ⟨x,.data b::s.packed.rest⟩, ruler := ⟨rs,r::s.ruler.rest⟩}
    | [],[] => {s with mode := .rewindOut}
    | _,_ => bad s
  | .rewindOut =>
    match s.output.past with
    | [] => {s with mode := .ready}
    | c::cs => {s with output := ⟨cs,c::s.output.rest⟩}

def portTick (s : Port) : Port × List Bool := (nextPort s,[])

def launchPort (g : Probe) (tag : Tag) (out : PackedHead) : Port :=
  ⟨.start tag,g.raw,g.packed,g.ruler,g.degree,out⟩

private theorem rewindOutput (g : Port) (ps rs : List PackedCell) :
    execute portTick (ps.length+1) {g with mode := .rewindOut, output := ⟨ps,rs⟩} =
      ({g with mode := .ready,output := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [portTick,nextPort,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindInputs (g : Port) (ds ms : List Bool)
    (x : List PackedCell) (r : List Bool) (h : ds.length = ms.length) :
    execute portTick (ds.length+1)
      {g with mode := .rewindIn, packed := ⟨ds.map PackedCell.data,x⟩,ruler := ⟨ms,r⟩} =
      ({g with mode := .rewindOut,packed := ⟨[],(ds.reverse.map PackedCell.data)++x⟩, ruler := ⟨[],ms.reverse++r⟩},[]) := by
  induction ds generalizing ms x r with
  | nil =>
    cases ms with
    | nil => rfl
    | cons b bs => simp at h
  | cons b ds ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      have he : ds.length = ms.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      simp only [portTick,nextPort,List.map_cons,ih _ _ _ he,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

/-- The measured local time includes writing, both input rewinds and
returning the original output head to the first newly written cell. -/
def constantSteps (m : Nat) (keepPad : Bool) : Nat := 3*m+13+2*keepPad.toNat

def constantCells (w : List Bool) (keepPad : Bool) : List PackedCell :=
  [.data true] ++ packet (w ++ if keepPad then [false] else []) ++ [.data false,.sep]

private theorem copyPrefix (g : Port) (ds ms : List Bool) (b r k : Bool)
    (ps : List PackedCell) (rs : List Bool) (os : List PackedCell) (h : ds.length = ms.length) :
    execute portTick (ds.length+1)
      {g with mode := .copy b r, packed := ⟨ps,packet (ds++[false])⟩, ruler := ⟨rs,ms++[k]⟩, output := ⟨os,[]⟩} =
      ({g with mode := .copy false k, packed := ⟨.data false::(ds.reverse.map PackedCell.data)++ps,[.sep]⟩, ruler := ⟨k::ms.reverse++rs,[]⟩,output := ⟨((b::ds).reverse.map PackedCell.data)++os,[]⟩},[]) := by
  induction ds generalizing ms b r ps rs os with
  | nil =>
    cases ms with
    | nil => rfl
    | cons m ms => simp at h
  | cons d ds ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      have he : ds.length = ms.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      change
        (let z := execute portTick (ds.length+1)
          {g with mode := .copy d m, packed := ⟨.data d::ps,packet (ds++[false])⟩, ruler := ⟨m::rs,ms++[k]⟩,output := ⟨.data b::os,[]⟩}
         (z.1,[]++z.2)) = _
      rw [ih _ _ _ _ _ _ he]
      simp [List.reverse_cons,List.append_assoc]

theorem zeroPort (g : Probe) :
    execute portTick 3 (launchPort g .zero ⟨[],[]⟩) =
      ({launchPort g .zero ⟨[],[.data false]⟩ with mode := .ready},[]) := rfl

theorem passPort (g : Probe) :
    execute portTick 1 (launchPort g .linear ⟨[],[]⟩) =
      ({launchPort g .linear ⟨[],[]⟩ with mode := .pass .linear},[]) ∧
    execute portTick 1 (launchPort g .higher ⟨[],[]⟩) =
      ({launchPort g .higher ⟨[],[]⟩ with mode := .pass .higher},[]) := ⟨rfl,rfl⟩

private theorem layConstant (raw degree : WordHead) (w low : List Bool) (k : Bool)
    (hw : w.length = low.length) (hn : w ≠ []) :
    execute portTick (w.length+5+k.toNat)
      ⟨.start .constant,raw,⟨[],packet (w++[false])⟩,⟨[],low++[k]⟩,degree,⟨[],[]⟩⟩ =
      (⟨.rewindIn,raw,⟨.sep::(w++[false]).reverse.map PackedCell.data,[]⟩,
        ⟨(low++[k]).reverse,[]⟩,degree,⟨(constantCells w k).reverse,[]⟩⟩,[]) := by
  cases w with
  | nil => contradiction
  | cons b ds =>
    cases low with
    | nil => simp at hw
    | cons r ms =>
      have hh : ds.length = ms.length := by simpa using hw
      let g : Port := ⟨.copy b r,raw,⟨[.data b],packet (ds++[false])⟩,
        ⟨[r],ms++[k]⟩,degree,⟨[.data true],[]⟩⟩
      rw [show (b::ds).length+5+k.toNat = 2+((ds.length+1)+(3+k.toNat)) by
        simp only [List.length_cons]; omega,execute_add]
      have h2 : execute portTick 2
          ⟨.start .constant,raw,⟨[],packet ((b::ds)++[false])⟩,⟨[],(r::ms)++[k]⟩,degree,⟨[],[]⟩⟩ =
          (g,[]) := rfl
      rw [h2]
      change (let e := execute portTick ((ds.length+1)+(3+k.toNat)) g; (e.1,[]++e.2)) = _
      rw [execute_add,copyPrefix g ds ms b r k [.data b] [r] [.data true] hh]
      cases k <;> simp [g,execute,portTick,nextPort,write,constantCells,packet,List.reverse_cons,
        List.reverse_append,List.map_append,List.append_assoc]

/-- Same original heads and one physical output bank, starting from the
actual padded input word and its mounted aligned modulus word. -/
theorem constantPort (raw degree : WordHead) (w low : List Bool) (k : Bool)
    (hw : w.length = low.length) (hn : w ≠ []) :
    execute portTick (constantSteps w.length k)
      ⟨.start .constant,raw,⟨[],packet (w++[false])⟩,⟨[],low++[k]⟩,degree,⟨[],[]⟩⟩ =
      (⟨.ready,raw,⟨[],packet (w++[false])⟩,⟨[],low++[k]⟩,degree,
        ⟨[],constantCells w k⟩⟩,[]) := by
  let L := constantCells w k
  let g : Port := ⟨.rewindIn,raw,⟨.sep::(w++[false]).reverse.map PackedCell.data,[]⟩,
      ⟨(low++[k]).reverse,[]⟩,degree,⟨L.reverse,[]⟩⟩
  have hL : L.length = w.length+4+k.toNat := by cases k <;> simp [L,constantCells,packet]
  have hp := rewindInputs g (w++[false]).reverse (low++[k]).reverse [.sep] []
    (by simpa using hw)
  have he : execute portTick (w.length+3) g =
      (⟨.rewindOut,raw,⟨[],packet (w++[false])⟩,⟨[],low++[k]⟩,degree,⟨L.reverse,[]⟩⟩,[]) := by
    rw [show w.length+3 = ((w++[false]).reverse.length+1)+1 by simp,execute.eq_2]
    change (let z := execute portTick ((w++[false]).reverse.length+1) {g with mode := .rewindIn, packed := ⟨(w++[false]).reverse.map PackedCell.data,[.sep]⟩, ruler := ⟨(low++[k]).reverse,[]⟩}; (z.1,[]++z.2)) = _
    rw [hp]
    simp [packet,g]
  rw [show constantSteps w.length k = (w.length+5+k.toNat + (w.length+3)) + (L.reverse.length+1) by
        simp only [constantSteps,List.length_reverse,hL]; omega,
      execute_add,execute_add,layConstant raw degree w low k hw hn]
  change (let e := execute portTick (w.length+3) g
      let t := execute portTick (L.reverse.length+1) e.1
      (t.1,([]++e.2)++t.2)) = _
  rw [he]
  have hr := rewindOutput
    (⟨.rewindOut,raw,⟨[],packet (w++[false])⟩,⟨[],low++[k]⟩,degree,⟨L.reverse,[]⟩⟩ : Port)
    L.reverse []
  simpa only [List.nil_append,List.append_nil,List.reverse_reverse,L] using hr

/-- The extra output lane is premounted at raw entry and carried unchanged
through the existing input controller. It is not created at handoff. -/
inductive State where
  | input (s : PublicFirstBranchTape.State) (output : PackedHead)
  | sending (s : Port)

def admission (s : PublicFirstBranchTape.State) (out : PackedHead) : Option Port :=
  match s with
  | .probing g =>
    match g.mode with
    | .ready tag => some (launchPort g tag out)
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .input s out =>
    match admission s out with
    | some a => (.sending a,[])
    | none =>
      let r := PublicFirstBranchTape.tick s
      (.input r.1 out,r.2)
  | .sending s => (.sending (nextPort s),[])

def fromRaw (p : Nat) (src : List Bool) : State :=
  .input (PublicFirstBranchTape.fromRaw p src) ⟨[],[]⟩

private theorem input_idle (s : PublicFirstBranchTape.State) (out : PackedHead)
    {a : Port} (ha : admission s out = some a) (n : Nat) :
    execute PublicFirstBranchTape.tick n s = (s,[]) := by
  have he : PublicFirstBranchTape.tick s = (s,[]) := by
    cases s with
    | loading s => cases ha
    | probing g =>
      unfold admission at ha
      cases hg : g.mode <;> simp [hg] at ha
      simp only [PublicFirstBranchTape.tick,PublicFirstBranchTape.probeTick,hg]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem switchBy (s : PublicFirstBranchTape.State) (out : PackedHead)
    (a : Port) (n : Nat) (h : admission (execute PublicFirstBranchTape.tick n s).1 out = some a) :
    ∃ j, 1 ≤ j ∧ j ≤ n+1 ∧ execute tick j (.input s out) =
      (.sending a,(execute PublicFirstBranchTape.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s out with
    | some b =>
      rw [input_idle s out e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,hj',he⟩ := ih (PublicFirstBranchTape.tick s).1 h
      exact ⟨j+1,by omega,by omega,by simp only [execute.eq_2,tick,e,he]⟩

private theorem sendingLift (g : Port) (n : Nat) :
    execute tick n (.sending g) = (let r := execute portTick n g; (.sending r.1,r.2)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,portTick,ih]

/-- A single composed transition clock, with a genuinely charged handoff at
the first ready branch tag, followed by precisely the local physical run. -/
theorem launchThrough (s : PublicFirstBranchTape.State) (out : PackedHead) (g : Probe)
    (tag : Tag) (n k : Nat) (z : Port) (hg : g.mode = .ready tag)
    (hs : execute PublicFirstBranchTape.tick n s = (.probing g,[]))
    (hk : execute portTick k (launchPort g tag out) = (z,[])) :
    ∃ t, k+1 ≤ t ∧ t ≤ n+1+k ∧ execute tick t (.input s out) = (.sending z,[]) := by
  have h : admission (execute PublicFirstBranchTape.tick n s).1 out =
      some (launchPort g tag out) := by simp [hs,admission,hg]
  obtain ⟨j,hj,hj',hr⟩ := switchBy s out (launchPort g tag out) n h
  refine ⟨j+k,by omega,by omega,?_⟩
  rw [execute_add,hr,hs]
  change (let b := execute tick k (.sending (launchPort g tag out)); (b.1,[]++b.2)) = _
  rw [sendingLift,hk]
  rfl

private theorem appendBitValue (xs : List Bool) (k : Bool) :
    represented id (xs++[k]) = represented id xs + 2^xs.length * bitN k := by
  induction xs with
  | nil => simp [represented]
  | cons b xs ih =>
    simp only [List.cons_append,represented,id_eq,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    ring

private theorem splitLast (xs : List Bool) (h : xs ≠ []) : ∃ ys k, xs = ys++[k] := by
  cases e : xs.reverse with
  | nil => exact False.elim (h (List.reverse_eq_nil_iff.mp e))
  | cons k ys =>
    refine ⟨ys.reverse,k,?_⟩
    simpa [List.reverse_cons] using congrArg List.reverse e

section Reference

variable {p : Nat} [Fact p.Prime]

/-- The actual last ruler bit, not an external format flag, tells the
emitter whether the public codec needs the extra high zero. -/
theorem ruler_width (lo : List Bool) (k : Bool)
    (hr : canonicalBits (rawWidth p+1) p = lo++[k]) :
    lo.length = rawWidth p ∧ width p = rawWidth p + k.toNat := by
  have hL := congrArg List.length hr
  simp only [canonicalBits_length,List.length_append,List.length_singleton] at hL
  have hl : lo.length = rawWidth p := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hle : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
  have hfit : p < 2^(rawWidth p+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (rawWidth p)
    omega
  have hN := congrArg (represented id) hr
  rw [readCanonicalBits _ _ hfit,appendBitValue,hl] at hN
  refine ⟨hl,?_⟩
  have hlog : Nat.log 2 p ≤ rawWidth p := Nat.log_le_clog 2 p
  cases k with
  | false =>
    have hv := represented_lt id lo
    rw [hl] at hv
    simp [bitN,Bool.toNat] at hN ⊢
    have hu : Nat.log 2 p < rawWidth p :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp).2 (by omega)
    have hd : (rawWidth p).pred ≤ Nat.log 2 p :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp).2
        (Nat.pow_pred_clog_lt_self 2 (Fact.out : p.Prime).one_lt).le
    have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
    rw [Nat.pred_eq_sub_one] at hd
    unfold width
    omega
  | true =>
    have hge : 2^rawWidth p ≤ p := by simp [bitN] at hN; omega
    have hu : rawWidth p ≤ Nat.log 2 p :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp).2 hge
    unfold width
    change Nat.log 2 p + 1 = rawWidth p + 1
    omega

private theorem constantCells_codec (c : ZMod p) (lo : List Bool) (k : Bool)
    (hr : canonicalBits (rawWidth p+1) p = lo++[k]) :
    constantCells (rawWord c) k = emit (p := p) (some (c,[])) := by
  have hw := (ruler_width lo k hr).2
  have h1 : c.val < 2^rawWidth p := (ZMod.val_lt c).trans_le (Nat.le_pow_clog (by decide) p)
  have h2 : c.val < 2^width p :=
    (ZMod.val_lt c).trans (Nat.lt_pow_succ_log_self (by decide) p)
  have he : rawWord c ++ (if k then [false] else []) = canonicalBits (width p) c.val := by
    apply sameBits
    · simp only [List.length_append,rawWord,canonicalBits_length,hw]
      cases k <;> rfl
    · rw [readCanonicalBits _ _ h2]
      cases k <;> simp [rawWord,appendBitValue,readCanonicalBits _ _ h1,bitN]
  have hzero : natFrame 0 = [.data false,.sep] := rfl
  simp [constantCells,he,emit,scalarFrame,hzero]

private theorem oneWord (c : ZMod p) :
    readPadded (framedWords [rawWord c]) = some (0,C c) := by
  have h := readPadded_padded [c] (Or.inl rfl)
  have hc : ofDense [c] = C c := by
    ext i
    change ([c] : List (ZMod p))[i]?.getD 0 = (C c).coeff i
    cases i <;> simp [coeff_C]
  rw [hc] at h
  exact h

private theorem singletonRoute (c : ZMod p) :
    execute PublicFirstBranchTape.tick
      (PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) [rawWord c])
      (PublicFirstBranchTape.fromRaw p (rawWord c)) =
      (.probing ⟨.ready (if c = 0 then .zero else .constant),⟨(rawWord c).reverse,[]⟩,
        ⟨[],packet (rawWord c++[false])⟩,⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[]⟩⟩,[]) := by
  have hw : ∀ w ∈ [rawWord c], w.length = rawWidth p := by
    intro w h
    simp only [List.mem_singleton] at h
    rw [h,rawWord,canonicalBits_length]
  have hv : ∀ w ∈ [rawWord c], represented id w < p := by
    intro w h
    simp only [List.mem_singleton] at h
    have hf : c.val < 2^rawWidth p := (ZMod.val_lt c).trans_le (Nat.le_pow_clog (by decide) p)
    rw [h,rawWord,readCanonicalBits _ _ hf]
    exact ZMod.val_lt c
  have hc : (PublicPackedRangeGate.rowShape .empty ([rawWord c].map fun w => w++[false])).accepts = true := rfl
  have h := PublicFirstBranchTape.raw_branch_reference [rawWord c] hw hv hc (oneWord c)
  have ht : PublicFirstBranchTape.referenceTag (C c) = (if c = 0 then .zero else .constant) := by
    by_cases hz : c = 0 <;> simp [PublicFirstBranchTape.referenceTag,hz,natDegree_C]
  rw [ht] at h
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,framedWords,List.flatMap_cons,
    List.flatMap_nil,List.replicate_zero] using h

/-- Raw zero takes the original public zero exit. The actual emitted
packet is distinct from a nonzero constant carrying zero factors. -/
theorem raw_zero (solve : ∀ f : (ZMod p)[X], f.Monic → CertifiedLeaves f) :
    ∃ t, t ≤ PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) [rawWord (0 : ZMod p)]+4 ∧
      execute tick t (fromRaw p (rawWord (0 : ZMod p))) =
        (.sending ⟨.ready,⟨(rawWord (0 : ZMod p)).reverse,[]⟩,⟨[],packet (rawWord (0 : ZMod p)++[false])⟩,
          ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[]⟩,
          ⟨[],emitPublic (factorPublicComposed solve 0)⟩⟩,[]) := by
  let w := rawWord (0 : ZMod p)
  let g : Probe := ⟨.ready .zero,⟨w.reverse,[]⟩,⟨[],packet (w++[false])⟩,
    ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[]⟩⟩
  have hg := singletonRoute (0 : ZMod p)
  simp only [ite_true] at hg
  obtain ⟨t,_,ht,h⟩ := launchThrough (PublicFirstBranchTape.fromRaw p w) ⟨[],[]⟩ g .zero
    _ 3 _ rfl hg (zeroPort g)
  refine ⟨t,by simpa only [w] using ht,?_⟩
  rw [(factorPublicComposed_zero_iff solve 0).2 rfl]
  exact h

/-- For every prime including 2, the actual raw nonzero constant produces
the unchanged public dispatcher-independent constant factor record.
Its scalar came from the same original accepted input bank. -/
theorem raw_constant (solve : ∀ f : (ZMod p)[X], f.Monic → CertifiedLeaves f)
    (c : ZMod p) (hc : c ≠ 0) :
    ∃ t, t ≤ PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) [rawWord c]+(3*rawWidth p+16) ∧
      execute tick t (fromRaw p (rawWord c)) =
        (.sending ⟨.ready,⟨(rawWord c).reverse,[]⟩,⟨[],packet (rawWord c++[false])⟩,
          ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],[]⟩,
          ⟨[],emitPublic (factorPublicComposed solve (C c))⟩⟩,[]) := by
  let w := rawWord c
  let ps := canonicalBits (rawWidth p+1) p
  have hp : ps ≠ [] := by
    intro h
    have hL := congrArg List.length h
    simp [ps,canonicalBits_length] at hL
  obtain ⟨lo,k,hr⟩ := splitLast ps hp
  let g : Probe := ⟨.ready .constant,⟨w.reverse,[]⟩,⟨[],packet (w++[false])⟩,⟨[],ps⟩,⟨[],[]⟩⟩
  have hw : w.length = rawWidth p := canonicalBits_length _ _
  have hn : w ≠ [] := by
    intro h
    have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
    simp [h] at hw
    omega
  have hg := singletonRoute c
  simp only [hc,ite_false] at hg
  have hk := constantPort ⟨w.reverse,[]⟩ ⟨[],[]⟩ w lo k
    (hw.trans (ruler_width lo k hr).1.symm) hn
  rw [← hr] at hk
  obtain ⟨t,_,ht,h⟩ := launchThrough (PublicFirstBranchTape.fromRaw p w) ⟨[],[]⟩ g .constant
    _ _ _ rfl hg hk
  refine ⟨t,?_ ,?_⟩
  · have hb : k.toNat ≤ 1 := by cases k <;> decide
    simp only [constantSteps,hw,w] at ht
    omega
  · have hcodec : emitPublic (factorPublicComposed solve (C c)) = emit (p := p) (some (c,[])) := by
      rw [factorPublicComposed_constant solve c hc]
      simp [emitPublic,payload,factorPublicRecords]
    rw [hcodec,← constantCells_codec c lo k hr]
    exact h

end Reference

end PrimeFieldTapeLedger.ReducedAddTape.PublicConstantOutputTape
