import FactorizationAlgebra.PublicNonmonicLinearOutput

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingCapture

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive Mode where
  | seekEnd | findTop | copyTop | checkEnd | backTop | backPrefix | ready | malformed

structure Work where
  mode : Mode
  raw : WordHead
  packed : PackedHead
  ruler : WordHead
  degree : WordHead
  output : PackedHead
  leading : WordHead
  banks : PublicNonmonicPowerIngress.Banks

private def bad (s : Work) : Work × List Bool := ({s with mode := .malformed},[])

/-- No degree, width, or count is consulted by this controller. It
finds the last occupied word by the actual final blank and delimiters,
copies it in its original low-to-high order, then restores both heads.
The original modulus, unary degree, raw and output lanes do not move. -/
def captureTick (s : Work) : Work × List Bool :=
  match s.mode with
  | .ready | .malformed => (s,[])
  | .seekEnd =>
    match s.packed.rest with
    | c::cs => ({s with packed := ⟨c::s.packed.past,cs⟩},[])
    | [] =>
      match s.packed.past with
      | .sep::cs => ({s with mode := .findTop,packed := ⟨cs,[.sep]⟩},[])
      | _ => bad s
  | .findTop =>
    match s.packed.past with
    | .data b::cs => ({s with packed := ⟨cs,.data b::s.packed.rest⟩},[])
    | .sep::_ =>
      match s.packed.rest with
      | .data _::_ => ({s with mode := .copyTop},[])
      | _ => bad s
    | [] => bad s
  | .copyTop =>
    match s.packed.rest,s.leading.rest with
    | .data b::cs,[] =>
      ({s with packed := ⟨.data b::s.packed.past,cs⟩,leading := s.leading.advance b []},[])
    | .sep::cs,[] => ({s with mode := .checkEnd,packed := ⟨.sep::s.packed.past,cs⟩},[])
    | _,_ => bad s
  | .checkEnd =>
    match s.packed.past,s.packed.rest with
    | .sep::cs,[] => ({s with mode := .backTop,packed := ⟨cs,[.sep]⟩},[])
    | _,_ => bad s
  | .backTop =>
    match s.packed.past,s.leading.past with
    | .data b::cs,d::ds =>
      ({s with packed := ⟨cs,.data b::s.packed.rest⟩,leading := ⟨ds,d::s.leading.rest⟩},[])
    | .sep::_,[] => ({s with mode := .backPrefix},[])
    | _,_ => bad s
  | .backPrefix =>
    match s.packed.past with
    | [] => ({s with mode := .ready},[])
    | c::cs => ({s with packed := ⟨cs,c::s.packed.rest⟩},[])

private theorem chain {s u v : Work} {n m : Nat}
    (hn : execute captureTick n s = (u,[])) (hm : execute captureTick m u = (v,[])) :
    execute captureTick (n+m) s = (v,[]) := by simp [execute_add,hn,hm]

private theorem seek (s : Work) (past rs : List PackedCell) :
    execute captureTick rs.length {s with mode := .seekEnd,packed := ⟨past,rs⟩} =
      ({s with mode := .seekEnd,packed := ⟨rs.reverse++past,[]⟩},[]) := by
  induction rs generalizing past with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [captureTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem findTop (s : Work) (xs : List Bool) (past tail : List PackedCell)
    (h : ∃ bs : Bool × List PackedCell, xs.reverse.map PackedCell.data++tail = .data bs.1::bs.2) :
    execute captureTick (xs.length+1)
      {s with mode := .findTop,packed := ⟨xs.map PackedCell.data++(.sep::past),tail⟩} =
      ({s with mode := .copyTop,packed := ⟨.sep::past,xs.reverse.map PackedCell.data++tail⟩},[]) := by
  induction xs generalizing tail with
  | nil =>
    obtain ⟨⟨b,t⟩,h⟩ := h
    change tail = .data b::t at h
    rw [h]
    rfl
  | cons b xs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute captureTick (xs.length+1) {s with mode := .findTop,packed := ⟨xs.map PackedCell.data++(.sep::past),.data b::tail⟩}; (e.1,[]++e.2)) = _
    have hh : ∃ bs : Bool × List PackedCell, xs.reverse.map PackedCell.data++(.data b::tail) = .data bs.1::bs.2 := by
      simpa [List.reverse_cons,List.append_assoc] using h
    rw [ih _ hh]
    simp [List.reverse_cons,List.append_assoc]

private theorem copyTop (s : Work) (xs : List Bool) (past tail : List PackedCell) (res : List Bool) :
    execute captureTick (xs.length+1)
      {s with mode := .copyTop,packed := ⟨past,packet xs++tail⟩,leading := ⟨res,[]⟩} =
      ({s with mode := .checkEnd,packed := ⟨(packet xs).reverse++past,tail⟩,leading := ⟨xs.reverse++res,[]⟩},[]) := by
  induction xs generalizing past res with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute captureTick (xs.length+1) {s with mode := .copyTop,packed := ⟨.data b::past,packet xs++tail⟩,leading := ⟨b::res,[]⟩}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem backTop (s : Work) (xs : List Bool) (past tail : List PackedCell) (res : List Bool) :
    execute captureTick (xs.length+1)
      {s with mode := .backTop,packed := ⟨xs.map PackedCell.data++(.sep::past),tail⟩,leading := ⟨xs,res⟩} =
      ({s with mode := .backPrefix,packed := ⟨.sep::past,xs.reverse.map PackedCell.data++tail⟩,leading := ⟨[],xs.reverse++res⟩},[]) := by
  induction xs generalizing tail res with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute captureTick (xs.length+1) {s with mode := .backTop,packed := ⟨xs.map PackedCell.data++(.sep::past),.data b::tail⟩,leading := ⟨xs,b::res⟩}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem backPrefix (s : Work) (past tail : List PackedCell) :
    execute captureTick (past.length+1) {s with mode := .backPrefix,packed := ⟨past,tail⟩} =
      ({s with mode := .ready,packed := ⟨[],past.reverse++tail⟩},[]) := by
  induction past generalizing tail with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [captureTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

def cost (L n : Nat) : Nat := 2*L+4*n+7

/-- Cost includes the initial scan of all P = L+n+1 occupied cells, the
measured return to the last record, the actual ordered copy, and both
rewinds. The earlier records need not be reconstructed or decoded. -/
theorem capture_exact (s : Work) (lo : List PackedCell) (b : List Bool)
    (hne : b ≠ []) :
    let prior := lo++[PackedCell.sep]
    let inCells := prior++packet b
    execute captureTick (cost prior.length b.length)
      {s with mode := .seekEnd,packed := ⟨[],inCells⟩,leading := ⟨[],[]⟩} =
      ({s with mode := .ready,packed := ⟨[],inCells⟩,leading := ⟨[],b⟩},[]) := by
  let prior := lo++[PackedCell.sep]
  let input := prior++packet b
  let p := lo.reverse
  let xs := b.reverse.map PackedCell.data
  let a : Work := {s with mode := .seekEnd,packed := ⟨[],input⟩,leading := ⟨[],[]⟩}
  have hi : input.reverse = .sep::xs++(.sep::p) := by
    simp [input,prior,p,xs,packet,List.reverse_append,List.map_reverse,List.append_assoc]
  have hP : prior.reverse = .sep::p := by simp [prior,p,List.reverse_append]
  have hl : input.length = prior.length+b.length+1 := by simp [input,packet]; omega
  have H₀ := seek a [] input
  simp only [List.append_nil,hi] at H₀
  have H₁ : execute captureTick 1 {a with mode := .seekEnd,packed := ⟨.sep::xs++(.sep::p),[]⟩} =
      ({a with mode := .findTop,packed := ⟨xs++(.sep::p),[.sep]⟩},[]) := rfl
  have hh : ∃ z : Bool × List PackedCell, b.reverse.reverse.map PackedCell.data++[.sep] = .data z.1::z.2 := by
    rw [List.reverse_reverse]
    cases b with
    | nil => contradiction
    | cons b bs => exact ⟨(b,bs.map PackedCell.data++[.sep]),rfl⟩
  have H₂ := findTop a b.reverse p [.sep] hh
  simp only [List.length_reverse,List.reverse_reverse] at H₂
  have H₃ := copyTop a b (.sep::p) [] []
  simp only [List.append_nil] at H₃
  have hB : (packet b).reverse = .sep::xs := by simp [packet,xs,List.reverse_append,List.map_reverse]
  rw [hB] at H₃
  have H₄ : execute captureTick 1
      {a with mode := .checkEnd,packed := ⟨(.sep::xs)++(.sep::p),[]⟩,leading := ⟨b.reverse,[]⟩} =
      ({a with mode := .backTop,packed := ⟨xs++(.sep::p),[.sep]⟩,leading := ⟨b.reverse,[]⟩},[]) := rfl
  have H₅ := backTop a b.reverse p [.sep] []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H₅
  have H₆ := backPrefix ({a with leading := ⟨[],b⟩} : Work) prior.reverse (packet b)
  rw [List.length_reverse,List.reverse_reverse,hP] at H₆
  have ha :
      execute captureTick (input.length+1+(b.length+1)+(b.length+1)+1+(b.length+1)+(prior.length+1)) a =
      ({a with mode := .ready,packed := ⟨[],input⟩,leading := ⟨[],b⟩},[]) :=
    chain (chain (chain (chain (chain (chain H₀ H₁) H₂) H₃) H₄) H₅) H₆
  have htime : input.length+1+(b.length+1)+(b.length+1)+1+(b.length+1)+(prior.length+1) =
      cost prior.length b.length := by rw [hl]; unfold cost; omega
  rw [htime] at ha
  exact ha

/-- Exact location of the previous higher-degree exit, including the
old unopened arithmetic bank. No older low-degree result is reopened. -/
def parkedHigher (g : PublicConstantOutputTape.Port) (b : PublicNonmonicPowerIngress.Banks) :
    PublicNonmonicLinearOutput.State := .before (.before (.input (.base (.sending g)) b))

inductive State where
  | prior (s : PublicNonmonicLinearOutput.State) (resident : WordHead)
  | capturing (s : Work)

def admission (s : PublicNonmonicLinearOutput.State) (resident : WordHead) : Option Work :=
  match s with
  | .before (.before (.input (.base (.sending g)) bs)) =>
    match g.mode with
    | .pass .higher => some ⟨.seekEnd,g.raw,g.packed,g.ruler,g.degree,g.output,resident,bs⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .prior s resident =>
    match admission s resident with
    | some a => (.capturing a,[])
    | none =>
      let r := PublicNonmonicLinearOutput.tick s
      (.prior r.1 resident,r.2)
  | .capturing s =>
    let r := captureTick s
    (.capturing r.1,r.2)

def fromRaw (p : Nat) (src : List Bool) : State :=
  .prior (PublicNonmonicLinearOutput.fromRaw p src) ⟨[],[]⟩

private theorem parkedIdle (s : PublicNonmonicLinearOutput.State) (r : WordHead) {a : Work}
    (h : admission s r = some a) (n : Nat) :
    execute PublicNonmonicLinearOutput.tick n s = (s,[]) := by
  have he : PublicNonmonicLinearOutput.tick s = (s,[]) := by
    cases s with
    | formatting => cases h
    | before s =>
      cases s with
      | loading => cases h
      | multiplying => cases h
      | before s =>
        cases s with
        | mounting => cases h
        | powering => cases h
        | input s bs =>
          cases s with
          | linear => cases h
          | base s =>
            cases s with
            | input => cases h
            | sending g =>
              unfold admission at h
              cases hi : g.mode <;> simp [hi] at h
              rename_i tag
              cases tag <;> simp at h
              simp only [PublicNonmonicLinearOutput.tick,PublicNonmonicLinearOutput.admission,
                PublicNonmonicNormalizedLower.tick,PublicNonmonicNormalizedLower.admission,
                PublicNonmonicPowerIngress.tick,PublicNonmonicPowerIngress.admitPrior,
                PublicMonicLinearOutputTape.tick,PublicMonicLinearOutputTape.admission,
                PublicConstantOutputTape.tick,PublicConstantOutputTape.nextPort,hi]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enter (s : PublicNonmonicLinearOutput.State) (r : WordHead) (a : Work)
    (n : Nat) (h : admission (execute PublicNonmonicLinearOutput.tick n s).1 r = some a) :
    ∃ j ≤ n+1, execute tick j (.prior s r) =
      (.capturing a,(execute PublicNonmonicLinearOutput.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s r with
    | some b =>
      rw [parkedIdle s r e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,he⟩ := ih (PublicNonmonicLinearOutput.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,he]⟩

/-- An old run that never reaches the actual higher pass is unchanged,
including every previously completed public zero and linear packet. -/
theorem unopened (s : PublicNonmonicLinearOutput.State) (r : WordHead) (n : Nat)
    (h : admission (execute PublicNonmonicLinearOutput.tick n s).1 r = none) :
    execute tick n (.prior s r) =
      (let z := execute PublicNonmonicLinearOutput.tick n s; (.prior z.1 r,z.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admission s r with
    | some a =>
      rw [parkedIdle s r e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

private theorem captureLift (s : Work) (n : Nat) :
    execute tick n (.capturing s) =
      (let r := execute captureTick n s; (.capturing r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

theorem throughCapture (s z : PublicNonmonicLinearOutput.State) (a b : Work)
    (resident : WordHead) (n k : Nat) (out : List Bool)
    (hs : ChargedSegment PublicNonmonicLinearOutput.tick s z out n)
    (ha : admission z resident = some a) (hb : execute captureTick k a = (b,[])) :
    ChargedSegment tick (.prior s resident) (.capturing b) out (n+1+k) := by
  obtain ⟨i,hi,he⟩ := hs
  have h : admission (execute PublicNonmonicLinearOutput.tick i s).1 resident = some a := by rw [he]; exact ha
  obtain ⟨j,hj,hj'⟩ := enter s resident a i h
  rw [he] at hj'
  refine ⟨j+k,by omega,?_⟩
  rw [execute_add,hj']
  change (let r := execute tick k (.capturing a); (r.1,out++r.2)) = _
  rw [captureLift,hb]
  simp

private def wrapConstant (s : PublicConstantOutputTape.State) (b : PublicNonmonicPowerIngress.Banks) :
    PublicNonmonicLinearOutput.State := .before (.before (.input (.base s) b))

private theorem liftHigher (s : PublicConstantOutputTape.State) (b : PublicNonmonicPowerIngress.Banks)
    (g : PublicConstantOutputTape.Port) (n : Nat) (h : g.mode = .pass .higher)
    (hr : execute PublicConstantOutputTape.tick n s = (.sending g,[])) :
    execute PublicNonmonicLinearOutput.tick n (wrapConstant s b) = (parkedHigher g b,[]) := by
  have hA : PublicMonicLinearOutputTape.admission (execute PublicConstantOutputTape.tick n s).1 = none := by
    simp [hr,PublicMonicLinearOutputTape.admission,h]
  have h₁ := PublicMonicLinearOutputTape.unchanged s n hA
  rw [hr] at h₁
  have hB : PublicNonmonicPowerIngress.admitPrior (execute PublicMonicLinearOutputTape.tick n (.base s)).1 b = none := by
    rw [h₁]
    rfl
  have h₂ := PublicNonmonicPowerIngress.unopened (.base s) b n hB
  rw [h₁] at h₂
  have hC : PublicNonmonicNormalizedLower.admission (execute PublicNonmonicPowerIngress.tick n (.input (.base s) b)).1 = none := by
    rw [h₂]
    rfl
  have h₃ := PublicNonmonicNormalizedLower.unopened (.input (.base s) b) n hC
  rw [h₂] at h₃
  have hD : PublicNonmonicLinearOutput.admission
      (execute PublicNonmonicNormalizedLower.tick n (.before (.input (.base s) b))).1 = none := by
    rw [h₃]
    rfl
  have h₄ := PublicNonmonicLinearOutput.unopened (.before (.input (.base s) b)) n hD
  rw [h₃] at h₄
  exact h₄

private theorem padValue (bs : List Bool) : represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem prefixDelimiter (pre : List (List Bool)) (h : pre ≠ []) :
    ∃ lo, framedWords pre = lo++[.sep] := by
  rcases List.eq_nil_or_concat pre with h₀ | ⟨ps,w,hw⟩
  · exact False.elim (h h₀)
  · rw [List.concat_eq_append] at hw
    refine ⟨framedWords ps++(w++[false]).map PackedCell.data,?_⟩
    simp [hw,framedWords,packet,List.append_assoc]

section Reference

variable {p : Nat} [Fact p.Prime]

def budget (p : Nat) (pre : List (List Bool)) (b : List Bool) : Nat :=
  PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) (pre++[b])+3+
    cost (framedWords pre).length (b.length+1)

private theorem higherBranch (pre : List (List Bool)) (b : List Bool) (hn : 2 ≤ pre.length)
    (hw : ∀ w ∈ pre++[b], w.length = rawWidth p)
    (hval : ∀ w ∈ pre++[b], represented id w < p) (hb : represented id b ≠ 0) :
    execute PublicFirstBranchTape.tick
      (PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) (pre++[b]))
      (PublicFirstBranchTape.fromRaw p (pre++[b]).flatten) =
      (.probing ⟨.ready .higher,⟨(pre++[b]).flatten.reverse,[]⟩,⟨[],framedWords (pre++[b])⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate pre.length true⟩⟩,[]) := by
  let ps := canonicalBits (rawWidth p+1) p
  have hp : ps.length = rawWidth p+1 := canonicalBits_length _ _
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hf : p < 2^(rawWidth p+1) := by
    rw [Nat.pow_succ]
    have h : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
    have := Nat.two_pow_pos (rawWidth p)
    omega
  have hv : ∀ w ∈ pre++[b], represented id (w++[false]) < represented id ps := by
    intro w h
    rw [padValue,show represented id ps = p from readCanonicalBits _ _ hf]
    exact hval w h
  have hc : (PublicPackedRangeGate.rowShape .empty
      ((pre++[b]).map fun w => w++[false])).accepts = true := by
    rw [PublicPackedRangeGate.shape_accepts_iff,List.map_append,List.map_singleton,
      List.getLastD_concat,padValue]
    exact Or.inr ⟨by rw [List.length_append,List.length_map,List.length_singleton]; omega,hb⟩
  have ht : PublicFirstBranchTape.tagOf (pre++[b]) = .higher := by
    cases pre with
    | nil => simp at hn
    | cons c pre =>
      cases pre with
      | nil => simp at hn
      | cons d pre =>
        cases pre <;> rfl
  have h := PublicFirstBranchTape.raw_branch (rawWidth p) (pre++[b]) ps hm hp hw hv hc
  rw [ht,hp,List.length_append,List.length_singleton,Nat.add_sub_cancel] at h
  exact h

/-- For any accepted higher-degree raw input, capture the actual final
coefficient in a reusable occupied LSB word of the original padded
width. All original packed/ruler/raw/degree/output heads and the old
unopened arithmetic workspace are preserved. -/
theorem raw_capture (pre : List (List Bool)) (b : List Bool) (hn : 2 ≤ pre.length)
    (hw : ∀ w ∈ pre++[b], w.length = rawWidth p)
    (hval : ∀ w ∈ pre++[b], represented id w < p) (hb : represented id b ≠ 0) :
    ChargedSegment tick (fromRaw p (pre++[b]).flatten)
      (.capturing ⟨.ready,⟨(pre++[b]).flatten.reverse,[]⟩,⟨[],framedWords (pre++[b])⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate pre.length true⟩,⟨[],[]⟩,
        ⟨[],b++[false]⟩,PublicNonmonicPowerIngress.blank⟩) [] (budget p pre b) := by
  let src := (pre++[b]).flatten
  let g : PublicFirstBranchTape.Probe :=
    ⟨.ready .higher,⟨src.reverse,[]⟩,⟨[],framedWords (pre++[b])⟩,
      ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate pre.length true⟩⟩
  let o := PublicFirstBranchTape.fromRaw p src
  let r := ({PublicConstantOutputTape.launchPort g .higher ⟨[],[]⟩ with mode := .pass .higher} :
      PublicConstantOutputTape.Port)
  let prior := wrapConstant (.input o ⟨[],[]⟩) PublicNonmonicPowerIngress.blank
  let a : Work := ⟨.seekEnd,g.raw,g.packed,g.ruler,g.degree,⟨[],[]⟩,⟨[],[]⟩,PublicNonmonicPowerIngress.blank⟩
  obtain ⟨j,_,hj,hr⟩ := PublicConstantOutputTape.launchThrough o ⟨[],[]⟩ g .higher _ 1 r rfl
    (higherBranch pre b hn hw hval hb) (PublicConstantOutputTape.passPort g).2
  have H := liftHigher (.input o ⟨[],[]⟩) PublicNonmonicPowerIngress.blank r j rfl hr
  have K : ChargedSegment PublicNonmonicLinearOutput.tick prior
      (parkedHigher r PublicNonmonicPowerIngress.blank) []
      (PublicFirstBranchTape.budget (rawWidth p) (rawWidth p+1) (pre++[b])+2) := ⟨j,hj,H⟩
  obtain ⟨lo,hlo⟩ := prefixDelimiter pre (by intro h; simp [h] at hn)
  have hc : framedWords (pre++[b]) = framedWords pre++packet (b++[false]) := by
    simp [framedWords]
  have ha := capture_exact a lo (b++[false]) (by simp)
  have hh : (b++[false]).length = b.length+1 := by simp
  dsimp only at ha
  rw [← hlo,← hc,hh] at ha
  exact throughCapture prior _ a _ ⟨[],[]⟩ _ _ [] K rfl ha

def words (pre : List (ZMod p)) (b : ZMod p) : List (List Bool) :=
  pre.map rawWord++[rawWord b]

/-- At the higher boundary the paid LSB result is already the mounted
arithmetic word for the genuine leading coefficient, not just its
integer value. No inverse, normalized input, or higher solver is run. -/
theorem raw_canonical (pre : List (ZMod p)) (b : ZMod p) (hn : 2 ≤ pre.length) (hb : b ≠ 0) :
    ChargedSegment tick (fromRaw p (words pre b).flatten)
      (.capturing ⟨.ready,⟨(words pre b).flatten.reverse,[]⟩,⟨[],framedWords (words pre b)⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate pre.length true⟩,⟨[],[]⟩,
        ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) b.val⟩,
        PublicNonmonicPowerIngress.blank⟩) [] (budget p (pre.map rawWord) (rawWord b)) := by
  have hf (x : ZMod p) : represented id (rawWord x) = x.val :=
    readCanonicalBits _ _ ((ZMod.val_lt x).trans_le (Nat.le_pow_clog (by decide) p))
  have hx : ∀ w ∈ words pre b, ∃ x : ZMod p, w = rawWord x := by
    intro w h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x,_,hx⟩ := List.mem_map.mp h
      exact ⟨x,hx.symm⟩
    · exact ⟨b,List.mem_singleton.mp h⟩
  have hw : ∀ w ∈ words pre b, w.length = rawWidth p := by
    intro w h
    obtain ⟨x,rfl⟩ := hx w h
    exact canonicalBits_length _ _
  have hv : ∀ w ∈ words pre b, represented id w < p := by
    intro w h
    obtain ⟨x,rfl⟩ := hx w h
    rw [hf]
    exact ZMod.val_lt x
  have hval : represented id (rawWord b) ≠ 0 := by
    rw [hf]
    intro h
    rw [ZMod.val_eq_zero] at h
    exact hb h
  have h := raw_capture (pre.map rawWord) (rawWord b) (by simpa only [List.length_map] using hn)
    hw hv hval
  rw [List.length_map,PublicNonmonicPowerIngress.padded_word b] at h
  exact h

end Reference

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingCapture
