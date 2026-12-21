import FactorizationAlgebra.PublicUnaryDegreeTape

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicFirstBranchTape

open PublicPackedRangeGate (rowShape seenScan seenScan_correct)
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive Tag where
  | zero | constant | linear | higher
  deriving DecidableEq

inductive Mode where
  | begin | peekSecond | restoreDegree (tag : Tag) | scanConstant (nz : Bool)
  | constantEnd (nz : Bool) | restorePacked (tag : Tag) | ready (tag : Tag) | bad

structure Probe where
  mode : Mode
  raw : WordHead
  packed : PackedHead
  ruler : WordHead
  degree : WordHead

/-- Only one degree marker is moved. The next cell distinguishes linear
from higher; even this probe and the return move are both charged.
For degree zero the one existing packed record is read and restored. -/
def probeTick (s : Probe) : Probe × List Bool :=
  match s.mode with
  | .ready _ | .bad => (s,[])
  | .begin =>
    match s.degree.rest with
    | [] => ({s with mode := .scanConstant false},[])
    | true::tail => (⟨.peekSecond,s.raw,s.packed,s.ruler,s.degree.advance true tail⟩,[])
    | false::_ => ({s with mode := .bad},[])
  | .peekSecond =>
    match s.degree.rest with
    | [] => ({s with mode := .restoreDegree .linear},[])
    | true::_ => ({s with mode := .restoreDegree .higher},[])
    | false::_ => ({s with mode := .bad},[])
  | .restoreDegree tag =>
    match s.degree.past with
    | true::pre => (⟨.ready tag,s.raw,s.packed,s.ruler,⟨pre,true::s.degree.rest⟩⟩,[])
    | _ => ({s with mode := .bad},[])
  | .scanConstant nz =>
    match s.packed.rest with
    | .data b::tail => (⟨.scanConstant (nz || b),s.raw,⟨.data b::s.packed.past,tail⟩,s.ruler,s.degree⟩,[])
    | .sep::tail => (⟨.constantEnd nz,s.raw,⟨.sep::s.packed.past,tail⟩,s.ruler,s.degree⟩,[])
    | [] => ({s with mode := .bad},[])
  | .constantEnd nz =>
    match s.packed.rest with
    | [] => ({s with mode := .restorePacked (if nz then .constant else .zero)},[])
    | _::_ => ({s with mode := .bad},[])
  | .restorePacked tag =>
    match s.packed.past with
    | [] => ({s with mode := .ready tag},[])
    | c::cs => ({s with packed := ⟨cs,c::s.packed.rest⟩},[])

private theorem constantScan (bs : List Bool) (z : Bool) (raw ruler degree : WordHead) (pre : List PackedCell) :
    execute probeTick (bs.length+1) ⟨.scanConstant z,raw,⟨pre,packet bs⟩,ruler,degree⟩ =
      (⟨.constantEnd (seenScan bs z),raw,⟨(packet bs).reverse++pre,[]⟩,ruler,degree⟩,[]) := by
  induction bs generalizing z pre with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    change execute probeTick (bs.length+1)
      ⟨.scanConstant (z || b),raw,⟨.data b::pre,packet bs⟩,ruler,degree⟩ = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc,seenScan]

private theorem rewindPacked (s : Probe) (tag : Tag) (ps rs : List PackedCell) :
    execute probeTick (ps.length+1) {s with mode := .restorePacked tag, packed := ⟨ps,rs⟩} =
      ({s with mode := .ready tag, packed := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [probeTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem constantRun (bs : List Bool) (raw ruler : WordHead) :
    execute probeTick (2*bs.length+5) ⟨.begin,raw,⟨[],packet bs⟩,ruler,⟨[],[]⟩⟩ =
      (⟨.ready (if represented id bs = 0 then .zero else .constant),
        raw,⟨[],packet bs⟩,ruler,⟨[],[]⟩⟩,[]) := by
  have hp : (packet bs).length = bs.length+1 := by simp [packet]
  have h := constantScan bs false raw ruler ⟨[],[]⟩ []
  rw [show 2*bs.length+5 = ((bs.length+1)+(((packet bs).length+1)+1))+1 by omega,execute.eq_2]
  change execute probeTick ((bs.length+1)+(((packet bs).length+1)+1))
    ⟨.scanConstant false,raw,⟨[],packet bs⟩,ruler,⟨[],[]⟩⟩ = _
  rw [execute_add,h]
  simp only [List.append_nil,List.nil_append]
  rw [execute.eq_2]
  simp only [probeTick,List.nil_append]
  let tag : Tag := if seenScan bs false then .constant else .zero
  let s : Probe := ⟨.restorePacked tag,raw,⟨(packet bs).reverse,[]⟩,ruler,⟨[],[]⟩⟩
  have hr := rewindPacked s tag (packet bs).reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hr
  have ht : tag = (if represented id bs = 0 then .zero else .constant) := by
    have hh := seenScan_correct bs false
    simp only [true_and] at hh
    by_cases hz : represented id bs = 0
    · simp [tag,hz,hh.mpr hz]
    · have htrue : seenScan bs false = true := Bool.eq_true_of_ne_false (fun he => hz (hh.mp he))
      simp [tag,hz,htrue]
  rw [← ht]
  exact hr

private theorem padValue (bs : List Bool) : represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

/-- Word-list descriptions are only proof-side specifications. The
machine above does not access a word count or represented integer. -/
def tagOf : List (List Bool) → Tag
  | [] => .zero
  | [w] => if represented id w = 0 then .zero else .constant
  | [_,_] => .linear
  | _::_::_::_ => .higher

def probeSteps : List (List Bool) → Nat
  | [w] => 2*(w.length+1)+5
  | _ => 3

theorem accepted_lane_probe (ws : List (List Bool)) (hne : ws ≠ [])
    (raw ruler : WordHead) :
    execute probeTick (probeSteps ws)
      ⟨.begin,raw,⟨[],framedWords ws⟩,ruler,⟨[],List.replicate (ws.length-1) true⟩⟩ =
      (⟨.ready (tagOf ws),raw,⟨[],framedWords ws⟩,ruler,⟨[],List.replicate (ws.length-1) true⟩⟩,[]) := by
  cases ws with
  | nil => contradiction
  | cons a tail =>
    cases tail with
    | nil =>
      have h := constantRun (a++[false]) raw ruler
      rw [padValue] at h
      simpa only [List.length_append,List.length_singleton,List.length_cons,List.length_nil,
        probeSteps,tagOf,framedWords,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Nat.sub_self,List.replicate_zero] using h
    | cons b bs =>
      cases bs with
      | nil => rfl
      | cons c cs => rfl

/-- The preceding degree controller is kept unchanged; the ready-mode
admission is one transition on the same four heads. -/
inductive State where
  | loading (s : PublicUnaryDegreeTape.State)
  | probing (s : Probe)

def admit (s : PublicUnaryDegreeTape.State) : Option Probe :=
  match s with
  | .counting c =>
    match c.mode with
    | .ready => some ⟨.begin,c.raw,c.packed,c.ruler,c.degree⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .loading s =>
    match admit s with
    | some a => (.probing a,[])
    | none =>
      let (r,out) := PublicUnaryDegreeTape.tick s
      (.loading r,out)
  | .probing s =>
    let (r,out) := probeTick s
    (.probing r,out)

private theorem admitIdle (s : PublicUnaryDegreeTape.State) (a : Probe) (h : admit s = some a)
    (k : Nat) : execute PublicUnaryDegreeTape.tick k s = (s,[]) := by
  have he : PublicUnaryDegreeTape.tick s = (s,[]) := by
    cases s with
    | preparing => cases h
    | counting c =>
      unfold admit at h
      cases hg : c.mode <;> simp [hg] at h
      simp only [PublicUnaryDegreeTape.tick,PublicUnaryDegreeTape.countTick,hg]
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem switchBy (s : PublicUnaryDegreeTape.State) (a : Probe) (k : Nat)
    (h : admit (execute PublicUnaryDegreeTape.tick k s).1 = some a) :
    ∃ j, 1 ≤ j ∧ j ≤ k+1 ∧ execute tick j (.loading s) =
      (.probing a,(execute PublicUnaryDegreeTape.tick k s).2) := by
  induction k generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by omega,by simp [execute,tick,h]⟩
  | succ k ih =>
    cases e : admit s with
    | some b =>
      rw [admitIdle s b e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,hj',he⟩ := ih (PublicUnaryDegreeTape.tick s).1 h
      exact ⟨j+1,by omega,by omega,by simp only [execute.eq_2,tick,e,he]⟩

private theorem probeLift (s : Probe) (k : Nat) :
    execute tick k (.probing s) =
      let r := execute probeTick k s
      (.probing r.1,r.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,tick,ih]

private theorem probeIdle (s : Probe) (tag : Tag) (h : s.mode = .ready tag) (k : Nat) :
    execute tick k (.probing s) = (.probing s,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,tick,probeTick,h,ih,List.nil_append]

def fromRaw (p : Nat) (src : List Bool) : State :=
  .loading (PublicUnaryDegreeTape.fromRaw p src)

def budget (m n : Nat) (ws : List (List Bool)) : Nat :=
  PublicUnaryDegreeTape.budget m n (framedWords ws).length ws.length + 1 + probeSteps ws

/-- Execute all earlier actual raw input phases, one additional charged
mode transition, and only the physically necessary branch probes. -/
theorem raw_branch (m : Nat) (ws : List (List Bool)) (ps : List Bool)
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ w ∈ ws, w.length = m)
    (hval : ∀ w ∈ ws, represented id (w++[false]) < represented id ps)
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true) :
    execute tick (budget m ps.length ws) (.loading (PublicUnaryDegreeTape.input ws.flatten ps)) =
      (.probing ⟨.ready (tagOf ws),⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩,
        ⟨[],List.replicate (ws.length-1) true⟩⟩,[]) := by
  let k := PublicUnaryDegreeTape.budget m ps.length (framedWords ws).length ws.length
  let n := probeSteps ws
  let s := PublicUnaryDegreeTape.input ws.flatten ps
  let a : Probe := ⟨.begin,⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩,
    ⟨[],List.replicate (ws.length-1) true⟩⟩
  let g : Probe := {a with mode := .ready (tagOf ws)}
  have hu := PublicUnaryDegreeTape.raw_degree m ws ps hm hp hw hval hc
  have hs : admit (execute PublicUnaryDegreeTape.tick k s).1 = some a := by
    change admit (execute PublicUnaryDegreeTape.tick
      (PublicUnaryDegreeTape.budget m ps.length (framedWords ws).length ws.length)
      (PublicUnaryDegreeTape.input ws.flatten ps)).1 = _
    rw [hu]
    rfl
  obtain ⟨j,_,hj,hjrun⟩ := switchBy s a k hs
  have hEmit : (execute PublicUnaryDegreeTape.tick k s).2 = [] := congrArg Prod.snd hu
  rw [hEmit] at hjrun
  have hne : ws ≠ [] := by intro e; subst ws; contradiction
  have hg : execute probeTick n a = (g,[]) := accepted_lane_probe ws hne _ _
  change execute tick (k+1+n) (.loading s) = (.probing g,[])
  have hab : k+1+n = (j+n)+((k+1+n)-(j+n)) := by omega
  rw [hab,execute_add,execute_add,hjrun]
  simp only [List.nil_append,probeLift,hg,probeIdle g (tagOf ws) rfl]

section Reference

variable {p : Nat} [Fact p.Prime]

/-- The order of the actual public zero test and monic degree branches. -/
noncomputable def referenceTag (f : (ZMod p)[X]) : Tag :=
  if f = 0 then .zero
  else if f.natDegree = 0 then .constant
  else if f.natDegree = 1 then .linear else .higher

private theorem ofDense_one (c : ZMod p) : ofDense [c] = C c := by
  ext i
  change ([c] : List (ZMod p))[i]?.getD 0 = (C c).coeff i
  cases i <;> simp [coeff_C]

private theorem parsedSingleton (w : List Bool) (hw : w.length = rawWidth p)
    (hv : represented id w < p) {d : Nat} {f : (ZMod p)[X]}
    (hr : readPadded (framedWords [w]) = some (d,f)) :
    f = C (represented id w : ZMod p) := by
  let c : ZMod p := represented id w
  have hc : c.val = represented id w := ZMod.val_natCast_of_lt hv
  have hfit : c.val < 2 ^ rawWidth p := by
    rw [hc]
    exact hv.trans_le (Nat.le_pow_clog (by decide) p)
  have he : w = rawWord c := by
    apply sameBits
    · exact hw.trans (canonicalBits_length _ _).symm
    · rw [rawWord,readCanonicalBits _ _ hfit,hc]
  have hp : framedWords [w] = paddedCoefficients [c] := by rw [he]; rfl
  rw [hp] at hr
  have h := readPadded_padded [c] (Or.inl rfl)
  exact (congrArg Prod.snd (Option.some.inj (hr.symm.trans h))).trans (ofDense_one c)

/-- For a successfully reference-parsed physical frame, the finite
probe tag is exactly the original public branch. -/
theorem parsed_agrees (ws : List (List Bool)) (hne : ws ≠ [])
    (hw : ∀ w ∈ ws, w.length = rawWidth p) (hval : ∀ w ∈ ws, represented id w < p)
    {d : Nat} {f : (ZMod p)[X]} (hr : readPadded (framedWords ws) = some (d,f)) :
    tagOf ws = referenceTag f := by
  cases ws with
  | nil => contradiction
  | cons w tail =>
    have ⟨hd,hf⟩ := PublicUnaryDegreeTape.reference_degree (w::tail) hw hr
    cases tail with
    | nil =>
      have hl := hw w List.mem_cons_self
      have hv := hval w List.mem_cons_self
      have h := parsedSingleton w hl hv hr
      by_cases hn : represented id w = 0
      · simp [tagOf,referenceTag,h,hn]
      · have hz : ((represented id w : Nat) : ZMod p) ≠ 0 := by
          intro he
          have hh := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hv,ZMod.val_zero] at hh
          exact hn hh
        have hfn : f ≠ 0 := by rw [h]; exact C_ne_zero.mpr hz
        have h0 : f.natDegree = 0 := by rw [h,natDegree_C]
        simp [tagOf,referenceTag,hn,hfn,h0]
    | cons b bs =>
      have he : f.natDegree = bs.length+1 := by rw [hf,hd]; simp
      have hz : f ≠ 0 := fun hh => by simp [hh] at he
      cases bs with
      | nil => simp [tagOf,referenceTag,hz,he]
      | cons c cs => simp [tagOf,referenceTag,hz,he]

/-- The actual raw-to-branch trace preserves the reference-parsed
polynomial's branch on its original degree. No algebraic dispatch has
been executed on tape by this result. -/
theorem raw_branch_reference (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = rawWidth p)
    (hval : ∀ w ∈ ws, represented id w < p)
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true)
    {d : Nat} {f : (ZMod p)[X]} (hr : readPadded (framedWords ws) = some (d,f)) :
    execute tick (budget (rawWidth p) (rawWidth p+1) ws) (fromRaw p ws.flatten) =
      (.probing ⟨.ready (referenceTag f),⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,
        ⟨[],canonicalBits (rawWidth p+1) p⟩,⟨[],List.replicate d true⟩⟩,[]) := by
  let ps := canonicalBits (rawWidth p+1) p
  have hp : ps.length = rawWidth p+1 := canonicalBits_length _ _
  have hm : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hfit : p < 2^(rawWidth p+1) := by
    rw [Nat.pow_succ]
    have hb : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide : 1 < 2) p
    have := Nat.two_pow_pos (rawWidth p)
    omega
  have hv : ∀ w ∈ ws, represented id (w++[false]) < represented id ps := by
    intro w h
    change represented id (w++[false]) < represented id (canonicalBits (rawWidth p+1) p)
    rw [padValue, readCanonicalBits _ _ hfit]
    exact hval w h
  have hne : ws ≠ [] := by intro he; subst ws; contradiction
  have h := raw_branch (rawWidth p) ws ps hm hp hw hv hc
  obtain ⟨hd,_⟩ := PublicUnaryDegreeTape.reference_degree ws hw hr
  rw [hp,parsed_agrees ws hne hw hval hr,← hd] at h
  exact h

/-- Only logical output/reference contracts: the same tags are exactly
the public early exits and the normalized higher-degree continuation. -/
theorem public_route {Context : Type*}
    (splitter : NativeBerlekampCaller.BalancedSplitPort p Context)
    (C₀ : Nat) (hC : 1 ≤ C₀) (prep : PublicDispatcher.LargePreparation p Context splitter C₀)
    (f : (ZMod p)[X]) :
    match referenceTag f with
    | .zero => PublicDispatcher.factor splitter C₀ hC prep f = none
    | .constant => PublicDispatcher.factor splitter C₀ hC prep f =
        some ⟨f.leadingCoeff,∅,fun _ => 0⟩
    | .linear =>
        let q := f * C f.leadingCoeff⁻¹
        PublicDispatcher.factor splitter C₀ hC prep f =
          some ⟨f.leadingCoeff,{q},fun g => if q = g then 1 else 0⟩
    | .higher => 2 ≤ (f * C f.leadingCoeff⁻¹).natDegree ∧
        PublicDispatcher.small C₀ p (f * C f.leadingCoeff⁻¹).natDegree =
          PublicDispatcher.small C₀ p f.natDegree := by
  by_cases hz : f = 0
  · simp only [referenceTag,hz,ite_true]
    exact (PublicDispatcher.factor_correct splitter C₀ hC prep 0).1.mpr rfl
  · simp only [referenceTag,hz,ite_false]
    by_cases h0 : f.natDegree = 0
    · simp only [h0,ite_true]
      have he := eq_C_of_natDegree_eq_zero h0
      have hc : f.coeff 0 ≠ 0 := by intro h; exact hz (by rw [he,h,map_zero])
      rw [he,leadingCoeff_C]
      exact PublicDispatcher.factor_constant splitter C₀ hC prep _ hc
    · simp only [h0,ite_false]
      by_cases h1 : f.natDegree = 1
      · simp only [h1,ite_true]
        exact PublicDispatcher.factor_linear splitter C₀ hC prep f h1
      · simp only [h1,ite_false]
        rw [PublicDispatcher.degree_monic_mul_leading_inv hz]
        exact ⟨by omega,rfl⟩

end Reference

end PrimeFieldTapeLedger.ReducedAddTape.PublicFirstBranchTape
