import FactorizationAlgebra.PublicNonmonicPowerIngress
import PrimeFieldFactorization.ConductorLiveAccumulation

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicNormalizedLower

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress (Kept)
open ResultReissue (exponentFold powerBudget)
open ConductorLiveAccumulation (Product Layout productTick productCost)

inductive LoadMode where | copying | backSep | back | ready | malformed

structure Load where
  mode : LoadMode
  packed : PackedHead
  loan : WordHead

/-- The spare tape is the already occupied retired LSB exponent from
the inverse, not a new accumulator or a host-mounted coefficient.
Only the lower record is opened. -/
def loadTick (s : Load) : Load × List Bool :=
  let bad := ({s with mode := .malformed},[])
  match s.mode with
  | .ready | .malformed => (s,[])
  | .copying =>
    match s.packed.rest,s.loan.rest with
    | .data b::ts,_::rs => (⟨.copying,⟨.data b::s.packed.past,ts⟩,s.loan.advance b rs⟩,[])
    | .sep::tail,[] => (⟨.backSep,⟨.sep::s.packed.past,tail⟩,s.loan⟩,[])
    | _,_ => bad
  | .backSep =>
    match s.packed.past with
    | .sep::ps => (⟨.back,⟨ps,.sep::s.packed.rest⟩,s.loan⟩,[])
    | _ => bad
  | .back =>
    match s.packed.past,s.loan.past with
    | .data b::ps,c::cs => (⟨.back,⟨ps,.data b::s.packed.rest⟩,⟨cs,c::s.loan.rest⟩⟩,[])
    | [],[] => ({s with mode := .ready},[])
    | _,_ => bad

def loadCost (n : Nat) := (n+1)+1+(n+1)

private theorem loadForwards (bs ls : List Bool) (ps rs : List PackedCell) (lp : List Bool)
    (h : bs.length = ls.length) :
    execute loadTick (bs.length+1) ⟨.copying,⟨ps,packet bs++rs⟩,⟨lp,ls⟩⟩ =
      (⟨.backSep,⟨(packet bs).reverse++ps,rs⟩,⟨bs.reverse++lp,[]⟩⟩,[]) := by
  induction bs generalizing ls ps lp with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l ls => simp at h
  | cons b bs ih =>
    cases ls with
    | nil => simp at h
    | cons l ls =>
      have he : bs.length = ls.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      change (let e := execute loadTick (bs.length+1) ⟨.copying,⟨.data b::ps,packet bs++rs⟩,⟨b::lp,ls⟩⟩; (e.1,[]++e.2)) = _
      rw [ih _ _ _ he]
      simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem loadBackwards (bs : List Bool) (rs : List PackedCell) (ls : List Bool) :
    execute loadTick (bs.length+1)
      ⟨.back,⟨bs.map PackedCell.data,rs⟩,⟨bs,ls⟩⟩ =
      (⟨.ready,⟨[],bs.reverse.map PackedCell.data++rs⟩,⟨[],bs.reverse++ls⟩⟩,[]) := by
  induction bs generalizing rs ls with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute loadTick (bs.length+1) ⟨.back,⟨bs.map PackedCell.data,.data b::rs⟩,⟨bs,b::ls⟩⟩; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

/-- Every load and restore transition is charged. The untouched suffix
may include the second coefficient and any further physical records. -/
theorem load_exact (bs ls : List Bool) (tail : List PackedCell) (h : bs.length = ls.length) :
    execute loadTick (loadCost bs.length) ⟨.copying,⟨[],packet bs++tail⟩,⟨[],ls⟩⟩ =
      (⟨.ready,⟨[],packet bs++tail⟩,⟨[],bs⟩⟩,[]) := by
  have ha := loadForwards bs ls [] tail [] h
  have hb : (packet bs).reverse = .sep::bs.reverse.map PackedCell.data := by
    simp [packet,List.reverse_append,List.map_reverse]
  simp only [List.append_nil,hb] at ha
  unfold loadCost
  rw [execute_add,execute_add,ha]
  change (let e := execute loadTick (bs.length+1) ⟨.back,⟨bs.reverse.map PackedCell.data,.sep::tail⟩,⟨bs.reverse,[]⟩⟩; (e.1,[]++e.2)) = _
  have hr := loadBackwards bs.reverse (.sep::tail) []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hr
  rw [hr]
  simp [packet,List.append_assoc]

structure Carried where
  kept : Kept
  leading : WordHead
  spentExponent : WordHead

structure Hold where
  carried : Carried
  packed : PackedHead

structure Transfer where
  load : Load
  inverse : CycleFrame
  carried : Carried

inductive State where
  | before (s : PublicNonmonicPowerIngress.State)
  | loading (s : Transfer)
  | multiplying (s : Product) (hold : Hold)

def admission : PublicNonmonicPowerIngress.State → Option Transfer
  | .powering fixed (.done r b e) =>
    some ⟨⟨.copying,fixed.packed,fixed.scratch⟩,r,⟨fixed.kept,b,e⟩⟩
  | _ => none

def tick : State → State × List Bool
  | .before s =>
    match admission s with
    | some a => (.loading a,[])
    | none =>
      let r := PublicNonmonicPowerIngress.tick s
      (.before r.1,r.2)
  | .loading s =>
    match s.load.mode with
    | .ready => (.multiplying (Product.start s.inverse s.load.loan) ⟨s.carried,s.load.packed⟩,[])
    | _ => (.loading {s with load := (loadTick s.load).1},[])
  | .multiplying s h =>
    let r := productTick s
    (.multiplying r.1 h,r.2)

def fromRaw (p : Nat) (src : List Bool) : State :=
  .before (PublicNonmonicPowerIngress.fromRaw p src)

private theorem prior_idle (s : PublicNonmonicPowerIngress.State) {a : Transfer}
    (h : admission s = some a) (n : Nat) :
    execute PublicNonmonicPowerIngress.tick n s = (s,[]) := by
  have he : PublicNonmonicPowerIngress.tick s = (s,[]) := by
    cases s with
    | input => cases h
    | mounting => cases h
    | powering fixed q =>
      cases q <;> simp [admission] at h
      rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enter (s : PublicNonmonicPowerIngress.State) (a : Transfer)
    (n : Nat) (h : admission (execute PublicNonmonicPowerIngress.tick n s).1 = some a) :
    ∃ j ≤ n+1, execute tick j (.before s) =
      (.loading a,(execute PublicNonmonicPowerIngress.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admission s with
    | some b =>
      rw [prior_idle s e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,he⟩ := ih (PublicNonmonicPowerIngress.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,he]⟩

theorem unopened (s : PublicNonmonicPowerIngress.State) (n : Nat)
    (h : admission (execute PublicNonmonicPowerIngress.tick n s).1 = none) :
    execute tick n (.before s) =
      (let r := execute PublicNonmonicPowerIngress.tick n s; (.before r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admission s with
    | some a =>
      rw [prior_idle s e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

private theorem loadIdle (s : Load) (h : s.mode = .ready) (n : Nat) :
    execute loadTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,loadTick,h,ih,List.nil_append]

private theorem startProduct (s : Transfer) (z : Load) (n : Nat)
    (h : execute loadTick n s.load = (z,[])) (hz : z.mode = .ready) :
    ∃ j ≤ n+1,
      execute tick j (.loading s) = (.multiplying (Product.start s.inverse z.loan) ⟨s.carried,z.packed⟩,[]) := by
  induction n generalizing s with
  | zero =>
    have e : s.load = z := by simpa [execute] using h
    exact ⟨1,by omega,by simp [execute,tick,e,hz]⟩
  | succ n ih =>
    by_cases e : s.load.mode = .ready
    · have he : s.load = z := by simpa only [loadIdle _ e,Prod.mk.injEq,and_true] using h
      exact ⟨1,by omega,by simp [execute,tick,he,hz]⟩
    · have he : tick (.loading s) = (.loading {s with load := (loadTick s.load).1},[]) := by
        cases hh : s.load.mode <;> simp [tick,hh] at e ⊢
      have hx : (loadTick s.load).2 = [] := by cases hh : s.load.mode <;>
        simp only [loadTick,hh] <;> split <;> rfl
      rw [execute.eq_2] at h
      change (let b := execute loadTick n (loadTick s.load).1; (b.1,(loadTick s.load).2++b.2)) = _ at h
      rw [hx] at h
      simp only [List.nil_append,Prod.eta] at h
      obtain ⟨j,hj,J⟩ := ih {s with load := (loadTick s.load).1} h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,he,J,List.nil_append]⟩

theorem productLift (s : Product) (h : Hold) (n : Nat) :
    execute tick n (.multiplying s h) = (let r := execute productTick n s; (.multiplying r.1 h,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

/-- Glue an actual landed inverse to the paid overwrite, reclaim, and
existing same-bank product. The consumed old trace is retained. -/
theorem continueProduct (s : PublicNonmonicPowerIngress.State) (t : Nat)
    (a : Transfer) (out : List Bool)
    (old : (execute PublicNonmonicPowerIngress.tick t s).2 = out)
    (had : admission (execute PublicNonmonicPowerIngress.tick t s).1 = some a)
    (z : Load) (l : Nat) (he : execute loadTick l a.load = (z,[])) (hz : z.mode = .ready)
    (r : Product) (k : Nat)
    (hp : ChargedSegment productTick (Product.start a.inverse z.loan) r [] k) :
    ChargedSegment tick (.before s) (.multiplying r ⟨a.carried,z.packed⟩) out (t+1+(l+1)+k) := by
  obtain ⟨i,hi,hi'⟩ := enter s a t had
  rw [old] at hi'
  obtain ⟨j,hj,hj'⟩ := startProduct a z l he hz
  obtain ⟨v,hv,hv'⟩ := hp
  refine ⟨i+j+v,by omega,?_⟩
  rw [execute_add,execute_add,hi']
  change (let f := execute tick j (.loading a); let u := execute tick v f.1; (u.1,(out++f.2)++u.2)) = _
  rw [hj']
  change (let u := execute tick v (.multiplying (Product.start a.inverse z.loan) ⟨a.carried,z.packed⟩); (u.1,(out++[])++u.2)) = _
  rw [productLift,hv']
  simp

theorem liveWord (l : Layout) (n p a : Nat) (past : List Bool) :
    (selectRoles (l.frame n p a past).roles (l.frame n p a past).tapes).t0.rest =
      canonicalBits n a := by
  simp [Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]

private theorem modBits (n a x p : Nat) :
    (encode n a x p).map Digit.p = canonicalBits n p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    change low p::(encode n (a/2) (x/2) (p/2)).map Digit.p =
      low p::canonicalBits n (p/2)
    rw [ih]

/-- Every arithmetic phase uses the originally mounted modulus bits and
returns to its original mount; the frame spec never encodes them at runtime. -/
theorem liveModulus (l : Layout) (n p a : Nat) (past : List Bool) :
    (l.frame n p a past).modulus = ⟨past,canonicalBits n p⟩ := by
  simp [Layout.frame,cycleFrameAt,modBits]

section Field

variable {p : Nat} [Fact p.Prime]

def budget (c b : ZMod p) (e : List Bool) : Nat :=
  let n := PublicNonmonicPowerIngress.mountedWidth p
  PublicNonmonicPowerIngress.rawBudget c b+powerBudget n e+1+(loadCost n+1)+productCost n

def rawKept (c b : ZMod p) : Kept :=
  ⟨⟨(PublicMonicLinearOutputTape.rawPair c b).reverse,[]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩

def rawPacked (c b : ZMod p) : PackedHead :=
  ⟨[],packet (rawWord c++[false])++packet (rawWord b++[false])⟩

/-- The prior actual leading word and spent exponent lane are parked,
not synthesized or read from a recomputed answer. -/
def rawHold (c b : ZMod p) (e : List Bool) : Hold :=
  ⟨⟨rawKept c b,⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) b.val⟩,
      ⟨e.reverse,[]⟩⟩,rawPacked c b⟩

private theorem pFits (p : Nat) : p < 2^PublicNonmonicPowerIngress.mountedWidth p := by
  unfold PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem decodedInverse (b : ZMod p) (hb : b ≠ 0) (e : List Bool)
    (he : exponentFold e 0 = p-2) :
    let u := ResultReissue.valueFold p b.val e 1
    u < p ∧ (u : ZMod p) = b⁻¹ := by
  have hp := (Fact.out : p.Prime).one_lt
  have ha : b.val^0%p = 1 := by rw [pow_zero,Nat.mod_eq_of_lt hp]
  have hu : ResultReissue.valueFold p b.val e 1 = b.val^(p-2)%p := by
    conv_lhs => rw [← ha]
    rw [ResultReissue.valueFold_pow,he]
  rw [hu]
  exact ⟨Nat.mod_lt _ (by omega),by
    rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val,PublicNonmonicPowerIngress.fermat_inverse b hb]⟩

/-- Run actual raw coefficient ingress, inverse, source-bit overwrite and
one closed multiplier on the same live bank. The result frame carries
the correct canonical normalized lower coefficient in t0, preserves
the exact original modulus, and parks the original leading coefficient
for a future formatter. The previous output lane remains blank. -/
theorem raw_normalized (c b : ZMod p) (hb : b ≠ 0) (h₁ : b ≠ 1) :
    ∃ (e : List Bool) (l : Layout) (out : List Bool),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      ChargedSegment tick (fromRaw p (PublicMonicLinearOutputTape.rawPair c b))
        (.multiplying (.done (l.frame (PublicNonmonicPowerIngress.mountedWidth p) p (c*b⁻¹).val [])
          ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val⟩) (rawHold c b e))
        out (budget c b e) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let src := PublicMonicLinearOutputTape.rawPair c b
  let s := PublicNonmonicPowerIngress.fromRaw p src
  obtain ⟨e,j,hLength,hExp,hj,hjRun⟩ := PublicNonmonicPowerIngress.raw_ready c b hb h₁
  let f : PublicNonmonicPowerIngress.Preserved := ⟨rawKept c b,rawPacked c b,⟨[],e.reverse⟩⟩
  let v := ResultReissue.valueFold p b.val e 1
  obtain ⟨hv,hInv⟩ := decodedInverse b hb e hExp
  have hp := pFits p
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨rQ,rX,pa,py,po,seen,out,rXlt,k,hk,E⟩ :=
    ResultReissue.mounted_power .abc n 1 0 p b.val [] [] [] [] [] [] [] e
      hp hp1 (by omega) (ZMod.val_lt b)
  let r : Layout := ⟨rQ,rX,pa,py,po,seen⟩
  let bHead : WordHead := ⟨[],canonicalBits n b.val⟩
  let eHead : WordHead := ⟨e.reverse,[]⟩
  have hOld : execute PublicNonmonicPowerIngress.tick (j+k) s =
      (.powering f (.done (r.frame n p v []) bHead eHead),out) := by
    rw [execute_add,hjRun]
    change (let z := execute PublicNonmonicPowerIngress.tick k (.powering f (.scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) bHead ⟨[],e⟩));
      (z.1,[]++z.2)) = _
    rw [PublicNonmonicPowerIngress.powerLift,E]
    simp [bHead,eHead,r,Layout.frame,v]
  let a : Transfer := ⟨⟨.copying,f.packed,f.scratch⟩,r.frame n p v [],⟨f.kept,bHead,eHead⟩⟩
  let lo := rawWord c++[false]
  let bs := canonicalBits n c.val
  let z : Load := ⟨.ready,rawPacked c b,⟨[],bs⟩⟩
  have hlen : lo.length = n := by simp [lo,n,PublicNonmonicPowerIngress.mountedWidth,rawWord,canonicalBits_length]
  have hlo : lo = bs := PublicNonmonicPowerIngress.padded_word c
  have hload : execute loadTick (loadCost n) a.load = (z,[]) := by
    have H := load_exact lo e.reverse (packet (rawWord b++[false])) (by simpa only [List.length_reverse,hlen] using hLength.symm)
    rw [hlen] at H
    simpa only [z,a,f,rawPacked,lo,← hlo] using H
  obtain ⟨l,_,_,hProd⟩ := ConductorLiveAccumulation.product_reuses r n p v c.val [] ⟨[],bs⟩
    hp hv (ZMod.val_lt c) rfl
  have valEq : (v*c.val)%p = (c*b⁻¹).val := by
    have H := ZMod.val_natCast_of_lt (Nat.mod_lt (v*c.val) (by omega : 0 < p))
    have L : (((v*c.val)%p : Nat) : ZMod p) = c*b⁻¹ := by
      rw [ZMod.natCast_mod,Nat.cast_mul,hInv,ZMod.natCast_zmod_val,mul_comm]
    rw [L] at H
    exact H.symm
  rw [valEq] at hProd
  have hA : admission (execute PublicNonmonicPowerIngress.tick (j+k) s).1 = some a := by
    rw [hOld]
    rfl
  have hOut : (execute PublicNonmonicPowerIngress.tick (j+k) s).2 = out := congrArg Prod.snd hOld
  have H := continueProduct s (j+k) a out hOut hA z (loadCost n) hload rfl _ _ hProd
  obtain ⟨i,hi,hRun⟩ := H
  refine ⟨e,l,out,hExp,hLength,i,?_,hRun⟩
  change i ≤ PublicNonmonicPowerIngress.rawBudget c b+powerBudget n e+1+(loadCost n+1)+productCost n
  omega

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicNormalizedLower
