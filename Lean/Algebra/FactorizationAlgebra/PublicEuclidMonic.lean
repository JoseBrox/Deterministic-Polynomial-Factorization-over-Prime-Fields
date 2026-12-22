import FactorizationAlgebra.PublicEuclidChain

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidMonic

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicNonmonicLinearOutput (Rest parked restore same_frame)
open PublicRemainderSecond (Workspace blank)
open ConductorLiveAccumulation (Layout)
open ResultReissue (PowerState powerTick exponentFold powerBudget)
set_option maxHeartbeats 1500000

private theorem next {S : Type} {step : S → S × List Bool} {s z t : S} {out : List Bool}
    (T : step s=(z,[])) (n : Nat) (E : execute step n z=(t,out)) :
    execute step (n+1) s=(t,out) := by simp only [execute.eq_2,T,E,List.nil_append]

private theorem reaches {S T V : Type} (src : S → S × List Bool) (dst : T → T × List Bool)
    (test : S → Option V) (before : S → T) (after : V → T)
    (go : ∀ s, test s=none → dst (before s)=(before (src s).1,(src s).2))
    (stop : ∀ s v, test s=some v → dst (before s)=(after v,[]))
    (idle : ∀ s v, test s=some v → src s=(s,[]))
    (s z : S) (v : V) (out : List Bool) (n : Nat)
    (H : ChargedSegment src s z out n) (Q : test z=some v) :
    ChargedSegment dst (before s) (after v) out (n+1) := by
  obtain ⟨j,hj,H⟩ := H
  have E : ∃ k≤j+1, execute dst k (before s)=(after v,out) := by
    induction j generalizing s out with
    | zero =>
      simp only [execute.eq_1,Prod.mk.injEq] at H
      rcases H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,next (stop _ v Q) 0 rfl⟩
    | succ j ih =>
      cases K : test s with
      | none =>
        have Wfst := congrArg Prod.fst H
        change (execute src j (src s).1).1=z at Wfst
        have W : execute src j (src s).1=(z,(execute src j (src s).1).2) := Prod.ext Wfst rfl
        obtain ⟨k,hk,D⟩ := ih (src s).1 _ (by omega) W
        refine ⟨k+1,by omega,?_⟩
        have Y := congrArg Prod.snd H
        simp only [execute.eq_2,go s K,D]
        exact congrArg (fun o => (after v,o)) Y
      | some w =>
        have W : ∀ k, execute src k s=(s,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => simp only [execute.eq_2,idle s w K,ih,List.nil_append]
        rw [W] at H
        rcases Prod.mk.inj H with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,next (stop s v Q) 0 rfl⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩

namespace Prep

inductive Mode where | rewindExp | seed (first : Bool) | back | ready | malformed

structure Rail where
  mode : Mode
  a : WordHead
  y : WordHead
  guide : List Cell
  exp : WordHead

private def mark : Cell := .done ⟨⟨false,false,false⟩,false,false⟩

def tick (s : Rail) : Rail × List Bool :=
  let bad := ({s with mode := .malformed},[])
  match s.mode with
  | .rewindExp =>
    match s.exp.past with
    | b::bs => ({s with exp := ⟨bs,b::s.exp.rest⟩},[])
    | [] => ({s with mode := .seed true},[])
  | .seed first =>
    match s.a.rest,s.y.rest with
    | _::as,_::ys =>
      ({s with mode := .seed false, a := ⟨first::s.a.past,as⟩,y := ⟨false::s.y.past,ys⟩, guide := mark::s.guide},[])
    | [],[] => ({s with mode := .back},[])
    | _,_ => bad
  | .back =>
    match s.guide,s.a.past,s.y.past with
    | .done _::g,a::as,y::ys =>
      ({s with a := ⟨as,a::s.a.rest⟩,y := ⟨ys,y::s.y.rest⟩,guide := g},[])
    | [.start],_,_ => ({s with mode := .ready},[])
    | _,_,_ => bad
  | .ready | .malformed => (s,[])

private theorem rewind (xs ys : List Bool) (a y : WordHead) (g : List Cell) :
    execute tick (xs.length+1) ⟨.rewindExp,a,y,g,⟨xs,ys⟩⟩ =
      (⟨.seed true,a,y,g,⟨[],xs.reverse++ys⟩⟩,[]) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons]
    exact next (step := tick) rfl _ (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (x::ys))

def seedBits (first : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => first::seedBits false n

private theorem forward (xs ys pa py : List Bool) (h : xs.length=ys.length)
    (first : Bool) (g : List Cell) (e : WordHead) :
    execute tick (xs.length+1) ⟨.seed first,⟨pa,xs⟩,⟨py,ys⟩,g,e⟩ =
      (⟨.back,⟨(seedBits first xs.length).reverse++pa,[]⟩,
        ⟨(seedBits false xs.length).reverse++py,[]⟩,List.replicate xs.length mark++g,e⟩,[]) := by
  induction xs generalizing ys first pa py g with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      rw [List.length_cons]
      apply next (step := tick) rfl
      simpa only [seedBits,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.replicate_succ',List.length_cons] using ih ys (first::pa) (false::py) he false (mark::g)

private theorem backward (xs ys pa py ra ry : List Bool) (h : xs.length=ys.length) (e : WordHead) :
    execute tick (xs.length+1)
      ⟨.back,⟨xs++pa,ra⟩,⟨ys++py,ry⟩,List.replicate xs.length mark++[.start],e⟩ =
      (⟨.ready,⟨pa,xs.reverse++ra⟩,⟨py,ys.reverse++ry⟩,[.start],e⟩,[]) := by
  induction xs generalizing ys ra ry with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      rw [List.length_cons]
      apply next (step := tick) rfl
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_eq] using ih ys (x::ra) (y::ry) he

private theorem seed_length (b : Bool) (n : Nat) : (seedBits b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [seedBits,ih]

private theorem seed_value (b : Bool) (n : Nat) :
    represented id (seedBits b n) = if n=0 then 0 else bitN b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [seedBits,represented,ih,bitN]

private theorem seed_canonical (b : Bool) (n : Nat) (hn : 0<n) :
    seedBits b n=canonicalBits n (bitN b) := by
  apply sameBits
  · rw [seed_length,canonicalBits_length]
  · have fit : bitN b < 2^n := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.pow_succ]
        have H := Nat.two_pow_pos n
        cases b
        · simp [bitN]
        · simp [bitN]; omega
    rw [seed_value,ite_eq_right (Nat.ne_of_gt hn),readCanonicalBits _ _ fit]

def cost (w k : Nat) := (k+1)+(w+1)+(w+1)

/-- Rewind literal retired exponent; overwrite precisely the two real
live slots with 1 and 0, using the existing guide to align the return.
The untouched earlier tape histories need not be empty. -/
theorem exact (a y e pa py : List Bool) (w : Nat) (ha : a.length=w) (hy : y.length=w)
    (wpos : 0<w) :
    execute tick (cost w e.length) ⟨.rewindExp,⟨pa,a⟩,⟨py,y⟩,[.start],⟨e.reverse,[]⟩⟩ =
      (⟨.ready,⟨pa,canonicalBits w 1⟩,⟨py,canonicalBits w 0⟩,[.start],⟨[],e⟩⟩,[]) := by
  have W := rewind e.reverse [] ⟨pa,a⟩ ⟨py,y⟩ [.start]
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at W
  have F := forward a y pa py (ha.trans hy.symm) true [.start] ⟨[],e⟩
  rw [ha] at F
  have B := backward (seedBits true w).reverse (seedBits false w).reverse pa py [] []
    (by simp only [List.length_reverse,seed_length]) ⟨[],e⟩
  simp only [List.length_reverse,seed_length,List.reverse_reverse,List.append_nil] at B
  have c1 : seedBits true w=canonicalBits w 1 := seed_canonical true w wpos
  have c0 : seedBits false w=canonicalBits w 0 := seed_canonical false w wpos
  unfold cost
  rw [execute_add]
  simp only [execute_add tick (e.length+1) (w+1),W,List.nil_append,F,B]
  rw [c1,c0]

theorem silent (s : Rail) : (tick s).2=[] := by
  unfold tick
  repeat first | split | rfl

end Prep

namespace Copy

inductive Mode where | write (first : Bool) | back | ready | malformed

structure Rail (α : Type) where
  mode : Mode
  sourcePast : List α
  sourceRest : List α
  destPast : List α
  destRest : List α

def tick {α : Type} (emit : Bool → α → α) (s : Rail α) : Rail α × List Bool :=
  let bad := ({s with mode := .malformed},[])
  match s.mode with
  | .write first =>
    match s.sourceRest,s.destRest with
    | c::cs,[] => (⟨.write false,c::s.sourcePast,cs,emit first c::s.destPast,[]⟩,[])
    | [],[] => ({s with mode := .back},[])
    | _,_ => bad
  | .back =>
    match s.sourcePast,s.destPast with
    | c::cs,d::ds => (⟨.back,cs,c::s.sourceRest,ds,d::s.destRest⟩,[])
    | _,[] => ({s with mode := .ready},[])
    | [],_::_ => bad
  | .ready | .malformed => (s,[])

def image {α : Type} (emit : Bool → α → α) (first : Bool) : List α → List α
  | [] => []
  | c::cs => emit first c::image emit false cs

private theorem image_length {α : Type} (emit : Bool → α → α) (first : Bool) (cs : List α) :
    (image emit first cs).length=cs.length := by
  induction cs generalizing first with
  | nil => rfl
  | cons c cs ih => simp [image,ih]

private theorem forward {α : Type} (emit : Bool → α → α) (cs ps ds : List α) (first : Bool) :
    execute (tick emit) (cs.length+1) ⟨.write first,ps,cs,ds,[]⟩ =
      (⟨.back,cs.reverse++ps,[],(image emit first cs).reverse++ds,[]⟩,[]) := by
  induction cs generalizing ps ds first with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons]
    apply next (step := tick emit) rfl
    simpa only [image,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (c::ps) (emit first c::ds) false

private theorem backward {α : Type} (emit : Bool → α → α) (cs ds ps rs ts : List α)
    (len : cs.length=ds.length) :
    execute (tick emit) (cs.length+1) ⟨.back,cs++ps,rs,ds,ts⟩ =
      (⟨.ready,ps,cs.reverse++rs,[],ds.reverse++ts⟩,[]) := by
  induction cs generalizing ds rs ts with
  | nil =>
    cases ds with
    | nil => simp only [List.nil_append,List.reverse_nil]; cases ps <;> rfl
    | cons d ds => simp at len
  | cons c cs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have he : cs.length=ds.length := by simpa using len
      rw [List.length_cons]
      apply next (step := tick emit) rfl
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_eq] using ih ds (c::rs) (d::ts) he

def cost (w : Nat) := (w+1)+(w+1)

/-- This rewind stops at the original blank destination origin; the
source's true earlier history is preserved, even when nonempty. -/
theorem exact {α : Type} (emit : Bool → α → α) (cs ps : List α) :
    execute (tick emit) (cost cs.length) ⟨.write true,ps,cs,[],[]⟩ =
      (⟨.ready,ps,cs,[],image emit true cs⟩,[]) := by
  have B := backward emit cs.reverse (image emit true cs).reverse ps [] []
    (by simp only [List.length_reverse,image_length])
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have F := forward emit cs ps [] true
  simp only [List.append_nil] at F
  unfold cost
  rw [execute_add]
  simp only [F,B,List.nil_append]

theorem silent {α : Type} (emit : Bool → α → α) (s : Rail α) : (tick emit s).2=[] := by
  unfold tick
  repeat first | split | rfl

end Copy

def sameBit (_ : Bool) (b : Bool) := b

def unitBit (first : Bool) : PackedCell → PackedCell
  | .data _ => .data first
  | .sep => .sep

private theorem copyBits (first : Bool) (bs : List Bool) :
    Copy.image sameBit first bs=bs := by
  induction bs generalizing first with
  | nil => rfl
  | cons b bs ih => simp [Copy.image,sameBit,ih]

private theorem unitBits (first : Bool) (bs : List Bool) :
    Copy.image unitBit first (packet bs)=packet (Prep.seedBits first bs.length) := by
  induction bs generalizing first with
  | nil => rfl
  | cons b bs ih =>
    change PackedCell.data first::Copy.image unitBit false (packet bs)=
      PackedCell.data first::packet (Prep.seedBits false bs.length)
    rw [ih]

/-- Parked tape roles at the terminal boundary. The live multiplier,
the source divisor, and the spent exponent are not duplicated here. -/
structure Context where
  oldMaster : WordHead
  rawPacked : PackedHead
  normalizedInput : PackedHead
  fixedRaw : WordHead
  degree : WordHead
  oldLead : WordHead
  remainder : PackedHead
  scratchDivisor : PackedHead

def hold (r : Row) (x : PackedHead) (w : Workspace) : Context :=
  ⟨r.master,r.input,r.output,r.fixed.raw,r.fixed.degree,r.fixed.leading,x,w.divisor⟩

def Context.fixed (h : Context) (e : WordHead) : Fixed :=
  ⟨h.fixedRaw,h.degree,h.oldLead,e⟩

structure FrameHold where
  roles : TapeRoles
  append : WordHead
  modulus : WordHead
  multiplier : WordHead
  right : List Cell

def parkFrame (r : CycleFrame) : FrameHold :=
  ⟨r.roles,(selectRoles r.roles r.tapes).t2,r.modulus,r.multiplier,r.here⟩

def restoreFrame (r : FrameHold) (a y : WordHead) (guide : List Cell) : CycleFrame :=
  ⟨r.roles,issuePhysical r.roles ⟨a,y,r.append⟩,r.modulus,r.multiplier,guide,r.right⟩

structure Returned where
  row : Row
  g : PackedHead
  x : PackedHead
  b : WordHead
  workspace : Workspace

inductive State where
  | prior (s : PublicEuclidChain.State)
  | unit (r : Row) (g : PackedHead) (b : WordHead) (spare : PackedHead) (c : WordHead)
      (s : Copy.Rail PackedCell)
  | prepare (s : Prep.Rail) (f : FrameHold) (h : Context) (g out : PackedHead) (b c : WordHead)
  | powering (s : PowerState) (h : Context) (g out : PackedHead) (c : WordHead)
  | issue (s : Copy.Rail Bool) (rest : Rest) (guide : List Cell) (h : Context)
      (g out : PackedHead) (b e : WordHead)
  | scale (s : PublicHigherNormalizeRows.State) (h : Context) (b : WordHead)
  | ready (s : Returned)
  | unsupported (s : PublicEuclidChain.Stop)

def admit : PublicEuclidChain.Stop → State
  | .unit r g x b w => .unit r g b w.divisor w.coefficient ⟨.write true,x.past,x.rest,w.target.past,w.target.rest⟩
  | .divisor r g x b w =>
    let t := selectRoles r.frame.roles r.frame.tapes
    .prepare ⟨.rewindExp,t.t0,t.t1,r.frame.left,r.fixed.spentExponent⟩
      (parkFrame r.frame) (hold r x w) g w.target b w.coefficient
  | s => .unsupported s

def issueNext (r : CycleFrame) (h : Context) (g out : PackedHead) (b e c : WordHead) : State :=
  let src := (selectRoles r.roles r.tapes).t0
  .issue ⟨.write true,src.past,src.rest,c.past,c.rest⟩ (parked r) r.left h g out b e

def scaleNext (s : Copy.Rail Bool) (rest : Rest) (guide : List Cell)
    (h : Context) (g out : PackedHead) (b e : WordHead) : State :=
  let frame := restore rest ⟨s.sourcePast,s.sourceRest⟩ guide
  .scale (.next ⟨frame,⟨s.destPast,s.destRest⟩,g,out,h.fixed e⟩) h b

def result (s : Row) (h : Context) (b : WordHead) : Returned :=
  ⟨⟨s.frame,h.oldMaster,h.rawPacked,h.normalizedInput,s.fixed⟩,s.input,h.remainder,b,
    ⟨s.output,h.scratchDivisor,s.master⟩⟩

def tick : State → State × List Bool
  | .prior (.done s) => (admit s,[])
  | .prior s => let v := PublicEuclidChain.tick s; (.prior v.1,v.2)
  | .unit r g b k c s =>
    match s.mode with
    | .ready => (.ready ⟨r,g,⟨s.sourcePast,s.sourceRest⟩,b,⟨⟨s.destPast,s.destRest⟩,k,c⟩⟩,[])
    | _ => (.unit r g b k c (Copy.tick unitBit s).1,[])
  | .prepare s f h g out b c =>
    match s.mode with
    | .ready => (.powering (.scan (restoreFrame f s.a s.y s.guide) b s.exp) h g out c,[])
    | _ => (.prepare (Prep.tick s).1 f h g out b c,[])
  | .powering (.done r b e) h g out c => (issueNext r h g out b e c,[])
  | .powering s h g out c => let v := powerTick s; (.powering v.1 h g out c,v.2)
  | .issue s rest guide h g out b e =>
    match s.mode with
    | .ready => (scaleNext s rest guide h g out b e,[])
    | _ => (.issue (Copy.tick sameBit s).1 rest guide h g out b e,[])
  | .scale (.ready s) h b => (.ready (result s h b),[])
  | .scale s h b => let v := PublicHigherNormalizeRows.tick s; (.scale v.1 h b,v.2)
  | s@(.ready _) | s@(.unsupported _) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) := State.prior (PublicEuclidChain.fromRaw p bs)

theorem ready_execute (s : Returned) (k : Nat) :
    execute tick k (.ready s)=(.ready s,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => exact next (step := tick) rfl k ih

private def chainDone : PublicEuclidChain.State → Option PublicEuclidChain.Stop
  | .done z => some z
  | _ => none

theorem throughChain {s : PublicEuclidChain.State} {z : PublicEuclidChain.Stop} {out : List Bool}
    {n : Nat} (C : ChargedSegment PublicEuclidChain.tick s (.done z) out n) :
    ChargedSegment tick (.prior s) (admit z) out (n+1) := by
  apply reaches PublicEuclidChain.tick tick chainDone State.prior admit _ _ _ _ _ _ _ _ C rfl
  · intro s j
    cases s <;> first | rfl | simp [chainDone] at j
  · intro s v j
    cases s <;> simp only [chainDone,reduceCtorEq,Option.some.injEq] at j
    subst v
    rfl
  · intro s v j
    cases s <;> first | rfl | simp [chainDone] at j

private def copyReady {α : Type} (s : Copy.Rail α) : Option (Copy.Rail α) :=
  match s.mode with | .ready => some s | _ => none

private theorem throughUnit (r : Row) (g : PackedHead) (b : WordHead) (k : PackedHead) (c : WordHead)
    (s z : Copy.Rail PackedCell) (n : Nat) (A : execute (Copy.tick unitBit) n s=(z,[]))
    (h : copyReady z=some z) :
    ChargedSegment tick (.unit r g b k c s)
      (.ready ⟨r,g,⟨z.sourcePast,z.sourceRest⟩,b,⟨⟨z.destPast,z.destRest⟩,k,c⟩⟩) [] (n+1) := by
  apply reaches (Copy.tick unitBit) tick copyReady (State.unit r g b k c)
    (fun z => .ready ⟨r,g,⟨z.sourcePast,z.sourceRest⟩,b,⟨⟨z.destPast,z.destRest⟩,k,c⟩⟩)
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,A⟩ h
  · intro s j
    cases hs : s.mode <;> simp [tick,copyReady,hs,Copy.silent] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [copyReady,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]
  · intro s v j
    cases hs : s.mode <;> simp [Copy.tick,copyReady,hs] at j ⊢

private def prepReady (s : Prep.Rail) : Option Prep.Rail :=
  match s.mode with | .ready => some s | _ => none

private theorem throughPrep (s z : Prep.Rail) (f : FrameHold) (h : Context) (g out : PackedHead)
    (b c : WordHead) (n : Nat) (A : execute Prep.tick n s=(z,[])) (Q : prepReady z=some z) :
    ChargedSegment tick (.prepare s f h g out b c)
      (.powering (.scan (restoreFrame f z.a z.y z.guide) b z.exp) h g out c) [] (n+1) := by
  apply reaches Prep.tick tick prepReady (fun v => .prepare v f h g out b c)
    (fun v => .powering (.scan (restoreFrame f v.a v.y v.guide) b v.exp) h g out c)
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,A⟩ Q
  · intro s j
    cases hs : s.mode <;> simp [tick,prepReady,hs,Prep.silent] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [prepReady,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]
  · intro s v j
    cases hs : s.mode <;> simp [Prep.tick,prepReady,hs] at j ⊢

private def powerDone (h : Context) (g out : PackedHead) (c : WordHead) : PowerState → Option State
  | .done r b e => some (issueNext r h g out b e c)
  | _ => none

private theorem throughPower (s : PowerState) (r : CycleFrame) (h : Context) (g out : PackedHead)
    (b e c : WordHead) (events : List Bool) (n : Nat)
    (A : ChargedSegment powerTick s (.done r b e) events n) :
    ChargedSegment tick (.powering s h g out c) (issueNext r h g out b e c) events (n+1) := by
  apply reaches powerTick tick (powerDone h g out c) (fun v => .powering v h g out c) id
    _ _ _ _ _ _ _ _ A rfl
  · intro s j
    cases s <;> first | rfl | simp [powerDone] at j
  · intro s v j
    cases s <;> simp only [powerDone,reduceCtorEq,Option.some.injEq] at j
    subst v
    rfl
  · intro s v j
    cases s <;> first | rfl | simp [powerDone] at j

private theorem throughIssue (s z : Copy.Rail Bool) (o : Rest) (l : List Cell) (h : Context)
    (g out : PackedHead) (b e : WordHead) (n : Nat)
    (A : execute (Copy.tick sameBit) n s=(z,[])) (Q : copyReady z=some z) :
    ChargedSegment tick (.issue s o l h g out b e) (scaleNext z o l h g out b e) [] (n+1) := by
  apply reaches (Copy.tick sameBit) tick copyReady (fun v => .issue v o l h g out b e)
    (fun v => scaleNext v o l h g out b e) _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,A⟩ Q
  · intro s j
    cases hs : s.mode <;> simp [tick,copyReady,hs,Copy.silent] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [copyReady,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]
  · intro s v j
    cases hs : s.mode <;> simp [Copy.tick,copyReady,hs] at j ⊢

private def scaleDone : PublicHigherNormalizeRows.State → Option Row
  | .ready s => some s
  | _ => none

private theorem throughScale (s : PublicHigherNormalizeRows.State) (z : Row) (h : Context) (b : WordHead)
    (n : Nat) (A : ChargedSegment PublicHigherNormalizeRows.tick s (.ready z) [] n) :
    ChargedSegment tick (.scale s h b) (.ready (result z h b)) [] (n+1) := by
  apply reaches PublicHigherNormalizeRows.tick tick scaleDone (fun v => .scale v h b)
    (fun v => .ready (result v h b)) _ _ _ _ _ _ _ _ A rfl
  · intro s j
    cases s <;> first | rfl | simp [scaleDone] at j
  · intro s v j
    cases s <;> simp only [scaleDone,reduceCtorEq,Option.some.injEq] at j
    subst v
    rfl
  · intro s v j
    cases s <;> first | rfl | simp [scaleDone] at j

private theorem eqX (n a x p : Nat) : canonicalBits n a=(encode n a x p).map Digit.x := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

private theorem eqY (n a x p : Nat) : canonicalBits n x=(encode n a x p).map Digit.y := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

private theorem eqP (n a x i j p : Nat) : (encode n a x p).map Digit.p=(encode n i j p).map Digit.p := by
  induction n generalizing a x i j p with
  | zero => rfl
  | succ n ih => simp only [encode,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _ _ _

private theorem bootFrame (l : Layout) (n p old : Nat) :
    restoreFrame (parkFrame (l.frame n p old [])) ⟨l.accPast,canonicalBits n 1⟩
      ⟨l.companionPast,canonicalBits n 0⟩ [.start] =
    ({l with companion := 0} : Layout).frame n p 1 [] := by
  simp only [restoreFrame,parkFrame,Layout.frame,cycleFrameAt,select_issue,← eqX,← eqY,eqP n old l.companion 1 0 p]

private theorem frame_prepare (l : Layout) (n p old : Nat) (e : List Bool) (h : 0<n) :
    let r := l.frame n p old []
    let t := selectRoles r.roles r.tapes
    execute Prep.tick (Prep.cost n e.length) ⟨.rewindExp,t.t0,t.t1,r.left,⟨e.reverse,[]⟩⟩ =
      (⟨.ready,⟨l.accPast,canonicalBits n 1⟩,⟨l.companionPast,canonicalBits n 0⟩,[.start],⟨[],e⟩⟩,[]) := by
  simp only [Layout.frame,cycleFrameAt,select_issue,← eqX,← eqY]
  exact Prep.exact _ _ _ _ _ _ (canonicalBits_length _ _) (canonicalBits_length _ _) h

private theorem issueFrame (l : Layout) (n p inv : Nat) (h : Context) (g out : PackedHead) (b e : WordHead) :
    ChargedSegment tick (issueNext (l.frame n p inv []) h g out b e ⟨[],[]⟩)
      (.scale (.next ⟨l.frame n p inv [],⟨[],canonicalBits n inv⟩,g,out,h.fixed e⟩) h b) []
      (Copy.cost n+1) := by
  let r := l.frame n p inv []
  let src := (selectRoles r.roles r.tapes).t0
  have K : src.rest=canonicalBits n inv := PublicNonmonicNormalizedLower.liveWord l n p inv []
  have A := Copy.exact sameBit src.rest src.past
  simp only [copyBits] at A
  have P := throughIssue _ _ (parked r) r.left h g out b e _ A rfl
  have J : restore (parked r) src r.left = r := same_frame r
  have PJ : (⟨src.past,src.rest⟩ : WordHead)=src := by cases src; rfl
  change ChargedSegment tick (.issue ⟨.write true,src.past,src.rest,[],[]⟩ (parked r) r.left h g out b e) _ _ _
  change ChargedSegment tick (.issue ⟨.write true,src.past,src.rest,[],[]⟩ (parked r) r.left h g out b e)
    (.scale (.next ⟨r,⟨[],canonicalBits n inv⟩,g,out,h.fixed e⟩) h b) [] (Copy.cost n+1)
  change ChargedSegment tick (.issue ⟨.write true,src.past,src.rest,[],[]⟩ (parked r) r.left h g out b e)
    (.scale (.next ⟨restore (parked r) ⟨src.past,src.rest⟩ r.left,⟨[],src.rest⟩,g,out,h.fixed e⟩) h b)
    [] (Copy.cost src.rest.length+1) at P
  rw [PJ,J,K,canonicalBits_length] at P
  rw [K]
  exact P

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicEuclidChain.mountedWidth p

private theorem widthFits (p : Nat) : p<2^mountedWidth p := by
  unfold mountedWidth PublicEuclidChain.mountedWidth PublicEuclidRotation.mountedWidth
    PublicRemainderSecond.mountedWidth PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p≤2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem widthPos (p : Nat) : 0<mountedWidth p := by
  unfold mountedWidth PublicEuclidChain.mountedWidth PublicEuclidRotation.mountedWidth
    PublicRemainderSecond.mountedWidth PublicNonmonicPowerIngress.mountedWidth
  omega

/-- Linked to the actual retired exponent head and the same public
modulus. A width-only claim does not authenticate a power input. -/
def Spent (p : Nat) (f : Fixed) : Prop :=
  ∃ e : List Bool, f.spentExponent=⟨e.reverse,[]⟩ ∧ e.length=mountedWidth p ∧ exponentFold e 0=p-2

/-- Actual prior raw normalization certifies the exponent, not merely
its shape. The Euclid receipt retains this exact Fixed index. -/
theorem raw_spent (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0) :
    ∃ (e : List Bool) (l : Layout) (last : Nat) (master : WordHead) (events : List Bool),
      Spent p (PublicHigherNormalizeRows.fixedRaw pre b e) ∧
      ChargedSegment PublicHigherNormalizeRows.tick
        (PublicHigherNormalizeRows.fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.ready ⟨l.frame (mountedWidth p) p last [],master,
          ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩,
          ⟨[],PublicHigherNormalizeRows.packetResult pre b⟩,PublicHigherNormalizeRows.fixedRaw pre b e⟩)
        events (PublicHigherNormalizeRows.rowBudget pre b e) := by
  obtain ⟨e,l,last,master,events,P,L,_,A⟩ := PublicHigherNormalizeRows.raw_normalized pre b h hb
  exact ⟨e,l,last,master,events,⟨e,rfl,L,P⟩,A⟩

private theorem paddedPackets (xs : List (ZMod p)) :
    PublicHigherNormalizeRows.packets (mountedWidth p) (xs.map ZMod.val)=paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change packet (canonicalBits (mountedWidth p) a.val) ++
      PublicHigherNormalizeRows.packets (mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord a++[false])++paddedCoefficients xs
    rw [ih,PublicNonmonicPowerIngress.padded_word]
    rfl

private theorem scaledWords (xs : List (ZMod p)) (b : ZMod p) :
    PublicHigherNormalizeRows.normalized (mountedWidth p) p b.val (xs.map ZMod.val) =
      paddedCoefficients (xs.map (· * b)) := by
  have V (a : ZMod p) : (a.val*b.val)%p=(a*b).val := by
    have H := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val*b.val) (Fact.out : p.Prime).pos)
    have E : (((a.val*b.val)%p : Nat) : ZMod p)=a*b := by
      rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [E] at H
    exact H.symm
  unfold PublicHigherNormalizeRows.normalized
  rw [← paddedPackets]
  simp [List.map_map,Function.comp_def,V]

private theorem padLength (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  rw [← paddedPackets,PublicHigherNormalizeRows.packets_length,List.length_map]

private theorem scaleRows (l : Layout) (old : Nat) (f : Fixed) (xs : List (ZMod p)) (b : ZMod p) :
    let n := mountedWidth p
    let x : PackedHead := ⟨[],paddedCoefficients xs⟩
    let y : PackedHead := ⟨[],paddedCoefficients (xs.map (· * b))⟩
    let m : WordHead := ⟨[],canonicalBits n b.val⟩
    ∃ (l' : Layout) (a' : Nat),
      ChargedSegment PublicHigherNormalizeRows.tick (.next ⟨l.frame n p old [],m,x,⟨[],[]⟩,f⟩)
        (.ready ⟨l'.frame n p a' [],m,x,y,f⟩) []
        (xs.length*PublicHigherNormalizeRows.rowCost n+((paddedCoefficients xs).length+2)) := by
  dsimp only
  let n := mountedWidth p
  let m : WordHead := ⟨[],canonicalBits n b.val⟩
  have V : ∀ a ∈ xs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  obtain ⟨u,last,M⟩ := PublicHigherNormalizeRows.streamRows l n p old b.val [] m f [] [] [] (xs.map ZMod.val)
    (widthFits p) (ZMod.val_lt b) rfl V
  simp only [List.append_nil,List.length_map] at M
  rw [show n=mountedWidth p from rfl,paddedPackets,scaledWords] at M
  let x := paddedCoefficients xs
  let y := paddedCoefficients (xs.map (· * b))
  have L : x.reverse.length=y.reverse.length := by
    simp only [x,y,List.length_reverse,padLength,List.length_map]
  have F := PublicHigherNormalizeRows.sealRows ⟨u.frame n p last [],m,⟨[],x⟩,⟨[],y⟩,f⟩
    x.reverse y.reverse L
  simp only [List.reverse_reverse] at F
  exact ⟨u,last,by simpa only [List.length_reverse,List.nil_append] using M.join F⟩

private theorem powerValue (b : ZMod p) (hb : b≠0) (e : List Bool) (E : exponentFold e 0=p-2) :
    ResultReissue.valueFold p b.val e 1=(b⁻¹).val := by
  have z : b.val^0%p=1 := by rw [Nat.pow_zero,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  rw [← z,ResultReissue.valueFold_pow,E]
  have h := ZMod.val_natCast_of_lt (Nat.mod_lt (b.val^(p-2)) (Fact.out : p.Prime).pos)
  rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val,PublicNonmonicPowerIngress.fermat_inverse b hb] at h
  exact h.symm

def unitCost (p : Nat) := Copy.cost (mountedWidth p+1)+1

def divisorCost (p rows : Nat) (e : List Bool) :=
  (Prep.cost (mountedWidth p) e.length+1)+(powerBudget (mountedWidth p) e+1)+
    (Copy.cost (mountedWidth p)+1)+(rows*PublicHigherNormalizeRows.rowCost (mountedWidth p)
      +(rows*(mountedWidth p+1)+2)+1)

theorem unit_actual (r : Row) (g : PackedHead) (b : WordHead) (a : ZMod p) :
    ChargedSegment tick (admit (.unit r g ⟨[],paddedCoefficients [a]⟩ b blank))
      (.ready ⟨r,g,⟨[],paddedCoefficients [a]⟩,b,⟨⟨[],paddedCoefficients [(1 : ZMod p)]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩)
      [] (unitCost p) := by
  let n := mountedWidth p
  let cs := packet (canonicalBits n a.val)
  have L : cs.length=n+1 := by simp [cs,packet,canonicalBits_length]
  have F : Copy.image unitBit true cs = paddedCoefficients [(1 : ZMod p)] := by
    rw [← paddedPackets]
    simp only [PublicHigherNormalizeRows.packets,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    change Copy.image unitBit true (packet (canonicalBits n a.val)) =
      packet (canonicalBits n ((1 : ZMod p).val))
    rw [unitBits,canonicalBits_length,Prep.seed_canonical true _ (widthPos p),ZMod.val_one]
    rfl
  have X : paddedCoefficients [a]=cs := by
    rw [← paddedPackets]
    simp only [PublicHigherNormalizeRows.packets,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    rfl
  have C := throughUnit r g b ⟨[],[]⟩ ⟨[],[]⟩ _ _ _ (Copy.exact unitBit cs []) rfl
  rw [X]
  simpa only [unitCost,admit,blank,L,F] using C

/-- True zero path: reread the actual authenticated p−2 word from the
original fixed bank, run existing cyclic modular power on the actual
leading coefficient, then scale every actual divisor row. -/
theorem divisor_actual (l : Layout) (old : Nat) (master : WordHead)
    (orig original : PackedHead) (f : Fixed) (e : List Bool) (X : f.spentExponent=⟨e.reverse,[]⟩)
    (E : exponentFold e 0=p-2) (gs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    let n := mountedWidth p
    let r : Row := ⟨l.frame n p old [],master,orig,original,f⟩
    let g : PackedHead := ⟨[],paddedCoefficients gs⟩
    let t : WordHead := ⟨[],canonicalBits n b.val⟩
    ∃ (L : Layout) (last : Nat) (events : List Bool),
      ChargedSegment tick (admit (.divisor r g ⟨[],[]⟩ t blank))
        (.ready ⟨⟨L.frame n p last [],master,orig,original,f⟩,g,⟨[],[]⟩,t,
          ⟨⟨[],paddedCoefficients (gs.map (· * b⁻¹))⟩,⟨[],[]⟩,⟨[],canonicalBits n (b⁻¹).val⟩⟩⟩)
        events (divisorCost p gs.length e) := by
  dsimp only
  let n := mountedWidth p
  let r : Row := ⟨l.frame n p old [],master,orig,original,f⟩
  let g : PackedHead := ⟨[],paddedCoefficients gs⟩
  let t : WordHead := ⟨[],canonicalBits n b.val⟩
  let z : PackedHead := ⟨[],[]⟩
  let c : WordHead := ⟨[],[]⟩
  let h := hold r z blank
  let F : Layout := {l with companion := 0}
  let exp : WordHead := ⟨e.reverse,[]⟩
  have PrepRun := throughPrep _ _ (parkFrame r.frame) h g z t c _
    (frame_prepare l n p old e (widthPos p)) rfl
  rw [bootFrame] at PrepRun
  have Prep' : ChargedSegment tick (admit (.divisor r g z t blank))
      (.powering (.scan (F.frame n p 1 []) t ⟨[],e⟩) h g z c) [] (Prep.cost n e.length+1) := by
    change ChargedSegment tick (.prepare ⟨.rewindExp,_,_,_,f.spentExponent⟩
      (parkFrame r.frame) h g z t c) _ _ _
    rw [X]
    exact PrepRun
  have hp := Fact.out (p := p.Prime)
  obtain ⟨q,y,pa,py,po,seen,events,_,P⟩ := ResultReissue.mounted_power l.roles n 1 0 p b.val
    l.accPast l.companionPast l.blankPast [] l.multiplierPast [] [] e
    (widthFits p) hp.one_lt hp.pos (ZMod.val_lt b)
  rw [powerValue b hb e E] at P
  simp only [List.append_nil] at P
  let U : Layout := ⟨q,y,pa,py,po,seen⟩
  have P' := throughPower (.scan (F.frame n p 1 []) t ⟨[],e⟩) (U.frame n p (b⁻¹).val [])
    h g z t exp c events _ P
  have C := issueFrame U n p (b⁻¹).val h g z t exp
  have sameFixed : h.fixed exp=f := by cases f; simp_all [h,r,hold,Context.fixed,exp]
  obtain ⟨L,last,A⟩ := scaleRows U (b⁻¹).val (h.fixed exp) gs b⁻¹
  have Z := throughScale _ _ h t _ A
  refine ⟨L,last,events,?_⟩
  have All := ((Prep'.join P').join C).join Z
  rw [show (h.fixed exp) = f from sameFixed] at All
  simpa only [result,h,hold,r,blank,z,List.nil_append,List.append_nil,divisorCost,padLength,n] using All

private theorem scalarPoly (xs : List (ZMod p)) (b : ZMod p) :
    ofDense (xs.map (· * b))=ofDense xs*C b := by
  ext j
  rw [coeff_mul_C]
  change (xs.map (· * b))[j]?.getD 0=xs[j]?.getD 0*b
  rw [List.getElem?_map]
  cases xs[j]? <;> simp

private theorem leading_dense (xs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    (ofDense (xs++[b])).leadingCoeff=b := by
  have C := PublicHigherDerivativeTrim.canonical_kept xs b hb
  change (xs++[b])[(ofDense (xs++[b])).natDegree]?.getD 0=b
  rw [ofDense_degree _ C,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem normalized_dense (xs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    ofDense ((xs++[b]).map (· * b⁻¹))=normalize (ofDense (xs++[b])) := by
  have B := leading_dense xs b hb
  have N : ofDense (xs++[b])≠0 := by
    intro Z
    rw [Z,leadingCoeff_zero] at B
    exact hb B.symm
  rw [scalarPoly,normalize_apply,coe_normUnit_of_ne_zero N,B]

private theorem dense_one : ofDense ([(1 : ZMod p)])=1 := by
  ext i
  change ([(1 : ZMod p)])[i]?.getD 0=(1 : (ZMod p)[X]).coeff i
  rw [Polynomial.coeff_one]
  cases i <;> simp

def Outcome (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (P : (ZMod p)[X]) (s : Returned) : Prop :=
  ∃ cs : List (ZMod p),
    CanonicalDense cs ∧ ofDense cs=P ∧
    s.workspace.target=⟨[],paddedCoefficients cs⟩ ∧
    s.row.master=m ∧ s.row.fixed=f ∧ s.row.input=orig ∧ s.row.output=original

/-- The output is the internal padded monic packet. In particular
the original normalized input is preserved for subsequent exact
division, not overwritten with the gcd. -/
theorem finish {m : WordHead} {f : Fixed} {orig original : PackedHead}
    {s : PublicEuclidChain.Stop} {U : (ZMod p)[X]}
    (P : PublicEuclidChain.Physical m f orig original s U) (E : Spent p f) :
    ∃ (z : Returned) (ev : List Bool) (bound : Nat),
      ChargedSegment tick (admit s) (.ready z) ev bound ∧
      Outcome m f orig original (normalize U) z := by
  cases P with
  | divisor l old gs b positive hb =>
    obtain ⟨e,he,_,power⟩ := E
    obtain ⟨L,last,ev,A⟩ := divisor_actual l old m orig original f e he power (gs++[b]) b hb
    let cs := (gs++[b]).map (· * b⁻¹)
    have can : CanonicalDense cs := by
      change CanonicalDense ((gs++[b]).map (· * b⁻¹))
      rw [List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb]
      exact PublicHigherDerivativeTrim.canonical_kept _ 1 one_ne_zero
    exact ⟨_,ev,_,A,cs,can,normalized_dense gs b hb,rfl,rfl,rfl,rfl,rfl⟩
  | unit l old g b a ha =>
    let r : Row := ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
    have N : normalize (C a : (ZMod p)[X])=1 :=
      normalize_eq_one.mpr ((isUnit_iff_ne_zero.mpr ha).map C)
    exact ⟨_,[],_,unit_actual r ⟨[],g⟩ b a,[(1 : ZMod p)],
      Or.inl rfl,dense_one.trans N.symm,rfl,rfl,rfl,rfl,rfl⟩

/-- Join the verified Euclidean stages with real terminal emission.
The caller supplies the original authentication of the exact parked
exponent, never the chosen representative or inverse. -/
theorem after_chain {d : Nat} {s : PublicEuclidChain.State} {m : WordHead} {f : Fixed}
    {orig original : PackedHead} {H G : (ZMod p)[X]}
    (C : PublicEuclidChain.Receipt d s m f orig original H G) (E : Spent p f) :
    ∃ (z : Returned) (ev : List Bool) (bound : Nat),
      ChargedSegment tick (.prior s) (.ready z) ev bound ∧
      Outcome m f orig original (normalize (EuclideanDomain.gcd H G)) z := by
  obtain ⟨z,ev,bound,A,B⟩ := finish C.physical E
  have P := throughChain (out := []) ⟨C.budget,Nat.le_refl _,C.at_budget⟩
  rw [C.gcd] at B
  exact ⟨z,ev,C.budget+1+bound,by simpa only [List.nil_append] using P.join A,B⟩

theorem Outcome.read {m : WordHead} {f : Fixed}
    {orig original : PackedHead} {P : (ZMod p)[X]} {z : Returned}
    (H : Outcome m f orig original P z) :
    ∃ cs : List (ZMod p), CanonicalDense cs ∧ ofDense cs=P ∧
      readCoeffsAt (mountedWidth p) cs.length z.workspace.target.rest=some (cs,[]) := by
  obtain ⟨cs,can,E,packet,_,_,_,_⟩ := H
  refine ⟨cs,can,E,?_⟩
  rw [packet]
  change readCoeffsAt (rawWidth p+1) cs.length (paddedCoefficients cs)=some (cs,[])
  simpa only [List.append_nil] using readCoeffs_padded cs []

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidMonic
