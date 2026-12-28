import PrimeFieldFactorization.ConductorFixedScalarTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorPowerReclaim
open ConductorScalarSymbolTape (Snap)
open ConductorFixedScalarTape (ReadyPower mounted_power_ready)
open ResultReissue (PowerState powerTick powerBudget exponentFold)

inductive Token where | bit (b : Bool) | close
  deriving DecidableEq
structure Cursor where
  past : List Token
  rest : List Token

namespace Sweep
inductive Source where
  | retire (old : WordHead) (first : Bool)
  | exponent (c : Cursor)
inductive Feed where
  | bit (b : Bool) (next : Source)
  | endField (next : Source)
  | malformed

def feed : Source → Feed
  | s@(.retire old first) =>
    match old.rest with
    | [] => .endField s
    | b::bs => .bit first (.retire (old.advance b bs) false)
  | .exponent c =>
    match c.rest with
    | .bit b::bs => .bit b (.exponent ⟨.bit b::c.past,bs⟩)
    | .close::bs => .endField (.exponent ⟨.close::c.past,bs⟩)
    | [] => .malformed

inductive Mode where | forward | back | ready
  deriving DecidableEq
structure Work where
  mode : Mode
  source : Source
  dest : WordHead
  left : List Cell
  here : List Cell

private def guide : Cell := .done ⟨⟨false,false,false⟩,false,false⟩

/-- One step reads a real source cell, writes the destination and a
ruler marker, or advances a physical rewind. The same scratch anchor
and blank ruler are returned; neither width nor exponent is an oracle. -/
def tick (s : Work) : Work × List Bool :=
  match s.mode with
  | .forward =>
    match s.dest.rest,s.here with
    | [],[] =>
      match feed s.source,s.left with
      | .bit b r,_ => (⟨.forward,r,⟨b::s.dest.past,[]⟩,guide::s.left,[]⟩,[])
      | .endField r,c::cs => (⟨.back,r,s.dest,cs,[c]⟩,[])
      | _,_ => (s,[])
    | _,_ => (s,[])
  | .back =>
    match s.here,s.left,s.dest.past with
    | [.start],_,_ => (⟨.ready,s.source,s.dest,.start::s.left,[]⟩,[])
    | [.done _],c::cs,b::bs => (⟨.back,s.source,⟨bs,b::s.dest.rest⟩,cs,[c]⟩,[])
    | _,_,_ => (s,[])
  | .ready => (s,[])

inductive Reads : Source → List Bool → Source → Prop where
  | nil (s : Source) : Reads s [] s
  | cons {s t u : Source} {b : Bool} {bs : List Bool} :
      feed s=.bit b t → Reads t bs u → Reads s (b::bs) u

private theorem scan {s z : Source} {bs : List Bool} (T : Reads s bs z) (p : List Bool) (l : List Cell) :
    execute tick bs.length ⟨.forward,s,⟨p,[]⟩,l,[]⟩ =
      (⟨.forward,z,⟨bs.reverse++p,[]⟩,List.replicate bs.length guide++l,[]⟩,[]) := by
  induction T generalizing p l with
  | nil => rfl
  | @cons s t u b bs F T ih =>
    have E : tick ⟨.forward,s,⟨p,[]⟩,l,[]⟩=(⟨.forward,t,⟨b::p,[]⟩,guide::l,[]⟩,[]) := by simp [tick,F]
    rw [List.length_cons,execute.eq_2,E]
    change execute tick bs.length ⟨.forward,t,⟨b::p,[]⟩,guide::l,[]⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private def retreat (s : Source) (count : List Bool) (dest : WordHead) : Work :=
  match count with
  | [] => ⟨.back,s,dest,[],[.start]⟩
  | _::bs => ⟨.back,s,dest,List.replicate bs.length guide++[.start],[guide]⟩

private theorem back (s : Source) (bs p r : List Bool) :
    execute tick (bs.length+1) (retreat s bs ⟨bs++p,r⟩) =
      (⟨.ready,s,⟨p,bs.reverse++r⟩,[.start],[]⟩,[]) := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have E : tick (retreat s (b::bs) ⟨(b::bs)++p,r⟩)=(retreat s bs ⟨bs++p,b::r⟩,[]) := by
      cases bs <;> rfl
    rw [List.length_cons,execute.eq_2,E]
    change execute tick (bs.length+1) (retreat s bs ⟨bs++p,b::r⟩) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def cost (n : Nat) := (n+1)+(n+1)

theorem transfer {s m z : Source} {bs : List Bool} (T : Reads s bs m) (F : feed m=.endField z)
    (p : List Bool) :
    execute tick (cost bs.length) ⟨.forward,s,⟨p,[]⟩,[.start],[]⟩ =
      (⟨.ready,z,⟨p,bs⟩,[.start],[]⟩,[]) := by
  have K := scan T p [.start]
  have E : tick ⟨.forward,m,⟨bs.reverse++p,[]⟩,List.replicate bs.length guide++[.start],[]⟩ =
      (retreat z bs.reverse ⟨bs.reverse++p,[]⟩,[]) := by
    cases e : bs.reverse with
    | nil =>
      have H : bs.length=0 := calc
        bs.length = bs.reverse.length := List.length_reverse.symm
        _ = 0 := by simp [e]
      simp [tick,F,retreat,H]
    | cons b ys =>
      have H : bs.length=ys.length+1 := calc
        bs.length = bs.reverse.length := List.length_reverse.symm
        _ = ys.length+1 := by rw [e,List.length_cons]
      simp [tick,F,retreat,H,List.replicate_succ]
  have B := back z bs.reverse p []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  rw [show cost bs.length=bs.length+((bs.length+1)+1) by simp [cost]; omega,execute_add,K]
  change execute tick ((bs.length+1)+1)
    ⟨.forward,m,⟨bs.reverse++p,[]⟩,List.replicate bs.length guide++[.start],[]⟩ = _
  rw [execute.eq_2,E]
  exact B

def identityBits (first : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => first::identityBits false n

private theorem identity_canonical (first : Bool) (n : Nat) :
    identityBits first n = canonicalBits n (bitN first) := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    cases first <;> simp only [identityBits,canonicalBits,bitN,encode,List.map_cons] <;> exact congrArg (List.cons _) (ih false)

private theorem retired_reads (s : List Bool) (p : List Bool) (b : Bool) :
    Reads (.retire ⟨p,s⟩ b) (identityBits b s.length) (.retire ⟨s.reverse++p,[]⟩ (b && s.isEmpty)) := by
  induction s generalizing p b with
  | nil => cases b <;> exact Reads.nil _
  | cons x xs ih =>
    have t : Reads (.retire ⟨x::p,xs⟩ false) (identityBits false xs.length)
        (.retire ⟨(x::xs).reverse++p,[]⟩ false) := by
      simpa only [Bool.false_and,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (x::p) false
    simpa only [identityBits,List.length_cons,List.isEmpty_cons,Bool.and_false] using
      (Reads.cons (s := .retire ⟨p,x::xs⟩ b) rfl t)

/-- Exact charged one seed. The source companion is archived without
rewriting its bits, and the previous blank word is now a live one. -/
theorem seed (old : WordHead) (n : Nat) (p : List Bool) (H : old.rest.length=n) :
    execute tick (cost n) ⟨.forward,.retire old true,⟨p,[]⟩,[.start],[]⟩ =
      (⟨.ready,.retire ⟨old.rest.reverse++old.past,[]⟩ old.rest.isEmpty,
        ⟨p,canonicalBits n 1⟩,[.start],[]⟩,[]) := by
  have T := retired_reads old.rest old.past true
  rw [H,identity_canonical] at T
  let z : Source := .retire ⟨old.rest.reverse++old.past,[]⟩ old.rest.isEmpty
  have H' : Reads (.retire old true) (canonicalBits n 1) z := by
    cases old
    simpa [bitN,z] using T
  have D : feed z=.endField z := rfl
  have M := transfer H' D p
  have L : (canonicalBits n 1).length=n := by simp [canonicalBits,encode_length]
  rw [L] at M
  exact M

/-- Archive the actual old companion while authoring a zero on the
existing blank append head. Uses the identical paid Sweep as seed. -/
theorem seed_zero (old : WordHead) (n : Nat) (p : List Bool) (H : old.rest.length=n) :
    execute tick (cost n) ⟨.forward,.retire old false,⟨p,[]⟩,[.start],[]⟩ =
      (⟨.ready,.retire ⟨old.rest.reverse++old.past,[]⟩ false,
        ⟨p,canonicalBits n 0⟩,[.start],[]⟩,[]) := by
  have T := retired_reads old.rest old.past false
  rw [H,identity_canonical] at T
  let z : Source := .retire ⟨old.rest.reverse++old.past,[]⟩ false
  have H' : Reads (.retire old false) (canonicalBits n 0) z := by
    cases old
    simpa [bitN,z] using T
  have D : feed z=.endField z := rfl
  have M := transfer H' D p
  have L : (canonicalBits n 0).length=n := by simp [canonicalBits,encode_length]
  rw [L] at M
  exact M

private theorem exponent_reads (bs : List Bool) (p rest : List Token) :
    Reads (.exponent ⟨p,bs.map .bit++ .close::rest⟩) bs
      (.exponent ⟨(bs.map .bit).reverse++p,.close::rest⟩) := by
  induction bs generalizing p with
  | nil => exact Reads.nil _
  | cons b bs ih =>
    have T : Reads (.exponent ⟨.bit b::p,bs.map .bit++ .close::rest⟩) bs
        (.exponent ⟨((b::bs).map .bit).reverse++p,.close::rest⟩) := by
      simpa [List.reverse_cons,List.append_assoc] using ih (.bit b::p)
    exact Reads.cons rfl T

/-- Reload the *same* old exponent head from actual framed new input.
The old exponent prefix stays, the new word starts at the old blank,
and the unread token suffix is not touched. -/
theorem exponent_load (bs : List Bool) (p rest : List Token) (ep : List Bool) :
    execute tick (cost bs.length) ⟨.forward,.exponent ⟨p,bs.map .bit++ .close::rest⟩,⟨ep,[]⟩,[.start],[]⟩ =
      (⟨.ready,.exponent ⟨.close::((bs.map .bit).reverse++p),rest⟩,⟨ep,bs⟩,[.start],[]⟩,[]) :=
  transfer (exponent_reads bs p rest) rfl ep

end Sweep

/-- The arithmetic bank excluding its ruler, which is lent to the
exponent reload until it returns to the anchor. -/
structure Bank where
  roles : TapeRoles
  tapes : ThreeTapes
  modulus : WordHead
  multiplier : WordHead

def Bank.frame (s : Bank) (w : Sweep.Work) : CycleFrame :=
  ⟨s.roles,s.tapes,s.modulus,s.multiplier,w.left,w.here⟩
structure Keep where
  roles : TapeRoles
  oldResult : WordHead
  modulus : WordHead
  multiplier : WordHead

def Keep.issue (s : Keep) (oldMate nextOne : WordHead) : Bank :=
  ⟨s.roles.next,issuePhysical s.roles ⟨s.oldResult,oldMate,nextOne⟩,s.modulus,s.multiplier⟩
structure Next where
  oldBase : WordHead
  newBase : WordHead
  exponent : WordHead
  input : Cursor

inductive State where
  | seed (k : Keep) (w : Sweep.Work) (p : Next)
  | reload (b : Bank) (w : Sweep.Work) (oldBase newBase : WordHead)
  | power (s : PowerState) (c : Cursor) (oldBase : WordHead)
  | done (s : Snap) (c : Cursor) (oldBase : WordHead)

/-- Relinquish the prior result's *role*, not its head nor its cells.
The genuine old result becomes next companion. The old exponent head
is reused, while the old affine input is preserved for its owner. -/
def start (old : Snap) (base : WordHead) (c : Cursor) : State :=
  let r := old.frame
  let t := selectRoles r.roles r.tapes
  .seed ⟨r.roles,t.t0,r.modulus,r.multiplier⟩ ⟨.forward,.retire t.t1 true,t.t2,r.left,r.here⟩
    ⟨old.base,base,old.exponent,c⟩

private def nextSeed (k : Keep) (p : Next) (w : Sweep.Work) : State :=
  match w.source with
  | .retire old _ => .reload (k.issue old w.dest)
      ⟨.forward,.exponent p.input,p.exponent,w.left,w.here⟩ p.oldBase p.newBase
  | _ => .seed k w p
private def nextExponent (b : Bank) (oldBase base : WordHead) (w : Sweep.Work) : State :=
  match w.source with
  | .exponent c => .power (.scan (b.frame w) base w.dest) c oldBase
  | _ => .reload b w oldBase base

def tick : State → State × List Bool
  | .seed k w p => if w.mode=.ready then (nextSeed k p w,[]) else (.seed k (Sweep.tick w).1 p,[])
  | .reload b w oldBase base =>
    if w.mode=.ready then (nextExponent b oldBase base w,[]) else (.reload b (Sweep.tick w).1 oldBase base,[])
  | .power (.done r b e) c oldBase => (.done ⟨r,b,e⟩ c oldBase,[])
  | .power s c oldBase => (.power (powerTick s).1 c oldBase,[])
  | s@(.done _ _ _) => (s,[])

private theorem phase {X : Type} (f : X → X × List Bool) (init stop : X → State) (done : X → Bool)
    (stutter : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (init a)=(init (f a).1,[]))
    (fin : ∀ a, done a=true → tick (init a)=(stop a,[]))
    (a z : X) (n : Nat) (H : (execute f n a).1=z) (Z : done z=true) :
    ChargedSegment tick (init a) (stop z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at H
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,fin z Z]⟩
  | succ n ih =>
    cases K : done a with
    | true =>
      have S (j : Nat) : execute f j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,stutter a K,ih,List.nil_append]
      rw [S] at H
      change a=z at H
      subst a
      exact ⟨1,by omega,by simp [execute,fin z Z]⟩
    | false =>
      rw [execute.eq_2] at H
      have N : (execute f n (f a).1).1=z := H
      obtain ⟨j,hj,E⟩ := ih _ N
      exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,E,List.nil_append]⟩

private def workDone (w : Sweep.Work) : Bool := decide (w.mode=.ready)
private def powerDone : PowerState → Bool
  | .done _ _ _ => true
  | _ => false
private def afterPower (c : Cursor) (oldBase : WordHead) : PowerState → State
  | .done r b e => .done ⟨r,b,e⟩ c oldBase
  | s => .power s c oldBase

private theorem eqY (n a x q : Nat) : (encode n a x q).map Digit.y=canonicalBits n x := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqX (n a x q : Nat) : (encode n a x q).map Digit.x=canonicalBits n a := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqQ (n a x q : Nat) : (encode n a x q).map Digit.p=canonicalBits n q := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _

def cost (n : Nat) (bs : List Bool) := (Sweep.cost n+1)+(Sweep.cost bs.length+1)+(powerBudget n bs+1)

/-- From a *modified* halted bank to the next true modular power using
exactly the same data, ruler, multiplier, modulus and exponent heads.
The new factor has been mounted by its owner and is used in place. -/
theorem restart_power (old : Snap) (n q y : Nat) (base : WordHead)
    (p rest : List Token) (bs : List Bool) (Old : ReadyPower old n q)
    (B : base.rest=canonicalBits n y) (hq : q<2^n) (qbig : 1<q) (hy : y<q) :
    ∃ s : Snap, ReadyPower s n q ∧ s.word.rest=canonicalBits n (y^(exponentFold bs 0)%q) ∧
      s.base=base ∧ s.exponent=⟨bs.reverse++old.exponent.past,[]⟩ ∧
      ChargedSegment tick (start old base ⟨p,bs.map .bit++ .close::rest⟩)
        (.done s ⟨.close::((bs.map .bit).reverse++p),rest⟩ old.base) [] (cost n bs) := by
  obtain ⟨r,a,x,pa,py,po,pm,seen,ha,hx,R,EX⟩ := Old
  let k : Keep := ⟨r,⟨pa,canonicalBits n a⟩,⟨pm,canonicalBits n q⟩,⟨seen,[]⟩⟩
  let c : Cursor := ⟨p,bs.map .bit++ .close::rest⟩
  let f : Cursor := ⟨.close::((bs.map .bit).reverse++p),rest⟩
  let E : Next := ⟨old.base,base,old.exponent,c⟩
  let w₀ : Sweep.Work := ⟨.forward,.retire ⟨py,canonicalBits n x⟩ true,⟨po,[]⟩,[.start],[]⟩
  let mate : WordHead := ⟨(canonicalBits n x).reverse++py,[]⟩
  let one : WordHead := ⟨po,canonicalBits n 1⟩
  let w₁ : Sweep.Work := ⟨.ready,.retire mate (canonicalBits n x).isEmpty,one,[.start],[]⟩
  let bank := k.issue mate one
  let e₀ : Sweep.Work := ⟨.forward,.exponent c,old.exponent,[.start],[]⟩
  let e₁ : Sweep.Work := ⟨.ready,.exponent f,⟨old.exponent.past,bs⟩,[.start],[]⟩
  have OE : old.exponent=⟨old.exponent.past,[]⟩ := by cases h : old.exponent; simp_all
  have I : start old base c=.seed k w₀ E := by
    simp only [start,R,cycleFrameAt,select_issue,eqX,eqY,eqQ,k,w₀,E]
  have W₀ : execute Sweep.tick (Sweep.cost n) w₀=(w₁,[]) :=
    Sweep.seed ⟨py,canonicalBits n x⟩ n po (by simp [canonicalBits,encode_length])
  have W₁ : execute Sweep.tick (Sweep.cost bs.length) e₀=(e₁,[]) := by
    have E₀ : e₀=⟨.forward,.exponent c,⟨old.exponent.past,[]⟩,[.start],[]⟩ :=
      congrArg (fun e => Sweep.Work.mk .forward (.exponent c) e [.start] []) OE
    rw [E₀]
    exact Sweep.exponent_load bs p rest old.exponent.past
  have P₀ := phase Sweep.tick (fun w => State.seed k w E) (nextSeed k E) workDone
    (by intro w h; simp [Sweep.tick,of_decide_eq_true h])
    (by intro w h; simp [tick,of_decide_eq_false h])
    (by intro w h; simp [tick,of_decide_eq_true h])
    w₀ w₁ (Sweep.cost n) (congrArg Prod.fst W₀) rfl
  have P : ChargedSegment tick (start old base c) (.reload bank e₀ old.base base) [] (Sweep.cost n+1) := by
    rw [I]
    exact P₀
  have Q : ChargedSegment tick (.reload bank e₀ old.base base) (.power (.scan (bank.frame e₁) base e₁.dest) f old.base)
      [] (Sweep.cost bs.length+1) :=
    phase Sweep.tick (.reload bank · old.base base) (nextExponent bank old.base base) workDone
      (by intro w h; simp [Sweep.tick,of_decide_eq_true h])
      (by intro w h; simp [tick,of_decide_eq_false h])
      (by intro w h; simp [tick,of_decide_eq_true h])
      e₀ e₁ (Sweep.cost bs.length) (congrArg Prod.fst W₁) rfl
  have Bk : bank.frame e₁=cycleFrameAt r.next n 1 a q po pa ((canonicalBits n x).reverse++py) pm seen [] := by
    simp only [bank,k,Keep.issue,Bank.frame,e₁,mate,one,cycleFrameAt,eqX,eqY,eqQ]
    cases r <;> rfl
  obtain ⟨s,o,S,V,X,Y,D⟩ := mounted_power_ready r.next n q a y po pa ((canonicalBits n x).reverse++py)
    pm seen old.exponent.past bs base B hq qbig ha hy
  rw [← Bk] at D
  obtain ⟨j,hj,D'⟩ := D
  have T := phase powerTick (.power · f old.base) (afterPower f old.base) powerDone
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (.scan (bank.frame e₁) base e₁.dest) (.done s.frame s.base s.exponent) j (congrArg Prod.fst D') rfl
  obtain ⟨m,hm,T'⟩ := T
  have U : ChargedSegment tick (.power (.scan (bank.frame e₁) base e₁.dest) f old.base) (.done s f old.base)
      [] (powerBudget n bs+1) := ⟨m,by omega,by cases s; exact T'⟩
  exact ⟨s,S,V,X,Y,(P.join Q).join U⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorPowerReclaim
