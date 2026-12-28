import PrimeFieldFactorization.ClosedMultiplierLoop

namespace PrimeFieldTapeLedger.ReducedAddTape.ResultReissue

inductive Flavor where
  | square | fixed
  deriving DecidableEq

inductive Mode where
  | copy | back | ready | bad
  deriving DecidableEq

/-- The order of these views is not a relabeling of physical tapes.
power is the live result (old t0), retired is old t1, and zero is old
t2. The existing modulus head remains fixed throughout this stage. -/
structure Work where
  mode : Mode
  flavor : Flavor
  priorRoles : TapeRoles
  power : WordHead
  retired : WordHead
  zero : WordHead
  multiplier : WordHead
  base : WordHead
  modulus : WordHead
  left : List Cell
  here : List Cell

private def guide : Cell := .done ⟨⟨false,false,false⟩,false,false⟩

private def emitTo (w : WordHead) (b : Bool) : WordHead := ⟨b::w.past,[]⟩

private def feed (f : Flavor) (b : Bool) (base : WordHead) : Option (Bool × WordHead) :=
  match f,base.rest with
  | .square,_ => some (b,base)
  | .fixed,c::cs => some (c,base.advance c cs)
  | .fixed,[] => none

private def rewindHead (w : WordHead) : Option WordHead :=
  match w.past with
  | [] => none
  | b::bs => some ⟨bs,b::w.rest⟩

private def rewindBase (f : Flavor) (base : WordHead) : Option WordHead :=
  match f with
  | .square => some base
  | .fixed => rewindHead base

/-- Each copy tick advances the two old live words and appends exactly
one zero to the old blank output word and one selected source bit to
the old blank multiplier word. The same tick writes one guide cell.
Every back tick erases one guide cell and moves only the visited heads.
No prefix length, word conversion, or array reset occurs in the control. -/
def tick (s : Work) : Work × List Bool :=
  match s.mode with
  | .copy =>
    match s.power.rest,s.retired.rest,s.zero.rest,s.multiplier.rest,s.here with
    | b::bs,y::ys,[],[],[] =>
      match feed s.flavor b s.base with
      | none => ({s with mode := .bad},[])
      | some (c,base) =>
        ({s with
            power := s.power.advance b bs
            retired := s.retired.advance y ys
            zero := emitTo s.zero false
            multiplier := emitTo s.multiplier c
            base := base
            left := guide::s.left},[])
    | [],[],[],[],[] =>
      if s.flavor = .fixed ∧ !s.base.rest.isEmpty then ({s with mode := .bad},[])
      else match s.left with
        | [] => ({s with mode := .bad},[])
        | c::cs => ({s with mode := .back,left := cs,here := [c]},[])
    | _,_,_,_,_ => ({s with mode := .bad},[])
  | .back =>
    match s.here with
    | [.start] => ({s with mode := .ready,left := .start::s.left,here := []},[])
    | [.done _] =>
      match s.left,rewindHead s.power,rewindHead s.zero,rewindHead s.multiplier,rewindBase s.flavor s.base with
      | c::cs,some x,some a,some y,some base =>
        ({s with power := x,zero := a,multiplier := y,base := base,left := cs,here := [c]},[])
      | _,_,_,_,_ => ({s with mode := .bad},[])
    | _ => ({s with mode := .bad},[])
  | .ready | .bad => (s,[])

/-- Reassign only the three finite roles. The six old physical heads and
the extra base head are the ones used by the next multiply. -/
def begin (f : Flavor) (r : CycleFrame) (base : WordHead) : Work :=
  let s := selectRoles r.roles r.tapes
  ⟨.copy,f,r.roles,s.t0,s.t1,s.t2,r.multiplier,base,r.modulus,r.left,r.here⟩

def issue (s : Work) : CycleFrame :=
  ⟨s.priorRoles.next,issuePhysical s.priorRoles ⟨s.power,s.retired,s.zero⟩,
    s.modulus,s.multiplier,s.left,s.here⟩

private theorem next {s z : Work} (h : tick s = (z,[])) (n : Nat) :
    execute tick (n+1) s = execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

private def scanAt (s : Work) (f : Flavor) (x y : WordHead) (ap bp : List Bool)
    (base : WordHead) (left : List Cell) : Work :=
  {s with
    mode := .copy
    flavor := f
    power := x
    retired := y
    zero := ⟨ap,[]⟩
    multiplier := ⟨bp,[]⟩
    base := base
    left := left
    here := []}

private theorem scanSquare (s : Work) (x y xp yp zp mp : List Bool) (base : WordHead)
    (l : List Cell) (hy : y.length = x.length) :
    execute tick x.length (scanAt s .square ⟨xp,x⟩ ⟨yp,y⟩ zp mp base l) =
      (scanAt s .square ⟨x.reverse++xp,[]⟩ ⟨y.reverse++yp,[]⟩
        (List.replicate x.length false++zp) (x.reverse++mp) base
        (List.replicate x.length guide++l),[]) := by
  induction x generalizing y xp yp zp mp l with
  | nil =>
    cases y with
    | nil => rfl
    | cons a as => simp at hy
  | cons b bs ih =>
    cases y with
    | nil => simp at hy
    | cons c cs =>
      have h : tick (scanAt s .square ⟨xp,b::bs⟩ ⟨yp,c::cs⟩ zp mp base l) =
          (scanAt s .square ⟨b::xp,bs⟩ ⟨c::yp,cs⟩ (false::zp) (b::mp) base (guide::l),[]) := rfl
      rw [List.length_cons,next h,ih _ _ _ _ _ _ (by simpa using hy)]
      simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private theorem scanFixed (s : Work) (x y z xp yp zp mp fp : List Bool)
    (l : List Cell) (hy : y.length = x.length) (hz : z.length = x.length) :
    execute tick x.length (scanAt s .fixed ⟨xp,x⟩ ⟨yp,y⟩ zp mp ⟨fp,z⟩ l) =
      (scanAt s .fixed ⟨x.reverse++xp,[]⟩ ⟨y.reverse++yp,[]⟩
        (List.replicate x.length false++zp) (z.reverse++mp) ⟨z.reverse++fp,[]⟩
        (List.replicate x.length guide++l),[]) := by
  induction x generalizing y z xp yp zp mp fp l with
  | nil =>
    cases y <;> cases z <;> first | rfl | simp_all
  | cons b bs ih =>
    cases y with
    | nil => simp at hy
    | cons c cs =>
      cases z with
      | nil => simp at hz
      | cons d ds =>
        have h : tick (scanAt s .fixed ⟨xp,b::bs⟩ ⟨yp,c::cs⟩ zp mp ⟨fp,d::ds⟩ l) =
            (scanAt s .fixed ⟨b::xp,bs⟩ ⟨c::yp,cs⟩ (false::zp) (d::mp) ⟨d::fp,ds⟩ (guide::l),[]) := rfl
        rw [List.length_cons,next h,ih _ _ _ _ _ _ _ _ (by simpa using hy) (by simpa using hz)]
        simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private def rewindAt (s : Work) (w : Nat) : Work :=
  match w with
  | 0 => {s with mode := .back,left := [],here := [.start]}
  | n+1 => {s with mode := .back,left := List.replicate n guide ++ [.start],here := [guide]}

private def resume (s : Work) (f : Flavor) (x a y base : WordHead) : Work :=
  {s with flavor := f, power := x,zero := a,multiplier := y,base := base}

private theorem backSquare (s : Work) (x a y xp ap yp xr ar yr : List Bool) (base : WordHead)
    (ha : a.length = x.length) (hy : y.length = x.length) :
    execute tick (x.length+1)
      (rewindAt (resume s .square ⟨x++xp,xr⟩ ⟨a++ap,ar⟩ ⟨y++yp,yr⟩ base) x.length) =
      ({resume s .square ⟨xp,x.reverse++xr⟩ ⟨ap,a.reverse++ar⟩ ⟨yp,y.reverse++yr⟩ base with
        mode := .ready,left := [.start],here := []},[]) := by
  induction x generalizing a y xr ar yr with
  | nil =>
    cases a <;> cases y <;> first | rfl | simp_all
  | cons b bs ih =>
    cases a with
    | nil => simp at ha
    | cons c cs =>
      cases y with
      | nil => simp at hy
      | cons d ds =>
        have H : tick (rewindAt (resume s .square ⟨(b::bs)++xp,xr⟩ ⟨(c::cs)++ap,ar⟩
            ⟨(d::ds)++yp,yr⟩ base) (b::bs).length) =
          (rewindAt (resume s .square ⟨bs++xp,b::xr⟩ ⟨cs++ap,c::ar⟩
            ⟨ds++yp,d::yr⟩ base) bs.length,[]) := by cases bs <;> rfl
        rw [List.length_cons,next (by simpa only [List.length_cons] using H),
          ih _ _ _ _ _ (by simpa using ha) (by simpa using hy)]
        simp [List.reverse_cons,List.append_assoc]

private theorem backFixed (s : Work) (x a y z xp ap yp zp xr ar yr zr : List Bool)
    (ha : a.length = x.length) (hy : y.length = x.length) (hz : z.length = x.length) :
    execute tick (x.length+1)
      (rewindAt (resume s .fixed ⟨x++xp,xr⟩ ⟨a++ap,ar⟩ ⟨y++yp,yr⟩ ⟨z++zp,zr⟩) x.length) =
      ({resume s .fixed ⟨xp,x.reverse++xr⟩ ⟨ap,a.reverse++ar⟩ ⟨yp,y.reverse++yr⟩ ⟨zp,z.reverse++zr⟩ with
        mode := .ready,left := [.start],here := []},[]) := by
  induction x generalizing a y z xr ar yr zr with
  | nil =>
    cases a <;> cases y <;> cases z <;> first | rfl | simp_all
  | cons b bs ih =>
    cases a with
    | nil => simp at ha
    | cons c cs =>
      cases y with
      | nil => simp at hy
      | cons d ds =>
        cases z with
        | nil => simp at hz
        | cons e es =>
          have H : tick (rewindAt (resume s .fixed ⟨(b::bs)++xp,xr⟩ ⟨(c::cs)++ap,ar⟩
              ⟨(d::ds)++yp,yr⟩ ⟨(e::es)++zp,zr⟩) (b::bs).length) =
            (rewindAt (resume s .fixed ⟨bs++xp,b::xr⟩ ⟨cs++ap,c::ar⟩
              ⟨ds++yp,d::yr⟩ ⟨es++zp,e::zr⟩) bs.length,[]) := by cases bs <;> rfl
          rw [List.length_cons,next (by simpa only [List.length_cons] using H),
            ih _ _ _ _ _ _ _ (by simpa using ha) (by simpa using hy) (by simpa using hz)]
          simp [List.reverse_cons,List.append_assoc]

private def final (s : Work) (f : Flavor) (x y z xp yp zp mp : List Bool) (base : WordHead) : Work :=
  ⟨.ready,f,s.priorRoles,⟨xp,x⟩,⟨y.reverse++yp,[]⟩,⟨zp,List.replicate x.length false⟩,
    ⟨mp,z⟩,base,s.modulus,[.start],[]⟩

private theorem reissueSquare (s : Work) (x y xp yp zp mp : List Bool) (base : WordHead)
    (hy : y.length = x.length) :
    execute tick (2*x.length+2) (scanAt s .square ⟨xp,x⟩ ⟨yp,y⟩ zp mp base [.start]) =
      (final s .square x y x xp yp zp mp base,[]) := by
  let mid := scanAt s .square ⟨x.reverse++xp,[]⟩ ⟨y.reverse++yp,[]⟩
      (List.replicate x.length false++zp) (x.reverse++mp) base
      (List.replicate x.length guide++[.start])
  have A : execute tick x.length (scanAt s .square ⟨xp,x⟩ ⟨yp,y⟩ zp mp base [.start]) =
      (mid,[]) := scanSquare s x y xp yp zp mp base [.start] hy
  have B : tick mid = (rewindAt mid x.length,[]) := by
    cases x <;> rfl
  have C := backSquare mid x.reverse (List.replicate x.length false) x.reverse xp zp mp
    [] [] [] base (by simp) rfl
  have D : execute tick (x.length+1) (rewindAt mid x.length) =
      (final s .square x y x xp yp zp mp base,[]) := by
    simpa [mid,scanAt,resume,final,List.reverse_replicate] using C
  rw [show 2*x.length+2 = x.length+((x.length+1)+1) by omega,execute_add,A]
  change execute tick ((x.length+1)+1) mid = _
  rw [next B,D]

private theorem reissueFixed (s : Work) (x y z xp yp zp mp bp : List Bool)
    (hy : y.length = x.length) (hz : z.length = x.length) :
    execute tick (2*x.length+2)
      (scanAt s .fixed ⟨xp,x⟩ ⟨yp,y⟩ zp mp ⟨bp,z⟩ [.start]) =
      (final s .fixed x y z xp yp zp mp ⟨bp,z⟩,[]) := by
  let mid := scanAt s .fixed ⟨x.reverse++xp,[]⟩ ⟨y.reverse++yp,[]⟩
      (List.replicate x.length false++zp) (z.reverse++mp) ⟨z.reverse++bp,[]⟩
      (List.replicate x.length guide++[.start])
  have A : execute tick x.length (scanAt s .fixed ⟨xp,x⟩ ⟨yp,y⟩ zp mp ⟨bp,z⟩ [.start]) =
      (mid,[]) := scanFixed s x y z xp yp zp mp bp [.start] hy hz
  have B : tick mid = (rewindAt mid x.length,[]) := by cases x <;> rfl
  have C := backFixed mid x.reverse (List.replicate x.length false) z.reverse z.reverse
    xp zp mp bp [] [] [] [] (by simp) (by simp [hz]) (by simp [hz])
  have D : execute tick (x.length+1) (rewindAt mid x.length) =
      (final s .fixed x y z xp yp zp mp ⟨bp,z⟩,[]) := by
    simpa [mid,scanAt,resume,final,List.reverse_replicate] using C
  rw [show 2*x.length+2 = x.length+((x.length+1)+1) by omega,execute_add,A]
  change execute tick ((x.length+1)+1) mid = _
  rw [next B,D]

private theorem canonical_len (n x : Nat) : (canonicalBits n x).length = n := by
  simp [canonicalBits,encode_length]

private theorem canonical_modulus (n a b x y p : Nat) :
    (encode n a x p).map Digit.p = (encode n b y p).map Digit.p := by
  induction n generalizing a b x y p with
  | zero => rfl
  | succ n ih =>
    simp only [encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _ _ _

private theorem eqY (n a x p : Nat) :
    (encode n a x p).map Digit.y = canonicalBits n x := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih => simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _

private theorem zero_bits (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.replicate_succ,List.cons.injEq]
    exact ⟨rfl,ih⟩

def selectedOperand (f : Flavor) (x y : Nat) : Nat :=
  match f with
  | .square => x
  | .fixed => y

/-- Exactly 2n+2 local transitions convert an actual canonical halted
frame into the next multiplier boundary. The fresh multiplier and zero
words are physically written on existing old tapes. Preserves all old
past prefixes, returns the fixed base to its original mount, and does
not move the modulus. -/
theorem remount (f : Flavor) (q : TapeRoles) (n a x p y : Nat)
    (pa py po pm seen bp : List Bool) :
    let r := cycleFrameAt q n a x p pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ z, execute tick (2*n+2) (begin f r base) = (z,[]) ∧
      z.mode = .ready ∧ z.base = base ∧
      issue z = cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py)
        pm seen (canonicalBits n (selectedOperand f a y)) := by
  let r := cycleFrameAt q n a x p pa py po pm seen []
  let base : WordHead := ⟨bp,canonicalBits n y⟩
  let s := begin f r base
  let as := canonicalBits n a
  let xs := canonicalBits n x
  let z := final s f as xs (canonicalBits n (selectedOperand f a y)) pa py po seen base
  have lA : as.length = n := canonical_len n a
  have lX : xs.length = n := canonical_len n x
  have h : s = scanAt s f ⟨pa,as⟩ ⟨py,xs⟩ po seen base [.start] := by
    simp [s,begin,r,cycleFrameAt,select_issue,scanAt,as,xs,encoded_left,eqY,canonicalBits]
  have E : execute tick (2*n+2) s = (z,[]) := by
    rw [← lA,h]
    cases f with
    | square =>
      exact reissueSquare s as xs pa py po seen base (lX.trans lA.symm)
    | fixed =>
      exact reissueFixed s as xs (canonicalBits n y) pa py po seen bp
        (lX.trans lA.symm) ((canonical_len n y).trans lA.symm)
  refine ⟨z,E,rfl,rfl,?_⟩
  have hp : (encode n a x p).map Digit.p = (encode n 0 a p).map Digit.p :=
    canonical_modulus n a 0 x a p
  have hh : s.priorRoles = q ∧ s.modulus = ⟨pm,(encode n 0 a p).map Digit.p⟩ := by
    simp [s,begin,r,cycleFrameAt,hp]
  obtain ⟨hQ,hM⟩ := hh
  have Z : (encode n 0 0 0).map Digit.x = List.replicate n false := zero_bits n
  simp only [z,issue,final,hQ,hM,cycleFrameAt,lA,encoded_left,eqY,as,xs,Z]
  rw [← rotate_issue]

private theorem canonical_val (n x : Nat) (hx : x < 2^n) :
    represented id (canonicalBits n x) = x := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n x 0 0 hx (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem residue_eq (p a x : Nat) (bs : List Bool) (ha : a < p) :
    residueFold p bs a x = (a+x*represented id bs)%p := by
  induction bs generalizing a x with
  | nil => simp [residueFold,represented,Nat.mod_eq_of_lt ha]
  | cons b bs ih =>
    let v := represented id bs
    have hl : (a+bitN b*x)%p < p := Nat.mod_lt _ (by omega)
    rw [residueFold,ih _ _ hl,Nat.mod_add_mod]
    change (a+bitN b*x + ((x+x)%p)*v)%p = (a+x*(bitN b+2*v))%p
    rw [Nat.add_mod_eq_add_mod_left (a+bitN b*x) (Nat.mod_mul_mod (x+x) v p)]
    have E : x*(bitN b+2*v) = bitN b*x + (x+x)*v := by
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_two,Nat.mul_comm x (bitN b)]
    rw [E,Nat.add_assoc]

private theorem finished_layout (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    ∃ (q' : TapeRoles) (a' x' : Nat) (pa' py' po' : List Bool),
      a'<p ∧ x'<p ∧ a'=residueFold p bits a x ∧
      runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits) =
        cycleFrameAt q' n a' x' p pa' py' po' pm (bits.reverse++seen) [] := by
  induction bits generalizing q a x pa py po seen with
  | nil => exact ⟨q,a,x,pa,py,po,ha,hx,rfl,rfl⟩
  | cons b bs ih =>
    let d := (a+bitN b*x)%p
    let y := (x+x)%p
    have hd : d < p := Nat.mod_lt _ (by omega)
    have hy : y < p := Nat.mod_lt _ (by omega)
    obtain ⟨z,u,v,ua,va,oa,hu,hv,eq,H⟩ := ih q.next d y po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) hd hy
    refine ⟨z,u,v,ua,va,oa,hu,hv,eq,?_⟩
    change runFramed n bs.length (nextCycle n
      (cycleFrameAt q n a x p pa py po pm seen (b::bs))) = _
    rw [framedCycleNext q n a x p pa py po pm seen b bs hp ha hx]
    simpa [List.reverse_cons,List.append_assoc] using H

/-- Controller over the same physical multiplier/reissue heads; the final
head is a read-only most-significant-first exponent. Each exponent bit
runs a square and only a true bit runs the fixed-base multiplication. -/
inductive PowerState where
  | scan (value : CycleFrame) (base exp : WordHead)
  | prepare (w : Work) (doBase : Bool) (exp : WordHead)
  | multiply (s : MultiplierState) (doBase : Bool) (base exp : WordHead)
  | done (value : CycleFrame) (base exp : WordHead)

def powerTick : PowerState → PowerState × List Bool
  | .scan r base e =>
    match e.rest with
    | [] => (.done r base e,[])
    | b::bs => (.prepare (begin .square r base) b (e.advance b bs),[])
  | .prepare w b e =>
    if w.mode = .ready then (.multiply (.boundary (issue w)) b w.base e,[]) else
      let z := tick w
      (.prepare z.1 b e,z.2)
  | .multiply (.halted r) b base e =>
    if b then (.prepare (begin .fixed r base) false e,[]) else (.scan r base e,[])
  | .multiply m b base e =>
    let z := multiplierTick m
    (.multiply z.1 b base e,z.2)
  | s@(.done _ _ _) => (s,[])

private theorem untilSwitch {X S : Type} (f : X → X × List Bool)
    (go : S → S × List Bool) (start finish : X → S) (done : X → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → go (start x) = (start (f x).1,(f x).2))
    (stop : ∀ x, done x = true → go (start x) = (finish x,[]))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n+1, execute go k (start x) = (finish (execute f n x).1,(execute f n x).2) := by
  induction n generalizing x with
  | zero => exact ⟨1,Nat.le_refl _,by simp [execute,stop x h]⟩
  | succ n ih =>
    cases E : done x with
    | true =>
      have F (j : Nat) : execute f j x = (x,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle x E,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [F (n+1)]
      simp only [execute.eq_2,stop x E,execute.eq_1,List.nil_append]
    | false =>
      have P : done (execute f n (f x).1).1 = true := by
        rw [execute.eq_2] at h
        exact h
      obtain ⟨k,leK,K⟩ := ih (f x).1 P
      exact ⟨k+1,by omega,by simp only [execute.eq_2,active x E,K]⟩

private def following (b : Bool) (r : CycleFrame) (base exp : WordHead) : PowerState :=
  if b then .prepare (begin .fixed r base) false exp else .scan r base exp

def mulBudget (n : Nat) := (12*n+20)*n+1
def stageBudget (n : Nat) := (2*n+3)+(mulBudget n+1)

private def productDoneLocal : MultiplierState → Bool
  | .halted _ => true
  | _ => false

private theorem one_power_job (f : Flavor) (doBase : Bool) (exp : WordHead)
    (q : TapeRoles) (n a x p y : Nat) (pa py po pm seen bp : List Bool)
    (hp : p < 2^n) (ha : a < p) (hy : y < p) :
    let r := cycleFrameAt q n a x p pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let v := (a*selectedOperand f a y)%p
    ∃ (q' : TapeRoles) (x' : Nat) (pa' py' po' seen' out : List Bool), x'<p ∧
      seen' = (canonicalBits n (selectedOperand f a y)).reverse ++ seen ∧
      ChargedSegment powerTick (.prepare (begin f r base) doBase exp)
        (following doBase (cycleFrameAt q' n v x' p pa' py' po' pm seen' []) base exp)
        out (stageBudget n) := by
  let r := cycleFrameAt q n a x p pa py po pm seen []
  let base : WordHead := ⟨bp,canonicalBits n y⟩
  let bits := canonicalBits n (selectedOperand f a y)
  let r' := cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py) pm seen bits
  obtain ⟨w,W,hw,hb,hr⟩ := remount f q n a x p y pa py po pm seen bp
  have E : execute tick (2*n+2) (begin f r base) = (w,[]) := W
  have hr' : issue w = r' := hr
  obtain ⟨i,hi,L⟩ := untilSwitch tick powerTick (fun s => .prepare s doBase exp)
    (fun s => .multiply (.boundary (issue s)) doBase s.base exp)
    (fun s => decide (s.mode = .ready))
    (by intro s h; simp [tick,of_decide_eq_true h])
    (by intro s h; simp [powerTick,of_decide_eq_false h])
    (by intro s h; simp [powerTick,of_decide_eq_true h])
    (2*n+2) (begin f r base) (by rw [E]; exact decide_eq_true hw)
  rw [E] at L
  change execute powerTick i (.prepare (begin f r base) doBase exp) =
    (.multiply (.boundary (issue w)) doBase w.base exp,[]) at L
  rw [hr',hb] at L
  have hp0 : 0 < p := by omega
  obtain ⟨k,hk,out,H⟩ := closedMultiplier q.next n 0 a p po pa
    ((canonicalBits n x).reverse++py) pm seen bits hp hp0 ha
  change execute multiplierTick k (.boundary r') = (.halted (runFramed n bits.length r'),out) at H
  have lengths : bits.length = n := canonical_len _ _
  have ok : selectedOperand f a y < p := by cases f <;> assumption
  obtain ⟨q',a',x',pa',py',po',_,hx',vv,R⟩ := finished_layout q.next n 0 a p po pa
    ((canonicalBits n x).reverse++py) pm seen bits hp hp0 ha
  have ve : a' = (a*selectedOperand f a y)%p := by
    rw [vv,residue_eq p 0 a bits hp0,Nat.zero_add]
    change (a*represented id (canonicalBits n (selectedOperand f a y)))%p = _
    rw [canonical_val _ _ (Nat.lt_trans ok hp)]
  let vframe := cycleFrameAt q' n ((a*selectedOperand f a y)%p) x' p pa' py' po'
      pm (bits.reverse++seen) []
  have RR : runFramed n bits.length r' = vframe := by
    change runFramed n bits.length r' =
      cycleFrameAt q' n ((a*selectedOperand f a y)%p) x' p pa' py' po' pm (bits.reverse++seen) []
    rw [← ve]
    exact R
  rw [RR] at H
  obtain ⟨j,hj,M⟩ := untilSwitch multiplierTick powerTick
    (fun s => .multiply s doBase base exp)
    (fun s => match s with | .halted z => following doBase z base exp | _ => .multiply s doBase base exp)
    productDoneLocal
    (by intro s h; cases s <;> simp_all [productDoneLocal,multiplierTick])
    (by intro s h; cases s <;> simp_all [productDoneLocal,powerTick])
    (by intro s h; cases s <;> cases doBase <;> simp_all [productDoneLocal,powerTick,following])
    k (.boundary r') (by rw [H]; rfl)
  rw [H] at M
  refine ⟨q',x',pa',py',po',bits.reverse++seen,out,hx',rfl,i+j,?_,?_⟩
  · rw [lengths] at hk
    simp [stageBudget,mulBudget]; omega
  · change execute powerTick (i+j) (.prepare (begin f r base) doBase exp) =
      (following doBase vframe base exp,out)
    rw [execute_add,L]
    exact M

def roundValue (p y : Nat) (b : Bool) (a : Nat) : Nat :=
  let v := (a*a)%p
  if b then (v*y)%p else v

def roundBudget (n : Nat) (b : Bool) :=
  1+stageBudget n+(if b then stageBudget n else 0)

private def roundHistory (n a y : Nat) (b : Bool) (seen : List Bool) : List Bool :=
  if b then (canonicalBits n y).reverse ++ (canonicalBits n a).reverse ++ seen
  else (canonicalBits n a).reverse ++ seen

private theorem round_run (q : TapeRoles) (n a x p y : Nat) (b : Bool)
    (pa py po pm seen bp ep tail : List Bool) (hp : p < 2^n) (ha : a < p) (hy : y < p) :
    let r := cycleFrameAt q n a x p pa py po pm seen []
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let enext : WordHead := ⟨b::ep,tail⟩
    ∃ (q' : TapeRoles) (x' : Nat) (pa' py' po' seen' out : List Bool), x'<p ∧
      seen' = roundHistory n a y b seen ∧
      ChargedSegment powerTick (.scan r base ⟨ep,b::tail⟩)
        (.scan (cycleFrameAt q' n (roundValue p y b a) x' p pa' py' po' pm seen' []) base enext)
        out (roundBudget n b) := by
  let r := cycleFrameAt q n a x p pa py po pm seen []
  let base : WordHead := ⟨bp,canonicalBits n y⟩
  let e : WordHead := ⟨b::ep,tail⟩
  have H : ChargedSegment powerTick (.scan r base ⟨ep,b::tail⟩)
      (.prepare (begin .square r base) b e) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨q',x',pa',py',po',seen',out,hx',hs,A⟩ := one_power_job .square b e q n a x p y
    pa py po pm seen bp hp ha hy
  cases b with
  | false =>
    refine ⟨q',x',pa',py',po',seen',out,hx',?_,?_⟩
    · exact hs
    · simpa [r,base,e,following,roundBudget,roundValue,selectedOperand] using H.join A
  | true =>
    have hv : a*a%p < p := Nat.mod_lt _ (by omega)
    obtain ⟨rQ,rX,ra,ry,ro,rs,rest,hr,hs',B⟩ :=
      one_power_job .fixed false e q' n (a*a%p) x' p y pa' py' po' pm seen' bp hp hv hy
    refine ⟨rQ,rX,ra,ry,ro,rs,out++rest,hr,?_,?_⟩
    · rw [hs] at hs'
      exact hs'.trans (List.append_assoc (canonicalBits n y).reverse (canonicalBits n a).reverse seen).symm
    · have combined := (H.join A).join B
      simpa [r,base,e,following,roundBudget,roundValue,selectedOperand] using combined

def valueFold (p y : Nat) : List Bool → Nat → Nat
  | [],a => a
  | b::bs,a => valueFold p y bs (roundValue p y b a)

def powerBudget (n : Nat) : List Bool → Nat
  | [] => 1
  | b::bs => roundBudget n b + powerBudget n bs

private def powerHistory (n p y : Nat) : List Bool → Nat → List Bool → List Bool
  | [],_,seen => seen
  | b::bs,a,seen =>
    powerHistory n p y bs (roundValue p y b a) (roundHistory n a y b seen)

private theorem powerHistory_append_true (n p y : Nat) (bs : List Bool) (a : Nat)
    (seen : List Bool) :
    powerHistory n p y (bs++[true]) a seen =
      (canonicalBits n y).reverse ++ (canonicalBits n (valueFold p y bs a)).reverse ++
        powerHistory n p y bs a seen := by
  induction bs generalizing a seen with
  | nil => rfl
  | cons b bs ih =>
    exact ih (roundValue p y b a) (roundHistory n a y b seen)

private theorem mounted_power_history (q : TapeRoles) (n a x p y : Nat)
    (pa py po pm seen bp ep bs : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) (hy : y < p) :
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ (q' : TapeRoles) (x' : Nat) (pa' py' po' seen' out : List Bool), x'<p ∧
      seen' = powerHistory n p y bs a seen ∧
      ChargedSegment powerTick
        (.scan (cycleFrameAt q n a x p pa py po pm seen []) base ⟨ep,bs⟩)
        (.done (cycleFrameAt q' n (valueFold p y bs a) x' p pa' py' po' pm seen' [])
          base ⟨bs.reverse++ep,[]⟩) out (powerBudget n bs) := by
  induction bs generalizing q a x pa py po seen ep with
  | nil => exact ⟨q,x,pa,py,po,seen,[],hx,rfl,1,Nat.le_refl _,rfl⟩
  | cons b tail ih =>
    obtain ⟨q',x',pa',py',po',seen',out,hx',hs,R⟩ :=
      round_run q n a x p y b pa py po pm seen bp ep tail hp ha hy
    have hl : roundValue p y b a < p := by
      cases b
      · exact Nat.mod_lt _ (by omega)
      · exact Nat.mod_lt _ (by omega)
    obtain ⟨q2,x2,pa2,py2,po2,seen2,rest,hx2,hs2,K⟩ :=
      ih q' (roundValue p y b a) x' pa' py' po' seen' (b::ep) hl hx'
    refine ⟨q2,x2,pa2,py2,po2,seen2,out++rest,hx2,?_,?_⟩
    · change seen2 = powerHistory n p y tail (roundValue p y b a) (roundHistory n a y b seen)
      rw [← hs]
      exact hs2
    · simpa [powerBudget,valueFold,List.reverse_cons,List.append_assoc] using R.join K

/-- All rounds run on the same cyclic operand tapes, not re-encoded
mathematical residues. Their multiply count is selected by the actual
exponent tape. The bound includes all role changes and remount sweeps. -/
theorem mounted_power (q : TapeRoles) (n a x p y : Nat)
    (pa py po pm seen bp ep bs : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) (hy : y < p) :
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ (q' : TapeRoles) (x' : Nat) (pa' py' po' seen' out : List Bool), x'<p ∧
      ChargedSegment powerTick
        (.scan (cycleFrameAt q n a x p pa py po pm seen []) base ⟨ep,bs⟩)
        (.done (cycleFrameAt q' n (valueFold p y bs a) x' p pa' py' po' pm seen' [])
          base ⟨bs.reverse++ep,[]⟩) out (powerBudget n bs) := by
  obtain ⟨q',x',pa',py',po',seen',out,hx',_,H⟩ :=
    mounted_power_history q n a x p y pa py po pm seen bp ep bs hp ha hx hy
  exact ⟨q',x',pa',py',po',seen',out,hx',H⟩

def exponentFold : List Bool → Nat → Nat
  | [],e => e
  | b::bs,e => exponentFold bs (2*e+bitN b)

private theorem round_pow (p y e : Nat) (b : Bool) :
    roundValue p y b (y^e%p) = y^(2*e+bitN b)%p := by
  cases b with
  | false =>
    change (y^e%p*(y^e%p))%p = y^(2*e+0)%p
    rw [← Nat.mul_mod,← Nat.pow_add,Nat.add_zero,show 2*e=e+e by omega]
  | true =>
    change (((y^e%p)*(y^e%p))%p*y)%p = y^(2*e+1)%p
    have E : (y^e%p)*(y^e%p)%p = (y^e*y^e)%p := (Nat.mul_mod _ _ _).symm
    rw [E,Nat.mod_mul_mod,← Nat.pow_add,show 2*e=e+e by omega,Nat.pow_succ]

theorem valueFold_pow (p y : Nat) (bs : List Bool) (e : Nat) :
    valueFold p y bs (y^e%p) = y^(exponentFold bs e)%p := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rw [valueFold,round_pow,ih]
    rfl

/-- The nonselected operand heads and the scratch anchor of the actual
Euler frame. This is a proof-only view, not a new layout. -/
def EulerSpareFrame (n : Nat) (r : CycleFrame) : Prop :=
  let t := selectRoles r.roles r.tapes
  t.t1.rest.length = n ∧ t.t2.rest = [] ∧ r.left = [.start] ∧ r.here = []

private theorem square_and_multiply_history (q : TapeRoles) (n p y : Nat)
    (pa py po pm seen bp ep bs : List Bool) (hp : p < 2^n) (p1 : 1<p) (hy : y<p) :
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ r out, r.multiplier = ⟨powerHistory n p y bs 1 seen,[]⟩ ∧
      r.modulus = ⟨pm,(encode n 0 0 p).map Digit.p⟩ ∧
      (selectRoles r.roles r.tapes).t0.rest.length = n ∧
      represented id (selectRoles r.roles r.tapes).t0.rest = y^(exponentFold bs 0)%p ∧
      EulerSpareFrame n r ∧
      ChargedSegment powerTick
        (.scan (cycleFrameAt q n 1 0 p pa py po pm seen []) base ⟨ep,bs⟩)
        (.done r base ⟨bs.reverse++ep,[]⟩) out (powerBudget n bs) := by
  have hp0 : 0 < p := by omega
  obtain ⟨q',x',pa',py',po',seen',out,hx',hs,E⟩ :=
    mounted_power_history q n 1 0 p y pa py po pm seen bp ep bs hp p1 hp0 hy
  let a := valueFold p y bs 1
  let r := cycleFrameAt q' n a x' p pa' py' po' pm seen' []
  have h1 : y^0%p = 1 := by rw [Nat.pow_zero,Nat.mod_eq_of_lt p1]
  have V : a = y^(exponentFold bs 0)%p := by
    dsimp [a]
    rw [← h1,valueFold_pow]
  have hA : a < 2^n := V ▸ Nat.lt_trans (Nat.mod_lt _ hp0) hp
  refine ⟨r,out,?_,?_,?_,?_,?_,E⟩
  · exact congrArg (fun bits => (⟨bits,[]⟩ : WordHead)) hs
  · simp only [r,cycleFrameAt,canonical_modulus n a 0 x' 0 p]
  · simp [r,cycleFrameAt,select_issue,encode_length]
  · change represented id (selectRoles q' (issuePhysical q'
      ⟨⟨pa',(encode n a x' p).map Digit.x⟩,⟨py',(encode n a x' p).map Digit.y⟩,⟨po',[]⟩⟩)).t0.rest = _
    rw [select_issue,represented_map]
    exact ((encode_read n a x' p hA (Nat.lt_trans hx' hp) hp).1).trans V
  · simp [EulerSpareFrame,r,cycleFrameAt,select_issue,encode_length]

/-- Executable modular powering from a mounted one, fixed reduced base,
and a mounted high-to-low exponent. The returned live word is the
actual modulus-reduced power, and the same base head is returned. -/
theorem square_and_multiply (q : TapeRoles) (n p y : Nat)
    (pa py po pm seen bp ep bs : List Bool) (hp : p < 2^n) (p1 : 1<p) (hy : y<p) :
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ r out, (selectRoles r.roles r.tapes).t0.rest.length = n ∧
      represented id (selectRoles r.roles r.tapes).t0.rest = y^(exponentFold bs 0)%p ∧
      ChargedSegment powerTick
        (.scan (cycleFrameAt q n 1 0 p pa py po pm seen []) base ⟨ep,bs⟩)
        (.done r base ⟨bs.reverse++ep,[]⟩) out (powerBudget n bs) := by
  obtain ⟨r,out,_,_,L,V,_,H⟩ :=
    square_and_multiply_history q n p y pa py po pm seen bp ep bs hp p1 hy
  exact ⟨r,out,L,V,H⟩

private def operand (r : CycleFrame) : WordHead := (selectRoles r.roles r.tapes).t0

private def place (r : CycleFrame) (h : WordHead) : CycleFrame :=
  {r with tapes := issuePhysical r.roles {selectRoles r.roles r.tapes with t0 := h}}

private theorem read_place (r : CycleFrame) (h : WordHead) : operand (place r h) = h := by
  simp [operand,place,select_issue]

private theorem eulerSpareFrame_place (n : Nat) (r : CycleFrame) (h : WordHead)
    (F : EulerSpareFrame n r) : EulerSpareFrame n (place r h) := by
  simpa only [EulerSpareFrame,place,select_issue] using F

private theorem place_place (r : CycleFrame) (x y : WordHead) : place (place r x) y = place r y := by
  simp [place,select_issue]

private theorem place_self (r : CycleFrame) : place r (operand r) = r := by
  rcases r with ⟨q,⟨a,b,c⟩,m,k,l,d⟩
  cases q <;> rfl

inductive EulerState where
  | power (s : PowerState)
  | low (r : CycleFrame) (base exp : WordHead)
  | high (ok : Bool) (r : CycleFrame) (base exp : WordHead)
  | done (ok : Bool) (r : CycleFrame) (base exp : WordHead)

/-- On the same clock, physically classify the little-endian result as
one. The other heads do not move, and even the scanned word is retained
in the result tape's past. -/
def eulerTick : EulerState → EulerState × List Bool
  | .power (.done r base exp) => (.low r base exp,[])
  | .power s => let z := powerTick s; (.power z.1,z.2)
  | .low r base e =>
    let h := operand r
    match h.rest with
    | [] => (.done false r base e,[false])
    | b::bs => (.high b (place r (h.advance b bs)) base e,[])
  | .high ok r base e =>
    let h := operand r
    match h.rest with
    | [] => (.done ok r base e,[ok])
    | b::bs => (.high (ok && !b) (place r (h.advance b bs)) base e,[])
  | s@(.done _ _ _ _) => (s,[])

private def isZero (bs : List Bool) : Bool := bs.all (fun b => !b)

private theorem isZero_correct (bs : List Bool) :
    isZero bs = true ↔ represented id bs = 0 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false =>
      change isZero bs = true ↔ 0+2*represented id bs=0
      rw [ih]
      omega
    | true =>
      change false = true ↔ 1+2*represented id bs=0
      simp only [Bool.false_eq_true,false_iff]
      omega

private theorem high_check (r : CycleFrame) (base exp : WordHead) (p bs : List Bool) (ok : Bool) :
    execute eulerTick (bs.length+1) (.high ok (place r ⟨p,bs⟩) base exp) =
      (.done (ok && isZero bs) (place r ⟨bs.reverse++p,[]⟩) base exp,[ok && isZero bs]) := by
  induction bs generalizing p ok with
  | nil => cases ok <;> simp [execute,eulerTick,read_place,isZero]
  | cons b bs ih =>
    have H : eulerTick (.high ok (place r ⟨p,b::bs⟩) base exp) =
        (.high (ok && !b) (place r ⟨b::p,bs⟩) base exp,[]) := by
      simp [eulerTick,read_place,place_place,WordHead.advance]
    rw [List.length_cons,execute.eq_2,H]
    simp [ih,isZero,Bool.and_assoc,List.reverse_cons,List.append_assoc]

private theorem one_check (r : CycleFrame) (base exp : WordHead) :
    let h := operand r
    let ok := decide (represented id h.rest = 1)
    execute eulerTick (h.rest.length+1) (.low r base exp) =
      (.done ok (place r ⟨h.rest.reverse++h.past,[]⟩) base exp,[ok]) := by
  let h := operand r
  change execute eulerTick (h.rest.length+1) (.low r base exp) = _
  have P : (EulerState.low r base exp) = .low (place r h) base exp := by
    dsimp [h]
    rw [place_self]
  rw [P]
  change execute eulerTick (h.rest.length+1) (.low (place r h) base exp) =
    (.done (decide (represented id h.rest=1)) (place r ⟨h.rest.reverse++h.past,[]⟩)
       base exp,[decide (represented id h.rest=1)])
  cases h with
  | mk past bs =>
    cases bs with
    | nil => simp [execute,eulerTick,read_place,represented]
    | cons b bs =>
      have H : eulerTick (.low (place r ⟨past,b::bs⟩) base exp) =
          (.high b (place r ⟨b::past,bs⟩) base exp,[]) := by
        simp [eulerTick,read_place,place_place,WordHead.advance]
      have E : decide (represented id (b::bs)=1) = (b && isZero bs) := by
        apply Bool.eq_iff_iff.mpr
        cases b <;> simp [represented,bitN,isZero_correct] <;> omega
      rw [List.length_cons,execute.eq_2,H]
      simp [high_check,E,List.reverse_cons,List.append_assoc]

private def powerDone : PowerState → Bool
  | .done _ _ _ => true
  | _ => false

private theorem powers_to_check {s : PowerState} {r : CycleFrame} {base exp : WordHead}
    {out : List Bool} {B : Nat}
    (H : ChargedSegment powerTick s (.done r base exp) out B) :
    ChargedSegment eulerTick (.power s) (.low r base exp) out (B+1) := by
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨k,hk,Z⟩ := untilSwitch powerTick eulerTick .power
    (fun s => match s with | .done r base exp => .low r base exp | _ => .power s) powerDone
    (by intro s h; cases s <;> simp_all [powerDone,powerTick])
    (by intro s h; cases s <;> simp_all [powerDone,eulerTick])
    (by intro s h; cases s <;> simp_all [powerDone,eulerTick])
    n s (by rw [E]; rfl)
  rw [E] at Z
  exact ⟨k,by omega,Z⟩

private theorem exponent_append (xs ys : List Bool) (e : Nat) :
    exponentFold (xs++ys) e = exponentFold ys (exponentFold xs e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem exponent_reverse (xs : List Bool) (e : Nat) :
    exponentFold xs.reverse e = 2^xs.length*e+represented id xs := by
  induction xs with
  | nil => simp [exponentFold,represented]
  | cons b bs ih =>
    simp only [List.reverse_cons,exponent_append,ih,exponentFold,represented,id_eq,
      List.length_cons,Nat.pow_succ]
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^bs.length)]
    omega

private theorem mounted_euler_history (role : TapeRoles) (n q D : Nat)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (nonzero : D%q ≠ 0) :
    let y := q-D%q
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let ok := decide (y^((q-1)/2)%q=1)
    ∃ r out, r.multiplier = ⟨powerHistory n q y e 1 seen,[]⟩ ∧
      r.modulus = ⟨pm,(encode n 0 0 q).map Digit.p⟩ ∧ (operand r).rest = [] ∧
      EulerSpareFrame n r ∧
      ChargedSegment eulerTick
      (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
      (.done ok r base ⟨e.reverse++ep,[]⟩) (out++[ok]) (powerBudget n e + (n+2)) := by
  let y := q-D%q
  let e := (canonicalBits n (q/2)).reverse
  let base : WordHead := ⟨bp,canonicalBits n y⟩
  have yr : y < q := by dsimp [y]; omega
  have p1 : 1<q := by omega
  obtain ⟨r,out,M,Q,L,V,S,H⟩ := square_and_multiply_history role n q y pa py po pm seen bp ep e hq p1 yr
  have expEq : exponentFold e 0 = (q-1)/2 := by
    change exponentFold (canonicalBits n (q/2)).reverse 0 = (q-1)/2
    rw [exponent_reverse,Nat.mul_zero,Nat.zero_add,canonical_val _ _ (by omega)]
    omega
  have V' : represented id (operand r).rest = y^((q-1)/2)%q := V.trans (by rw [expEq])
  have A := powers_to_check H
  have C := one_check r base ⟨e.reverse++ep,[]⟩
  change (operand r).rest.length = n at L
  dsimp only at C
  rw [V',L] at C
  let z := place r ⟨(operand r).rest.reverse++(operand r).past,[]⟩
  have B : ChargedSegment eulerTick (.low r base ⟨e.reverse++ep,[]⟩)
      (.done (decide (y^((q-1)/2)%q=1)) z base ⟨e.reverse++ep,[]⟩)
      [decide (y^((q-1)/2)%q=1)] (n+1) := ⟨n+1,Nat.le_refl _,C⟩
  have K : EulerSpareFrame n z :=
    eulerSpareFrame_place n r ⟨(operand r).rest.reverse++(operand r).past,[]⟩ S
  refine ⟨z,out,M,Q,?_,K,?_⟩
  · change (operand (place r ⟨(operand r).rest.reverse++(operand r).past,[]⟩)).rest = []
    rw [read_place]
  · simpa only [Nat.add_assoc,Nat.add_comm 1 (n+1)] using A.join B

/-- Literal mounted Euler check for an odd candidate, assuming the
negative discriminant residue and the shifted exponent are mounted in
their specified encodings. It charges the real exponentiation, every
reissue, and the final one-test. It does NOT charge construction of
these initial tapes, or attest primality. -/
theorem mounted_euler (role : TapeRoles) (n q D : Nat)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (nonzero : D%q ≠ 0) :
    let y := q-D%q
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let ok := decide (y^((q-1)/2)%q=1)
    ∃ r out, ChargedSegment eulerTick
      (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
      (.done ok r base ⟨e.reverse++ep,[]⟩) (out++[ok]) (powerBudget n e + (n+2)) := by
  obtain ⟨r,out,_,_,_,_,E⟩ := mounted_euler_history role n q D pa py po pm seen bp ep hq qbig odd nonzero
  exact ⟨r,out,E⟩

private theorem euler_odd_prefix (n q : Nat) (hq : q<2^n) (h4 : q%4=3) :
    ∃ bs : List Bool, (canonicalBits n (q/2)).reverse = bs++[true] ∧
      exponentFold bs 0 = q/4 := by
  cases n with
  | zero => simp only [Nat.pow_zero] at hq; omega
  | succ n =>
    have H : q/4 < 2^n := by
      rw [Nat.pow_succ] at hq
      omega
    have L : low (q/2) = true := by
      unfold low
      exact decide_eq_true (by omega)
    have E : q/2/2 = q/4 := by omega
    refine ⟨(canonicalBits n (q/4)).reverse,?_,?_⟩
    · change (low (q/2)::canonicalBits n (q/2/2)).reverse = _
      rw [L,E,List.reverse_cons]
    · rw [exponent_reverse,Nat.mul_zero,Nat.zero_add,canonical_val _ _ H]

/-- At the actual Euler endpoint for q = 3 mod 4, the two latest
multiplier records are the base and the accumulator before the last
square. The one-check moves only the result cursor. This preserves the
same clock and endpoint, and performs no history read or root write. -/
theorem mounted_euler_odd_prefix_with_spare (role : TapeRoles) (n q D : Nat)
    (pa py po pm seen bp ep : List Bool)
    (hq : q<2^n) (qbig : 2<q) (h4 : q%4=3) (nonzero : D%q ≠ 0) :
    let y := q-D%q
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let ok := decide (y^((q-1)/2)%q=1)
    ∃ (r : CycleFrame) (out earlier : List Bool),
      r.multiplier = ⟨(canonicalBits n y).reverse ++
        (canonicalBits n (y^(q/4)%q)).reverse ++ earlier,[]⟩ ∧
      r.modulus = ⟨pm,(encode n 0 0 q).map Digit.p⟩ ∧
      (selectRoles r.roles r.tapes).t0.rest = [] ∧
      EulerSpareFrame n r ∧
      ChargedSegment eulerTick
        (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
        (.done ok r base ⟨e.reverse++ep,[]⟩) (out++[ok]) (powerBudget n e + (n+2)) := by
  intro y e base ok
  have odd : q%2=1 := by omega
  obtain ⟨pre,E,V⟩ := euler_odd_prefix n q hq h4
  obtain ⟨r,out,M,Q,Z,S,H⟩ :=
    mounted_euler_history role n q D pa py po pm seen bp ep hq qbig odd nonzero
  have P : valueFold q y pre 1 = y^(q/4)%q := by
    have E' := valueFold_pow q y pre 0
    rw [V,Nat.pow_zero,Nat.mod_eq_of_lt (by omega : 1<q)] at E'
    exact E'
  refine ⟨r,out,powerHistory n q y pre 1 seen,?_,Q,Z,S,H⟩
  change r.multiplier = ⟨powerHistory n q y (canonicalBits n (q/2)).reverse 1 seen,[]⟩ at M
  rw [E,powerHistory_append_true,P] at M
  exact M

/-- The original odd-prefix receipt, projected from the same run. -/
theorem mounted_euler_odd_prefix (role : TapeRoles) (n q D : Nat)
    (pa py po pm seen bp ep : List Bool)
    (hq : q<2^n) (qbig : 2<q) (h4 : q%4=3) (nonzero : D%q ≠ 0) :
    let y := q-D%q
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    let ok := decide (y^((q-1)/2)%q=1)
    ∃ (r : CycleFrame) (out earlier : List Bool),
      r.multiplier = ⟨(canonicalBits n y).reverse ++
        (canonicalBits n (y^(q/4)%q)).reverse ++ earlier,[]⟩ ∧
      r.modulus = ⟨pm,(encode n 0 0 q).map Digit.p⟩ ∧
      (selectRoles r.roles r.tapes).t0.rest = [] ∧
      ChargedSegment eulerTick
        (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
        (.done ok r base ⟨e.reverse++ep,[]⟩) (out++[ok]) (powerBudget n e + (n+2)) := by
  obtain ⟨r,out,earlier,M,Q,Z,_,H⟩ :=
    mounted_euler_odd_prefix_with_spare role n q D pa py po pm seen bp ep hq qbig h4 nonzero
  exact ⟨r,out,earlier,M,Q,Z,H⟩

end PrimeFieldTapeLedger.ReducedAddTape.ResultReissue
