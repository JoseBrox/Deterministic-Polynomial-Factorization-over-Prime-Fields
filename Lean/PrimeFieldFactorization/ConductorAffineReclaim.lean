import PrimeFieldFactorization.ConductorFixedScalarTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineReclaim
open ConductorFixedScalarTape (AffineHeld HaltedAffine affineSlot clearAffine affineCost mounted_affine_ready)

inductive Mode where | copy | back | ready
  deriving DecidableEq
structure Work where
  mode : Mode
  roles : TapeRoles
  result : WordHead
  companion : WordHead
  copied : WordHead
  master : WordHead
  modulus : WordHead
  multiplier : WordHead
  left : List Cell
  here : List Cell

private def guide : Cell := .done ⟨⟨false,false,false⟩,false,false⟩

/-- Retire both old live words while copying the persistent root into
what was the blank third data tape. Rewind only the two actual root
heads (master and copy), with a guide written to and cleared from the
existing scratch tape. Old words are archived, not erased. No new
mutable affine tape, width counter, or pointer reset is used. -/
def tick (s : Work) : Work × List Bool :=
  match s.mode with
  | .copy =>
    match s.result.rest,s.companion.rest,s.master.rest,s.copied.rest,s.here with
    | a::as,x::xs,b::bs,[],[] =>
      ({s with
        result := s.result.advance a as
        companion := s.companion.advance x xs
        master := s.master.advance b bs
        copied := ⟨b::s.copied.past,[]⟩
        left := guide::s.left},[])
    | [],[],[],[],[] =>
      match s.left with
      | c::cs => ({s with mode := .back,left := cs,here := [c]},[])
      | _ => (s,[])
    | _,_,_,_,_ => (s,[])
  | .back =>
    match s.here,s.left,s.copied.past,s.master.past with
    | [.start],_,_,_ => ({s with mode := .ready,left := .start::s.left,here := []},[])
    | [.done _],c::cs,b::bs,d::ds =>
      ({s with
        left := cs
        here := [c]
        copied := ⟨bs,b::s.copied.rest⟩
        master := ⟨ds,d::s.master.rest⟩},[])
    | _,_,_,_ => (s,[])
  | .ready => (s,[])

/-- The selected t0 port was lent to powering and is now returned as
its actual consumed-or-unconsumed cursor. Its old frame slot was a hole,
not another live copy. No cell moves at this ownership handoff. -/
def start (old : CycleFrame) (ret root : WordHead) : Work :=
  let t := selectRoles old.roles old.tapes
  ⟨.copy,old.roles,ret,t.t1,t.t2,root,old.modulus,old.multiplier,old.left,old.here⟩

/-- Two cyclic role changes choose (old companion, copied root, old
result); they do not move or replace a tape head. The existing
multiplier head was consumed already and is the next b input port. -/
def issue (s : Work) : CycleFrame :=
  ⟨s.roles.next.next,issuePhysical s.roles ⟨s.result,s.companion,s.copied⟩,
    s.modulus,s.multiplier,s.left,s.here⟩

private def scanAt (s : Work) (a x root : WordHead) (p : List Bool) (l : List Cell) : Work :=
  {s with mode := .copy,result := a,companion := x,master := root,copied := ⟨p,[]⟩,left := l,here := []}

private theorem scan (s : Work) (xs as ys xp ap yp p : List Bool) (l : List Cell)
    (A : as.length=xs.length) (Y : ys.length=xs.length) :
    execute tick xs.length (scanAt s ⟨ap,as⟩ ⟨yp,ys⟩ ⟨xp,xs⟩ p l) =
      (scanAt s ⟨as.reverse++ap,[]⟩ ⟨ys.reverse++yp,[]⟩ ⟨xs.reverse++xp,[]⟩
        (xs.reverse++p) (List.replicate xs.length guide++l),[]) := by
  induction xs generalizing as ys xp ap yp p l with
  | nil =>
    have J : as=[] := List.length_eq_zero_iff.mp A
    have K : ys=[] := List.length_eq_zero_iff.mp Y
    subst as ys
    rfl
  | cons x xs ih =>
    cases as with
    | nil => simp at A
    | cons a as =>
      cases ys with
      | nil => simp at Y
      | cons y ys =>
        have E : tick (scanAt s ⟨ap,a::as⟩ ⟨yp,y::ys⟩ ⟨xp,x::xs⟩ p l) =
          (scanAt s ⟨a::ap,as⟩ ⟨y::yp,ys⟩ ⟨x::xp,xs⟩ (x::p) (guide::l),[]) := rfl
        rw [List.length_cons,execute.eq_2,E]
        change execute tick xs.length (scanAt s ⟨a::ap,as⟩ ⟨y::yp,ys⟩ ⟨x::xp,xs⟩ (x::p) (guide::l)) = _
        rw [ih as ys (x::xp) (a::ap) (y::yp) (x::p) (guide::l) (by simpa using A) (by simpa using Y)]
        simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private def retreat (s : Work) (n : Nat) (m d : WordHead) : Work :=
  match n with
  | 0 => {s with mode := .back,master := m,copied := d,left := [],here := [.start]}
  | k+1 => {s with mode := .back,master := m,copied := d,left := List.replicate k guide++[.start],here := [guide]}

private theorem back (s : Work) (bs mp dp mr dr : List Bool) :
    execute tick (bs.length+1) (retreat s bs.length ⟨bs++mp,mr⟩ ⟨bs++dp,dr⟩) =
      ({s with
        mode := .ready
        master := ⟨mp,bs.reverse++mr⟩
        copied := ⟨dp,bs.reverse++dr⟩
        left := [.start]
        here := []},[]) := by
  induction bs generalizing mr dr with
  | nil => rfl
  | cons b bs ih =>
    have E : tick (retreat s (b::bs).length ⟨(b::bs)++mp,mr⟩ ⟨(b::bs)++dp,dr⟩) =
      (retreat s bs.length ⟨bs++mp,b::mr⟩ ⟨bs++dp,b::dr⟩,[]) := by cases bs <;> rfl
    rw [execute.eq_2,E]
    change execute tick (bs.length+1) (retreat s bs.length ⟨bs++mp,b::mr⟩ ⟨bs++dp,b::dr⟩) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def cost (n : Nat) := (n+1)+(n+1)

private theorem reclaim_words (s : Work) (xs as ys xp ap yp p : List Bool)
    (A : as.length=xs.length) (Y : ys.length=xs.length) :
    execute tick (cost xs.length) (scanAt s ⟨ap,as⟩ ⟨yp,ys⟩ ⟨xp,xs⟩ p [.start]) =
      ({s with
        mode := .ready
        result := ⟨as.reverse++ap,[]⟩
        companion := ⟨ys.reverse++yp,[]⟩
        master := ⟨xp,xs⟩
        copied := ⟨p,xs⟩
        left := [.start]
        here := []},[]) := by
  let r := scanAt s ⟨as.reverse++ap,[]⟩ ⟨ys.reverse++yp,[]⟩ ⟨xs.reverse++xp,[]⟩
    (xs.reverse++p) (List.replicate xs.length guide++[.start])
  have P := scan s xs as ys xp ap yp p [.start] A Y
  have E : tick r=(retreat r xs.length ⟨xs.reverse++xp,[]⟩ ⟨xs.reverse++p,[]⟩,[]) := by
    cases xs with
    | nil => rfl
    | cons x xs => simp only [r,scanAt,tick,retreat,List.length_cons,List.replicate_succ,List.cons_append]
  have B := back r xs.reverse xp p [] []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  rw [show cost xs.length=xs.length+((xs.length+1)+1) by simp [cost]; omega,execute_add,P]
  change execute tick ((xs.length+1)+1) r = _
  rw [execute.eq_2,E]
  exact B

def shell (r : TapeRoles) (n q x : Nat) (pa px po pm seen : List Bool) : CycleFrame :=
  ⟨r,issuePhysical r ⟨⟨pa,[]⟩,⟨px,canonicalBits n x⟩,⟨po,[]⟩⟩,
    ⟨pm,canonicalBits n q⟩,⟨seen,[]⟩,[.start],[]⟩

def Ready (p : CycleFrame) (n q x : Nat) : Prop :=
  ∃ (r : TapeRoles) (pa px po pm seen : List Bool), p=shell r n q x pa px po pm seen

def attach (r : CycleFrame) (a b : WordHead) : CycleFrame :=
  {r with tapes := issuePhysical r.roles {selectRoles r.roles r.tapes with t0 := a},multiplier := b}

/-- The loader now owns both coefficient cursors. The retained frame
therefore contains holes, not copies of either of their old heads. -/
def lend (r : CycleFrame) : CycleFrame :=
  {clearAffine r with multiplier := ⟨[],[]⟩}

theorem attach_lent (r : CycleFrame) (a b : WordHead) : attach (lend r) a b = attach r a b := by
  simp [lend,attach,clearAffine,select_issue]

private theorem eqX (n a x q : Nat) : (encode n a x q).map Digit.x=canonicalBits n a := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqY (n a x q : Nat) : (encode n a x q).map Digit.y=canonicalBits n x := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqQ (n a x q : Nat) : (encode n a x q).map Digit.p=canonicalBits n q := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _

/-- Charged reclaim from the actual affine workspace left by the
existing signed evaluator and the same affine base returned by powering.
The reusable root source is returned untouched. The old a and root
scratch words are archived and all next input ports remain in place. -/
theorem reclaim (old : CycleFrame) (ret root : WordHead) (n q x : Nat)
    (Old : AffineHeld old ret n q) (X : root.rest=canonicalBits n x) :
    ∃ w : Work, w.mode=.ready ∧ w.master=root ∧ Ready (issue w) n q x ∧
      execute tick (cost n) (start old ret root)=(w,[]) := by
  obtain ⟨f,⟨r,a,y,pa,py,po,pm,seen,_,_,V⟩,J,K⟩ := Old
  rw [V] at J K
  let s : Work := ⟨.copy,r,ret,⟨py,canonicalBits n y⟩,⟨po,[]⟩,root,⟨pm,canonicalBits n q⟩,
    ⟨seen,[]⟩,[.start],[]⟩
  have AK : ret=⟨pa,canonicalBits n a⟩ := by simpa only [affineSlot,cycleFrameAt,select_issue,eqX] using K
  have R : start old ret root=s := by simp only [start,J,clearAffine,cycleFrameAt,select_issue,eqY,eqQ,s]
  let d : Work := {s with
    mode := .ready
    result := ⟨ret.rest.reverse++ret.past,[]⟩
    companion := ⟨(canonicalBits n y).reverse++py,[]⟩
    master := root
    copied := ⟨po,root.rest⟩
    left := [.start]
    here := []}
  have W : root.rest.length=n := by simp [X,canonicalBits,encode_length]
  have A : ret.rest.length=n := by simp [AK,canonicalBits,encode_length]
  have P := reclaim_words s root.rest ret.rest (canonicalBits n y) root.past ret.past py po
    (A.trans W.symm) (by simp [W,canonicalBits,encode_length])
  rw [W] at P
  refine ⟨d,rfl,rfl,?_,?_⟩
  · refine ⟨r.next.next,(canonicalBits n y).reverse++py,po,ret.rest.reverse++ret.past,pm,seen,?_⟩
    simp only [issue,d,s,shell,X]
    cases r <;> rfl
  · rw [R]
    cases ret
    cases root
    exact P

/-- Form the original affine multiplier boundary from the *same* two
prepared coefficient ports. Their explicit pasts prove they are not
silently remounted on fresh tapes. The supplied words can be the two
new writes of the tagged loader; this theorem does not perform those writes. -/
theorem attached (f : CycleFrame) (a b : WordHead) (n q A B x : Nat)
    (R : Ready f n q x) (AP : a.past=(affineSlot f).past) (BP : b.past=f.multiplier.past)
    (AR : a.rest=canonicalBits n A) (BR : b.rest=canonicalBits n B)
    (hq : q<2^n) (ha : A<q) (hb : B<q) (hx : x<q) :
    ∃ r out, (affineSlot r).rest=canonicalBits n ((A+x*B)%q) ∧ HaltedAffine r n q ∧
      ChargedSegment multiplierTick (.boundary (attach f a b)) (.halted r) out (affineCost n) := by
  obtain ⟨roles,pa,px,po,pm,seen,F⟩ := R
  rw [F] at AP BP
  have AX : a.past=pa := by simpa only [shell,affineSlot,select_issue] using AP
  have BX : b.past=seen := BP
  have a' : a=⟨pa,canonicalBits n A⟩ := by
    cases a with
    | mk p w =>
      change p=pa at AX
      change w=canonicalBits n A at AR
      rw [AX,AR]
  have b' : b=⟨seen,canonicalBits n B⟩ := by
    cases b with
    | mk p w =>
      change p=seen at BX
      change w=canonicalBits n B at BR
      rw [BX,BR]
  have E : attach f a b=cycleFrameAt roles n A x q pa px po pm seen (canonicalBits n B) := by
    rw [F,a',b']
    simp [attach,shell,cycleFrameAt,select_issue,eqX,eqY,eqQ]
  obtain ⟨r,V,L,k,C,out,K⟩ := mounted_affine_ready roles n q A B x pa px po pm seen hq ha hb hx
  exact ⟨r,out,V,L,⟨k,C,by rw [E]; exact K⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineReclaim
