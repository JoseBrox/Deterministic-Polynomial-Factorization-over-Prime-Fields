import FactorizationAlgebra.PublicHigherDerivativeTrim

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open Polynomial

inductive DiffMode where
  | forward (borrow carry : Bool) | back (correct : Bool) | replay | done | bad

structure Diff where
  mode : DiffMode
  target : PackedHead
  divisor : PackedHead
  modulus : WordHead
  scratch : WordHead

structure Column where
  lo : Bool
  hi : Bool
  borrow : Bool
  carry : Bool

def column (x y p b c : Bool) : Column :=
  let d := xor3 x y b
  ⟨d,xor3 d p c,borrowOut x y b,carryOut d p c⟩

/-- Subtract one physically aligned packed coefficient modulo p. Store
the uncorrected difference in the writable scaled-dividend row and the
candidate after addition of p on the actual scratch. At the delimiter
the final borrow chooses the bits during rewind, clearing scratch.
The original divisor is read, never overwritten. -/
def diffTick (s : Diff) : Diff × List Bool :=
  match s.mode with
  | .forward b c =>
    match s.target.rest,s.divisor.rest,s.modulus.rest,s.scratch.rest with
    | .data x::xs,.data y::ys,p::ps,[] =>
      let a := column x y p b c
      (⟨.forward a.borrow a.carry,
        ⟨.data a.lo::s.target.past,xs⟩,⟨.data y::s.divisor.past,ys⟩,
        s.modulus.advance p ps,s.scratch.advance a.hi []⟩,[])
    | .sep::_,.sep::ys,[],[] => ({s with mode := .back b,divisor := ⟨.sep::s.divisor.past,ys⟩},[])
    | _,_,_,_ => ({s with mode := .bad},[])
  | .back use =>
    match s.modulus.past,s.target.past,s.scratch.past,s.scratch.rest with
    | [],_,_,[] => ({s with mode := .replay},[])
    | p::ps,.data l::ls,h::hs,[] =>
      (⟨.back use,⟨ls,.data (if use then h else l)::s.target.rest⟩,s.divisor,
        ⟨ps,p::s.modulus.rest⟩,⟨hs,[]⟩⟩,[])
    | _,_,_,_ => ({s with mode := .bad},[])
  | .replay =>
    match s.target.rest with
    | .data b::bs => ({s with target := ⟨.data b::s.target.past,bs⟩},[])
    | .sep::bs => ({s with mode := .done,target := ⟨.sep::s.target.past,bs⟩},[])
    | [] => ({s with mode := .bad},[])
  | .done | .bad => (s,[])

structure Digits where
  lo : List Bool
  hi : List Bool
  borrow : Bool
  carry : Bool

private def scan : List Bool → List Bool → List Bool → Bool → Bool → Digits
  | x::xs,y::ys,p::ps,b,c =>
    let a := column x y p b c
    let r := scan xs ys ps a.borrow a.carry
    ⟨a.lo::r.lo,a.hi::r.hi,r.borrow,r.carry⟩
  | _,_,_,b,c => ⟨[],[],b,c⟩

private theorem arithmetic (xs ys ps : List Bool) (xy : xs.length=ys.length) (xp : xs.length=ps.length)
    (b c : Bool) :
    let d := scan xs ys ps b c
    d.lo.length=xs.length ∧ d.hi.length=xs.length ∧
    represented id d.lo+represented id ys+bitN b=represented id xs+2^xs.length*bitN d.borrow ∧
    represented id d.hi+2^xs.length*bitN d.carry=represented id d.lo+represented id ps+bitN c := by
  induction xs generalizing ys ps b c with
  | nil => cases ys <;> cases ps <;> simp_all [scan,represented]
  | cons x xs ih =>
    cases ys with
    | nil => simp at xy
    | cons y ys =>
      cases ps with
      | nil => simp at xp
      | cons p ps =>
        let a := column x y p b c
        obtain ⟨L,H,A,B⟩ := ih ys ps (Nat.succ.inj xy) (Nat.succ.inj xp) a.borrow a.carry
        have C : bitN a.lo+bitN y+bitN b=bitN x+2*bitN a.borrow := by
          cases x <;> cases y <;> cases p <;> cases b <;> cases c <;> decide
        have D : bitN a.hi+2*bitN a.carry=bitN a.lo+bitN p+bitN c := by
          cases x <;> cases y <;> cases p <;> cases b <;> cases c <;> decide
        simp only [scan,represented,id_eq,List.length_cons,Nat.pow_succ]
        refine ⟨by rw [L],by rw [H],?_,?_⟩
        · rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
          change bitN a.lo + 2*represented id (scan xs ys ps a.borrow a.carry).lo +
            (bitN y+2*represented id ys)+bitN b =
            bitN x+2*represented id xs+2*(2^xs.length*bitN (scan xs ys ps a.borrow a.carry).borrow)
          omega
        · rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
          change bitN a.hi+2*represented id (scan xs ys ps a.borrow a.carry).hi+
            2*(2^xs.length*bitN (scan xs ys ps a.borrow a.carry).carry) =
            bitN a.lo+2*represented id (scan xs ys ps a.borrow a.carry).lo+
            (bitN p+2*represented id ps)+bitN c
          omega

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length=n := canonicalBits_length n a

def subValue (p x y : Nat) := (x+p-y)%p

private theorem chosen_bits (w p x y : Nat) (hp : 0<p) (fit : p<2^w) (hx : x<p) (hy : y<p) :
    let d := scan (canonicalBits w x) (canonicalBits w y) (canonicalBits w p) false false
    (if d.borrow then d.hi else d.lo)=canonicalBits w (subValue p x y) := by
  let xs := canonicalBits w x
  let ys := canonicalBits w y
  let ps := canonicalBits w p
  let d := scan xs ys ps false false
  obtain ⟨L,H,A,B⟩ := arithmetic xs ys ps (by rw [canonical_len,canonical_len]) (by rw [canonical_len,canonical_len]) false false
  change d.lo.length=xs.length at L
  change d.hi.length=xs.length at H
  change represented id d.lo+represented id ys+0=represented id xs+2^xs.length*bitN d.borrow at A
  change represented id d.hi+2^xs.length*bitN d.carry=represented id d.lo+represented id ps+0 at B
  rw [canonical_len] at L H
  rw [readCanonicalBits _ _ (by omega : y<2^w),readCanonicalBits _ _ (by omega : x<2^w),canonical_len] at A
  rw [readCanonicalBits _ _ fit,canonical_len] at B
  have B0 := represented_lt id d.lo
  have B1 := represented_lt id d.hi
  rw [L] at B0
  rw [H] at B1
  have qfit : subValue p x y < 2^w := (Nat.mod_lt _ hp).trans fit
  change (if d.borrow then d.hi else d.lo)=canonicalBits w (subValue p x y)
  cases E : d.borrow with
  | false =>
    rw [E] at A
    change represented id d.lo+y+0=x+2^w*0 at A
    have v : subValue p x y=x-y := by
      unfold subValue
      have F : x+p-y=(x-y)+p := by omega
      rw [F,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x-y<p)]
    simp only [Bool.false_eq_true,ite_false,v]
    apply sameBits (L.trans (canonical_len _ _).symm)
    rw [readCanonicalBits _ _ (by omega)]
    omega
  | true =>
    rw [E] at A
    change represented id d.lo+y+0=x+2^w*1 at A
    have C : d.carry=true := by
      cases Q : d.carry
      · rw [Q] at B
        change represented id d.hi+2^w*0=represented id d.lo+p+0 at B
        omega
      · rfl
    rw [C] at B
    change represented id d.hi+2^w*1=represented id d.lo+p+0 at B
    have v : subValue p x y=x+p-y := by unfold subValue; exact Nat.mod_eq_of_lt (by omega)
    simp only [ite_true,v]
    apply sameBits (H.trans (canonical_len _ _).symm)
    rw [readCanonicalBits _ _ (by omega)]
    omega

private theorem joinRun {S : Type} {step : S→S×List Bool} {s m z : S} {a b : Nat}
    (H : execute step a s=(m,[])) (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]

private theorem differWalk (xs ys ps : List Bool) (xy : xs.length=ys.length) (xp : xs.length=ps.length)
    (b c : Bool) (lp rp lu ru : List PackedCell) (mp sp : List Bool) :
    let d := scan xs ys ps b c
    execute diffTick xs.length
      ⟨.forward b c,⟨lp,packet xs++lu⟩,⟨rp,packet ys++ru⟩,⟨mp,ps⟩,⟨sp,[]⟩⟩ =
      (⟨.forward d.borrow d.carry,⟨d.lo.reverse.map PackedCell.data++lp,.sep::lu⟩,
        ⟨ys.reverse.map PackedCell.data++rp,.sep::ru⟩,⟨ps.reverse++mp,[]⟩,⟨d.hi.reverse++sp,[]⟩⟩,[]) := by
  induction xs generalizing ys ps b c lp rp mp sp with
  | nil => cases ys <;> cases ps <;> simp_all [scan,packet,execute]
  | cons x xs ih =>
    cases ys with
    | nil => simp at xy
    | cons y ys =>
      cases ps with
      | nil => simp at xp
      | cons p ps =>
        rw [List.length_cons,execute.eq_2]
        let a := column x y p b c
        have K := ih ys ps (Nat.succ.inj xy) (Nat.succ.inj xp) a.borrow a.carry
          (.data a.lo::lp) (.data y::rp) (p::mp) (a.hi::sp)
        simp only [packet,List.append_assoc,List.cons_append,List.nil_append] at K
        simp [packet,diffTick,WordHead.advance,a,K,scan,List.reverse_cons,List.append_assoc]

private theorem differBack (ps ls hs : List Bool) (pl : ps.length=ls.length) (ph : ps.length=hs.length)
    (correct : Bool) (lp lu : List PackedCell) (divisor : PackedHead) (mp hist : List Bool) :
    execute diffTick (ps.length+1)
      ⟨.back correct,⟨ls.map PackedCell.data++lp,lu⟩,divisor,⟨ps,mp⟩,⟨hs++hist,[]⟩⟩ =
      (⟨.replay,⟨lp,(if correct then hs else ls).reverse.map PackedCell.data++lu⟩,
        divisor,⟨[],ps.reverse++mp⟩,⟨hist,[]⟩⟩,[]) := by
  induction ps generalizing ls hs lu mp with
  | nil =>
    cases ls <;> cases hs <;> cases correct <;> simp_all [execute,diffTick]
  | cons p ps ih =>
    cases ls with
    | nil => simp at pl
    | cons x ls =>
      cases hs with
      | nil => simp at ph
      | cons y hs =>
        rw [List.length_cons,execute.eq_2]
        simp only [List.map_cons,List.cons_append,diffTick,List.nil_append,ih ls hs (Nat.succ.inj pl) (Nat.succ.inj ph)]
        cases correct <;> simp [List.reverse_cons,List.append_assoc]

private theorem replayRow (xs : List Bool) (l r : List PackedCell) (divisor : PackedHead) (p h : WordHead) :
    execute diffTick (xs.length+1) ⟨.replay,⟨l,packet xs++r⟩,divisor,p,h⟩ =
      (⟨.done,⟨(packet xs).reverse++l,r⟩,divisor,p,h⟩,[]) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    have K := ih (.data x::l)
    simp only [packet,List.append_assoc,List.cons_append,List.nil_append] at K
    simp [packet,diffTick,K,List.reverse_cons,List.reverse_append,List.append_assoc]

def diffCost (w : Nat) := w+1+(w+1)+(w+1)

/-- The scaled dividend row is physically overwritten by its actual
modular difference; the next original divisor row remains unread and
both the live ruler and the original scratch history return exactly. -/
theorem diff_exact (w p x y : Nat) (hp : 0<p) (fit : p<2^w) (hx : x<p) (hy : y<p)
    (lp lu gp gu : List PackedCell) (hist : List Bool) :
    execute diffTick (diffCost w)
      ⟨.forward false false,⟨lp,packet (canonicalBits w x)++lu⟩,⟨gp,packet (canonicalBits w y)++gu⟩,
        ⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩ =
      (⟨.done,⟨(packet (canonicalBits w (subValue p x y))).reverse++lp,lu⟩,
        ⟨(packet (canonicalBits w y)).reverse++gp,gu⟩,⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩,[]) := by
  let xs := canonicalBits w x
  let ys := canonicalBits w y
  let ps := canonicalBits w p
  let ds := scan xs ys ps false false
  let zs := canonicalBits w (subValue p x y)
  have xl : xs.length=w := canonical_len _ _
  have yl : ys.length=w := canonical_len _ _
  have pl : ps.length=w := canonical_len _ _
  have zl : zs.length=w := canonical_len _ _
  obtain ⟨dl,dh,_,_⟩ := arithmetic xs ys ps (xl.trans yl.symm) (xl.trans pl.symm) false false
  have dl' : ds.lo.length=w := dl.trans xl
  have dh' : ds.hi.length=w := dh.trans xl
  have Z : (if ds.borrow then ds.hi else ds.lo)=zs := chosen_bits w p x y hp fit hx hy
  have E := differWalk xs ys ps (xl.trans yl.symm) (xl.trans pl.symm) false false lp gp lu gu [] hist
  simp only [xl,List.append_nil] at E
  let g : PackedHead := ⟨(packet ys).reverse++gp,gu⟩
  have S : diffTick
      ⟨.forward ds.borrow ds.carry,⟨ds.lo.reverse.map PackedCell.data++lp,.sep::lu⟩,
        ⟨ys.reverse.map PackedCell.data++gp,.sep::gu⟩,⟨ps.reverse,[]⟩,⟨ds.hi.reverse++hist,[]⟩⟩ =
      (⟨.back ds.borrow,⟨ds.lo.reverse.map PackedCell.data++lp,.sep::lu⟩,g,⟨ps.reverse,[]⟩,⟨ds.hi.reverse++hist,[]⟩⟩,[]) := by
    simp [diffTick,g,packet,List.reverse_append,List.map_reverse]
  have F : (if ds.borrow then ds.hi.reverse else ds.lo.reverse).reverse = zs := by
    cases C : ds.borrow <;> simpa only [C,Bool.false_eq_true,ite_true,ite_false,List.reverse_reverse] using Z
  have B := differBack ps.reverse ds.lo.reverse ds.hi.reverse
    (by rw [List.length_reverse,List.length_reverse,pl,dl'])
    (by rw [List.length_reverse,List.length_reverse,pl,dh']) ds.borrow lp (.sep::lu) g [] hist
  simp only [List.length_reverse,pl,List.reverse_reverse,List.append_nil,F] at B
  have R := replayRow zs lp lu g ⟨[],ps⟩ ⟨hist,[]⟩
  simp only [zl] at R
  have B' : execute diffTick (w+1)
      ⟨.back ds.borrow,⟨ds.lo.reverse.map PackedCell.data++lp,.sep::lu⟩,g,⟨ps.reverse,[]⟩,⟨ds.hi.reverse++hist,[]⟩⟩ =
      (⟨.replay,⟨lp,packet zs++lu⟩,g,⟨[],ps⟩,⟨hist,[]⟩⟩,[]) := by simpa [packet] using B
  rw [show diffCost w=(w+1)+(w+1)+(w+1) by rfl]
  exact joinRun (joinRun (joinRun E (single S)) B') R

inductive AlignMode where | seekTarget | seekDivisor | retreat | ready | bad

structure Align where
  mode : AlignMode
  target : PackedHead
  divisor : PackedHead

/-- Seek the two actual terminals, then retreat together only until
the divisor returns to its first occupied cell. The target offset
is physical; no stored degree, integer subtraction or table is used. -/
def alignTick (s : Align) : Align × List Bool :=
  match s.mode with
  | .seekTarget =>
    match s.target.rest with
    | c::cs => ({s with target := ⟨c::s.target.past,cs⟩},[])
    | [] => ({s with mode := .seekDivisor},[])
  | .seekDivisor =>
    match s.divisor.rest with
    | c::cs => ({s with divisor := ⟨c::s.divisor.past,cs⟩},[])
    | [] => ({s with mode := .retreat},[])
  | .retreat =>
    match s.target.past,s.divisor.past with
    | _,[] => ({s with mode := .ready},[])
    | c::cs,d::ds => (⟨.retreat,⟨cs,c::s.target.rest⟩,⟨ds,d::s.divisor.rest⟩⟩,[])
    | [],_::_ => ({s with mode := .bad},[])
  | .ready | .bad => (s,[])

private theorem scanTarget (l r : List PackedCell) (g : PackedHead) :
    execute alignTick (r.length+1) ⟨.seekTarget,⟨l,r⟩,g⟩ =
      (⟨.seekDivisor,⟨r.reverse++l,[]⟩,g⟩,[]) := by
  induction r generalizing l with
  | nil => rfl
  | cons c r ih =>
    rw [List.length_cons,execute.eq_2]
    simp [alignTick,ih,List.reverse_cons,List.append_assoc]

private theorem scanDivisor (l r : List PackedCell) (g : PackedHead) :
    execute alignTick (r.length+1) ⟨.seekDivisor,g,⟨l,r⟩⟩ =
      (⟨.retreat,g,⟨r.reverse++l,[]⟩⟩,[]) := by
  induction r generalizing l with
  | nil => rfl
  | cons c r ih =>
    rw [List.length_cons,execute.eq_2]
    simp [alignTick,ih,List.reverse_cons,List.append_assoc]

private theorem retreat (t g past rt rg : List PackedCell) (e : t.length=g.length) :
    execute alignTick (g.length+1) ⟨.retreat,⟨t++past,rt⟩,⟨g,rg⟩⟩ =
      (⟨.ready,⟨past,t.reverse++rt⟩,⟨[],g.reverse++rg⟩⟩,[]) := by
  induction g generalizing t rt rg with
  | nil =>
    cases t
    · rfl
    · simp at e
  | cons d ds ih =>
    cases t with
    | nil => simp at e
    | cons c cs =>
      rw [List.length_cons,execute.eq_2]
      simp only [List.cons_append,alignTick,ih cs _ _ (Nat.succ.inj e),List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

def alignCost (nx ng : Nat) := (nx+1)+(ng+1)+(ng+1)

theorem align_exact (early high divisor : List PackedCell) (L : high.length=divisor.length) :
    execute alignTick (alignCost (early++high).length divisor.length)
      ⟨.seekTarget,⟨[],early++high⟩,⟨[],divisor⟩⟩ =
      (⟨.ready,⟨early.reverse,high⟩,⟨[],divisor⟩⟩,[]) := by
  have a := scanTarget [] (early++high) ⟨[],divisor⟩
  have b := scanDivisor [] divisor ⟨high.reverse++early.reverse,[]⟩
  have c := retreat high.reverse divisor.reverse early.reverse [] [] (by simpa using L)
  simp only [List.reverse_append,List.append_nil] at a b
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at c
  exact joinRun (joinRun a b) c

structure Ports where
  target : PackedHead
  divisor : PackedHead
  ruler : WordHead
  scratch : WordHead

inductive State where
  | aligning (s : Align) (ruler scratch : WordHead)
  | next (s : Ports)
  | difference (s : Diff)
  | rewindTarget (s : Ports)
  | rewindDivisor (s : Ports)
  | done (s : Ports)
  | bad (s : Ports)

def ports (s : Diff) : Ports := ⟨s.target,s.divisor,s.modulus,s.scratch⟩

private def alignReady (s : Align) : Option Align :=
  match s.mode with
  | .ready => some s
  | _ => none

private def diffReady (s : Diff) : Option Diff :=
  match s.mode with
  | .done => some s
  | _ => none

def tick : State → State × List Bool
  | .aligning s ruler scratch =>
    match alignReady s with
    | some a => (.next ⟨a.target,a.divisor,ruler,scratch⟩,[])
    | none => let a := alignTick s; (.aligning a.1 ruler scratch,a.2)
  | .next s =>
    match s.target.rest,s.divisor.rest with
    | [],[] => (.rewindTarget s,[])
    | _::_,_::_ => (.difference ⟨.forward false false,s.target,s.divisor,s.ruler,s.scratch⟩,[])
    | _,_ => (.bad s,[])
  | .difference s =>
    match diffReady s with
    | some a => (.next (ports a),[])
    | none => let a := diffTick s; (.difference a.1,a.2)
  | .rewindTarget s =>
    match s.target.past with
    | [] => (.rewindDivisor s,[])
    | c::cs => (.rewindTarget {s with target := ⟨cs,c::s.target.rest⟩},[])
  | .rewindDivisor s =>
    match s.divisor.past with
    | [] => (.done s,[])
    | c::cs => (.rewindDivisor {s with divisor := ⟨cs,c::s.divisor.rest⟩},[])
  | s@(.done _) | s@(.bad _) => (s,[])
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
      exact ⟨1,by omega,single (stop _ v Q)⟩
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
        have eq := Prod.mk.inj H
        rcases eq with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,single (stop s v Q)⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩


private theorem throughAlign (s z : Align) (p h : WordHead) (t : Nat)
    (H : execute alignTick t s=(z,[])) (D : z.mode=.ready) :
    ChargedSegment tick (.aligning s p h) (.next ⟨z.target,z.divisor,p,h⟩) [] (t+1) := by
  have E : alignReady z=some z := by simp [alignReady,D]
  apply reaches alignTick tick alignReady (fun a => .aligning a p h) (fun a => .next ⟨a.target,a.divisor,p,h⟩)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.mode=.ready := by cases H : s.mode <;> simp only [alignReady,H,reduceCtorEq] at h; rfl
    simp [alignTick,d]

private theorem throughDifference (s z : Diff) (t : Nat)
    (H : execute diffTick t s=(z,[])) (D : z.mode=.done) :
    ChargedSegment tick (.difference s) (.next (ports z)) [] (t+1) := by
  have E : diffReady z=some z := by simp [diffReady,D]
  apply reaches diffTick tick diffReady State.difference (fun z => .next (ports z))
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.mode=.done := by cases H : s.mode <;> simp only [diffReady,H,reduceCtorEq] at h; rfl
    simp [diffTick,d]

open PublicHigherNormalizeRows (packets packets_length)

def zipSub (p : Nat) := List.zipWith (subValue p)

theorem diff_stream (w p : Nat) (xs ys : List Nat) (L : xs.length=ys.length)
    (hp : 0<p) (fit : p<2^w) (hx : ∀ a ∈ xs, a<p) (hy : ∀ b ∈ ys, b<p)
    (lp lu gp gu : List PackedCell) (hist : List Bool) :
    ChargedSegment tick
      (.next ⟨⟨lp,packets w xs++lu⟩,⟨gp,packets w ys++gu⟩,⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩)
      (.next ⟨⟨(packets w (zipSub p xs ys)).reverse++lp,lu⟩,⟨(packets w ys).reverse++gp,gu⟩,
        ⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩) []
      (xs.length*(1+(diffCost w+1))) := by
  induction xs generalizing ys lp gp with
  | nil =>
    cases ys with
    | nil => exact ⟨0,by simp,rfl⟩
    | cons b ys => simp at L
  | cons a xs ih =>
    cases ys with
    | nil => simp at L
    | cons b ys =>
      let as := canonicalBits w a
      let bs := canonicalBits w b
      let zs := canonicalBits w (subValue p a b)
      let A : Diff := ⟨.forward false false,⟨lp,packet as++(packets w xs++lu)⟩,
        ⟨gp,packet bs++(packets w ys++gu)⟩,⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩
      let B : Diff := ⟨.done,⟨(packet zs).reverse++lp,packets w xs++lu⟩,
        ⟨(packet bs).reverse++gp,packets w ys++gu⟩,⟨[],canonicalBits w p⟩,⟨hist,[]⟩⟩
      have W : execute diffTick (diffCost w) A=(B,[]) :=
        diff_exact w p a b hp fit (hx a (by simp)) (hy b (by simp)) lp (packets w xs++lu) gp (packets w ys++gu) hist
      have C : tick (.next (ports A))=(.difference A,[]) := by
        cases e : as <;> cases f : bs <;> simp [tick,ports,A,e,f,packet]
      have D := throughDifference A B _ W rfl
      have S : ChargedSegment tick (.next (ports A)) (.difference A) [] 1 :=
        ⟨1,Nat.le_refl _,single C⟩
      have T := ih ys (Nat.succ.inj L) (fun c h => hx c (by simp [h])) (fun c h => hy c (by simp [h]))
        ((packet zs).reverse++lp) ((packet bs).reverse++gp)
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*(1+(diffCost w+1)))]
      simpa [ports,A,B,as,bs,zs,packets,zipSub,List.reverse_append,List.append_assoc] using (S.join D).join T

private theorem rewindX (s : Ports) (l r : List PackedCell) :
    execute tick (l.length+1) (.rewindTarget {s with target := ⟨l,r⟩}) =
      (.rewindDivisor {s with target := ⟨[],l.reverse++r⟩},[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,ih,List.reverse_cons,List.append_assoc]

private theorem rewindY (s : Ports) (l r : List PackedCell) :
    execute tick (l.length+1) (.rewindDivisor {s with divisor := ⟨l,r⟩}) =
      (.done {s with divisor := ⟨[],l.reverse++r⟩},[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,ih,List.reverse_cons,List.append_assoc]

def cancelCost (w nx ng count : Nat) :=
  (alignCost nx ng+1)+count*(1+(diffCost w+1))+1+(nx+1)+(ng+1)

/-- Full physical suffix cancellation once the work lane carries the
scaled dividend. This theorem does not claim that preparing that work
lane, or capturing and multiplying by b, is free. The earlier unpaired
rows are left unchanged and the actual divisor is returned exactly. -/
theorem cancel_scaled (w p : Nat) (low high gs : List Nat) (L : high.length=gs.length)
    (hp : 0<p) (fit : p<2^w) (hx : ∀ a ∈ high, a<p) (hy : ∀ b ∈ gs, b<p) (hist : List Bool) :
    let a := packets w (low++high)
    let g := packets w gs
    let r := packets w (low++zipSub p high gs)
    let ruler : WordHead := ⟨[],canonicalBits w p⟩
    let scratch : WordHead := ⟨hist,[]⟩
    ChargedSegment tick (.aligning ⟨.seekTarget,⟨[],a⟩,⟨[],g⟩⟩ ruler scratch)
      (.done ⟨⟨[],r⟩,⟨[],g⟩,ruler,scratch⟩) [] (cancelCost w a.length g.length gs.length) := by
  let early := packets w low
  let hs := packets w high
  let g := packets w gs
  let r := early++packets w (zipSub p high gs)
  let ruler : WordHead := ⟨[],canonicalBits w p⟩
  let scratch : WordHead := ⟨hist,[]⟩
  have E : hs.length=g.length := by simp only [hs,g,packets_length,L]
  have A := throughAlign ⟨.seekTarget,⟨[],early++hs⟩,⟨[],g⟩⟩ ⟨.ready,⟨early.reverse,hs⟩,⟨[],g⟩⟩
    ruler scratch _ (align_exact early hs g E) rfl
  have B := diff_stream w p high gs L hp fit hx hy early.reverse [] [] [] hist
  simp only [List.append_nil,← List.reverse_append,L] at B
  let endP : Ports := ⟨⟨r.reverse,[]⟩,⟨g.reverse,[]⟩,ruler,scratch⟩
  have C : ChargedSegment tick (.next endP) (.rewindTarget endP) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have X := rewindX endP r.reverse []
  have Y := rewindY {endP with target := ⟨[],r⟩} g.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at X Y
  have R : r.length=(early++hs).length := by
    have F : (zipSub p high gs).length=high.length := by simp [zipSub,L]
    simp only [r,hs,List.length_append,packets_length,F]
  rw [R] at X
  have D : ChargedSegment tick (.rewindTarget endP) (.rewindDivisor {endP with target := ⟨[],r⟩}) []
    ((early++hs).length+1) := ⟨_,Nat.le_refl _,X⟩
  have M : ChargedSegment tick (.rewindDivisor {endP with target := ⟨[],r⟩})
    (.done ⟨⟨[],r⟩,⟨[],g⟩,ruler,scratch⟩) [] (g.length+1) := ⟨_,Nat.le_refl _,by simpa [endP] using Y⟩
  have ab := A.join B
  have Final := (((ab.join C).join D).join M)
  simpa [cancelCost,early,hs,g,r,packets,List.flatMap_append,List.append_assoc] using Final

section Algebra

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicNonmonicPowerIngress.mountedWidth p

private theorem paddedPackets (xs : List (ZMod p)) :
    packets (mountedWidth p) (xs.map ZMod.val)=paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change packet (canonicalBits (mountedWidth p) a.val)++packets (mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord a++[false])++paddedCoefficients xs
    rw [ih]
    simp only [mountedWidth,PublicNonmonicPowerIngress.padded_word]

private theorem widthFits (p : Nat) : p<2^mountedWidth p := by
  unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p≤2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem sub_val (a b : ZMod p) : subValue p a.val b.val=(a-b).val := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hp := (Fact.out : p.Prime).pos
  have H := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val+p-b.val) hp)
  have E : ((a.val+p-b.val : Nat) : ZMod p)=a-b := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  unfold subValue
  rw [← H,ZMod.natCast_mod,E]

private theorem mapped_diff (xs ys : List (ZMod p)) :
    zipSub p (xs.map ZMod.val) (ys.map ZMod.val) = (xs.zipWith (· - ·) ys).map ZMod.val := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih => cases ys <;> simp [zipSub,sub_val]

theorem cancel_padded (low high gs : List (ZMod p)) (L : high.length=gs.length) (hist : List Bool) :
    let a := paddedCoefficients (low++high)
    let g := paddedCoefficients gs
    let r := paddedCoefficients (low++high.zipWith (· - ·) gs)
    let ruler : WordHead := ⟨[],canonicalBits (mountedWidth p) p⟩
    let scratch : WordHead := ⟨hist,[]⟩
    ChargedSegment tick (.aligning ⟨.seekTarget,⟨[],a⟩,⟨[],g⟩⟩ ruler scratch)
      (.done ⟨⟨[],r⟩,⟨[],g⟩,ruler,scratch⟩) [] (cancelCost (mountedWidth p) a.length g.length gs.length) := by
  have hval (xs : List (ZMod p)) : ∀ a ∈ xs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt b
  have T := cancel_scaled (mountedWidth p) p (low.map ZMod.val) (high.map ZMod.val) (gs.map ZMod.val)
    (by simpa using L) (Fact.out : p.Prime).pos (widthFits p) (hval high) (hval gs) hist
  simpa only [mapped_diff,← List.map_append,paddedPackets,List.length_map] using T

private theorem dense_append (xs ys : List (ZMod p)) :
    ofDense (xs++ys)=ofDense xs+X^xs.length*ofDense ys := by
  ext j
  rw [coeff_add,coeff_X_pow_mul']
  by_cases L : xs.length ≤ j
  · rw [ite_eq_left L]
    change (xs++ys)[j]?.getD 0 = xs[j]?.getD 0 + ys[j-xs.length]?.getD 0
    rw [List.getElem?_append_right L,List.getElem?_eq_none L,Option.getD_none,zero_add]
  · rw [ite_eq_right L,add_zero]
    change (xs++ys)[j]?.getD 0=xs[j]?.getD 0
    rw [List.getElem?_append_left (by omega)]

private theorem dense_zip_sub (xs ys : List (ZMod p)) (L : xs.length=ys.length) :
    ofDense (xs.zipWith (· - ·) ys)=ofDense xs-ofDense ys := by
  ext j
  rw [coeff_sub]
  change (xs.zipWith (· - ·) ys)[j]?.getD 0=xs[j]?.getD 0-ys[j]?.getD 0
  rw [List.getElem?_zipWith]
  by_cases H : j<xs.length
  · rw [List.getElem?_eq_getElem H,List.getElem?_eq_getElem (by omega : j<ys.length)]
    rfl
  · rw [List.getElem?_eq_none (by omega : xs.length≤j),List.getElem?_eq_none (by omega : ys.length≤j)]
    simp

theorem affine_update (low high gs : List (ZMod p)) (L : high.length=gs.length) :
    ofDense (low++high.zipWith (· - ·) gs)=ofDense (low++high)-X^low.length*ofDense gs := by
  rw [dense_append,dense_append,dense_zip_sub _ _ L,mul_sub]
  abel

theorem normalized_gcd_preserved (H G : (ZMod p)[X]) (b : ZMod p) (hb : b≠0) (k : Nat) :
    normalize (EuclideanDomain.gcd G (H*C b-X^k*G))=normalize (EuclideanDomain.gcd H G) := by
  let R := H*C b-X^k*G
  let u := EuclideanDomain.gcd G R
  let v := EuclideanDomain.gcd H G
  have ug : u ∣ G := EuclideanDomain.gcd_dvd_left _ _
  have ur : u ∣ R := EuclideanDomain.gcd_dvd_right _ _
  have vh : v ∣ H := EuclideanDomain.gcd_dvd_left _ _
  have vg : v ∣ G := EuclideanDomain.gcd_dvd_right _ _
  apply normalize_eq_normalize
  · change u ∣ v
    apply EuclideanDomain.dvd_gcd _ ug
    have hu := dvd_mul_of_dvd_left (dvd_add ur (dvd_mul_of_dvd_right ug (X^k))) (C b⁻¹)
    have E : (R+X^k*G)*C b⁻¹=H := by
      dsimp [R]
      rw [sub_add_cancel,mul_assoc,← C_mul,mul_inv_cancel₀ hb,map_one,mul_one]
    rw [E] at hu
    exact hu
  · change v ∣ u
    apply EuclideanDomain.dvd_gcd vg
    exact dvd_sub (dvd_mul_of_dvd_left vh (C b)) (dvd_mul_of_dvd_right vg (X^k))

theorem leading_drops {H G : (ZMod p)[X]} (HM : H.Monic) (pos : 0<H.natDegree)
    (L : G.natDegree≤H.natDegree) :
    (H*C G.leadingCoeff-X^(H.natDegree-G.natDegree)*G).natDegree < H.natDegree := by
  let n := H.natDegree
  let j := G.natDegree
  let k := n-j
  let R := H*C G.leadingCoeff-X^k*G
  have hk : k≤n := by dsimp [k]; omega
  have eq : n-k=j := by dsimp [k,n,j]; omega
  have bound : R.natDegree≤n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i I
    have hi : n ≤ i := by omega
    have hkI : k ≤ i := by omega
    change (H*C G.leadingCoeff-X^k*G).coeff i=0
    rw [coeff_sub,coeff_mul_C,coeff_X_pow_mul',ite_eq_left hkI]
    rcases Nat.eq_or_lt_of_le hi with Z | Z
    · rw [← Z,eq,coeff_natDegree,coeff_natDegree,HM,one_mul,sub_self]
    · have hG : G.natDegree < i-k := by change j < i-k; omega
      rw [coeff_eq_zero_of_natDegree_lt Z,coeff_eq_zero_of_natDegree_lt hG,zero_mul,sub_zero]
  change R.natDegree<n
  omega

end Algebra

open PublicHigherNormalizeRows (Row Fixed)
open PublicHigherLeadingCapture (Work captureTick)
open ConductorLiveAccumulation (Layout)

structure CaptureHold where
  oldInput : PackedHead
  normalized : PackedHead
  roles : TapeRoles

structure ScaleHold where
  oldInput : PackedHead
  oldMaster : WordHead
  divisor : PackedHead

structure Saved where
  roles : TapeRoles
  tapes : ThreeTapes
  multiplier : WordHead
  left : List Cell
  here : List Cell
  oldMaster : WordHead
  oldInput : PackedHead
  normalized : PackedHead
  raw : WordHead
  degree : WordHead
  leading : WordHead
  factor : WordHead

def takeCapture (r : Row) (g work : PackedHead) (cap : WordHead) : Work × CaptureHold :=
  let f := r.frame
  let t := selectRoles f.roles f.tapes
  (⟨.seekEnd,r.fixed.raw,g,f.modulus,r.fixed.degree,work,cap,
    ⟨t.t0,t.t1,t.t2,r.fixed.spentExponent,r.fixed.leading,r.master,f.multiplier,f.left,f.here⟩⟩,
   ⟨r.input,r.output,f.roles⟩)

def releaseCapture (s : Work) (h : CaptureHold) : Row × ScaleHold :=
  let b := s.banks
  (⟨⟨h.roles,issuePhysical h.roles ⟨b.base,b.one,b.zero⟩,s.ruler,b.multiplier,b.left,b.here⟩,
    s.leading,h.normalized,s.output,⟨s.raw,s.degree,b.exponent,b.scratch⟩⟩,
   ⟨h.oldInput,b.append,s.packed⟩)

def takeCancel (r : Row) (h : ScaleHold) : State × Saved :=
  let f := r.frame
  (.aligning ⟨.seekTarget,r.output,h.divisor⟩ f.modulus r.fixed.spentExponent,
    ⟨f.roles,f.tapes,f.multiplier,f.left,f.here,h.oldMaster,h.oldInput,r.input,
      r.fixed.raw,r.fixed.degree,r.fixed.leading,r.master⟩)

def returnRow (r : Saved) (p : Ports) : Row :=
  ⟨⟨r.roles,r.tapes,p.ruler,r.multiplier,r.left,r.here⟩,r.oldMaster,r.oldInput,
    r.normalized,⟨r.raw,r.degree,r.leading,p.scratch⟩⟩

inductive Call where
  | prior (s : PublicHigherDerivativeTrim.State) (work : PackedHead) (capture : WordHead)
  | capturing (s : Work) (h : CaptureHold)
  | scaling (s : PublicHigherNormalizeRows.State) (h : ScaleHold)
  | canceling (s : State) (h : Saved)
  | ready (r : Row) (g out : PackedHead) (factor : WordHead)
  | pure (r : Row) (g work : PackedHead) (capture : WordHead)

private def priorDone : PublicHigherDerivativeTrim.State → Option (Bool × Row × PackedHead)
  | .ready r g => some (false,r,g)
  | .pure r g => some (true,r,g)
  | _ => none

def enter (v : Bool × Row × PackedHead) (work : PackedHead) (cap : WordHead) : Call :=
  if v.1 then .pure v.2.1 v.2.2 work cap
  else let a := takeCapture v.2.1 v.2.2 work cap; .capturing a.1 a.2

private def captureDone (s : Work) : Option Work :=
  match s.mode with
  | .ready => some s
  | _ => none

private def scaleDone : PublicHigherNormalizeRows.State → Option Row
  | .ready r => some r
  | _ => none

private def cancelDone : State → Option Ports
  | .done p => some p
  | _ => none

def afterCapture (s : Work) (h : CaptureHold) : Call :=
  let a := releaseCapture s h
  .scaling (.next a.1) a.2

def afterScale (r : Row) (h : ScaleHold) : Call :=
  let a := takeCancel r h
  .canceling a.1 a.2

/-- Only the actual non-pure route reaches the paid capture, same-bank
scale and in-place aligned subtraction. The extra work packet and
capture word are blank and present from raw ingress. -/
def callTick : Call → Call × List Bool
  | .prior s out cap =>
    match priorDone s with
    | some v => (enter v out cap,[])
    | none => let a := PublicHigherDerivativeTrim.tick s; (.prior a.1 out cap,a.2)
  | .capturing s h =>
    match captureDone s with
    | some a => (afterCapture a h,[])
    | none => let a := captureTick s; (.capturing a.1 h,a.2)
  | .scaling s h =>
    match scaleDone s with
    | some r => (afterScale r h,[])
    | none => let a := PublicHigherNormalizeRows.tick s; (.scaling a.1 h,a.2)
  | .canceling s h =>
    match cancelDone s with
    | some p => (.ready (returnRow h p) p.divisor p.target h.factor,[])
    | none => let a := tick s; (.canceling a.1 h,a.2)
  | s@(.ready _ _ _ _) | s@(.pure _ _ _ _) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) : Call := .prior (PublicHigherDerivativeTrim.fromRaw p bs) ⟨[],[]⟩ ⟨[],[]⟩

private theorem throughPrior (s z : PublicHigherDerivativeTrim.State) (v : Bool × Row × PackedHead)
    (work : PackedHead) (cap : WordHead) (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicHigherDerivativeTrim.tick s z ev t) (D : priorDone z=some v) :
    ChargedSegment callTick (.prior s work cap) (enter v work cap) ev (t+1) := by
  apply reaches PublicHigherDerivativeTrim.tick callTick priorDone (fun s => .prior s work cap)
    (fun v => enter v work cap) _ _ _ _ _ _ _ _ H D
  · intro s h
    simp only [callTick,h]
  · intro s v h
    simp only [callTick,h]
  · intro s v h
    cases s <;> simp only [priorDone,reduceCtorEq] at h
    all_goals rfl

private theorem throughCapture (s z : Work) (h : CaptureHold) (t : Nat)
    (H : execute captureTick t s=(z,[])) (D : z.mode=.ready) :
    ChargedSegment callTick (.capturing s h) (afterCapture z h) [] (t+1) := by
  have E : captureDone z=some z := by simp [captureDone,D]
  apply reaches captureTick callTick captureDone (fun s => .capturing s h) (fun z => afterCapture z h)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [callTick,h]
  · intro s v h
    simp only [callTick,h]
  · intro s v h
    have d : s.mode=.ready := by cases H : s.mode <;> simp only [captureDone,H,reduceCtorEq] at h; rfl
    simp [captureTick,d]

private theorem throughScale (s : PublicHigherNormalizeRows.State) (r : Row) (h : ScaleHold) (t : Nat)
    (H : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) [] t) :
    ChargedSegment callTick (.scaling s h) (afterScale r h) [] (t+1) := by
  apply reaches PublicHigherNormalizeRows.tick callTick scaleDone (fun s => .scaling s h)
    (fun r => afterScale r h) _ _ _ _ _ _ _ _ H rfl
  · intro s h
    simp only [callTick,h]
  · intro s v h
    simp only [callTick,h]
  · intro s v h
    cases s <;> simp only [scaleDone,reduceCtorEq] at h
    rfl

private theorem throughCancel (s : State) (p : Ports) (h : Saved) (t : Nat)
    (H : ChargedSegment tick s (.done p) [] t) :
    ChargedSegment callTick (.canceling s h) (.ready (returnRow h p) p.divisor p.target h.factor) [] (t+1) := by
  apply reaches tick callTick cancelDone (fun s => .canceling s h)
    (fun p => .ready (returnRow h p) p.divisor p.target h.factor) _ _ _ _ _ _ _ _ H rfl
  · intro s h
    simp only [callTick,h]
  · intro s v h
    simp only [callTick,h]
  · intro s v h
    cases s <;> simp only [cancelDone,reduceCtorEq] at h
    rfl

private theorem issue_select (role : TapeRoles) (t : ThreeTapes) :
    issuePhysical role (selectRoles role t)=t := by cases role <;> cases t <;> rfl

theorem capture_leading (r : Row) (early : List PackedCell) (bs : List Bool) (hne : bs≠[]) :
    let g : PackedHead := ⟨[],(early++[.sep])++packet bs⟩
    let a := takeCapture r g ⟨[],[]⟩ ⟨[],[]⟩
    let start : Row := ⟨r.frame,⟨[],bs⟩,r.output,⟨[],[]⟩,r.fixed⟩
    let h : ScaleHold := ⟨r.input,r.master,g⟩
    ChargedSegment callTick (.capturing a.1 a.2) (.scaling (.next start) h) []
      (PublicHigherLeadingCapture.cost (early.length+1) bs.length+1) := by
  let g : PackedHead := ⟨[],(early++[.sep])++packet bs⟩
  let a := takeCapture r g ⟨[],[]⟩ ⟨[],[]⟩
  let z := {a.1 with mode := PublicHigherLeadingCapture.Mode.ready,leading := ⟨[],bs⟩}
  have E := PublicHigherLeadingCapture.capture_exact a.1 early bs hne
  have K : execute captureTick (PublicHigherLeadingCapture.cost (early.length+1) bs.length) a.1=(z,[]) := by
    simpa only [List.length_append,List.length_cons,List.length_nil,a,z,takeCapture,g] using E
  have S := throughCapture a.1 z a.2 _ K rfl
  have R : afterCapture z a.2 =
      .scaling (.next ⟨r.frame,⟨[],bs⟩,r.output,⟨[],[]⟩,r.fixed⟩) ⟨r.input,r.master,g⟩ := by
    simp [afterCapture,releaseCapture,a,z,takeCapture]
    cases r with
    | mk f _ _ _ _ =>
      cases f with
      | mk roles tapes _ _ _ _ =>
        cases roles <;> cases tapes <;> rfl
  rwa [R] at S

section Mounted

variable {p : Nat} [Fact p.Prime]

def crossCoeffs (low high gs : List (ZMod p)) (b : ZMod p) : List (ZMod p) :=
  low.map (· * b) ++ (high.map (· * b)).zipWith (· - ·) gs

theorem cross_formula (low high gs : List (ZMod p)) (b : ZMod p) (L : high.length=gs.length) :
    ofDense (crossCoeffs low high gs b) =
      ofDense (low++high)*C b-X^low.length*ofDense gs := by
  have E (xs : List (ZMod p)) : ofDense (xs.map (· * b))=ofDense xs*C b := by
    ext j
    rw [coeff_mul_C]
    change (xs.map (· * b))[j]?.getD 0=xs[j]?.getD 0*b
    rw [List.getElem?_map]
    cases xs[j]? <;> simp
  unfold crossCoeffs
  rw [affine_update _ _ _ (by simpa using L),List.length_map,← List.map_append,E]

private theorem scaledWords (xs : List (ZMod p)) (b : ZMod p) :
    PublicHigherNormalizeRows.normalized (mountedWidth p) p b.val (xs.map ZMod.val) =
      paddedCoefficients (xs.map (· * b)) := by
  have V (a : ZMod p) : (a.val*b.val)%p=(a*b).val := by
    have H := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val*b.val) (Fact.out : p.Prime).pos)
    have E : (((a.val*b.val)%p : Nat) : ZMod p)=a*b := by
      rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [E] at H
    exact H.symm
  rw [← paddedPackets]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change packet (canonicalBits (mountedWidth p) ((a.val*b.val)%p)) ++
      PublicHigherNormalizeRows.normalized (mountedWidth p) p b.val (xs.map ZMod.val) =
      packet (canonicalBits (mountedWidth p) (a*b).val) ++
      packets (mountedWidth p) ((xs.map (· * b)).map ZMod.val)
    rw [V,ih]

private theorem padLength (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  rw [← paddedPackets,packets_length,List.length_map]

private theorem pad_snoc (xs : List (ZMod p)) (b : ZMod p) :
    paddedCoefficients (xs++[b])=paddedCoefficients xs++packet (canonicalBits (mountedWidth p) b.val) := by
  rw [← paddedPackets,List.map_append]
  change packets (mountedWidth p) (xs.map ZMod.val++[b.val])=_
  rw [show packets (mountedWidth p) (xs.map ZMod.val++[b.val]) =
      packets (mountedWidth p) (xs.map ZMod.val)++packet (canonicalBits (mountedWidth p) b.val) by
        simp [packets,List.flatMap_append]]
  rw [paddedPackets]

private theorem endingSep (xs : List (ZMod p)) (h : xs≠[]) :
    ∃ early, paddedCoefficients xs=early++[.sep] := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs a ih =>
    refine ⟨paddedCoefficients xs++(canonicalBits (mountedWidth p) a.val).map PackedCell.data,?_⟩
    rw [pad_snoc,packet,List.append_assoc]

def callCost (n lenH lenG countH countG gEarlier : Nat) :=
  1+(PublicHigherLeadingCapture.cost gEarlier n+1)+
    (countH*PublicHigherNormalizeRows.rowCost n+(lenH+2)+1)+
    (cancelCost n lenH lenG countG+1)

/-- Full fraction-free first cancellation on the authentic accepted
trim route. Its scalar b is the actual highest derivative word, not
a returned or supplied scalar. All H·b products and in-place aligned
subtractions execute on the original role bank and a single new
writable packet. The original H and G packets return exactly. -/
theorem mounted_cross (s : PublicHigherDerivativeTrim.State) (l : Layout) (old : Nat)
    (master : WordHead) (f : Fixed) (orig : PackedHead) (hist : List Bool)
    (low high gs : List (ZMod p)) (b : ZMod p) (hgs : gs≠[]) (LL : high.length=(gs++[b]).length)
    (hf : f.spentExponent=⟨hist,[]⟩) (events : List Bool) (t : Nat)
    (H : ChargedSegment PublicHigherDerivativeTrim.tick s
      (.ready ⟨l.frame (mountedWidth p) p old [],master,orig,⟨[],paddedCoefficients (low++high)⟩,f⟩
        ⟨[],paddedCoefficients (gs++[b])⟩) events t) :
    let n := mountedWidth p
    ∃ (l' : Layout) (a' : Nat),
      ChargedSegment callTick (.prior s ⟨[],[]⟩ ⟨[],[]⟩)
        (.ready ⟨l'.frame n p a' [],master,orig,⟨[],paddedCoefficients (low++high)⟩,f⟩
          ⟨[],paddedCoefficients (gs++[b])⟩
          ⟨[],paddedCoefficients (crossCoeffs low high (gs++[b]) b)⟩ ⟨[],canonicalBits n b.val⟩)
        events (t+callCost n (paddedCoefficients (low++high)).length
          (paddedCoefficients (gs++[b])).length (low++high).length (gs++[b]).length
            (paddedCoefficients gs).length) := by
  let n := mountedWidth p
  let hs := low++high
  let ds := gs++[b]
  let src : PackedHead := ⟨[],paddedCoefficients hs⟩
  let div : PackedHead := ⟨[],paddedCoefficients ds⟩
  let cap : WordHead := ⟨[],canonicalBits n b.val⟩
  let r : Row := ⟨l.frame n p old [],master,orig,src,f⟩
  let h : ScaleHold := ⟨orig,master,div⟩
  obtain ⟨early,E⟩ := endingSep gs hgs
  have G : div = ⟨[],(early++[.sep])++packet (canonicalBits n b.val)⟩ := by
    change (⟨[],paddedCoefficients (gs++[b])⟩ : PackedHead)=_
    rw [pad_snoc,E]
  have C := throughPrior s (.ready r div) (false,r,div) ⟨[],[]⟩ ⟨[],[]⟩ events t H rfl
  change ChargedSegment callTick (.prior s ⟨[],[]⟩ ⟨[],[]⟩)
    (.capturing (takeCapture r div ⟨[],[]⟩ ⟨[],[]⟩).1 (takeCapture r div ⟨[],[]⟩ ⟨[],[]⟩).2) events (t+1) at C
  have A := capture_leading r early (canonicalBits n b.val)
    (by intro Z; have L := canonical_len n b.val; rw [Z,List.length_nil] at L
        unfold n mountedWidth PublicNonmonicPowerIngress.mountedWidth at L; omega)
  rw [← G,canonical_len] at A
  have E' : early.length+1=(paddedCoefficients gs).length := by rw [E,List.length_append]; rfl
  rw [E'] at A
  have vals : ∀ a ∈ hs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  obtain ⟨u,last,M⟩ := PublicHigherNormalizeRows.streamRows l n p old b.val [] cap f [] [] [] (hs.map ZMod.val)
    (widthFits p) (ZMod.val_lt b) rfl vals
  simp only [List.append_nil,List.length_map] at M
  rw [paddedPackets,scaledWords] at M
  let scaled := paddedCoefficients (hs.map (· * b))
  have SL : scaled.length=(paddedCoefficients hs).length := by rw [padLength,padLength,List.length_map]
  have T := PublicHigherNormalizeRows.sealRows ⟨u.frame n p last [],cap,src,⟨[],scaled⟩,f⟩
    (paddedCoefficients hs).reverse scaled.reverse (by simpa using SL.symm)
  simp only [List.length_reverse,List.reverse_reverse] at T
  have Z := throughScale _ ⟨u.frame n p last [],cap,src,⟨[],scaled⟩,f⟩ h _ (M.join T)
  let rr : Row := ⟨u.frame n p last [],cap,src,⟨[],scaled⟩,f⟩
  let save := (takeCancel rr h).2
  have diff := cancel_padded (low.map (· * b)) (high.map (· * b)) ds (by simpa only [List.length_map] using LL) hist
  change ChargedSegment tick (.aligning ⟨.seekTarget,⟨[],paddedCoefficients (low.map (· * b)++high.map (· * b))⟩,div⟩
    ⟨[],canonicalBits n p⟩ ⟨hist,[]⟩) _ _ _ at diff
  rw [← List.map_append] at diff
  change ChargedSegment tick (.aligning ⟨.seekTarget,⟨[],scaled⟩,div⟩ ⟨[],canonicalBits n p⟩ ⟨hist,[]⟩)
    (.done ⟨⟨[],paddedCoefficients (crossCoeffs low high ds b)⟩,div,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩) []
    (cancelCost n scaled.length (paddedCoefficients ds).length ds.length) at diff
  have Q : (takeCancel rr h).1=.aligning ⟨.seekTarget,⟨[],scaled⟩,div⟩ ⟨[],canonicalBits n p⟩ ⟨hist,[]⟩ := by
    simp [takeCancel,rr,h,hf,PublicNonmonicNormalizedLower.liveModulus]
  rw [← Q,SL] at diff
  have F := throughCancel _ _ save _ diff
  have return_eq (q : Row) (hold : ScaleHold) (o : PackedHead) :
      returnRow (takeCancel q hold).2 ⟨o,hold.divisor,q.frame.modulus,q.fixed.spentExponent⟩ =
        ⟨q.frame,hold.oldMaster,hold.oldInput,q.input,q.fixed⟩ := by
    rcases q with ⟨⟨_,_,_,_,_,_⟩,_,_,_,⟨_,_,_,_⟩⟩
    rfl
  have ret : returnRow save
      ⟨⟨[],paddedCoefficients (crossCoeffs low high ds b)⟩,div,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩ =
      ⟨u.frame n p last [],master,orig,src,f⟩ := by
    have L := PublicNonmonicNormalizedLower.liveModulus u n p last []
    rw [← L,← hf]
    exact return_eq rr h _
  have fc : save.factor=cap := rfl
  rw [ret,fc] at F
  refine ⟨u,last,?_⟩
  simpa only [List.append_nil,afterScale,rr,save,r,src,cap,div,hs,ds,callCost,Nat.add_assoc] using
    ((C.join A).join Z).join F

end Mounted

section Raw

open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly derivativeSeen)
open PublicHigherDerivativeRows (derivativeCoeffs derivativePacket derivative_packet_exact)
open PublicHigherNormalizeRows (packetResult fixedRaw)

variable {p : Nat} [Fact p.Prime]

def original (pre : List (ZMod p)) (b : ZMod p) : PackedHead :=
  ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩

private theorem derivatives_values (i : Nat) (xs : List (ZMod p)) :
    PublicHigherDerivativeRows.products p i (xs.map ZMod.val) =
      (PublicHigherDerivativeRows.coefficients i xs).map ZMod.val := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have H : ((a.val*(i%p))%p : Nat) = (a*(i : ZMod p)).val := by
      have N := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val*(i%p)) (Fact.out : p.Prime).pos)
      have T : (((a.val*(i%p))%p : Nat) : ZMod p) = a*(i : ZMod p) := by
        rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_mod]
      rw [T] at N
      exact N.symm
    simp [PublicHigherDerivativeRows.products,PublicHigherDerivativeRows.coefficients,H,ih]

/-- Preserve the actual arithmetic layout witness at the prior derivative
boundary. This specializes the already checked mounted regular receipt
instead of replacing its output with a mathematical normalization. -/
private theorem derivative_frame (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0)
    (hz : (ofDense (pre++[b])*C b⁻¹).derivative≠0) :
    let n := mountedWidth p
    ∃ (e : List Bool) (l : Layout) (a : Nat) (master : WordHead) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=n ∧
      ChargedSegment PublicHigherDerivativeRows.tick
        (PublicHigherDerivativeRows.fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.regular ⟨l.frame n p a [],master,original pre b,⟨[],packetResult pre b⟩,fixedRaw pre b e⟩
          ⟨[],derivativePacket pre b⟩) events (PublicHigherDerivativeRows.rawBudget pre b e) := by
  let w := mountedWidth p
  let cs := normalizedCoeffs pre b
  let vs := cs.map ZMod.val
  let src := (PublicHigherLeadingCapture.words pre b).flatten
  let orig := original pre b
  have HP := (Fact.out : p.Prime)
  obtain ⟨e,l,last,master,events,he,hlen,_,H⟩ := PublicHigherNormalizeRows.raw_normalized pre b h hb
  let f := fixedRaw pre b e
  let r : Row := ⟨l.frame w p last [],master,orig,⟨[],packetResult pre b⟩,f⟩
  have pk : r.output=⟨[],packets w vs⟩ := by
    change (⟨[],paddedCoefficients cs⟩ : PackedHead)=_
    rw [paddedPackets]
  have mod : r.frame.modulus=⟨[],canonicalBits w p⟩ := PublicNonmonicNormalizedLower.liveModulus l w p last []
  have blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by simp [r,Layout.frame,cycleFrameAt,select_issue]
  have hvs : ∀ a ∈ vs, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  have hlenvs : vs.length=pre.length+1 := by simp [vs,cs,normalizedCoeffs]
  have t₀ := PublicHigherDerivativeGuard.ready_exact _ r events _ H w p vs HP.pos (widthFits p) hvs pk mod blank
  have nonzero : derivativeSeen p 0 vs = true := by
    cases C : derivativeSeen p 0 vs
    · have E := (PublicHigherDerivativeGuard.derivative_zero cs).1 C
      rw [show ofDense cs = _ from normalized_poly pre b] at E
      exact (hz E).elim
    · rfl
  have t₁ : ChargedSegment PublicHigherDerivativeGuard.tick (PublicHigherDerivativeGuard.fromRaw p src)
    (.ready false r) events (PublicHigherDerivativeGuard.budget pre b e) := by
    simpa only [nonzero,Bool.not_true,PublicHigherDerivativeGuard.fromRaw,PublicHigherDerivativeGuard.budget,r,hlenvs,w,src,mountedWidth] using t₀
  have t₂ := PublicHigherStride.ready_false _ r events _ ⟨[],[]⟩ t₁
  obtain ⟨a,xs,E⟩ : ∃ a xs, vs=a::xs := by cases E : vs <;> first | exact ⟨_,_,rfl⟩ | simp [E] at hlenvs
  have hx : ∀ a ∈ xs, a<p := fun c hmem => hvs c (by rw [E]; exact List.mem_cons_of_mem _ hmem)
  have tail : xs=cs.tail.map ZMod.val := by rw [List.map_tail,← show vs=cs.map ZMod.val from rfl,E]; rfl
  have prod : packets w (PublicHigherDerivativeRows.products p 1 xs)=derivativePacket pre b := by
    rw [tail,derivatives_values,paddedPackets]
    rfl
  have fexp : f.spentExponent=⟨e.reverse,[]⟩ := rfl
  have eq : r = ⟨l.frame w p last [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ := by
    rw [← E]; simp only [r] at pk ⊢; rw [pk]
  rw [eq] at t₂
  obtain ⟨u,d,T⟩ := PublicHigherDerivativeRows.mounted_regular _ l w p last a master f orig e.reverse xs events _ HP.one_lt
    (widthFits p) hx fexp t₂
  have srcFull : packets w (a::xs)=packetResult pre b := by rw [← E,paddedPackets]; rfl
  have len : xs.length=pre.length := by rw [E,List.length_cons] at hlenvs; omega
  rw [prod,srcFull,len] at T
  exact ⟨e,u,d,master,events,he,hlen,T⟩

/-- Literal normalized H and canonical derivative G persist across the
physical cross-cancellation. Nonconstant G is the admitted route here. -/
theorem raw_from_trim_frame (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (lo hi gs : List (ZMod p)) (b : ZMod p) (hb : b≠0) (hgs : gs≠[])
    (LL : hi.length=(gs++[b]).length) (k : Nat)
    (Hcoef : normalizedCoeffs pre a=lo++hi)
    (Gcoef : derivativeCoeffs pre a=(gs++[b])++List.replicate k 0) :
    let n := mountedWidth p
    let out := paddedCoefficients (crossCoeffs lo hi (gs++[b]) b)
    ∃ (e : List Bool) (l : Layout) (i : Nat) (m : WordHead) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=n ∧
      ChargedSegment callTick (fromRaw p (PublicHigherLeadingCapture.words pre a).flatten)
        (.ready ⟨l.frame n p i [],m,original pre a,⟨[],packetResult pre a⟩,fixedRaw pre a e⟩
          ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],out⟩ ⟨[],canonicalBits n b.val⟩) events
        ((PublicHigherDerivativeRows.rawBudget pre a e+
          PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k)+
          callCost n (paddedCoefficients (lo++hi)).length (paddedCoefficients (gs++[b])).length
            (lo++hi).length (gs++[b]).length (paddedCoefficients gs).length) := by
  let n := mountedWidth p
  let H := ofDense (pre++[a])*C a⁻¹
  have canon := PublicHigherDerivativeTrim.canonical_kept gs b hb
  have lead : (ofDense (gs++[b])).leadingCoeff=b := by
    change (gs++[b])[(ofDense (gs++[b])).natDegree]?.getD 0=b
    rw [ofDense_degree _ canon,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have originalDerivative : H.derivative=ofDense (gs++[b]) := by
    rw [show H.derivative = ofDense (derivativeCoeffs pre a) from (derivative_packet_exact pre a).symm,
      Gcoef,PublicHigherDerivativeTrim.trailing_zeros]
  have nz : H.derivative≠0 := by
    intro Z
    rw [originalDerivative] at Z
    rw [Z,leadingCoeff_zero] at lead
    exact hb lead.symm
  obtain ⟨e,l,old,master,ev,he,hL,Prev⟩ := derivative_frame pre a hn ha nz
  have gPacket : derivativePacket pre a=paddedCoefficients ((gs++[b])++List.replicate k 0) := by
    rw [derivativePacket,Gcoef]
  rw [gPacket] at Prev
  let r : Row := ⟨l.frame n p old [],master,original pre a,⟨[],packetResult pre a⟩,fixedRaw pre a e⟩
  have M := PublicHigherDerivativeTrim.mounted_trim _ r gs b hb k ev _ Prev
  rw [← gPacket] at M
  have hPacket : packetResult pre a=paddedCoefficients (lo++hi) := congrArg paddedCoefficients Hcoef
  simp only [r,hPacket] at M
  obtain ⟨z,d,R⟩ := mounted_cross _ l old master (fixedRaw pre a e) (original pre a) e.reverse
    lo hi gs b hgs LL rfl ev _ M
  refine ⟨e,z,d,master,ev,he,hL,?_⟩
  rw [hPacket]
  exact R


theorem raw_from_trim (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (lo hi gs : List (ZMod p)) (b : ZMod p) (hb : b≠0) (hgs : gs≠[])
    (LL : hi.length=(gs++[b]).length) (k : Nat)
    (Hcoef : normalizedCoeffs pre a=lo++hi)
    (Gcoef : derivativeCoeffs pre a=(gs++[b])++List.replicate k 0) :
    let n := mountedWidth p
    let out := paddedCoefficients (crossCoeffs lo hi (gs++[b]) b)
    ∃ (e : List Bool) (r : Row) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=n ∧
      r.input=original pre a ∧ r.output=⟨[],packetResult pre a⟩ ∧
      r.frame.modulus=⟨[],canonicalBits n p⟩ ∧ r.fixed=fixedRaw pre a e ∧
      ChargedSegment callTick (fromRaw p (PublicHigherLeadingCapture.words pre a).flatten)
        (.ready r ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],out⟩ ⟨[],canonicalBits n b.val⟩) events
        ((PublicHigherDerivativeRows.rawBudget pre a e+
          PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k)+
          callCost n (paddedCoefficients (lo++hi)).length (paddedCoefficients (gs++[b])).length
            (lo++hi).length (gs++[b]).length (paddedCoefficients gs).length) := by
  obtain ⟨e,l,i,m,ev,E,L,T⟩ := raw_from_trim_frame pre a ha hn lo hi gs b hb hgs LL k Hcoef Gcoef
  exact ⟨e,_,ev,E,L,rfl,rfl,PublicNonmonicNormalizedLower.liveModulus l (mountedWidth p) p i [],rfl,T⟩

private theorem dense_leading (xs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    (ofDense (xs++[b])).leadingCoeff=b := by
  have C := PublicHigherDerivativeTrim.canonical_kept xs b hb
  change (xs++[b])[(ofDense (xs++[b])).natDegree]?.getD 0=b
  rw [ofDense_degree _ C,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- The derivative producer writes all d padded rows before the
actual zero-trailing trim, even if the derivative degree is lower. -/
theorem derivative_rows_length (pre : List (ZMod p)) (a : ZMod p) :
    (derivativeCoeffs pre a).length=pre.length := by
  have length_coeff : ∀ (ps : List (ZMod p)) (i : Nat),
      (PublicHigherDerivativeRows.coefficients i ps).length=ps.length := by
    intro ps
    induction ps with
    | nil => intro i; rfl
    | cons c cs ih => intro i; simp only [PublicHigherDerivativeRows.coefficients,List.length_cons,ih]
  rw [derivativeCoeffs,length_coeff]
  simp only [normalizedCoeffs,List.length_tail,List.length_append,List.length_cons,List.length_nil,
    List.length_map,Nat.add_sub_cancel]

/-- All-input reference statement on the positive-degree derivative
route: the exact splitting and coefficient identities are derived for
proof, not supplied runtime tables or a mounted arithmetic outcome.
Only the leading cancellation is claimed, not Euclidean remainder. -/
theorem raw_cross_frame_spans (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (positive : 0 < (ofDense (pre++[a])*C a⁻¹).derivative.natDegree) :
    let H := ofDense (pre++[a])*C a⁻¹
    let G := H.derivative
    let n := mountedWidth p
    ∃ (e : List Bool) (l : Layout) (i : Nat) (m : WordHead) (events : List Bool) (lo hi gs : List (ZMod p)) (b : ZMod p) (k : Nat),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=n ∧ b=G.leadingCoeff ∧ b≠0 ∧ lo.length=H.natDegree-G.natDegree ∧
      (let P := ofDense (crossCoeffs lo hi (gs++[b]) b)
       P=H*C b-X^(H.natDegree-G.natDegree)*G ∧ P.natDegree<H.natDegree ∧
       normalize (EuclideanDomain.gcd G P)=normalize (EuclideanDomain.gcd H G)) ∧
      ofDense (gs++[b])=G ∧
      (lo++hi).length=pre.length+1 ∧ hi.length=(gs++[b]).length ∧
      (gs++[b]).length+k=pre.length ∧
      ChargedSegment callTick (fromRaw p (PublicHigherLeadingCapture.words pre a).flatten)
        (.ready ⟨l.frame n p i [],m,original pre a,⟨[],packetResult pre a⟩,fixedRaw pre a e⟩
          ⟨[],paddedCoefficients (gs++[b])⟩
          ⟨[],paddedCoefficients (crossCoeffs lo hi (gs++[b]) b)⟩ ⟨[],canonicalBits n b.val⟩) events
        ((PublicHigherDerivativeRows.rawBudget pre a e+
          PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k)+
          callCost n (paddedCoefficients (lo++hi)).length (paddedCoefficients (gs++[b])).length
            (lo++hi).length (gs++[b]).length (paddedCoefficients gs).length) := by
  let H := ofDense (pre++[a])*C a⁻¹
  let G := H.derivative
  let hs := normalizedCoeffs pre a
  let low := pre.map (· * a⁻¹)
  have he : ofDense hs=H := normalized_poly pre a
  have shape : hs=low++[1] := by simp [hs,low,normalizedCoeffs,ha]
  have HC : CanonicalDense hs := by rw [shape]; exact PublicHigherDerivativeTrim.canonical_kept low 1 one_ne_zero
  have HM : H.Monic := by
    change H.leadingCoeff=1
    rw [← he,shape,dense_leading low 1 one_ne_zero]
  have HD : H.natDegree=pre.length := by
    rw [← he,ofDense_degree hs HC,shape]
    simp [low]
  have pos : 0 < H.natDegree := by rw [HD]; omega
  have GN : G≠0 := by
    change 0<G.natDegree at positive
    intro N
    simp [N] at positive
  have dSem : ofDense (derivativeCoeffs pre a)=G := derivative_packet_exact pre a
  obtain ⟨gs,b,k,hb,Gcoef⟩ := PublicHigherDerivativeTrim.highestNonzero (derivativeCoeffs pre a) (by rwa [dSem])
  rw [Gcoef,PublicHigherDerivativeTrim.trailing_zeros] at dSem
  have gcan := PublicHigherDerivativeTrim.canonical_kept gs b hb
  have GD : G.natDegree=gs.length := by
    rw [← dSem,ofDense_degree _ gcan]
    simp
  have hgs : gs≠[] := by
    change 0<G.natDegree at positive
    intro N
    rw [GD,N] at positive
    simp at positive
  have Db : G.leadingCoeff=b := by rw [← dSem,dense_leading gs b hb]
  have lt : G.natDegree < H.natDegree := natDegree_derivative_lt (by omega)
  let delta := H.natDegree-G.natDegree
  let lo := hs.take delta
  let hi := hs.drop delta
  have Dlen : hs.length=H.natDegree+1 := by rw [shape,HD]; simp [low]
  have hsSplit : hs=lo++hi := (List.take_append_drop delta hs).symm
  have LD : lo.length=delta := by
    change (hs.take delta).length=delta
    rw [List.length_take,Nat.min_eq_left (by dsimp [delta]; omega)]
  have HL : hi.length=(gs++[b]).length := by
    change (hs.drop delta).length=_
    rw [List.length_drop,Dlen,List.length_append,List.length_cons,List.length_nil,← GD]
    dsimp [delta]
    omega
  obtain ⟨e,l,i,m,ev,E,L,T⟩ := raw_from_trim_frame pre a ha hn lo hi gs b hb hgs HL k hsSplit Gcoef
  have sem := cross_formula lo hi (gs++[b]) b HL
  rw [← hsSplit,he,dSem,LD] at sem
  have src : (lo++hi).length=pre.length+1 := by rw [← hsSplit,Dlen,HD]
  have sizes : (gs++[b]).length+k=pre.length := by
    have H := (congrArg List.length Gcoef).symm.trans (derivative_rows_length pre a)
    simpa only [List.length_append,List.length_replicate] using H
  refine ⟨e,l,i,m,ev,lo,hi,gs,b,k,E,L,Db.symm,hb,LD,⟨sem,?_,?_⟩,dSem,src,HL,sizes,T⟩
  · rw [sem,← Db]
    exact leading_drops HM pos (Nat.le_of_lt lt)
  · rw [sem]
    exact normalized_gcd_preserved H G b hb delta

/-- All-input reference statement on the positive-degree derivative
route: the exact splitting and coefficient identities are derived for
proof, not supplied runtime tables or a mounted arithmetic outcome.
Only the leading cancellation is claimed, not Euclidean remainder. -/
theorem raw_cross_frame (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (positive : 0 < (ofDense (pre++[a])*C a⁻¹).derivative.natDegree) :
    let H := ofDense (pre++[a])*C a⁻¹
    let G := H.derivative
    let n := mountedWidth p
    ∃ (e : List Bool) (l : Layout) (i : Nat) (m : WordHead) (events : List Bool) (lo hi gs : List (ZMod p)) (b : ZMod p) (k : Nat),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=n ∧ b=G.leadingCoeff ∧ b≠0 ∧ lo.length=H.natDegree-G.natDegree ∧
      (let P := ofDense (crossCoeffs lo hi (gs++[b]) b)
       P=H*C b-X^(H.natDegree-G.natDegree)*G ∧ P.natDegree<H.natDegree ∧
       normalize (EuclideanDomain.gcd G P)=normalize (EuclideanDomain.gcd H G)) ∧
      ofDense (gs++[b])=G ∧
      ChargedSegment callTick (fromRaw p (PublicHigherLeadingCapture.words pre a).flatten)
        (.ready ⟨l.frame n p i [],m,original pre a,⟨[],packetResult pre a⟩,fixedRaw pre a e⟩
          ⟨[],paddedCoefficients (gs++[b])⟩
          ⟨[],paddedCoefficients (crossCoeffs lo hi (gs++[b]) b)⟩ ⟨[],canonicalBits n b.val⟩) events
        ((PublicHigherDerivativeRows.rawBudget pre a e+
          PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k)+
          callCost n (paddedCoefficients (lo++hi)).length (paddedCoefficients (gs++[b])).length
            (lo++hi).length (gs++[b]).length (paddedCoefficients gs).length) := by
  obtain ⟨e,l,i,m,ev,lo,hi,gs,b,k,E,L,hb,hB,J,Q,G,_,_,_,T⟩ :=
    raw_cross_frame_spans pre a ha hn positive
  exact ⟨e,l,i,m,ev,lo,hi,gs,b,k,E,L,hb,hB,J,Q,G,T⟩

theorem raw_cross (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (positive : 0 < (ofDense (pre++[a])*C a⁻¹).derivative.natDegree) :
    let H := ofDense (pre++[a])*C a⁻¹
    let G := H.derivative
    let n := mountedWidth p
    ∃ (e : List Bool) (r : Row) (events : List Bool) (lo hi gs : List (ZMod p)) (b : ZMod p) (k : Nat),
      b=G.leadingCoeff ∧ b≠0 ∧ lo.length=H.natDegree-G.natDegree ∧
      (let P := ofDense (crossCoeffs lo hi (gs++[b]) b)
       P=H*C b-X^(H.natDegree-G.natDegree)*G ∧ P.natDegree<H.natDegree ∧
       normalize (EuclideanDomain.gcd G P)=normalize (EuclideanDomain.gcd H G)) ∧
      r.input=original pre a ∧ r.output=⟨[],packetResult pre a⟩ ∧ r.fixed=fixedRaw pre a e ∧
      ofDense (gs++[b])=G ∧
      ChargedSegment callTick (fromRaw p (PublicHigherLeadingCapture.words pre a).flatten)
        (.ready r ⟨[],paddedCoefficients (gs++[b])⟩
          ⟨[],paddedCoefficients (crossCoeffs lo hi (gs++[b]) b)⟩ ⟨[],canonicalBits n b.val⟩) events
        ((PublicHigherDerivativeRows.rawBudget pre a e+
          PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k)+
          callCost n (paddedCoefficients (lo++hi)).length (paddedCoefficients (gs++[b])).length
            (lo++hi).length (gs++[b]).length (paddedCoefficients gs).length) := by
  obtain ⟨e,l,i,m,ev,lo,hi,gs,b,k,_,_,hb,hB,L,E,G,T⟩ := raw_cross_frame pre a ha hn positive
  exact ⟨e,_,ev,lo,hi,gs,b,k,hb,hB,L,E,rfl,rfl,rfl,G,T⟩

theorem preserve_pure (s : PublicHigherDerivativeTrim.State) (r : Row) (g work : PackedHead)
    (cap : WordHead) (events : List Bool) (t : Nat)
    (H : ChargedSegment PublicHigherDerivativeTrim.tick s (.pure r g) events t) :
    ChargedSegment callTick (.prior s work cap) (.pure r g work cap) events (t+1) :=
  throughPrior s (.pure r g) (true,r,g) work cap events t H rfl

end Raw

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel
