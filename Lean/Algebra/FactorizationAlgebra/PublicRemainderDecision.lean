import FactorizationAlgebra.PublicRemainderCancel

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeTrim (Trim trimTick boundary zeroSuffix zeroCost)
open PublicHigherNormalizeRows (Row Fixed)
open PublicPackedRangeGate (borrowScan borrowScan_correct)

inductive CheckMode where
  | between (seen : Bool) | forward (borrow : Bool) | back | ready | bad

structure Check where
  mode : CheckMode
  word : PackedHead
  ruler : WordHead

/-- Validate every real record against the live modulus. Unlike the
canonical-input guard, trailing zeros are legal here; empty input and
missing/ragged delimiters are not. Success leaves the head at the
actual right blank and the ruler rewound. -/
def checkTick (s : Check) : Check × List Bool :=
  match s.mode with
  | .between seen =>
    match s.word.rest with
    | .data _::_ => ({s with mode := .forward false},[])
    | [] => ({s with mode := if seen then .ready else .bad},[])
    | .sep::_ => ({s with mode := .bad},[])
  | .forward b =>
    match s.word.rest,s.ruler.rest with
    | .data a::as,p::ps =>
      (⟨.forward (borrowOut a p b),⟨.data a::s.word.past,as⟩,s.ruler.advance p ps⟩,[])
    | .sep::tail,[] =>
      if b then (⟨.back,⟨.sep::s.word.past,tail⟩,s.ruler⟩,[])
      else ({s with mode := .bad},[])
    | _,_ => ({s with mode := .bad},[])
  | .back =>
    match s.ruler.past with
    | p::ps => ({s with ruler := ⟨ps,p::s.ruler.rest⟩},[])
    | [] => ({s with mode := .between true},[])
  | .ready | .bad => (s,[])

private theorem joinRun {S : Type} {step : S→S×List Bool} {s m z : S} {a b : Nat}
    (H : execute step a s=(m,[])) (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]

private theorem forward (xs ps : List Bool) (L : xs.length=ps.length)
    (b : Bool) (l r : List PackedCell) (old : List Bool) :
    execute checkTick xs.length ⟨.forward b,⟨l,packet xs++r⟩,⟨old,ps⟩⟩ =
      (⟨.forward (borrowScan xs ps b),⟨xs.reverse.map PackedCell.data++l,.sep::r⟩,⟨ps.reverse++old,[]⟩⟩,[]) := by
  induction xs generalizing ps b l old with
  | nil => cases ps <;> simp_all [execute,borrowScan,packet]
  | cons x xs ih =>
    cases ps with
    | nil => simp at L
    | cons p ps =>
      rw [List.length_cons,execute.eq_2]
      have K := ih ps (Nat.succ.inj L) (borrowOut x p b) (.data x::l) (p::old)
      simp only [packet,List.append_assoc,List.cons_append,List.nil_append] at K
      simp [checkTick,packet,WordHead.advance,K,borrowScan,List.reverse_cons,List.append_assoc]

private theorem checkBack (ps rs : List Bool) (word : PackedHead) :
    execute checkTick (ps.length+1) ⟨.back,word,⟨ps,rs⟩⟩ =
      (⟨.between true,word,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp [checkTick,ih,List.reverse_cons,List.append_assoc]

def recordCost (w : Nat) := (1+w)+(1+(w+1))

theorem checkRecord (xs ps : List Bool) (L : xs.length=ps.length) (nonempty : xs≠[])
    (lt : represented id xs < represented id ps) (l r : List PackedCell) (seen : Bool) :
    execute checkTick (recordCost ps.length) ⟨.between seen,⟨l,packet xs++r⟩,⟨[],ps⟩⟩ =
      (⟨.between true,⟨(packet xs).reverse++l,r⟩,⟨[],ps⟩⟩,[]) := by
  have E : checkTick ⟨.between seen,⟨l,packet xs++r⟩,⟨[],ps⟩⟩ =
      (⟨.forward false,⟨l,packet xs++r⟩,⟨[],ps⟩⟩,[]) := by cases xs <;> first | contradiction | rfl
  have A := forward xs ps L false l r []
  have B : borrowScan xs ps false=true := (borrowScan_correct xs ps L false).2 (by simpa [bitN] using lt)
  rw [L,B,List.append_nil] at A
  let pk : PackedHead := ⟨(packet xs).reverse++l,r⟩
  have C : checkTick ⟨.forward true,⟨xs.reverse.map PackedCell.data++l,.sep::r⟩,⟨ps.reverse,[]⟩⟩ =
      (⟨.back,pk,⟨ps.reverse,[]⟩⟩,[]) := by simp [checkTick,pk,packet,List.reverse_append,List.map_reverse]
  have D := checkBack ps.reverse [] pk
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at D
  exact joinRun (joinRun (single E) A) (joinRun (single C) D)

def cells (ws : List (List Bool)) : List PackedCell := ws.flatMap packet

private theorem streamCheck (ps : List Bool) (ws : List (List Bool))
    (ok : ∀ a ∈ ws, a.length=ps.length ∧ a≠[] ∧ represented id a<represented id ps)
    (l r : List PackedCell) (seen : Bool) :
    execute checkTick (ws.length*recordCost ps.length)
      ⟨.between seen,⟨l,cells ws++r⟩,⟨[],ps⟩⟩ =
      (⟨.between (seen || !ws.isEmpty),⟨(cells ws).reverse++l,r⟩,⟨[],ps⟩⟩,[]) := by
  induction ws generalizing l seen with
  | nil => simp [cells,execute]
  | cons a ws ih =>
    obtain ⟨h,nz,lt⟩ := ok a (by simp)
    have A := checkRecord a ps h nz lt l (cells ws++r) seen
    have B := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) ((packet a).reverse++l) true
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (ws.length*recordCost ps.length)]
    simpa [cells,List.reverse_append,List.append_assoc] using joinRun A B

def checkCost (w n : Nat) := n*recordCost w+1

theorem check_exact (ps : List Bool) (ws : List (List Bool)) (ne : ws≠[])
    (ok : ∀ a ∈ ws, a.length=ps.length ∧ a≠[] ∧ represented id a<represented id ps) :
    execute checkTick (checkCost ps.length ws.length) ⟨.between false,⟨[],cells ws⟩,⟨[],ps⟩⟩ =
      (⟨.ready,⟨(cells ws).reverse,[]⟩,⟨[],ps⟩⟩,[]) := by
  have A := streamCheck ps ws ok [] [] false
  have E : ws.isEmpty=false := by cases ws <;> first | contradiction | rfl
  simp only [E,Bool.not_false,Bool.false_or,List.append_nil] at A
  have Z : checkTick ⟨.between true,⟨(cells ws).reverse,[]⟩,⟨[],ps⟩⟩ =
    (⟨.ready,⟨(cells ws).reverse,[]⟩,⟨[],ps⟩⟩,[]) := rfl
  exact joinRun A (single Z)

theorem empty_bad (p : WordHead) :
    checkTick ⟨.between false,⟨[],[]⟩,p⟩=(⟨.bad,⟨[],[]⟩,p⟩,[]) := rfl

theorem truncated_bad (l : List PackedCell) (p : WordHead) (b : Bool) :
    checkTick ⟨.forward b,⟨l,[]⟩,p⟩=(⟨.bad,⟨l,[]⟩,p⟩,[]) := rfl

def erased (s : Trim) : Bool :=
  match s.phase,s.word.past,s.word.rest with
  | .tail,[],[] => true
  | _,_,_ => false

/-- Only the validated entry reaches this variant of tail traversal.
An actually erased final row is retained as a distinct zero boundary,
rather than asking the nonzero derivative trimmer to select a row. -/
def tailTick (s : Trim) : Trim × List Bool :=
  if erased s then (s,[]) else trimTick s

private theorem old_empty_bad (s : Trim) (h : erased s=true) :
    trimTick s=({s with phase := .bad},[]) := by
  rcases s with ⟨m,⟨l,r⟩⟩
  cases m <;> cases l <;> cases r <;> simp_all [erased,trimTick]

private theorem old_bad_idle (s : Trim) (n : Nat) (h : s.phase=.bad) :
    execute trimTick n s=(s,[]) := by
  have E : trimTick s=(s,[]) := by simp [trimTick,h]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem tailLift (s z : Trim) (n : Nat) (H : execute trimTick n s=(z,[])) (nz : z.phase≠.bad) :
    execute tailTick n s=(z,[]) := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih =>
    cases e : erased s with
    | true =>
      have B := old_empty_bad s e
      have W := old_bad_idle {s with phase := .bad} n rfl
      simp only [execute.eq_2,B,W,List.nil_append,Prod.mk.injEq,and_true] at H
      rw [← H] at nz
      exact False.elim (nz rfl)
    | false =>
      let a := trimTick s
      have H' : (let r := execute trimTick n a.1; (r.1,a.2++r.2))=(z,[]) := H
      have output := (Prod.mk.inj H').2
      have aEmpty : a.2=[] := (List.append_eq_nil_iff.mp output).1
      have E : execute trimTick n a.1=(z,[]) :=
        Prod.ext (Prod.mk.inj H').1 (List.append_eq_nil_iff.mp output).2
      have K := ih a.1 E
      have S : tailTick s=a := by simp [tailTick,e,a]
      simp only [execute.eq_2,S,K,aEmpty,List.nil_append]

private theorem packetBoundary (bs : List Bool) (l : List PackedCell) :
    boundary ((packet bs).reverse++l)=true := by
  simp [packet,List.reverse_append,boundary]

theorem tail_all_zero (w k : Nat) (pos : 0<w) :
    execute tailTick (k*zeroCost w) ⟨.tail,⟨(zeroSuffix w k).reverse,[]⟩⟩ =
      (⟨.tail,⟨[],[]⟩⟩,[]) := by
  apply tailLift
  · simpa only [List.append_nil] using PublicHigherDerivativeTrim.removeZeros w k [] pos rfl
  · intro E
    cases E

def tailCost (w earlier dropped : Nat) := dropped*zeroCost w+((w+2)+(earlier+1))

theorem tail_keep (w k : Nat) (earlier : List PackedCell) (bs : List Bool)
    (L : bs.length=w) (pos : 0<w) (B : boundary earlier.reverse=true) (nz : bs.any id=true) :
    execute tailTick (tailCost w earlier.length k)
      ⟨.tail,⟨((earlier++packet bs)++zeroSuffix w k).reverse,[]⟩⟩ =
      (⟨.done,⟨[],earlier++packet bs⟩⟩,[]) := by
  have E := PublicHigherDerivativeTrim.removeZeros w k ((packet bs).reverse++earlier.reverse) pos
    (packetBoundary bs earlier.reverse)
  have K := PublicHigherDerivativeTrim.keepTop bs earlier.reverse B nz
  simp only [L,List.length_reverse,List.reverse_reverse] at K
  apply tailLift
  · simpa only [tailCost,List.reverse_append,List.append_assoc] using joinRun E K
  · intro E
    cases E

inductive Tag where | smaller | again
  deriving DecidableEq

inductive CompareMode where | forward | leftBack (tag : Tag) | rightBack (tag : Tag) | done (tag : Tag)

structure Compare where
  mode : CompareMode
  word : PackedHead
  divisor : PackedHead

/-- In a canonical equal-width pair, the first exhausted physical
stream gives the relative degree. Equality must continue canceling. -/
def compareTick (s : Compare) : Compare × List Bool :=
  match s.mode with
  | .forward =>
    match s.word.rest,s.divisor.rest with
    | a::as,b::bs => (⟨.forward,⟨a::s.word.past,as⟩,⟨b::s.divisor.past,bs⟩⟩,[])
    | [],_::_ => ({s with mode := .leftBack .smaller},[])
    | _,_ => ({s with mode := .leftBack .again},[])
  | .leftBack tag =>
    match s.word.past with
    | a::as => ({s with word := ⟨as,a::s.word.rest⟩},[])
    | [] => ({s with mode := .rightBack tag},[])
  | .rightBack tag =>
    match s.divisor.past with
    | b::bs => ({s with divisor := ⟨bs,b::s.divisor.rest⟩},[])
    | [] => ({s with mode := .done tag},[])
  | .done _ => (s,[])

private theorem compareForward (x y lx ly : List PackedCell) :
    let n := min x.length y.length
    execute compareTick (n+1) ⟨.forward,⟨lx,x⟩,⟨ly,y⟩⟩ =
      (⟨.leftBack (if x.length<y.length then .smaller else .again),
        ⟨(x.take n).reverse++lx,x.drop n⟩,⟨(y.take n).reverse++ly,y.drop n⟩⟩,[]) := by
  induction x generalizing y lx ly with
  | nil => cases y <;> simp [execute,compareTick]
  | cons a xs ih =>
    cases y with
    | nil => simp [execute,compareTick]
    | cons b ys =>
      have K := ih ys (a::lx) (b::ly)
      have I : min (xs.length+1) (ys.length+1)=min xs.length ys.length+1 := by omega
      simp only [List.length_cons,I]
      rw [execute.eq_2]
      simp [compareTick,K,List.reverse_cons,List.append_assoc]

private theorem compareLeft (l r : List PackedCell) (g : PackedHead) (t : Tag) :
    execute compareTick (l.length+1) ⟨.leftBack t,⟨l,r⟩,g⟩ =
      (⟨.rightBack t,⟨[],l.reverse++r⟩,g⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [compareTick,ih,List.reverse_cons,List.append_assoc]

private theorem compareRight (l r : List PackedCell) (g : PackedHead) (t : Tag) :
    execute compareTick (l.length+1) ⟨.rightBack t,g,⟨l,r⟩⟩ =
      (⟨.done t,g,⟨[],l.reverse++r⟩⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [compareTick,ih,List.reverse_cons,List.append_assoc]

def compareCost (x y : Nat) := (min x y+1)+(min x y+1)+(min x y+1)

theorem compare_exact (x y : List PackedCell) :
    execute compareTick (compareCost x.length y.length) ⟨.forward,⟨[],x⟩,⟨[],y⟩⟩ =
      (⟨.done (if x.length<y.length then .smaller else .again),⟨[],x⟩,⟨[],y⟩⟩,[]) := by
  let n := min x.length y.length
  let t := if x.length<y.length then Tag.smaller else .again
  have A := compareForward x y [] []
  simp only [List.append_nil] at A
  have B := compareLeft (x.take n).reverse (x.drop n) ⟨(y.take n).reverse,y.drop n⟩ t
  have C := compareRight (y.take n).reverse (y.drop n) ⟨[],x⟩ t
  have xL : (x.take n).length=n := by rw [List.length_take]; dsimp [n]; omega
  have yL : (y.take n).length=n := by rw [List.length_take]; dsimp [n]; omega
  simp only [List.length_reverse,xL,List.reverse_reverse,List.take_append_drop] at B
  simp only [List.length_reverse,yL,List.reverse_reverse,List.take_append_drop] at C
  exact joinRun (joinRun A B) C

open PublicRemainderCancel (Call callTick)

structure Parked where
  roles : TapeRoles
  tapes : ThreeTapes
  multiplier : WordHead
  left : List Cell
  here : List Cell
  master : WordHead
  input : PackedHead
  output : PackedHead
  fixed : Fixed

def park (r : Row) : Parked :=
  ⟨r.frame.roles,r.frame.tapes,r.frame.multiplier,r.frame.left,r.frame.here,r.master,r.input,r.output,r.fixed⟩

def restore (r : Parked) (q : WordHead) : Row :=
  ⟨⟨r.roles,r.tapes,q,r.multiplier,r.left,r.here⟩,r.master,r.input,r.output,r.fixed⟩

theorem restore_same (r : Row) : restore (park r) r.frame.modulus=r := by
  rcases r with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_⟩
  rfl

inductive State where
  | prior (s : Call)
  | checking (hold : Parked) (g : PackedHead) (factor : WordHead) (s : Check)
  | trimming (r : Row) (g : PackedHead) (factor : WordHead) (s : Trim)
  | comparing (r : Row) (factor : WordHead) (s : Compare)
  | ready (tag : Tag) (r : Row) (g work : PackedHead) (factor : WordHead)
  | zero (r : Row) (g work : PackedHead) (factor : WordHead)
  | malformed (r : Row) (g work : PackedHead) (factor : WordHead)
  | pure (r : Row) (g work : PackedHead) (factor : WordHead)

private def priorDone : Call → Option (Bool × Row × PackedHead × PackedHead × WordHead)
  | .ready r g x f => some (false,r,g,x,f)
  | .pure r g x f => some (true,r,g,x,f)
  | _ => none

def admit (v : Bool × Row × PackedHead × PackedHead × WordHead) : State :=
  let (b,r,g,x,f) := v
  if b then .pure r g x f
  else .checking (park r) g f ⟨.between false,x,r.frame.modulus⟩

private def checkDone (s : Check) : Option (Bool × Check) :=
  match s.mode with
  | .ready => some (true,s)
  | .bad => some (false,s)
  | _ => none

private def leaveCheck (h : Parked) (g : PackedHead) (f : WordHead) (v : Bool × Check) : State :=
  if v.1 then .trimming (restore h v.2.ruler) g f ⟨.tail,v.2.word⟩
  else .malformed (restore h v.2.ruler) g v.2.word f

inductive TrimExit where | kept | zero | bad

private def trimDone (s : Trim) : Option (TrimExit × Trim) :=
  match s.phase with
  | .done => some (.kept,s)
  | .bad => some (.bad,s)
  | _ => if erased s then some (.zero,s) else none

private def leaveTrim (r : Row) (g : PackedHead) (f : WordHead) (v : TrimExit × Trim) : State :=
  match v.1 with
  | .kept => .comparing r f ⟨.forward,v.2.word,g⟩
  | .zero => .zero r g v.2.word f
  | .bad => .malformed r g v.2.word f

private def compareDone (s : Compare) : Option (Tag × Compare) :=
  match s.mode with
  | .done t => some (t,s)
  | _ => none

/-- Zero is a tagged empty work tape after physical clearing, not a
created canonical zero word or a result from malformed input. -/
def tick : State → State × List Bool
  | .prior s =>
    match priorDone s with
    | some v => (admit v,[])
    | none => let a := callTick s; (.prior a.1,a.2)
  | .checking h g f s =>
    match checkDone s with
    | some v => (leaveCheck h g f v,[])
    | none => let a := checkTick s; (.checking h g f a.1,a.2)
  | .trimming r g f s =>
    match trimDone s with
    | some v => (leaveTrim r g f v,[])
    | none => let a := tailTick s; (.trimming r g f a.1,a.2)
  | .comparing r f s =>
    match compareDone s with
    | some (t,z) => (.ready t r z.divisor z.word f,[])
    | none => let a := compareTick s; (.comparing r f a.1,a.2)
  | s@(.ready _ _ _ _ _) | s@(.zero _ _ _ _) | s@(.malformed _ _ _ _) | s@(.pure _ _ _ _) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) : State := .prior (PublicRemainderCancel.fromRaw p bs)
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


private theorem throughPrior (s z : Call) (v : Bool × Row × PackedHead × PackedHead × WordHead)
    (out : List Bool) (t : Nat) (H : ChargedSegment callTick s z out t) (D : priorDone z=some v) :
    ChargedSegment tick (.prior s) (admit v) out (t+1) := by
  apply reaches callTick tick priorDone State.prior admit _ _ _ _ _ _ _ _ H D
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    cases s <;> simp only [priorDone,reduceCtorEq] at h
    all_goals rfl

private theorem throughValidate (h : Parked) (g : PackedHead) (f : WordHead) (s z : Check) (t : Nat)
    (H : execute checkTick t s=(z,[])) (D : z.mode=.ready) :
    ChargedSegment tick (.checking h g f s) (leaveCheck h g f (true,z)) [] (t+1) := by
  have E : checkDone z=some (true,z) := by simp [checkDone,D]
  apply reaches checkTick tick checkDone (fun s => .checking h g f s) (leaveCheck h g f)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    cases e : s.mode <;> simp_all [checkDone,checkTick]

private theorem throughTrim (r : Row) (g : PackedHead) (f : WordHead) (s z : Trim) (t : Nat)
    (H : execute tailTick t s=(z,[])) (tag : TrimExit) (D : trimDone z=some (tag,z)) :
    ChargedSegment tick (.trimming r g f s) (leaveTrim r g f (tag,z)) [] (t+1) := by
  apply reaches tailTick tick trimDone (fun s => .trimming r g f s) (leaveTrim r g f)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ D
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    by_cases E : erased s
    · simp [tailTick,E]
    · cases e : s.phase <;> simp_all [trimDone,tailTick,trimTick]

private theorem throughCompare (r : Row) (f : WordHead) (s z : Compare) (t : Nat) (tag : Tag)
    (H : execute compareTick t s=(z,[])) (D : z.mode=.done tag) :
    ChargedSegment tick (.comparing r f s) (.ready tag r z.divisor z.word f) [] (t+1) := by
  have E : compareDone z=some (tag,z) := by simp [compareDone,D]
  apply reaches compareTick tick compareDone (fun s => .comparing r f s)
    (fun v => .ready v.1 r v.2.divisor v.2.word f) _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    cases v
    simp only [tick,h]
  · intro s v h
    cases e : s.mode <;> simp_all [compareDone,compareTick]

theorem pure_unchanged (s : Call) (r : Row) (g x : PackedHead) (f : WordHead) (ev : List Bool) (t : Nat)
    (H : ChargedSegment callTick s (.pure r g x f) ev t) :
    ChargedSegment tick (.prior s) (.pure r g x f) ev (t+1) :=
  throughPrior s (.pure r g x f) (true,r,g,x,f) ev t H rfl

section Algebra

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicNonmonicPowerIngress.mountedWidth p

private theorem wpos (p : Nat) : 0<mountedWidth p := by
  unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth
  omega

private theorem wfit (p : Nat) : p<2^mountedWidth p := by
  unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p≤2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem padded_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs) = packet (canonicalBits (mountedWidth p) a.val) ++ paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  simp only [PublicNonmonicPowerIngress.padded_word,mountedWidth]

private theorem padded_append (xs ys : List (ZMod p)) :
    paddedCoefficients (xs++ys)=paddedCoefficients xs++paddedCoefficients ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,padded_cons,ih,List.append_assoc]

private theorem padded_snoc (xs : List (ZMod p)) (a : ZMod p) :
    paddedCoefficients (xs++[a]) = paddedCoefficients xs++packet (canonicalBits (mountedWidth p) a.val) := by
  rw [padded_append,padded_cons]
  change paddedCoefficients xs ++ (packet (canonicalBits (mountedWidth p) a.val) ++ []) = _
  rw [List.append_nil]

private theorem padded_boundary (xs : List (ZMod p)) :
    boundary (paddedCoefficients xs).reverse=true := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton a xs ih =>
    rw [padded_snoc,List.reverse_append]
    exact packetBoundary _ _

private theorem represented_zeros (n : Nat) : represented id (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,represented,bitN,ih]

private theorem canon_zero (n : Nat) : canonicalBits n 0=List.replicate n false := by
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · rw [readCanonicalBits n 0 (Nat.two_pow_pos n),represented_zeros]

private theorem padded_zeros (n : Nat) :
    paddedCoefficients (List.replicate n (0 : ZMod p))=zeroSuffix (mountedWidth p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',padded_snoc,ih,zeroSuffix,ZMod.val_zero,canon_zero]

private theorem any_id_zero (xs : List Bool) : xs.any id=false ↔ represented id xs=0 := by
  induction xs with
  | nil => simp [represented]
  | cons b xs ih => cases b <;> simp [represented,bitN,ih]

private theorem bits_nz (a : ZMod p) (h : a≠0) :
    (canonicalBits (mountedWidth p) a.val).any id=true := by
  cases e : (canonicalBits (mountedWidth p) a.val).any id
  · have H := (any_id_zero _).1 e
    rw [readCanonicalBits _ _ (Nat.lt_trans (ZMod.val_lt a) (wfit p))] at H
    exact (h ((ZMod.val_eq_zero a).1 H)).elim
  · rfl

private theorem padded_cells (cs : List (ZMod p)) :
    cells (cs.map fun a => canonicalBits (mountedWidth p) a.val)=paddedCoefficients cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change packet (canonicalBits (mountedWidth p) a.val)++cells (cs.map fun a => canonicalBits (mountedWidth p) a.val)=_
    rw [ih,padded_cons]

private theorem padded_length (cs : List (ZMod p)) :
    (paddedCoefficients cs).length=cs.length*(mountedWidth p+1) := by
  induction cs with
  | nil => simp [paddedCoefficients,framedWords]
  | cons a cs ih =>
    simp [padded_cons,packet,canonicalBits_length,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
    omega

theorem check_padded (cs : List (ZMod p)) (ne : cs≠[]) :
    let q : WordHead := ⟨[],canonicalBits (mountedWidth p) p⟩
    execute checkTick (checkCost (mountedWidth p) cs.length) ⟨.between false,⟨[],paddedCoefficients cs⟩,q⟩ =
      (⟨.ready,⟨(paddedCoefficients cs).reverse,[]⟩,q⟩,[]) := by
  let ws := cs.map fun a => canonicalBits (mountedWidth p) a.val
  let ps := canonicalBits (mountedWidth p) p
  have W : ws≠[] := by simpa [ws] using ne
  have R : ∀ a ∈ ws, a.length=ps.length ∧ a≠[] ∧ represented id a<represented id ps := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨by simp [ps,canonicalBits_length],?_,?_⟩
    · intro Z
      have L := canonicalBits_length (mountedWidth p) b.val
      rw [Z,List.length_nil] at L
      have := wpos p
      omega
    · rw [readCanonicalBits _ _ (Nat.lt_trans (ZMod.val_lt b) (wfit p)),readCanonicalBits _ _ (wfit p)]
      exact ZMod.val_lt b
  have E := check_exact ps ws W R
  rw [show cells ws=paddedCoefficients cs from padded_cells cs] at E
  simpa only [ps,ws,canonicalBits_length,List.length_map] using E

private theorem tail_padded (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (k : Nat) :
    let src := paddedCoefficients ((pre++[a])++List.replicate k 0)
    execute tailTick (tailCost (mountedWidth p) (paddedCoefficients pre).length k)
      ⟨.tail,⟨src.reverse,[]⟩⟩ = (⟨.done,⟨[],paddedCoefficients (pre++[a])⟩⟩,[]) := by
  have W := tail_keep (mountedWidth p) k (paddedCoefficients pre) (canonicalBits (mountedWidth p) a.val)
    (canonicalBits_length _ _) (wpos p) (padded_boundary pre) (bits_nz a ha)
  dsimp only
  rw [padded_append,padded_zeros,padded_snoc]
  exact W

private theorem compare_padded (xs gs : List (ZMod p))
    (X : CanonicalDense xs) (G : CanonicalDense gs) :
    let tx := if (ofDense xs).natDegree < (ofDense gs).natDegree then Tag.smaller else .again
    let x := paddedCoefficients xs
    let g := paddedCoefficients gs
    execute compareTick (compareCost x.length g.length) ⟨.forward,⟨[],x⟩,⟨[],g⟩⟩ =
      (⟨.done tx,⟨[],x⟩,⟨[],g⟩⟩,[]) := by
  have hx : 0<xs.length := by rcases X with h | h <;> omega
  have hg : 0<gs.length := by rcases G with h | h <;> omega
  have eq : ((paddedCoefficients xs).length < (paddedCoefficients gs).length) ↔
      (ofDense xs).natDegree < (ofDense gs).natDegree := by
    rw [padded_length,padded_length,ofDense_degree xs X,ofDense_degree gs G]
    rw [Nat.mul_lt_mul_right (by omega : 0<mountedWidth p+1)]
    omega
  simpa only [eq] using compare_exact (paddedCoefficients xs) (paddedCoefficients gs)

def admitCost (p n : Nat) := 1+(checkCost (mountedWidth p) n+1)

private theorem checked_entry (s : Call) (r : Row) (g : PackedHead) (f : WordHead)
    (cs : List (ZMod p)) (ne : cs≠[]) (out : List Bool) (t : Nat)
    (R : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (H : ChargedSegment callTick s (.ready r g ⟨[],paddedCoefficients cs⟩ f) out t) :
    ChargedSegment tick (.prior s)
      (.trimming r g f ⟨.tail,⟨(paddedCoefficients cs).reverse,[]⟩⟩) out (t+admitCost p cs.length) := by
  let src : PackedHead := ⟨[],paddedCoefficients cs⟩
  let q := r.frame.modulus
  let a : Check := ⟨.between false,src,q⟩
  let b : Check := ⟨.ready,⟨(paddedCoefficients cs).reverse,[]⟩,q⟩
  have W := throughPrior s (.ready r g src f) (false,r,g,src,f) out t H rfl
  change ChargedSegment tick (.prior s) (.checking (park r) g f a) out (t+1) at W
  have E : execute checkTick (checkCost (mountedWidth p) cs.length) a=(b,[]) := by
    simpa only [a,b,src,q,R] using check_padded cs ne
  have Z := throughValidate (park r) g f a b _ E rfl
  have T : leaveCheck (park r) g f (true,b)=.trimming r g f ⟨.tail,b.word⟩ := by
    simp [leaveCheck,b,q,restore_same]
  rw [T] at Z
  simpa only [List.append_nil,admitCost,Nat.add_assoc,b] using W.join Z

def finishCost (p n l k nx ng : Nat) :=
  admitCost p n+(tailCost (mountedWidth p) l k+1)+(compareCost nx ng+1)

def zeroCostTotal (p k : Nat) := admitCost p k+(k*zeroCost (mountedWidth p)+1)

/-- Genuinely all zero cancellation reaches an empty, already-cleared
work tape, distinct from malformed and without a fake zero remount. -/
theorem finish_zero (s : Call) (r : Row) (g : PackedHead) (f : WordHead)
    (k : Nat) (pos : 0<k) (ev : List Bool) (t : Nat)
    (R : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (H : ChargedSegment callTick s (.ready r g ⟨[],paddedCoefficients (List.replicate k (0 : ZMod p))⟩ f) ev t) :
    ChargedSegment tick (.prior s) (.zero r g ⟨[],[]⟩ f) ev (t+zeroCostTotal p k) := by
  let xs := List.replicate k (0 : ZMod p)
  have L : xs.length=k := List.length_replicate
  have nonempty : xs≠[] := by
    intro Z
    rw [Z,List.length_nil] at L
    omega
  have W := checked_entry s r g f xs nonempty ev t R H
  have E : paddedCoefficients xs=zeroSuffix (mountedWidth p) k := padded_zeros k
  rw [E,L] at W
  have E := tail_all_zero (mountedWidth p) k (wpos p)
  have C := throughTrim r g f _ _ _ E .zero rfl
  simpa only [leaveTrim,zeroCostTotal,List.append_nil,Nat.add_assoc] using W.join C

/-- A nonzero remainder packet is trimmed in place. Its exact old divisor
and all of the parked normalized dividend survive. A smaller tag therefore
means the actual remainder degree is below the actual divisor degree. -/
theorem finish_kept (s : Call) (r : Row) (f : WordHead) (pre gs : List (ZMod p)) (a : ZMod p)
    (ha : a≠0) (G : CanonicalDense gs) (k : Nat) (ev : List Bool) (t : Nat)
    (R : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (H : ChargedSegment callTick s
      (.ready r ⟨[],paddedCoefficients gs⟩ ⟨[],paddedCoefficients ((pre++[a])++List.replicate k 0)⟩ f) ev t) :
    let cs := (pre++[a])++List.replicate k 0
    let x := paddedCoefficients (pre++[a])
    let g := paddedCoefficients gs
    let tag := if (ofDense cs).natDegree < (ofDense gs).natDegree then Tag.smaller else .again
    ChargedSegment tick (.prior s) (.ready tag r ⟨[],g⟩ ⟨[],x⟩ f) ev
      (t+finishCost p cs.length (paddedCoefficients pre).length k x.length g.length) ∧
    readPadded x=some (pre.length,ofDense cs) := by
  let cs := (pre++[a])++List.replicate k 0
  let x := paddedCoefficients (pre++[a])
  let g := paddedCoefficients gs
  have nonempty : cs≠[] := by intro Z; simp [cs] at Z
  have W := checked_entry s r ⟨[],g⟩ f cs nonempty ev t R H
  have E := tail_padded pre a ha k
  have C := throughTrim r ⟨[],g⟩ f _ _ _ E .kept rfl
  have canon := PublicHigherDerivativeTrim.canonical_kept pre a ha
  have cmp := compare_padded (pre++[a]) gs canon G
  have comp := throughCompare r f _ _ _ _ cmp rfl
  have value : ofDense cs=ofDense (pre++[a]) := PublicHigherDerivativeTrim.trailing_zeros _ k
  have parse := readPadded_padded (pre++[a]) canon
  refine ⟨?_,?_⟩
  · simpa only [cs,x,g,leaveTrim,finishCost,value,List.append_nil,Nat.add_assoc] using (W.join C).join comp
  · change readPadded x=some (pre.length,ofDense cs)
    rw [value]
    simpa only [x,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] using parse

private theorem dense_zero_rows (cs : List (ZMod p)) (Z : ofDense cs=0) :
    cs=List.replicate cs.length 0 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_replicate]
  by_cases L : i<cs.length
  · rw [ite_eq_left L,List.getElem?_eq_getElem L]
    have H := congrArg (fun f : (ZMod p)[X] => f.coeff i) Z
    rw [coeff_zero] at H
    change cs[i]?.getD 0=0 at H
    rw [List.getElem?_eq_getElem L] at H
    exact congrArg some H
  · rw [List.getElem?_eq_none (by omega),ite_eq_right L]

/-- Every authenticated nonempty padded result takes precisely the
semantic zero or canonical nonzero continuation. The selector itself
consults only the actual erased boundary or the measured span, not this
proof-level disjunction or a supplied host answer. -/
theorem finish_classification (s : Call) (r : Row) (f : WordHead) (cs gs : List (ZMod p))
    (ne : cs≠[]) (G : CanonicalDense gs) (ev : List Bool) (t : Nat)
    (R : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (H : ChargedSegment callTick s
      (.ready r ⟨[],paddedCoefficients gs⟩ ⟨[],paddedCoefficients cs⟩ f) ev t) :
    (ofDense cs=0 ∧ ChargedSegment tick (.prior s)
        (.zero r ⟨[],paddedCoefficients gs⟩ ⟨[],[]⟩ f) ev (t+zeroCostTotal p cs.length)) ∨
    (ofDense cs≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p) (k : Nat),
      let tag := if (ofDense cs).natDegree < (ofDense gs).natDegree then Tag.smaller else .again
      let x := paddedCoefficients (pre++[a])
      let g := paddedCoefficients gs
      a≠0 ∧ cs=(pre++[a])++List.replicate k 0 ∧
      ChargedSegment tick (.prior s) (.ready tag r ⟨[],g⟩ ⟨[],x⟩ f) ev
        (t+finishCost p cs.length (paddedCoefficients pre).length k x.length g.length) ∧
      readPadded x=some (pre.length,ofDense cs)) := by
  by_cases Z : ofDense cs=0
  · have E := dense_zero_rows cs Z
    have H' := H
    nth_rw 1 [E] at H'
    exact Or.inl ⟨Z,finish_zero s r ⟨[],paddedCoefficients gs⟩ f cs.length
      (List.length_pos_iff.mpr ne) ev t R H'⟩
  · obtain ⟨pre,a,k,ha,E⟩ := PublicHigherDerivativeTrim.highestNonzero cs Z
    have H' := H
    rw [E] at H'
    have W := finish_kept s r f pre gs a ha G k ev t R H'
    refine Or.inr ⟨Z,pre,a,k,ha,E,?_⟩
    rw [E]
    exact W

end Algebra

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision
