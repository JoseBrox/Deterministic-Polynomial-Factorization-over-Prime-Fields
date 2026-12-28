import PrimeFieldFactorization.ConductorSignedCoefficientTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorUniformSignedIngress
open ConductorRemainderTape (classify)
abbrev Signed := ConductorSignedCoefficientTape.State

namespace Reset
inductive Mode where | forward | back | ready
  deriving DecidableEq

structure State where
  mode : Mode
  left : List Cell
  right : List Cell

private def zeroRow (d : Digit) : Digit := ⟨false,false,d.p⟩

def tick (s : State) : State × List Bool :=
  match s.mode,s.right,s.left with
  | .forward,.raw d::ds,l => (⟨.forward,.raw (zeroRow d)::l,ds⟩,[])
  | .forward,.stop::r,d::ds => (⟨.back,ds,d::.stop::r⟩,[])
  | .back,.raw d::ds,a::as => (⟨.back,as,a::.raw d::ds⟩,[])
  | .back,.start::r,l => (⟨.ready,.start::l,r⟩,[])
  | _,_,_ => (s,[])

private theorem next {s z : State} (h : tick s=(z,[])) (n : Nat) :
    execute tick (n+1) s=execute tick n z := by simp only [execute.eq_2,h,List.nil_append]

private theorem scan (rows : List Digit) (l r : List Cell) :
    execute tick rows.length ⟨.forward,l,rows.map .raw++r⟩ =
      (⟨.forward,(rows.map zeroRow).reverse.map .raw++l,r⟩,[]) := by
  induction rows generalizing l with
  | nil => rfl
  | cons d ds ih =>
    have H : tick ⟨.forward,l,(d::ds).map .raw++r⟩ = (⟨.forward,.raw (zeroRow d)::l,ds.map .raw++r⟩,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

private def backAt (rows : List Digit) (tail : List Cell) : State :=
  match rows with
  | [] => ⟨.back,[],.start::tail⟩
  | d::ds => ⟨.back,ds.map .raw++[.start],.raw d::tail⟩

private theorem back (rows : List Digit) (tail : List Cell) :
    execute tick (rows.length+1) (backAt rows tail) = (⟨.ready,[.start],rows.reverse.map .raw++tail⟩,[]) := by
  induction rows generalizing tail with
  | nil => rfl
  | cons d ds ih =>
    have H : tick (backAt (d::ds) tail)=(backAt ds (.raw d::tail),[]) := by cases ds <;> rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem canonical (rows : List Digit) :
    rows.map zeroRow=encode rows.length 0 0 (represented Digit.p rows) := by
  induction rows with
  | nil => rfl
  | cons d ds ih =>
    have L : low (bitN d.p+2*represented Digit.p ds)=d.p := by cases d.p <;> simp [low,bitN] <;> omega
    have H : (bitN d.p+2*represented Digit.p ds)/2=represented Digit.p ds := by cases d.p <;> simp [bitN] <;> omega
    simp only [List.map_cons,List.length_cons,represented,encode,L,H,Nat.zero_div,← ih]
    rfl

def cost (n : Nat) := 2*n+2

/-- Literally zero both residue columns of the original workspace and
rewind. The unchanged divisor column is the canonical original q word;
no replacement scratch bank or remount of q is used. -/
theorem reuse (n q : Nat) (rows : List Digit) (tail : List Cell)
    (L : rows.length=n) (Q : represented Digit.p rows=q) :
    execute tick (cost n) ⟨.forward,[.start],rows.map .raw++ .stop::tail⟩ =
      (⟨.ready,[.start],(encode n 0 0 q).map .raw++ .stop::tail⟩,[]) := by
  let ds := rows.map zeroRow
  let mid : State := ⟨.forward,ds.reverse.map .raw++[.start],.stop::tail⟩
  have E := scan rows [.start] (.stop::tail)
  rw [L] at E
  have H : tick mid=(backAt ds.reverse (.stop::tail),[]) := by
    cases C : ds.reverse <;> simp [mid,tick,backAt,C]
  have B := back ds.reverse (.stop::tail)
  have D : ds.reverse.length=n := by simp [ds,L]
  have C : ds=encode n 0 0 q := by rw [← L,← Q]; exact canonical rows
  rw [D,List.reverse_reverse,C] at B
  rw [show cost n=n+((n+1)+1) by simp [cost]; omega,execute_add,E]
  change execute tick ((n+1)+1) mid = _
  rw [next H,C]
  exact B

/-- Only the first two occupied rows are special. The width is the
original raw run through its existing stop, not an incoming numeral. -/
inductive TwoPhase where
  | low | second | high

inductive ReseedState where
  | writing (phase : TwoPhase) (left right : List Cell)
  | original (s : State)

/-- Transfer the actual trial return's divisor head, without remounting. -/
def startTwo (left right : List Cell) : ReseedState := .writing .low left right

private def twoNext : TwoPhase → TwoPhase
  | .low => .second
  | .second | .high => .high

private def twoValue : TwoPhase → Nat
  | .low => 2
  | .second => 1
  | .high => 0

private def twoRow : TwoPhase → Digit
  | .second => ⟨false,false,true⟩
  | .low | .high => ⟨false,false,false⟩

/-- Replace only the original forward row's written digit. Its actual
move, stop turn, and complete backwards scan are the old operations.
A stop before both special digits cannot enter the rewind. -/
def reseedTwoTick : ReseedState → ReseedState × List Bool
  | .writing p l (.raw _::r) =>
    (.writing (twoNext p) (.raw (twoRow p)::l) r,[])
  | .writing .high (a::l) (.stop::r) =>
    let z := tick ⟨.forward,a::l,.stop::r⟩
    (.original z.1,z.2)
  | .original s =>
    let z := tick s
    (.original z.1,z.2)
  | s => (s,[])

private def twoWords : Nat → TwoPhase → List Digit
  | 0,_ => []
  | n+1,p => twoRow p::twoWords n (twoNext p)

private def twoPhaseAfter : Nat → TwoPhase → TwoPhase
  | 0,p => p
  | n+1,p => twoPhaseAfter n (twoNext p)

private theorem twoEncode (n : Nat) (p : TwoPhase) :
    twoWords n p=encode n 0 0 (twoValue p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change twoRow p::twoWords n (twoNext p)=_
    rw [ih]
    cases p <;> rfl

private theorem twoHigh (n : Nat) : twoPhaseAfter n .high=.high := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem twoFilled (w : Nat) (W : 2≤w) : twoPhaseAfter w .low=.high := by
  rw [show w=(w-2)+2 by omega]
  exact twoHigh (w-2)

private theorem twoScan (rows : List Digit) (p : TwoPhase) (l r : List Cell) :
    execute reseedTwoTick rows.length (.writing p l (rows.map .raw++r)) =
      (.writing (twoPhaseAfter rows.length p)
        ((twoWords rows.length p).reverse.map .raw++l) r,[]) := by
  induction rows generalizing p l with
  | nil => rfl
  | cons d ds ih =>
    have H : reseedTwoTick (.writing p l ((d::ds).map .raw++r)) =
        (.writing (twoNext p) (.raw (twoRow p)::l) (ds.map .raw++r),[]) := rfl
    rw [List.length_cons,execute.eq_2,H]
    simp only [List.nil_append]
    rw [ih]
    simp [twoPhaseAfter,twoWords,List.reverse_cons,List.append_assoc]

private theorem twoOriginal (s : State) (n : Nat) :
    execute reseedTwoTick n (.original s) =
      let z := execute tick n s
      (.original z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [reseedTwoTick,ih]

/-- Same occupied rows and sentinels, but canonical divisor 2 even if
the old trial discovered another divisor. This is the ordinary reset
clock, not a second rewrite or a second rewind. -/
theorem reuseTwo (w : Nat) (rows : List Digit) (tail : List Cell)
    (L : rows.length=w) (W : 2≤w) :
    execute reseedTwoTick (cost w) (startTwo [.start] (rows.map .raw++ .stop::tail)) =
      (.original ⟨.ready,[.start],(encode w 0 0 2).map .raw++ .stop::tail⟩,[]) := by
  let made := twoWords w .low
  let left := made.reverse.map Cell.raw++[.start]
  let r := Cell.stop::tail
  let z := backAt made.reverse r
  have E : made=encode w 0 0 2 := twoEncode w .low
  have K : made.reverse.length=w := by simp only [List.length_reverse,E,encode_length]
  have F := twoScan rows .low [.start] r
  rw [L,twoFilled w W] at F
  have H : reseedTwoTick (.writing .high left r) = (.original z,[]) := by
    cases C : made.reverse <;> simp [left,r,z,backAt,reseedTwoTick,tick,C]
  have B := back made.reverse r
  rw [K,List.reverse_reverse] at B
  change execute tick (w+1) z =
    (⟨.ready,[.start],made.map .raw++r⟩,[]) at B
  have J : execute reseedTwoTick (w+1) (.original z) =
      (.original ⟨.ready,[.start],(encode w 0 0 2).map .raw++r⟩,[]) := by
    rw [twoOriginal,B,E]
  change execute reseedTwoTick (cost w) (.writing .low [.start] (rows.map .raw++r)) = _
  rw [show cost w=w+((w+1)+1) by simp [cost]; omega,execute_add,F]
  change execute reseedTwoTick ((w+1)+1) (.writing .high left r) = _
  rw [execute.eq_2,H]
  simpa only [List.nil_append] using J

end Reset

inductive Token where | sign (negative : Bool) | bit (value : Bool) | endField | stop
  deriving DecidableEq

structure Cursor where
  past : List Token
  rest : List Token

structure Aux where
  (qoutL qoutR destL destR : List Bool)

inductive State where
  | await (c : Cursor) (d : ConductorRemainderTape.State) (sp mp : List Bool) (aux : Aux)
  | load (c : Cursor) (d : ConductorRemainderTape.State) (sign mag : WordHead) (ruler : List Unit) (aux : Aux)
  | rewindInput (c : Cursor) (d : ConductorRemainderTape.State) (sign mag : WordHead) (ruler : List Unit) (aux : Aux)
  | reducing (c : Cursor) (s : Signed)
  | emitted (c : Cursor) (d : ConductorSignedCoefficientTape.Retained) (l r : WordHead)
  | drain (c : Cursor) (d : ConductorSignedCoefficientTape.Retained) (l r : WordHead)
  | reset (c : Cursor) (d : Reset.State) (sp mp : List Bool) (aux : Aux)
  | stopped (c : Cursor) (d : ConductorRemainderTape.State) (sp mp : List Bool) (aux : Aux)

/-- A single flat tagged input with one reusable magnitude staging head,
one reusable divisor workspace, and fixed output/header/auxiliary
heads. Length is read from the field terminator, not an external count.
Reclaim appends past used output and magnitude cells on the *same* tapes
and clears the exact same divisor workspace. It does not allocate a
bank for the next field, nor does it claim bounded total space. -/
def tick : State → State × List Bool
  | s@(.await c d sp mp aux) =>
    match c.rest with
    | .sign neg::rest => (.load ⟨.sign neg::c.past,rest⟩ d ⟨sp,[neg]⟩ ⟨mp,[]⟩ [] aux,[])
    | .stop::rest => (.stopped ⟨.stop::c.past,rest⟩ d sp mp aux,[])
    | _ => (s,[])
  | s@(.load c d h m ruler aux) =>
    match c.rest with
    | .bit b::rest => (.load ⟨.bit b::c.past,rest⟩ d h ⟨b::m.past,m.rest.tail⟩ (()::ruler) aux,[])
    | .endField::rest => (.rewindInput ⟨.endField::c.past,rest⟩ d h m ruler aux,[])
    | _ => (s,[])
  | s@(.rewindInput c d h m ruler aux) =>
    match ruler,m.past with
    | [],_ => (.reducing c (.input h ⟨{d with input := m.rest},m.past,aux.qoutL,aux.qoutR⟩ aux.destL aux.destR),[])
    | _::r,b::bs => (.rewindInput c d h ⟨bs,b::m.rest⟩ r aux,[])
    | _,_ => (s,[])
  | .reducing c (.done d l r) => (.emitted c d l r,[])
  | .reducing c s => (.reducing c (ConductorSignedCoefficientTape.tick s).1,[])
  | .emitted c d l r => (.drain c d l r,[])
  | s@(.drain c d l r) =>
    match l.rest,r.rest with
    | [],[] => (.reset c ⟨.forward,d.divider.core.left,d.divider.core.right⟩
        d.sign.past d.divider.qPast ⟨d.divider.expLeft,d.divider.expRight,l.past,r.past⟩,[])
    | a::as,b::bs => (.drain c d (l.advance a as) (r.advance b bs),[])
    | _,_ => (s,[])
  | .reset c d sp mp aux =>
    match d.mode with
    | .ready => (.await c ⟨.ready .zero,[],d.left,d.right⟩ sp mp aux,[])
    | _ => (.reset c (Reset.tick d).1 sp mp aux,[])
  | s@(.stopped _ _ _ _ _) => (s,[])

def zeroCore (n q : Nat) (tail : List Cell) : ConductorRemainderTape.State :=
  ConductorRemainderTape.ready .zero [] (encode n 0 0 q) tail

def field (w x : Nat) (neg : Bool) : List Token :=
  .sign neg :: ((canonicalBits w x).reverse.map .bit ++ [.endField])

/-- The arithmetic acquisition stops at the actual canonical output
heads, before a chosen owner advances them. The original controller
uses the same transitions and still drains them when requested. -/
def stepping (pause : Bool) (s : State) : State × List Bool :=
  match s with
  | .emitted _ _ _ _ => if pause then (s,[]) else tick s
  | _ => tick s

@[simp] theorem stepping_false : stepping false = tick := by
  funext s
  cases s <;> rfl

private theorem next {f : State → State × List Bool} {s z : State} (h : f s=(z,[])) (n : Nat) :
    execute f (n+1) s=execute f n z := by simp only [execute.eq_2,h,List.nil_append]

private theorem load (pause : Bool) (bs : List Bool) (cP cR : List Token) (core : ConductorRemainderTape.State)
    (h : WordHead) (mp : List Bool) (ruler : List Unit) (aux : Aux) :
    execute (stepping pause) bs.length (.load ⟨cP,bs.map .bit++cR⟩ core h ⟨mp,[]⟩ ruler aux) =
      (.load ⟨bs.reverse.map .bit++cP,cR⟩ core h ⟨bs.reverse++mp,[]⟩
        (List.replicate bs.length ()++ruler) aux,[]) := by
  induction bs generalizing cP mp ruler with
  | nil => rfl
  | cons b bs ih =>
    have H : stepping pause (.load ⟨cP,(b::bs).map .bit++cR⟩ core h ⟨mp,[]⟩ ruler aux) =
      (.load ⟨.bit b::cP,bs.map .bit++cR⟩ core h ⟨b::mp,[]⟩ (()::ruler) aux,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc,List.replicate_succ']

private theorem rewind_input (pause : Bool) (bs : List Bool) (c : Cursor) (d : ConductorRemainderTape.State)
    (h : WordHead) (mp mr : List Bool) (aux : Aux) :
    execute (stepping pause) (bs.length+1) (.rewindInput c d h ⟨bs++mp,mr⟩ (List.replicate bs.length ()) aux) =
      (.reducing c (.input h ⟨{d with input := bs.reverse++mr},mp,aux.qoutL,aux.qoutR⟩ aux.destL aux.destR),[]) := by
  induction bs generalizing mr with
  | nil => rfl
  | cons b bs ih =>
    have H : stepping pause (.rewindInput c d h ⟨(b::bs)++mp,mr⟩ (List.replicate (b::bs).length ()) aux) =
      (.rewindInput c d h ⟨bs++mp,b::mr⟩ (List.replicate bs.length ()) aux,[]) := rfl
    rw [next H]
    change execute (stepping pause) (bs.length+1)
      (.rewindInput c d h ⟨bs++mp,b::mr⟩ (List.replicate bs.length ()) aux) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem phase {A : Type} (f : A → A × List Bool) (g : State → State × List Bool) (wrap next : A → State)
    (done : A → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → g (wrap a)=(wrap (f a).1,[]))
    (stop : ∀ a, done a=true → g (wrap a)=(next a,[]))
    (a z : A) (n : Nat) (H : (execute f n a).1=z) (Z : done z=true) :
    ChargedSegment g (wrap a) (next z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at H
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z Z]⟩
  | succ n ih =>
    cases K : done a with
    | true =>
      have P (j : Nat) : execute f j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
      rw [P] at H
      change a=z at H
      subst a
      exact ⟨1,by omega,by simp [execute,stop z Z]⟩
    | false =>
      rw [execute.eq_2] at H
      have N : (execute f n (f a).1).1=z := H
      obtain ⟨j,hj,E⟩ := ih _ N
      exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,E,List.nil_append]⟩

private def isSignedDone : Signed → Bool
  | .done _ _ _ => true
  | _ => false

private def emits (c : Cursor) : Signed → State
  | .done d l r => .emitted c d l r
  | s => .reducing c s

private theorem widen {g : State → State × List Bool} {a z : State} {m n : Nat}
    (H : ChargedSegment g a z [] m) (N : m≤n) : ChargedSegment g a z [] n := by
  obtain ⟨j,hj,E⟩ := H
  exact ⟨j,Nat.le_trans hj N,E⟩

def loadCost (w : Nat) := 1+w+1+(w+1)
def emitCost (n w : Nat) := loadCost w+(ConductorSignedCoefficientTape.cost n w+1)
def reclaimCost (n : Nat) := 1+n+1+(Reset.cost n+1)

private theorem load_field (pause : Bool) (n w q x : Nat) (neg : Bool) (tail : List Cell)
    (sp mp : List Bool) (aux : Aux) (past rest : List Token) :
    ChargedSegment (stepping pause) (.await ⟨past,field w x neg++rest⟩ (zeroCore n q tail) sp mp aux)
      (.reducing ⟨Token.endField::((canonicalBits w x).map .bit++Token.sign neg::past),rest⟩
        (.input ⟨sp,[neg]⟩ ⟨ConductorRemainderTape.start n w x q tail,mp,aux.qoutL,aux.qoutR⟩
          aux.destL aux.destR))
      [] (loadCost w) := by
  let bs := (canonicalBits w x).reverse
  let d := zeroCore n q tail
  let h : WordHead := ⟨sp,[neg]⟩
  let m : WordHead := ⟨bs.reverse++mp,[]⟩
  let ruler := List.replicate bs.length ()
  let fieldEnd : Cursor := ⟨bs.reverse.map .bit++Token.sign neg::past,Token.endField::rest⟩
  let c : Cursor := ⟨Token.endField::fieldEnd.past,rest⟩
  have P : ChargedSegment (stepping pause) (.await ⟨past,field w x neg++rest⟩ d sp mp aux)
      (.load ⟨Token.sign neg::past,bs.map .bit++Token.endField::rest⟩ d h ⟨mp,[]⟩ [] aux) [] 1 :=
    ⟨1,Nat.le_refl _,by simp [execute,stepping,tick,field,bs,h,List.append_assoc]⟩
  have B : bs.length=w := by simp [bs,canonicalBits,encode_length]
  have Q : ChargedSegment (stepping pause) (.load ⟨Token.sign neg::past,bs.map .bit++Token.endField::rest⟩ d h ⟨mp,[]⟩ [] aux)
      (.load fieldEnd d h m ruler aux) [] w :=
    ⟨w,Nat.le_refl _,by simpa only [B,List.append_nil,fieldEnd,m,ruler] using load pause bs (.sign neg::past) (.endField::rest) d h mp [] aux⟩
  have R : ChargedSegment (stepping pause) (.load fieldEnd d h m ruler aux) (.rewindInput c d h m ruler aux) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have T := rewind_input pause bs.reverse c d h mp [] aux
  have L : bs.reverse.length=w := by simpa using B
  rw [L,List.reverse_reverse,List.append_nil] at T
  have finish : ChargedSegment (stepping pause) (.rewindInput c d h m ruler aux)
      (.reducing c (.input h ⟨ConductorRemainderTape.start n w x q tail,mp,aux.qoutL,aux.qoutR⟩ aux.destL aux.destR))
      [] (w+1) := ⟨w+1,Nat.le_refl _,by
        change execute (stepping pause) (w+1) (.rewindInput c d h m ruler aux) =
          (.reducing c (.input h ⟨{d with input := bs},mp,aux.qoutL,aux.qoutR⟩ aux.destL aux.destR),[])
        simp only [ruler,B,m,bs,List.reverse_reverse] at T ⊢
        exact T⟩
  simpa only [c,fieldEnd,bs,d,h,List.reverse_reverse,loadCost,List.nil_append] using ((P.join Q).join R).join finish

/-- A raw packet is streamed into the existing physical signed reducer.
Its magnitude is read from that genuine loader output, not host-mounted.
At the boundary both actual canonical coefficient heads are available
for the affine consumer. No later input cell has been read. -/
theorem acquire_field (pause : Bool) (n w q x : Nat) (neg : Bool) (tail : List Cell)
    (sp mp : List Bool) (aux : Aux) (past rest : List Token) (qfit : q<2^n) (xfit : x<2^w) (qp : 0<q) :
    ∃ (out : List Bool) (rows : List Digit), out.length=w ∧ rows.length=n ∧ represented Digit.p rows=q ∧
      ChargedSegment (stepping pause) (.await ⟨past,field w x neg++rest⟩ (zeroCore n q tail) sp mp aux)
        (.emitted ⟨Token.endField::((canonicalBits w x).map .bit++Token.sign neg::past),rest⟩
          ⟨⟨neg::sp,[]⟩,⟨⟨.done (classify (x%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
            canonicalBits w x++mp,out.reverse++aux.qoutL,out.reverse++aux.qoutR⟩⟩
          ⟨aux.destL,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩
          ⟨aux.destR,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩)
        [] (emitCost n w) := by
  have P := load_field pause n w q x neg tail sp mp aux past rest
  let c : Cursor := ⟨Token.endField::((canonicalBits w x).map .bit++Token.sign neg::past),rest⟩
  let a : Signed := .input ⟨sp,[neg]⟩ ⟨ConductorRemainderTape.start n w x q tail,mp,aux.qoutL,aux.qoutR⟩ aux.destL aux.destR
  obtain ⟨out,rows,L,W,Q,_,k,hk,E⟩ := ConductorSignedCoefficientTape.mounted_at n w q x neg tail sp []
    mp aux.qoutL aux.qoutR aux.destL aux.destR qfit xfit qp
  let d : ConductorSignedCoefficientTape.Retained :=
    ⟨⟨neg::sp,[]⟩,⟨⟨.done (classify (x%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
      canonicalBits w x++mp,out.reverse++aux.qoutL,out.reverse++aux.qoutR⟩⟩
  let lv : WordHead := ⟨aux.destL,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩
  let rv : WordHead := ⟨aux.destR,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩
  have S := phase ConductorSignedCoefficientTape.tick (stepping pause) (.reducing c ·) (emits c) isSignedDone
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    a (.done d lv rv) k (congrArg Prod.fst E) rfl
  have T : ChargedSegment (stepping pause) (.reducing c a) (.emitted c d lv rv) []
      (ConductorSignedCoefficientTape.cost n w+1) := widen S (by omega)
  exact ⟨out,rows,L,W,Q,P.join T⟩

theorem emit_field (n w q x : Nat) (neg : Bool) (tail : List Cell)
    (sp mp : List Bool) (aux : Aux) (past rest : List Token) (qfit : q<2^n) (xfit : x<2^w) (qp : 0<q) :
    ∃ (out : List Bool) (rows : List Digit), out.length=w ∧ rows.length=n ∧ represented Digit.p rows=q ∧
      ChargedSegment tick (.await ⟨past,field w x neg++rest⟩ (zeroCore n q tail) sp mp aux)
        (.emitted ⟨Token.endField::((canonicalBits w x).map .bit++Token.sign neg::past),rest⟩
          ⟨⟨neg::sp,[]⟩,⟨⟨.done (classify (x%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
            canonicalBits w x++mp,out.reverse++aux.qoutL,out.reverse++aux.qoutR⟩⟩
          ⟨aux.destL,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩
          ⟨aux.destR,canonicalBits n (ConductorSignedCoefficientTape.value q x neg)⟩)
        [] (emitCost n w) := by
  simpa only [stepping_false] using acquire_field false n w q x neg tail sp mp aux past rest qfit xfit qp

private theorem drain_run (d : ConductorSignedCoefficientTape.Retained) (c : Cursor)
    (xs ys lp rp : List Bool) (H : xs.length=ys.length) :
    execute tick xs.length (.drain c d ⟨lp,xs⟩ ⟨rp,ys⟩) =
      (.drain c d ⟨xs.reverse++lp,[]⟩ ⟨ys.reverse++rp,[]⟩,[]) := by
  induction xs generalizing ys lp rp with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at H
  | cons x xs ih =>
    cases ys with
    | nil => simp at H
    | cons y ys =>
      have E : tick (.drain c d ⟨lp,x::xs⟩ ⟨rp,y::ys⟩) =
        (.drain c d ⟨x::lp,xs⟩ ⟨y::rp,ys⟩,[]) := rfl
      rw [List.length_cons,next E,ih _ _ _ (by simpa using H)]
      simp [List.reverse_cons,List.append_assoc]

private def resetDone (s : Reset.State) : Bool := decide (s.mode=.ready)

private def release (c : Cursor) (sp mp : List Bool) (aux : Aux) (d : Reset.State) : State :=
  .await c ⟨.ready .zero,[],d.left,d.right⟩ sp mp aux

/-- The append-only egress can reclaim the same fixed heads by moving
to the blank cells after the two current words. Then a paid clear and
rewind reuses the actual divisor rows for the next field. No raw input
or retained left prefix is overwritten by this reclaim. -/
theorem reclaim (n q : Nat) (rows : List Digit) (tail : List Cell)
    (c : Cursor) (i : ConductorRemainderTape.Class) (sign : WordHead)
    (mp ql qr : List Bool) (l r : WordHead) (L : l.rest.length=n) (R : r.rest.length=n)
    (W : rows.length=n) (Q : represented Digit.p rows=q) :
    ChargedSegment tick
      (.emitted c ⟨sign,⟨⟨.done i,[],[.start],rows.map .raw++ .stop::tail⟩,mp,ql,qr⟩⟩ l r)
      (.await c (zeroCore n q tail) sign.past mp ⟨ql,qr,l.rest.reverse++l.past,r.rest.reverse++r.past⟩)
      [] (reclaimCost n) := by
  let d : ConductorSignedCoefficientTape.Retained := ⟨sign,⟨⟨.done i,[],[.start],rows.map .raw++ .stop::tail⟩,mp,ql,qr⟩⟩
  let lp := l.rest.reverse++l.past
  let rp := r.rest.reverse++r.past
  let aux : Aux := ⟨ql,qr,lp,rp⟩
  let s : Reset.State := ⟨.forward,[.start],rows.map .raw++ .stop::tail⟩
  let z : Reset.State := ⟨.ready,[.start],(encode n 0 0 q).map .raw++ .stop::tail⟩
  have P : ChargedSegment tick (.emitted c d l r) (.drain c d l r) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have Dwind := drain_run d c l.rest r.rest l.past r.past (L.trans R.symm)
  rw [L] at Dwind
  have D : ChargedSegment tick (.drain c d l r) (.drain c d ⟨lp,[]⟩ ⟨rp,[]⟩) [] n :=
    ⟨n,Nat.le_refl _,by cases l; cases r; exact Dwind⟩
  have G : ChargedSegment tick (.drain c d ⟨lp,[]⟩ ⟨rp,[]⟩) (.reset c s sign.past mp aux) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have B := Reset.reuse n q rows tail W Q
  have F := phase Reset.tick tick (fun d => .reset c d sign.past mp aux) (release c sign.past mp aux) resetDone
    (by intro a H; simp [Reset.tick,of_decide_eq_true H])
    (by intro a H; cases a with | mk m l r => cases m <;> first | rfl | simp [resetDone] at H)
    (by intro a H; rcases a with ⟨m,l,r⟩; cases m <;> first | rfl | simp [resetDone] at H)
    s z (Reset.cost n) (congrArg Prod.fst B) rfl
  exact ((P.join D).join G).join F


structure Field where
  width : Nat
  magnitude : Nat
  negative : Bool
  fits : magnitude<2^width

def Field.encode (f : Field) : List Token := field f.width f.magnitude f.negative

def tape (fs : List Field) : List Token := fs.flatMap Field.encode

def magnitudes (fs : List Field) : List Bool :=
  fs.flatMap fun f => (canonicalBits f.width f.magnitude).reverse

def words (n q : Nat) (fs : List Field) : List Bool :=
  fs.flatMap fun f => canonicalBits n (ConductorSignedCoefficientTape.value q f.magnitude f.negative)

def widths (fs : List Field) : Nat := (fs.map Field.width).sum

def streamCost (n : Nat) : List Field → Nat
  | [] => 1
  | f::fs => emitCost n f.width+reclaimCost n+streamCost n fs

private theorem field_reverse (w x : Nat) (neg : Bool) :
    (field w x neg).reverse=Token.endField::(canonicalBits w x).map .bit++[.sign neg] := by
  simp [field,List.reverse_cons,List.reverse_append,List.map_reverse]

/-- Arbitrarily many flat fields on the same fixed heads. After every
field the divider modulus workspace is physically reclaimed in its
original canonical zero-row layout. The completed stream carries the
actual reduced words in scan order on both egress tapes; raw, sign,
magnitude and previous output prefixes are all retained. Only the
explicit stop marker is consumed after the final field. -/
theorem stream (n q : Nat) (tail : List Cell) (fs : List Field)
    (past rest : List Token) (sp mp : List Bool) (aux : Aux) (qfit : q<2^n) (qp : 0<q) :
    ∃ qs : List Bool, qs.length=widths fs ∧
      ChargedSegment tick (.await ⟨past,tape fs++ .stop::rest⟩ (zeroCore n q tail) sp mp aux)
        (.stopped ⟨.stop::(tape fs).reverse++past,rest⟩ (zeroCore n q tail)
          ((fs.map Field.negative).reverse++sp) ((magnitudes fs).reverse++mp)
          ⟨qs++aux.qoutL,qs++aux.qoutR,(words n q fs).reverse++aux.destL,(words n q fs).reverse++aux.destR⟩)
        [] (streamCost n fs) := by
  induction fs generalizing past sp mp aux with
  | nil => exact ⟨[],rfl,1,Nat.le_refl _,rfl⟩
  | cons f fs ih =>
    let nextTape := tape fs++ .stop::rest
    let past' := f.encode.reverse++past
    let sp' := f.negative::sp
    let mp' := canonicalBits f.width f.magnitude++mp
    obtain ⟨out,rows,L,W,Q,E⟩ := emit_field n f.width q f.magnitude f.negative tail sp mp aux past nextTape qfit f.fits qp
    let bits := canonicalBits n (ConductorSignedCoefficientTape.value q f.magnitude f.negative)
    let aux' : Aux := ⟨out.reverse++aux.qoutL,out.reverse++aux.qoutR,
      bits.reverse++aux.destL,bits.reverse++aux.destR⟩
    let c : Cursor := ⟨past',nextTape⟩
    let sign : WordHead := ⟨sp',[]⟩
    let l : WordHead := ⟨aux.destL,bits⟩
    let r : WordHead := ⟨aux.destR,bits⟩
    have cp : past'=Token.endField::((canonicalBits f.width f.magnitude).map .bit++Token.sign f.negative::past) := by
      simp [past',Field.encode,field_reverse,List.append_assoc]
    have B : bits.length=n := by simp [bits,canonicalBits,encode_length]
    have E' : ChargedSegment tick (.await ⟨past,f.encode++nextTape⟩ (zeroCore n q tail) sp mp aux)
        (.emitted c ⟨sign,⟨⟨.done (classify (f.magnitude%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
          mp',aux'.qoutL,aux'.qoutR⟩⟩ l r) []
        (emitCost n f.width) := by
      simpa only [c,cp,sign,sp',mp',aux',l,r,bits,Field.encode] using E
    have R : ChargedSegment tick
        (.emitted c ⟨sign,⟨⟨.done (classify (f.magnitude%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
          mp',aux'.qoutL,aux'.qoutR⟩⟩ l r)
        (.await c (zeroCore n q tail) sp' mp' aux') [] (reclaimCost n) :=
      reclaim n q rows tail c (classify (f.magnitude%q)) sign mp' aux'.qoutL aux'.qoutR l r B B W Q
    obtain ⟨qs,LQ,F⟩ := ih past' sp' mp' aux'
    refine ⟨qs++out.reverse,by simp [widths,LQ,L,Nat.add_comm],?_⟩
    have J := (E'.join R).join F
    simpa [tape,words,magnitudes,bits,sp',mp',past',nextTape,c,aux',streamCost,List.reverse_append,List.reverse_cons,
      List.append_assoc] using J

end PrimeFieldTapeLedger.ReducedAddTape.ConductorUniformSignedIngress
