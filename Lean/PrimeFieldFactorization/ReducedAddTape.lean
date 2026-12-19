import PrimeFieldFactorization.TapeStages

namespace PrimeFieldTapeLedger.ReducedAddTape

structure Digit where
  x : Bool
  y : Bool
  p : Bool
  deriving DecidableEq

structure PairBit where
  original : Digit
  sum : Bool
  diff : Bool
  deriving DecidableEq

def bitN (b : Bool) : Nat := if b then 1 else 0

def xor3 (x y c : Bool) : Bool := Bool.xor (Bool.xor x y) c

def carryOut (x y c : Bool) : Bool := (x && y) || ((x || y) && c)

def borrowOut (x y c : Bool) : Bool := carryOut (!x) y c

def addColumn (d : Digit) (carry borrow : Bool) : PairBit × (Bool × Bool) :=
  let s := xor3 d.x d.y carry
  (⟨d,s,xor3 s d.p borrow⟩,⟨carryOut d.x d.y carry,borrowOut s d.p borrow⟩)

theorem column_add (d : Digit) (c b : Bool) :
    bitN (addColumn d c b).1.sum + 2 * bitN (addColumn d c b).2.1 =
      bitN d.x + bitN d.y + bitN c := by
  rcases d with ⟨x,y,p⟩
  cases x <;> cases y <;> cases p <;> cases c <;> cases b <;> decide

theorem column_sub (d : Digit) (c b : Bool) :
    bitN (addColumn d c b).1.diff + bitN d.p + bitN b =
      bitN (addColumn d c b).1.sum + 2*bitN (addColumn d c b).2.2 := by
  rcases d with ⟨x,y,p⟩
  cases x <;> cases y <;> cases p <;> cases c <;> cases b <;> decide

structure Calculated where
  cells : List PairBit
  carry : Bool
  borrow : Bool

def scanColumns : List Digit → Bool → Bool → Calculated
  | [], c, b => ⟨[],c,b⟩
  | d :: ds, c, b =>
    let w := addColumn d c b
    let r := scanColumns ds w.2.1 w.2.2
    ⟨w.1 :: r.cells,r.carry,r.borrow⟩

def represented {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | d::ds => bitN (f d)+2*represented f ds

theorem represented_lt {α : Type} (f : α → Bool) (xs : List α) :
    represented f xs < 2^xs.length := by
  induction xs with
  | nil => simp [represented]
  | cons a xs ih =>
    simp only [represented,List.length_cons,Nat.pow_succ]
    have hb : bitN (f a) ≤ 1 := by cases f a <;> decide
    omega

theorem scanColumns_length (xs : List Digit) (c b : Bool) :
    (scanColumns xs c b).cells.length = xs.length := by
  induction xs generalizing c b with
  | nil => rfl
  | cons d ds ih => simp only [scanColumns,List.length_cons,ih]

theorem scanColumns_add (xs : List Digit) (c b : Bool) :
    let a := scanColumns xs c b
    represented PairBit.sum a.cells + 2^xs.length * bitN a.carry =
      represented Digit.x xs + represented Digit.y xs + bitN c := by
  induction xs generalizing c b with
  | nil => simp [scanColumns,represented]
  | cons d ds ih =>
    have H := ih (addColumn d c b).2.1 (addColumn d c b).2.2
    have T := column_add d c b
    simp only [scanColumns,represented,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

theorem scanColumns_sub (xs : List Digit) (c b : Bool) :
    let a := scanColumns xs c b
    represented PairBit.diff a.cells + represented Digit.p xs + bitN b =
      represented PairBit.sum a.cells + 2^xs.length * bitN a.borrow := by
  induction xs generalizing c b with
  | nil => simp [scanColumns,represented]
  | cons d ds ih =>
    have H := ih (addColumn d c b).2.1 (addColumn d c b).2.2
    have T := column_sub d c b
    simp only [scanColumns,represented,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

def chooseDiff (carry borrow : Bool) : Bool := carry || !borrow

def selected (useDiff : Bool) (d : PairBit) : Bool :=
  if useDiff then d.diff else d.sum

theorem represented_map {α β : Type} (f : β → Bool) (g : α → β) (xs : List α) :
    represented f (xs.map g) = represented (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,represented,ih]

theorem reduced_value (xs : List Digit)
    (hx : represented Digit.x xs < represented Digit.p xs)
    (hy : represented Digit.y xs < represented Digit.p xs) :
    let a := scanColumns xs false false
    represented id (a.cells.map (selected (chooseDiff a.carry a.borrow))) =
      (represented Digit.x xs + represented Digit.y xs) % represented Digit.p xs := by
  let a := scanColumns xs false false
  let x := represented Digit.x xs
  let y := represented Digit.y xs
  let q := represented Digit.p xs
  let s := represented PairBit.sum a.cells
  let d := represented PairBit.diff a.cells
  let M := 2^xs.length
  have P : q < M := represented_lt Digit.p xs
  have S : s < M := by
    have H := represented_lt PairBit.sum a.cells
    rwa [scanColumns_length xs false false] at H
  have D : d < M := by
    have H := represented_lt PairBit.diff a.cells
    rwa [scanColumns_length xs false false] at H
  have A : s + M * bitN a.carry = x+y := by
    simpa only [a,s,M,x,y,bitN,Bool.false_eq_true,ite_false,Nat.add_zero] using
      scanColumns_add xs false false
  have B : d + q = s+M * bitN a.borrow := by
    simpa only [a,d,q,s,M,bitN,Bool.false_eq_true,ite_false,Nat.add_zero] using
      scanColumns_sub xs false false
  change x < q at hx
  change y < q at hy
  have wrap (hle : q ≤ x+y) : (x+y) % q = x+y-q := by
    have E : x+y = (x+y-q)+q := by omega
    rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x+y-q < q)]
    omega
  change represented id (a.cells.map (selected (chooseDiff a.carry a.borrow))) = (x+y)%q
  rw [represented_map]
  cases hc : a.carry <;> cases hb : a.borrow <;> simp [hc,hb,bitN] at A B
  · change d = (x+y)%q
    rw [wrap (by omega)]
    omega
  · change s = (x+y)%q
    rw [Nat.mod_eq_of_lt (by omega : x+y < q)]
    omega
  · omega
  · change d = (x+y)%q
    rw [wrap (by omega)]
    omega

inductive Cell where
  | start | stop
  | raw (d : Digit)
  | done (d : PairBit)
  deriving DecidableEq

inductive Mode where
  | scan (carry borrow : Bool)
  | rewind (useDiff : Bool)
  | emit (useDiff : Bool)
  | halt | bad
  deriving DecidableEq

/-- One work tape with a fixed finite alphabet and permanent delimiters;
a separate append-only bit output head. Left is the reversed left suffix. -/
structure Heads where
  mode : Mode
  left : List Cell
  here : List Cell
  outPast : List Bool
  deriving DecidableEq

/-- Move left, preserving the current cell. The next control depends only
on the symbol just seen, not the new symbol reached by the move. -/
def leftOf (s : Heads) (next : Mode) : Heads :=
  match s.left with
  | [] => {s with mode := .bad}
  | x :: xs => ⟨next,xs,x :: s.here,s.outPast⟩

def tick (s : Heads) : Heads × List Bool :=
  match s.mode,s.here with
  | .scan c b,.raw d :: ds =>
    let w := addColumn d c b
    (⟨.scan w.2.1 w.2.2,.done w.1 :: s.left,ds,s.outPast⟩,[])
  | .scan c b,.stop :: _ => (leftOf s (.rewind (chooseDiff c b)),[])
  | .rewind u,.done _ :: _ => (leftOf s (.rewind u),[])
  | .rewind u,.start :: ds => (⟨.emit u,.start :: s.left,ds,s.outPast⟩,[])
  | .emit u,.done d :: ds =>
    let v := selected u d
    (⟨.emit u,.done d :: s.left,ds,v :: s.outPast⟩,[v])
  | .emit _,.stop :: _ => ({s with mode := .halt},[])
  | .halt,_ | .bad,_ => (s,[])
  | _,_ => ({s with mode := .bad},[])

theorem one_output (s : Heads) : (tick s).2.length ≤ 1 := by
  rcases s with ⟨m,l,r,o⟩
  cases m <;> cases r <;> simp only [tick] <;> first | simp | split <;> simp

theorem runScan (xs : List Digit) (c b : Bool) (l r : List Cell) (out : List Bool) :
    let a := scanColumns xs c b
    execute tick xs.length ⟨.scan c b,l,xs.map .raw ++ r,out⟩ =
      (⟨.scan a.carry a.borrow,a.cells.reverse.map .done ++ l,r,out⟩,[]) := by
  induction xs generalizing c b l with
  | nil => rfl
  | cons d ds ih =>
    simp only [scanColumns,List.length_cons,execute,List.map_cons,List.cons_append,tick]
    rw [ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]


def rewindAt (remaining : List PairBit) (useDiff : Bool)
    (tail : List Cell) (out : List Bool) : Heads :=
  match remaining with
  | [] => ⟨.rewind useDiff,[],.start :: tail,out⟩
  | d :: ds => ⟨.rewind useDiff,ds.map .done ++ [.start],.done d :: tail,out⟩

theorem runRewind (saved : List PairBit) (u : Bool) (tail : List Cell) (out : List Bool) :
    execute tick (saved.length+1) (rewindAt saved u tail out) =
      (⟨.emit u,[.start],saved.reverse.map .done ++ tail,out⟩,[]) := by
  induction saved generalizing tail with
  | nil => rfl
  | cons d ds ih =>
    have H : tick (rewindAt (d::ds) u tail out) = (rewindAt ds u (.done d::tail) out,[]) := by
      cases ds <;> rfl
    simp only [List.length_cons,execute,H,List.nil_append,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem runEmit (cs : List PairBit) (u : Bool) (l tail : List Cell) (out : List Bool) :
    execute tick (cs.length+1) ⟨.emit u,l,cs.map .done ++ .stop :: tail,out⟩ =
    let bits := cs.map (selected u)
    (⟨.halt,cs.reverse.map .done ++ l,.stop :: tail,bits.reverse ++ out⟩,bits) := by
  induction cs generalizing l out with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons,List.map_cons,List.cons_append]
    rw [execute.eq_2]
    have H : tick ⟨.emit u,l,.done d :: (ds.map .done ++ .stop :: tail),out⟩ =
        (⟨.emit u,.done d::l,ds.map .done ++ .stop :: tail,selected u d :: out⟩,[selected u d]) := rfl
    rw [H]
    simp only [ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

def initial (xs : List Digit) (tail : List Cell) (out : List Bool) : Heads :=
  ⟨.scan false false,[.start],xs.map .raw ++ .stop :: tail,out⟩

def finalState (cs : List PairBit) (u : Bool) (tail : List Cell) (out : List Bool) : Heads :=
  ⟨.halt,cs.reverse.map .done ++ [.start],.stop :: tail,(cs.map (selected u)).reverse ++ out⟩

theorem runMachine (xs : List Digit) (tail : List Cell) (out : List Bool) :
    let a := scanColumns xs false false
    let u := chooseDiff a.carry a.borrow
    execute tick (3*xs.length+3) (initial xs tail out) =
      (finalState a.cells u tail out,a.cells.map (selected u)) := by
  let a := scanColumns xs false false
  let u := chooseDiff a.carry a.borrow
  have ha : a.cells.length = xs.length := scanColumns_length xs false false
  have H := runScan xs false false [.start] (.stop :: tail) out
  have stepAt : tick ⟨.scan a.carry a.borrow,a.cells.reverse.map .done ++ [.start],
      .stop :: tail,out⟩ = (rewindAt a.cells.reverse u (.stop :: tail) out,[]) := by
    cases a.cells.reverse <;> rfl
  change execute tick (3*xs.length+3) (initial xs tail out) = _
  rw [show 3*xs.length+3 = xs.length+(1+(xs.length+1)+(xs.length+1)) from by omega,
    execute_add,initial,H]
  simp only [List.nil_append]
  change execute tick (1+(xs.length+1)+(xs.length+1))
    ⟨.scan a.carry a.borrow,a.cells.reverse.map .done ++ [.start],.stop :: tail,out⟩ = _
  rw [show 1+(xs.length+1)+(xs.length+1) = ((xs.length+1)+(xs.length+1))+1 from by omega,
    execute,stepAt]
  simp only [List.nil_append]
  rw [execute_add,← ha]
  have B := runRewind a.cells.reverse u (.stop :: tail) out
  simp only [List.length_reverse,List.reverse_reverse] at B
  rw [B]
  exact runEmit a.cells u [.start] tail out

/-- Logical wire encoding, with a precise width guard. It is not executed
by the tape addition routine; its columns describe the already staged input. -/
def low (x : Nat) : Bool := decide (x % 2 = 1)

def encode : Nat → Nat → Nat → Nat → List Digit
  | 0,_,_,_ => []
  | n+1,x,y,p => ⟨low x,low y,low p⟩ :: encode n (x/2) (y/2) (p/2)

theorem low_read (x : Nat) : bitN (low x) = x % 2 := by
  have H := Nat.mod_lt x (by decide : 0 < 2)
  by_cases e : x % 2 = 1
  · simp [bitN,low,e]
  · have Z : x % 2 = 0 := by omega
    simp [bitN,low,Z]

theorem encode_length (n x y p : Nat) : (encode n x y p).length = n := by
  induction n generalizing x y p with
  | zero => rfl
  | succ n ih => simp only [encode,List.length_cons,ih]

theorem encode_read (n x y p : Nat)
    (hx : x < 2^n) (hy : y < 2^n) (hp : p < 2^n) :
    represented Digit.x (encode n x y p) = x ∧
    represented Digit.y (encode n x y p) = y ∧
    represented Digit.p (encode n x y p) = p := by
  induction n generalizing x y p with
  | zero =>
    simp only [Nat.pow_zero] at hx hy hp
    simp only [encode,represented]
    omega
  | succ n ih =>
    have hd (a : Nat) (ha : a < 2^(n+1)) : a/2 < 2^n := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa only [Nat.pow_succ] using ha)
    obtain ⟨ex,ey,ep⟩ := ih _ _ _ (hd x hx) (hd y hy) (hd p hp)
    simp only [encode,represented,low_read,ex,ey,ep,Nat.mod_add_div,and_self]

/-- End-to-end charged source segment for existing canonical (little-endian
and triply interleaved) words. Final delimiters, untouched tape suffix, output
head contents, output width and exact represented reduced value are explicit. -/
theorem paid_add (n x y p : Nat) (hp : p < 2^n) (hx : x < p) (hy : y < p)
    (tail : List Cell) (out : List Bool) :
    ∃ (z : Heads) (bits : List Bool),
      execute tick (3*n+3) (initial (encode n x y p) tail out) = (z,bits) ∧
      ChargedSegment tick (initial (encode n x y p) tail out) z bits (3*n+3) ∧
      z.mode = .halt ∧ z.here = .stop :: tail ∧ z.outPast = bits.reverse ++ out ∧
      bits.length = n ∧ represented id bits = (x+y)%p := by
  let xs := encode n x y p
  let a := scanColumns xs false false
  let u := chooseDiff a.carry a.borrow
  let bits := a.cells.map (selected u)
  have ln : xs.length = n := encode_length n x y p
  obtain ⟨xc,yc,pc⟩ := encode_read n x y p (Nat.lt_trans hx hp) (Nat.lt_trans hy hp) hp
  have em : execute tick (3*n+3) (initial xs tail out) = (finalState a.cells u tail out,bits) := by
    rw [← ln]
    exact runMachine xs tail out
  have Va := reduced_value xs (by rw [xc,pc]; exact hx) (by rw [yc,pc]; exact hy)
  refine ⟨finalState a.cells u tail out,bits,em,⟨3*n+3,Nat.le_refl _,em⟩,
    rfl,rfl,rfl,?_,?_⟩
  · rw [show bits.length = a.cells.length from List.length_map _,
      scanColumns_length xs false false,ln]
  · have E : (represented Digit.x xs + represented Digit.y xs) % represented Digit.p xs =
        (x+y)%p := by rw [xc,yc,pc]
    exact Va.trans E

def result (n x y p : Nat) : List Bool :=
  (execute tick (3*n+3) (initial (encode n x y p) [] [])).2

-- No high carry, canonical subtraction, and a high carry at the last bit.
example : result 3 2 1 7 = [true,true,false] ∧
    result 3 4 3 7 = [false,false,false] ∧
    result 3 6 6 7 = [true,false,true] ∧
    result 2 1 1 2 = [false,false] := by decide

/-- Three separately mounted read-only words. Past is reversed and not
erased; an empty rest means the next input cell is their end/blank. -/
structure WordHead where
  past : List Bool
  rest : List Bool

def WordHead.advance (w : WordHead) (v : Bool) (tail : List Bool) : WordHead :=
  ⟨v :: w.past,tail⟩

inductive LoadMode where
  | copy | back | add | bad

structure Mounted where
  phase : LoadMode
  x : WordHead
  y : WordHead
  p : WordHead
  work : Heads

/-- At most one cell per mounted reader, one work write, and at most
one append-only output bit. During arithmetic the three readers stay put.
Nothing converts a word or initializes a strip inside one tick. -/
def mountedTick (s : Mounted) : Mounted × List Bool :=
  match s.phase with
  | .copy =>
    match s.x.rest,s.y.rest,s.p.rest,s.work.here with
    | x::xs,y::ys,p::ps,[] =>
      (⟨.copy,s.x.advance x xs,s.y.advance y ys,s.p.advance p ps,
        {s.work with left := .raw ⟨x,y,p⟩ :: s.work.left}⟩,[])
    | [],[],[],[] =>
      let w := leftOf {s.work with here := [.stop]} (.scan false false)
      ({s with phase := .back,work := w},[])
    | _,_,_,_ => ({s with phase := .bad},[])
  | .back =>
    match s.work.here with
    | .raw _ :: _ => ({s with work := leftOf s.work (.scan false false)},[])
    | .start :: tail =>
      ({s with phase := .add,work := ⟨.scan false false,.start :: s.work.left,tail,s.work.outPast⟩},[])
    | _ => ({s with phase := .bad},[])
  | .add =>
    let w := tick s.work
    ({s with work := w.1},w.2)
  | .bad => (s,[])

def copyFrom (ds : List Digit) (xp yp pp : List Bool) (l : List Cell) (out : List Bool) : Mounted :=
  ⟨.copy,⟨xp,ds.map Digit.x⟩,⟨yp,ds.map Digit.y⟩,⟨pp,ds.map Digit.p⟩,
    ⟨.scan false false,l,[],out⟩⟩

theorem copyRun (ds : List Digit) (xp yp pp : List Bool) (l : List Cell) (out : List Bool) :
    execute mountedTick ds.length (copyFrom ds xp yp pp l out) =
      (copyFrom [] ((ds.map Digit.x).reverse ++ xp) ((ds.map Digit.y).reverse ++ yp)
        ((ds.map Digit.p).reverse ++ pp) (ds.reverse.map .raw ++ l) out,[]) := by
  induction ds generalizing xp yp pp l with
  | nil => rfl
  | cons d ds ih =>
    have H : mountedTick (copyFrom (d::ds) xp yp pp l out) =
        (copyFrom ds (d.x::xp) (d.y::yp) (d.p::pp) (.raw d::l) out,[]) := by
      cases d
      rfl
    simp only [List.length_cons,execute,H,List.nil_append,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

def loadingBack (remaining : List Digit) (tail : List Cell)
    (x y p : WordHead) (out : List Bool) : Mounted :=
  match remaining with
  | [] => ⟨.back,x,y,p,⟨.scan false false,[],.start :: tail,out⟩⟩
  | d :: ds => ⟨.back,x,y,p,⟨.scan false false,ds.map .raw ++ [.start],.raw d :: tail,out⟩⟩

theorem copyBackRun (ds : List Digit) (tail : List Cell) (x y p : WordHead) (out : List Bool) :
    execute mountedTick (ds.length+1) (loadingBack ds tail x y p out) =
      (⟨.add,x,y,p,⟨.scan false false,[.start],ds.reverse.map .raw ++ tail,out⟩⟩,[]) := by
  induction ds generalizing tail with
  | nil => rfl
  | cons d ds ih =>
    have H : mountedTick (loadingBack (d::ds) tail x y p out) =
        (loadingBack ds (.raw d::tail) x y p out,[]) := by
      cases ds <;> rfl
    simp only [List.length_cons,execute,H,List.nil_append,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem mountedAddRun (n : Nat) (x y p : WordHead) (work : Heads) :
    execute mountedTick n ⟨.add,x,y,p,work⟩ =
      let out := execute tick n work
      (⟨.add,x,y,p,out.1⟩,out.2) := by
  induction n generalizing work with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [mountedTick,ih]

theorem mountedLoadRun (ds : List Digit) (out : List Bool) :
    execute mountedTick (2*ds.length+2) (copyFrom ds [] [] [] [.start] out) =
      (⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
        ⟨(ds.map Digit.p).reverse,[]⟩,initial ds [] out⟩,[]) := by
  let x : WordHead := ⟨(ds.map Digit.x).reverse,[]⟩
  let y : WordHead := ⟨(ds.map Digit.y).reverse,[]⟩
  let p : WordHead := ⟨(ds.map Digit.p).reverse,[]⟩
  have H := copyRun ds [] [] [] [.start] out
  have next : mountedTick ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map .raw ++ [.start],[],out⟩⟩ =
      (loadingBack ds.reverse [.stop] x y p out,[]) := by
    cases ds.reverse <;> rfl
  rw [show 2*ds.length+2 = ds.length+((ds.length+1)+1) from by omega,execute_add,H]
  simp only [List.append_nil,List.nil_append]
  change execute mountedTick ((ds.length+1)+1)
    ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map .raw ++ [.start],[],out⟩⟩ = _
  rw [execute.eq_2,next]
  simp only [List.nil_append]
  have B := copyBackRun ds.reverse [.stop] x y p out
  simp only [List.length_reverse,List.reverse_reverse] at B
  exact B

/-- Both mounting representations use the same encoded bits, but this
start has three separate reader words and a work tape without digit cells. -/
def mountedInitial (n x y p : Nat) (out : List Bool) : Mounted :=
  copyFrom (encode n x y p) [] [] [] [.start] out

theorem paid_mounted_add (n x y p : Nat) (hp : p < 2^n) (hx : x < p) (hy : y < p)
    (out : List Bool) :
    ∃ (z : Mounted) (bits : List Bool),
      execute mountedTick (5*n+5) (mountedInitial n x y p out) = (z,bits) ∧
      ChargedSegment mountedTick (mountedInitial n x y p out) z bits (5*n+5) ∧
      z.work.mode = .halt ∧ z.work.outPast = bits.reverse ++ out ∧
      z.x.past.reverse = (encode n x y p).map Digit.x ∧
      z.y.past.reverse = (encode n x y p).map Digit.y ∧
      z.p.past.reverse = (encode n x y p).map Digit.p ∧
      bits.length = n ∧ represented id bits = (x+y)%p := by
  obtain ⟨w,bits,hw,_,halt,_,wout,len,val⟩ := paid_add n x y p hp hx hy [] out
  let ds := encode n x y p
  let z : Mounted := ⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
    ⟨(ds.map Digit.p).reverse,[]⟩,w⟩
  have H := mountedLoadRun ds out
  rw [encode_length n x y p] at H
  have E : execute mountedTick (5*n+5) (mountedInitial n x y p out) = (z,bits) := by
    rw [show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
    simp only [List.nil_append,mountedAddRun]
    have hw' : execute tick (3*n+3) (initial ds [] out) = (w,bits) := hw
    rw [hw']
  exact ⟨z,bits,E,⟨5*n+5,Nat.le_refl _,E⟩,halt,wout,List.reverse_reverse _,
    List.reverse_reverse _,List.reverse_reverse _,len,val⟩

example : (execute mountedTick 20 (mountedInitial 3 6 6 7 [])).2 = [true,false,true] := by decide

/-- Width of p itself (not just of a residue). This guard works even at 2.
The starting heads are delivered already at their mounted word starts. -/
def modulusWidth (p : Nat) : Nat := p.log2+1

theorem modulusWidth_fits (p : Nat) : p < 2^(modulusWidth p) :=
  Nat.lt_log2_self

theorem modulusWidth_least {p : Nat} (hp : p ≠ 0) {n : Nat}
    (h : p < 2^n) : modulusWidth p ≤ n :=
  (Nat.log2_lt hp).mpr h

example : modulusWidth 2 = 2 := by decide
-- At p=7 two bits cannot carry its modulus, even when both residues fit.
example : represented id (result 2 3 3 7) = 3 ∧ (3+3)%7 = 6 := by decide

end PrimeFieldTapeLedger.ReducedAddTape
