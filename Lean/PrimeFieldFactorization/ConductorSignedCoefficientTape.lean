import PrimeFieldFactorization.ConductorRemainderTape
import PrimeFieldFactorization.ConductorFixedScalarTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorSignedCoefficientTape
open ConductorRemainderTape (classify)
open ConductorRemainderTape.Quotient (Work drive)

def value (q x : Nat) (neg : Bool) : Nat :=
  let rho := x%q
  if neg && decide (rho≠0) then q-rho else rho

namespace Copy

inductive Mode where
  | forward (neg borrow : Bool)
  | back
  | ready
  | bad
  deriving DecidableEq

structure State where
  mode : Mode
  left : List Cell
  right : List Cell
  one : WordHead
  two : WordHead

private def column (neg : Bool) (d : Digit) (b : Bool) : Bool × Bool :=
  if neg then (xor3 d.p d.x b,borrowOut d.p d.x b) else (d.x,false)

private def writeR (h : WordHead) (b : Bool) : WordHead := ⟨b::h.past,h.rest.tail⟩

private def backWord (h : WordHead) : Option WordHead :=
  match h.past with | [] => none | b::bs => some ⟨bs,b::h.rest⟩

/-- Only the physical source column is read. A positive/zero path copies
that residue bit, while a negative nonzero path subtracts from q with
a one-bit borrow. Every step writes or rewinds at most one actual cell
per one of the two destination heads. -/
def tick (s : State) : State × List Bool :=
  let bad := ({s with mode := .bad},[])
  match s.mode with
  | .forward neg b =>
    match s.right with
    | .raw d::ds =>
      let k := column neg d b
      (⟨.forward neg k.2,.raw d::s.left,ds,writeR s.one k.1,writeR s.two k.1⟩,[])
    | .stop::_ =>
      if b then bad else match s.left with
      | a::as => (⟨.back,as,a::s.right,s.one,s.two⟩,[])
      | [] => bad
    | _ => bad
  | .back =>
    match s.right with
    | .raw _::_ =>
      match s.left,backWord s.one,backWord s.two with
      | a::as,some x,some y => (⟨.back,as,a::s.right,x,y⟩,[])
      | _,_,_ => bad
    | .start::ds => (⟨.ready,.start::s.left,ds,s.one,s.two⟩,[])
    | _ => bad
  | .ready | .bad => (s,[])

private def columns (neg : Bool) : List Digit → Bool → List Bool × Bool
  | [],b => ([],b)
  | d::ds,b =>
    let k := column neg d b
    let r := columns neg ds k.2
    (k.1::r.1,r.2)

private theorem cols_len (neg : Bool) (ds : List Digit) (b : Bool) :
    (columns neg ds b).1.length=ds.length := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => simp [columns,ih]

private theorem column_neg (d : Digit) (b : Bool) :
    bitN (column true d b).1+bitN d.x+bitN b=bitN d.p+2*bitN (column true d b).2 := by
  obtain ⟨x,y,p⟩ := d
  cases x <;> cases y <;> cases p <;> cases b <;> decide

private theorem subtraction (ds : List Digit) (b : Bool) :
    represented id (columns true ds b).1+represented Digit.x ds+bitN b =
      represented Digit.p ds+2^ds.length*bitN (columns true ds b).2 := by
  induction ds generalizing b with
  | nil => simp [columns,represented]
  | cons d ds ih =>
    have H := ih (column true d b).2
    have I := column_neg d b
    simp only [columns,represented,id_eq,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

private theorem plain (ds : List Digit) :
    columns false ds false=(ds.map Digit.x,false) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [columns,column,ih]

private theorem columns_value (neg : Bool) (ds : List Digit)
    (lt : represented Digit.x ds < represented Digit.p ds) :
    let b := columns neg ds false
    b.2=false ∧ represented id b.1=
      if neg then represented Digit.p ds-represented Digit.x ds else represented Digit.x ds := by
  cases neg with
  | false => simp [plain,represented_map]
  | true =>
    have E := subtraction ds false
    have T := represented_lt id (columns true ds false).1
    rw [cols_len] at T
    cases t : (columns true ds false).2
    · simp [t,bitN] at E
      refine ⟨t,?_⟩
      change represented id (columns true ds false).1 = represented Digit.p ds - represented Digit.x ds
      omega
    · simp [t,bitN] at E
      omega

private theorem next {s z : State} (h : tick s=(z,[])) (n : Nat) :
    execute tick (n+1) s=execute tick n z := by simp only [execute.eq_2,h,List.nil_append]

def start (neg : Bool) (l r : List Cell) (v w : List Bool) : State :=
  ⟨.forward neg false,l,r,⟨v,[]⟩,⟨w,[]⟩⟩

private theorem scan (neg : Bool) (ds : List Digit) (b : Bool)
    (l r : List Cell) (v w : List Bool) :
    let k := columns neg ds b
    execute tick ds.length ⟨.forward neg b,l,ds.map .raw++r,⟨v,[]⟩,⟨w,[]⟩⟩ =
      (⟨.forward neg k.2,ds.reverse.map .raw++l,r,⟨k.1.reverse++v,[]⟩,⟨k.1.reverse++w,[]⟩⟩,[]) := by
  induction ds generalizing b l v w with
  | nil => rfl
  | cons d ds ih =>
    let k := column neg d b
    have E : tick ⟨.forward neg b,l,(d::ds).map .raw++r,⟨v,[]⟩,⟨w,[]⟩⟩ =
      (⟨.forward neg k.2,.raw d::l,ds.map .raw++r,⟨k.1::v,[]⟩,⟨k.1::w,[]⟩⟩,[]) := rfl
    rw [List.length_cons,next E,ih]
    simp [columns,k,List.reverse_cons,List.append_assoc]

private def backAt (ds : List Digit) (r : List Cell) (one two : WordHead) : State :=
  match ds with
  | [] => ⟨.back,[],.start::r,one,two⟩
  | d::ds => ⟨.back,ds.map .raw++[.start],.raw d::r,one,two⟩

private theorem rewind (ds : List Digit) (r : List Cell) (vs ws vp wp vr wr : List Bool)
    (hv : ds.length=vs.length) (hw : ds.length=ws.length) :
    execute tick (ds.length+1) (backAt ds r ⟨vs++vp,vr⟩ ⟨ws++wp,wr⟩) =
      (⟨.ready,[.start],ds.reverse.map .raw++r,⟨vp,vs.reverse++vr⟩,⟨wp,ws.reverse++wr⟩⟩,[]) := by
  induction ds generalizing r vs ws vr wr with
  | nil => cases vs <;> cases ws <;> first | rfl | simp_all
  | cons d ds ih =>
    cases vs with
    | nil => simp at hv
    | cons vb vs =>
      cases ws with
      | nil => simp at hw
      | cons wb ws =>
        have H : tick (backAt (d::ds) r ⟨(vb::vs)++vp,vr⟩ ⟨(wb::ws)++wp,wr⟩) =
            (backAt ds (.raw d::r) ⟨vs++vp,vb::vr⟩ ⟨ws++wp,wb::wr⟩,[]) := by cases ds <;> rfl
        rw [List.length_cons,next H,ih _ _ _ _ _ (by simpa using hv) (by simpa using hw)]
        simp [List.reverse_cons,List.append_assoc]

def cost (w : Nat) := 2*w+2

/-- Exact dual-head write and rewind of the physical signed residue.
The original modulus/remainder row, including its suffix, is untouched
as data and restored to its input position. -/
theorem mounted (neg : Bool) (w q rho : Nat) (rows : List Digit) (tail : List Cell)
    (v z : List Bool) (wl : rows.length=w)
    (Q : represented Digit.p rows=q) (V : represented Digit.x rows=rho)
    (lt : rho<q) (fit : q<2^w) :
    let word := canonicalBits w (if neg then q-rho else rho)
    execute tick (cost w) (start neg [.start] (rows.map .raw++ .stop::tail) v z) =
      (⟨.ready,[.start],rows.map .raw++ .stop::tail,⟨v,word⟩,⟨z,word⟩⟩,[]) := by
  let k := columns neg rows false
  let cs := k.1
  let out := canonicalBits w (if neg then q-rho else rho)
  have L : cs.length=w := (cols_len neg rows false).trans wl
  have K : k.2=false ∧ represented id cs=(if neg then q-rho else rho) := by
    simpa only [k,cs,Q,V] using columns_value neg rows (by rwa [Q,V])
  have fits : (if neg then q-rho else rho)<2^w := by cases neg <;> simp <;> omega
  have W : cs=out := by
    apply sameBits
    · simpa only [out,canonicalBits,List.length_map,encode_length] using L
    · rw [K.2]
      have E := (encode_read w _ 0 0 fits (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
      simpa only [out,canonicalBits,represented_map,id_eq] using E.symm
  let mid : State := ⟨.forward neg false,rows.reverse.map .raw++[.start],.stop::tail,
    ⟨cs.reverse++v,[]⟩,⟨cs.reverse++z,[]⟩⟩
  have H := scan neg rows false [.start] (.stop::tail) v z
  have A : execute tick w (start neg [.start] (rows.map .raw++ .stop::tail) v z) = (mid,[]) := by
    simpa only [wl,start,k,mid,K.1,cs] using H
  have J : tick mid = (backAt rows.reverse (.stop::tail) ⟨cs.reverse++v,[]⟩ ⟨cs.reverse++z,[]⟩,[]) := by
    cases h : rows.reverse <;> simp [mid,tick,backAt,h]
  have N : rows.reverse.length=cs.reverse.length := by simp [wl,L]
  have F := rewind rows.reverse (.stop::tail) cs.reverse cs.reverse v z [] [] N N
  have N' : rows.reverse.length=w := by simp [wl]
  rw [show cost w = w+((w+1)+1) by simp [cost]; omega,execute_add,A]
  change execute tick ((w+1)+1) mid = _
  rw [next J]
  simpa only [N',List.reverse_reverse,List.append_nil,W] using F

end Copy

/-- Consumed sign and magnitude and auxiliary real divider tracks remain
owned. During the signed copy the live remainder sides are not copied:
the copy controller temporarily holds them instead. -/
structure Retained where
  sign : WordHead
  divider : Work

structure Metadata where
  sign : WordHead
  mode : ConductorRemainderTape.Mode
  input : List Bool
  qPast : List Bool
  expLeft : List Bool
  expRight : List Bool

private def detach (h : WordHead) (s : Work) : Metadata :=
  ⟨h,s.core.mode,s.core.input,s.qPast,s.expLeft,s.expRight⟩

private def restore (m : Metadata) (s : Copy.State) : Retained :=
  ⟨m.sign,⟨⟨m.mode,m.input,s.left,s.right⟩,m.qPast,m.expLeft,m.expRight⟩⟩

inductive State where
  | input (header : WordHead) (a : Work) (v z : List Bool)
  | division (neg : Bool) (header : WordHead) (a : Work) (v z : List Bool)
  | copy (held : Metadata) (s : Copy.State)
  | done (retained : Retained) (one two : WordHead)
  | malformed (header : WordHead) (a : Work) (v z : List Bool)

private def driveDone (s : Work) : Bool :=
  match s.core.mode with | .done _ => true | _ => false

private def shouldNegate (neg : Bool) (s : Work) : Bool :=
  match s.core.mode with
  | .done .zero => false
  | .done _ => neg
  | _ => false

private def resumeDivide (neg : Bool) (h : WordHead) (a : Work) (v z : List Bool) : State :=
  .copy (detach h a) (Copy.start (shouldNegate neg a) a.core.left a.core.right v z)

private def copyReady (s : Copy.State) : Bool :=
  match s.mode with | .ready => true | _ => false

/-- Literal sign-cell read, followed by the actual divider and signed
copy. We reuse the certified divider with its two auxiliary quotient
tracks; these are kept in the retained work state, not misreported
as coefficient output or omitted inputs. -/
def tick : State → State × List Bool
  | .input h a v z =>
    match h.rest with
    | b::bs => (.division b ⟨b::h.past,bs⟩ a v z,[])
    | [] => (.malformed h a v z,[])
  | .division neg h a v z =>
    if driveDone a then (resumeDivide neg h a v z,[])
    else (.division neg h (drive a).1 v z,[])
  | .copy m s =>
    if copyReady s then (.done (restore m s) s.one s.two,[])
    else (.copy m (Copy.tick s).1,[])
  | s@(.done _ _ _) | s@(.malformed _ _ _ _) => (s,[])

private theorem phase {A : Type} (f : A → A × List Bool) (wrap next : A → State)
    (done : A → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (wrap a)=(wrap (f a).1,[]))
    (stop : ∀ a, done a=true → tick (wrap a)=(next a,[]))
    (a z : A) (n : Nat) (H : (execute f n a).1=z) (Z : done z=true) :
    ChargedSegment tick (wrap a) (next z) [] (n+1) := by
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

def mounted (n w q x : Nat) (neg : Bool) (tail : List Cell) (sp sr v z : List Bool) : State :=
  .input ⟨sp,neg::sr⟩ ⟨ConductorRemainderTape.start n w x q tail,[],[],[]⟩ v z

def cost (n w : Nat) := 1+(ConductorRemainderTape.cost n w+1)+(Copy.cost n+1)

/-- Existing live left prefixes are preserved by both the divider and the signed copy.
From literal sign/magnitude and authentic q work rows to two actual
canonical affine operand heads. The sign cursor advances exactly once,
even for an encoded negative multiple; the unsigned magnitude is fully
read, the modulus/remainder source is back at its original mount, and
both produced words are physically rewound. -/
theorem mounted_at (n w q x : Nat) (neg : Bool) (tail : List Cell) (sp sr qp₀ e₁ e₂ v z : List Bool)
    (qfit : q<2^n) (xfit : x<2^w) (qp : 0<q) :
    ∃ (out : List Bool) (rows : List Digit),
      out.length=w ∧ rows.length=n ∧ represented Digit.p rows=q ∧ represented Digit.x rows=x%q ∧
      ChargedSegment tick (.input ⟨sp,neg::sr⟩ ⟨ConductorRemainderTape.start n w x q tail,qp₀,e₁,e₂⟩ v z)
        (.done ⟨⟨neg::sp,sr⟩,⟨⟨.done (classify (x%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
          canonicalBits w x++qp₀,out.reverse++e₁,out.reverse++e₂⟩⟩
          ⟨v,canonicalBits n (value q x neg)⟩ ⟨z,canonicalBits n (value q x neg)⟩)
        [] (cost n w) := by
  obtain ⟨out,rows,L,_,W,Q,V,E⟩ := ConductorRemainderTape.Quotient.drive_run n w x q tail qp₀ e₁ e₂ xfit qfit qp
  let c := classify (x%q)
  let r : ConductorRemainderTape.State := ⟨.done c,[],[.start],rows.map .raw++ .stop::tail⟩
  let a : Work := ⟨ConductorRemainderTape.start n w x q tail,qp₀,e₁,e₂⟩
  let h : WordHead := ⟨neg::sp,sr⟩
  let d : Work := ⟨r,canonicalBits w x++qp₀,out.reverse++e₁,out.reverse++e₂⟩
  have E' : execute drive (ConductorRemainderTape.cost n w) a=(d,out) := E
  have P : ChargedSegment tick (.input ⟨sp,neg::sr⟩ ⟨ConductorRemainderTape.start n w x q tail,qp₀,e₁,e₂⟩ v z) (.division neg h a v z) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have U := phase drive (.division neg h · v z) (resumeDivide neg h · v z) driveDone
    (by intro s h; rcases s with ⟨⟨m,i,l,r⟩,q,x,y⟩; cases m <;> first | rfl | cases h)
    (by intro s h; simp [tick,h]) (by intro s h; simp [tick,h])
    a d _ (congrArg Prod.fst E') rfl
  let take := neg && decide (x%q≠0)
  have D : shouldNegate neg d=take := by
    cases C : c with
    | zero =>
      have h0 := (ConductorRemainderTape.classify_zero _).mp C
      simp [shouldNegate,d,r,C,take,h0]
    | one =>
      have h0 : x%q≠0 := by intro h; simp [c,h,classify] at C
      simp [shouldNegate,d,r,C,take,h0]
    | other =>
      have h0 : x%q≠0 := by intro h; simp [c,h,classify] at C
      simp [shouldNegate,d,r,C,take,h0]
  have C' := Copy.mounted take n q (x%q) rows tail v z W Q V (Nat.mod_lt _ qp) qfit
  let held := detach h d
  let e : Copy.State := ⟨.ready,[.start],rows.map .raw++ .stop::tail,
    ⟨v,canonicalBits n (value q x neg)⟩,⟨z,canonicalBits n (value q x neg)⟩⟩
  have C'' : execute Copy.tick (Copy.cost n) (Copy.start take r.left r.right v z)=(e,[]) := C'
  have S := phase Copy.tick (.copy held ·) (fun s => .done (restore held s) s.one s.two) copyReady
    (by intro s h; rcases s with ⟨m,l,r,x,y⟩; cases m <;> first | rfl | cases h)
    (by intro s h; simp [tick,h]) (by intro s h; simp [tick,h])
    (Copy.start take r.left r.right v z) e _ (congrArg Prod.fst C'') rfl
  have U' : ChargedSegment tick (.division neg h a v z) (.copy held (Copy.start take r.left r.right v z))
      [] (ConductorRemainderTape.cost n w+1) := by
    simpa only [resumeDivide,D] using U
  exact ⟨out,rows,L,W,Q,V,(P.join U').join S⟩

/-- From literal sign/magnitude and authentic q work rows to two actual
canonical affine operand heads. The sign cursor advances exactly once,
even for an encoded negative multiple; the unsigned magnitude is fully
read, the modulus/remainder source is back at its original mount, and
both produced words are physically rewound. -/
theorem mounted_signed (n w q x : Nat) (neg : Bool) (tail : List Cell) (sp sr v z : List Bool)
    (qfit : q<2^n) (xfit : x<2^w) (qp : 0<q) :
    ∃ (out : List Bool) (rows : List Digit),
      out.length=w ∧ rows.length=n ∧ represented Digit.p rows=q ∧ represented Digit.x rows=x%q ∧
      ChargedSegment tick (mounted n w q x neg tail sp sr v z)
        (.done ⟨⟨neg::sp,sr⟩,⟨⟨.done (classify (x%q)),[],[.start],rows.map .raw++ .stop::tail⟩,
          canonicalBits w x,out.reverse,out.reverse⟩⟩
          ⟨v,canonicalBits n (value q x neg)⟩ ⟨z,canonicalBits n (value q x neg)⟩)
        [] (cost n w) := by
  simpa only [mounted,List.append_nil] using mounted_at n w q x neg tail sp sr [] [] [] v z qfit xfit qp

end PrimeFieldTapeLedger.ReducedAddTape.ConductorSignedCoefficientTape
