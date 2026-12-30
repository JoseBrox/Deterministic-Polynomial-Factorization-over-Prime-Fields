import PrimeFieldFactorization.ConductorRemainderTape

namespace PrimeFieldTapeLedger.ConductorTrialPrimeTape
open ReducedAddTape (Digit Cell represented bitN encode low)
open ConductorRemainderTape (Class classify)
abbrev Rem := ConductorRemainderTape.State

/-- Least-significant-first bits of the original q word. Its only live
head starts at the other end, because the remainder consumes MSB first. -/
def candidate (w q : Nat) : List Bool := (encode w q 0 0).map Digit.x

private theorem candidate_len (w q : Nat) : (candidate w q).length = w := by
  simp [candidate,ReducedAddTape.encode_length]

private theorem candidate_value (w q : Nat) (fit : q<2^w) :
    represented id (candidate w q) = q := by
  simpa only [candidate,ReducedAddTape.represented_map,id_eq] using
    (ReducedAddTape.encode_read w q 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

namespace Increment
/-- The scan simultaneously rewinds the one read-only q head towards its
high end, increments p and zeros both residue tracks on the one scratch
word. Equality is tested by the actual q cells, low-to-high. -/
inductive Mode where
  | scan (carry eq : Bool)
  | back (eq : Bool)
  | ready (eq : Bool)
  | bad
  deriving DecidableEq

structure State where
  mode : Mode
  qPast : List Bool
  qRight : List Bool
  left : List Cell
  right : List Cell
  deriving DecidableEq

private def column (d : Digit) (c : Bool) : Digit × Bool :=
  (⟨false,false,Bool.xor d.p c⟩,d.p && c)

def tick (s : State) : State × List Bool :=
  match s.mode with
  | .scan c e =>
    match s.right,s.qPast with
    | .raw d::ds,b::bs =>
      let k := column d c
      (⟨.scan k.2 (e && decide (k.1.p=b)),bs,b::s.qRight,.raw k.1::s.left,ds⟩,[])
    | .stop::_,[] =>
      if c then ({s with mode := .bad},[]) else
        match s.left with
        | a::as => (⟨.back e,[],s.qRight,as,a::s.right⟩,[])
        | [] => ({s with mode := .bad},[])
    | _,_ => ({s with mode := .bad},[])
  | .back e =>
    match s.right with
    | .raw _::_ =>
      match s.left with
      | a::as => (⟨.back e,s.qPast,s.qRight,as,a::s.right⟩,[])
      | [] => ({s with mode := .bad},[])
    | .start::ds => (⟨.ready e,s.qPast,s.qRight,.start::s.left,ds⟩,[])
    | _ => ({s with mode := .bad},[])
  | .ready _ | .bad => (s,[])

private def moveRows : List Digit → Bool → List Digit × Bool
  | [],c => ([],c)
  | d::ds,c =>
    let k := column d c
    let r := moveRows ds k.2
    (k.1::r.1,r.2)

private def sameWord : List Digit → List Bool → Bool
  | [],[] => true
  | d::ds,b::bs => decide (d.p=b) && sameWord ds bs
  | _,_ => false

private theorem moveRows_length (ds : List Digit) (c : Bool) :
    (moveRows ds c).1.length=ds.length := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => simp [moveRows,ih]

private theorem local_inc (d : Digit) (c : Bool) :
    bitN (column d c).1.p + 2*bitN (column d c).2 = bitN d.p + bitN c := by
  rcases d with ⟨x,y,p⟩
  cases x <;> cases y <;> cases p <;> cases c <;> decide

private theorem moveRows_value (ds : List Digit) (c : Bool) :
    represented Digit.p (moveRows ds c).1 + 2^ds.length*bitN (moveRows ds c).2 =
      represented Digit.p ds + bitN c := by
  induction ds generalizing c with
  | nil => simp [moveRows,represented]
  | cons d ds ih =>
    have H := ih (column d c).2
    have I := local_inc d c
    simp only [moveRows,represented,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

private theorem q_eq (ds : List Digit) (bs : List Bool) (len : ds.length=bs.length) :
    sameWord ds bs = true ↔ represented Digit.p ds = represented id bs := by
  induction ds generalizing bs with
  | nil => cases bs <;> simp_all [sameWord,represented]
  | cons d ds ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have V : (bitN d.p + 2*represented Digit.p ds = bitN b+2*represented id bs) ↔
          (d.p=b ∧ represented Digit.p ds=represented id bs) := by
        cases d.p <;> cases b <;> simp [bitN] <;> omega
      simpa only [sameWord,Bool.and_eq_true,decide_eq_true_eq,ih bs (by simpa using len),
        represented,id_eq] using V.symm

private theorem payload (ds : List Digit) (c : Bool) :
    ∀ d ∈ (moveRows ds c).1, d.x=false ∧ d.y=false := by
  induction ds generalizing c with
  | nil => simp [moveRows]
  | cons d ds ih => simpa [moveRows,column] using ih (d.p && c)

/-- At fixed width, zero residue tracks and the interpreted modulus
determine exactly the old core's canonical mounting. -/
private theorem exact_rows (ds : List Digit) (n v : Nat) (wl : ds.length=n)
    (vp : represented Digit.p ds=v) (hx : ∀ d ∈ ds, d.x=false ∧ d.y=false) :
    ds = encode n 0 0 v := by
  subst n
  subst v
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨x,y⟩ := hx d (by simp)
    have Z := ih (fun a ha => hx a (by simp [ha]))
    have A : low (bitN d.p+2*represented Digit.p ds) = d.p := by
      cases d.p <;> simp [low,bitN] <;> omega
    have B : (bitN d.p+2*represented Digit.p ds)/2=represented Digit.p ds := by
      cases d.p <;> simp [bitN] <;> omega
    simp only [List.length_cons,represented,encode,A,B]
    rw [← Z]
    apply congrArg (fun a : Digit => a::ds)
    change d = ⟨false,false,d.p⟩
    cases d
    simp only at x y
    subst_vars
    rfl

private theorem next {s z : State} (h : tick s = (z,[])) (n : Nat) :
    execute tick (n+1) s = execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem scan_run (rows : List Digit) (bs pr : List Bool)
    (l r : List Cell) (c e : Bool) (wl : bs.length=rows.length) :
    let ds := moveRows rows c
    execute tick rows.length ⟨.scan c e,bs,pr,l,rows.map .raw++r⟩ =
      (⟨.scan ds.2 (e && sameWord ds.1 bs),[],bs.reverse++pr,ds.1.reverse.map .raw++l,r⟩,[]) := by
  induction rows generalizing bs pr l c e with
  | nil =>
    cases bs with
    | nil => cases e <;> rfl
    | cons => simp at wl
  | cons d ds ih =>
    cases bs with
    | nil => simp at wl
    | cons b bs =>
      let k := column d c
      have H : tick ⟨.scan c e,b::bs,pr,l,(d::ds).map .raw++r⟩ =
          (⟨.scan k.2 (e && decide (k.1.p=b)),bs,b::pr,.raw k.1::l,ds.map .raw++r⟩,[]) := rfl
      rw [List.length_cons,next H,ih _ _ _ _ _ (by simpa using wl)]
      simp [moveRows,sameWord,k,List.reverse_cons,List.append_assoc,Bool.and_assoc]

private def backAt (rows : List Digit) (q : List Bool) (tail : List Cell) (e : Bool) : State :=
  match rows with
  | [] => ⟨.back e,[],q,[],.start::tail⟩
  | d::ds => ⟨.back e,[],q,ds.map .raw++[.start],.raw d::tail⟩

private theorem back_run (rows : List Digit) (q : List Bool) (tail : List Cell) (e : Bool) :
    execute tick (rows.length+1) (backAt rows q tail e) =
      (⟨.ready e,[],q,[.start],rows.reverse.map .raw++tail⟩,[]) := by
  induction rows generalizing tail with
  | nil => rfl
  | cons d ds ih =>
    have H : tick (backAt (d::ds) q tail e) = (backAt ds q (.raw d::tail) e,[]) := by
      cases ds <;> rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

def start (qPast : List Bool) (left right : List Cell) : State :=
  ⟨.scan true true,qPast,[],left,right⟩

def cost (w : Nat) := 2*w+2

/-- Exact paid successor and comparison, from a completed remainder word.
One sweep overwrites residues and restores the candidate; another rewinds
the same modulus head. No predicted comparison or result is mounted. -/
theorem run (w q d : Nat) (rows : List Digit) (tail : List Cell)
    (wl : rows.length=w) (mv : represented Digit.p rows=d)
    (qfit : q<2^w) (dFit : d+1<2^w) :
    execute tick (cost w) (start (candidate w q) [.start] (rows.map .raw++ .stop::tail)) =
      (⟨.ready (decide (d+1=q)),[],(candidate w q).reverse,[.start],
        (encode w 0 0 (d+1)).map .raw++ .stop::tail⟩,[]) := by
  let a := (moveRows rows true).1
  let eq := decide (d+1=q)
  have L : a.length=w := (moveRows_length rows true).trans wl
  have E := moveRows_value rows true
  rw [wl,mv] at E
  change represented Digit.p a + 2^w * bitN (moveRows rows true).2 = d+1 at E
  have C : (moveRows rows true).2 = false := by
    cases t : (moveRows rows true).2
    · rfl
    · simp [t,bitN] at E
      omega
  have V : represented Digit.p a=d+1 := by simpa [C,bitN] using E
  have K : sameWord a (candidate w q) = eq := by
    apply Bool.eq_iff_iff.mpr
    rw [q_eq a (candidate w q) (L.trans (candidate_len _ _).symm),V,candidate_value w q qfit]
    simp [eq]
  have code := exact_rows a w (d+1) L V (payload rows true)
  have S := scan_run rows (candidate w q) [] [.start] (.stop::tail) true true
    (by rw [candidate_len,wl])
  rw [wl] at S
  let mid : State := ⟨.scan false eq,[],(candidate w q).reverse,a.reverse.map .raw++[.start],.stop::tail⟩
  have H : execute tick w (start (candidate w q) [.start] (rows.map .raw++ .stop::tail)) = (mid,[]) := by
    simpa [mid,start,a,C,K] using S
  have J : tick mid = (backAt a.reverse (candidate w q).reverse (.stop::tail) eq,[]) := by
    cases h : a.reverse <;> simp [mid,tick,backAt,h]
  have B := back_run a.reverse (candidate w q).reverse (.stop::tail) eq
  have La : a.reverse.length=w := by simpa using L
  rw [La,List.reverse_reverse,code] at B
  rw [show cost w = w+((w+1)+1) by simp [cost]; omega,execute_add,H]
  change execute tick ((w+1)+1) mid = _
  rw [next J,code]
  exact B

end Increment

structure Work where
  rem : Rem
  past : List Bool

private def movedPast (s : Rem) (past : List Bool) : List Bool :=
  match s.mode,s.input with
  | .ready _,b::_ => b::past
  | _,_ => past

private def divTick (s : Work) : Work × List Bool :=
  (⟨(ConductorRemainderTape.tick s.rem).1,movedPast s.rem s.past⟩,[])

private theorem div_framed (s : Work) :
    (divTick s).1.past.reverse++(divTick s).1.rem.input = s.past.reverse++s.rem.input := by
  rcases s with ⟨⟨m,i,l,r⟩,p⟩
  cases m with
  | ready => cases i <;> simp [divTick,movedPast,ConductorRemainderTape.tick,List.reverse_cons,List.append_assoc]
  | done | bad => rfl
  | scan =>
    cases r with
    | nil => rfl
    | cons a r => cases a <;> first | rfl | cases l <;> rfl
  | back =>
    cases r with
    | nil => rfl
    | cons a r => cases a <;> first | rfl | cases l <;> rfl

private theorem div_frames (n : Nat) (s : Work) :
    let z := (execute divTick n s).1
    z.past.reverse++z.rem.input = s.past.reverse++s.rem.input := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2]
    exact (ih (divTick s).1).trans (div_framed s)

private theorem div_projects (n : Nat) (s : Work) :
    let z := execute divTick n s
    (z.1.rem,z.2) = ((execute ConductorRemainderTape.tick n s.rem).1,[]) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simpa only [divTick,List.nil_append] using ih (divTick s).1

/-- All arithmetic runs on one candidate head and the same two-track
remainder work head. A true terminal state is reached exactly when the
first unchecked trial divisor was incremented to q itself. -/
inductive State where
  | division (s : Work)
  | increment (s : Increment.State)
  | done (answer : Bool) (qPast qRight : List Bool) (left right : List Cell)

private def divReady (s : Work) : Bool :=
  match s.rem.mode with | .done _ => true | _ => false

private def divResume (s : Work) : State :=
  match s.rem.mode with
  | .done .zero => .done false s.past s.rem.input s.rem.left s.rem.right
  | _ => .increment (Increment.start s.past s.rem.left s.rem.right)

private def incReady (s : Increment.State) : Bool :=
  match s.mode with | .ready _ => true | _ => false

private def incResume (s : Increment.State) : State :=
  match s.mode with
  | .ready true => .done true s.qPast s.qRight s.left s.right
  | _ => .division ⟨⟨.ready .zero,s.qRight,s.left,s.right⟩,s.qPast⟩

/-- One step, including explicit controller dispatch steps between
arithmetic and successor/comparison; no host comparison of q or d. -/
def tick : State → State × List Bool
  | .division s =>
    if divReady s then (divResume s,[]) else
      let z := divTick s
      (.division z.1,z.2)
  | .increment s =>
    if incReady s then (incResume s,[]) else
      let z := Increment.tick s
      (.increment z.1,z.2)
  | s@(.done _ _ _ _ _) => (s,[])

private theorem until_ready {A : Type}
    (f : A → A × List Bool) (enter resume : A → State) (ready : A → Bool)
    (idle : ∀ a, ready a=true → f a=(a,[]))
    (go : ∀ a, ready a=false → tick (enter a)=(enter (f a).1,(f a).2))
    (stop : ∀ a, ready a=true → tick (enter a)=(resume a,[]))
    (a z : A) (n : Nat) (E : execute f n a=(z,[])) (R : ready z=true) :
    ChargedSegment tick (enter a) (resume z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change (a,[]) = (z,[]) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z R]⟩
  | succ n ih =>
    cases ha : ready a with
    | true =>
      have K (m : Nat) : execute f m a=(a,[]) := by
        induction m with
        | zero => rfl
        | succ m ih' => simp only [execute.eq_2,idle a ha,ih',List.nil_append]
      rw [K] at E
      cases E
      exact ⟨1,by omega,by simp [execute,stop z ha]⟩
    | false =>
      rw [execute.eq_2] at E
      let r := execute f n (f a).1
      have P : r.1=z := congrArg Prod.fst E
      have K : (f a).2=[] ∧ r.2=[] := List.append_eq_nil_iff.mp (congrArg Prod.snd E)
      obtain ⟨t,ht,F⟩ := ih (f a).1 (Prod.ext P K.2)
      exact ⟨t+1,by omega,by simp only [execute.eq_2,go a ha,K.1,F,List.nil_append]⟩

private theorem close_div {s z : Work} {n : Nat}
    (E : execute divTick n s=(z,[])) (R : divReady z=true) :
    ChargedSegment tick (.division s) (divResume z) [] (n+1) :=
  until_ready divTick State.division divResume divReady
    (by intro a H; rcases a with ⟨⟨m,i,l,r⟩,p⟩; cases m <;> first | rfl | simp [divReady] at H)
    (by intro a H; simp [tick,H]) (by intro a H; simp [tick,H]) s z n E R

private theorem close_inc {s z : Increment.State} {n : Nat}
    (E : execute Increment.tick n s=(z,[])) (R : incReady z=true) :
    ChargedSegment tick (.increment s) (incResume z) [] (n+1) :=
  until_ready Increment.tick State.increment incResume incReady
    (by intro a H; rcases a with ⟨m,i,o,l,r⟩; cases m <;> first | rfl | simp [incReady] at H)
    (by intro a H; simp [tick,H]) (by intro a H; simp [tick,H]) s z n E R

/-- Initial divisor 2 is a literal constant-width scratch word. This
path starts only after the conductor gate's q>2 range check. -/
def mounted (w q d : Nat) (tail : List Cell) : State :=
  .division ⟨ConductorRemainderTape.start w w q d tail,[]⟩

private theorem division_run (w q d : Nat) (tail : List Cell)
    (qfit : q<2^w) (dfit : d<2^w) (dp : 0<d) :
    let c := classify (q%d)
    ∃ rows : List Digit, rows.length=w ∧ represented Digit.p rows=d ∧
      ChargedSegment tick (mounted w q d tail)
        (divResume ⟨⟨.done c,[],[.start],rows.map .raw++ .stop::tail⟩,candidate w q⟩)
        [] (ConductorRemainderTape.cost w w+1) := by
  let c := classify (q%d)
  obtain ⟨rows,wl,mv,_,E⟩ := ConductorRemainderTape.compute w w q d tail qfit dfit dp
  let start : Work := ⟨ConductorRemainderTape.start w w q d tail,[]⟩
  let finish : Rem := ⟨.done c,[],[.start],rows.map .raw++ .stop::tail⟩
  let n := ConductorRemainderTape.cost w w
  let z := execute divTick n start
  have P := div_projects n start
  change execute ConductorRemainderTape.tick n start.rem = (finish,[c]) at E
  rw [E] at P
  have H : z.1.rem=finish := congrArg Prod.fst P
  have N : z.2=[] := congrArg Prod.snd P
  have F := div_frames n start
  change z.1.past.reverse++z.1.rem.input = (candidate w q).reverse at F
  rw [H] at F
  change z.1.past.reverse++[] = (candidate w q).reverse at F
  have Q : z.1.past=candidate w q := List.reverse_inj.mp (by simpa using F)
  have Z : z.1 = ⟨finish,candidate w q⟩ := by
    cases t : z.1 with
    | mk r p =>
      rw [t] at H Q
      change r=finish at H
      change p=candidate w q at Q
      cases H
      cases Q
      rfl
  exact ⟨rows,wl,mv,close_div (Prod.ext Z N) (by rfl)⟩

def nondivisors (q d : Nat) : Prop :=
  ∀ m, d≤m → m<q → q%m ≠ 0

/-- Literal retained divisor columns on a false result. In the seeded
degree use, starting at two makes this the least proper divisor. -/
def FalseDivisor (w N lower : Nat) (tail : List Cell) (qp qr : List Bool)
    (l r : List Cell) : Prop :=
  ∃ (d : Nat) (rows : List Digit),
    lower ≤ d ∧ d < N ∧ N % d = 0 ∧
    (∀ a, lower ≤ a → a < d → N % a ≠ 0) ∧
    rows.length = w ∧ represented Digit.p rows = d ∧
    qp = candidate w N ∧ qr = [] ∧ l = [.start] ∧ r = rows.map .raw ++ .stop :: tail

def roundBudget (w : Nat) := (ConductorRemainderTape.cost w w+1)+(Increment.cost w+1)

def budget (w q : Nat) := (q-2)*roundBudget w

private theorem increase_budget {A : Type} {S : Type} {f : S → S × List A} {a z : S}
    {out : List A} {n m : Nat} (H : ChargedSegment f a z out n) (h : n≤m) :
    ChargedSegment f a z out m := by
  obtain ⟨t,ht,E⟩ := H
  exact ⟨t,Nat.le_trans ht h,E⟩

/-- Literal rewound dividend and divisor rows at the original true stop. -/
private def positiveEnd (w q : Nat) (tail : List Cell) (qp qr : List Bool)
    (l r : List Cell) : Prop :=
  qp = [] ∧ qr = (candidate w q).reverse ∧ l = [.start] ∧
    r = (encode w 0 0 q).map .raw ++ .stop :: tail

private theorem loop (w q d : Nat) (tail : List Cell)
    (qfit : q<2^w) (d0 : 2≤d) (dq : d<q) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ nondivisors q d) ∧
      (b=true → positiveEnd w q tail qp qr l r) ∧
      (b=false → FalseDivisor w q d tail qp qr l r) ∧
      ChargedSegment tick (mounted w q d tail) (.done b qp qr l r) []
        ((q-d)*roundBudget w) := by
  generalize he : q-d=m
  induction m using Nat.strongRecOn generalizing d with
  | ind m ih =>
    have dp : 0<d := by omega
    obtain ⟨rows,wl,mv,R⟩ := division_run w q d tail qfit (by omega) dp
    let l : List Cell := [.start]
    let r : List Cell := rows.map .raw++ .stop::tail
    by_cases hz : q%d=0
    · have C : classify (q%d) = .zero := (ConductorRemainderTape.classify_zero _).mpr hz
      have T : ChargedSegment tick (mounted w q d tail) (.done false (candidate w q) [] l r) []
          (ConductorRemainderTape.cost w w+1) := by simpa only [C,divResume] using R
      refine ⟨false,candidate w q,[],l,r,?_,(fun h => by cases h),?_,increase_budget T ?_⟩
      · constructor
        · intro h
          cases h
        · intro h
          exact (h d (Nat.le_refl _) dq hz).elim
      · intro _
        refine ⟨d,rows,Nat.le_refl _,dq,hz,?_,wl,mv,rfl,rfl,rfl,rfl⟩
        intro a ha hb
        exact (Nat.not_lt_of_ge ha hb).elim
      · change ConductorRemainderTape.cost w w+1 ≤ m*roundBudget w
        calc
          _ ≤ roundBudget w := by simp [roundBudget]
          _ = 1*roundBudget w := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · let c := classify (q%d)
      have C : c ≠ .zero := fun e => hz ((ConductorRemainderTape.classify_zero _).mp e)
      have ER : divResume ⟨⟨.done c,[],l,r⟩,candidate w q⟩ =
          .increment (Increment.start (candidate w q) l r) := by
        cases e : c <;> first | rfl | exact (C e).elim
      change ChargedSegment tick _ (divResume ⟨⟨.done c,[],l,r⟩,candidate w q⟩) [] _ at R
      rw [ER] at R
      have I := Increment.run w q d rows tail wl mv qfit (by omega)
      have S := close_inc I (by rfl)
      have EB : nondivisors q d ↔ nondivisors q (d+1) := by
        refine ⟨fun H a ha hb => H a (by omega) hb,?_⟩
        intro H a da aq
        by_cases ad : a=d
        · simpa [ad] using hz
        · exact H a (by omega) aq
      by_cases last : d+1=q
      · let rs := (encode w 0 0 (d+1)).map Cell.raw++ .stop::tail
        have J : ChargedSegment tick (.increment (Increment.start (candidate w q) l r))
            (.done true [] (candidate w q).reverse [.start] rs) [] (Increment.cost w+1) := by
          simpa [last,incResume,rs] using S
        have M : m=1 := by omega
        refine ⟨true,[],(candidate w q).reverse,[.start],rs,?_,?_,
          (fun h => by cases h),?_⟩
        · refine ⟨fun _ => EB.mpr ?_,fun _ => rfl⟩
          intro a ha hb
          omega
        · intro _
          exact ⟨rfl,rfl,rfl,by simp only [rs,last]⟩
        · simpa only [M,Nat.one_mul,roundBudget,List.nil_append] using R.join J
      · have dq' : d+1<q := by omega
        have J : ChargedSegment tick (.increment (Increment.start (candidate w q) l r))
            (mounted w q (d+1) tail) [] (Increment.cost w+1) := by
          change ChargedSegment tick (.increment (Increment.start (candidate w q) l r))
            (.division ⟨⟨.ready .zero,(candidate w q).reverse,[.start],
              (encode w 0 0 (d+1)).map .raw++ .stop::tail⟩,[]⟩) [] (Increment.cost w+1)
          simpa only [last,decide_false,incResume] using S
        obtain ⟨b,qp,qr,sl,sr,B,U,F,H⟩ := ih (q-(d+1)) (by omega) (d+1) (by omega) dq' rfl
        refine ⟨b,qp,qr,sl,sr,B.trans EB.symm,U,?_,?_⟩
        · intro hb
          obtain ⟨a,rows,ha,aq,md,first,wl,v,E₀,E₁,E₂,E₃⟩ := F hb
          refine ⟨a,rows,by omega,aq,md,?_,wl,v,E₀,E₁,E₂,E₃⟩
          intro j hj ja
          by_cases eq : j=d
          · simpa only [eq] using hz
          · exact first j (by omega) ja
        · have M : m=1+(q-(d+1)) := by omega
          rw [M,Nat.add_mul,Nat.one_mul]
          simpa only [roundBudget,List.nil_append] using (R.join J).join H

/-- Retain the actual right-fence candidate and divisor rows when the
first divider finds zero. No successor trial divisor has been launched. -/
theorem first_divisor_zero (w q : Nat) (tail : List Cell) (qfit : q < 2^w)
    (big : 2 < q) (zero : q % 2 = 0) :
    ∃ rows : List Digit, rows.length = w ∧ represented Digit.p rows = 2 ∧
      ChargedSegment tick (mounted w q 2 tail)
        (.done false (candidate w q) [] [.start] (rows.map .raw ++ .stop :: tail)) []
        (ConductorRemainderTape.cost w w + 1) := by
  obtain ⟨rows, size, modulus, run⟩ :=
    division_run w q 2 tail qfit (by omega) (by decide)
  have hz : classify (q % 2) = .zero :=
    (ConductorRemainderTape.classify_zero _).mpr zero
  exact ⟨rows, size, modulus, by simpa only [hz, divResume] using run⟩

/-- The same reference run retains the complete true bank and the
existing false-divisor receipt, without presupposing which stop occurs. -/
theorem reference_run_heads_with_stops (w N : Nat) (tail : List Cell)
    (fit : N<2^w) (big : 2<N) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ nondivisors N 2) ∧
      (b=true → qp=[] ∧ qr=(candidate w N).reverse ∧ l=[.start] ∧
        r=(encode w 0 0 N).map .raw ++ .stop :: tail) ∧
      (b=false → FalseDivisor w N 2 tail qp qr l r) ∧
      ChargedSegment tick (mounted w N 2 tail) (.done b qp qr l r) [] (budget w N) := by
  exact loop w N 2 tail fit (Nat.le_refl _) big

/-- The existing trial run, with its same false terminal divisor retained. -/
theorem reference_run_heads_with_divisor (w N : Nat) (tail : List Cell)
    (fit : N<2^w) (big : 2<N) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ nondivisors N 2) ∧
      (b=true → qp=[] ∧ qr=(candidate w N).reverse) ∧
      (b=false → FalseDivisor w N 2 tail qp qr l r) ∧
      ChargedSegment tick (mounted w N 2 tail) (.done b qp qr l r) [] (budget w N) := by
  obtain ⟨b,qp,qr,l,r,H,P,F,E⟩ := reference_run_heads_with_stops w N tail fit big
  exact ⟨b,qp,qr,l,r,H,(fun h => ⟨(P h).1,(P h).2.1⟩),F,E⟩

/-- The same positive execution, retaining the actual divisor rows at
its true stop. The last increment left the trial divisor at q, not 2. -/
theorem reference_run_prime (w q : Nat) (tail : List Cell)
    (qfit : q<2^w) (qbig : 2<q) (valid : nondivisors q 2) :
    ChargedSegment tick (mounted w q 2 tail)
      (.done true [] (candidate w q).reverse [.start]
        ((encode w 0 0 q).map .raw ++ .stop :: tail)) [] (budget w q) := by
  obtain ⟨b,qp,qr,l,r,H,P,_,E⟩ := loop w q 2 tail qfit (by omega) qbig
  have B : b = true := H.mpr valid
  obtain ⟨rfl,rfl,rfl,rfl⟩ := P B
  simpa only [B,budget] using E

/-- Uniform reference primality on an authenticated bit-width w candidate
q>2. Trial divisor 2 and q's bits are mounted; all following divisors
are produced in place. The budget is exponential in w, not a polynomial
primality bound and not the paper's fast setup tariff. -/
theorem reference_run_heads (w q : Nat) (tail : List Cell) (qfit : q<2^w) (qbig : 2<q) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ nondivisors q 2) ∧
      (b=true → qp=[] ∧ qr=(candidate w q).reverse) ∧
      ChargedSegment tick (mounted w q 2 tail) (.done b qp qr l r) [] (budget w q) := by
  obtain ⟨b,qp,qr,l,r,H,U,_,E⟩ := reference_run_heads_with_divisor w q tail qfit qbig
  exact ⟨b,qp,qr,l,r,H,U,E⟩

theorem reference_run (w q : Nat) (tail : List Cell) (qfit : q<2^w) (qbig : 2<q) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ nondivisors q 2) ∧
      ChargedSegment tick (mounted w q 2 tail) (.done b qp qr l r) [] (budget w q) := by
  obtain ⟨b,qp,qr,l,r,H,_,E⟩ := reference_run_heads w q tail qfit qbig
  exact ⟨b,qp,qr,l,r,H,E⟩

end PrimeFieldTapeLedger.ConductorTrialPrimeTape
