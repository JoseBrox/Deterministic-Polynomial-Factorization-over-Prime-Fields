import PrimeFieldFactorization.ConductorEulerInit

namespace PrimeFieldTapeLedger.ReducedAddTape.EulerExponent
open EulerInit (Controller)
open ResultReissue (EulerState eulerTick powerBudget)

inductive Mark where
  | start | low | high
  deriving DecidableEq

inductive Mode where
  | boot | first | forward | copyBack | expBack | restore | ready | malformed
  deriving DecidableEq

structure Work where
  m : Mode
  modulus : WordHead
  exponent : WordHead
  left : List Mark
  right : List Mark

private def prev (s : WordHead) : Option WordHead :=
  match s.past with
  | [] => none
  | b::bs => some ⟨bs,b::s.rest⟩

private def writeR (s : WordHead) (b : Bool) : WordHead := ⟨b::s.past,s.rest.tail⟩

/-- All shifts use the actual modulus and exponent cursors. The guide
has one distinguished low cell. The first return sweep copies no bit
at that cell, and the turn appended one high zero. The second sweep
mounts the output and restores the original modulus without crossing
its arbitrary historical prefix. -/
def tick (s : Work) : Work × List Bool :=
  let bad := ({s with m := .malformed},[])
  match s.m with
  | .boot =>
    match s.left,s.right,s.exponent.rest with
    | [],[],[] => ({s with m := .first,left := [.start]},[])
    | _,_,_ => bad
  | .first =>
    match s.modulus.rest with
    | b::bs => (⟨.forward,s.modulus.advance b bs,s.exponent,.low::s.left,[]⟩,[])
    | [] => bad
  | .forward =>
    match s.modulus.rest with
    | b::bs => (⟨.forward,s.modulus.advance b bs,s.exponent,.high::s.left,[]⟩,[])
    | [] =>
      match s.left,prev s.modulus with
      | g::gs,some q => (⟨.copyBack,q,writeR s.exponent false,gs,[g]⟩,[])
      | _,_ => bad
  | .copyBack =>
    match s.right,s.modulus.rest with
    | .high::_,b::_ =>
      match s.left,prev s.modulus with
      | g::gs,some q => (⟨.copyBack,q,writeR s.exponent b,gs,g::s.right⟩,[])
      | _,_ => bad
    | .low::_,true::_ => ({s with m := .expBack},[])
    | _,_ => bad
  | .expBack =>
    match s.right,s.modulus.rest with
    | g::gs,b::bs =>
      match prev s.exponent with
      | some e => (⟨.expBack,s.modulus.advance b bs,e,g::s.left,gs⟩,[])
      | none => bad
    | [],[] =>
      match s.left,prev s.modulus with
      | g::gs,some q => (⟨.restore,q,s.exponent,gs,[g]⟩,[])
      | _,_ => bad
    | _,_ => bad
  | .restore =>
    match s.right with
    | [.high] =>
      match s.left,prev s.modulus with
      | g::gs,some q => (⟨.restore,q,s.exponent,gs,[g]⟩,[])
      | _,_ => bad
    | [.low] => ({s with m := .ready,right := []},[])
    | _ => bad
  | .ready | .malformed => (s,[])

private theorem next {s z : Work} (h : tick s = (z,[])) (n : Nat) :
    execute tick (n+1) s = execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

def start (q e : WordHead) : Work := ⟨.boot,q,e,[],[]⟩

private theorem forward_run (bs p : List Bool) (e : WordHead) (l : List Mark) :
    execute tick bs.length ⟨.forward,⟨p,bs⟩,e,l,[]⟩ =
      (⟨.forward,⟨bs.reverse++p,[]⟩,e,List.replicate bs.length .high++l,[]⟩,[]) := by
  induction bs generalizing p l with
  | nil => rfl
  | cons b bs ih =>
    have H : tick ⟨.forward,⟨p,b::bs⟩,e,l,[]⟩ =
      (⟨.forward,⟨b::p,bs⟩,e,.high::l,[]⟩,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private def wordBack (xs : List Bool) (low : Bool) (past tail : List Bool) : WordHead :=
  match xs with
  | [] => ⟨past,low::tail⟩
  | b::bs => ⟨bs++low::past,b::tail⟩

private def backAt (xs : List Bool) (low : Bool) (past tail ep : List Bool) (r : List Mark) : Work :=
  match xs with
  | [] => ⟨.copyBack,wordBack [] low past tail,⟨ep,[]⟩,[.start],.low::r⟩
  | b::bs => ⟨.copyBack,wordBack (b::bs) low past tail,⟨ep,[]⟩,
      List.replicate bs.length .high++[.low,.start],.high::r⟩

private theorem copied_back (xs p tail ep : List Bool) (r : List Mark) :
    execute tick (xs.length+1) (backAt xs true p tail ep r) =
      (⟨.expBack,⟨p,true::(xs.reverse++tail)⟩,⟨xs.reverse++ep,[]⟩,
        [.start],.low::(List.replicate xs.length .high++r)⟩,[]) := by
  induction xs generalizing tail ep r with
  | nil => rfl
  | cons b bs ih =>
    have H : tick (backAt (b::bs) true p tail ep r) =
        (backAt bs true p (b::tail) (b::ep) (.high::r),[]) := by cases bs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.replicate_succ',List.append_assoc]

private theorem exponent_back (qs es : List Bool) (ts : List Mark)
    (qp ep er : List Bool) (l : List Mark)
    (he : es.length = qs.length) (ht : ts.length = qs.length) :
    execute tick qs.length ⟨.expBack,⟨qp,qs⟩,⟨es++ep,er⟩,l,ts⟩ =
      (⟨.expBack,⟨qs.reverse++qp,[]⟩,⟨ep,es.reverse++er⟩,ts.reverse++l,[]⟩,[]) := by
  induction qs generalizing es ts qp er l with
  | nil => cases es <;> cases ts <;> first | rfl | simp_all
  | cons b bs ih =>
    cases es with
    | nil => simp at he
    | cons a as =>
      cases ts with
      | nil => simp at ht
      | cons t ts =>
        have H : tick ⟨.expBack,⟨qp,b::bs⟩,⟨(a::as)++ep,er⟩,l,t::ts⟩ =
            (⟨.expBack,⟨b::qp,bs⟩,⟨as++ep,a::er⟩,t::l,ts⟩,[]) := rfl
        rw [List.length_cons,next H,ih _ _ _ _ _ (by simpa using he) (by simpa using ht)]
        simp [List.reverse_cons,List.append_assoc]

private def restoreAt (xs : List Bool) (low : Bool) (p tail : List Bool) (exp : WordHead) : Work :=
  match xs with
  | [] => ⟨.restore,wordBack [] low p tail,exp,[.start],[.low]⟩
  | b::bs => ⟨.restore,wordBack (b::bs) low p tail,exp,
      List.replicate bs.length .high++[.low,.start],[.high]⟩

private theorem restored (xs p tail : List Bool) (exp : WordHead) :
    execute tick (xs.length+1) (restoreAt xs true p tail exp) =
      (⟨.ready,⟨p,true::(xs.reverse++tail)⟩,exp,[.start],[]⟩,[]) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons b bs ih =>
    have H : tick (restoreAt (b::bs) true p tail exp) =
      (restoreAt bs true p (b::tail) exp,[]) := by cases bs <;> rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

def cost (n : Nat) := 4*n+3

/-- The nonzero odd low cell is consumed for validation but omitted from
the output. All other data are copied in high-to-low order, padded
with one zero, and both heads are mounted in exactly 4n+3 ticks. -/
theorem shifted_word (bs qp ep : List Bool) :
    execute tick (cost (bs.length+1)) (start ⟨qp,true::bs⟩ ⟨ep,[]⟩) =
      (⟨.ready,⟨qp,true::bs⟩,⟨ep,false::bs.reverse⟩,[.start],[]⟩,[]) := by
  let n := bs.length
  let m := n+1
  let s := start ⟨qp,true::bs⟩ ⟨ep,[]⟩
  let fwd : Work := ⟨.forward,⟨true::qp,bs⟩,⟨ep,[]⟩,[.low,.start],[]⟩
  let hi : Work := ⟨.forward,⟨bs.reverse++true::qp,[]⟩,⟨ep,[]⟩,
    List.replicate bs.length .high++[.low,.start],[]⟩
  let copy := backAt bs.reverse true qp [] (false::ep) []
  let ret : Work := ⟨.expBack,⟨qp,true::bs⟩,⟨bs++false::ep,[]⟩,
    [.start],.low::List.replicate bs.length .high⟩
  let ago : Work := ⟨.expBack,⟨(true::bs).reverse++qp,[]⟩,
    ⟨ep,false::bs.reverse⟩,(.low::List.replicate bs.length .high).reverse++[.start],[]⟩
  have E₀ : execute tick 2 s = (fwd,[]) := rfl
  have E₁ : execute tick n fwd = (hi,[]) := forward_run bs (true::qp) ⟨ep,[]⟩ [.low,.start]
  have E₂ : execute tick 1 hi = (copy,[]) := by
    have H : bs.reverse.length = bs.length := List.length_reverse
    cases t : bs.reverse with
    | nil =>
      simp only [t,List.length_nil] at H
      simp [hi,copy,tick,t,← H,prev,writeR,backAt,wordBack,execute]
    | cons a z =>
      simp only [t,List.length_cons] at H
      simp [hi,copy,tick,t,← H,prev,writeR,backAt,wordBack,execute,List.replicate_succ]
  have E₃ : execute tick m copy = (ret,[]) := by
    simpa [copy,ret,m,n] using copied_back bs.reverse qp [] (false::ep) []
  have E₄ : execute tick m ret = (ago,[]) := by
    have H := exponent_back (true::bs) (bs++[false]) (.low::List.replicate n .high)
      qp ep [] [.start] (by simp) (by simp [n])
    simpa [ret,ago,m,n,List.append_assoc,List.reverse_append] using H
  have E₅ : execute tick 1 ago = (restoreAt bs.reverse true qp [] ⟨ep,false::bs.reverse⟩,[]) := by
    have L : (List.replicate bs.length Mark.high) = List.replicate bs.reverse.length .high := by simp
    rw [show (1:Nat)=0+1 by rfl,execute.eq_2]
    cases t : bs.reverse with
    | nil =>
      simp only [t,List.length_nil] at L
      simp [ago,tick,L,t,prev,restoreAt,wordBack,execute]
    | cons a z =>
      simp only [t,List.length_cons] at L
      have G : (Mark.low :: List.replicate bs.length .high).reverse ++ [.start] =
          .high :: (List.replicate z.length .high ++ [.low,.start]) := by
        rw [List.reverse_cons,List.reverse_replicate,L,List.replicate_succ]
        simp [List.append_assoc]
      have K : ago = ⟨.expBack,⟨a::z++true::qp,[]⟩,⟨ep,false::(a::z)⟩,
          .high :: (List.replicate z.length .high ++ [.low,.start]),[]⟩ := by
        dsimp [ago]
        rw [G]
        simp [List.reverse_cons,t,List.append_assoc]
      rw [K]
      rfl
  have E₆ : execute tick m (restoreAt bs.reverse true qp [] ⟨ep,false::bs.reverse⟩) =
      (⟨.ready,⟨qp,true::bs⟩,⟨ep,false::bs.reverse⟩,[.start],[]⟩,[]) := by
    simpa [m,n] using restored bs.reverse qp [] ⟨ep,false::bs.reverse⟩
  have T : cost (bs.length+1) = 2+(n+(1+(m+(m+(1+m))))) := by simp [cost,n,m]; omega
  change execute tick (cost (bs.length+1)) s = _
  rw [T]
  simp only [execute_add,E₀,E₁,E₂,E₃,E₄,E₅,E₆,List.nil_append]

private theorem pad_zero (n a : Nat) (fit : a<2^n) :
    canonicalBits (n+1) a = canonicalBits n a++[false] := by
  induction n generalizing a with
  | zero =>
    have H : a=0 := by simp at fit; omega
    subst a
    rfl
  | succ n ih =>
    have H : a/2 < 2^n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa only [Nat.pow_succ] using fit)
    have E := ih (a/2) H
    simpa only [canonicalBits,encode,List.map_cons,List.cons_append] using
      congrArg (List.cons (low a)) E

/-- Literal mount matching the existing Euler controller's exact input,
from the modulus word rather than a prewritten shifted word. -/
theorem mounted_exponent (n q : Nat) (pm ep : List Bool) (fit : q<2^n) (odd : q%2=1) :
    execute tick (cost n) (start ⟨pm,canonicalBits n q⟩ ⟨ep,[]⟩) =
      (⟨.ready,⟨pm,canonicalBits n q⟩,⟨ep,(canonicalBits n (q/2)).reverse⟩,[.start],[]⟩,[]) := by
  cases n with
  | zero => simp at fit; omega
  | succ n =>
    have H : q/2 < 2^n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa only [Nat.pow_succ] using fit)
    have W : canonicalBits (n+1) q = true::canonicalBits n (q/2) := by
      simp [canonicalBits,encode,low,odd]
    have L : (canonicalBits n (q/2)).length = n := by simp [canonicalBits,encode_length]
    rw [W,pad_zero n (q/2) H,List.reverse_append]
    simpa only [L,List.reverse_singleton,List.singleton_append] using
      shifted_word (canonicalBits n (q/2)) pm ep

/-- The arithmetic frame without the modulus field, which is not
retained twice while the exponentizer actually moves that head. -/
structure Carried where
  roles : TapeRoles
  operands : ThreeTapes
  multiplier : WordHead
  left : List Cell
  here : List Cell
  base : WordHead
  sourceLeft : List Cell
  sourceRight : List Cell

def takeFrame (r : CycleFrame) (base : WordHead) (l h : List Cell) : Carried :=
  ⟨r.roles,r.tapes,r.multiplier,r.left,r.here,base,l,h⟩

def restoreFrame (c : Carried) (q : WordHead) : CycleFrame :=
  ⟨c.roles,c.operands,q,c.multiplier,c.left,c.here⟩

def resume (c : Carried) (w : Work) : EulerState :=
  .power (.scan (restoreFrame c w.modulus) c.base w.exponent)

inductive State where
  | old (s : Controller)
  | forming (w : Work) (c : Carried)
  | running (s : EulerState) (sourceLeft sourceRight : List Cell)

private def armed : Controller → Bool
  | .evaluation (.power (.scan _ _ e)) _ _ => e.rest.isEmpty
  | _ => false

/-- Intercept the exact previous initializer endpoint with a blank
exponent head, then run the exponentizer and the old Euler callback.
There is no encoding operation at either control switch. -/
def control : State → State × List Bool
  | .old s =>
    match s with
    | .evaluation (.power (.scan r base e)) l h =>
      if e.rest.isEmpty then (.forming (start r.modulus e) (takeFrame r base l h),[])
      else let z := EulerInit.control s; (.old z.1,z.2)
    | _ => let z := EulerInit.control s; (.old z.1,z.2)
  | .forming w c =>
    if w.m = .ready then (.running (resume c w) c.sourceLeft c.sourceRight,[]) else
      let z := tick w
      (.forming z.1 c,z.2)
  | .running e l r =>
    let z := eulerTick e
    (.running z.1 l r,z.2)

private theorem old_tick (s : Controller) (h : armed s = false) :
    control (.old s) = (.old (EulerInit.control s).1,(EulerInit.control s).2) := by
  cases s with
  | evaluation e l r =>
    cases e with
    | power p =>
      cases p <;> simp_all [armed,control,EulerInit.control]
    | _ => rfl
  | _ => rfl

private theorem prefix_lift (s : Controller) (n : Nat)
    (fresh : ∀ i<n, armed (execute EulerInit.control i s).1 = false) :
    execute control n (.old s) =
      let z := execute EulerInit.control n s
      (.old z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h : armed s = false := fresh 0 (Nat.zero_lt_succ n)
    have hn : ∀ i<n, armed (execute EulerInit.control i (EulerInit.control s).1).1 = false := by
      intro i hi
      have K := fresh (1+i) (by omega)
      rw [execute_add] at K
      exact K
    rw [execute.eq_2,execute.eq_2,old_tick s h]
    simp [ih _ hn]

private theorem old_eval (n : Nat) (s : EulerState) (l r : List Cell) :
    execute EulerInit.control n (.evaluation s l r) =
      let z := execute eulerTick n s
      (.evaluation z.1 l r,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [EulerInit.control,ih]

private def pastScan : EulerState → Bool
  | .power (.done _ _ _) => true
  | .power _ => false
  | _ => true

private theorem past_preserved (s : EulerState) (h : pastScan s = true) :
    pastScan (eulerTick s).1 = true := by
  cases s with
  | power p => cases p <;> simp_all [pastScan,eulerTick]
  | low frame base exp =>
    simp only [eulerTick]
    split <;> rfl
  | high ok frame base exp =>
    simp only [eulerTick]
    split <;> rfl
  | done => rfl

private theorem past_runs (n : Nat) (s : EulerState) (h : pastScan s = true) :
    pastScan (execute eulerTick n s).1 = true := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [execute.eq_2]
    exact ih _ (past_preserved s h)

private theorem past_unarmed (s : EulerState) (l r : List Cell) (h : pastScan s = true) :
    armed (.evaluation s l r) = false := by
  cases s with
  | power p => cases p <;> simp_all [pastScan,armed]
  | _ => rfl

/-- The OLD machine, if allowed one more tick at this endpoint, would
consume the blank and enter its final-check path, never returning to
an empty-exponent scan. This proves the interception is at the first
such endpoint of that actual old trace. -/
private theorem not_armed_after (s : Controller) (h : armed s = true) (n : Nat) :
    armed (execute EulerInit.control (n+1) s).1 = false := by
  cases s with
  | evaluation e l r =>
    cases e with
    | power p =>
      cases p with
      | scan frame base exp =>
        have he : exp.rest = [] := by
          exact (List.isEmpty_iff_length_eq_zero (l := exp.rest)).mp h |> List.length_eq_zero_iff.mp
        have K : EulerInit.control (.evaluation (.power (.scan frame base exp)) l r) =
            (.evaluation (.power (.done frame base exp)) l r,[]) := by
          simp [EulerInit.control,eulerTick,ResultReissue.powerTick,he]
        rw [execute.eq_2,K]
        change armed (execute EulerInit.control n (.evaluation (.power (.done frame base exp)) l r)).1 = false
        rw [old_eval]
        exact past_unarmed _ l r (past_runs n _ (by rfl))
      | _ => simp [armed] at h
    | _ => simp [armed] at h
  | _ => simp [armed] at h

private theorem prefix_segment {s z : Controller} {out : List Bool} {B : Nat}
    (H : ChargedSegment EulerInit.control s z out B) (ready : armed z = true) :
    ChargedSegment control (.old s) (.old z) out B := by
  obtain ⟨n,hn,E⟩ := H
  have fresh : ∀ i<n, armed (execute EulerInit.control i s).1 = false := by
    intro i hi
    cases t : armed (execute EulerInit.control i s).1
    · rfl
    · obtain ⟨d,D⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
      have T : n=i+(d+1) := by omega
      have J : armed (execute EulerInit.control n s).1 = true := by rw [E]; exact ready
      rw [T,execute_add] at J
      change armed (execute EulerInit.control (d+1) (execute EulerInit.control i s).1).1 = true at J
      rw [not_armed_after _ t] at J
      cases J
  have K := prefix_lift s n fresh
  rw [E] at K
  exact ⟨n,hn,K⟩

private theorem form_at (n : Nat) (w z : Work) (c : Carried)
    (H : execute tick n w = (z,[])) (ready : z.m = .ready) :
    ChargedSegment control (.forming w c) (.running (resume c z) c.sourceLeft c.sourceRight) [] (n+1) := by
  induction n generalizing w with
  | zero =>
    change (w,[]) = (z,[]) at H
    cases H
    exact ⟨1,Nat.le_refl _,by simp [execute,control,ready]⟩
  | succ n ih =>
    by_cases hw : w.m = .ready
    · have stay (k : Nat) : execute tick k w = (w,[]) := by
        induction k with
        | zero => rfl
        | succ k ikh => simp [execute,tick,hw,ikh]
      rw [stay] at H
      cases H
      exact ⟨1,by omega,by simp [execute,control,ready]⟩
    · cases h : tick w with
      | mk x o =>
        rw [execute.eq_2,h] at H
        change ((execute tick n x).1,o++(execute tick n x).2) = (z,[]) at H
        have hn : o=[] ∧ (execute tick n x).2 = [] := List.append_eq_nil_iff.mp
          (congrArg Prod.snd H)
        have hh : (execute tick n x).1 = z := congrArg (fun y : Work × List Bool => y.1) H
        have V : execute tick n x = (z,[]) := Prod.ext hh hn.2
        obtain ⟨k,hk,E⟩ := ih x V
        refine ⟨k+1,by omega,?_⟩
        have step : control (.forming w c) = (.forming x c,[]) := by simp [control,hw,h,hn.1]
        rw [execute.eq_2,step]
        simp [E]

private theorem running_lift (n : Nat) (s : EulerState) (l r : List Cell) :
    execute control n (.running s l r) =
      let z := execute eulerTick n s
      (.running z.1 l r,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [control,ih]

private theorem modulus_projection (n a x p : Nat) :
    (encode n a x p).map Digit.p = canonicalBits n p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

/-- Physical history at the Euler stop, not an extracted operand.
The selected accumulator is at its right fence; it is not asserted blank. -/
def OddPrefixFrame (n q D : Nat) (pm : List Bool) (r : CycleFrame) : Prop :=
  let y := q-D%q
  ∃ earlier : List Bool,
    r.multiplier = ⟨(canonicalBits n y).reverse ++
      (canonicalBits n (y^(q/4)%q)).reverse ++ earlier,[]⟩ ∧
    r.modulus = ⟨pm,(encode n 0 0 q).map Digit.p⟩ ∧
    (selectRoles r.roles r.tapes).t0.rest = []

private theorem finish_prepared
    (role : TapeRoles) (n q D : Nat) (right : List Cell) (pa py po pm seen bp ep : List Bool)
    (hq : q<2^n) (qbig : 2<q) (odd : q%2=1) (hNZ : D%q ≠ 0)
    (s : Controller) (B : Nat)
    (H : ChargedSegment EulerInit.control s
      (.evaluation (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen [])
        ⟨bp,canonicalBits n (q-D%q)⟩ ⟨ep,[]⟩)) [.start] right) [] B) :
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (r : CycleFrame) (out : List Bool),
      (q%4=3 → OddPrefixFrame n q D pm r ∧ ResultReissue.EulerSpareFrame n r) ∧
      ChargedSegment control (.old s)
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] right)
        (out++[ok]) (B+(1+(cost n+1))+(powerBudget n e+(n+2))) := by
  let e := (canonicalBits n (q/2)).reverse
  let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
  let frame := cycleFrameAt role n 1 0 q pa py po pm seen []
  let empty : WordHead := ⟨ep,[]⟩
  have P := prefix_segment H (by rfl)
  let c := takeFrame frame base [.start] right
  have W : ChargedSegment control (.old (.evaluation (.power (.scan frame base empty)) [.start] right))
      (.forming (start frame.modulus empty) c) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have qm : frame.modulus = ⟨pm,canonicalBits n q⟩ := by simp [frame,cycleFrameAt,modulus_projection]
  let z : Work := ⟨.ready,frame.modulus,⟨ep,e⟩,[.start],[]⟩
  have mounted : execute tick (cost n) (start frame.modulus empty) = (z,[]) := by
    simpa [qm,z,empty,e] using mounted_exponent n q pm ep hq odd
  have C := form_at (cost n) (start frame.modulus empty) z c mounted rfl
  have R : resume c z = .power (.scan frame base ⟨ep,e⟩) := by
    simp [resume,c,takeFrame,restoreFrame,z]
  rw [R] at C
  have C' : ChargedSegment control (.forming (start frame.modulus empty) c)
      (.running (.power (.scan frame base ⟨ep,e⟩)) [.start] right) [] (cost n+1) := C
  let ok := decide ((q-D%q)^((q-1)/2)%q=1)
  have powered : ∃ (r : CycleFrame) (out : List Bool),
      (q%4=3 → OddPrefixFrame n q D pm r ∧ ResultReissue.EulerSpareFrame n r) ∧
      ChargedSegment eulerTick (.power (.scan frame base ⟨ep,e⟩))
        (.done ok r base ⟨e.reverse++ep,[]⟩) (out++[ok]) (powerBudget n e+(n+2)) := by
    by_cases h4 : q%4=3
    · obtain ⟨r,out,earlier,M,Q,Z,F,S⟩ :=
        ResultReissue.mounted_euler_odd_prefix_with_spare role n q D pa py po pm seen bp ep
          hq qbig h4 hNZ
      exact ⟨r,out,fun _ => ⟨⟨earlier,M,Q,Z⟩,F⟩,S⟩
    · obtain ⟨r,out,S⟩ :=
        ResultReissue.mounted_euler role n q D pa py po pm seen bp ep hq qbig odd hNZ
      exact ⟨r,out,fun h => False.elim (h4 h),S⟩
  obtain ⟨r,out,hist,k,hk,E⟩ := powered
  have D' := running_lift k (.power (.scan frame base ⟨ep,e⟩)) [.start] right
  change execute eulerTick k (.power (.scan frame base ⟨ep,e⟩)) = _ at E
  rw [E] at D'
  have D : ChargedSegment control (.running (.power (.scan frame base ⟨ep,e⟩)) [.start] right)
      (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] right) (out++[ok])
      (powerBudget n e+(n+2)) := ⟨k,hk,D'⟩
  exact ⟨r,out,hist,by
    simpa only [e,base,ok,List.reverse_reverse,List.nil_append] using (P.join (W.join C')).join D⟩

/-- The same live Euler run, retaining the odd-exponent history when
q is 3 modulo 4. The refinement concerns its actual terminal frame;
it adds no input tape or move. -/
theorem live_euler_with_odd_prefix_and_spare (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool),
      (q%4=3 → OddPrefixFrame n q D pm r ∧ ResultReissue.EulerSpareFrame n r) ∧
      ChargedSegment control (.old (.reduction (ConductorRemainderTape.start n w D q tail) u))
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(cost n+1))+(powerBudget n e+(n+2))) := by
  obtain ⟨rows,H⟩ := EulerInit.prepared_euler role n w q D tail pa py po pm seen bp ep [] hq qbig hD hNZ
  obtain ⟨r,out,hist,E⟩ := finish_prepared role n q D (rows.map .raw++ .stop::tail)
    pa py po pm seen bp ep hq qbig odd hNZ _ _ H
  exact ⟨rows,r,out,hist,E⟩

/-- The original live prefix receipt, without the spare-head projection. -/
theorem live_euler_with_odd_prefix (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool),
      (q%4=3 → OddPrefixFrame n q D pm r) ∧
      ChargedSegment control (.old (.reduction (ConductorRemainderTape.start n w D q tail) u))
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(cost n+1))+(powerBudget n e+(n+2))) := by
  obtain ⟨rows,r,out,hist,E⟩ :=
    live_euler_with_odd_prefix_and_spare role n w q D tail pa py po pm seen bp ep hq qbig odd hD hNZ
  exact ⟨rows,r,out,fun h => (hist h).1,E⟩

/-- Full common-clock core: no shifted exponent word is supplied.
The previous initializer supplies the actual modulus head, and the
exponentizer physically turns it into the mounted q/2 exponent while
restoring the modulus. The result is the actual Euler bit. -/
theorem live_euler (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool),
      ChargedSegment control (.old (.reduction (ConductorRemainderTape.start n w D q tail) u))
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(cost n+1))+(powerBudget n e+(n+2))) := by
  obtain ⟨rows,r,out,_,E⟩ :=
    live_euler_with_odd_prefix role n w q D tail pa py po pm seen bp ep hq qbig odd hD hNZ
  exact ⟨rows,r,out,E⟩

/-- The full Euler arithmetic path starting with the already completed,
physically positioned discriminator. No second remainder input or
computation is used. The output retains the exact source position. -/
theorem live_saved_residue (role : TapeRoles) (n q D : Nat) (rows : List Digit) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (wl : rows.length=n) (mv : represented Digit.p rows=q) (rv : represented Digit.x rows=D%q)
    (hq : q<2^n) (qbig : 2<q) (odd : q%2=1) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (r : CycleFrame) (out : List Bool),
      ChargedSegment control (.old (.initialization (EulerInit.start rows tail bp pm pa py) u.inactive))
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) ((EulerInit.remountCost n+1)+
          (1+(cost n+1))+(powerBudget n e+(n+2))) := by
  have H := EulerInit.prepare_saved_residue role n q (D%q) rows tail pa py po pm seen bp ep
    wl mv rv hq qbig (Nat.pos_of_ne_zero hNZ) (Nat.mod_lt _ (by omega))
  obtain ⟨r,out,_,E⟩ := finish_prepared role n q D (rows.map .raw++ .stop::tail)
    pa py po pm seen bp ep hq qbig odd hNZ _ _ H
  exact ⟨r,out,E⟩

end PrimeFieldTapeLedger.ReducedAddTape.EulerExponent
