import PrimeFieldFactorization.ReducedAddTape
import PrimeFieldFactorization.ConductorFlagTape

namespace PrimeFieldTapeLedger.ConductorRemainderTape
open ReducedAddTape (Digit PairBit Cell bitN represented addColumn scanColumns chooseDiff selected)

/-- Needed extension of the existing reduced-addition arithmetic: the low
carry is the next high-to-low input bit, rather than always zero. -/
private theorem reduced_bit (xs : List Digit) (b : Bool)
    (hx : represented Digit.x xs < represented Digit.p xs)
    (hy : represented Digit.y xs < represented Digit.p xs) :
    let a := scanColumns xs b false
    represented id (a.cells.map (selected (chooseDiff a.carry a.borrow))) =
      (represented Digit.x xs + represented Digit.y xs + bitN b) % represented Digit.p xs := by
  let a := scanColumns xs b false
  let x := represented Digit.x xs
  let y := represented Digit.y xs
  let q := represented Digit.p xs
  let s := represented PairBit.sum a.cells
  let d := represented PairBit.diff a.cells
  let M := 2^xs.length
  have P : q < M := ReducedAddTape.represented_lt Digit.p xs
  have S : s < M := by
    have H := ReducedAddTape.represented_lt PairBit.sum a.cells
    rwa [ReducedAddTape.scanColumns_length xs b false] at H
  have D : d < M := by
    have H := ReducedAddTape.represented_lt PairBit.diff a.cells
    rwa [ReducedAddTape.scanColumns_length xs b false] at H
  have A : s + M * bitN a.carry = x+y+bitN b := ReducedAddTape.scanColumns_add _ _ _
  have B : d + q = s+M * bitN a.borrow := by
    simpa [a,d,q,s,M,bitN] using ReducedAddTape.scanColumns_sub xs b false
  change x < q at hx
  change y < q at hy
  have hb : bitN b ≤ 1 := by cases b <;> decide
  have wrap (hle : q ≤ x+y+bitN b) : (x+y+bitN b) % q = x+y+bitN b-q := by
    have E : x+y+bitN b = (x+y+bitN b-q)+q := by omega
    rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x+y+bitN b-q < q)]
    omega
  change represented id (a.cells.map (selected (chooseDiff a.carry a.borrow))) =
    (x+y+bitN b)%q
  rw [ReducedAddTape.represented_map]
  have F : bitN false = 0 := rfl
  have T : bitN true = 1 := rfl
  cases hc : a.carry <;> cases hb' : a.borrow <;>
    simp only [hc,hb',F,T,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at A B
  · change d = (x+y+bitN b)%q
    rw [wrap (by omega)]
    omega
  · change s = (x+y+bitN b)%q
    rw [Nat.mod_eq_of_lt (by omega : x+y+bitN b < q)]
    omega
  · omega
  · change d = (x+y+bitN b)%q
    rw [wrap (by omega)]
    omega

inductive Class where
  | zero | one | other
  deriving DecidableEq

def classify : Nat → Class
  | 0 => .zero
  | 1 => .one
  | _+2 => .other

def push : Bool → Class → Class
  | false,.zero => .zero
  | true,.zero => .one
  | _,_ => .other

private theorem push_correct (b : Bool) (a : Nat) :
    push b (classify a) = classify (bitN b + 2*a) := by
  cases b <;> cases a with
  | zero => rfl
  | succ a => cases a <;> rfl

theorem classify_one (a : Nat) : classify a = .one ↔ a = 1 := by
  cases a with
  | zero => decide
  | succ a => cases a <;> simp [classify]

theorem classify_zero (a : Nat) : classify a = .zero ↔ a = 0 := by
  cases a with
  | zero => decide
  | succ a => cases a <;> simp [classify]

inductive Mode where
  | ready (f : Class) | scan (carry borrow : Bool) | back (useDiff : Bool) (f : Class)
  | done (f : Class) | bad
  deriving DecidableEq

structure State where
  mode : Mode
  input : List Bool
  left : List Cell
  right : List Cell
  deriving DecidableEq

private def twice (d : Digit) : Digit := ⟨d.x,d.x,d.p⟩
private def replace (u : Bool) (d : PairBit) : Digit :=
  ⟨selected u d,selected u d,d.original.p⟩

private def moveL (s : State) (m : Mode) (r : List Cell) : State :=
  match s.left with
  | [] => {s with mode := .bad}
  | d::ds => ⟨m,s.input,ds,d::r⟩

/-- A fixed local two-head machine. Every incoming most-significant-first
bit triggers a rightward carry/borrow pass and a leftward exact writeback
on the same work tape. The modulus track and both sentinels survive. -/
def tick (s : State) : State × List Class :=
  match s.mode with
  | .ready f =>
    match s.input with
    | [] => ({s with mode := .done f},[f])
    | b::bs => ({s with mode := .scan b false,input := bs},[])
  | .scan c b =>
    match s.right with
    | .raw d :: ds =>
      let w := addColumn (twice d) c b
      (⟨.scan w.2.1 w.2.2,s.input,.done w.1::s.left,ds⟩,[])
    | .stop :: _ => (moveL s (.back (chooseDiff c b) .zero) s.right,[])
    | _ => ({s with mode := .bad},[])
  | .back u f =>
    match s.right with
    | .done d::ds => (moveL s (.back u (push (selected u d) f)) (.raw (replace u d)::ds),[])
    | .start::ds => (⟨.ready f,s.input,.start::s.left,ds⟩,[])
    | _ => ({s with mode := .bad},[])
  | .done _ | .bad => (s,[])

private theorem next {s z : State} (h : tick s = (z,[])) (n : Nat) :
    execute tick (n+1) s = execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

def ready (f : Class) (input : List Bool) (xs : List Digit) (tail : List Cell) : State :=
  ⟨.ready f,input,[.start],xs.map .raw ++ .stop::tail⟩

private def backAt (p : List PairBit) (u : Bool) (f : Class)
    (bs : List Bool) (tail : List Cell) : State :=
  match p with
  | [] => ⟨.back u f,bs,[],.start::tail⟩
  | d::ds => ⟨.back u f,bs,ds.map .done ++ [.start],.done d::tail⟩

private theorem scan_run (xs : List Digit) (c b : Bool) (l r : List Cell) (bs : List Bool) :
    let a := scanColumns (xs.map twice) c b
    execute tick xs.length ⟨.scan c b,bs,l,xs.map .raw ++ r⟩ =
      (⟨.scan a.carry a.borrow,bs,a.cells.reverse.map .done ++ l,r⟩,[]) := by
  induction xs generalizing c b l with
  | nil => rfl
  | cons d ds ih =>
    let w := addColumn (twice d) c b
    have H : tick ⟨.scan c b,bs,l,(d::ds).map .raw ++ r⟩ =
        (⟨.scan w.2.1 w.2.2,bs,.done w.1::l,ds.map .raw ++ r⟩,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [scanColumns,w,List.reverse_cons,List.append_assoc]

private theorem back_run (p : List PairBit) (u : Bool) (f : Class)
    (bs : List Bool) (tail : List Cell) :
    execute tick (p.length+1) (backAt p u f bs tail) =
      (⟨.ready (p.foldl (fun g d => push (selected u d) g) f),
        bs,[.start],(p.reverse.map (replace u)).map .raw ++ tail⟩,[]) := by
  induction p generalizing f tail with
  | nil => rfl
  | cons d ds ih =>
    have H : tick (backAt (d::ds) u f bs tail) =
        (backAt ds u (push (selected u d) f) bs (.raw (replace u d)::tail),[]) := by
      cases ds <;> rfl
    rw [List.length_cons,next H,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem classify_after_rewind (p : List PairBit) (u : Bool) :
    p.reverse.foldl (fun g d => push (selected u d) g) .zero =
      classify (represented id (p.map (selected u))) := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    simp [List.reverse_cons,List.foldl_append,ih,represented,push_correct]

private theorem step_run (xs : List Digit) (b : Bool) (bs : List Bool)
    (f : Class) (tail : List Cell) :
    let a := scanColumns (xs.map twice) b false
    let u := chooseDiff a.carry a.borrow
    let ys := a.cells.map (replace u)
    let g := classify (represented Digit.x ys)
    execute tick (2*xs.length+3) (ready f (b::bs) xs tail) =
      (ready g bs ys tail,[]) := by
  let a := scanColumns (xs.map twice) b false
  let u := chooseDiff a.carry a.borrow
  let ys := a.cells.map (replace u)
  have Hat : tick (ready f (b::bs) xs tail) =
      (⟨.scan b false,bs,[.start],xs.map .raw ++ .stop::tail⟩,[]) := rfl
  have HS := scan_run xs b false [.start] (.stop::tail) bs
  have HT : tick ⟨.scan a.carry a.borrow,bs,a.cells.reverse.map .done ++ [.start],.stop::tail⟩ =
      (backAt a.cells.reverse u .zero bs (.stop::tail),[]) := by cases a.cells.reverse <;> rfl
  have hn : a.cells.reverse.length = xs.length := by
    simp [a,ReducedAddTape.scanColumns_length]
  have h : 2*xs.length+3 = (xs.length+((a.cells.reverse.length+1)+1))+1 := by omega
  rw [h,next Hat,execute_add,HS]
  change ((execute tick ((a.cells.reverse.length+1)+1)
      ⟨.scan a.carry a.borrow,bs,a.cells.reverse.map .done ++ [.start],.stop::tail⟩).1,
    (execute tick ((a.cells.reverse.length+1)+1)
      ⟨.scan a.carry a.borrow,bs,a.cells.reverse.map .done ++ [.start],.stop::tail⟩).2) = _
  rw [next HT,back_run,classify_after_rewind,List.reverse_reverse]
  change (⟨.ready (classify (represented id (a.cells.map (selected u)))),bs,[.start],
    ys.map .raw ++ .stop::tail⟩,[]) = (ready (classify (represented Digit.x ys)) bs ys tail,[])
  have HE : represented Digit.x ys = represented id (a.cells.map (selected u)) := by
    simp [ys,ReducedAddTape.represented_map,replace]
  rw [HE]
  rfl

private theorem scan_original (xs : List Digit) (c b : Bool) :
    (scanColumns xs c b).cells.map PairBit.original = xs := by
  induction xs generalizing c b with
  | nil => rfl
  | cons d ds ih =>
    change d :: (scanColumns ds (addColumn d c b).2.1 (addColumn d c b).2.2).cells.map PairBit.original = _
    rw [ih]

private theorem rewrite_preserves (xs : List Digit) (b : Bool)
    (h : represented Digit.x xs < represented Digit.p xs) :
    let a := scanColumns (xs.map twice) b false
    let ys := a.cells.map (replace (chooseDiff a.carry a.borrow))
    ys.length = xs.length ∧ represented Digit.p ys = represented Digit.p xs ∧
    represented Digit.x ys = (2*represented Digit.x xs+bitN b) % represented Digit.p xs := by
  let a := scanColumns (xs.map twice) b false
  let u := chooseDiff a.carry a.borrow
  let ys := a.cells.map (replace u)
  have sameX : represented Digit.x (xs.map twice) = represented Digit.x xs := by
    rw [ReducedAddTape.represented_map]; rfl
  have sameY : represented Digit.y (xs.map twice) = represented Digit.x xs := by
    rw [ReducedAddTape.represented_map]; rfl
  have sameP : represented Digit.p (xs.map twice) = represented Digit.p xs := by
    rw [ReducedAddTape.represented_map]; rfl
  have L : ys.length = xs.length := by simp [ys,a,ReducedAddTape.scanColumns_length]
  have P : represented Digit.p ys = represented Digit.p xs := by
    have H := congrArg (represented Digit.p) (scan_original (xs.map twice) b false)
    rw [sameP] at H
    simpa [ys,a,u,replace,ReducedAddTape.represented_map] using H
  have V := reduced_bit (xs.map twice) b (by simpa only [sameX,sameP] using h)
    (by simpa only [sameY,sameP] using h)
  simp only [sameX,sameY,sameP] at V
  exact ⟨L,P,by
    change represented Digit.x (a.cells.map (replace u)) = _
    simp only [ReducedAddTape.represented_map,replace]
    rw [show 2*represented Digit.x xs = represented Digit.x xs+represented Digit.x xs by omega]
    simpa only [ReducedAddTape.represented_map,id_eq] using V⟩

def horner : List Bool → Nat → Nat
  | [],a => a
  | b::bs,a => horner bs (2*a+bitN b)

def hornerMod (m : Nat) : List Bool → Nat → Nat
  | [],a => a
  | b::bs,a => hornerMod m bs ((2*a+bitN b)%m)

private theorem next_mod (m a : Nat) (b : Bool) :
    (2*(a%m)+bitN b)%m = (2*a+bitN b)%m := by
  rw [← Nat.mod_add_mod (2*(a%m)) m (bitN b),Nat.mul_mod_mod,Nat.mod_add_mod]

private theorem horner_mod (m : Nat) (bs : List Bool) (a : Nat) :
    hornerMod m bs (a%m) = (horner bs a)%m := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [hornerMod,horner,next_mod,ih]

private theorem horner_append (bs cs : List Bool) (a : Nat) :
    horner (bs++cs) a = horner cs (horner bs a) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih _

private theorem horner_reverse (bs : List Bool) (a : Nat) :
    horner bs.reverse a = 2^bs.length*a + represented id bs := by
  induction bs with
  | nil => simp [horner,represented]
  | cons b bs ih =>
    simp only [List.reverse_cons,horner_append,ih,horner,represented,id_eq,
      List.length_cons,Nat.pow_succ]
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^bs.length)]
    omega

private theorem rounds (bs : List Bool) (xs : List Digit) (tail : List Cell)
    (hx : represented Digit.x xs < represented Digit.p xs) :
    ∃ ys : List Digit, ys.length = xs.length ∧ represented Digit.p ys = represented Digit.p xs ∧
      represented Digit.x ys = hornerMod (represented Digit.p xs) bs (represented Digit.x xs) ∧
      execute tick (bs.length*(2*xs.length+3))
        (ready (classify (represented Digit.x xs)) bs xs tail) =
        (ready (classify (represented Digit.x ys)) [] ys tail,[]) := by
  induction bs generalizing xs with
  | nil => exact ⟨xs,rfl,rfl,rfl,by simp [execute]⟩
  | cons b bs ih =>
    let a := scanColumns (xs.map twice) b false
    let ys := a.cells.map (replace (chooseDiff a.carry a.borrow))
    have R : ys.length = xs.length ∧ represented Digit.p ys = represented Digit.p xs ∧
        represented Digit.x ys = (2*represented Digit.x xs+bitN b)%represented Digit.p xs :=
      rewrite_preserves xs b hx
    obtain ⟨hl,hm,hv⟩ := R
    have hlt : represented Digit.x ys < represented Digit.p ys := by
      rw [hm,hv]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨zs,iz,im,iv,i⟩ := ih ys hlt
    refine ⟨zs,iz.trans hl,im.trans hm,?_,?_⟩
    · simpa only [hm,hv,hornerMod] using iv
    · have htime : (b::bs).length*(2*xs.length+3) =
          (2*xs.length+3) + bs.length*(2*ys.length+3) := by
        rw [hl,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [htime,execute_add,step_run]
      exact i

private def word (n x : Nat) : List Bool :=
  (ReducedAddTape.encode n x 0 0).map Digit.x

private theorem word_value (n x : Nat) (hx : x < 2^n) :
    represented id (word n x) = x := by
  have h : 0 < 2^n := Nat.two_pow_pos _
  simpa only [word,ReducedAddTape.represented_map,id_eq] using
    (ReducedAddTape.encode_read n x 0 0 hx h h).1

def start (n w x m : Nat) (tail : List Cell) : State :=
  ready .zero (word w x).reverse (ReducedAddTape.encode n 0 0 m) tail

def cost (n w : Nat) := w*(2*n+3)+1

/-- Literal binary modular reduction, from already represented input and
modulus and a zero residue track. Output is the residue's zero/one/other
class, and the full exact residue remains on the original work tape. -/
theorem compute (n w x m : Nat) (tail : List Cell)
    (hx : x < 2^w) (hm : m < 2^n) (mp : 0 < m) :
    ∃ ys : List Digit, ys.length = n ∧ represented Digit.p ys = m ∧
      represented Digit.x ys = x%m ∧
      execute tick (cost n w) (start n w x m tail) =
        ({ready (classify (x%m)) [] ys tail with mode := .done (classify (x%m))},[classify (x%m)]) := by
  let bs := (word w x).reverse
  let xs := ReducedAddTape.encode n 0 0 m
  have hw : bs.length = w := by simp [bs,word,ReducedAddTape.encode_length]
  have hn : xs.length = n := ReducedAddTape.encode_length _ _ _ _
  have hpow : 0 < 2^n := Nat.two_pow_pos _
  obtain ⟨hz,_,hmod⟩ := ReducedAddTape.encode_read n 0 0 m hpow hpow hm
  have hlo : represented Digit.x xs < represented Digit.p xs := by
    change represented Digit.x (ReducedAddTape.encode n 0 0 m) <
      represented Digit.p (ReducedAddTape.encode n 0 0 m)
    omega
  obtain ⟨ys,hy,hyP,hyX,E⟩ := rounds bs xs tail hlo
  change represented Digit.p xs = m at hmod
  change represented Digit.x xs = 0 at hz
  have hrep : represented Digit.x ys = x%m := by
    rw [hyX,hmod,hz,← Nat.zero_mod m,horner_mod]
    change horner (word w x).reverse 0 % m = x%m
    rw [horner_reverse]
    simp [word_value w x hx]
  have EE : execute tick (w*(2*n+3)) (start n w x m tail) =
      (ready (classify (x%m)) [] ys tail,[]) := by
    rw [hw,hn,hz,hrep] at E
    exact E
  refine ⟨ys,hy.trans hn,hyP.trans hmod,hrep,?_⟩
  rw [cost,execute_add,EE]
  rfl

open PrimeFieldFactorization.ConductorScan (Data arithmeticGate)
open ConductorFlagTape (observe Record)

/-- A physically computed negative congruence is a genuine early exit of
the public short-circuit caller. No prime, split or symbol callback is
needed for this branch. Other (potentially earlier) gate predicates are
not implemented by this primitive. -/
theorem observe_reject_of_emitted_nonone (d : Data) (n w ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool) (tail : List Cell)
    (hx : ell < 2^w) (hm : d.r < 2^n) (mp : 0 < d.r)
    (hout : (execute tick (cost n w) (start n w ell d.r tail)).2 ≠ [.one]) :
    observe d pb sb ob ell = ⟨false,false,false,false⟩ := by
  obtain ⟨ys,_,_,_,E⟩ := compute n w ell d.r tail hx hm mp
  rw [E] at hout
  have hr : ell%d.r ≠ 1 := fun h => hout (by simp [h,classify])
  have hg : ¬arithmeticGate d ell := fun g => hr g.2.2.2.2.2.1
  simp [observe,hg]

/-- If the other gate tests have succeeded, the same actual output is
exactly the remaining gate bit of the existing executable observe call. -/
theorem observe_gate_of_emitted_one (d : Data) (n w ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool) (tail : List Cell)
    (hx : ell < 2^w) (hm : d.r < 2^n) (mp : 0 < d.r)
    (other : 2 ≤ ell ∧ ell ≠ d.r ∧ ell ≠ d.p ∧ d.D % ell ≠ 0 ∧
      ell ∉ d.avoid ∧ ell % (d.r*d.r) ≠ 1) :
    (observe d pb sb ob ell).gate =
      decide ((execute tick (cost n w) (start n w ell d.r tail)).2 = [.one]) := by
  obtain ⟨ys,_,_,_,E⟩ := compute n w ell d.r tail hx hm mp
  rw [E]
  have hgate : arithmeticGate d ell ↔ ell % d.r = 1 := by
    rcases other with ⟨a,b,c,e,f,g⟩
    simp [arithmeticGate,a,b,c,e,f,g]
  by_cases h : ell % d.r = 1
  · have hg := hgate.mpr h
    cases hp : pb ell <;> cases hs : sb ell <;> simp [observe,hg,h,classify,hp,hs]
  · have hg : ¬arithmeticGate d ell := fun g => h (hgate.mp g)
    simp [observe,hg,classify_one,h]

end PrimeFieldTapeLedger.ConductorRemainderTape
