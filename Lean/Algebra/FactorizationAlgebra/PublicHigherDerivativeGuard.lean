import FactorizationAlgebra.PublicHigherNormalizeRows
import FactorizationAlgebra.SquarefreeStride

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeGuard

open PublicHigherNormalizeRows (Row Fixed)
open PrimeFieldFactorization
open PublicFactorOutputCodec (readCanonicalBits)

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length=n := canonicalBits_length n a
open PublicPackedRangeGate (seenScan seenScan_correct)

inductive Phase where
  | boot | next | forward (borrow different nonzero decNZ : Bool)
  | back (reload : Bool) | drain | erase | rewind | done | bad

structure Scanner where
  phase : Phase
  hit : Bool
  packed : PackedHead
  modulus : WordHead
  counter : WordHead

/-- The reflected index is p - (i mod p), in the mounted width of p.
Boot copies p, each record decrements, and a zero result is replaced by p
on the very same rewind. A nonzero coefficient at a nonzero index
residue latches the presence of a nonzero formal derivative coefficient.
Only the three currently scanned cells and finite latches are used. -/
def scanTick (s : Scanner) : Scanner × List Bool :=
  match s.phase with
  | .boot =>
    match s.modulus.rest,s.counter.rest with
    | b::bs,[] =>
      ({s with modulus := s.modulus.advance b bs, counter := s.counter.advance b []},[])
    | [],[] => ({s with phase := .back false},[])
    | _,_ => ({s with phase := .bad},[])
  | .next =>
    match s.packed.rest with
    | [] => ({s with phase := .drain},[])
    | .data _::_ => ({s with phase := .forward true false false false},[])
    | .sep::_ => ({s with phase := .bad},[])
  | .forward b d v z =>
    match s.packed.rest,s.modulus.rest,s.counter.rest with
    | .data a::as,y::ys,x::xs =>
      let k := Bool.xor x b
      (⟨.forward (!x && b) (d || Bool.xor x y) (v || a) (z || k),s.hit,
        ⟨.data a::s.packed.past,as⟩,s.modulus.advance y ys,s.counter.advance k xs⟩,[])
    | .sep::tail,[],[] =>
      if b then ({s with phase := .bad},[])
      else (⟨.back (!z),s.hit || (d && v),⟨.sep::s.packed.past,tail⟩,s.modulus,s.counter⟩,[])
    | _,_,_ => ({s with phase := .bad},[])
  | .back reload =>
    match s.modulus.past,s.counter.past with
    | [],_ => ({s with phase := .next},[])
    | y::ys,x::xs =>
      ({s with modulus := ⟨ys,y::s.modulus.rest⟩,
               counter := ⟨xs,(if reload then y else x)::s.counter.rest⟩},[])
    | _::_,[] => ({s with phase := .bad},[])
  | .drain =>
    match s.modulus.rest,s.counter.rest with
    | y::ys,x::xs => ({s with modulus := s.modulus.advance y ys,counter := s.counter.advance x xs},[])
    | [],[] => ({s with phase := .erase},[])
    | _,_ => ({s with phase := .bad},[])
  | .erase =>
    match s.modulus.past,s.counter.past,s.counter.rest with
    | [],_,[] => ({s with phase := .rewind},[])
    | y::ys,_::xs,[] => ({s with modulus := ⟨ys,y::s.modulus.rest⟩,counter := ⟨xs,[]⟩},[])
    | _,_,_ => ({s with phase := .bad},[])
  | .rewind =>
    match s.packed.past with
    | [] => ({s with phase := .done},[])
    | c::cs => ({s with packed := ⟨cs,c::s.packed.rest⟩},[])
  | .done | .bad => (s,[])

/-- A mismatched actual width cannot produce a ready derivative flag. -/
theorem widthMismatch (hit b d v z : Bool) (l r : List PackedCell)
    (mp ms cp cr : List Bool) (x y : Bool) :
    (scanTick ⟨.forward b d v z,hit,⟨l,.sep::r⟩,⟨mp,y::ms⟩,⟨cp,x::cr⟩⟩).1.phase = .bad := rfl

def decWord : List Bool → Bool → List Bool
  | [],_ => []
  | x::xs,b => Bool.xor x b :: decWord xs (!x && b)

def decBorrow : List Bool → Bool → Bool
  | [],b => b
  | x::xs,b => decBorrow xs (!x && b)

theorem decLength (xs : List Bool) (b : Bool) : (decWord xs b).length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [decWord,ih]

theorem decValue (xs : List Bool) (b : Bool) :
    represented id (decWord xs b) + bitN b =
      represented id xs + 2^xs.length * bitN (decBorrow xs b) := by
  induction xs generalizing b with
  | nil => simp [decWord,decBorrow,represented]
  | cons x xs ih =>
    have H := ih (!x && b)
    have h := show bitN (Bool.xor x b) + bitN b = bitN x + 2 * bitN (!x && b) by
      cases x <;> cases b <;> decide
    simp only [decWord,decBorrow,represented,id_eq,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

def differentScan : List Bool → List Bool → Bool → Bool
  | x::xs,y::ys,d => differentScan xs ys (d || Bool.xor x y)
  | _,_,d => d

private theorem different_correct (xs ys : List Bool) (he : xs.length = ys.length) (d : Bool) :
    differentScan xs ys d = false ↔ d = false ∧ xs = ys := by
  induction xs generalizing ys d with
  | nil =>
    cases ys with
    | nil => simp [differentScan]
    | cons => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      rw [differentScan,ih ys (Nat.succ.inj he)]
      cases x <;> cases y <;> cases d <;> simp

theorem increment_counter {n p i : Nat} (hp : 0 < p) (hfit : p < 2^n) :
    let k := p - i%p
    let xs := canonicalBits n k
    let ds := decWord xs true
    let wrap := !(seenScan ds false)
    decBorrow xs true = false ∧
    differentScan xs (canonicalBits n p) false = decide (i%p ≠ 0) ∧
    (if wrap then canonicalBits n p else ds) = canonicalBits n (p - (i+1)%p) := by
  let k := p - i%p
  let xs := canonicalBits n k
  let ds := decWord xs true
  have hr := Nat.mod_lt i hp
  have hk : 0 < k ∧ k ≤ p := by dsimp [k]; omega
  have hxs : represented id xs = k := readCanonicalBits n k (by omega)
  have hl : xs.length=n := canonical_len n k
  have hd : ds.length=n := by change (decWord xs true).length=n; rw [decLength,hl]
  have hv := decValue xs true
  change represented id ds + 1 = represented id xs + 2^xs.length * bitN (decBorrow xs true) at hv
  rw [hxs,hl] at hv
  have HD := represented_lt id ds
  rw [hd] at HD
  have hb : decBorrow xs true = false := by
    cases H : decBorrow xs true with
    | false => rfl
    | true => simp [H,bitN] at hv; omega
  have hdv : represented id ds = k-1 := by simp [hb,bitN] at hv; omega
  have dp : represented id (canonicalBits n p) = p := readCanonicalBits n p hfit
  have hdif : differentScan xs (canonicalBits n p) false = decide (i%p ≠ 0) := by
    have H := different_correct xs (canonicalBits n p) (by rw [hl,canonical_len]) false
    by_cases v : i%p=0
    · have hsame : xs = canonicalBits n p := by dsimp [xs,k]; rw [v,Nat.sub_zero]
      rw [show differentScan xs (canonicalBits n p) false = false from H.mpr ⟨rfl,hsame⟩]
      simp [v]
    · have hdne : differentScan xs (canonicalBits n p) false ≠ false := by
        intro hf
        have hsame := (H.mp hf).2
        rw [← hsame,hxs] at dp
        dsimp [k] at dp
        omega
      have htrue : differentScan xs (canonicalBits n p) false = true := by
        cases hh : differentScan xs (canonicalBits n p) false <;> simp_all
      simp [v,htrue]
  change decBorrow xs true = false ∧
    differentScan xs (canonicalBits n p) false = decide (i%p ≠ 0) ∧
    (if !(seenScan ds false) then canonicalBits n p else ds) = canonicalBits n (p-(i+1)%p)
  refine ⟨hb,hdif,?_⟩
  have nxt : (i+1)%p = (i%p+1)%p := by
    have a := Nat.add_mod i 1 p
    have b := Nat.add_mod (i%p) 1 p
    rw [Nat.mod_mod] at b
    exact a.trans b.symm
  by_cases he : i%p+1=p
  · have HZ : seenScan ds false = false := (seenScan_correct ds false).2 ⟨rfl,by rw [hdv]; dsimp [k]; omega⟩
    simp [HZ,nxt,he]
  · have hlt : i%p+1<p := by omega
    have HZ : seenScan ds false = true := by
      cases hZ : seenScan ds false with
      | true => rfl
      | false =>
        have Z := ((seenScan_correct ds false).1 hZ).2
        rw [hdv] at Z
        dsimp [k] at Z
        omega
    simp only [HZ,Bool.not_true,Bool.false_eq_true,ite_false,nxt,Nat.mod_eq_of_lt hlt]
    apply sameBits
    · rw [hd,canonical_len]
    · rw [hdv,readCanonicalBits _ _ (by omega)]
      dsimp [k]
      omega

private theorem scanWord (as ps cs : List Bool) (hp : as.length=ps.length)
    (hc : as.length=cs.length) (hit b d v z : Bool) (l tail : List PackedCell) (mp cp : List Bool) :
    execute scanTick as.length ⟨.forward b d v z,hit,⟨l,packet as++tail⟩,⟨mp,ps⟩,⟨cp,cs⟩⟩ =
      (⟨.forward (decBorrow cs b) (differentScan cs ps d) (seenScan as v)
          (seenScan (decWord cs b) z),hit,⟨(as.map PackedCell.data).reverse++l,.sep::tail⟩,
          ⟨ps.reverse++mp,[]⟩,⟨(decWord cs b).reverse++cp,[]⟩⟩,[]) := by
  induction as generalizing ps cs b d v z l mp cp with
  | nil =>
    cases ps <;> cases cs <;> simp_all [execute,decBorrow,differentScan,decWord,seenScan,packet]
  | cons a as ih =>
    cases ps with
    | nil => simp at hp
    | cons y ps =>
      cases cs with
      | nil => simp at hc
      | cons x cs =>
        rw [List.length_cons,execute.eq_2]
        have w := ih ps cs (Nat.succ.inj hp) (Nat.succ.inj hc)
          (!x && b) (d || Bool.xor x y) (v || a) (z || Bool.xor x b)
          (.data a::l) (y::mp) (Bool.xor x b::cp)
        simp only [packet,List.append_assoc,List.cons_append,List.nil_append] at w
        simp [packet,scanTick,WordHead.advance,w,decWord,decBorrow,differentScan,seenScan,
          List.reverse_cons,List.append_assoc]

private theorem rewindWords (ps cs : List Bool) (he : ps.length=cs.length)
    (reload hit : Bool) (packed : PackedHead) (cp mr cr : List Bool) :
    execute scanTick (ps.length+1) ⟨.back reload,hit,packed,⟨ps,mr⟩,⟨cs++cp,cr⟩⟩ =
      (⟨.next,hit,packed,⟨[],ps.reverse++mr⟩,⟨cp,(if reload then ps else cs).reverse++cr⟩⟩,[]) := by
  induction ps generalizing cs mr cr with
  | nil =>
    cases cs with
    | nil => cases reload <;> rfl
    | cons => simp at he
  | cons y ps ih =>
    cases cs with
    | nil => simp at he
    | cons x cs =>
      rw [List.length_cons,execute.eq_2]
      simp only [scanTick,List.cons_append,List.nil_append,ih cs (Nat.succ.inj he)]
      cases reload <;> simp [List.reverse_cons,List.append_assoc]

private theorem makeCounter (ps seen hist : List Bool) (pk : PackedHead) :
    execute scanTick (ps.length+1) ⟨.boot,false,pk,⟨seen,ps⟩,⟨hist,[]⟩⟩ =
      (⟨.back false,false,pk,⟨ps.reverse++seen,[]⟩,⟨ps.reverse++hist,[]⟩⟩,[]) := by
  induction ps generalizing seen hist with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp [scanTick,WordHead.advance,ih,List.reverse_cons,List.append_assoc]

theorem bootCounter (ps hist : List Bool) (pk : PackedHead) :
    execute scanTick (2*ps.length+2) ⟨.boot,false,pk,⟨[],ps⟩,⟨hist,[]⟩⟩ =
      (⟨.next,false,pk,⟨[],ps⟩,⟨hist,ps⟩⟩,[]) := by
  rw [show 2*ps.length+2=(ps.length+1)+(ps.reverse.length+1) by simp; omega,
    execute_add,makeCounter]
  simpa using rewindWords ps.reverse ps.reverse rfl false false pk hist [] []

private theorem drainCounter (ps cs seen hist : List Bool) (he : ps.length=cs.length)
    (hit : Bool) (pk : PackedHead) :
    execute scanTick (ps.length+1) ⟨.drain,hit,pk,⟨seen,ps⟩,⟨hist,cs⟩⟩ =
      (⟨.erase,hit,pk,⟨ps.reverse++seen,[]⟩,⟨cs.reverse++hist,[]⟩⟩,[]) := by
  induction ps generalizing cs seen hist with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => simp at he
  | cons y ps ih =>
    cases cs with
    | nil => simp at he
    | cons x cs =>
      rw [List.length_cons,execute.eq_2]
      simp [scanTick,WordHead.advance,ih cs _ _ (Nat.succ.inj he),List.reverse_cons,List.append_assoc]

private theorem eraseCounter (ps cs mr hist : List Bool) (he : ps.length=cs.length)
    (hit : Bool) (pk : PackedHead) :
    execute scanTick (ps.length+1) ⟨.erase,hit,pk,⟨ps,mr⟩,⟨cs++hist,[]⟩⟩ =
      (⟨.rewind,hit,pk,⟨[],ps.reverse++mr⟩,⟨hist,[]⟩⟩,[]) := by
  induction ps generalizing cs mr with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => simp at he
  | cons y ps ih =>
    cases cs with
    | nil => simp at he
    | cons x cs =>
      rw [List.length_cons,execute.eq_2]
      simp only [scanTick,List.cons_append,List.nil_append,ih cs _ (Nat.succ.inj he)]
      simp [List.reverse_cons,List.append_assoc]

private theorem rewindPacked (l r : List PackedCell) (hit : Bool) (p c : WordHead) :
    execute scanTick (l.length+1) ⟨.rewind,hit,⟨l,r⟩,p,c⟩ = (⟨.done,hit,⟨[],l.reverse++r⟩,p,c⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [scanTick,ih,List.reverse_cons,List.append_assoc]

theorem cleanCounter (ps cs hist : List Bool) (h : ps.length=cs.length)
    (l : List PackedCell) (hit : Bool) :
    execute scanTick (2*ps.length+4+l.length)
      ⟨.next,hit,⟨l,[]⟩,⟨[],ps⟩,⟨hist,cs⟩⟩ =
        (⟨.done,hit,⟨[],l.reverse⟩,⟨[],ps⟩,⟨hist,[]⟩⟩,[]) := by
  rw [show 2*ps.length+4+l.length=1+((ps.length+1)+((ps.reverse.length+1)+(l.length+1))) by simp; omega,
    execute_add]
  simp only [execute.eq_2,execute.eq_1,scanTick,List.nil_append]
  rw [execute_add,drainCounter ps cs [] hist h]
  simp only [List.append_nil,List.nil_append]
  rw [execute_add,eraseCounter ps.reverse cs.reverse [] hist (by simpa using h)]
  simp [rewindPacked]

private theorem seenCanonical {n a : Nat} (h : a<2^n) :
    seenScan (canonicalBits n a) false = decide (a ≠ 0) := by
  have H := seenScan_correct (canonicalBits n a) false
  rw [readCanonicalBits _ _ h] at H
  by_cases Z : a=0
  · have F := H.mpr ⟨rfl,Z⟩
    rw [F]; simp [Z]
  · have F : seenScan (canonicalBits n a) false ≠ false := fun hf => Z (H.mp hf).2
    have T : seenScan (canonicalBits n a) false = true := by
      cases hT : seenScan (canonicalBits n a) false <;> simp_all
    simp [T,Z]

private theorem thenExact {S : Type} {step : S → S × List Bool}
    {s m z : S} {a b : Nat} (H : execute step a s=(m,[]))
    (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem nextWord (as : List Bool) (h : as ≠ []) (l tail : List PackedCell)
    (p c : WordHead) (hit : Bool) :
    scanTick ⟨.next,hit,⟨l,packet as++tail⟩,p,c⟩ =
      (⟨.forward true false false false,hit,⟨l,packet as++tail⟩,p,c⟩,[]) := by
  cases as
  · contradiction
  · rfl

def rowCost (n : Nat) := 2*n+3

/-- One complete finite-control pass both tests the actual coefficient
and advances the same occupied reflected index; it stops at the first
cell of the following packet, without reading that packet. -/
theorem onePacket {n p i a : Nat} (hp : 0 < p) (hfit : p<2^n) (ha : a<p)
    (l tail : List PackedCell) (hist : List Bool) (hit : Bool) :
    execute scanTick (rowCost n)
      ⟨.next,hit,⟨l,packet (canonicalBits n a)++tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-i%p)⟩⟩ =
      (⟨.next,hit || (decide (i%p ≠ 0) && decide (a ≠ 0)),
        ⟨(packet (canonicalBits n a)).reverse++l,tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-(i+1)%p)⟩⟩,[]) := by
  let ps := canonicalBits n p
  let cs := canonicalBits n (p-i%p)
  let as := canonicalBits n a
  let ds := decWord cs true
  let reload := !(seenScan ds false)
  let hit' := hit || (decide (i%p ≠ 0) && decide (a ≠ 0))
  have pL : ps.length=n := canonical_len n p
  have cL : cs.length=n := canonical_len n _
  have aL : as.length=n := canonical_len n a
  have dL : ds.length=n := by change (decWord cs true).length=n; rw [decLength,cL]
  have np : 0<n := by
    by_contra! h
    have e : n=0 := by omega
    rw [e] at hfit
    simp at hfit
    omega
  obtain ⟨B,D,C⟩ := increment_counter (n := n) (i := i) hp hfit
  change decBorrow cs true = false at B
  change differentScan cs ps false = decide (i%p ≠ 0) at D
  change (if reload then ps else ds) = canonicalBits n (p-(i+1)%p) at C
  have V : seenScan as false = decide (a ≠ 0) := seenCanonical (Nat.lt_trans ha hfit)
  have sw := nextWord as (by intro h; rw [h] at aL; simp at aL; omega)
    l tail ⟨[],ps⟩ ⟨hist,cs⟩ hit
  have W := scanWord as ps cs (aL.trans pL.symm) (aL.trans cL.symm)
    hit true false false false l tail [] hist
  rw [aL,B,D,V,List.append_nil] at W
  let pk : PackedHead := ⟨(packet as).reverse++l,tail⟩
  have sep : scanTick
      ⟨.forward false (decide (i%p ≠ 0)) (decide (a ≠ 0)) (seenScan ds false),hit,
        ⟨(as.map PackedCell.data).reverse++l,.sep::tail⟩,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩ =
      (⟨.back reload,hit',pk,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩,[]) := by
    simp [scanTick,reload,hit',pk,packet,List.reverse_append]
  have R := rewindWords ps.reverse ds.reverse (by simp [pL,dL]) reload hit' pk hist [] []
  rw [List.length_reverse,pL] at R
  have RR : execute scanTick (n+1)
      ⟨.back reload,hit',pk,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩ =
      (⟨.next,hit',pk,⟨[],ps⟩,⟨hist,canonicalBits n (p-(i+1)%p)⟩⟩,[]) := by
    cases H : reload <;> simp [H] at C R ⊢ <;> rw [← C] <;> exact R
  have single {s t : Scanner} (H : scanTick s=(t,[])) :
      execute scanTick 1 s=(t,[]) := by simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have step1 := single sw
  have step3 := single sep
  rw [show rowCost n=(1+n)+(1+(n+1)) by unfold rowCost; omega]
  exact thenExact (thenExact step1 W) (thenExact step3 RR)

/-- Proof-only reference latching over the low-first coefficient values. -/
def derivativeSeen (p : Nat) : Nat → List Nat → Bool
  | _,[] => false
  | i,a::as => (decide (i%p ≠ 0) && decide (a ≠ 0)) || derivativeSeen p (i+1) as

theorem stream (n p : Nat) (hp : 0 < p) (hfit : p<2^n) (xs : List Nat)
    (ha : ∀ a ∈ xs, a<p) (i : Nat) (l tail : List PackedCell) (hist : List Bool) (hit : Bool) :
    execute scanTick (xs.length*rowCost n)
      ⟨.next,hit,⟨l,PublicHigherNormalizeRows.packets n xs++tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-i%p)⟩⟩ =
      (⟨.next,hit || derivativeSeen p i xs,⟨(PublicHigherNormalizeRows.packets n xs).reverse++l,tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-(i+xs.length)%p)⟩⟩,[]) := by
  induction xs generalizing i l hit with
  | nil => simp [derivativeSeen,PublicHigherNormalizeRows.packets,execute]
  | cons a xs ih =>
    have W := onePacket hp hfit (ha a (by simp)) l
      (PublicHigherNormalizeRows.packets n xs++tail) hist hit (i := i)
    have S := ih (fun b hb => ha b (by simp [hb])) (i+1)
      ((packet (canonicalBits n a)).reverse++l) (hit || (decide (i%p ≠ 0) && decide (a ≠ 0)))
    have T := thenExact W S
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*rowCost n)]
    simpa [PublicHigherNormalizeRows.packets,derivativeSeen,List.reverse_append,
      List.append_assoc,Bool.or_assoc,Nat.add_assoc,Nat.add_comm 1] using T

def guardCost (n L k : Nat) := (2*n+2)+k*rowCost n+(2*n+4+L)

theorem scanner_exact (n p : Nat) (hp : 0<p) (hfit : p<2^n)
    (xs : List Nat) (ha : ∀ a ∈ xs, a<p) (hist : List Bool) :
    let pk : PackedHead := ⟨[],PublicHigherNormalizeRows.packets n xs⟩
    execute scanTick (guardCost n pk.rest.length xs.length)
      ⟨.boot,false,pk,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩ =
      (⟨.done,derivativeSeen p 0 xs,pk,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩,[]) := by
  let ps := canonicalBits n p
  let rs := PublicHigherNormalizeRows.packets n xs
  let pk : PackedHead := ⟨[],rs⟩
  have pL : ps.length=n := canonical_len n p
  have H := bootCounter ps hist pk
  rw [pL] at H
  have S := stream n p hp hfit xs ha 0 [] [] hist false
  change execute scanTick (guardCost n rs.length xs.length) ⟨.boot,false,pk,⟨[],ps⟩,⟨hist,[]⟩⟩ = _
  simp only [List.append_nil,Nat.zero_mod,Nat.sub_zero,Bool.false_or,Nat.zero_add] at S
  have E := cleanCounter ps (canonicalBits n (p-xs.length%p)) hist
    (by rw [pL,canonical_len]) rs.reverse (derivativeSeen p 0 xs)
  rw [pL,List.length_reverse,List.reverse_reverse] at E
  exact thenExact (thenExact H S) E

private theorem seen_false (p i : Nat) (xs : List Nat) :
    derivativeSeen p i xs = false ↔ ∀ j, (i+j)%p=0 ∨ xs[j]?.getD 0=0 := by
  induction xs generalizing i with
  | nil => simp [derivativeSeen]
  | cons a xs ih =>
    rw [derivativeSeen,Bool.or_eq_false_iff,ih (i+1)]
    constructor
    · rintro ⟨first,tail⟩ j
      cases j with
      | zero =>
        by_cases Z : i%p=0
        · exact Or.inl (by simpa using Z)
        · exact Or.inr (by simpa [Z] using first)
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm 1] using tail j
    · intro H
      refine ⟨?_,?_⟩
      · rcases H 0 with Z | Z
        · have e : i%p=0 := by simpa using Z
          simp [e]
        · have e : a=0 := by simpa using Z
          simp [e]
      · intro j
        simpa [Nat.add_assoc,Nat.add_comm 1] using H (j+1)

section Algebra

open Polynomial PublicFactorOutputCodec
variable {p : Nat} [Fact p.Prime]

theorem derivative_zero (cs : List (ZMod p)) :
    derivativeSeen p 0 (cs.map ZMod.val) = false ↔ (ofDense cs).derivative=0 := by
  rw [seen_false]
  have V (j : Nat) : (cs.map ZMod.val)[j]?.getD 0 = (cs[j]?.getD 0).val := by
    rw [List.getElem?_map]
    cases cs[j]? <;> simp
  have Z (j : Nat) : (j : ZMod p)=0 ↔ j%p=0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have K (j : Nat) : (cs[j]?.getD 0).val=0 ↔ cs[j]?.getD 0=0 := ZMod.val_eq_zero _
  have A (j : Nat) :
      (j+1)%p=0 ∨ (cs.map ZMod.val)[j+1]?.getD 0=0 ↔ ((ofDense cs).derivative).coeff j=0 := by
    rw [coeff_derivative,V,K,mul_eq_zero]
    have d : ((j : ZMod p)+1)=0 ↔ (j+1)%p=0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using Z (j+1)
    rw [show (ofDense cs).coeff (j+1)=cs[j+1]?.getD 0 from rfl,d,or_comm]
  constructor
  · intro H
    ext j
    rw [coeff_zero]
    exact (A j).1 (by simpa using H (j+1))
  · intro H j
    cases j with
    | zero => simp
    | succ j => simp only [Nat.zero_add]; exact (A j).2 (by rw [H,coeff_zero])

/-- Exact ordinary Frobenius descent interpretation only. The physical
guard does not create the stride packet or run the regular gcd branch. -/
theorem stride_descent (cs : List (ZMod p))
    (hf : derivativeSeen p 0 (cs.map ZMod.val)=false) (hpos : 0 < (ofDense cs).natDegree) :
    ofDense cs = ofDense (denseCoefficientStride p cs)^p ∧
      (ofDense (denseCoefficientStride p cs)).natDegree < (ofDense cs).natDegree := by
  have E (xs : List (ZMod p)) : strideDensePolynomial xs = ofDense xs := by
    ext j
    rw [strideDensePolynomial_coeff]
    rfl
  have H := dense_derivative_zero_pthPower_descends p cs
    (by rw [E]; exact (derivative_zero cs).1 hf) (by rwa [E])
  simpa only [E] using H

end Algebra

/-- The parked complement contains neither loaned word head nor a copy
of the normalized packet. The selected blank append tape is the scratch. -/
structure Held where
  roles : TapeRoles
  t0 : WordHead
  t1 : WordHead
  multiplier : WordHead
  left : List Cell
  here : List Cell
  master : WordHead
  original : PackedHead
  fixed : Fixed

def loan (r : Row) : Scanner × Held :=
  let f := r.frame
  let t := selectRoles f.roles f.tapes
  (⟨.boot,false,r.output,f.modulus,t.t2⟩,
    ⟨f.roles,t.t0,t.t1,f.multiplier,f.left,f.here,r.master,r.input,r.fixed⟩)

def release (s : Scanner) (h : Held) : Row :=
  ⟨⟨h.roles,issuePhysical h.roles ⟨h.t0,h.t1,s.counter⟩,s.modulus,h.multiplier,h.left,h.here⟩,
    h.master,h.original,s.packed,h.fixed⟩

theorem restore_same (r : Row) : release (loan r).1 (loan r).2 = r := by
  cases r
  rename_i f m i o k
  cases f
  rename_i roles tapes modulus mul l h
  cases roles <;> cases tapes <;> rfl

inductive State where
  | prior (s : PublicHigherNormalizeRows.State)
  | scanning (s : Scanner) (h : Held)
  | ready (zero : Bool) (r : Row)
  | malformed (s : Scanner) (h : Held)

def previous : PublicHigherNormalizeRows.State → Option Row
  | .ready r => some r
  | _ => none

def tick : State → State × List Bool
  | .prior s =>
    match previous s with
    | some r => let a := loan r; (.scanning a.1 a.2,[])
    | none => let a := PublicHigherNormalizeRows.tick s; (.prior a.1,a.2)
  | .scanning s h =>
    match s.phase with
    | .done => (.ready (!s.hit) (release s h),[])
    | .bad => (.malformed s h,[])
    | _ => (.scanning (scanTick s).1 h,(scanTick s).2)
  | s@(.ready _ _) | s@(.malformed _ _) => (s,[])

def fromRaw (p : Nat) (src : List Bool) : State :=
  .prior (PublicHigherNormalizeRows.fromRaw p src)

private theorem ready_prior (s : PublicHigherNormalizeRows.State) (r : Row) (t : Nat)
    (H : execute PublicHigherNormalizeRows.tick t s = (.ready r,(execute PublicHigherNormalizeRows.tick t s).2)) :
    ∃ k ≤ t+1, execute tick k (.prior s)=
      (.scanning (loan r).1 (loan r).2,(execute PublicHigherNormalizeRows.tick t s).2) := by
  induction t generalizing s with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
    subst s
    exact ⟨1,by omega,rfl⟩
  | succ t ih =>
    cases P : previous s with
    | some z =>
      have E : s=.ready z := by
        cases s <;> simp only [previous,Option.some.injEq,reduceCtorEq] at P
        rw [P]
      subst s
      have O : execute PublicHigherNormalizeRows.tick (t+1) (.ready z) = (.ready z,[]) := by
        generalize t+1=k
        induction k with
        | zero => rfl
        | succ k ih => simp only [execute.eq_2,PublicHigherNormalizeRows.tick,ih,List.nil_append]
      rw [O] at H ⊢
      have hz : z=r := by injection H with H1; exact PublicHigherNormalizeRows.State.ready.inj H1
      subst z
      exact ⟨1,by omega,rfl⟩
    | none =>
      let a := PublicHigherNormalizeRows.tick s
      have J : (execute PublicHigherNormalizeRows.tick t a.1).1=.ready r := by
        have E := congrArg Prod.fst H
        exact E
      have J' : execute PublicHigherNormalizeRows.tick t a.1 =
          (.ready r,(execute PublicHigherNormalizeRows.tick t a.1).2) := Prod.ext J rfl
      obtain ⟨k,hk,K⟩ := ih a.1 J'
      refine ⟨k+1,by omega,?_⟩
      simp only [a] at K
      simp only [execute.eq_2,tick,P,K]

private theorem scanIdle (s : Scanner) (n : Nat) (h : s.phase=.done ∨ s.phase=.bad) :
    execute scanTick n s = (s,[]) := by
  have hS : scanTick s = (s,[]) := by rcases h with h | h <;> simp [scanTick,h]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,hS,ih,List.nil_append]

private theorem finish (s z : Scanner) (h : Held) (t : Nat)
    (H : execute scanTick t s=(z,[])) (D : z.phase=.done) :
    ChargedSegment tick (.scanning s h) (.ready (!z.hit) (release z h)) [] (t+1) := by
  induction t generalizing s with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
    subst s
    exact ⟨1,by omega,by simp [execute,tick,D]⟩
  | succ t ih =>
    by_cases C : s.phase=.done ∨ s.phase=.bad
    · rw [scanIdle s (t+1) C] at H
      have e : s=z := (Prod.mk.inj H).1
      subst s
      exact ⟨1,by omega,by simp [execute,tick,D]⟩
    · let a := scanTick s
      have H' : (let b := execute scanTick t a.1; (b.1,a.2++b.2)) = (z,[]) := H
      have outputs := (Prod.mk.inj H').2
      have o : a.2=[] := (List.append_eq_nil_iff.mp outputs).1
      have H'' : execute scanTick t a.1=(z,[]) := Prod.ext (Prod.mk.inj H').1
        (List.append_eq_nil_iff.mp outputs).2
      obtain ⟨k,hk,K⟩ := ih a.1 H''
      have sw : tick (.scanning s h)=(.scanning a.1 h,a.2) := by
        cases e : s.phase
        all_goals first | exact (C (Or.inl e)).elim | exact (C (Or.inr e)).elim | simp only [tick,e,a]
      exact ⟨k+1,by omega,by simp only [execute.eq_2,sw,K,o,List.nil_append]⟩

/-- Resume from an actual mounted row whose packet is already loaded.
This same scanner suffix is shared by raw normalization and residual descent. -/
theorem scanning_exact (r : Row) (n p : Nat) (xs : List Nat)
    (hp : 0<p) (hfit : p<2^n) (ha : ∀ a ∈ xs, a<p)
    (pk : r.output=⟨[],PublicHigherNormalizeRows.packets n xs⟩)
    (modulus : r.frame.modulus=⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[]) :
    ChargedSegment tick (.scanning (loan r).1 (loan r).2)
      (.ready (!derivativeSeen p 0 xs) r) [] (guardCost n r.output.rest.length xs.length+1) := by
  let sc := (loan r).1
  let d := {sc with phase := .done,hit := derivativeSeen p 0 xs}
  have blankEq : (selectRoles r.frame.roles r.frame.tapes).t2 =
      ⟨(selectRoles r.frame.roles r.frame.tapes).t2.past,[]⟩ := by
    cases H : (selectRoles r.frame.roles r.frame.tapes).t2
    rw [H] at blank
    subst_vars
    rfl
  have E : execute scanTick (guardCost n r.output.rest.length xs.length) sc=(d,[]) := by
    have X := scanner_exact n p hp hfit xs ha (selectRoles r.frame.roles r.frame.tapes).t2.past
    simp only [sc,d,loan,pk,modulus]
    rw [blankEq]
    exact X
  have Y := finish sc d (loan r).2 _ E rfl
  have eq : release d (loan r).2 = r := restore_same r
  rw [eq] at Y
  exact Y

/-- Two real handoffs around the same physical scan. The successful
continuation returns the entire original normalized Row unchanged. -/
theorem ready_exact (s : PublicHigherNormalizeRows.State) (r : Row) (out : List Bool) (t : Nat)
    (start : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) out t)
    (n p : Nat) (xs : List Nat) (hp : 0<p) (hfit : p<2^n) (ha : ∀ a ∈ xs, a<p)
    (pk : r.output=⟨[],PublicHigherNormalizeRows.packets n xs⟩)
    (modulus : r.frame.modulus=⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[]) :
    ChargedSegment tick (.prior s) (.ready (!derivativeSeen p 0 xs) r) out
      (t+1+(guardCost n r.output.rest.length xs.length+1)) := by
  obtain ⟨i,hi,H⟩ := start
  have hRun : execute PublicHigherNormalizeRows.tick i s =
    (.ready r,(execute PublicHigherNormalizeRows.tick i s).2) := by rw [H]
  obtain ⟨k,hk,K⟩ := ready_prior s r i hRun
  rw [H] at K
  have J : ChargedSegment tick (.prior s) (.scanning (loan r).1 (loan r).2) out (t+1) :=
    ⟨k,by omega,K⟩
  have Y := scanning_exact r n p xs hp hfit ha pk modulus blank
  simpa only [List.append_nil] using J.join Y

section Raw

open Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ConductorLiveAccumulation (Layout)
open ResultReissue (exponentFold)
variable {p : Nat} [Fact p.Prime]

def normalizedCoeffs (pre : List (ZMod p)) (b : ZMod p) : List (ZMod p) :=
  (pre++[b]).map (fun c => c*b⁻¹)

theorem normalized_poly (pre : List (ZMod p)) (b : ZMod p) :
    ofDense (normalizedCoeffs pre b)=ofDense (pre++[b]) * C b⁻¹ := by
  ext j
  rw [coeff_mul_C]
  change ((pre++[b]).map (fun c => c*b⁻¹))[j]?.getD 0 = (pre++[b])[j]?.getD 0 * b⁻¹
  rw [List.getElem?_map]
  cases (pre++[b])[j]? <;> simp

private theorem packetValues (xs : List (ZMod p)) :
    PublicHigherNormalizeRows.packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) =
      paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val) ++
      PublicHigherNormalizeRows.packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord c++[false])++paddedCoefficients xs
    rw [← PublicNonmonicPowerIngress.padded_word c,ih]

def budget (pre : List (ZMod p)) (b : ZMod p) (e : List Bool) : Nat :=
  rowBudget pre b e+1+
    (guardCost (PublicNonmonicPowerIngress.mountedWidth p) (packetResult pre b).length (pre.length+1)+1)

/-- A single raw-to-flag computation on the same live heads and packed
normalized rows. The condition observed at the very end is equivalent
to the formal derivative of the actual monic normalized input vanishing. -/
theorem raw_guard (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b ≠ 0) :
    ∃ (e : List Bool) (r : Row) (out : List Bool) (zero : Bool),
      exponentFold e 0=p-2 ∧ e.length=PublicNonmonicPowerIngress.mountedWidth p ∧
      r.output=⟨[],packetResult pre b⟩ ∧ r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      r.input=⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩ ∧
      (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] ∧ r.fixed=fixedRaw pre b e ∧
      (zero=true ↔ (ofDense (pre++[b])*C b⁻¹).derivative=0) ∧
      zero= !(derivativeSeen p 0 ((normalizedCoeffs pre b).map ZMod.val)) ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.ready zero r) out (budget pre b e) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let ys := normalizedCoeffs pre b
  let xs := ys.map ZMod.val
  obtain ⟨e,l,last,master,out,exp,hl,_,E⟩ := PublicHigherNormalizeRows.raw_normalized pre b h hb
  let r : Row := ⟨l.frame n p last [],master,
    ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩,
    ⟨[],packetResult pre b⟩,fixedRaw pre b e⟩
  have mod : r.frame.modulus = ⟨[],canonicalBits n p⟩ := PublicNonmonicNormalizedLower.liveModulus l n p last []
  have pk : r.output=⟨[],PublicHigherNormalizeRows.packets n xs⟩ := by
    change (⟨[],paddedCoefficients ys⟩ : PackedHead) = _
    rw [packetValues]
  have B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
    simp [r,Layout.frame,cycleFrameAt,select_issue]
  have hx : ∀ a ∈ xs, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  have W := ready_exact _ r out _ E n p xs (Fact.out : p.Prime).pos (PublicNonmonicPowerIngress.mountedWidth_fits p) hx pk mod B
  have len : xs.length=pre.length+1 := by simp [xs,ys,normalizedCoeffs]
  have test : (!derivativeSeen p 0 xs)=true ↔ (ofDense (pre++[b])*C b⁻¹).derivative=0 := by
    rw [← normalized_poly pre b,← derivative_zero ys]
    cases derivativeSeen p 0 xs <;> decide
  refine ⟨e,r,out,!(derivativeSeen p 0 xs),exp,hl,rfl,mod,rfl,B,rfl,test,rfl,?_⟩
  simpa only [budget,n,len,r,fromRaw] using W

end Raw

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeGuard
