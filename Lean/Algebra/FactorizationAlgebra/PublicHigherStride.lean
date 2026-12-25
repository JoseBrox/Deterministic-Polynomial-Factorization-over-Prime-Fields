import FactorizationAlgebra.PublicHigherDerivativeGuard

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherStride

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (Scanner Phase scanTick Held loan release decWord decBorrow decLength
  decValue differentScan increment_counter)
open PublicHigherNormalizeRows (Row packets)
open PublicPackedRangeGate (seenScan seenScan_correct)

structure Copier where
  scan : Scanner
  keep : Bool
  written : List PackedCell

/-- The append tape is at the blank to the right of `written`. The
old counter advances by its actual transitions. At an admitted data
cell or separator, a selected row writes just that cell; the old
reload latch is the selection flag for the *following* row. -/
def copyTick (s : Copier) : Copier × List Bool :=
  let t := scanTick s.scan
  let r := t.1
  let w := s.written
  let k := s.keep
  match s.scan.phase,s.scan.packed.rest,r.phase with
  | .forward _ _ _ _,.data b::_,.forward _ _ _ _ =>
    (⟨r,k,if k then .data b::w else w⟩,t.2)
  | .forward _ _ _ _,.sep::_,.back reload =>
    (⟨r,reload,if k then .sep::w else w⟩,t.2)
  | _,_,_ => (⟨r,k,w⟩,t.2)

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length=n := canonicalBits_length n a

private theorem joinRun {S : Type} {step : S→S×List Bool} {s m z : S} {a b : Nat}
    (H : execute step a s=(m,[])) (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]

private theorem forward_copy (as ps cs : List Bool) (hp : as.length=ps.length)
    (hc : as.length=cs.length) (hit b d v z keep : Bool)
    (l tail out : List PackedCell) (mp cp : List Bool) :
    execute copyTick as.length
      ⟨⟨.forward b d v z,hit,⟨l,packet as++tail⟩,⟨mp,ps⟩,⟨cp,cs⟩⟩,keep,out⟩ =
      (⟨⟨.forward (decBorrow cs b) (differentScan cs ps d) (seenScan as v)
          (seenScan (decWord cs b) z),hit,⟨(as.map PackedCell.data).reverse++l,.sep::tail⟩,
          ⟨ps.reverse++mp,[]⟩,⟨(decWord cs b).reverse++cp,[]⟩⟩,keep,
          if keep then (as.map PackedCell.data).reverse++out else out⟩,[]) := by
  induction as generalizing ps cs b d v z l mp cp out with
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
        have W := ih ps cs (Nat.succ.inj hp) (Nat.succ.inj hc)
          (!x && b) (d || Bool.xor x y) (v || a) (z || Bool.xor x b)
          (.data a::l) (if keep then .data a::out else out) (y::mp) (Bool.xor x b::cp)
        simp only [packet,List.append_assoc,List.cons_append,List.nil_append] at W
        cases e : keep <;> simp [e] at W ⊢
        all_goals simp [packet,copyTick,scanTick,WordHead.advance,W,decWord,decBorrow,differentScan,
          seenScan,List.reverse_cons,List.append_assoc]

private theorem rewind_copy (ps cs : List Bool) (he : ps.length=cs.length)
    (reload hit keep : Bool) (packed : PackedHead) (cp mr cr : List Bool) (out : List PackedCell) :
    execute copyTick (ps.length+1) ⟨⟨.back reload,hit,packed,⟨ps,mr⟩,⟨cs++cp,cr⟩⟩,keep,out⟩ =
      (⟨⟨.next,hit,packed,⟨[],ps.reverse++mr⟩,⟨cp,(if reload then ps else cs).reverse++cr⟩⟩,
        keep,out⟩,[]) := by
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
      simp only [copyTick,scanTick,List.cons_append,List.nil_append,ih cs (Nat.succ.inj he)]
      cases reload <;> simp [List.reverse_cons,List.append_assoc]

private theorem boot_copy (ps seen hist : List Bool) (pk : PackedHead) (k : Bool) (out : List PackedCell) :
    execute copyTick (ps.length+1) ⟨⟨.boot,false,pk,⟨seen,ps⟩,⟨hist,[]⟩⟩,k,out⟩ =
      (⟨⟨.back false,false,pk,⟨ps.reverse++seen,[]⟩,⟨ps.reverse++hist,[]⟩⟩,k,out⟩,[]) := by
  induction ps generalizing seen hist with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp [copyTick,scanTick,WordHead.advance,ih,List.reverse_cons,List.append_assoc]

private theorem boot_exact (ps hist : List Bool) (pk : PackedHead) (out : List PackedCell) :
    execute copyTick (2*ps.length+2) ⟨⟨.boot,false,pk,⟨[],ps⟩,⟨hist,[]⟩⟩,true,out⟩ =
      (⟨⟨.next,false,pk,⟨[],ps⟩,⟨hist,ps⟩⟩,true,out⟩,[]) := by
  rw [show 2*ps.length+2=(ps.length+1)+(ps.reverse.length+1) by simp; omega]
  exact joinRun (by simpa only [List.append_nil] using boot_copy ps [] hist pk true out)
    (by simpa using rewind_copy ps.reverse ps.reverse rfl false false true pk hist [] [] out)

private theorem drain_copy (ps cs seen hist : List Bool) (he : ps.length=cs.length)
    (hit keep : Bool) (pk : PackedHead) (out : List PackedCell) :
    execute copyTick (ps.length+1) ⟨⟨.drain,hit,pk,⟨seen,ps⟩,⟨hist,cs⟩⟩,keep,out⟩ =
      (⟨⟨.erase,hit,pk,⟨ps.reverse++seen,[]⟩,⟨cs.reverse++hist,[]⟩⟩,keep,out⟩,[]) := by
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
      simp [copyTick,scanTick,WordHead.advance,ih cs _ _ (Nat.succ.inj he),List.reverse_cons,List.append_assoc]

private theorem erase_copy (ps cs mr hist : List Bool) (he : ps.length=cs.length)
    (hit keep : Bool) (pk : PackedHead) (out : List PackedCell) :
    execute copyTick (ps.length+1) ⟨⟨.erase,hit,pk,⟨ps,mr⟩,⟨cs++hist,[]⟩⟩,keep,out⟩ =
      (⟨⟨.rewind,hit,pk,⟨[],ps.reverse++mr⟩,⟨hist,[]⟩⟩,keep,out⟩,[]) := by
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
      simp only [copyTick,scanTick,List.cons_append,List.nil_append,ih cs _ (Nat.succ.inj he)]
      simp [List.reverse_cons,List.append_assoc]

private theorem packed_copy (l r : List PackedCell) (hit keep : Bool) (p c : WordHead) (out : List PackedCell) :
    execute copyTick (l.length+1) ⟨⟨.rewind,hit,⟨l,r⟩,p,c⟩,keep,out⟩ =
      (⟨⟨.done,hit,⟨[],l.reverse++r⟩,p,c⟩,keep,out⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [copyTick,scanTick,ih,List.reverse_cons,List.append_assoc]

private theorem clean_copy (ps cs hist : List Bool) (h : ps.length=cs.length)
    (l : List PackedCell) (hit keep : Bool) (out : List PackedCell) :
    execute copyTick (2*ps.length+4+l.length)
      ⟨⟨.next,hit,⟨l,[]⟩,⟨[],ps⟩,⟨hist,cs⟩⟩,keep,out⟩ =
      (⟨⟨.done,hit,⟨[],l.reverse⟩,⟨[],ps⟩,⟨hist,[]⟩⟩,keep,out⟩,[]) := by
  rw [show 2*ps.length+4+l.length=1+((ps.length+1)+((ps.reverse.length+1)+(l.length+1))) by simp; omega]
  have C : execute copyTick 1 ⟨⟨.next,hit,⟨l,[]⟩,⟨[],ps⟩,⟨hist,cs⟩⟩,keep,out⟩ =
      (⟨⟨.drain,hit,⟨l,[]⟩,⟨[],ps⟩,⟨hist,cs⟩⟩,keep,out⟩,[]) := rfl
  exact joinRun C (joinRun
    (by simpa only [List.append_nil] using drain_copy ps cs [] hist h hit keep ⟨l,[]⟩ out)
    (joinRun (by simpa using erase_copy ps.reverse cs.reverse [] hist (by simpa using h) hit keep ⟨l,[]⟩ out)
      (by simpa using packed_copy l [] hit keep ⟨[],ps⟩ ⟨hist,[]⟩ out)))

private theorem reload_index {n p i : Nat} (hp : 0<p) (hfit : p<2^n) :
    (!(seenScan (decWord (canonicalBits n (p-i%p)) true) false)) = decide ((i+1)%p=0) := by
  let k := p-i%p
  let xs := canonicalBits n k
  let ds := decWord xs true
  have H := decValue xs true
  have B := (increment_counter (i := i) hp hfit).1
  change decBorrow xs true=false at B
  have hk : 0<k ∧ k≤p := by
    have := Nat.mod_lt i hp
    dsimp [k]; omega
  change represented id ds + 1 = represented id xs + 2^xs.length*bitN (decBorrow xs true) at H
  rw [B,readCanonicalBits _ _ (by omega : k<2^n)] at H
  simp only [bitN,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero] at H
  have A := seenScan_correct ds false
  have nxt : (i+1)%p=(i%p+1)%p := by
    have a := Nat.add_mod i 1 p
    have b := Nat.add_mod (i%p) 1 p
    rw [Nat.mod_mod] at b
    exact a.trans b.symm
  have W : (i+1)%p=0 ↔ represented id ds=0 := by
    rw [nxt]
    have hn := Nat.mod_lt i hp
    by_cases v : i%p+1=p
    · simp [v]; dsimp [k] at H; omega
    · rw [Nat.mod_eq_of_lt (by omega : i%p+1<p)]
      dsimp [k] at H
      omega
  change (!(seenScan ds false)) = decide ((i+1)%p=0)
  simp only [W]
  by_cases Z : represented id ds=0
  · rw [A.mpr ⟨rfl,Z⟩]; simp [Z]
  · have N : seenScan ds false=true := by
      cases S : seenScan ds false
      · exact (Z (A.mp S).2).elim
      · rfl
    simp [N,Z]

private theorem seenCanonical {n a : Nat} (h : a<2^n) :
    seenScan (canonicalBits n a) false = decide (a≠0) := by
  have H := seenScan_correct (canonicalBits n a) false
  rw [readCanonicalBits _ _ h] at H
  by_cases Z : a=0
  · rw [H.mpr ⟨rfl,Z⟩]; simp [Z]
  · have F : seenScan (canonicalBits n a) false ≠ false := fun hf => Z (H.mp hf).2
    have T : seenScan (canonicalBits n a) false = true := by
      cases hT : seenScan (canonicalBits n a) false <;> simp_all
    simp [T,Z]

private theorem nextWord (as : List Bool) (h : as ≠ []) (l tail : List PackedCell)
    (p c : WordHead) (hit keep : Bool) (out : List PackedCell) :
    copyTick ⟨⟨.next,hit,⟨l,packet as++tail⟩,p,c⟩,keep,out⟩ =
      (⟨⟨.forward true false false false,hit,⟨l,packet as++tail⟩,p,c⟩,keep,out⟩,[]) := by
  cases as
  · contradiction
  · rfl

open PublicHigherDerivativeGuard (rowCost derivativeSeen guardCost)

/-- A single pass consumes the same literal separator and closes the
same arithmetic counter step. It emits just that word when the last
actual reload latch selected it, without reading the following frame. -/
theorem one_copy {n p i a : Nat} (hp : 0 < p) (hfit : p<2^n) (ha : a<p)
    (l tail out : List PackedCell) (hist : List Bool) (hit : Bool) :
    execute copyTick (rowCost n)
      ⟨⟨.next,hit,⟨l,packet (canonicalBits n a)++tail⟩,
          ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-i%p)⟩⟩,decide (i%p=0),out⟩ =
      (⟨⟨.next,hit || (decide (i%p ≠ 0) && decide (a ≠ 0)),
          ⟨(packet (canonicalBits n a)).reverse++l,tail⟩,
          ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-(i+1)%p)⟩⟩,decide ((i+1)%p=0),
          if i%p=0 then (packet (canonicalBits n a)).reverse++out else out⟩,[]) := by
  let ps := canonicalBits n p
  let cs := canonicalBits n (p-i%p)
  let as := canonicalBits n a
  let ds := decWord cs true
  let keep := decide (i%p=0)
  let reload := !(seenScan ds false)
  let hit' := hit || (decide (i%p ≠ 0) && decide (a ≠ 0))
  let out₁ := if keep then (as.map PackedCell.data).reverse++out else out
  let out₂ := if keep then (packet as).reverse++out else out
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
  have W₀ : reload=decide ((i+1)%p=0) := reload_index hp hfit
  have V : seenScan as false = decide (a ≠ 0) := seenCanonical (Nat.lt_trans ha hfit)
  have sw := nextWord as (by intro h; rw [h] at aL; simp at aL; omega)
    l tail ⟨[],ps⟩ ⟨hist,cs⟩ hit keep out
  have W := forward_copy as ps cs (aL.trans pL.symm) (aL.trans cL.symm)
    hit true false false false keep l tail out [] hist
  rw [aL,B,D,V,List.append_nil] at W
  let pk : PackedHead := ⟨(packet as).reverse++l,tail⟩
  have sep : copyTick
      ⟨⟨.forward false (decide (i%p ≠ 0)) (decide (a ≠ 0)) (seenScan ds false),hit,
        ⟨(as.map PackedCell.data).reverse++l,.sep::tail⟩,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩,keep,out₁⟩ =
      (⟨⟨.back reload,hit',pk,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩,reload,out₂⟩,[]) := by
    by_cases v : i%p=0 <;> simp [copyTick,scanTick,reload,hit',pk,packet,List.reverse_append,out₁,out₂,keep,v]
  have R := rewind_copy ps.reverse ds.reverse (by simp [pL,dL]) reload hit' reload pk hist [] [] out₂
  rw [List.length_reverse,pL] at R
  have RR : execute copyTick (n+1)
      ⟨⟨.back reload,hit',pk,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩,reload,out₂⟩ =
      (⟨⟨.next,hit',pk,⟨[],ps⟩,⟨hist,canonicalBits n (p-(i+1)%p)⟩⟩,reload,out₂⟩,[]) := by
    cases H : reload <;> simp [H] at C R ⊢ <;> rw [← C] <;> exact R
  have S := joinRun (joinRun (single sw) W) (joinRun (single sep) RR)
  rw [show rowCost n=(1+n)+(1+(n+1)) by unfold rowCost; omega]
  simpa only [W₀,pk,out₂,keep,decide_eq_true_eq] using S

def chosen (p : Nat) : Nat → List α → List α
  | _,[] => []
  | i,a::as => if i%p=0 then a::chosen p (i+1) as else chosen p (i+1) as

theorem stream_copy (n p : Nat) (hp : 0<p) (hfit : p<2^n) (xs : List Nat)
    (ha : ∀ a ∈ xs, a<p) (i : Nat) (l tail out : List PackedCell) (hist : List Bool) (hit : Bool) :
    execute copyTick (xs.length*rowCost n)
      ⟨⟨.next,hit,⟨l,packets n xs++tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-i%p)⟩⟩,decide (i%p=0),out⟩ =
      (⟨⟨.next,hit || derivativeSeen p i xs,⟨(packets n xs).reverse++l,tail⟩,
        ⟨[],canonicalBits n p⟩,⟨hist,canonicalBits n (p-(i+xs.length)%p)⟩⟩,
        decide ((i+xs.length)%p=0),(packets n (chosen p i xs)).reverse++out⟩,[]) := by
  induction xs generalizing i l out hit with
  | nil => simp [derivativeSeen,chosen,packets,execute]
  | cons a xs ih =>
    have W := one_copy hp hfit (ha a (by simp)) l (packets n xs++tail) out hist hit (i := i)
    rcases em (i%p=0) with keep | keep
    · simp only [keep,ite_true] at W
      have S := ih (fun b hb => ha b (by simp [hb])) (i+1)
        ((packet (canonicalBits n a)).reverse++l) ((packet (canonicalBits n a)).reverse++out)
        (hit || (decide (i%p ≠ 0) && decide (a ≠ 0)))
      simp only [keep] at S
      have T := joinRun W S
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*rowCost n)]
      simpa [packets,chosen,keep,derivativeSeen,List.reverse_append,List.append_assoc,
        Bool.or_assoc,Nat.add_assoc,Nat.add_comm 1] using T
    · simp only [keep,ite_false] at W
      have S := ih (fun b hb => ha b (by simp [hb])) (i+1)
        ((packet (canonicalBits n a)).reverse++l) out
        (hit || (decide (i%p ≠ 0) && decide (a ≠ 0)))
      have T := joinRun W S
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*rowCost n)]
      simpa [packets,chosen,keep,derivativeSeen,List.reverse_append,List.append_assoc,
        Bool.or_assoc,Nat.add_assoc,Nat.add_comm 1] using T

/-- All source visits, counter writes, and selected cell writes use the
same exact scan clock as the guard. The original source heads are restored
and the selected output is now at its first blank after the packet. -/
theorem scan_copy_exact (n p : Nat) (hp : 0<p) (hfit : p<2^n)
    (xs : List Nat) (ha : ∀ a ∈ xs, a<p) (hist : List Bool) :
    let pk : PackedHead := ⟨[],packets n xs⟩
    execute copyTick (guardCost n pk.rest.length xs.length)
      ⟨⟨.boot,false,pk,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩,true,[]⟩ =
      (⟨⟨.done,derivativeSeen p 0 xs,pk,⟨[],canonicalBits n p⟩,⟨hist,[]⟩⟩,
        decide (xs.length%p=0),(packets n (chosen p 0 xs)).reverse⟩,[]) := by
  let ps := canonicalBits n p
  let rs := packets n xs
  let pk : PackedHead := ⟨[],rs⟩
  have pL : ps.length=n := canonical_len n p
  have H := boot_exact ps hist pk []
  rw [pL] at H
  have S := stream_copy n p hp hfit xs ha 0 [] [] [] hist false
  change execute copyTick (guardCost n rs.length xs.length) ⟨⟨.boot,false,pk,⟨[],ps⟩,⟨hist,[]⟩⟩,true,[]⟩ = _
  simp only [List.append_nil,Nat.zero_mod,Nat.sub_zero,Bool.false_or,Nat.zero_add,decide_true] at S
  have E := clean_copy ps (canonicalBits n (p-xs.length%p)) hist
    (by rw [pL,canonical_len]) rs.reverse (derivativeSeen p 0 xs) (decide (xs.length%p=0)) (packets n (chosen p 0 xs)).reverse
  rw [pL,List.length_reverse,List.reverse_reverse] at E
  exact joinRun (joinRun H S) E

private def readyGuard : PublicHigherDerivativeGuard.State → Option (Bool × Row)
  | .ready zero r => some (zero,r)
  | _ => none

def afterGuard (b : Bool) (r : Row) (out : PackedHead) : Option (Copier × Held) :=
  if b && out.past.isEmpty && out.rest.isEmpty then
    let a := loan r
    some (⟨a.1,true,out.past⟩,a.2)
  else none

private def copyReady (c : Copier) : Option Copier :=
  match c.scan.phase with
  | .done => some c
  | _ => none

inductive State where
  | prior (s : PublicHigherDerivativeGuard.State) (out : PackedHead)
  | copying (s : Copier) (h : Held)
  | rewinding (r : Row) (out : PackedHead)
  | done (r : Row) (out : PackedHead)
  | regular (r : Row) (out : PackedHead)
  | invalid (r : Row) (out : PackedHead)

def leaveGuard (v : Bool × Row) (out : PackedHead) : State :=
  if v.1 then
    match afterGuard v.1 v.2 out with
    | some (s,h) => .copying s h
    | none => .invalid v.2 out
  else .regular v.2 out

/-- False leaves the premounted output completely unopened. On true,
only the restored normalized packet, ruler, and blank selected append
head are loaned a second time; the new append tape was present from raw
ingress. The output rewind moves one current head per tick. -/
def tick : State → State × List Bool
  | .prior s out =>
    match readyGuard s with
    | some v => (leaveGuard v out,[])
    | none => let a := PublicHigherDerivativeGuard.tick s; (.prior a.1 out,a.2)
  | .copying s h =>
    match copyReady s with
    | some c => (.rewinding (release c.scan h) ⟨c.written,[]⟩,[])
    | none => let a := copyTick s; (.copying a.1 h,a.2)
  | .rewinding r out =>
    match out.past with
    | [] => (.done r out,[])
    | c::cs => (.rewinding r ⟨cs,c::out.rest⟩,[])
  | s@(.done _ _) | s@(.regular _ _) | s@(.invalid _ _) => (s,[])

def fromRaw (p : Nat) (src : List Bool) : State :=
  .prior (PublicHigherDerivativeGuard.fromRaw p src) ⟨[],[]⟩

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

theorem throughGuard (s : PublicHigherDerivativeGuard.State) (b : Bool) (r : Row)
    (out : PackedHead) (events : List Bool) (t : Nat)
    (H : ChargedSegment PublicHigherDerivativeGuard.tick s (.ready b r) events t) :
    ChargedSegment tick (.prior s out) (leaveGuard (b,r) out) events (t+1) := by
  apply reaches PublicHigherDerivativeGuard.tick tick readyGuard (fun s => .prior s out) (fun v => leaveGuard v out)
    _ _ _ _ _ _ _ _ H rfl
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    cases s <;> simp only [readyGuard,reduceCtorEq] at h
    rfl

private theorem throughCopy (s z : Copier) (h : Held) (t : Nat)
    (H : execute copyTick t s=(z,[])) (D : z.scan.phase=.done) :
    ChargedSegment tick (.copying s h) (.rewinding (release z.scan h) ⟨z.written,[]⟩) [] (t+1) := by
  have J : copyReady z=some z := by simp [copyReady,D]
  apply reaches copyTick tick copyReady (fun s => .copying s h)
    (fun s => .rewinding (release s.scan h) ⟨s.written,[]⟩)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ J
  · intro s e
    simp only [tick,e]
  · intro s v e
    simp only [tick,e]
  · intro s v e
    have d : s.scan.phase=.done := by
      cases H : s.scan.phase <;> simp only [copyReady,H,reduceCtorEq] at e
      rfl
    simp [copyTick,scanTick,d]

theorem rewind_output (r : Row) (l u : List PackedCell) :
    execute tick (l.length+1) (.rewinding r ⟨l,u⟩) = (.done r ⟨[],l.reverse++u⟩,[]) := by
  induction l generalizing u with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,ih,List.reverse_cons,List.append_assoc]

def extraBudget (n beforeLength count afterLength : Nat) :=
  1+(guardCost n beforeLength count+1)+(afterLength+1)

/-- Reuse the actual charged stride suffix once a caller lends the
packed source, modulus, counter, and blank append destination. -/
theorem copy_from_loan (r : Row) (n p : Nat) (xs : List Nat)
    (hp : 0<p) (hfit : p<2^n) (ha : ∀ a ∈ xs, a<p)
    (pk : r.output=⟨[],packets n xs⟩) (modulus : r.frame.modulus=⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[]) :
    let op := packets n (chosen p 0 xs)
    ChargedSegment tick (.copying ⟨(loan r).1,true,[]⟩ (loan r).2) (.done r ⟨[],op⟩) []
      (guardCost n r.output.rest.length xs.length+1+(op.length+1)) := by
  let op := packets n (chosen p 0 xs)
  let sc := (loan r).1
  let d : Copier := ⟨{sc with phase := .done,hit := derivativeSeen p 0 xs},decide (xs.length%p=0),op.reverse⟩
  have blankEq : (selectRoles r.frame.roles r.frame.tapes).t2 =
      ⟨(selectRoles r.frame.roles r.frame.tapes).t2.past,[]⟩ := by
    cases H : (selectRoles r.frame.roles r.frame.tapes).t2
    rw [H] at blank
    subst_vars
    rfl
  have S : execute copyTick (guardCost n r.output.rest.length xs.length) ⟨sc,true,[]⟩=(d,[]) := by
    have E := scan_copy_exact n p hp hfit xs ha (selectRoles r.frame.roles r.frame.tapes).t2.past
    simp only [sc,d,loan,pk,modulus]
    rw [blankEq]
    exact E
  have W := throughCopy ⟨sc,true,[]⟩ d (loan r).2 _ S rfl
  have eq : release d.scan (loan r).2=r := PublicHigherDerivativeGuard.restore_same r
  rw [eq] at W
  have right : ChargedSegment tick (.rewinding r ⟨op.reverse,[]⟩) (.done r ⟨[],op⟩) []
      (op.length+1) := ⟨op.length+1,Nat.le_refl _,by simpa using rewind_output r op.reverse []⟩
  exact W.join right

/-- The authentic true guard is the only branch opening the extra
premounted lane. The original entire normalized row is restored and
the physically emitted selected rows are rewound for the next caller. -/
theorem ready_true (s : PublicHigherDerivativeGuard.State) (r : Row)
    (events : List Bool) (t n p : Nat) (xs : List Nat)
    (hp : 0<p) (hfit : p<2^n) (ha : ∀ a ∈ xs, a<p)
    (prev : ChargedSegment PublicHigherDerivativeGuard.tick s (.ready true r) events t)
    (pk : r.output=⟨[],packets n xs⟩) (modulus : r.frame.modulus=⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[]) :
    let op := packets n (chosen p 0 xs)
    ChargedSegment tick (.prior s ⟨[],[]⟩) (.done r ⟨[],op⟩) events
      (t+extraBudget n r.output.rest.length xs.length op.length) := by
  let op := packets n (chosen p 0 xs)
  have H := throughGuard s true r ⟨[],[]⟩ events t prev
  change ChargedSegment tick (.prior s ⟨[],[]⟩) (.copying ⟨(loan r).1,true,[]⟩ (loan r).2) events (t+1) at H
  have W := copy_from_loan r n p xs hp hfit ha pk modulus blank
  simpa only [extraBudget,op,List.append_nil,Nat.add_assoc] using H.join W

theorem ready_false (s : PublicHigherDerivativeGuard.State) (r : Row)
    (events : List Bool) (t : Nat) (out : PackedHead)
    (prev : ChargedSegment PublicHigherDerivativeGuard.tick s (.ready false r) events t) :
    ChargedSegment tick (.prior s out) (.regular r out) events (t+1) :=
  throughGuard s false r out events t prev

private def delay (p i : Nat) := if i%p=0 then 0 else p-i%p

private theorem next_delay (p i : Nat) (hp : 1<p) :
    delay p (i+1) = if i%p=0 then p-1 else delay p i-1 := by
  have nxt : (i+1)%p=(i%p+1)%p := by
    have a := Nat.add_mod i 1 p
    have b := Nat.add_mod (i%p) 1 p
    rw [Nat.mod_mod] at b
    exact a.trans b.symm
  have hr := Nat.mod_lt i (by omega : 0<p)
  by_cases Z : i%p=0
  · have m : (i+1)%p=1 := by rw [nxt,Z,Nat.zero_add,Nat.mod_eq_of_lt hp]
    simp [delay,Z,m]
  · by_cases T : i%p+1=p
    · simp [delay,Z,nxt,T]; omega
    · have hlt : i%p+1<p := by omega
      have m : (i+1)%p=i%p+1 := by rw [nxt,Nat.mod_eq_of_lt hlt]
      simp [delay,Z,m]
      omega

private def delayed (p : Nat) : Nat → List α → List α
  | _,[] => []
  | 0,a::as => a :: delayed p (p-1) as
  | w+1,_::as => delayed p w as

private theorem choose_delay (p : Nat) (hp : 1<p) (i : Nat) (xs : List α) :
    chosen p i xs = delayed p (delay p i) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [chosen,ih (i+1),next_delay p i hp]
    by_cases Z : i%p=0
    · simp [Z,delay,delayed]
    · have N : 0<delay p i := by
        have h := Nat.mod_lt i (by omega : 0<p)
        simp [delay,Z]; omega
      obtain ⟨w,W⟩ := Nat.exists_eq_succ_of_ne_zero (show delay p i ≠ 0 by omega)
      simp [Z,W,delayed]

private theorem delayed_index (p w j : Nat) (hp : 0<p) (xs : List α) :
    (delayed p w xs)[j]? = xs[w+j*p]? := by
  induction xs generalizing w j with
  | nil => rfl
  | cons a xs ih =>
    cases w with
    | zero =>
      cases j with
      | zero => simp [delayed]
      | succ j =>
        rw [delayed,List.getElem?_cons_succ,ih]
        rw [show 0+(j+1)*p=(p-1+j*p)+1 by rw [Nat.succ_mul]; omega,List.getElem?_cons_succ]
    | succ w =>
      rw [delayed,ih,show w+1+j*p=(w+j*p)+1 by omega,List.getElem?_cons_succ]

private theorem chosen_map (p i : Nat) (f : α → β) (xs : List α) :
    chosen p i (xs.map f) = (chosen p i xs).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : i%p=0 <;> simp [chosen,h,ih]

private theorem dense_stride_getElem? {R : Type} [Zero R] (p : Nat) (hp : 0<p)
    (xs : List R) (j : Nat) :
    (denseCoefficientStride p xs)[j]? = xs[j*p]? := by
  cases xs with
  | nil => rfl
  | cons a as =>
    simp only [denseCoefficientStride]
    by_cases hj : j<as.length/p+1
    · have j' : j < (List.ofFn (n := as.length/p+1) (fun k => (a::as).toArray[k.val*p]?.getD 0)).length := by simpa using hj
      have hjm : j*p<(a::as).length := by
        have B := (Nat.le_div_iff_mul_le hp).mp (show j≤as.length/p by omega)
        simp; omega
      rw [List.getElem?_eq_getElem j',List.getElem_ofFn,List.getElem?_toArray,List.getElem?_eq_getElem hjm]
      rfl
    · have hdiv : as.length/p<j := by omega
      have hprod := (Nat.div_lt_iff_lt_mul hp).mp hdiv
      have H : ¬ j<as.length/p+1 := hj
      rw [List.getElem?_eq_none (by simpa using H),List.getElem?_eq_none (by simp; omega)]

theorem chosen_stride {R : Type} [Zero R] (p : Nat) (hp : 1<p) (xs : List R) :
    chosen p 0 xs = denseCoefficientStride p xs := by
  apply List.ext_getElem?
  intro j
  rw [choose_delay p hp,delayed_index p _ j (by omega),dense_stride_getElem? p (by omega)]
  simp [delay]

section Raw

open Polynomial
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly stride_descent)
open PublicHigherNormalizeRows (packetResult)
variable {p : Nat} [Fact p.Prime]

theorem mountedPackets (xs : List (ZMod p)) :
    packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) = paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val) ++
      packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord c++[false])++paddedCoefficients xs
    rw [← PublicNonmonicPowerIngress.padded_word c,ih]

private theorem lastOne (pre : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    let cs := normalizedCoeffs pre b
    cs[cs.length-1]?.getD 0=1 := by
  simp only [normalizedCoeffs,List.length_map,List.length_append,List.length_cons,List.length_nil,
    Nat.add_sub_cancel,List.getElem?_map]
  rw [List.getElem?_append_right (Nat.le_refl pre.length)]
  simp [hb]

private theorem stride_canonical (cs : List (ZMod p)) (h : 1<cs.length)
    (top : cs[cs.length-1]?.getD 0=1) (hz : (ofDense cs).derivative=0) :
    CanonicalDense (denseCoefficientStride p cs) := by
  let k := cs.length-1
  let ys := denseCoefficientStride p cs
  have hp := (Fact.out : p.Prime).pos
  have hk : 0<k := by dsimp [k]; omega
  have D := congrArg (fun f : (ZMod p)[X] => f.coeff (k-1)) hz
  rw [coeff_zero,coeff_derivative,Nat.sub_add_cancel (by omega : 1≤k)] at D
  have Cast : (↑(k-1) : ZMod p)+1 = (↑k : ZMod p) := by
    rw [← Nat.cast_succ]
    exact congrArg (fun x : Nat => (x : ZMod p)) (by omega)
  rw [Cast] at D
  change cs[k]?.getD 0 * (↑k : ZMod p) = 0 at D
  change cs[k]?.getD 0=1 at top
  rw [top,one_mul,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at D
  have Y : ys.length=k/p+1 := by
    cases C : cs with
    | nil => simp [C] at h
    | cons a as => simp [ys,k,C,denseCoefficientStride]
  have Q : k/p*p=k := by
    have := Nat.mod_add_div k p
    rw [D,Nat.zero_add,Nat.mul_comm] at this
    exact this
  have LY : ys[ys.length-1]?.getD 0=1 := by
    rw [Y,Nat.add_sub_cancel,denseCoefficientStride_getD p hp,Q,top]
  have pos : 1≤ys.length := by rw [Y]; exact Nat.succ_pos _
  rcases Nat.eq_or_lt_of_le pos with e | e
  · exact Or.inl e.symm
  · exact Or.inr ⟨e,by rw [LY]; exact one_ne_zero⟩

/-- The selected word from a canonical positive-degree marked row
uses the same dense contraction as the original raw-ingress caller. -/
theorem selected_packet_semantics (cs : List (ZMod p)) (C : 1 < cs.length)
    (last : cs[cs.length-1]?.getD 0 = 1) (hz : (ofDense cs).derivative=0) :
    let ys := denseCoefficientStride p cs
    packets (PublicNonmonicPowerIngress.mountedWidth p) (chosen p 0 (cs.map ZMod.val)) =
      paddedCoefficients ys ∧
    readPadded (paddedCoefficients ys) = some (ys.length - 1, ofDense ys) ∧
    (ofDense cs = ofDense ys ^ p ∧ (ofDense ys).natDegree < (ofDense cs).natDegree) := by
  let ys := denseCoefficientStride p cs
  have can : CanonicalDense cs := Or.inr ⟨C, by rw [last]; exact one_ne_zero⟩
  have deg : 0 < (ofDense cs).natDegree := by rw [ofDense_degree cs can]; omega
  refine ⟨?_, readPadded_padded ys (stride_canonical cs C last hz),
    stride_descent cs ((PublicHigherDerivativeGuard.derivative_zero cs).2 hz) deg⟩
  rw [chosen_map, chosen_stride p (Fact.out : p.Prime).one_lt, mountedPackets]

def stridePacket (pre : List (ZMod p)) (b : ZMod p) : List PackedCell :=
  paddedCoefficients (denseCoefficientStride p (normalizedCoeffs pre b))

/-- The selected word, without any execution premise, is the canonical
encoding of the smaller polynomial whose p-th power is the normalized input. -/
theorem stridePacket_semantics (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length)
    (hb : b ≠ 0) (hz : (ofDense (normalizedCoeffs pre b)).derivative = 0) :
    let cs := normalizedCoeffs pre b
    let ys := denseCoefficientStride p cs
    packets (PublicNonmonicPowerIngress.mountedWidth p) (chosen p 0 (cs.map ZMod.val)) =
      stridePacket pre b ∧
    readPadded (stridePacket pre b) = some (ys.length - 1, ofDense ys) ∧
    (ofDense cs = ofDense ys ^ p ∧ (ofDense ys).natDegree < (ofDense cs).natDegree) := by
  let cs := normalizedCoeffs pre b
  have C : 1 < cs.length := by dsimp [cs, normalizedCoeffs]; simp only [List.length_map,
    List.length_append, List.length_cons, List.length_nil]; omega
  have last : cs[cs.length-1]?.getD 0 = 1 := lastOne pre b hb
  exact selected_packet_semantics cs C last hz

def rawBudget (pre : List (ZMod p)) (b : ZMod p) (e : List Bool) : Nat :=
  PublicHigherDerivativeGuard.budget pre b e +
    extraBudget (PublicNonmonicPowerIngress.mountedWidth p) (packetResult pre b).length (pre.length+1) (stridePacket pre b).length

/-- The actual selected even/stride rows are already a canonical
padded coefficient input, and the original monic input is exactly the
p-th power of the polynomial this new packet decodes. -/
theorem raw_stride_true (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0)
    (hz : (ofDense (pre++[b])*C b⁻¹).derivative=0) :
    let cs := normalizedCoeffs pre b
    let ys := denseCoefficientStride p cs
    ∃ (e : List Bool) (r : Row) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=PublicNonmonicPowerIngress.mountedWidth p ∧
      r.input=⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩ ∧ r.output=⟨[],packetResult pre b⟩ ∧
      r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] ∧
      readPadded (stridePacket pre b)=some (ys.length-1,ofDense ys) ∧
      (ofDense cs=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense cs).natDegree) ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.done r ⟨[],stridePacket pre b⟩) events (rawBudget pre b e) := by
  let cs := normalizedCoeffs pre b
  let ys := denseCoefficientStride p cs
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let xs := cs.map ZMod.val
  have P := (Fact.out : p.Prime)
  obtain ⟨e,r,events,z,he,hlen,out,modulus,ip,blank,_,flag,_,start⟩ :=
    PublicHigherDerivativeGuard.raw_guard pre b h hb
  have Z := flag.mpr hz
  rw [Z] at start
  have input : r.output=⟨[],packets n xs⟩ := by rw [out,mountedPackets]; rfl
  have vals : ∀ a ∈ xs, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  have run := ready_true _ r events _ n p xs P.pos (PublicNonmonicPowerIngress.mountedWidth_fits p) vals start input modulus blank
  have Normal : (ofDense cs).derivative = 0 := by
    rw [show ofDense cs = _ from normalized_poly pre b]
    exact hz
  obtain ⟨Sel,parse,D⟩ := stridePacket_semantics pre b h hb Normal
  rw [show packets n (chosen p 0 xs) = stridePacket pre b from Sel,out] at run
  have len : xs.length=pre.length+1 := by simp [xs,cs,normalizedCoeffs]
  refine ⟨e,r,events,he,hlen,ip,out,modulus,blank,parse,D,?_⟩
  simpa only [fromRaw,rawBudget,n,len] using run

/-- Without derivative-zero the live output is never opened, and the
same normalized row is returned to the ordinary-continuation boundary. -/
theorem raw_stride_false (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0)
    (hz : (ofDense (pre++[b])*C b⁻¹).derivative≠0) :
    ∃ (e : List Bool) (r : Row) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=PublicNonmonicPowerIngress.mountedWidth p ∧
      r.output=⟨[],packetResult pre b⟩ ∧
      r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.regular r ⟨[],[]⟩) events (PublicHigherDerivativeGuard.budget pre b e+1) := by
  obtain ⟨e,r,events,z,he,hlen,out,modulus,_,_,_,flag,_,start⟩ :=
    PublicHigherDerivativeGuard.raw_guard pre b h hb
  have Z : z=false := by
    cases z
    · rfl
    · exact (hz (flag.mp rfl)).elim
  rw [Z] at start
  exact ⟨e,r,events,he,hlen,out,modulus,ready_false _ r _ _ ⟨[],[]⟩ start⟩

end Raw

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherStride
