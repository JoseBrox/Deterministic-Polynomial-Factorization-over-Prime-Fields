import FactorizationAlgebra.PublicMonicLinearOutputTape
import PrimeFieldFactorization.MultiplierResultReissue
import PrimeFieldFactorization.RadixOutputWindow

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicPowerIngress

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open ResultReissue (PowerState powerTick exponentFold powerBudget)

inductive DigitPos where | first | second | later

private def following : DigitPos → DigitPos
  | .first => .second
  | .second | .later => .later

private def subtractHere : DigitPos → Bool
  | .second => true
  | _ => false

private def seedHere : DigitPos → Bool
  | .first => true
  | _ => false

private def subColumn (pos : DigitPos) (r b : Bool) : Bool × Bool :=
  (xor3 r (subtractHere pos) b,borrowOut r (subtractHere pos) b)

private def subtractBits : List Bool → DigitPos → Bool → List Bool × Bool
  | [],_,b => ([],b)
  | r::rs,pos,b =>
    let d := subColumn pos r b
    let tail := subtractBits rs (following pos) d.2
    (d.1::tail.1,tail.2)

private def subtrahend : List Bool → DigitPos → List Bool
  | [],_ => []
  | _::bs,pos => subtractHere pos::subtrahend bs (following pos)

private def oneBits : List Bool → DigitPos → List Bool
  | [],_ => []
  | _::bs,pos => seedHere pos::oneBits bs (following pos)

private theorem subtract_length (rs : List Bool) (pos : DigitPos) (b : Bool) :
    (subtractBits rs pos b).1.length = rs.length := by
  induction rs generalizing pos b with
  | nil => rfl
  | cons r rs ih => simp [subtractBits,ih]

private theorem subSpec (rs : List Bool) (pos : DigitPos) (b : Bool) :
    represented id (subtractBits rs pos b).1 + represented id (subtrahend rs pos) + bitN b =
    represented id rs + 2^rs.length * bitN (subtractBits rs pos b).2 := by
  induction rs generalizing pos b with
  | nil => simp [subtractBits,subtrahend,represented]
  | cons r rs ih =>
    have h := ih (following pos) (subColumn pos r b).2
    have hc : bitN (subColumn pos r b).1 + bitN (subtractHere pos) + bitN b =
      bitN r + 2*bitN (subColumn pos r b).2 := by cases pos <;> cases r <;> cases b <;> decide
    simp only [subtractBits,subtrahend,represented,id_eq,List.length_cons,Nat.pow_succ]
    cases eh : (subtractBits rs (following pos) (subColumn pos r b).2).2 <;>
      simp only [eh,show bitN false = 0 from rfl,show bitN true = 1 from rfl,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero] at h ⊢ <;> omega

private theorem laterZeros (rs : List Bool) :
    represented id (subtrahend rs .later) = 0 := by
  induction rs <;> simp [subtrahend,represented,subtractHere,following,bitN, *]

private theorem subtractTwo (rs : List Bool) (h : 2 ≤ represented id rs) :
    (subtractBits rs .first false).2 = false ∧
      represented id (subtractBits rs .first false).1 = represented id rs-2 := by
  have hn := represented_lt id rs
  have hv : represented id (subtrahend rs .first) = 2 := by
    cases rs with
    | nil => simp [represented] at h
    | cons r rs =>
      cases rs with
      | nil => simp at hn; omega
      | cons s rs => simp [subtrahend,represented,subtractHere,following,bitN,laterZeros]
  have hs := subSpec rs .first false
  rw [hv] at hs
  have hb := represented_lt id (subtractBits rs .first false).1
  rw [subtract_length] at hb
  cases e : (subtractBits rs .first false).2 <;> simp [e,bitN] at hs ⊢ <;> omega

private theorem one_length (rs : List Bool) (pos : DigitPos) :
    (oneBits rs pos).length = rs.length := by
  induction rs generalizing pos <;> simp [oneBits, *]

private theorem one_later (rs : List Bool) (pos : DigitPos) (h : seedHere pos = false) :
    represented id (oneBits rs pos) = 0 := by
  induction rs generalizing pos with
  | nil => rfl
  | cons r rs ih =>
    have hn : seedHere (following pos) = false := by cases pos <;> rfl
    simp [oneBits,represented,h,ih _ hn,bitN]

private theorem one_value (rs : List Bool) (h : rs ≠ []) :
    represented id (oneBits rs .first) = 1 := by
  cases rs with
  | nil => contradiction
  | cons r rs => simp [oneBits,represented,seedHere,following,bitN,
      one_later rs .second (by rfl)]

structure Kept where
  raw : WordHead
  degree : WordHead
  output : PackedHead

structure Banks where
  base : WordHead
  one : WordHead
  zero : WordHead
  scratch : WordHead
  exponent : WordHead
  append : WordHead
  multiplier : WordHead
  left : List Cell
  here : List Cell

/-- All six initially blank working word heads and the spare multiplier
head are present at raw entry; the pre-mounted guide has a start marker. -/
def blank : Banks :=
  ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,[.start],[]⟩

inductive Mode where
  | skipLower | copy (pos : DigitPos) (borrow : Bool)
  | backUpperSep | backUpper | backLower | backExp | ready | bad

structure Work where
  mode : Mode
  kept : Kept
  packed : PackedHead
  modulus : WordHead
  banks : Banks

private def bad (s : Work) : Work := {s with mode := .bad}

private def emptyWrites (s : Banks) : Bool :=
  s.base.rest.isEmpty && s.one.rest.isEmpty && s.zero.rest.isEmpty && s.scratch.rest.isEmpty

/-- Simultaneous fixed-head transactions. Forward: occupied upper bits,
live modulus borrow, one/zero seeds. Back: physically reverse the
borrow result into a distinct blank exponent lane and rewind all
borrowed sources. The final sweep physically mounts the MSB exponent. -/
def nextWork (s : Work) : Work :=
  match s.mode with
  | .ready | .bad => s
  | .skipLower =>
    match s.packed.rest with
    | .data b::tail => {s with packed := ⟨.data b::s.packed.past,tail⟩}
    | .sep::tail => {s with mode := .copy .first false,packed := ⟨.sep::s.packed.past,tail⟩}
    | [] => bad s
  | .copy pos borrow =>
    match s.packed.rest,s.modulus.rest with
    | .data b::tail,r::rs =>
      if emptyWrites s.banks then
        let d := subColumn pos r borrow
        let z := s.banks
        ⟨.copy (following pos) d.2,s.kept,⟨.data b::s.packed.past,tail⟩,s.modulus.advance r rs,
          {z with base := ⟨b::z.base.past,[]⟩, one := ⟨seedHere pos::z.one.past,[]⟩, zero := ⟨false::z.zero.past,[]⟩, scratch := ⟨d.1::z.scratch.past,[]⟩}⟩
      else bad s
    | [.sep],[] =>
      if borrow then bad s else {s with mode := .backUpperSep,packed := ⟨.sep::s.packed.past,[]⟩}
    | _,_ => bad s
  | .backUpperSep =>
    match s.packed.past with
    | .sep::tail => {s with mode := .backUpper,packed := ⟨tail,.sep::s.packed.rest⟩}
    | _ => bad s
  | .backUpper =>
    let z := s.banks
    match s.packed.past,s.modulus.past,z.base.past,z.one.past,z.zero.past,z.scratch.past,z.exponent.rest with
    | .data b::t,r::rs,a::as,o::os,v::vs,e::es,[] =>
      ⟨.backUpper,s.kept,⟨t,.data b::s.packed.rest⟩,⟨rs,r::s.modulus.rest⟩,
       {z with base := ⟨as,a::z.base.rest⟩, one := ⟨os,o::z.one.rest⟩, zero := ⟨vs,v::z.zero.rest⟩, scratch := ⟨es,e::z.scratch.rest⟩, exponent := ⟨e::z.exponent.past,[]⟩}⟩
    | .sep::_,[],[],[],[],[],[] => {s with mode := .backLower}
    | _,_,_,_,_,_,_ => bad s
  | .backLower =>
    match s.packed.past with
    | [] => {s with mode := .backExp}
    | b::bs => {s with packed := ⟨bs,b::s.packed.rest⟩}
  | .backExp =>
    match s.banks.exponent.past with
    | [] => {s with mode := .ready}
    | b::bs => {s with banks := {s.banks with exponent := ⟨bs,b::s.banks.exponent.rest⟩}}

def workTick (s : Work) : Work × List Bool := (nextWork s,[])

private theorem chain {s u v : Work} {n m : Nat}
    (hn : execute workTick n s = (u,[])) (hm : execute workTick m u = (v,[])) :
    execute workTick (n+m) s = (v,[]) := by simp [execute_add,hn,hm]

private theorem skipLower (s : Work) (w : List Bool) (ps rs : List PackedCell) :
    execute workTick (w.length+1) {s with mode := .skipLower,packed := ⟨ps,packet w++rs⟩} =
      ({s with mode := .copy .first false,packed := ⟨(packet w).reverse++ps,rs⟩},[]) := by
  induction w generalizing ps with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute workTick (w.length+1) {s with mode := .skipLower,packed := ⟨.data b::ps,packet w++rs⟩}; (e.1,[]++e.2)) = _
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private def writeHeads (z : Banks) (a o v e : List Bool) : Banks :=
  {z with base := ⟨a,[]⟩, one := ⟨o,[]⟩, zero := ⟨v,[]⟩, scratch := ⟨e,[]⟩}

private theorem writeUpper (s : Work) (bs rs : List Bool) (pos : DigitPos) (borrow : Bool)
    (ps : List PackedCell) (mp bp op zp ep : List Bool) (h : bs.length = rs.length) :
    let ds := subtractBits rs pos borrow
    execute workTick bs.length
      {s with mode := .copy pos borrow,packed := ⟨ps,packet bs⟩,modulus := ⟨mp,rs⟩,banks := writeHeads s.banks bp op zp ep} =
    ({s with mode := .copy (if bs.isEmpty then pos else if bs.length=1 then following pos else .later) ds.2, packed := ⟨bs.reverse.map PackedCell.data++ps,[.sep]⟩,modulus := ⟨rs.reverse++mp,[]⟩, banks := writeHeads s.banks (bs.reverse++bp) ((oneBits rs pos).reverse++op) (List.replicate bs.length false++zp) (ds.1.reverse++ep)},[]) := by
  induction bs generalizing rs pos borrow ps mp bp op zp ep with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs => simp at h
  | cons b bs ih =>
    cases rs with
    | nil => simp at h
    | cons r rs =>
      have he : bs.length = rs.length := by simpa using h
      rw [List.length_cons,execute.eq_2]
      change (let e := execute workTick bs.length ({s with mode := .copy (following pos) (subColumn pos r borrow).2,packed := ⟨.data b::ps,packet bs⟩,modulus := ⟨r::mp,rs⟩,banks := writeHeads s.banks (b::bp) (seedHere pos::op) (false::zp) ((subColumn pos r borrow).1::ep)} : Work); (e.1,[]++e.2)) = _
      rw [ih _ _ _ _ _ _ _ _ _ he]
      cases bs <;> cases pos <;>
        simp [following,subtractBits,oneBits,List.reverse_cons,List.append_assoc,List.replicate_succ']

private def backHeads (z : Banks) (a o v e ar or vr er el : List Bool) : Banks :=
  {z with base := ⟨a,ar⟩, one := ⟨o,or⟩, zero := ⟨v,vr⟩, scratch := ⟨e,er⟩, exponent := ⟨el,[]⟩}

private theorem backUpper (s : Work) (bs rs a o v e : List Bool)
    (ps t : List PackedCell) (mr ar or vr er el : List Bool)
    (hr : rs.length = bs.length) (ha : a.length = bs.length) (ho : o.length = bs.length)
    (hv : v.length = bs.length) (he : e.length = bs.length) :
    execute workTick (bs.length+1)
      {s with mode := .backUpper,packed := ⟨bs.map PackedCell.data++(.sep::ps),t⟩,modulus := ⟨rs,mr⟩,banks := backHeads s.banks a o v e ar or vr er el} =
    ({s with mode := .backLower,packed := ⟨.sep::ps,bs.reverse.map PackedCell.data++t⟩,modulus := ⟨[],rs.reverse++mr⟩, banks := backHeads s.banks [] [] [] [] (a.reverse++ar) (o.reverse++or) (v.reverse++vr) (e.reverse++er) (e.reverse++el)},[]) := by
  induction bs generalizing rs a o v e t mr ar or vr er el with
  | nil =>
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp hr
    obtain rfl : a = [] := List.length_eq_zero_iff.mp ha
    obtain rfl : o = [] := List.length_eq_zero_iff.mp ho
    obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    obtain rfl : e = [] := List.length_eq_zero_iff.mp he
    rfl
  | cons b bs ih =>
    cases rs with
    | nil => simp at hr
    | cons r rs =>
      cases a with
      | nil => simp at ha
      | cons av a =>
        cases o with
        | nil => simp at ho
        | cons ov o =>
          cases v with
          | nil => simp at hv
          | cons vv v =>
            cases e with
            | nil => simp at he
            | cons ev e =>
              rw [List.length_cons,execute.eq_2]
              change (let z := execute workTick (bs.length+1) ({s with mode := .backUpper,packed := ⟨bs.map PackedCell.data++(.sep::ps),.data b::t⟩,modulus := ⟨rs,r::mr⟩,banks := backHeads s.banks a o v e (av::ar) (ov::or) (vv::vr) (ev::er) (ev::el)} : Work); (z.1,[]++z.2)) = _
              rw [ih _ _ _ _ _ _ _ _ _ _ _ _ (by simpa using hr) (by simpa using ha)
                (by simpa using ho) (by simpa using hv) (by simpa using he)]
              simp [List.reverse_cons,List.append_assoc]

private theorem backLower (s : Work) (ps rs : List PackedCell) :
    execute workTick (ps.length+1) {s with mode := .backLower,packed := ⟨ps,rs⟩} =
      ({s with mode := .backExp,packed := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [workTick,nextWork,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem backExp (s : Work) (ps rs : List Bool) :
    execute workTick (ps.length+1) {s with mode := .backExp,banks := {s.banks with exponent := ⟨ps,rs⟩}} =
      ({s with mode := .ready,banks := {s.banks with exponent := ⟨[],ps.reverse++rs⟩}},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [workTick,nextWork,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

def cost (w n : Nat) : Nat := (w+1)+n+2+(n+1)+(w+2)+(n+1)

theorem cost_eq (n : Nat) : cost n n = 5*n+7 := by unfold cost; omega

private def preparedBanks (base rs : List Bool) : Banks :=
  let es := (subtractBits rs .first false).1
  ⟨⟨[],base⟩,⟨[],oneBits rs .first⟩,⟨[],List.replicate base.length false⟩,
    ⟨[],es⟩,⟨[],es.reverse⟩,blank.append,blank.multiplier,blank.left,blank.here⟩

/-- All input heads are restored. The upper coefficient is an occupied
word from the actual packed lane, while the MSB exponent and the two
arithmetic operands were physically written during the charged run. -/
theorem ingressLayout (g : Kept) (w b rs : List Bool)
    (hlen : b.length = rs.length) (hm : 2 ≤ represented id rs) :
    execute workTick (cost w.length b.length)
      ⟨.skipLower,g,⟨[],packet w++packet b⟩,⟨[],rs⟩,blank⟩ =
      (⟨.ready,g,⟨[],packet w++packet b⟩,⟨[],rs⟩,preparedBanks b rs⟩,[]) := by
  let s : Work := ⟨.skipLower,g,⟨[],[]⟩,⟨[],rs⟩,blank⟩
  let ps := w.reverse.map PackedCell.data
  let es := (subtractBits rs .first false).1
  let os := oneBits rs .first
  let zs := List.replicate b.length false
  let next := if b.isEmpty then DigitPos.first else if b.length=1 then .second else .later
  let fw := writeHeads blank b.reverse os.reverse zs es.reverse
  let bk := backHeads blank [] [] [] [] b os zs es es
  have hp : (packet w).reverse = .sep::ps := by
    simp [ps,packet,List.reverse_append,List.map_reverse]
  have hzl : zs.length = b.length := by simp [zs]
  have hs : (subtractBits rs .first false).2 = false := (subtractTwo rs hm).1
  have he : es.length = b.length := (subtract_length ..).trans hlen.symm
  have ho : os.length = b.length := (one_length ..).trans hlen.symm
  have ha := skipLower s w [] (packet b)
  simp only [List.append_nil,hp] at ha
  have hb := writeUpper s b rs .first false (.sep::ps) [] [] [] [] [] hlen
  have hh : execute workTick b.length
      ⟨.copy .first false,g,⟨.sep::ps,packet b⟩,⟨[],rs⟩,blank⟩ =
      (⟨.copy next false,g,⟨b.reverse.map PackedCell.data++(.sep::ps),[.sep]⟩,
        ⟨rs.reverse,[]⟩,fw⟩,[]) := by
    simpa only [s,hs,List.append_nil,es,os,fw,writeHeads,blank,next,following,List.reverse_replicate,zs] using hb
  have hc : execute workTick 2
      ⟨.copy next false,g,⟨b.reverse.map PackedCell.data++(.sep::ps),[.sep]⟩,⟨rs.reverse,[]⟩,fw⟩ =
      (⟨.backUpper,g,⟨b.reverse.map PackedCell.data++(.sep::ps),[.sep]⟩,⟨rs.reverse,[]⟩,fw⟩,[]) := rfl
  have hd := backUpper s b.reverse rs.reverse b.reverse os.reverse zs es.reverse ps [.sep] [] [] [] [] [] []
    (by simpa using hlen.symm) (by rfl) (by simpa using ho) (by simpa using hzl) (by simpa using he)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hd
  have hd' : execute workTick (b.length+1)
      ⟨.backUpper,g,⟨b.reverse.map PackedCell.data++(.sep::ps),[.sep]⟩,⟨rs.reverse,[]⟩,fw⟩ =
      (⟨.backLower,g,⟨.sep::ps,packet b⟩,⟨[],rs⟩,bk⟩,[]) := by
    simpa only [s,fw,bk,backHeads,writeHeads,blank,packet,zs,List.reverse_replicate] using hd
  have hf' : execute workTick (w.length+2)
      ⟨.backLower,g,⟨.sep::ps,packet b⟩,⟨[],rs⟩,bk⟩ =
      (⟨.backExp,g,⟨[],packet w++packet b⟩,⟨[],rs⟩,bk⟩,[]) := by
    have hl : (packet w).length = w.length+1 := by simp [packet]
    have hF := backLower ({s with banks := bk} : Work) (packet w).reverse (packet b)
    rw [List.length_reverse,hl,List.reverse_reverse,hp] at hF
    exact hF
  have hg := backExp ({s with packed := ⟨[],packet w++packet b⟩,banks := bk} : Work) es []
  simp only [he,List.append_nil] at hg
  unfold cost
  exact chain (chain (chain (chain (chain ha hh) hc) hd') hf') hg

def issue (s : Work) : PowerState :=
  .scan ⟨.abc,⟨s.banks.one,s.banks.zero,s.banks.append⟩,s.modulus,
    s.banks.multiplier,s.banks.left,s.banks.here⟩ s.banks.base s.banks.exponent

structure Preserved where
  kept : Kept
  packed : PackedHead
  scratch : WordHead

def preserve (s : Work) : Preserved := ⟨s.kept,s.packed,s.banks.scratch⟩

private theorem expAppend (a b : List Bool) (x : Nat) :
    exponentFold (a++b) x = exponentFold b (exponentFold a x) := by
  induction a generalizing x <;> simp [exponentFold, *]

theorem reverseExponent (b : List Bool) (x : Nat) :
    exponentFold b.reverse x = 2^b.length*x+represented id b := by
  induction b generalizing x with
  | nil => simp [exponentFold,represented]
  | cons u b ih =>
    simp [List.reverse_cons,expAppend,exponentFold,ih,represented,Nat.pow_succ]
    ring

private theorem canonicalOne (rs : List Bool) (h : rs ≠ []) :
    oneBits rs .first = canonicalBits rs.length 1 := by
  apply sameBits
  · rw [one_length,canonicalBits_length]
  · have hm : 0 < rs.length := List.length_pos_iff.mpr h
    have hp : 1 < 2^rs.length := Nat.one_lt_pow (by omega) (by decide)
    rw [one_value rs h,readCanonicalBits _ _ hp]

private theorem canonicalZero (n : Nat) : List.replicate n false = canonicalBits n 0 := by
  apply sameBits
  · simp [canonicalBits_length]
  · rw [readCanonicalBits _ _ (Nat.two_pow_pos _)]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,represented,bitN,ih]

private theorem frameEq (n p : Nat) (hp : p < 2^n) (hn : 1 < p) :
    (⟨.abc,⟨⟨[],canonicalBits n 1⟩,⟨[],canonicalBits n 0⟩,⟨[],[]⟩⟩,
      ⟨[],canonicalBits n p⟩,⟨[],[]⟩,[.start],[]⟩ : CycleFrame) =
      cycleFrameAt .abc n 1 0 p [] [] [] [] [] [] := by
  have h := encode_read n 1 0 p (by omega) (Nat.two_pow_pos _) hp
  have hy : (encode n 1 0 p).map Digit.y = canonicalBits n 0 := by
    apply sameBits
    · simp [canonicalBits_length,encode_length]
    · rw [represented_map,readCanonicalBits _ _ (Nat.two_pow_pos _)]
      exact h.2.1
  have hm : (encode n 1 0 p).map Digit.p = canonicalBits n p := by
    apply sameBits
    · simp [canonicalBits_length,encode_length]
    · rw [represented_map,readCanonicalBits _ _ hp]
      exact h.2.2
  simp [cycleFrameAt,issuePhysical,encoded_left,hy,hm,canonicalBits]

/-- The ready state is literally the existing executable power request.
The equality is proof-only: the transition does not call cycleFrameAt. -/
theorem prepared_issue (g : Kept) (w : List Bool) (n p b : Nat)
    (hp : p < 2^n) (h2 : 2 ≤ p) :
    let rs := canonicalBits n p
    let bs := canonicalBits n b
    let z : Work := ⟨.ready,g,⟨[],packet w++packet bs⟩,⟨[],rs⟩,preparedBanks bs rs⟩
    let e := (subtractBits rs .first false).1.reverse
    issue z = .scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) ⟨[],bs⟩ ⟨[],e⟩ ∧
      e.length = n ∧ exponentFold e 0 = p-2 := by
  have hL : (canonicalBits n p).length = n := canonicalBits_length _ _
  have hn : canonicalBits n p ≠ [] := by
    intro hz
    have he := readCanonicalBits n p hp
    rw [hz] at he
    simp [represented] at he
    omega
  have hr : 2 ≤ represented id (canonicalBits n p) := by rw [readCanonicalBits _ _ hp]; exact h2
  have hi := frameEq n p hp (by omega)
  refine ⟨?_,?_,?_⟩
  · change PowerState.scan _ _ _ = PowerState.scan _ _ _
    simp only [preparedBanks,blank,canonicalOne _ hn,hL,canonicalBits_length,canonicalZero]
    rw [hi]
  · simp only [List.length_reverse,subtract_length,hL]
  · rw [reverseExponent,Nat.mul_zero,Nat.zero_add,(subtractTwo _ hr).2,readCanonicalBits _ _ hp]

inductive State where
  | input (s : PublicMonicLinearOutputTape.State) (banks : Banks)
  | mounting (s : Work)
  | powering (fixed : Preserved) (s : PowerState)

def admitPrior (s : PublicMonicLinearOutputTape.State) (banks : Banks) : Option Work :=
  match s with
  | .linear g =>
    match g.mode with
    | .nonmonic => some ⟨.skipLower,⟨g.raw,g.degree,g.output⟩,g.packed,g.ruler,banks⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .input s banks =>
    match admitPrior s banks with
    | some a => (.mounting a,[])
    | none =>
      let r := PublicMonicLinearOutputTape.tick s
      (.input r.1 banks,r.2)
  | .mounting s =>
    match s.mode with
    | .ready => (.powering (preserve s) (issue s),[])
    | _ => (.mounting (nextWork s),[])
  | .powering fixed s =>
    let r := powerTick s
    (.powering fixed r.1,r.2)

def fromRaw (p : Nat) (src : List Bool) : State :=
  .input (PublicMonicLinearOutputTape.fromRaw p src) blank

private theorem prior_idle (s : PublicMonicLinearOutputTape.State) (z : Banks) {a : Work}
    (h : admitPrior s z = some a) (n : Nat) :
    execute PublicMonicLinearOutputTape.tick n s = (s,[]) := by
  have he : PublicMonicLinearOutputTape.tick s = (s,[]) := by
    cases s with
    | base => cases h
    | linear g =>
      unfold admitPrior at h
      cases hg : g.mode <;> simp [hg] at h
      simp only [PublicMonicLinearOutputTape.tick,PublicMonicLinearOutputTape.nextPort,hg]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enterPrior (s : PublicMonicLinearOutputTape.State) (z : Banks) (a : Work)
    (n : Nat) (h : admitPrior (execute PublicMonicLinearOutputTape.tick n s).1 z = some a) :
    ∃ j, j ≤ n+1 ∧ execute tick j (.input s z) =
      (.mounting a,(execute PublicMonicLinearOutputTape.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admitPrior s z with
    | some b =>
      rw [prior_idle s z e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,he⟩ := ih (PublicMonicLinearOutputTape.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,he]⟩

theorem unopened (s : PublicMonicLinearOutputTape.State) (z : Banks) (n : Nat)
    (h : admitPrior (execute PublicMonicLinearOutputTape.tick n s).1 z = none) :
    execute tick n (.input s z) =
      (let r := execute PublicMonicLinearOutputTape.tick n s; (.input r.1 z,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admitPrior s z with
    | some a =>
      rw [prior_idle s z e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

private theorem mount_stutter (s : Work) (h : s.mode = .ready) (n : Nat) :
    execute workTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,workTick,nextWork,h,ih,List.nil_append]

private theorem enterPower (s z : Work) (n : Nat) (h : execute workTick n s = (z,[]))
    (hz : z.mode = .ready) :
    ∃ j, j ≤ n+1 ∧ execute tick j (.mounting s) = (.powering (preserve z) (issue z),[]) := by
  induction n generalizing s with
  | zero =>
    change (s,([] : List Bool)) = (z,[]) at h
    have hs := congrArg Prod.fst h
    change s = z at hs
    subst s
    exact ⟨1,by omega,by simp [execute,tick,hz]⟩
  | succ n ih =>
    by_cases e : s.mode = .ready
    · rw [mount_stutter s e] at h
      have hs := congrArg Prod.fst h
      change s = z at hs
      subst s
      exact ⟨1,by omega,by simp [execute,tick,hz]⟩
    · have he : tick (.mounting s) = (.mounting (nextWork s),[]) := by
        cases hh : s.mode <;> simp [tick,hh] at e ⊢
      rw [execute.eq_2] at h
      change (let t := execute workTick n (nextWork s); (t.1,[]++t.2)) = _ at h
      simp only [List.nil_append,Prod.eta] at h
      obtain ⟨j,hj,E⟩ := ih (nextWork s) h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,he,E,List.nil_append]⟩

theorem powerLift (fixed : Preserved) (s : PowerState) (n : Nat) :
    execute tick n (.powering fixed s) = (let r := execute powerTick n s; (.powering fixed r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) : Nat := rawWidth p+1

theorem mountedWidth_fits (p : Nat) : p < 2^mountedWidth p := by
  unfold mountedWidth
  rw [Nat.pow_succ]
  have h : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

private theorem padValue (bs : List Bool) : represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

theorem padded_word (a : ZMod p) :
    rawWord a++[false] = canonicalBits (mountedWidth p) a.val := by
  apply sameBits
  · simp [rawWord,canonicalBits_length,mountedWidth]
  · have h : a.val < 2^rawWidth p := (ZMod.val_lt a).trans_le (Nat.le_pow_clog (by decide) p)
    have h' : a.val < 2^mountedWidth p := (ZMod.val_lt a).trans (mountedWidth_fits p)
    rw [padValue,rawWord,readCanonicalBits _ _ h,readCanonicalBits _ _ h']

/-- In characteristic two there is no nonzero nonmonic leading scalar.
The previous true monic path is not a request for this power stage. -/
theorem nonmonic_gt_two (a : ZMod p) (ha : a ≠ 0) (h₁ : a ≠ 1) : 2 < p := by
  have hp := (Fact.out : p.Prime).two_le
  by_contra! h
  have av := ZMod.val_lt a
  have av0 : a.val ≠ 0 := by
    intro he
    rw [ZMod.val_eq_zero] at he
    exact ha he
  have av1 : a.val = 1 := by omega
  have hv := congrArg (fun n : Nat => (n : ZMod p)) av1
  simp [h₁] at hv

def rawBudget (c b : ZMod p) : Nat :=
  PublicFirstBranchTape.budget (rawWidth p) (mountedWidth p) [rawWord c,rawWord b]+
    3+PublicMonicLinearOutputTape.nonmonicSteps (rawWord c) (rawWord b)+cost (mountedWidth p) (mountedWidth p)+2

private def rawKept (c b : ZMod p) : Kept :=
  ⟨⟨(PublicMonicLinearOutputTape.rawPair c b).reverse,[]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩

private def rawPacked (c b : ZMod p) : PackedHead :=
  ⟨[],packet (rawWord c++[false])++packet (rawWord b++[false])⟩

/-- Single physical clock: the actual previous raw nonmonic branch
enters the exact existing powering state on the same modulus. Neither
the exponent, base, 1, nor 0 was a supplied arithmetic word. -/
theorem raw_ready (c b : ZMod p) (hb : b ≠ 0) (h₁ : b ≠ 1) :
    ∃ e j, e.length = mountedWidth p ∧ exponentFold e 0 = p-2 ∧ j ≤ rawBudget c b ∧
      execute tick j (fromRaw p (PublicMonicLinearOutputTape.rawPair c b)) =
        (.powering ⟨rawKept c b,rawPacked c b,⟨[],e.reverse⟩⟩
          (.scan (cycleFrameAt .abc (mountedWidth p) 1 0 p [] [] [] [] [] [])
            ⟨[],canonicalBits (mountedWidth p) b.val⟩ ⟨[],e⟩),[]) := by
  let n := mountedWidth p
  let rs := canonicalBits n p
  let w := rawWord c++[false]
  let bs := canonicalBits n b.val
  let e := (subtractBits rs .first false).1.reverse
  let s := PublicMonicLinearOutputTape.fromRaw p (PublicMonicLinearOutputTape.rawPair c b)
  let a : Work := ⟨.skipLower,rawKept c b,rawPacked c b,⟨[],rs⟩,blank⟩
  let z : Work := ⟨.ready,rawKept c b,rawPacked c b,⟨[],rs⟩,preparedBanks bs rs⟩
  obtain ⟨t,ht,hr⟩ := PublicMonicLinearOutputTape.raw_nonmonic c b hb h₁
  have hm : 2 ≤ p := (nonmonic_gt_two b hb h₁).le
  have hs : admitPrior (execute PublicMonicLinearOutputTape.tick t s).1 blank = some a := by
    change admitPrior (execute PublicMonicLinearOutputTape.tick t
      (PublicMonicLinearOutputTape.fromRaw p (PublicMonicLinearOutputTape.rawPair c b))).1 blank = _
    rw [hr]
    rfl
  obtain ⟨i,hi,he⟩ := enterPrior s blank a t hs
  rw [show (execute PublicMonicLinearOutputTape.tick t s).2 = [] from congrArg Prod.snd hr] at he
  have htape := ingressLayout (rawKept c b) w bs rs
    ((canonicalBits_length _ _).trans (canonicalBits_length _ _).symm)
    (by rw [readCanonicalBits _ _ (mountedWidth_fits p)]; exact hm)
  have hPacked : rawPacked c b = ⟨[],packet w++packet bs⟩ := by
    unfold rawPacked w bs
    rw [← padded_word b]
  have hc : execute workTick (cost n n) a = (z,[]) := by
    have H : w.length = n := by simp [w,n,mountedWidth,rawWord,canonicalBits_length]
    rw [H,show bs.length = n from canonicalBits_length _ _] at htape
    rw [← hPacked] at htape
    exact htape
  obtain ⟨k,hk,hz⟩ := enterPower a z _ hc rfl
  have ⟨hI,hE,hP⟩ := prepared_issue (rawKept c b) w n p b.val (mountedWidth_fits p) hm
  have hEval : issue z =
      .scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) ⟨[],bs⟩ ⟨[],e⟩ := by
    simpa only [z,hPacked] using hI
  refine ⟨e,i+k,hE,hP,?_ ,?_⟩
  · simp only [rawBudget,n] at hi hk ⊢
    change t ≤ PublicFirstBranchTape.budget (rawWidth p) (mountedWidth p) [rawWord c,rawWord b]+3+
      PublicMonicLinearOutputTape.nonmonicSteps (rawWord c) (rawWord b) at ht
    omega
  · change execute tick (i+k) (.input s blank) = _
    rw [execute_add,he]
    change (let z := execute tick k (.mounting a); (z.1,[]++z.2)) = _
    rw [hz,hEval]
    simp [preserve,z,preparedBanks,e,n,bs]

theorem fermat_inverse (b : ZMod p) (hb : b ≠ 0) : b^(p-2) = b⁻¹ := by
  have hp := (Fact.out : p.Prime).two_le
  have he : b^(p-2)*b = 1 := by
    rw [← pow_succ,show p-2+1 = p-1 by omega,ZMod.pow_card_sub_one_eq_one hb]
  calc
    b^(p-2) = (b^(p-2)*b)*b⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hb,mul_one]
    _ = b⁻¹ := by rw [he,one_mul]

/-- The issued exponent is actually executed by the original power
controller; in the returned live role t0 its residue is precisely b⁻¹.
No claim about the subsequent a*b⁻¹ multiplication or formatter. -/
theorem raw_inverse (c b : ZMod p) (hb : b ≠ 0) (h₁ : b ≠ 1) :
    ∃ e t r out,
      exponentFold e 0 = p-2 ∧ t ≤ rawBudget c b + powerBudget (mountedWidth p) e ∧
      execute tick t (fromRaw p (PublicMonicLinearOutputTape.rawPair c b)) =
        (.powering ⟨rawKept c b,rawPacked c b,⟨[],e.reverse⟩⟩
          (.done r ⟨[],canonicalBits (mountedWidth p) b.val⟩ ⟨e.reverse,[]⟩),out) ∧
      (selectRoles r.roles r.tapes).t0.rest.length = mountedWidth p ∧
      (represented id (selectRoles r.roles r.tapes).t0.rest : ZMod p) = b⁻¹ := by
  let n := mountedWidth p
  obtain ⟨e,j,_,hExp,hj,hRun⟩ := raw_ready c b hb h₁
  obtain ⟨r,out,hr,hV,k,hk,hE⟩ := ResultReissue.square_and_multiply .abc n p b.val
    [] [] [] [] [] [] [] e (mountedWidth_fits p) (Fact.out : p.Prime).one_lt (ZMod.val_lt b)
  refine ⟨e,j+k,r,out,hExp,Nat.add_le_add hj hk,?_,hr,?_⟩
  · rw [execute_add,hRun]
    change (let z := execute tick k (.powering _ _); (z.1,[]++z.2)) = _
    rw [powerLift,hE]
    simp [n]
  · rw [hV,hExp,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val,fermat_inverse b hb]

end Field

/- The same finite modulus columns for a caller whose base already
occupies its own head. These aliases do not change the original loader. -/
namespace ModulusSeed

abbrev nextPos := following
abbrev firstSeed := seedHere
abbrev column := subColumn
abbrev subtract := subtractBits
abbrev ones := oneBits

@[simp] theorem subtract_nil (pos : DigitPos) (b : Bool) :
    subtract [] pos b = ([],b) := rfl

@[simp] theorem subtract_cons (r : Bool) (rs : List Bool) (pos : DigitPos) (b : Bool) :
    subtract (r::rs) pos b =
      let d := column pos r b
      let tail := subtract rs (nextPos pos) d.2
      (d.1::tail.1,tail.2) := rfl

@[simp] theorem ones_nil (pos : DigitPos) : ones [] pos = [] := rfl

@[simp] theorem ones_cons (r : Bool) (rs : List Bool) (pos : DigitPos) :
    ones (r::rs) pos = firstSeed pos::ones rs (nextPos pos) := rfl

theorem subtract_width (rs : List Bool) (pos : DigitPos) (b : Bool) :
    (subtract rs pos b).1.length = rs.length := subtract_length rs pos b

theorem ones_width (rs : List Bool) (pos : DigitPos) :
    (ones rs pos).length = rs.length := one_length rs pos

end ModulusSeed


/-- The ready row issues the actual operand heads. A bounded copy of its
right operand leaves that original head in the consumed position expected
by the multiplier, not at a fictitious fresh frontier. -/
theorem ready_right_operand (w : ResultReissue.Work) (b : Bool) (e : WordHead)
    (h : w.mode = .ready) (ruler : List Bool)
    (hlen : ruler.length = w.multiplier.rest.length) :
    let r := ResultReissue.issue w
    powerTick (.prepare w b e) = (.multiply (.boundary r) b w.base e,[]) ∧
      selectRoles r.roles r.tapes = ⟨w.zero,w.power,w.retired⟩ ∧
      r.modulus = w.modulus ∧
      execute radixWindowTick (2*ruler.length+2)
        ⟨.copy,r.multiplier,⟨[],ruler⟩,⟨[],[]⟩⟩ =
        (⟨.ready,⟨w.multiplier.rest.reverse ++ w.multiplier.past,[]⟩,
          ⟨[],ruler⟩,⟨[],w.multiplier.rest⟩⟩,[]) := by
  dsimp only
  refine ⟨by simp [powerTick,h],?_,rfl,?_⟩
  · change selectRoles w.priorRoles.next
      (issuePhysical w.priorRoles ⟨w.power,w.retired,w.zero⟩) = _
    rw [← rotate_issue w.priorRoles ⟨w.power,w.retired,w.zero⟩,select_issue]
  · have pad (xs : List Bool) : paddedWindow xs.length xs = xs := by
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        change b :: paddedWindow bs.length bs = b :: bs
        rw [ih]
    cases M : w.multiplier with
    | mk pre bs =>
      have Len : ruler.length = bs.length := by simpa only [M] using hlen
      simpa [ResultReissue.issue,M,Len,pad] using radixWindowRun ruler bs pre

end PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicPowerIngress
