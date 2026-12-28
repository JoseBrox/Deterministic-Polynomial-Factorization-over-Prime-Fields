import FactorizationAlgebra.PackedFieldProduct
import FactorizationAlgebra.PublicFactorOutputCodec
import Mathlib.Algebra.Polynomial.Reverse
import Lean.Elab.Tactic.Omega
import CSLibDenseOperandPack
import CSLibDenseMACPrefix

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

namespace ColdFirstRelay
open Turing

abbrev Row (N : Nat) := Fin N → Bool × Option Dir
abbrev Pair (N : Nat) := Bool → Fin N
abbrev SourceQ (k : Nat) (hk : 0 < k) :=
  PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase

private def localPair (v : Bool) : Fin 2 := if v then 1 else 0
private def hold (h : Fin N → Bool) : Row N := fun j => (h j, none)
private def put (r : Row N) (j : Fin N) (a : Bool × Option Dir) : Row N :=
  fun i => if i = j then a else r i
private def keepMove (h : Fin N → Bool) (r : Row N) (j : Fin N) (d : Dir) : Row N :=
  put r j (h j, some d)
private def movePair (h : Fin N → Bool) (r : Row N) (p : Pair N) (d : Dir) : Row N :=
  keepMove h (keepMove h r (p false) d) (p true) d
private def setPair (r : Row N) (p : Pair N) (occ data : Bool) (d : Dir) : Row N :=
  put (put r (p false) (occ, some d)) (p true) (data, some d)

/-- One lifted cold product, including its ordinary input and output tapes. -/
abbrev engineSpan (k : Nat) := residentDenseTapeCount k+2

/-- Three cold engines and 23 outer tapes: eight read-only field pairs,
    decoded A, one reversible coefficient, one spent high-record counter,
    and one wire-occupancy tape. -/
abbrev tapeCount (k : Nat) := 3*engineSpan k+23

/-- Actual outer field order after the reversed U field. -/
inductive Loan where
  | polynomialPreinversePrefix | integerReciprocalSeed | primeDivisor
  | slotWidth | productCount | outputWidth | coefficientWidth | radixPadding
  deriving DecidableEq, Fintype

private def loanIndex : Loan → Fin 8
  | .polynomialPreinversePrefix => 0
  | .integerReciprocalSeed => 1
  | .primeDivisor => 2
  | .slotWidth => 3
  | .productCount => 4
  | .outputWidth => 5
  | .coefficientWidth => 6
  | .radixPadding => 7

def engineAddress (k : Nat) (r : Fin 3) (i : Fin (engineSpan k)) :
    Fin (tapeCount k) :=
  ⟨r.val*engineSpan k+i.val, by
    have I := i.isLt
    fin_cases r <;> simp [tapeCount] <;> omega⟩

private def outerAddress (k : Nat) (i : Fin 23) : Fin (tapeCount k) :=
  ⟨3*engineSpan k+i.val, by
    have I := i.isLt
    change 3*engineSpan k+i.val < 3*engineSpan k+23
    omega⟩

private def bitOffset (v : Bool) : Nat := if v then 1 else 0
def loanAtIndex (k : Nat) (i : Fin 8) (v : Bool) : Fin (tapeCount k) :=
  outerAddress k ⟨2*i.val+bitOffset v, by
    have I := i.isLt
    cases v <;> simp [bitOffset] <;> omega⟩

/-- Hardware address of a read-only setup loan, not an assertion that
    any old caller already supplied its required contents or fence. -/
def loanAddress (k : Nat) (i : Loan) (v : Bool) : Fin (tapeCount k) :=
  loanAtIndex k (loanIndex i) v

def dividendAddress (k : Nat) (v : Bool) : Fin (tapeCount k) :=
  outerAddress k ⟨16+bitOffset v, by cases v <;> decide⟩

def temporaryAddress (k : Nat) (v : Bool) : Fin (tapeCount k) :=
  outerAddress k ⟨18+bitOffset v, by cases v <;> decide⟩

def highMarksAddress (k : Nat) (v : Bool) : Fin (tapeCount k) :=
  outerAddress k ⟨20+bitOffset v, by cases v <;> decide⟩

def wireMarksAddress (k : Nat) : Fin (tapeCount k) := outerAddress k 22

/-- Different engine ranges do not share an address. This is a fixed
    layout fact, not a generic assertion about user-supplied selectors. -/
theorem engineAddress_ne_of_engine_ne {k : Nat} {r r' : Fin 3}
    (H : r ≠ r') (i j : Fin (engineSpan k)) :
    engineAddress k r i ≠ engineAddress k r' j := by
  intro E
  have K := congrArg Fin.val E
  have I := i.isLt
  have J := j.isLt
  fin_cases r <;> fin_cases r' <;>
    first | exact H rfl | (simp [engineAddress] at K; omega)

private theorem engineAddress_ne_outer (k : Nat) (r : Fin 3)
    (i : Fin (engineSpan k)) (j : Fin 23) :
    engineAddress k r i ≠ outerAddress k j := by
  intro E
  have K := congrArg Fin.val E
  have I := i.isLt
  fin_cases r <;> simp [engineAddress,outerAddress] at K <;> omega

private theorem outerAddress_injective (k : Nat) : Function.Injective (outerAddress k) := by
  intro i j E
  have K := congrArg Fin.val E
  apply Fin.ext
  change 3*engineSpan k+i.val=3*engineSpan k+j.val at K
  omega

/-- All three complete engines and every distinct outer slot are
    formally mapped by the same injective canonical hardware layout. -/
def canonicalAddress (k : Nat) :
    (Fin 3 × Fin (engineSpan k)) ⊕ Fin 23 → Fin (tapeCount k)
  | .inl (r,i) => engineAddress k r i
  | .inr j => outerAddress k j

theorem canonicalAddress_injective (k : Nat) : Function.Injective (canonicalAddress k) := by
  intro x y E
  rcases x with ⟨r,i⟩ | u <;> rcases y with ⟨s,j⟩ | v
  · have H : r=s := by
      by_contra H
      exact engineAddress_ne_of_engine_ne H i j E
    subst s
    have I : i=j := by
      have K := congrArg Fin.val E
      change r.val*engineSpan k+i.val=r.val*engineSpan k+j.val at K
      apply Fin.ext
      omega
    subst j
    rfl
  · exact False.elim (engineAddress_ne_outer k r i v E)
  · exact False.elim (engineAddress_ne_outer k s j u E.symm)
  · exact congrArg Sum.inr (outerAddress_injective k E)

private theorem loanAtIndex_ne_of_role_ne (k : Nat) (i j : Fin 8)
    (v w : Bool) (H : i ≠ j ∨ v ≠ w) :
    loanAtIndex k i v ≠ loanAtIndex k j w := by
  intro E
  have K := congrArg Fin.val E
  change 3*engineSpan k+(2*i.val+bitOffset v)=
    3*engineSpan k+(2*j.val+bitOffset w) at K
  cases v <;> cases w <;>
    simp [bitOffset] at K <;>
    rcases H with H|H <;>
    first | exact H rfl | apply H; apply Fin.ext; omega | omega

private theorem wireMark_ne_loan (k : Nat) (i : Fin 8) (v : Bool) :
    wireMarksAddress k ≠ loanAtIndex k i v := by
  intro E
  have K := congrArg Fin.val E
  have I := i.isLt
  change 3*engineSpan k+22=3*engineSpan k+(2*i.val+bitOffset v) at K
  cases v <;> simp [bitOffset] at K <;> omega

private def engineSelect (k : Nat) (r : Fin 3) (j : Fin (tapeCount k)) :
    Option (Fin (engineSpan k)) :=
  if H : r.val*engineSpan k≤j.val ∧ j.val<r.val*engineSpan k+engineSpan k then
    some ⟨j.val-r.val*engineSpan k,by omega⟩
  else none

private def engine (k : Nat) (r : Fin 3) :
    ResidentTapeLanes (engineSpan k) (tapeCount k) where
  address := engineAddress k r
  select := engineSelect k r
  selected i := by
    have I := i.isLt
    have H : r.val*engineSpan k≤(engineAddress k r i).val ∧
        (engineAddress k r i).val<r.val*engineSpan k+engineSpan k := by
      change r.val*engineSpan k≤r.val*engineSpan k+i.val ∧
        r.val*engineSpan k+i.val<r.val*engineSpan k+engineSpan k
      omega
    unfold engineSelect
    rw [dite_eq_left H]
    apply congrArg some
    apply Fin.ext
    change r.val*engineSpan k+i.val-r.val*engineSpan k=i.val
    omega
  exactSelect j i E := by
    by_cases H : r.val*engineSpan k≤j.val ∧ j.val<r.val*engineSpan k+engineSpan k
    · have C : (⟨j.val-r.val*engineSpan k,by omega⟩ : Fin (engineSpan k))=i := by
        simpa only [engineSelect,dite_eq_left H,Option.some.injEq] using E
      have K := congrArg Fin.val C
      change j.val-r.val*engineSpan k=i.val at K
      apply Fin.ext
      change r.val*engineSpan k+i.val=j.val
      omega
    · simp [engineSelect,H] at E

private def selectThree (a b c j : Fin N) : Option (Fin 3) :=
  if j=a then some 0 else if j=b then some 1 else if j=c then some 2 else none

private def three (a b c : Fin N) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ResidentTapeLanes 3 N where
  address := ![a,b,c]
  select := selectThree a b c
  selected i := by
    fin_cases i <;> simp [selectThree,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  exactSelect j i E := by
    by_cases A : j=a
    · have K : (0 : Fin 3)=i := by simpa [selectThree,A] using E
      subst i
      exact A.symm
    · by_cases B : j=b
      · have K : (1 : Fin 3)=i := by
          rw [selectThree,ite_eq_right A,ite_eq_left B] at E
          exact Option.some.inj E
        subst i
        exact B.symm
      · by_cases C : j=c
        · have K : (2 : Fin 3)=i := by
            rw [selectThree,ite_eq_right A,ite_eq_right B,ite_eq_left C] at E
            exact Option.some.inj E
          subst i
          exact C.symm
        · simp [selectThree,A,B,C] at E

private def decoder (k : Nat) : ResidentTapeLanes 3 (tapeCount k) :=
  three (engineAddress k 0 0) (dividendAddress k false) (dividendAddress k true)
    (engineAddress_ne_outer k 0 0 _) (engineAddress_ne_outer k 0 0 _)
    (by
      intro E
      have K := congrArg Fin.val E
      change 3*engineSpan k+16=3*engineSpan k+17 at K
      omega)

private def appender (k : Nat) (i : Fin 8) : ResidentTapeLanes 3 (tapeCount k) :=
  three (engineAddress k 1 1) (loanAtIndex k i false) (loanAtIndex k i true)
    (engineAddress_ne_outer k 1 1 _) (engineAddress_ne_outer k 1 1 _)
    (loanAtIndex_ne_of_role_ne k i i false true (Or.inr (by decide)))

set_option maxHeartbeats 2000000 in
/-- Private controller subschema. Only the canonical static instance is
    passed to the public machine. -/
private structure Ports (k N : Nat) where
  C0 : ResidentTapeLanes (engineSpan k) N
  C1 : ResidentTapeLanes (engineSpan k) N
  C2 : ResidentTapeLanes (engineSpan k) N
  decode : ResidentTapeLanes 3 N
  append : Fin 8 → ResidentTapeLanes 3 N
  a : Pair N
  tmp : Pair N
  highMarks : Pair N
  wmark : Fin N

private def fixedPorts (k : Nat) : Ports k (tapeCount k) where
  C0 := engine k 0
  C1 := engine k 1
  C2 := engine k 2
  decode := decoder k
  append := appender k
  a := dividendAddress k
  tmp := temporaryAddress k
  highMarks := highMarksAddress k
  wmark := wireMarksAddress k

private def last (P : Ports k N) (i : Fin 8) (v : Bool) : Fin N :=
  (P.append i).address (localPair v).succ
private def wd (P : Ports k N) : Pair N := last P (loanIndex .coefficientWidth)
private def wire (P : Ports k N) : Fin N := P.C1.address 1

private def byte (P : Ports k N) (r : Row N) (b : Bool) : Row N :=
  put (put r (wire P) (b, some .right)) P.wmark (true, some .right)
private def seekWire (P : Ports k N) (h : Fin N → Bool) (d : Dir) : Row N :=
  keepMove h (keepMove h (hold h) (wire P) d) P.wmark d

-- No arithmetic: these two local machines start directly in the old
-- field load/forward-drain controls, never in the dummy Unit control.
private def noCore : FixedBitMultitape Unit 2 where
  controlFinite := inferInstance
  transition := fun _ _ => none
private def oneField :=
  prepackedMultitape noCore () (fun (_ : Fin 1) => localPair)
private def oldForward := prepackedOutputMultitape noCore localPair

inductive Mid where
  | seekA | record | take | popStart | popTag | popBit | delimiter
  | field (i : Fin 8) (digit : Bool)
  | restoreStart (i : Fin 8) | restore (i : Fin 8)
  | wireStart | wireLeft | issue
  deriving DecidableEq, Fintype

abbrev LoadQ := PrepackedControl 1 Unit
abbrev Phase (k : Nat) (hk : 0<k) := SourceQ k hk ⊕ ((LoadQ ⊕ Mid) ⊕ SourceQ k hk)

private def loadTag {hk : 0<k} (r : LoadQ) : Phase k hk := .inr (.inl (.inl r))
private def midTag {hk : 0<k} (r : Mid) : Phase k hk := .inr (.inl (.inr r))
private def cold1Tag {hk : 0<k} (r : SourceQ k hk) : Phase k hk := .inr (.inr r)

/-- Run an existing drain tag/digit row, preserving earlier arbitrary
    wire cells. The old .back transition is not executed. Instead stamp
    this last emitted delimiter with occupancy and leave its right fence. -/
private def appendForward (P : Ports k N) (i : Fin 8) (digit : Bool)
    (h : Fin N → Bool) : Option (Mid × Row N) := do
  if h P.wmark then none else
    let A := residentTapeMachine (P.append i) oldForward
    let (q,r) ← A.transition (.inr (if digit then .digit else .tag)) h
    match q with
    | .inr .digit => some (.field i true, put r P.wmark (true,some .right))
    | .inr .tag => some (.field i false, put r P.wmark (true,some .right))
    | .inr .back =>
        some (.restoreStart i, byte P r (r (wire P)).1)
    | _ => none

private def advanceMid (P : Ports k N) (q : Mid) (h : Fin N → Bool) :
    Option (Mid × Row N) :=
  let idle := hold h
  let rhs := wd P
  match q with
  | .seekA =>
    if h (P.a false) then some (.seekA,movePair h idle P.a .right)
    else if h (P.highMarks false) && h (P.highMarks true) && h (rhs false) then
      some (.record,movePair h idle P.a .left)
    else none
  | .record =>
    if h (P.highMarks false) then
      if h (P.highMarks true) then some (.take,movePair h idle P.highMarks .right)
      else none
    else some (.delimiter,idle)
  | .take =>
    if h (rhs false) then
      if h (P.a false) && !(h (P.tmp false)) then
        some (.take,setPair (movePair h (movePair h idle P.a .left) rhs .right)
          P.tmp true (h (P.a true)) .right)
      else none
    else some (.popStart,idle)
  | .popStart =>
    some (.popTag, movePair h (movePair h idle rhs .left) P.tmp .left)
  | .popTag =>
    if h (P.tmp false) then
      if h (rhs false) && !(h P.wmark) then some (.popBit,byte P idle true) else none
    else if h (rhs false) then none
    else some (.record,movePair h (movePair h idle rhs .right) P.tmp .right)
  | .popBit =>
    if h P.wmark then none
    else some (.popTag,setPair (movePair h (byte P idle (h (P.tmp true))) rhs .left)
      P.tmp false false .left)
  | .delimiter =>
    if h P.wmark then none else some (.field 0 false,byte P idle false)
  | .field i digit => appendForward P i digit h
  | .restoreStart i => some (.restore i,movePair h idle (last P i) .left)
  | .restore i =>
    if h (last P i false) then some (.restore i,movePair h idle (last P i) .left)
    else
      let q := if H : i.val+1 < 8 then Mid.field ⟨i.val+1,H⟩ false else .wireStart
      some (q,movePair h idle (last P i) .right)
  | .wireStart => some (.wireLeft,seekWire P h .left)
  | .wireLeft =>
    if h P.wmark then some (.wireLeft,seekWire P h .left)
    else some (.issue,seekWire P h .right)
  | .issue => none

/-- Proof-side carrier for the actual relay rows. -/
private def recordMachine (P : Ports k N) : FixedBitMultitape Mid N :=
  ⟨inferInstance,advanceMid P⟩

private def recordApply (a : Bool × Option Dir) (t : Tape Bool) : Tape Bool :=
  let w := t.write a.1
  match a.2 with | none => w | some d => w.move d

private theorem fieldStepOfRow (A : FixedBitMultitape Mid N) (b : Fin N → Tape Bool)
    (p q : Mid) (r : Row N)
    (E : A.transition p (fun j => (b j).head)=some (q,r)) :
    A.step (p,b)=some (q,fun j => recordApply (r j) (b j)) := by
  change (A.transition p (fun j => (b j).head)).map _=_
  rw [E]
  rfl

private theorem recordStepOfRow (P : Ports k N) (b : Fin N → Tape Bool) (p q : Mid) (r : Row N)
    (E : advanceMid P p (fun j => (b j).head)=some (q,r)) :
    (recordMachine P).step (p,b)=some (q,fun j => recordApply (r j) (b j)) :=
  fieldStepOfRow (recordMachine P) b p q r E

private theorem recordWordHead (p r : List Bool) (v : Bool) :
    (prepackedWordTape p r v).head=(r.map (fun x => wordBitCode x v)).headI := by
  simp only [prepackedWordTape,Tape.mk₂,Tape.mk'_head,ListBlank.head_mk]

private theorem recordWordLeft (p r : List Bool) (x v : Bool) :
    (prepackedWordTape (x::p) r v).move .left=prepackedWordTape p (x::r) v := by
  simp only [prepackedWordTape,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem recordWordRight (p r : List Bool) (x v : Bool) :
    (prepackedWordTape p (x::r) v).move .right=prepackedWordTape (x::p) r v := by
  simp only [prepackedWordTape,Tape.mk₂,List.map_cons,Tape.move_right_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem recordWordAppend (p : List Bool) (x v : Bool) :
    ((prepackedWordTape p [] v).write (wordBitCode x v)).move .right=
      prepackedWordTape (x::p) [] v := by
  simp only [prepackedWordTape,List.map_cons,List.map_nil,Tape.mk₂,Tape.mk',
    Tape.write,Tape.move,ListBlank.cons_mk]
  rfl

private def takePair (P : Ports k N) (i : Fin 3) : Pair N :=
  (![P.a,wd P,P.tmp] : Fin 3 → Pair N) i

private abbrev TakeDisjoint (P : Ports k N) :=
  Function.Injective (fun a : Fin 3 × Bool => takePair P a.1 a.2)

private def takePark (P : Ports k N) (b t : Fin N → Tape Bool) : Prop :=
  ∀ j, (∀ (i : Fin 3) (v : Bool), j≠takePair P i v) → t j=b j

/-- `todo` is listed in the physically read (high-to-low) order.
Even with `todo=[]`, A can be on an occupied bit in `lo`. Only the
width ruler is tested at the .take-to-.popStart gate. -/
private structure TakeView {k N : Nat} (P : Ports k N) (b : Fin N → Tape Bool)
    (todo lo hi wp wr tmp : List Bool) : Prop where
  source : ∀ v, b (takePair P 0 v)=(prepackedWordTape (todo++lo) hi v).move .left
  width : ∀ v, b (takePair P 1 v)=prepackedWordTape wp wr v
  scratch : ∀ v, b (takePair P 2 v)=prepackedWordTape tmp [] v

private theorem advanceMid_take_bit (P : Ports k N) (apart : TakeDisjoint P)
    (b : Fin N → Tape Bool) (x r : Bool) (xs lo hi wp wr tmp : List Bool)
    (V : TakeView P b (x::xs) lo hi wp (r::wr) tmp) :
    ∃ b', (recordMachine P).step (.take,b)=some (.take,b') ∧
      TakeView P b' xs lo (x::hi) (r::wp) wr (x::tmp) ∧ takePark P b b' := by
  let h : Fin N → Bool := fun j => (b j).head
  have HA (v : Bool) : h (takePair P 0 v)=wordBitCode x v := by
    simp only [h,V.source,List.cons_append,recordWordLeft,recordWordHead,List.map_cons,List.headI_cons]
  have HW : h (wd P false)=true := by
    change (b (takePair P 1 false)).head=true
    rw [V.width,recordWordHead]
    rfl
  have HT : h (P.tmp false)=false := by
    change (b (takePair P 2 false)).head=false
    rw [V.scratch,recordWordHead]
    rfl
  let row : Row N := setPair (movePair h (movePair h (hold h) (takePair P 0) .left)
    (takePair P 1) .right) (takePair P 2) true x .right
  have Edge : advanceMid P .take h=some (.take,row) := by
    have D : h (P.a false)=true := HA false
    have X : h (P.a true)=x := HA true
    simp only [advanceMid,HW,D,X,HT,Bool.not_false,Bool.and_self,ite_true]
    rfl
  have Addr (i j : Fin 3) (v u : Bool) :
      takePair P i v=takePair P j u ↔ i=j ∧ v=u := by
    constructor
    · intro E
      have H : (i,v)=(j,u) := apart E
      exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have RowAt (i : Fin 3) (v : Bool) :
      row (takePair P i v)=((if i=2 then wordBitCode x v else h (takePair P i v)),
        some (if i=0 then .left else .right)) := by
    fin_cases i <;> cases v <;> simp [row,movePair,keepMove,setPair,put,Addr,wordBitCode]
  let b' := fun j => recordApply (row j) (b j)
  refine ⟨b',recordStepOfRow P b .take .take row Edge,⟨?_,?_,?_⟩,?_⟩
  · intro v
    change recordApply (row (takePair P 0 v)) (b (takePair P 0 v))=_
    have Q : row (takePair P 0 v)=(h (takePair P 0 v),some .left) := by
      simpa using RowAt 0 v
    rw [Q]
    simp only [recordApply,h,V.source,Tape.write_self,List.cons_append,recordWordLeft]
  · intro v
    change recordApply (row (takePair P 1 v)) (b (takePair P 1 v))=_
    have Q : row (takePair P 1 v)=(h (takePair P 1 v),some .right) := by
      simpa using RowAt 1 v
    rw [Q]
    simp only [recordApply,h,V.width,Tape.write_self,recordWordRight]
  · intro v
    change recordApply (row (takePair P 2 v)) (b (takePair P 2 v))=_
    rw [RowAt,V.scratch]
    exact recordWordAppend tmp x v
  · intro j J
    change recordApply (row j) (b j)=b j
    have R : row j=(h j,none) := by
      simp [row,movePair,keepMove,setPair,put,hold,J]
    rw [R]
    exact Tape.write_self _

private theorem advanceMid_take_empty (P : Ports k N) (b : Fin N → Tape Bool)
    (wp : List Bool) (W : ∀ v, b (takePair P 1 v)=prepackedWordTape wp [] v) :
    (recordMachine P).step (.take,b)=some (.popStart,b) := by
  let h : Fin N → Bool := fun j => (b j).head
  have F : h (wd P false)=false := by
    change (b (takePair P 1 false)).head=false
    rw [W,recordWordHead]
    rfl
  have E : advanceMid P .take h=some (.popStart,hold h) := by
    simp only [advanceMid,F,Bool.false_eq_true,ite_false]
  rw [recordStepOfRow P b .take .popStart (hold h) E]
  exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self (b j)))

/-- Consume exactly the occupied ruler interval, then pay the actual
stationary gate to .popStart. The scratch past and the upper A history
receive the same bits in low-first order. No pop (including its initial
left turn) is executed by this theorem. -/
private theorem advanceMid_take_exact (P : Ports k N) (apart : TakeDisjoint P)
    (b : Fin N → Tape Bool) (xs lo hi wp wr tmp : List Bool)
    (L : wr.length=xs.length) (V : TakeView P b xs lo hi wp wr tmp) :
    ∃ out, (recordMachine P).run (xs.length+1) (.take,b)=(.popStart,out) ∧
      TakeView P out [] lo (xs.reverse++hi) (wr.reverse++wp) [] (xs.reverse++tmp) ∧
      takePark P b out ∧
      ∀ j<xs.length+1, (recordMachine P).step ((recordMachine P).run j (.take,b))≠none := by
  induction xs generalizing b hi wp wr tmp with
  | nil =>
    have E : wr=[] := List.length_eq_zero_iff.mp L
    subst wr
    have S := advanceMid_take_empty P b wp V.width
    refine ⟨b,?_,V,fun _ _ => rfl,?_⟩
    · simp only [List.length_nil,FixedBitMultitape.run,FixedBitMultitape.advance,S,Option.getD_some]
    · intro j J
      have Z : j=0 := by simpa only [List.length_nil,Nat.zero_add,Nat.lt_one_iff] using J
      subst j
      change (recordMachine P).step (.take,b)≠none
      rw [S]
      intro Q
      cases Q
  | cons x xs ih =>
    cases wr with
    | nil => simp at L
    | cons r wr =>
      have Eq : wr.length=xs.length := Nat.succ.inj L
      obtain ⟨b',Step,Next,Keep⟩ := advanceMid_take_bit P apart b x r xs lo hi wp wr tmp V
      obtain ⟨out,Run,Read,Frame,Live⟩ := ih b' (x::hi) (r::wp) wr (x::tmp) Eq Next
      refine ⟨out,?_,?_,fun j J => (Frame j J).trans (Keep j J),?_⟩
      · change (recordMachine P).run (xs.length+1) ((recordMachine P).advance (.take,b))=_
        simpa only [FixedBitMultitape.advance,Step,Option.getD_some] using Run
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Read
      · intro j J
        cases j with
        | zero =>
          change (recordMachine P).step (.take,b)≠none
          rw [Step]
          intro Q
          cases Q
        | succ j =>
          have Pj : j<xs.length+1 := Nat.lt_of_succ_lt_succ J
          change (recordMachine P).step ((recordMachine P).run j
            ((recordMachine P).advance (.take,b)))≠none
          simpa only [FixedBitMultitape.advance,Step,Option.getD_some] using Live j Pj

private def takeOuter (a : Fin 3 × Bool) : Fin 23 :=
  (![if a.2 then 17 else 16,if a.2 then 13 else 12,if a.2 then 19 else 18] : Fin 3 → Fin 23) a.1

private theorem fixedTakeDisjoint (k : Nat) : TakeDisjoint (fixedPorts k) := by
  have A (a : Fin 3 × Bool) : takePair (fixedPorts k) a.1 a.2=outerAddress k (takeOuter a) := by
    rcases a with ⟨i,v⟩
    fin_cases i <;> cases v <;> rfl
  intro i j E
  apply (show Function.Injective takeOuter by decide)
  exact outerAddress_injective k ((A i).symm.trans (E.trans (A j)))

-- Insert in ColdFirstRelay after Tape Refinement's shared record helpers.
-- Source-only draft on 07a5707 / ac26526… . No pre-popStart turn here.

private structure RecordPopApart (P : Ports k N) : Prop where
  widthSides : wd P false ≠ wd P true
  tmpSides : P.tmp false ≠ P.tmp true
  widthTmp : ∀ a b, wd P a ≠ P.tmp b
  widthWire : ∀ a, wd P a ≠ wire P
  widthMark : ∀ a, wd P a ≠ P.wmark
  tmpWire : ∀ a, P.tmp a ≠ wire P
  tmpMark : ∀ a, P.tmp a ≠ P.wmark
  wireMark : wire P ≠ P.wmark

private structure RecordPopView (P : Ports k N) (b : Fin N → Tape Bool)
    (wl wr xs wp mp : List Bool) : Prop where
  width : ∀ v, b (wd P v) = (prepackedWordTape wl wr v).move .left
  tmp : ∀ v, b (P.tmp v) = (prepackedWordTape xs [] v).move .left
  data : b (wire P) = Tape.mk₂ wp []
  marks : b P.wmark = Tape.mk₂ mp []

private def recordPopFrame (P : Ports k N) (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, (∀ v, j ≠ wd P v) → (∀ v, j ≠ P.tmp v) →
    j ≠ wire P → j ≠ P.wmark → z j = b j

private theorem recordPopFrame_trans {P : Ports k N} {a b c : Fin N → Tape Bool}
    (A : recordPopFrame P a b) (B : recordPopFrame P b c) :
    recordPopFrame P a c :=
  fun i W T D M => (B i W T D M).trans (A i W T D M)

private theorem recordPopAppend (p : List Bool) (x : Bool) :
    ((Tape.mk₂ p []).write x).move .right = Tape.mk₂ (x::p) [] := by
  simp only [Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk]
  rfl

private theorem recordPopErase (xs : List Bool) (x v : Bool) :
    ((prepackedWordTape xs [x] v).write false).move .left =
      (prepackedWordTape xs [] v).move .left := by
  rfl

private theorem recordPopByte (P : Ports k N) (D : RecordPopApart P)
    (b : Fin N → Tape Bool) (wl wr xs wp mp : List Bool) (x : Bool)
    (B : RecordPopView P b wl wr xs wp mp) :
    let h := fun j => (b j).head
    let out := fun j => recordApply (byte P (hold h) x j) (b j)
    RecordPopView P out wl wr xs (x::wp) (true::mp) ∧
      recordPopFrame P b out := by
  dsimp only
  let h := fun j => (b j).head
  let r := byte P (hold h) x
  let out := fun j => recordApply (r j) (b j)
  have Keep (j : Fin N) (W : j ≠ wire P) (M : j ≠ P.wmark) : out j = b j := by
    have H : r j = (h j,none) := by simp [r,byte,put,W,M,hold]
    change recordApply (r j) (b j)=b j
    rw [H]
    exact Tape.write_self _
  change RecordPopView P out wl wr xs (x::wp) (true::mp) ∧ recordPopFrame P b out
  refine ⟨⟨?_,?_,?_,?_⟩,fun j _ _ W M => Keep j W M⟩
  · intro v
    exact (Keep _ (D.widthWire v) (D.widthMark v)).trans (B.width v)
  · intro v
    exact (Keep _ (D.tmpWire v) (D.tmpMark v)).trans (B.tmp v)
  · have H : r (wire P)=(x,some .right) := by simp [r,byte,put,D.wireMark]
    change recordApply (r (wire P)) (b (wire P))=_
    rw [H,B.data]
    exact recordPopAppend wp x
  · have H : r P.wmark=(true,some .right) := by simp [r,byte,put]
    change recordApply (r P.wmark) (b P.wmark)=_
    rw [H,B.marks]
    exact recordPopAppend mp true

/-- The two original transitions, including both paid wire writes.
The X coefficient bit is read from the actual temporary data lane. -/
private theorem recordPopPair (P : Ports k N) (D : RecordPopApart P)
    (b : Fin N → Tape Bool) (wl wr xs wp mp : List Bool) (r x : Bool)
    (B : RecordPopView P b (r::wl) wr (x::xs) wp mp) :
    ∃ b₁ b₂,
      (recordMachine P).step (.popTag,b)=some (.popBit,b₁) ∧
      (recordMachine P).step (.popBit,b₁)=some (.popTag,b₂) ∧
      RecordPopView P b₂ wl (r::wr) xs (x::true::wp) (true::true::mp) ∧
      recordPopFrame P b b₂ := by
  let h := fun i => (b i).head
  let row₁ := byte P (hold h) true
  let b₁ := fun i => recordApply (row₁ i) (b i)
  have WH : h (wd P false)=true := by
    change (b (wd P false)).head=true
    rw [B.width,recordWordLeft,recordWordHead]; rfl
  have TH : h (P.tmp false)=true := by
    change (b (P.tmp false)).head=true
    rw [B.tmp,recordWordLeft,recordWordHead]; rfl
  have MH : h P.wmark=false := by
    change (b P.wmark).head=false
    rw [B.marks]; rfl
  have R₁ : advanceMid P .popTag h=some (.popBit,row₁) := by
    simp [advanceMid,WH,TH,MH,row₁]
  obtain ⟨B₁,F₁⟩ := recordPopByte P D b (r::wl) wr (x::xs) wp mp true B
  change RecordPopView P b₁ (r::wl) wr (x::xs) (true::wp) (true::mp) at B₁
  change recordPopFrame P b b₁ at F₁
  let h₁ := fun i => (b₁ i).head
  have X : h₁ (P.tmp true)=x := by
    change (b₁ (P.tmp true)).head=x
    rw [B₁.tmp,recordWordLeft,recordWordHead]; rfl
  have M₁ : h₁ P.wmark=false := by
    change (b₁ P.wmark).head=false
    rw [B₁.marks]; rfl
  let row₂ := setPair (movePair h₁ (byte P (hold h₁) x) (wd P) .left)
    P.tmp false false .left
  let b₂ := fun i => recordApply (row₂ i) (b₁ i)
  have R₂ : advanceMid P .popBit h₁=some (.popTag,row₂) := by
    simp [advanceMid,M₁,X,row₂]
  have F₂ : recordPopFrame P b₁ b₂ := by
    intro i W T S M
    have H : row₂ i=(h₁ i,none) := by
      simp [row₂,setPair,movePair,keepMove,byte,put,hold,W,T,S,M]
    change recordApply (row₂ i) (b₁ i)=b₁ i
    rw [H]
    exact Tape.write_self _
  refine ⟨b₁,b₂,recordStepOfRow P b .popTag .popBit row₁ R₁,
    recordStepOfRow P b₁ .popBit .popTag row₂ R₂,?_,recordPopFrame_trans F₁ F₂⟩
  constructor
  · intro v
    have H : row₂ (wd P v)=(h₁ (wd P v),some .left) := by
      cases v <;> simp [row₂,setPair,movePair,keepMove,put,D.widthTmp,
        D.widthSides]
    change recordApply (row₂ (wd P v)) (b₁ (wd P v))=_
    rw [H]
    change ((b₁ (wd P v)).write (b₁ (wd P v)).head).move .left=_
    rw [Tape.write_self,B₁.width,recordWordLeft]
  · intro v
    have H : row₂ (P.tmp v)=(false,some .left) := by
      cases v <;> simp [row₂,setPair,put,D.tmpSides]
    change recordApply (row₂ (P.tmp v)) (b₁ (P.tmp v))=_
    rw [H]
    change ((b₁ (P.tmp v)).write false).move .left=_
    rw [B₁.tmp,recordWordLeft]; exact recordPopErase xs x v
  · have H : row₂ (wire P)=(x,some .right) := by
      simp [row₂,setPair,movePair,keepMove,put,byte,
        Ne.symm (D.tmpWire false),Ne.symm (D.tmpWire true),
        Ne.symm (D.widthWire false),Ne.symm (D.widthWire true),D.wireMark]
    change recordApply (row₂ (wire P)) (b₁ (wire P))=_
    rw [H,B₁.data]; exact recordPopAppend (true::wp) x
  · have H : row₂ P.wmark=(true,some .right) := by
      simp [row₂,setPair,movePair,keepMove,put,byte,
        Ne.symm (D.tmpMark false),Ne.symm (D.tmpMark true),
        Ne.symm (D.widthMark false),Ne.symm (D.widthMark true)]
    change recordApply (row₂ P.wmark) (b₁ P.wmark)=_
    rw [H,B₁.marks]; exact recordPopAppend (true::mp) true

/-- The one final real blank rewind, not a phase edit. The blank guards
are checked on both occupied lanes and the actual heads move right. -/
private theorem recordPopFinish (P : Ports k N) (D : RecordPopApart P)
    (b : Fin N → Tape Bool) (wr wp mp : List Bool)
    (B : RecordPopView P b [] wr [] wp mp) :
    ∃ z, (recordMachine P).step (.popTag,b)=some (.record,z) ∧
      (∀ v, z (wd P v)=prepackedWordTape [] wr v) ∧
      (∀ v, z (P.tmp v)=prepackedWordTape [] [] v) ∧
      z (wire P)=Tape.mk₂ wp [] ∧ z P.wmark=Tape.mk₂ mp [] ∧
      recordPopFrame P b z := by
  let h := fun i => (b i).head
  let row := movePair h (movePair h (hold h) (wd P) .right) P.tmp .right
  let z := fun i => recordApply (row i) (b i)
  have W0 : h (wd P false)=false := by
    change (b (wd P false)).head=false
    rw [B.width]; rfl
  have T0 : h (P.tmp false)=false := by
    change (b (P.tmp false)).head=false
    rw [B.tmp]; rfl
  have R : advanceMid P .popTag h=some (.record,row) := by
    simp [advanceMid,W0,T0,row]
  have Keep (j : Fin N) (W : ∀ v, j ≠ wd P v) (T : ∀ v, j ≠ P.tmp v) :
      z j = b j := by
    have H : row j=(h j,none) := by simp [row,movePair,keepMove,put,hold,W,T]
    change recordApply (row j) (b j)=b j
    rw [H]
    exact Tape.write_self _
  refine ⟨z,recordStepOfRow P b .popTag .record row R,?_,?_,?_,?_,
    fun i W T _ _ => Keep i W T⟩
  · intro v
    have H : row (wd P v)=(h (wd P v),some .right) := by
      cases v <;> simp [row,movePair,keepMove,put,D.widthTmp,
        D.widthSides]
    change recordApply (row (wd P v)) (b (wd P v))=_
    rw [H]
    change ((b (wd P v)).write (b (wd P v)).head).move .right=_
    rw [Tape.write_self,B.width,Tape.move_left_right]
  · intro v
    have H : row (P.tmp v)=(h (P.tmp v),some .right) := by
      cases v <;> simp [row,movePair,keepMove,put,D.tmpSides]
    change recordApply (row (P.tmp v)) (b (P.tmp v))=_
    rw [H]
    change ((b (P.tmp v)).write (b (P.tmp v)).head).move .right=_
    rw [Tape.write_self,B.tmp,Tape.move_left_right]
  · exact (Keep _ (fun v => (D.widthWire v).symm) (fun v => (D.tmpWire v).symm)).trans B.data
  · exact (Keep _ (fun v => (D.widthMark v).symm) (fun v => (D.tmpMark v).symm)).trans B.marks

private def recordPopEsc (xs : List Bool) : List Bool :=
  xs.flatMap (fun x => [true,x])

/-- No words are manufactured by the controller. Starting in the actual
post-turn .popTag, emit one coefficient's bits, then take the real
blank rewind. Every counted row is live and no delimiter is written. -/
private theorem recordPop_exact (P : Ports k N) (D : RecordPopApart P)
    (b : Fin N → Tape Bool) (wl wr xs wp mp : List Bool)
    (L : wl.length=xs.length) (B : RecordPopView P b wl wr xs wp mp) :
    let M := recordMachine P
    let d := 2*xs.length+1
    ∃ z, M.run d (.popTag,b)=(.record,z) ∧
      (∀ v, z (wd P v)=prepackedWordTape [] (wl.reverse++wr) v) ∧
      (∀ v, z (P.tmp v)=prepackedWordTape [] [] v) ∧
      z (wire P)=Tape.mk₂ ((recordPopEsc xs).reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate (2*xs.length) true ++ mp) [] ∧
      recordPopFrame P b z ∧
      ∀ i<d, M.step (M.run i (.popTag,b))≠none := by
  dsimp only
  induction xs generalizing b wl wr wp mp with
  | nil =>
    cases wl with
    | cons x xs => simp at L
    | nil =>
      obtain ⟨z,S,W,T,X,Y,F⟩ := recordPopFinish P D b wr wp mp B
      refine ⟨z,?_,W,T,X,Y,F,?_⟩
      · simp only [List.length_nil,Nat.mul_zero,FixedBitMultitape.run,
          FixedBitMultitape.advance,S,Option.getD_some]
      · intro i Hi
        have I : i=0 := by
          simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at Hi
          omega
        subst i
        simp [FixedBitMultitape.run,S]
  | cons x xs ih =>
    cases wl with
    | nil => simp at L
    | cons r wl =>
      have L₀ : wl.length=xs.length := Nat.succ.inj L
      obtain ⟨b₁,b₂,S,T,B₂,F₂⟩ := recordPopPair P D b wl wr xs wp mp r x B
      obtain ⟨z,R,W,U,X,Y,F,Live⟩ := ih b₂ wl (r::wr) (x::true::wp) (true::true::mp) L₀ B₂
      let M := recordMachine P
      have Pair : M.run 2 (.popTag,b)=(.popTag,b₂) := by
        simp only [M,FixedBitMultitape.run,FixedBitMultitape.advance,S,T,Option.getD_some]
      have Count : 2*(x::xs).length=2*xs.length+2 := by
        simp only [List.length_cons]
        omega
      have Clock : 2*(x::xs).length+1=2+(2*xs.length+1) := by omega
      refine ⟨z,?_,?_,U,?_,?_,recordPopFrame_trans F₂ F,?_⟩
      · rw [Clock,FixedBitMultitape.run_add,Pair]
        exact R
      · intro v
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W v
      · simpa only [recordPopEsc,List.flatMap_cons,List.reverse_append,List.reverse_cons,
          List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append,List.cons_append] using X
      · rw [Count,List.replicate_add,List.append_assoc]; exact Y
      · intro i I
        by_cases H : i<2
        · have K : i=0 ∨ i=1 := by omega
          rcases K with rfl|rfl
          · simp [FixedBitMultitape.run,S]
          · simp [FixedBitMultitape.run,FixedBitMultitape.advance,S,T]
        · have J : i-2<2*xs.length+1 := by omega
          rw [show i=2+(i-2) by omega,FixedBitMultitape.run_add,Pair]
          exact Live _ J


/-- The first relay's address obligations are static and not a
caller-provided certificate. -/
private theorem fixedRecordPopApart (k : Nat) : RecordPopApart (fixedPorts k) := by
  have E (i j : Fin 23) (I : i ≠ j) : outerAddress k i ≠ outerAddress k j :=
    fun H => I (outerAddress_injective k H)
  constructor
  · exact E 12 13 (by decide)
  · exact E 18 19 (by decide)
  · intro a b
    cases a <;> cases b
    · exact E 12 18 (by decide)
    · exact E 12 19 (by decide)
    · exact E 13 18 (by decide)
    · exact E 13 19 (by decide)
  · intro a
    cases a
    · exact Ne.symm (engineAddress_ne_outer k 1 1 12)
    · exact Ne.symm (engineAddress_ne_outer k 1 1 13)
  · intro a
    cases a
    · exact E 12 22 (by decide)
    · exact E 13 22 (by decide)
  · intro a
    cases a
    · exact Ne.symm (engineAddress_ne_outer k 1 1 18)
    · exact Ne.symm (engineAddress_ne_outer k 1 1 19)
  · intro a
    cases a
    · exact E 18 22 (by decide)
    · exact E 19 22 (by decide)
  · exact engineAddress_ne_outer k 1 1 22

/-
Physical hypotheses: exactly six distinct indices, in the order
(width-occ, width-data, temp-occ, temp-data, destination wire, wire marker).
Neither old-A nor the high-mark counter is read/written in this proof;
the frame preserves both when aliased with none of the six. For fixedPorts
these are canonical outer 12,13,18,19, engine (1,1), outer 22. For ports2
replace the destination by oldAddress (engineAddress k 2 1); retain the
same old width/temp/marker addresses under oldAddress. Use only the
corresponding canonical injection/engine-versus-outer inequalities.

Composition: Tape Refinement's take lemma ends at .popStart with width
past ruler.reverse, tmp past xs, both right-fenced. One actual .popStart
row (outside this draft) moves precisely those two pairs left, giving
RecordPopView with wl=ruler.reverse, wr=[], xs as emitted low-first.
Then recordPop_exact restores the old left-fenced ruler, returns actually
blank tmp and preserves A, high counter and all other addresses. Its
2*xs.length+1 rows do not include .popStart or a field delimiter.
-/

private theorem recordEnter (P : Ports k N) (S : P.highMarks false ≠ P.highMarks true)
    (b : Fin N → Tape Bool) (spent marks : List Bool)
    (B : ∀ v, b (P.highMarks v)=prepackedWordTape spent (true::marks) v) :
    ∃ z, (recordMachine P).step (.record,b)=some (.take,z) ∧
      (∀ v, z (P.highMarks v)=prepackedWordTape (true::spent) marks v) ∧
      ∀ j, (∀ v, j≠P.highMarks v) → z j=b j := by
  let h := fun j => (b j).head
  let row := movePair h (hold h) P.highMarks .right
  let z := fun j => recordApply (row j) (b j)
  have H (v : Bool) : h (P.highMarks v)=true := by
    change (b (P.highMarks v)).head=true
    rw [B,recordWordHead]
    cases v <;> rfl
  have E : advanceMid P .record h=some (.take,row) := by
    simp only [advanceMid,H,ite_true,row]
  refine ⟨z,recordStepOfRow P b .record .take row E,?_,?_⟩
  · intro v
    have Q : row (P.highMarks v)=(h (P.highMarks v),some .right) := by
      cases v <;> simp [row,movePair,keepMove,put,S]
    change recordApply (row (P.highMarks v)) (b (P.highMarks v))=_
    rw [Q]
    simp only [recordApply,h,Tape.write_self,B,recordWordRight]
  · intro j J
    have Q : row j=(h j,none) := by simp [row,movePair,keepMove,put,hold,J]
    change recordApply (row j) (b j)=b j
    rw [Q]
    exact Tape.write_self _

/-- The actual .popStart row moves only the two right-fenced pairs. It
does not inspect or rebase the already parked source or counter. -/
private theorem recordTurn (P : Ports k N) (D : RecordPopApart P) (b : Fin N → Tape Bool) :
    ∃ z, (recordMachine P).step (.popStart,b)=some (.popTag,z) ∧
      (∀ v, z (wd P v)=(b (wd P v)).move .left) ∧
      (∀ v, z (P.tmp v)=(b (P.tmp v)).move .left) ∧
      ∀ j, (∀ v, j≠wd P v) → (∀ v, j≠P.tmp v) → z j=b j := by
  let h := fun j => (b j).head
  let row := movePair h (movePair h (hold h) (wd P) .left) P.tmp .left
  let z := fun j => recordApply (row j) (b j)
  refine ⟨z,recordStepOfRow P b .popStart .popTag row rfl,?_,?_,?_⟩
  · intro v
    have Q : row (wd P v)=(h (wd P v),some .left) := by
      cases v <;> simp [row,movePair,keepMove,put,D.widthTmp,D.widthSides]
    change recordApply (row (wd P v)) (b (wd P v))=_
    rw [Q]
    simp only [recordApply,h,Tape.write_self]
  · intro v
    have Q : row (P.tmp v)=(h (P.tmp v),some .left) := by
      cases v <;> simp [row,movePair,keepMove,put,D.tmpSides]
    change recordApply (row (P.tmp v)) (b (P.tmp v))=_
    rw [Q]
    simp only [recordApply,h,Tape.write_self]
  · intro j W T
    have Q : row j=(h j,none) := by simp [row,movePair,keepMove,put,hold,W,T]
    change recordApply (row j) (b j)=b j
    rw [Q]
    exact Tape.write_self _

private def recordLive (P : Ports k N) (i : Nat)
    (s t : FixedBitMultitape.Config Mid N) : Prop :=
  (recordMachine P).run i s=t ∧
    ∀ j < i, (recordMachine P).step ((recordMachine P).run j s)≠none

private def fieldLive (A : FixedBitMultitape Mid N) (i : Nat)
    (s t : FixedBitMultitape.Config Mid N) : Prop :=
  A.run i s=t ∧ ∀ j < i, A.step (A.run j s)≠none

private theorem fieldLive_one (A : FixedBitMultitape Mid N)
    {s t : FixedBitMultitape.Config Mid N} (R : A.step s=some t) :
    fieldLive A 1 s t := by
  refine ⟨by simp only [FixedBitMultitape.run,FixedBitMultitape.advance,R,Option.getD_some],?_⟩
  intro j J
  have E : j=0 := by omega
  subst j
  change A.step s≠none
  rw [R]
  intro Q
  cases Q

private theorem fieldLive_join (A : FixedBitMultitape Mid N) {i j : Nat}
    {s t u : FixedBitMultitape.Config Mid N}
    (B : fieldLive A i s t) (C : fieldLive A j t u) : fieldLive A (i+j) s u := by
  refine ⟨by rw [FixedBitMultitape.run_add,B.1]; exact C.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact B.2 l H
  · have K : l-i < j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,B.1]
    exact C.2 _ K

private theorem recordLive_one (P : Ports k N) {s t : FixedBitMultitape.Config Mid N}
    (R : (recordMachine P).step s=some t) : recordLive P 1 s t :=
  fieldLive_one (recordMachine P) R

private theorem recordLive_join (P : Ports k N) {i j : Nat}
    {s t u : FixedBitMultitape.Config Mid N}
    (A : recordLive P i s t) (B : recordLive P j t u) : recordLive P (i+j) s u :=
  fieldLive_join (recordMachine P) A B

private def recordWireFrame (P : Ports k N) (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, j≠wire P → j≠P.wmark → z j=b j

private def recordWireImage (P : Ports k N) (b : Fin N → Tape Bool) (d : Dir) :
    Fin N → Tape Bool :=
  fun i => recordApply (seekWire P (fun j => (b j).head) d i) (b i)

private theorem recordWireImage_view (P : Ports k N) (D : wire P≠P.wmark)
    (b : Fin N → Tape Bool) (d : Dir) :
    let z := recordWireImage P b d
    z (wire P)=(b (wire P)).move d ∧ z P.wmark=(b P.wmark).move d ∧
      recordWireFrame P b z := by
  let h := fun j => (b j).head
  let row := seekWire P h d
  refine ⟨?_,?_,?_⟩
  · have R : row (wire P)=(h (wire P),some d) := by
      simp [row,seekWire,keepMove,put,D]
    change recordApply (row (wire P)) (b (wire P))=_
    rw [R]
    simp only [recordApply,h,Tape.write_self]
  · have R : row P.wmark=(h P.wmark,some d) := by
      simp [row,seekWire,keepMove,put]
    change recordApply (row P.wmark) (b P.wmark)=_
    rw [R]
    simp only [recordApply,h,Tape.write_self]
  · intro j W M
    have R : row j=(h j,none) := by
      simp [row,seekWire,keepMove,put,hold,W,M]
    change recordApply (row j) (b j)=b j
    rw [R]
    exact Tape.write_self _

private theorem recordTapeLeft (p r : List Bool) (x : Bool) :
    (Tape.mk₂ (x::p) r).move .left=Tape.mk₂ p (x::r) := by
  simp only [Tape.mk₂,Tape.move_left_mk',ListBlank.tail_mk,ListBlank.head_mk,
    List.tail_cons,List.headI_cons,ListBlank.cons_mk]

/-- At the one-left view, unwind the remaining marked interval, then
take the actual false-fence return. The wire is never consulted for
occupancy: an escaped data zero or separator still has a true mark. -/
private theorem advanceMid_wireLeft_exact (P : Ports k N) (D : wire P≠P.wmark)
    (b : Fin N → Tape Bool) (todo before after marked : List Bool)
    (W : b (wire P)=(Tape.mk₂ (todo++before) after).move .left)
    (M : b P.wmark=(Tape.mk₂ (List.replicate todo.length true) marked).move .left) :
    ∃ z, recordLive P (todo.length+1) (.wireLeft,b) (.issue,z) ∧
      z (wire P)=Tape.mk₂ before (todo.reverse++after) ∧
      z P.wmark=Tape.mk₂ [] (List.replicate todo.length true++marked) ∧
      recordWireFrame P b z := by
  induction todo generalizing b after marked with
  | nil =>
    have H : (b P.wmark).head=false := by
      rw [M]
      rfl
    have E : advanceMid P .wireLeft (fun j => (b j).head)=
        some (.issue,seekWire P (fun j => (b j).head) .right) := by
      simp only [advanceMid,H,Bool.false_eq_true,ite_false]
    have S := recordStepOfRow P b .wireLeft .issue _ E
    obtain ⟨X,Y,F⟩ := recordWireImage_view P D b .right
    refine ⟨recordWireImage P b .right,recordLive_one P S,?_,?_,F⟩
    · rw [X,W,Tape.move_left_right]
      rfl
    · rw [Y,M,Tape.move_left_right]
      rfl
  | cons x xs ih =>
    let q := recordWireImage P b .left
    have H : (b P.wmark).head=true := by
      rw [M]
      simp only [List.length_cons,List.replicate_succ,recordTapeLeft]
      rfl
    have E : advanceMid P .wireLeft (fun j => (b j).head)=
        some (.wireLeft,seekWire P (fun j => (b j).head) .left) := by
      simp only [advanceMid,H,ite_true]
    have S := recordStepOfRow P b .wireLeft .wireLeft _ E
    obtain ⟨X,Y,F⟩ := recordWireImage_view P D b .left
    have U : q (wire P)=(Tape.mk₂ (xs++before) (x::after)).move .left := by
      dsimp only [q]
      rw [X,W,List.cons_append,recordTapeLeft]
    have V : q P.wmark=(Tape.mk₂ (List.replicate xs.length true) (true::marked)).move .left := by
      dsimp only [q]
      rw [Y,M]
      simp only [List.length_cons,List.replicate_succ,recordTapeLeft]
    obtain ⟨z,L,W',M',F'⟩ := ih q (x::after) (true::marked) U V
    have J := recordLive_join P (recordLive_one P S) L
    refine ⟨z,?_,?_,?_,fun j Wn Mn => (F' j Wn Mn).trans (F j Wn Mn)⟩
    · have C : 1+(xs.length+1)=(x::xs).length+1 := by
        simp only [List.length_cons]
        omega
      exact C ▸ J
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W'
    · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append] using M'

/-- The actual two-head return on an entire escape packet. The marker
is the original blank tape with exactly one true cell written per
packet bit; its empty left history provides the real false fence.
The initial left probe and final right return are separate paid rows.
This local theorem stops at .issue, before the enclosing C1 gate. -/
private theorem advanceMid_wire_exact (P : Ports k N) (D : wire P≠P.wmark)
    (b : Fin N → Tape Bool) (packet : List Bool)
    (W : b (wire P)=Tape.mk₂ packet.reverse [])
    (M : b P.wmark=Tape.mk₂ (List.replicate packet.length true) []) :
    ∃ z, recordLive P (packet.length+2) (.wireStart,b) (.issue,z) ∧
      z (wire P)=Tape.mk₁ packet ∧
      z P.wmark=Tape.mk₁ (List.replicate packet.length true) ∧
      recordWireFrame P b z := by
  let q := recordWireImage P b .left
  have E : advanceMid P .wireStart (fun j => (b j).head)=
      some (.wireLeft,seekWire P (fun j => (b j).head) .left) := rfl
  have S := recordStepOfRow P b .wireStart .wireLeft _ E
  obtain ⟨X,Y,F⟩ := recordWireImage_view P D b .left
  have U : q (wire P)=(Tape.mk₂ (packet.reverse++[]) []).move .left := by
    dsimp only [q]
    rw [List.append_nil,X,W]
  have V : q P.wmark=(Tape.mk₂ (List.replicate packet.reverse.length true) []).move .left := by
    dsimp only [q]
    rw [List.length_reverse,Y,M]
  obtain ⟨z,L,Wire,Mark,F'⟩ := advanceMid_wireLeft_exact P D q packet.reverse [] [] [] U V
  have J := recordLive_join P (recordLive_one P S) L
  refine ⟨z,?_,?_,?_,fun j Wn Mn => (F' j Wn Mn).trans (F j Wn Mn)⟩
  · have C : 1+(packet.reverse.length+1)=packet.length+2 := by
      simp only [List.length_reverse]
      omega
    exact C ▸ J
  · simpa only [Tape.mk₁,List.reverse_reverse,List.append_nil] using Wire
  · simpa only [Tape.mk₁,List.length_reverse,List.append_nil] using Mark

/-- No disjointness for the inactive engines is needed. The old take
and pop certificates already cover the six overlap roles. -/
private structure RecordApart (P : Ports k N) : Prop where
  take : TakeDisjoint P
  pop : RecordPopApart P
  highSides : P.highMarks false ≠ P.highMarks true
  takeHigh : ∀ (i : Fin 3) u v, takePair P i u ≠ P.highMarks v
  sourceWire : ∀ v, P.a v ≠ wire P
  sourceMark : ∀ v, P.a v ≠ P.wmark
  highWire : ∀ v, P.highMarks v ≠ wire P
  highMark : ∀ v, P.highMarks v ≠ P.wmark

private theorem fixedRecordApart (k : Nat) : RecordApart (fixedPorts k) := by
  have E (i j : Fin 23) (I : i≠j) : outerAddress k i≠outerAddress k j :=
    fun H => I (outerAddress_injective k H)
  refine ⟨fixedTakeDisjoint k,fixedRecordPopApart k,E 20 21 (by decide),?_,?_,?_,?_,?_⟩
  · intro i u v H
    have A : takePair (fixedPorts k) i u=outerAddress k (takeOuter (i,u)) := by
      fin_cases i <;> cases u <;> rfl
    have B : (fixedPorts k).highMarks v=outerAddress k (if v then 21 else 20) := by
      cases v <;> rfl
    rw [A,B] at H
    have C := outerAddress_injective k H
    fin_cases i <;> cases u <;> cases v <;> contradiction
  · intro v
    cases v
    · exact (engineAddress_ne_outer k 1 1 16).symm
    · exact (engineAddress_ne_outer k 1 1 17).symm
  · intro v
    cases v
    · exact E 16 22 (by decide)
    · exact E 17 22 (by decide)
  · intro v
    cases v
    · exact (engineAddress_ne_outer k 1 1 20).symm
    · exact (engineAddress_ne_outer k 1 1 21).symm
  · intro v
    cases v
    · exact E 20 22 (by decide)
    · exact E 21 22 (by decide)

private def recordFrame (P : Ports k N) (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, (∀ (i : Fin 3) v, j≠takePair P i v) → (∀ v, j≠P.highMarks v) →
    j≠wire P → j≠P.wmark → z j=b j

/-- One complete live record on the actual original rows. Keep
the precise lower/upper A history, consume one genuine high mark, and
append exactly the escaped coefficient bits, never a delimiter. -/
private theorem advanceMid_record_exact (P : Ports k N) (D : RecordApart P)
    (b : Fin N → Tape Bool) (xs lo hi ruler spent marks wp mp : List Bool)
    (L : ruler.length=xs.length) (B : TakeView P b xs.reverse lo hi [] ruler [])
    (Count : ∀ v, b (P.highMarks v)=prepackedWordTape spent (true::marks) v)
    (Data : b (wire P)=Tape.mk₂ wp []) (Marker : b P.wmark=Tape.mk₂ mp []) :
    ∃ out, recordLive P (3*xs.length+4) (.record,b) (.record,out) ∧
      (∀ v, out (P.a v)=(prepackedWordTape lo (xs++hi) v).move .left) ∧
      (∀ v, out (wd P v)=prepackedWordTape [] ruler v) ∧
      (∀ v, out (P.tmp v)=prepackedWordTape [] [] v) ∧
      (∀ v, out (P.highMarks v)=prepackedWordTape (true::spent) marks v) ∧
      out (wire P)=Tape.mk₂ ((recordPopEsc xs).reverse++wp) [] ∧
      out P.wmark=Tape.mk₂ (List.replicate (2*xs.length) true++mp) [] ∧
      recordFrame P b out := by
  obtain ⟨b₁,Enter,H₁,F₁⟩ := recordEnter P D.highSides b spent marks Count
  have B₁ : TakeView P b₁ xs.reverse lo hi [] ruler [] :=
    ⟨fun v => (F₁ _ (D.takeHigh 0 v)).trans (B.source v),
      fun v => (F₁ _ (D.takeHigh 1 v)).trans (B.width v),
      fun v => (F₁ _ (D.takeHigh 2 v)).trans (B.scratch v)⟩
  obtain ⟨b₂,Take,T,F₂,L₂⟩ := advanceMid_take_exact P D.take b₁ xs.reverse lo hi [] ruler []
    (by simpa only [List.length_reverse] using L) B₁
  obtain ⟨b₃,Turn,W₃,S₃,F₃⟩ := recordTurn P D.pop b₂
  have Wire (i : Fin 3) (v : Bool) : wire P≠takePair P i v := by
    fin_cases i
    · exact (D.sourceWire v).symm
    · exact (D.pop.widthWire v).symm
    · exact (D.pop.tmpWire v).symm
  have Mark (i : Fin 3) (v : Bool) : P.wmark≠takePair P i v := by
    fin_cases i
    · exact (D.sourceMark v).symm
    · exact (D.pop.widthMark v).symm
    · exact (D.pop.tmpMark v).symm
  have Lift (j : Fin N) (H : ∀ v, j≠P.highMarks v)
      (K : ∀ (i : Fin 3) v, j≠takePair P i v) : b₃ j=b j :=
    (F₃ j (K 1) (K 2)).trans ((F₂ j K).trans (F₁ j H))
  have V₃ : RecordPopView P b₃ ruler.reverse [] xs wp mp := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      exact (W₃ v).trans (congrArg (fun t : Tape Bool => t.move .left)
        (by
          change b₂ (takePair P 1 v)=prepackedWordTape ruler.reverse [] v
          simpa only [List.append_nil] using T.width v))
    · intro v
      exact (S₃ v).trans (congrArg (fun t : Tape Bool => t.move .left)
        (by
          change b₂ (takePair P 2 v)=prepackedWordTape xs [] v
          simpa only [List.reverse_reverse,List.append_nil] using T.scratch v))
    · exact (Lift _ (fun v => (D.highWire v).symm) Wire).trans Data
    · exact (Lift _ (fun v => (D.highMark v).symm) Mark).trans Marker
  obtain ⟨out,Pop,W,Tmp,X,Y,F,Live⟩ := recordPop_exact P D.pop b₃ ruler.reverse [] xs wp mp
    (by simpa only [List.length_reverse] using L) V₃
  have J := recordLive_join P (recordLive_one P Enter) ⟨Take,L₂⟩
  have K := recordLive_join P J (recordLive_one P Turn)
  have All := recordLive_join P K ⟨Pop,Live⟩
  have Aaway (i : Fin 3) (u v : Bool) (H : (0 : Fin 3)≠i) : P.a u≠takePair P i v := by
    intro E
    have Q : (0,u)=(i,v) := D.take E
    exact H (congrArg Prod.fst Q)
  refine ⟨out,?_,?_,?_,Tmp,?_,X,Y,?_⟩
  · have Cost : 1+(xs.reverse.length+1)+1+(2*xs.length+1)=3*xs.length+4 := by
      simp only [List.length_reverse]
      omega
    exact Cost ▸ All
  · intro v
    have Wa (u : Bool) : P.a v≠wd P u := Aaway 1 v u (by decide)
    have Ta (u : Bool) : P.a v≠P.tmp u := Aaway 2 v u (by decide)
    exact (F _ Wa Ta (D.sourceWire v) (D.sourceMark v)).trans
      ((F₃ _ Wa Ta).trans (by
        change b₂ (takePair P 0 v)=(prepackedWordTape lo (xs++hi) v).move .left
        simpa only [List.reverse_reverse,List.nil_append] using T.source v))
  · intro v
    simpa only [List.reverse_reverse,List.append_nil] using W v
  · intro v
    have Wc (u : Bool) : P.highMarks v≠wd P u := (D.takeHigh 1 u v).symm
    have Tc (u : Bool) : P.highMarks v≠P.tmp u := (D.takeHigh 2 u v).symm
    exact (F _ Wc Tc (D.highWire v) (D.highMark v)).trans
      ((F₃ _ Wc Tc).trans ((F₂ _ (fun i u => (D.takeHigh i u v).symm)).trans (H₁ v)))
  · intro j W H X Y
    exact (F j (W 1) (W 2) X Y).trans (Lift j H W)

/-- Consume the literal selected block bank in scan order on the original
record loop. The per-block lists are low-bit first. Any right continuation
of the count, earlier A history, and prior wire prefix remain owned. No
delimiter, loan, or next controller row is included in this clock. -/
private theorem advanceMid_blocks_exact (P : Ports k N) (D : RecordApart P)
    (blocks : List (List Bool)) (b : Fin N → Tape Bool)
    (lo hi ruler spent marks wp mp : List Bool)
    (L : ∀ xs ∈ blocks, ruler.length=xs.length)
    (B : TakeView P b (blocks.flatMap List.reverse) lo hi [] ruler [])
    (Count : ∀ v, b (P.highMarks v)=
      prepackedWordTape spent (List.replicate blocks.length true++marks) v)
    (Data : b (wire P)=Tape.mk₂ wp []) (Marker : b P.wmark=Tape.mk₂ mp []) :
    ∃ out, recordLive P ((3*ruler.length+4)*blocks.length) (.record,b) (.record,out) ∧
      (∀ v, out (P.a v)=
        (prepackedWordTape lo ((blocks.flatMap List.reverse).reverse++hi) v).move .left) ∧
      (∀ v, out (wd P v)=prepackedWordTape [] ruler v) ∧
      (∀ v, out (P.tmp v)=prepackedWordTape [] [] v) ∧
      (∀ v, out (P.highMarks v)=
        prepackedWordTape (List.replicate blocks.length true++spent) marks v) ∧
      out (wire P)=Tape.mk₂ ((blocks.flatMap recordPopEsc).reverse++wp) [] ∧
      out P.wmark=Tape.mk₂ (List.replicate ((2*ruler.length)*blocks.length) true++mp) [] ∧
      recordFrame P b out := by
  induction blocks generalizing b lo hi spent wp mp with
  | nil =>
      exact ⟨b,by simp [recordLive,FixedBitMultitape.run],B.source,B.width,B.scratch,
        Count,Data,Marker,fun _ _ _ _ _ => rfl⟩
  | cons xs tail ih =>
      have LX : ruler.length=xs.length := L xs (by simp)
      have LT (ys : List Bool) (H : ys ∈ tail) : ruler.length=ys.length :=
        L ys (List.mem_cons_of_mem _ H)
      have V : TakeView P b xs.reverse (tail.flatMap List.reverse++lo) hi [] ruler [] := by
        refine ⟨?_,B.width,B.scratch⟩
        intro v
        simpa only [List.flatMap_cons,List.append_assoc] using B.source v
      obtain ⟨mid,A,S,W,T,H,X,Y,F⟩ := advanceMid_record_exact P D b xs
        (tail.flatMap List.reverse++lo) hi ruler spent
        (List.replicate tail.length true++marks) wp mp LX V Count Data Marker
      have U : TakeView P mid (tail.flatMap List.reverse) lo (xs++hi) [] ruler [] :=
        ⟨S,W,T⟩
      obtain ⟨out,C,S',W',T',H',X',Y',F'⟩ := ih mid lo (xs++hi) (true::spent)
        ((recordPopEsc xs).reverse++wp) (List.replicate (2*xs.length) true++mp)
        LT U H X Y
      refine ⟨out,?_,?_,W',T',?_,?_,?_,?_⟩
      · simpa only [List.length_cons,Nat.mul_succ,← LX,Nat.add_comm] using
          recordLive_join P A C
      · intro v
        simpa only [List.flatMap_cons,List.reverse_append,List.reverse_reverse,List.append_assoc]
          using S' v
      · intro v
        simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append]
          using H' v
      · simpa only [List.flatMap_cons,List.reverse_append,List.append_assoc] using X'
      · simpa only [List.length_cons,Nat.mul_succ,List.replicate_add,List.append_assoc,← LX]
          using Y'
      · intro j A' B' X' Y'
        exact (F' j A' B' X' Y').trans (F j A' B' X' Y')

private def seekAFrame (P : Ports k N) (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, (∀ v, j≠P.a v) → z j=b j

private def seekAArmed (P : Ports k N) (b : Fin N → Tape Bool) : Prop :=
  (b (P.highMarks false)).head=true ∧
  (b (P.highMarks true)).head=true ∧ (b (wd P false)).head=true

private def seekARow (P : Ports k N) (b : Fin N → Tape Bool) (d : Dir) : Row N :=
  let h := fun j => (b j).head
  movePair h (hold h) P.a d

/-- Proof-side image of either physical move on the original A pair. -/
private theorem seekARow_image (P : Ports k N) (D : RecordApart P) (b : Fin N → Tape Bool)
    (d : Dir) :
    let z := fun j => recordApply (seekARow P b d j) (b j)
    (∀ v, z (P.a v)=(b (P.a v)).move d) ∧ seekAFrame P b z := by
  dsimp only
  have Sep : P.a false≠P.a true := by
    intro E
    have H : ((0 : Fin 3),false)=(0,true) := D.take E
    cases congrArg Prod.snd H
  constructor
  · intro v
    have R : seekARow P b d (P.a v)=((b (P.a v)).head,some d) := by
      cases v <;> simp [seekARow,movePair,keepMove,put,Sep]
    rw [R]
    simp only [recordApply,Tape.write_self]
  · intro j J
    have R : seekARow P b d j=((b j).head,none) := by
      simp [seekARow,movePair,keepMove,put,hold,J]
    change recordApply (seekARow P b d j) (b j)=b j
    rw [R]
    exact Tape.write_self _

private theorem seekAArmed_frame (P : Ports k N) (D : RecordApart P) (b z : Fin N → Tape Bool)
    (F : seekAFrame P b z) (H : seekAArmed P b) : seekAArmed P z := by
  have W (u : Bool) : wd P false≠P.a u := by
    intro E
    have V : ((1 : Fin 3),false)=(0,u) := D.take E
    exact (by decide : (1 : Fin 3)≠0) (congrArg Prod.fst V)
  obtain ⟨H₀,H₁,Hw⟩ := H
  refine ⟨?_,?_,?_⟩
  · rw [F _ (fun u => (D.takeHigh 0 u false).symm)]
    exact H₀
  · rw [F _ (fun u => (D.takeHigh 0 u true).symm)]
    exact H₁
  · rw [F _ W]
    exact Hw

/-- Scan exactly the literal remaining occupied source cells. At their
right blank, the actual guarded left probe places A on the last bit
and enters .record. A may have an arbitrary preceding history; no
loader, record consumption, or fresh tape is included in this clock. -/
private theorem advanceMid_seekA_exact (P : Ports k N) (D : RecordApart P)
    (b : Fin N → Tape Bool) (before raw : List Bool)
    (A : ∀ v, b (P.a v)=prepackedWordTape before raw v)
    (Armed : seekAArmed P b) :
    ∃ z, recordLive P (raw.length+1) (.seekA,b) (.record,z) ∧
      (∀ v, z (P.a v)=(prepackedWordTape (raw.reverse++before) [] v).move .left) ∧
      seekAFrame P b z := by
  induction raw generalizing b before with
  | nil =>
    let z := fun j => recordApply (seekARow P b .left j) (b j)
    obtain ⟨Move,F⟩ := seekARow_image P D b .left
    obtain ⟨H₀,H₁,W⟩ := Armed
    have B : (b (P.a false)).head=false := by
      rw [A,recordWordHead]
      rfl
    have E : advanceMid P .seekA (fun j => (b j).head)=some (.record,seekARow P b .left) := by
      simp only [advanceMid,B,H₀,H₁,W,Bool.false_eq_true,Bool.and_self,ite_false,ite_true,seekARow]
    have S := recordStepOfRow P b .seekA .record (seekARow P b .left) E
    refine ⟨z,recordLive_one P S,?_,F⟩
    intro v
    exact (Move v).trans (congrArg (fun t : Tape Bool => t.move .left) (A v))
  | cons x xs ih =>
    let mid := fun j => recordApply (seekARow P b .right j) (b j)
    obtain ⟨Move,F⟩ := seekARow_image P D b .right
    have B : (b (P.a false)).head=true := by
      rw [A,recordWordHead]
      rfl
    have E : advanceMid P .seekA (fun j => (b j).head)=some (.seekA,seekARow P b .right) := by
      simp only [advanceMid,B,ite_true,seekARow]
    have S := recordStepOfRow P b .seekA .seekA (seekARow P b .right) E
    have V (v : Bool) : mid (P.a v)=prepackedWordTape (x::before) xs v := by
      rw [show mid (P.a v)=(b (P.a v)).move .right from Move v,A,recordWordRight]
    obtain ⟨out,L,O,K⟩ := ih mid (x::before) V (seekAArmed_frame P D b mid F Armed)
    have J := recordLive_join P (recordLive_one P S) L
    refine ⟨out,?_,?_,fun j H => (K j H).trans (F j H)⟩
    · have C : 1+(xs.length+1)=(x::xs).length+1 := by
        simp only [List.length_cons]
        omega
      exact C ▸ J
    · intro v
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using O v

private def appendRowLocal (o : Bool × Option Dir) (heads : Fin 3 → Bool)
    (m : Option Dir) : Row 3 :=
  ![o, (heads 1,m), (heads 2,m)]

private theorem appendLocalRows (w o d : Bool) :
    oldForward.transition (.inr .tag) (![w,o,d] : Fin 3 → Bool)=
      (if o then some (.inr .digit,appendRowLocal (true,some .right) ![w,o,d] none)
        else some (.inr .back,appendRowLocal (false,none) ![w,o,d] none)) ∧
    oldForward.transition (.inr .digit) (![w,o,d] : Fin 3 → Bool)=
      some (.inr .tag,appendRowLocal (d,some .right) ![w,o,d] (some .right)) := by
  constructor
  · cases o with
    | false =>
      apply congrArg (fun r : Row 3 => some (Sum.inr PrepackedDrainPhase.back,r))
      funext j
      fin_cases j <;> rfl
    | true =>
      apply congrArg (fun r : Row 3 => some (Sum.inr PrepackedDrainPhase.digit,r))
      funext j
      fin_cases j <;> rfl
  · apply congrArg (fun r : Row 3 => some (Sum.inr PrepackedDrainPhase.tag,r))
    funext j
    fin_cases j <;> rfl

private structure FieldLayout (P : Ports k N) (i : Fin 8) : Prop where
  wireAt : (P.append i).address 0=wire P
  wireMark : wire P≠P.wmark
  markLoan : ∀ v, P.wmark≠last P i v

private theorem fixedFieldLayout (k : Nat) (i : Fin 8) : FieldLayout (fixedPorts k) i := by
  refine ⟨rfl,engineAddress_ne_outer k 1 1 _,?_⟩
  intro v
  cases v
  · exact wireMark_ne_loan k i false
  · exact wireMark_ne_loan k i true

private theorem fieldAddressInj {P : Ports k N} {i : Fin 8} :
    Function.Injective (P.append i).address := by
  intro u v E
  have H := congrArg (P.append i).select E
  simpa only [(P.append i).selected,Option.some.injEq] using H

private theorem fieldWireLoan {P : Ports k N} {i : Fin 8}
    (G : FieldLayout P i) (v : Bool) : wire P≠last P i v := by
  intro E
  have A : (P.append i).address 0=(P.append i).address (localPair v).succ :=
    G.wireAt.trans E
  have K : (0 : Fin 3)=(localPair v).succ := fieldAddressInj (P:=P) (i:=i) A
  cases v <;> cases K

private theorem fieldLoanApart (P : Ports k N) (i : Fin 8) :
    last P i false≠last P i true := by
  intro E
  have K : (1 : Fin 3)=2 := fieldAddressInj (P:=P) (i:=i) E
  cases K

private theorem fieldSelectThree {P : Ports k N} {i : Fin 8} (G : FieldLayout P i) (j : Fin N) :
    (P.append i).select j=selectThree (wire P) (last P i false) (last P i true) j := by
  let L := P.append i
  have A0 : L.address 0=wire P := G.wireAt
  have A1 : L.address 1=last P i false := rfl
  have A2 : L.address 2=last P i true := rfl
  by_cases W : j=wire P
  · rw [selectThree,ite_eq_left W,W,← A0]
    exact L.selected 0
  by_cases O : j=last P i false
  · rw [selectThree,ite_eq_right W,ite_eq_left O,O,← A1]
    exact L.selected 1
  by_cases D : j=last P i true
  · rw [selectThree,ite_eq_right W,ite_eq_right O,ite_eq_left D,D,← A2]
    exact L.selected 2
  rw [selectThree,ite_eq_right W,ite_eq_right O,ite_eq_right D]
  cases E : L.select j with
  | none => rfl
  | some u =>
    have H := L.exactSelect j u E
    fin_cases u
    · exact (W (H.symm.trans A0)).elim
    · exact (O (H.symm.trans A1)).elim
    · exact (D (H.symm.trans A2)).elim

private theorem appendRows (P : Ports k N) (i : Fin 8) (G : FieldLayout P i)
    (h : Fin N → Bool) (M : h P.wmark=false) :
    (appendForward P i false h=
      if h (last P i false) then some (.field i true,byte P (hold h) true)
      else some (.restoreStart i,byte P (hold h) false)) ∧
    appendForward P i true h=
      some (.field i false,byte P (movePair h (hold h) (last P i) .right)
        (h (last P i true))) := by
  let L := P.append i
  let W := wire P
  let O := last P i false
  let D := last P i true
  have S (j : Fin N) :
      L.select j=selectThree W O D j := fieldSelectThree G j
  have Hd : (fun j => h (L.address j))=(![h W,h O,h D] : Fin 3 → Bool) := by
    funext j
    fin_cases j
    · exact congrArg h G.wireAt
    · rfl
    · rfl
  have WO : W≠O := fieldWireLoan G false
  have WD : W≠D := fieldWireLoan G true
  have OD : O≠D := fieldLoanApart P i
  have Row (a : Bool × Option Dir) (mv : Bool) :
      (fun z => match L.select z with
        | some u => appendRowLocal a (![h W,h O,h D] : Fin 3 → Bool)
              (if mv then some .right else none) u
        | none => (h z,none)) =
      put (if mv then movePair h (hold h) (last P i) .right else hold h) W a := by
    funext j
    by_cases JW : j=W
    · simp [S,selectThree,appendRowLocal,put,JW]
    by_cases JO : j=O
    · subst j
      cases mv <;>
        simp [S,selectThree,appendRowLocal,put,hold,movePair,keepMove,
          Ne.symm WO,OD,O,D]
    by_cases JD : j=D
    · subst j
      cases mv <;>
        simp [S,selectThree,appendRowLocal,put,hold,movePair,keepMove,
          Ne.symm WD,Ne.symm OD,O,D]
    cases mv <;>
      simp [S,selectThree,JW,JO,JD,put,hold,movePair,keepMove,O,D]
  have Local := appendLocalRows (h W) (h O) (h D)
  have Blank : h P.wmark=false := M
  constructor
  · have F : (P.append i)=L := rfl
    simp only [appendForward,F,Blank,Bool.false_eq_true,ite_false,residentTapeMachine,
      Hd,Local.1]
    cases H : h O with
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.map_some,bind,Option.bind_some]
      have K := Row (false,none) false
      simp only [H,Bool.false_eq_true,ite_false] at K
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      funext j
      have Q : L.select (wire P)=some 0 := by rw [← G.wireAt]; exact L.selected 0
      simp only [Q]
      have Move := congrFun K j
      by_cases JM : j=P.wmark
      · simp [byte,put,JM]
      have JW' : wire P=W := rfl
      by_cases JW : j=W
      · simp [byte,put,JW,JW',appendRowLocal]
      · simp only [byte,put,JM,JW,JW',ite_false] at Move ⊢
        cases E : L.select j <;> simpa only [E,put,W] using Move
    | true =>
      simp only [ite_true,Option.map_some,bind,Option.bind_some]
      have K := Row (true,some .right) false
      simp only [H,Bool.false_eq_true,ite_false] at K
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      funext j
      by_cases JM : j=P.wmark
      · simp [byte,put,JM]
      · simp only [byte,put,JM,ite_false]
        have Move := congrFun K j
        cases E : L.select j <;> simpa only [E,put,W] using Move
  · have F : (P.append i)=L := rfl
    simp only [appendForward,F,Blank,Bool.false_eq_true,ite_false,ite_true,residentTapeMachine,
      Hd,Local.2,Option.map_some,bind,Option.bind_some]
    have K := Row (h D,some .right) true
    simp only [ite_true] at K
    apply congrArg some
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    by_cases JM : j=P.wmark
    · simp [byte,put,JM]
    · simp only [byte,put,JM,ite_false]
      have Move := congrFun K j
      cases E : L.select j <;> simpa only [E,put,W] using Move

private def fieldFrame (P : Ports k N) (i : Fin 8) (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, j ≠ wire P → j ≠ P.wmark → (∀ v, j ≠ last P i v) → z j=b j

private theorem fieldFrame_trans {P : Ports k N} {i : Fin 8} {b c z : Fin N → Tape Bool}
    (A : fieldFrame P i b c) (B : fieldFrame P i c z) : fieldFrame P i b z :=
  fun j W M L => (B j W M L).trans (A j W M L)

private def fieldNext (i : Fin 8) : Mid :=
  if H : i.val+1<8 then .field ⟨i.val+1,H⟩ false else .wireStart

private def fieldRow (P : Ports k N) (i : Fin 8) (h : Fin N → Bool)
    (d : Option Dir) (x : Option Bool) : Row N :=
  let r := match d with | none => hold h | some m => movePair h (hold h) (last P i) m
  match x with | none => r | some a => byte P r a

private def fieldShift (t : Tape Bool) (d : Option Dir) : Tape Bool :=
  match d with | none => t | some m => t.move m

private def fieldStamp (t : Tape Bool) (x : Option Bool) : Tape Bool :=
  match x with | none => t | some a => (t.write a).move .right


private structure FieldRows (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (exit : Mid) : Prop where
  forward : ∀ digit h, A.transition (.field i digit) h=appendForward P i digit h
  turn : ∀ h, A.transition (.restoreStart i) h=
    some (.restore i,fieldRow P i h (some .left) none)
  restore : ∀ h, A.transition (.restore i) h=
    if h (last P i false) then some (.restore i,fieldRow P i h (some .left) none)
    else some (exit,fieldRow P i h (some .right) none)

private theorem recordFieldRows (P : Ports k N) (i : Fin 8) :
    FieldRows (recordMachine P) P i (fieldNext i) := ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem fieldStep_on (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (G : FieldLayout P i) (b : Fin N → Tape Bool)
    (p q : Mid) (d : Option Dir) (x : Option Bool)
    (E : A.transition p (fun j => (b j).head)=some (q,fieldRow P i (fun j => (b j).head) d x)) :
    ∃ z, fieldLive A 1 (p,b) (q,z) ∧
      (∀ v, z (last P i v)=fieldShift (b (last P i v)) d) ∧
      z (wire P)=fieldStamp (b (wire P)) x ∧
      z P.wmark=fieldStamp (b P.wmark) (x.map (fun _ => true)) ∧
      fieldFrame P i b z := by
  let h := fun j => (b j).head
  let r := fieldRow P i h d x
  let z := fun j => recordApply (r j) (b j)
  have WO := fieldWireLoan G
  have WM := G.wireMark
  have MO := G.markLoan
  have LR := fieldLoanApart P i
  refine ⟨z,fieldLive_one A (fieldStepOfRow A b p q r E),?_,?_,?_,?_⟩
  · intro v
    cases v <;> cases x <;> cases d <;>
      simp [z,r,fieldRow,byte,movePair,keepMove,put,hold,Ne.symm (WO false),
        Ne.symm (WO true),Ne.symm (MO false),Ne.symm (MO true),LR,recordApply,fieldShift,h,Tape.write_self]
  · cases x <;> cases d <;>
      simp [z,r,fieldRow,byte,movePair,keepMove,put,hold,WO,WM,recordApply,fieldStamp,h,Tape.write_self]
  · cases x <;> cases d <;>
      simp [z,r,fieldRow,byte,movePair,keepMove,put,hold,MO,recordApply,fieldStamp,Option.map_some,Option.map_none,h,Tape.write_self]
  · intro j W M L
    cases x <;> cases d <;>
      simp [z,r,fieldRow,byte,movePair,keepMove,put,hold,W,M,L,recordApply,h,Tape.write_self]

private theorem fieldStep (k : Nat) (i : Fin 8) (b : Fin (tapeCount k) → Tape Bool)
    (p q : Mid) (d : Option Dir) (x : Option Bool)
    (E : advanceMid (fixedPorts k) p (fun j => (b j).head)=
      some (q,fieldRow (fixedPorts k) i (fun j => (b j).head) d x)) :
    let P := fixedPorts k
    ∃ z, recordLive P 1 (p,b) (q,z) ∧
      (∀ v, z (last P i v)=fieldShift (b (last P i v)) d) ∧
      z (wire P)=fieldStamp (b (wire P)) x ∧
      z P.wmark=fieldStamp (b P.wmark) (x.map (fun _ => true)) ∧ fieldFrame P i b z :=
  fieldStep_on (recordMachine (fixedPorts k)) (fixedPorts k) i (fixedFieldLayout k i) b p q d x E

private structure FieldView (P : Ports k N) (i : Fin 8) (b : Fin N → Tape Bool)
    (past todo wp mp : List Bool) : Prop where
  loan : ∀ v, b (last P i v)=prepackedWordTape past todo v
  data : b (wire P)=Tape.mk₂ wp []
  marks : b P.wmark=Tape.mk₂ mp []

private theorem fieldMarkOpen {P : Ports k N} {i : Fin 8} {b : Fin N → Tape Bool}
    {past todo wp mp : List Bool} (D : FieldView P i b past todo wp mp) :
    (b P.wmark).head=false := by
  rw [D.marks]
  rfl

private theorem fieldForward (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (G : FieldLayout P i) {exit : Mid} (C : FieldRows A P i exit)
    (b : Fin N → Tape Bool) (past todo wp mp : List Bool) (V : FieldView P i b past todo wp mp) :
    ∃ z, fieldLive A (2*todo.length+1) (.field i false,b) (.restoreStart i,z) ∧
      FieldView P i z (todo.reverse++past) [] ((prepackedField todo).reverse++wp)
        (List.replicate (2*todo.length+1) true++mp) ∧
      fieldFrame P i b z := by
  induction todo generalizing b past wp mp with
  | nil =>
    have O : (b (last P i false)).head=false := by
      rw [V.loan,recordWordHead]
      rfl
    have R : A.transition (.field i false) (fun j => (b j).head)=
        some (.restoreStart i,fieldRow P i (fun j => (b j).head) none (some false)) := by
      rw [C.forward,(appendRows P i G _ (fieldMarkOpen V)).1]
      simp only [O,Bool.false_eq_true,ite_false,fieldRow]
    obtain ⟨z,run,loan,wire,marks,frame⟩ := fieldStep_on A P i G b _ _ _ _ R
    exact ⟨z,run,⟨fun v => (loan v).trans (V.loan v),
      by rw [wire,V.data]; exact recordPopAppend wp false,
      by rw [marks,V.marks]; exact recordPopAppend mp true⟩,frame⟩
  | cons a todo ih =>
    have O : (b (last P i false)).head=true := by
      rw [V.loan,recordWordHead]
      rfl
    have R : A.transition (.field i false) (fun j => (b j).head)=
        some (.field i true,fieldRow P i (fun j => (b j).head) none (some true)) := by
      rw [C.forward,(appendRows P i G _ (fieldMarkOpen V)).1]
      simp only [O,ite_true,fieldRow]
    obtain ⟨c,tag,loan,wire,marks,frame⟩ := fieldStep_on A P i G b _ _ _ _ R
    have CV : FieldView P i c past (a::todo) (true::wp) (true::mp) :=
      ⟨fun v => (loan v).trans (V.loan v),
        by rw [wire,V.data]; exact recordPopAppend wp true,
        by rw [marks,V.marks]; exact recordPopAppend mp true⟩
    have HA : (c (last P i true)).head=a := by
      rw [CV.loan,recordWordHead]
      rfl
    have R' : A.transition (.field i true) (fun j => (c j).head)=
        some (.field i false,fieldRow P i (fun j => (c j).head) (some .right) (some a)) := by
      rw [C.forward,(appendRows P i G _ (fieldMarkOpen CV)).2]
      simp only [HA,fieldRow]
    obtain ⟨e,dig,eloan,ewire,emarks,eframe⟩ := fieldStep_on A P i G c _ _ _ _ R'
    have EV : FieldView P i e (a::past) todo (a::true::wp) (true::true::mp) :=
      ⟨fun v => by rw [eloan,CV.loan]; exact recordWordRight past todo a v,
        by rw [ewire,CV.data]; exact recordPopAppend (true::wp) a,
        by rw [emarks,CV.marks]; exact recordPopAppend (true::mp) true⟩
    obtain ⟨z,run,view,keep⟩ := ih e (a::past) (a::true::wp) (true::true::mp) EV
    have Cost : 2*(a::todo).length+1=(1+1)+(2*todo.length+1) := by
      simp only [List.length_cons]; omega
    refine ⟨z,by rw [Cost]; exact fieldLive_join A (fieldLive_join A tag dig) run,
      ⟨?_,?_,?_⟩,fieldFrame_trans (fieldFrame_trans frame eframe) keep⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using view.loan
    · simpa only [prepackedField,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
        using view.data
    · have Rn : 2*(a::todo).length+1=(2*todo.length+1)+2 := by
        simp only [List.length_cons]; omega
      rw [Rn,List.replicate_add,List.append_assoc]
      exact view.marks

private theorem fieldRestore (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (G : FieldLayout P i) {exit : Mid} (C : FieldRows A P i exit)
    (b : Fin N → Tape Bool) (p rs : List Bool)
    (L : ∀ v, b (last P i v)=(prepackedWordTape p rs v).move .left) :
    ∃ z, fieldLive A (p.length+1) (.restore i,b) (exit,z) ∧
      (∀ v, z (last P i v)=prepackedWordTape [] (p.reverse++rs) v) ∧
      z (wire P)=b (wire P) ∧ z P.wmark=b P.wmark ∧ fieldFrame P i b z := by
  induction p generalizing b rs with
  | nil =>
    have O : (b (last P i false)).head=false := by rw [L]; rfl
    have R : A.transition (.restore i) (fun j => (b j).head)=
        some (exit,fieldRow P i (fun j => (b j).head) (some .right) none) := by
      rw [C.restore]
      simp only [O,Bool.false_eq_true,ite_false]
    obtain ⟨z,run,loan,wire,marks,frame⟩ := fieldStep_on A P i G b _ _ _ _ R
    exact ⟨z,run,fun v => by rw [loan,L]; exact Tape.move_left_right (prepackedWordTape [] rs v),wire,marks,frame⟩
  | cons a p ih =>
    have O : (b (last P i false)).head=true := by
      rw [L,recordWordLeft,recordWordHead]
      rfl
    have R : A.transition (.restore i) (fun j => (b j).head)=
        some (.restore i,fieldRow P i (fun j => (b j).head) (some .left) none) := by
      rw [C.restore]
      simp only [O,ite_true]
    obtain ⟨c,left,loan,wire,marks,frame⟩ := fieldStep_on A P i G b _ _ _ _ R
    have Cl (v : Bool) : c (last P i v)=(prepackedWordTape p (a::rs) v).move .left := by
      rw [loan,L]; simp only [fieldShift,recordWordLeft]
    obtain ⟨z,run,ret,Zwire,Zmarks,Zframe⟩ := ih c (a::rs) Cl
    have Cost : (a::p).length+1=1+(p.length+1) := by simp only [List.length_cons]; omega
    exact ⟨z,by rw [Cost]; exact fieldLive_join A left run,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ret,
      Zwire.trans wire,Zmarks.trans marks,fieldFrame_trans frame Zframe⟩

/-- The actual forward loan and its own paid restore return both original
physical loan heads; they do not rewind the accumulating output. -/
private theorem fieldExact (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (G : FieldLayout P i) {exit : Mid} (C : FieldRows A P i exit)
    (b : Fin N → Tape Bool) (xs wp mp : List Bool) (V : FieldView P i b [] xs wp mp) :
    ∃ z, fieldLive A (3*xs.length+3) (.field i false,b) (exit,z) ∧
      FieldView P i z [] xs ((prepackedField xs).reverse++wp)
        (List.replicate (2*xs.length+1) true++mp) ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) := by
  obtain ⟨c,forw,CV,park⟩ := fieldForward A P i G C b [] xs wp mp V
  have R : A.transition (.restoreStart i) (fun j => (c j).head)=
      some (.restore i,fieldRow P i (fun j => (c j).head) (some .left) none) := C.turn _
  obtain ⟨e,start,loan,ewire,emarks,epark⟩ := fieldStep_on A P i G c _ _ _ _ R
  have EL (v : Bool) : e (last P i v)=(prepackedWordTape xs.reverse [] v).move .left := by
    rw [loan,CV.loan,List.append_nil]; rfl
  obtain ⟨z,rest,ret,zwire,zmarks,zpark⟩ := fieldRestore A P i G C e xs.reverse [] EL
  have Cost : 3*xs.length+3=((2*xs.length+1)+1)+(xs.reverse.length+1) := by
    rw [List.length_reverse]
    omega
  have Z : FieldView P i z [] xs ((prepackedField xs).reverse++wp)
      (List.replicate (2*xs.length+1) true++mp) :=
    ⟨by simpa only [List.reverse_reverse,List.append_nil] using ret,
      zwire.trans (ewire.trans CV.data),zmarks.trans (emarks.trans CV.marks)⟩
  refine ⟨z,by rw [Cost]; exact fieldLive_join A (fieldLive_join A forw start) rest,Z,?_⟩
  intro j W M
  by_cases H : ∃ v, j=last P i v
  · obtain ⟨v,rfl⟩ := H
    exact (Z.loan v).trans (V.loan v).symm
  · exact fieldFrame_trans (fieldFrame_trans park epark) zpark j W M (fun v E => H ⟨v,E⟩)


private theorem advanceMid_field_exact (k : Nat) (i : Fin 8)
    (b : Fin (tapeCount k) → Tape Bool) (xs wp mp : List Bool)
    (V : FieldView (fixedPorts k) i b [] xs wp mp) :
    let P := fixedPorts k
    ∃ z, recordLive P (3*xs.length+3) (.field i false,b) (fieldNext i,z) ∧
      FieldView P i z [] xs ((prepackedField xs).reverse++wp)
        (List.replicate (2*xs.length+1) true++mp) ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) :=
  fieldExact (recordMachine (fixedPorts k)) (fixedPorts k) i (fixedFieldLayout k i)
    (recordFieldRows (fixedPorts k) i) b xs wp mp V

private def listedFieldBits (loans : Fin 8 → List Bool) (is : List (Fin 8)) : List Bool :=
  is.flatMap (fun i => prepackedField (loans i))

def listedFieldTicks (loans : Fin 8 → List Bool) (is : List (Fin 8)) : Nat :=
  (is.map (fun i => 3*(loans i).length+3)).sum

private def fieldEntry : List (Fin 8) → Mid
  | [] => .wireStart
  | i::_ => .field i false

private def fieldChainFor (exit : Fin 8 → Mid) : List (Fin 8) → Bool
  | [] => true
  | i::is => decide (exit i=fieldEntry is) && fieldChainFor exit is

private abbrev fieldChain := fieldChainFor fieldNext

private def fieldLoanHeads (P : Ports k N) (loans : Fin 8 → List Bool)
    (b : Fin N → Tape Bool) : Prop :=
  ∀ i v, b (last P i v)=prepackedWordTape [] (loans i) v

def originalLoanHeads (k : Nat) (loans : Fin 8 → List Bool)
    (b : Fin (tapeCount k) → Tape Bool) : Prop :=
  ∀ i v, b (last (fixedPorts k) i v)=prepackedWordTape [] (loans i) v

private theorem fieldEncodedLength (xs : List Bool) :
    (prepackedField xs).length=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [prepackedField,List.length_cons,ih]
    omega

private theorem fieldLoanHeads_park (P : Ports k N) (G : ∀ i, FieldLayout P i)
    (loans : Fin 8 → List Bool) (b z : Fin N → Tape Bool) (L : fieldLoanHeads P loans b)
    (F : ∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) : fieldLoanHeads P loans z :=
  fun i v => (F _ (fieldWireLoan (G i) v).symm ((G i).markLoan v).symm).trans (L i v)

private theorem originalLoanHeads_park (k : Nat) (loans : Fin 8 → List Bool)
    (b z : Fin (tapeCount k) → Tape Bool)
    (L : originalLoanHeads k loans b)
    (F : ∀ j, j ≠ wire (fixedPorts k) → j ≠ (fixedPorts k).wmark → z j=b j) :
    originalLoanHeads k loans z :=
  fieldLoanHeads_park (fixedPorts k) (fixedFieldLayout k) loans b z L F

private theorem fieldOpenAfterRecord (A : FixedBitMultitape Mid N) (P : Ports k N)
    (i : Fin 8) (G : FieldLayout P i) (b : Fin N → Tape Bool) (wp mp : List Bool)
    (W : b (wire P)=Tape.mk₂ wp []) (M : b P.wmark=Tape.mk₂ mp [])
    (R : A.transition .record (fun j => (b j).head)=some (.delimiter,hold (fun j => (b j).head)))
    (Q : A.transition .delimiter (fun j => (b j).head)=
      some (.field i false,fieldRow P i (fun j => (b j).head) none (some false))) :
    ∃ c, fieldLive A 2 (.record,b) (.field i false,c) ∧
      c (wire P)=Tape.mk₂ (false::wp) [] ∧ c P.wmark=Tape.mk₂ (true::mp) [] ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → c j=b j) := by
  let h := fun j => (b j).head
  have B : A.step (.record,b)=some (.delimiter,b) := by
    rw [fieldStepOfRow A b .record .delimiter (hold h) R]
    exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self (b j)))
  obtain ⟨c,delim,L,Cw,Cm,F⟩ := fieldStep_on A P i G b _ _ _ _ Q
  refine ⟨c,fieldLive_join A (fieldLive_one A B) delim,?_,?_,?_⟩
  · rw [Cw,W]
    exact recordPopAppend wp false
  · rw [Cm,M]
    exact recordPopAppend mp true
  · intro j JW JM
    by_cases J : ∃ v, j=last P i v
    · obtain ⟨v,rfl⟩ := J
      exact L v
    · exact F j JW JM (fun v E => J ⟨v,E⟩)

/-- Compose only paths whose actual original exit is the next original
field (or the final wire-start tag). The list is proof-side. -/
private theorem fieldListed (A : FixedBitMultitape Mid N) (P : Ports k N)
    (exit : Fin 8 → Mid) (G : ∀ i, FieldLayout P i) (R : ∀ i, FieldRows A P i (exit i))
    (loans : Fin 8 → List Bool) (is : List (Fin 8)) (Valid : fieldChainFor exit is=true)
    (b : Fin N → Tape Bool) (wp mp : List Bool) (L : fieldLoanHeads P loans b)
    (W : b (wire P)=Tape.mk₂ wp []) (M : b P.wmark=Tape.mk₂ mp []) :
    ∃ z, fieldLive A (listedFieldTicks loans is) (fieldEntry is,b) (.wireStart,z) ∧
      z (wire P)=Tape.mk₂ ((listedFieldBits loans is).reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate (listedFieldBits loans is).length true++mp) [] ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) := by
  induction is generalizing b wp mp with
  | nil =>
    refine ⟨b,⟨rfl,?_⟩,W,M,fun _ _ _ => rfl⟩
    intro j J
    have N : j<0 := J
    exact (Nat.not_lt_zero _ N).elim
  | cons i is ih =>
    obtain ⟨N,B⟩ : decide (exit i=fieldEntry is)=true ∧ fieldChainFor exit is=true := by
      exact Bool.and_eq_true_iff.mp Valid
    have Next : exit i=fieldEntry is := of_decide_eq_true N
    obtain ⟨c,run,C,frame⟩ := fieldExact A P i (G i) (R i) b (loans i) wp mp ⟨L i,W,M⟩
    have L' := fieldLoanHeads_park P G loans b c L frame
    obtain ⟨z,tail,Zwire,Zmarks,Zframe⟩ := ih B c _ _ L' C.data C.marks
    refine ⟨z,?_,?_,?_,fun j J H => (Zframe j J H).trans (frame j J H)⟩
    · change fieldLive A ((3*(loans i).length+3)+listedFieldTicks loans is)
        (.field i false,b) (.wireStart,z)
      rw [← Next] at tail
      exact fieldLive_join A run tail
    · simpa only [listedFieldBits,List.flatMap_cons,List.reverse_append,List.append_assoc]
        using Zwire
    · simpa only [listedFieldBits,List.flatMap_cons,List.length_append,fieldEncodedLength,
        List.replicate_add,List.append_assoc,Nat.add_comm (2*(loans i).length+1)]
        using Zmarks

private theorem advanceMid_listed_fields_exact (k : Nat) (loans : Fin 8 → List Bool)
    (is : List (Fin 8)) (Valid : fieldChain is=true)
    (b : Fin (tapeCount k) → Tape Bool) (wp mp : List Bool)
    (L : originalLoanHeads k loans b)
    (W : b (wire (fixedPorts k))=Tape.mk₂ wp [])
    (M : b (fixedPorts k).wmark=Tape.mk₂ mp []) :
    let P := fixedPorts k
    ∃ z, recordLive P (listedFieldTicks loans is) (fieldEntry is,b) (.wireStart,z) ∧
      z (wire P)=Tape.mk₂ ((listedFieldBits loans is).reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate (listedFieldBits loans is).length true++mp) [] ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) :=
  fieldListed (recordMachine (fixedPorts k)) (fixedPorts k) fieldNext (fixedFieldLayout k)
    (recordFieldRows (fixedPorts k)) loans is Valid b wp mp L W M

/-- At the actual exhausted high-record counter, pay the two original rows
before the eight-field append. This stops before the existing wire rewind. -/
private theorem advanceMid_record_all_fields_exact (k : Nat) (loans : Fin 8 → List Bool)
    (b : Fin (tapeCount k) → Tape Bool) (wp mp : List Bool)
    (L : originalLoanHeads k loans b)
    (W : b (wire (fixedPorts k))=Tape.mk₂ wp [])
    (M : b (fixedPorts k).wmark=Tape.mk₂ mp [])
    (Empty : (b ((fixedPorts k).highMarks false)).head=false) :
    let P := fixedPorts k
    let fields := List.finRange 8
    let packet := false :: listedFieldBits loans fields
    ∃ z, recordLive P (2+listedFieldTicks loans fields) (.record,b) (.wireStart,z) ∧
      z (wire P)=Tape.mk₂ (packet.reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate packet.length true++mp) [] ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) := by
  intro P fields packet
  let h := fun j => (b j).head
  have H : h (P.highMarks false)=false := Empty
  have R : advanceMid P .record h=some (.delimiter,hold h) := by
    simp only [advanceMid,H,Bool.false_eq_true,ite_false]
  have S : h P.wmark=false := by
    change (b P.wmark).head=false
    rw [M]
    rfl
  have Q : advanceMid P .delimiter h=some (.field 0 false,fieldRow P 0 h none (some false)) := by
    simp only [advanceMid,S,Bool.false_eq_true,ite_false,fieldRow]
  obtain ⟨c,openRun,Cw,Cm,Frame⟩ :=
    fieldOpenAfterRecord (recordMachine P) P 0 (fixedFieldLayout k 0) b wp mp W M R Q
  have L' := originalLoanHeads_park k loans b c L Frame
  have Valid : fieldChain fields=true := by decide
  obtain ⟨z,run,Zw,Zm,Zfr⟩ :=
    advanceMid_listed_fields_exact k loans fields Valid c (false::wp) (true::mp) L' Cw Cm
  refine ⟨z,?_,?_,?_,fun j JW JM => (Zfr j JW JM).trans (Frame j JW JM)⟩
  · have R' : recordLive P (listedFieldTicks loans fields) (.field 0 false,c) (.wireStart,z) := run
    exact recordLive_join P openRun R'
  · simpa only [packet,List.reverse_cons,List.append_assoc,List.singleton_append] using Zw
  · have Len : packet.length=(listedFieldBits loans fields).length+1 := rfl
    rw [Len,List.replicate_add,List.append_assoc]
    exact Zm
/-- Runs the original initial cold product, the actual paid field relay
    and the unchanged original second cold product. After the second
    drain it halts; the quotient-to-FQ bridge is deliberately not included. -/
private def build (P : Ports k N) (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (Phase k hk) N :=
  let A := residentTapeMachine P.C0 (residentDenseSource k hk Hk)
  let L := residentTapeMachine P.decode oneField
  let B := residentTapeMachine P.C1 (residentDenseSource k hk Hk)
  { controlFinite := by
      let : Finite (SourceQ k hk) := A.controlFinite
      let : Finite LoadQ := L.controlFinite
      infer_instance
    transition := fun q h =>
      match q with
      | .inl a =>
        match A.transition a h with
        | some (r,act) => some (.inl r,act)
        | none =>
          match a with
          | .inr .done => some (loadTag (.inl (0,.tag)),hold h)
          | _ => none
      | .inr (.inl (.inl r)) =>
        match L.transition r h with
        | some (s,act) => some (loadTag s,act)
        | none =>
          match r with
          | .inr () => some (midTag .seekA,hold h)
          | _ => none
      | .inr (.inl (.inr .issue)) =>
        some (cold1Tag (.inl (.inl (0,.tag))),hold h)
      | .inr (.inl (.inr r)) =>
        (advanceMid P r h).map fun (s,act) => (midTag s,act)
      | .inr (.inr b) =>
        (B.transition b h).map fun (s,act) => (cold1Tag s,act) }
/-- The actual local control at the first cold loader, for projection
    into a caller whose board already holds the literal escaped wire. -/
def start (k : Nat) (hk : 0<k) : Phase k hk := .inl (.inl (.inl (0,.tag)))

/-- The actual cold C1 gate, before its original paid loader has run. -/
def nextStart (k : Nat) (hk : 0<k) : Phase k hk :=
  cold1Tag (.inl (.inl (0,.tag)))

/-- This source executes the two literal cold products and their first
    relay. No theorem of a successful inlet or paid transition is yet
    supplied. The third engine is reserved but unselected in this piece. -/
def machine {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (Phase k hk) (tapeCount k) :=
  build (fixedPorts k) hk Hk

/-- Only live edges are transported. At the old first halt the caller
    may take a different gated transition; the prefix never takes it. -/
private theorem live_prefix {Q R : Type} {m n : Nat}
    (A : FixedBitMultitape Q m) (B : FixedBitMultitape R n)
    (emb : FixedBitMultitape.Config Q m → FixedBitMultitape.Config R n)
    (stepExact : ∀ {s z}, A.step s=some z → B.step (emb s)=some (emb z))
    (fuel : Nat) (s : FixedBitMultitape.Config Q m)
    (Live : ∀ i<fuel, A.step (A.run i s)≠none) :
    B.run fuel (emb s)=emb (A.run fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases E : A.step s with
    | none => exact (Live 0 (Nat.zero_lt_succ fuel) E).elim
    | some z =>
      have F := stepExact E
      have L (i : Nat) (I : i<fuel) : A.step (A.run i z)≠none := by
        have K : A.run (i+1) s=A.run i z := by
          simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
        rw [← K]
        exact Live (i+1) (Nat.succ_lt_succ I)
      simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,F,Option.getD_some] using ih z L

private def loadLift {hk : 0<k} (s : FixedBitMultitape.Config LoadQ N) :
    FixedBitMultitape.Config (Phase k hk) N :=
  (loadTag s.1,s.2)

private theorem loadStep (P : Ports k N) (hk : 0<k) (Hk : 1<k)
    {s z : FixedBitMultitape.Config LoadQ N}
    (E : (residentTapeMachine P.decode oneField).step s=some z) :
    (build P hk Hk).step (loadLift s)=some (loadLift z) := by
  rcases s with ⟨q,b⟩
  let L := residentTapeMachine P.decode oneField
  change (L.transition q (fun i => (b i).head)).map _=some z at E
  cases V : L.transition q (fun i => (b i).head) with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨r,row⟩
    rw [V] at E
    cases E
    unfold FixedBitMultitape.step
    change (match L.transition q (fun i => (b i).head) with
      | some (s,act) => some (loadTag s,act)
      | none => match q with
        | .inr () => some (midTag .seekA,hold (fun i => (b i).head))
        | _ => none).map _=_
    rw [V]
    rfl

/-- The actual first relay loads the same escaped answer of C0 into
its original dividend pair. Only the live rows of that decoder's first
halt are charged between the two stationary caller gates. The old
wire's exact cursor and every unselected tape are retained. -/
private theorem firstRelay_decode (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapeCount k) → Tape Bool) (bits past rest : List Bool)
    (wireIn : b (engineAddress k 0 0)=Tape.mk₂ past (prepackedField bits++rest))
    (blank : ∀ v, b (dividendAddress k v)=prepackedWordTape [] [] v) :
    ∃ (i : Nat) (out : Fin (tapeCount k) → Tape Bool),
      i ≤ prepackedFieldTicks bits ∧
      (machine hk Hk).run (i+2) (.inl (.inr .done),b)=(midTag .seekA,out) ∧
      (∀ j < i+2, (machine hk Hk).step
        ((machine hk Hk).run j (.inl (.inr .done),b))≠none) ∧
      out (engineAddress k 0 0)=Tape.mk₂ ((prepackedField bits).reverse++past) rest ∧
      (∀ v, out (dividendAddress k v)=prepackedWordTape [] bits v) ∧
      ∀ j, (decoder k).select j=none → out j=b j := by
  let M := machine hk Hk
  let D := decoder k
  let L := residentTapeMachine D oneField
  let x : FixedBitMultitape.Config LoadQ (tapeCount k) := (.inl (0,.tag),b)
  let t := prepackedFieldTicks bits
  let w := Tape.mk₂ ((prepackedField bits).reverse++past) rest
  let y : FixedBitMultitape.Config LoadQ 3 :=
    (.inr (),Fin.cases w (prepackedWordTape [] bits ∘ fun j => decide (j=1)))
  have Inj : Function.Injective localPair := by decide
  have B : residentTapeView D x =
      (.inl (0,.tag),Fin.cases (Tape.mk₂ past (prepackedField bits++rest))
        (prepackedInstall localPair (prepackedWordTape [] []) (fun j => b (D.address j.succ)))) := by
    refine Prod.ext rfl (funext fun j => ?_)
    fin_cases j
    · exact wireIn
    · exact blank false
    · exact blank true
  have V : residentTapeView D (L.run t x)=y := by
    rw [(residentTapeRun D oneField x t).1,B]
    have R := prepackedMultitape_field noCore () (fun (_ : Fin 1) => localPair)
      0 Inj bits past rest (fun j => b (D.address j.succ))
    refine R.trans (Prod.ext rfl (funext fun j => ?_))
    fin_cases j <;> rfl
  have Exit : (L.run t x).1=.inr () := congrArg Prod.fst V
  have Halt : L.step (L.run t x)=none := by
    unfold FixedBitMultitape.step
    rw [Exit]
    rfl
  obtain ⟨i,Bound,First⟩ := FixedBitMultitape.runToHalt_of_run L x t Halt
  obtain ⟨Run,_,Live⟩ := FixedBitMultitape.runToHalt_spec L x t i (L.run t x) First
  let out := (L.run t x).2
  have Y : L.run t x=(.inr (),out) := Prod.ext Exit rfl
  have In : M.step (.inl (.inr .done),b)=some (loadLift (hk:=hk) x) := by
    change some (loadTag x.1,fun j => (b j).write (b j).head)=_
    rw [funext fun j => Tape.write_self (b j)]
    rfl
  have Out : M.step (loadLift (hk:=hk) (L.run t x))=some (midTag .seekA,out) := by
    rw [Y]
    change some (midTag .seekA,fun j => (out j).write (out j).head)=_
    rw [funext fun j => Tape.write_self (out j)]
  have Front (n : Nat) : M.run (n+1) (.inl (.inr .done),b)=M.run n (loadLift x) := by
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,In,Option.getD_some]
  have Prefix (j : Nat) (J : j ≤ i) :
      M.run j (loadLift x)=loadLift (L.run j x) :=
    live_prefix L M loadLift (fun E => loadStep (fixedPorts k) hk Hk E)
      j x (fun p H => Live p (lt_of_lt_of_le H J))
  refine ⟨i,out,Bound,?_,?_,?_,?_,(residentTapeRun D oneField x t).2⟩
  · rw [Front,FixedBitMultitape.run_add,Prefix i le_rfl,Run]
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Out,Option.getD_some]
  · intro j J
    cases j with
    | zero =>
      change M.step (.inl (.inr .done),b)≠none
      rw [In]
      exact Option.some_ne_none _
    | succ j =>
      have K : j ≤ i := by omega
      change M.step (M.run (j+1) (.inl (.inr .done),b))≠none
      rw [Front,Prefix j K]
      rcases lt_or_eq_of_le K with P|rfl
      · cases E : L.step (L.run j x) with
        | none => exact (Live j P E).elim
        | some z =>
          change (build (fixedPorts k) hk Hk).step (loadLift (L.run j x))≠none
          rw [loadStep (fixedPorts k) hk Hk E]
          exact Option.some_ne_none _
      · rw [Run,Out]
        exact Option.some_ne_none _
  · exact congrFun (congrArg Prod.snd V) 0
  · intro v
    cases v
    · exact congrFun (congrArg Prod.snd V) 1
    · exact congrFun (congrArg Prod.snd V) 2

/-- Relabel the live relay without changing a single numbered tape. -/
private def recordLift {hk : 0<k} (s : FixedBitMultitape.Config Mid N) :
    FixedBitMultitape.Config (Phase k hk) N :=
  (midTag s.1,s.2)

private theorem recordStep_lift (hk : 0<k) (Hk : 1<k)
    {s z : FixedBitMultitape.Config Mid (tapeCount k)}
    (E : (recordMachine (fixedPorts k)).step s=some z) :
    (machine hk Hk).step (recordLift s)=some (recordLift z) := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  change (advanceMid (fixedPorts k) q h).map _=some z at E
  have H : q≠.issue := by
    rintro rfl
    cases E
  have R : (machine hk Hk).transition (midTag q) h =
      (advanceMid (fixedPorts k) q h).map (fun (t,row) => (midTag t,row)) := by
    cases q <;> first | exact (H rfl).elim | rfl
  cases V : advanceMid (fixedPorts k) q h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨r,row⟩
    rw [V] at E
    cases E
    unfold FixedBitMultitape.step
    change ((machine hk Hk).transition (midTag q) h).map _=_
    rw [R,V]
    rfl

/-- Only the proved live local rows are executed on the full board. An
    intermediate endpoint can be reused without taking its next gate. -/
private theorem recordLive_lift (hk : 0<k) (Hk : 1<k) {i : Nat}
    {s t : FixedBitMultitape.Config Mid (tapeCount k)}
    (A : recordLive (fixedPorts k) i s t) :
    (machine hk Hk).run i (recordLift s)=recordLift t ∧
    ∀ j < i, (machine hk Hk).step ((machine hk Hk).run j (recordLift s))≠none := by
  have P (j : Nat) (J : j ≤ i) :
      (machine hk Hk).run j (recordLift s)=
        recordLift ((recordMachine (fixedPorts k)).run j s) :=
    live_prefix (recordMachine (fixedPorts k)) (machine hk Hk) recordLift
      (fun E => recordStep_lift hk Hk E) j s (fun p H => A.2 p (lt_of_lt_of_le H J))
  refine ⟨(P i le_rfl).trans (congrArg recordLift A.1),?_⟩
  intro j J
  rw [P j (Nat.le_of_lt J)]
  cases E : (recordMachine (fixedPorts k)).step ((recordMachine (fixedPorts k)).run j s) with
  | none => exact (A.2 j J E).elim
  | some z =>
    rw [recordStep_lift hk Hk E]
    exact Option.some_ne_none _

/-- At the relay's local stop the full controller pays its original
    stationary issue row, preserving literally every tape of the relay. -/
private theorem recordLive_issue (hk : 0<k) (Hk : 1<k) {i : Nat}
    {s : FixedBitMultitape.Config Mid (tapeCount k)} {b : Fin (tapeCount k) → Tape Bool}
    (A : recordLive (fixedPorts k) i s (.issue,b)) :
    (machine hk Hk).run (i+1) (recordLift s)=(nextStart k hk,b) ∧
    ∀ j < i+1, (machine hk Hk).step ((machine hk Hk).run j (recordLift s))≠none := by
  obtain ⟨R,L⟩ := recordLive_lift hk Hk A
  have G : (machine hk Hk).step (recordLift (.issue,b))=some (nextStart k hk,b) := by
    change some (nextStart k hk,fun j => (b j).write (b j).head)=_
    rw [funext fun j => Tape.write_self (b j)]
  refine ⟨?_,?_⟩
  · rw [FixedBitMultitape.run_add,R]
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,G,Option.getD_some]
  · intro j J
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp J) with H|rfl
    · exact L j H
    · rw [R,G]
      exact Option.some_ne_none _

private theorem firstRelay_escape_field (xs tail : List Bool) :
    recordPopEsc xs++prepackedField tail=prepackedField (xs++tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [recordPopEsc,List.flatMap_cons,List.cons_append,List.nil_append]
    exact congrArg (fun z => true::x::z) ih

private theorem firstRelay_escape_blocks (blocks : List (List Bool)) :
    blocks.flatMap recordPopEsc++[false]=prepackedField blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons xs tail ih =>
    rw [List.flatMap_cons,List.flatten_cons,List.append_assoc,ih,firstRelay_escape_field]

private theorem firstRelay_escape_length (ruler : List Bool) (blocks : List (List Bool))
    (lengths : ∀ xs ∈ blocks, xs.length=ruler.length) :
    (blocks.flatMap recordPopEsc).length=(2*ruler.length)*blocks.length := by
  induction blocks with
  | nil => simp
  | cons xs tail ih =>
    have E := congrArg List.length (firstRelay_escape_field xs [])
    have H : (recordPopEsc xs).length=2*ruler.length := by
      simp only [List.length_append,List.append_nil,fieldEncodedLength,List.length_nil] at E
      have W : xs.length=ruler.length := lengths xs (by simp)
      omega
    rw [List.flatMap_cons,List.length_append,H,ih (fun ys Y => lengths ys (List.mem_cons_of_mem _ Y)),
      List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- The same admitted first relay, retaining also the physical state
needed by the next relay. The old counter is right-fenced, the wire's
occupied marks are rewound, and the third bank has not moved. -/
theorem firstRelay_uniform_retained (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapeCount k) → Tape Bool) (low : List Bool) (blocks : List (List Bool))
    (loans : Fin 8 → List Bool)
    (highNonempty : blocks≠[]) (widthNonempty : loans 6≠[])
    (lengths : ∀ xs ∈ blocks, xs.length=(loans 6).length)
    (oldWire : b (engineAddress k 0 0)=Tape.mk₁
      (prepackedField (low++(blocks.flatMap List.reverse).reverse)))
    (blankA : ∀ v, b (dividendAddress k v)=prepackedWordTape [] [] v)
    (blankTmp : ∀ v, b (temporaryAddress k v)=prepackedWordTape [] [] v)
    (count : ∀ v, b (highMarksAddress k v)=prepackedWordTape []
      (List.replicate blocks.length true) v)
    (loanHeads : originalLoanHeads k loans b)
    (blankWire : b (engineAddress k 1 1)=Tape.mk₁ [])
    (blankMark : b (wireMarksAddress k)=Tape.mk₁ []) :
    let raw := low++(blocks.flatMap List.reverse).reverse
    let packet := bootWire (blocks.flatten::List.ofFn loans)
    let localTicks := raw.length+1 + (3*(loans 6).length+4)*blocks.length +
      (2+listedFieldTicks loans (List.finRange 8)) + (packet.length+2)
    ∃ (n : Nat) (out : Fin (tapeCount k) → Tape Bool),
      n ≤ prepackedFieldTicks raw+2+(localTicks+1) ∧
      (machine hk Hk).run n (.inl (.inr .done),b)=(nextStart k hk,out) ∧
      (∀ j < n, (machine hk Hk).step
        ((machine hk Hk).run j (.inl (.inr .done),b))≠none) ∧
      out (engineAddress k 1 1)=Tape.mk₁ packet ∧
      (∀ v, out (dividendAddress k v)=
        (prepackedWordTape low.reverse ((blocks.flatMap List.reverse).reverse) v).move .left) ∧
      originalLoanHeads k loans out ∧
      (∀ i : Fin (engineSpan k), i≠1 → out (engineAddress k 1 i)=b (engineAddress k 1 i)) ∧
      out (wireMarksAddress k)=Tape.mk₁ (List.replicate packet.length true) ∧
      (∀ v, out (highMarksAddress k v)=prepackedWordTape (List.replicate blocks.length true) [] v) ∧
      (∀ v, out (temporaryAddress k v)=prepackedWordTape [] [] v) ∧
      (∀ i : Fin (engineSpan k), out (engineAddress k 2 i)=b (engineAddress k 2 i)) ∧
      out (engineAddress k 0 1)=b (engineAddress k 0 1) := by
  intro raw packet localTicks
  let P := fixedPorts k
  let D := fixedRecordApart k
  let ruler := loans 6
  have Last (i : Fin 8) (v : Bool) : last P i v=loanAtIndex k i v := by
    cases v <;> rfl
  have LoanOuter (i : Fin 8) (v : Bool) (j : Fin 23) (J : 16≤j.val) :
      last P i v≠outerAddress k j := by
    rw [Last]
    intro E
    have H := congrArg Fin.val (outerAddress_injective k E)
    have I := i.isLt
    change 2*i.val+bitOffset v=j.val at H
    cases v <;> simp only [bitOffset,ite_true,ite_false,Bool.false_eq_true] at H <;> omega
  have LoanWire (i : Fin 8) (v : Bool) : last P i v≠wire P := by
    rw [Last]
    exact (engineAddress_ne_outer k 1 1 _).symm
  have LoanMark (i : Fin 8) (v : Bool) : last P i v≠P.wmark := by
    rw [Last]
    exact (wireMark_ne_loan k i v).symm
  have DecodeOther (j : Fin (tapeCount k)) (J : j≠engineAddress k 0 0)
      (A : ∀ v, j≠P.a v) : (decoder k).select j=none := by
    change selectThree (engineAddress k 0 0) (P.a false) (P.a true) j=none
    simp only [selectThree,ite_eq_right J,ite_eq_right (A false),ite_eq_right (A true)]
  have Emitted : b (engineAddress k 0 0)=Tape.mk₂ [] (prepackedField raw++[]) := by
    simpa only [Tape.mk₁,List.append_nil] using oldWire
  obtain ⟨i,c,IB,Decode,Live,_,Aw,CFrame⟩ :=
    firstRelay_decode hk Hk b raw [] [] Emitted blankA
  have ApartA (j : Fin 23) (F : j≠16) (T : j≠17) (v : Bool) :
      outerAddress k j≠P.a v := by
    intro E
    cases v
    · exact F (outerAddress_injective k E)
    · exact T (outerAddress_injective k E)
  have Couter (j : Fin 23) (F : j≠16) (T : j≠17) : c (outerAddress k j)=b (outerAddress k j) :=
    CFrame _ (DecodeOther _ (engineAddress_ne_outer k 0 0 j).symm (ApartA j F T))
  have Cwidth : c (wd P false)=prepackedWordTape [] ruler false :=
    (Couter 12 (by decide) (by decide)).trans (loanHeads 6 false)
  have Armed : seekAArmed P c := by
    have H (v : Bool) : c (P.highMarks v)=
        prepackedWordTape [] (List.replicate blocks.length true) v := by
      cases v
      · exact (Couter 20 (by decide) (by decide)).trans (count false)
      · exact (Couter 21 (by decide) (by decide)).trans (count true)
    refine ⟨?_,?_,?_⟩
    · rw [H false,recordWordHead]
      cases blocks with
      | nil => exact (highNonempty rfl).elim
      | cons _ _ => rfl
    · rw [H true,recordWordHead]
      cases blocks with
      | nil => exact (highNonempty rfl).elim
      | cons _ _ => rfl
    · rw [Cwidth,recordWordHead]
      cases W : ruler with
      | nil => exact (widthNonempty W).elim
      | cons _ _ => rfl
  obtain ⟨r,Seek,Ahead,SFrame⟩ := advanceMid_seekA_exact P D c [] raw Aw Armed
  have Kept (j : Fin (tapeCount k)) (I : j≠engineAddress k 0 0)
      (J : ∀ v, j≠P.a v) : r j=b j :=
    (SFrame j J).trans (CFrame j (DecodeOther j I J))
  have OuterKept (j : Fin 23) (F : j≠16) (T : j≠17) : r (outerAddress k j)=b (outerAddress k j) :=
    Kept _ (engineAddress_ne_outer k 0 0 j).symm (ApartA j F T)
  have LoanKept (i : Fin 8) (v : Bool) : r (last P i v)=b (last P i v) := by
    apply Kept
    · rw [Last]
      exact (engineAddress_ne_outer k 0 0 _).symm
    · intro w
      cases w
      · exact LoanOuter i v 16 (by decide)
      · exact LoanOuter i v 17 (by decide)
  have View : TakeView P r (blocks.flatMap List.reverse) low.reverse [] [] ruler [] := by
    refine ⟨?_,fun v => (LoanKept 6 v).trans (loanHeads 6 v),?_⟩
    · intro v
      change r (P.a v)=_
      simpa only [raw,List.reverse_append,List.reverse_reverse,List.append_nil] using Ahead v
    · intro v
      cases v
      · exact (OuterKept 18 (by decide) (by decide)).trans (blankTmp false)
      · exact (OuterKept 19 (by decide) (by decide)).trans (blankTmp true)
  have Count (v : Bool) : r (P.highMarks v)=prepackedWordTape []
      (List.replicate blocks.length true++[]) v := by
    rw [List.append_nil]
    cases v
    · exact (OuterKept 20 (by decide) (by decide)).trans (count false)
    · exact (OuterKept 21 (by decide) (by decide)).trans (count true)
  have BlankW : r (wire P)=Tape.mk₂ [] [] := by
    refine (Kept _ (engineAddress_ne_of_engine_ne (by decide : (1 : Fin 3)≠0) 1 0) ?_).trans blankWire
    intro v
    cases v <;> exact engineAddress_ne_outer k 1 1 _
  have BlankM : r P.wmark=Tape.mk₂ [] [] :=
    (OuterKept 22 (by decide) (by decide)).trans blankMark
  obtain ⟨q,Scan,Afinal,Width,Tmp,Counter,Data,Marks,BFrame⟩ :=
    advanceMid_blocks_exact P D blocks r low.reverse [] ruler [] [] [] []
      (fun xs X => (lengths xs X).symm) View Count BlankW BlankM
  have Loans : originalLoanHeads k loans q := by
    intro i v
    by_cases I : i=6
    · subst i
      exact Width v
    · have TakeOther (p : Fin 3) (w : Bool) : last P i v≠takePair P p w := by
        fin_cases p
        · cases w
          · exact LoanOuter i v 16 (by decide)
          · exact LoanOuter i v 17 (by decide)
        · change last P i v≠last P 6 w
          rw [Last,Last]
          exact loanAtIndex_ne_of_role_ne k i 6 v w (Or.inl I)
        · cases w
          · exact LoanOuter i v 18 (by decide)
          · exact LoanOuter i v 19 (by decide)
      have HighOther (w : Bool) : last P i v≠P.highMarks w := by
        cases w
        · exact LoanOuter i v 20 (by decide)
        · exact LoanOuter i v 21 (by decide)
      exact (BFrame _ TakeOther HighOther (LoanWire i v) (LoanMark i v)).trans
        ((LoanKept i v).trans (loanHeads i v))
  have Empty : (q (P.highMarks false)).head=false := by
    rw [Counter false,recordWordHead]
    rfl
  obtain ⟨o,Fields,FieldsData,FieldsMarks,FFrame⟩ :=
    advanceMid_record_all_fields_exact k loans q _ _ Loans Data Marks Empty
  let esc := blocks.flatMap recordPopEsc
  let suffix := false::listedFieldBits loans (List.finRange 8)
  have Packet : packet=esc++suffix := by
    change (blocks.flatten::List.ofFn loans).flatMap prepackedField=_
    simp only [List.flatMap_cons,List.ofFn_eq_map,List.flatMap_map]
    change prepackedField blocks.flatten++listedFieldBits loans (List.finRange 8)=_
    rw [← firstRelay_escape_blocks,List.append_assoc,List.singleton_append]
  have Data' : o (wire P)=Tape.mk₂ packet.reverse [] := by
    rw [FieldsData,Packet,List.reverse_append,List.append_nil]
  have Marks' : o P.wmark=Tape.mk₂ (List.replicate packet.length true) [] := by
    rw [FieldsMarks,Packet,List.length_append,Nat.add_comm esc.length,List.replicate_add,
      firstRelay_escape_length ruler blocks lengths,List.append_nil]
  obtain ⟨out,Rewind,Wire,RewoundMark,RFrame⟩ :=
    advanceMid_wire_exact P (engineAddress_ne_outer k 1 1 22) o packet Data' Marks'
  have All : recordLive P localTicks (.seekA,c) (.issue,out) :=
    recordLive_join P (recordLive_join P (recordLive_join P Seek Scan) Fields) Rewind
  obtain ⟨Issue,IssueLive⟩ := recordLive_issue hk Hk All
  have TailFrame (j) (X : j≠wire P) (Y : j≠P.wmark) : out j=q j :=
    (RFrame j X Y).trans (FFrame j X Y)
  have EngineFrame (e : Fin 3) (j : Fin (engineSpan k))
      (E : engineAddress k e j≠engineAddress k 0 0)
      (X : engineAddress k e j≠wire P) : out (engineAddress k e j)=b (engineAddress k e j) := by
    let a := engineAddress k e j
    have O (i : Fin 23) : a≠outerAddress k i := engineAddress_ne_outer k e j i
    have Y : a≠P.wmark := O 22
    have T (i : Fin 3) (v : Bool) : a≠takePair P i v := by
      fin_cases i <;> cases v <;> exact O _
    have H (v : Bool) : a≠P.highMarks v := by cases v <;> exact O _
    exact (TailFrame a X Y).trans <| (BFrame a T H X Y).trans <|
      Kept a E (T 0)
  refine ⟨(i+2)+(localTicks+1),out,by omega,?_,?_,Wire,?_,
    originalLoanHeads_park k loans q out Loans TailFrame,?_,RewoundMark,?_,?_,?_,?_⟩
  · rw [FixedBitMultitape.run_add,Decode]
    exact Issue
  · intro j J
    by_cases H : j < i+2
    · exact Live j H
    · have B : j-(i+2) < localTicks+1 := by omega
      rw [show j=(i+2)+(j-(i+2)) by omega,FixedBitMultitape.run_add,Decode]
      exact IssueLive _ B
  · intro v
    exact (TailFrame _ (D.sourceWire v) (D.sourceMark v)).trans (by
      simpa only [List.append_nil] using Afinal v)
  · intro j J
    let a := engineAddress k 1 j
    have X : a≠wire P := by
      intro E
      have H : canonicalAddress k (.inl (1,j))=canonicalAddress k (.inl (1,1)) := E
      exact J (congrArg Prod.snd (Sum.inl.inj (canonicalAddress_injective k H)))
    exact EngineFrame 1 j (engineAddress_ne_of_engine_ne (by decide) j 0) X
  · intro v
    exact (TailFrame _ (D.highWire v) (D.highMark v)).trans (by
      simpa only [List.append_nil] using Counter v)
  · intro v
    exact (TailFrame _ (D.pop.tmpWire v) (D.pop.tmpMark v)).trans (Tmp v)
  · intro j
    exact EngineFrame 2 j (engineAddress_ne_of_engine_ne (by decide) j 0)
      (engineAddress_ne_of_engine_ne (by decide) j 1)
  · refine EngineFrame 0 1 ?_ (engineAddress_ne_of_engine_ne (by decide) 1 1)
    intro E
    have H := congrArg Fin.val E
    change 0*engineSpan k+1=0*engineSpan k+0 at H
    omega

/-- An admitted literal C0 answer reaches the original C1 loader without
running a C1 row. The scan order is highest block first, each block
low bit first; the retained A has the exact physical split at that
boundary. All eight input loans are returned at their original heads. -/
theorem firstRelay_uniform (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapeCount k) → Tape Bool) (low : List Bool) (blocks : List (List Bool))
    (loans : Fin 8 → List Bool)
    (highNonempty : blocks≠[]) (widthNonempty : loans 6≠[])
    (lengths : ∀ xs ∈ blocks, xs.length=(loans 6).length)
    (oldWire : b (engineAddress k 0 0)=Tape.mk₁
      (prepackedField (low++(blocks.flatMap List.reverse).reverse)))
    (blankA : ∀ v, b (dividendAddress k v)=prepackedWordTape [] [] v)
    (blankTmp : ∀ v, b (temporaryAddress k v)=prepackedWordTape [] [] v)
    (count : ∀ v, b (highMarksAddress k v)=prepackedWordTape []
      (List.replicate blocks.length true) v)
    (loanHeads : originalLoanHeads k loans b)
    (blankWire : b (engineAddress k 1 1)=Tape.mk₁ [])
    (blankMark : b (wireMarksAddress k)=Tape.mk₁ []) :
    let raw := low++(blocks.flatMap List.reverse).reverse
    let packet := bootWire (blocks.flatten::List.ofFn loans)
    let localTicks := raw.length+1 + (3*(loans 6).length+4)*blocks.length +
      (2+listedFieldTicks loans (List.finRange 8)) + (packet.length+2)
    ∃ (n : Nat) (out : Fin (tapeCount k) → Tape Bool),
      n ≤ prepackedFieldTicks raw+2+(localTicks+1) ∧
      (machine hk Hk).run n (.inl (.inr .done),b)=(nextStart k hk,out) ∧
      (∀ j < n, (machine hk Hk).step
        ((machine hk Hk).run j (.inl (.inr .done),b))≠none) ∧
      out (engineAddress k 1 1)=Tape.mk₁ packet ∧
      (∀ v, out (dividendAddress k v)=
        (prepackedWordTape low.reverse ((blocks.flatMap List.reverse).reverse) v).move .left) ∧
      originalLoanHeads k loans out ∧
      ∀ i : Fin (engineSpan k), i≠1 → out (engineAddress k 1 i)=b (engineAddress k 1 i) := by
  obtain ⟨n,out,cap,run,live,wire,dividend,loan,keep,_⟩ :=
    firstRelay_uniform_retained hk Hk b low blocks loans highNonempty widthNonempty lengths
      oldWire blankA blankTmp count loanHeads blankWire blankMark
  exact ⟨n,out,cap,run,live,wire,dividend,loan,keep⟩

-- Add inside ColdFirstRelay, immediately before namespace F7Fixture.
-- Exact controller inspected: SHA256 73b622b336ff48e35e4730aeed4a07c7acdb618bce793094c3dd53c82c96253b.
-- Source-only diagnostic repair, not rerun. Based on frame-first-errors.log for frame a203da17.

private def relayAddr (k : Nat) : Fin 25 → Fin (tapeCount k) :=
  Fin.cases (engineAddress k 0 0)
    (Fin.cases (engineAddress k 1 1) (outerAddress k))

private theorem firstWire_ne_secondWire (k : Nat) :
    engineAddress k 0 0 ≠ engineAddress k 1 1 :=
  engineAddress_ne_of_engine_ne (by decide) _ _

private def relaySelect (k : Nat) (j : Fin (tapeCount k)) : Option (Fin 25) :=
  if j = engineAddress k 0 0 then some 0
  else if j = engineAddress k 1 1 then some 1
  else if H : 3*engineSpan k ≤ j.val then
    some ((⟨j.val-3*engineSpan k, by
      have B : j.val < 3*engineSpan k+23 := j.isLt
      omega⟩ : Fin 23).succ.succ)
  else none

/-- Only the old answer, the next input, and the 23 outer roles. -/
def relaySupport (k : Nat) : ResidentTapeLanes 25 (tapeCount k) where
  address := relayAddr k
  select := relaySelect k
  selected i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
    · simp [relayAddr,relaySelect]
    · change relaySelect k (engineAddress k 1 1)=some 1
      rw [relaySelect,ite_eq_right (Ne.symm (firstWire_ne_secondWire k)),ite_eq_left rfl]
    · change relaySelect k (outerAddress k a)=some a.succ.succ
      have H : 3*engineSpan k ≤ (outerAddress k a).val := by
        change 3*engineSpan k ≤ 3*engineSpan k+a.val
        omega
      rw [relaySelect,ite_eq_right (Ne.symm (engineAddress_ne_outer k 0 0 a)),
        ite_eq_right (Ne.symm (engineAddress_ne_outer k 1 1 a)),dite_eq_left H]
      apply congrArg some
      apply Fin.ext
      change 3*engineSpan k+a.val-3*engineSpan k+1+1=a.val+1+1
      omega
  exactSelect j i E := by
    by_cases A : j=engineAddress k 0 0
    · rw [relaySelect,ite_eq_left A] at E
      have I := Option.some.inj E
      subst i
      exact A.symm
    · by_cases B : j=engineAddress k 1 1
      · rw [relaySelect,ite_eq_right A,ite_eq_left B] at E
        have I := Option.some.inj E
        subst i
        exact B.symm
      · by_cases H : 3*engineSpan k ≤ j.val
        · rw [relaySelect,ite_eq_right A,ite_eq_right B,dite_eq_left H] at E
          have I := Option.some.inj E
          subst i
          apply Fin.ext
          change 3*engineSpan k+(j.val-3*engineSpan k)=j.val
          omega
        · simp [relaySelect,A,B,H] at E

private def On (S : ResidentTapeLanes m N) (j : Fin N) : Prop :=
  ∃ i, S.address i=j
private def Heads (S : ResidentTapeLanes m N) (h g : Fin N → Bool) : Prop :=
  ∀ i, h (S.address i)=g (S.address i)
private def Rows (S : ResidentTapeLanes m N) (h : Fin N → Bool) (a b : Row N) : Prop :=
  ∀ j, a j=if S.select j=none then (h j,none) else b j

private inductive Related {Q : Type} (S : ResidentTapeLanes m N) (h : Fin N → Bool) :
    Option (Q × Row N) → Option (Q × Row N) → Prop
  | halt : Related S h none none
  | move (q : Q) (a b : Row N) (W : Rows S h a b) :
      Related S h (some (q,a)) (some (q,b))

private theorem on_select {S : ResidentTapeLanes m N} {j : Fin N} (C : On S j) :
    S.select j ≠ none := by
  obtain ⟨i,rfl⟩ := C
  rw [S.selected]
  simp

private theorem read_on {S : ResidentTapeLanes m N} {h g : Fin N → Bool}
    (H : Heads S h g) {j : Fin N} (C : On S j) : h j=g j := by
  obtain ⟨i,rfl⟩ := C
  exact H i

private theorem row_on {S : ResidentTapeLanes m N} {h : Fin N → Bool} {a b : Row N}
    (W : Rows S h a b) {j : Fin N} (C : On S j) : a j=b j := by
  simpa only [ite_eq_right (on_select C)] using W j

private theorem rows_hold {S : ResidentTapeLanes m N} {h g : Fin N → Bool}
    (H : Heads S h g) : Rows S h (hold h) (hold g) := by
  intro j
  cases E : S.select j with
  | none => simp [hold]
  | some i =>
    have K := read_on H ⟨i,S.exactSelect j i E⟩
    simp [hold,K]

private theorem rows_put {S : ResidentTapeLanes m N} {h : Fin N → Bool}
    {a b : Row N} (W : Rows S h a b) {i : Fin N} (C : On S i) (z : Bool × Option Dir) :
    Rows S h (put a i z) (put b i z) := by
  intro j
  by_cases E : j=i
  · subst j
    simp [put,on_select C]
  · simpa only [put,ite_eq_right E] using W j

private theorem rows_keep {S : ResidentTapeLanes m N} {h g : Fin N → Bool}
    (H : Heads S h g) {a b : Row N} (W : Rows S h a b) {i : Fin N} (C : On S i) (d : Dir) :
    Rows S h (keepMove h a i d) (keepMove g b i d) := by
  unfold keepMove
  rw [read_on H C]
  exact rows_put W C _

private theorem rows_pair {S : ResidentTapeLanes m N} {h g : Fin N → Bool}
    (H : Heads S h g) {a b : Row N} (W : Rows S h a b) {p : Pair N}
    (C : ∀ v, On S (p v)) (d : Dir) :
    Rows S h (movePair h a p d) (movePair g b p d) :=
  rows_keep H (rows_keep H W (C false) d) (C true) d

private theorem rows_set {S : ResidentTapeLanes m N} {h : Fin N → Bool}
    {a b : Row N} (W : Rows S h a b) {p : Pair N} (C : ∀ v, On S (p v))
    (o v : Bool) (d : Dir) : Rows S h (setPair a p o v d) (setPair b p o v d) :=
  rows_put (rows_put W (C false) _) (C true) _

private theorem related_map {Q R : Type} {S : ResidentTapeLanes m N} {h : Fin N → Bool}
    {a b : Option (Q × Row N)} (W : Related S h a b) (f : Q → R) :
    Related S h
      (a.map fun (q,r) => (f q,r))
      (b.map fun (q,r) => (f q,r)) := by
  cases W with
  | halt => exact .halt
  | move q a b W => exact .move (f q) a b W

private theorem related_sublayout {Q : Type} {S : ResidentTapeLanes m N}
    (L : ResidentTapeLanes l N) (A : FixedBitMultitape Q l)
    (C : ∀ i, On S (L.address i)) {h g : Fin N → Bool} (H : Heads S h g) (q : Q) :
    Related S h ((residentTapeMachine L A).transition q h) ((residentTapeMachine L A).transition q g) := by
  have E : (fun i => h (L.address i))=(fun i => g (L.address i)) :=
    funext fun i => read_on H (C i)
  change Related S h ((A.transition q (fun i => h (L.address i))).map _)
    ((A.transition q (fun i => g (L.address i))).map _)
  rw [E]
  cases U : A.transition q (fun i => g (L.address i)) with
  | none => exact .halt
  | some u =>
    rcases u with ⟨q',r⟩
    refine .move q' _ _ ?_
    intro j
    change (match L.select j with | some i => r i | none => (h j,none)) =
      if S.select j=none then (h j,none)
      else (match L.select j with | some i => r i | none => (g j,none))
    cases F : L.select j with
    | none =>
      cases G : S.select j with
      | none => rfl
      | some i =>
        have K := read_on H ⟨i,S.exactSelect j i G⟩
        simp [K]
    | some i =>
      have K : On S j := (L.exactSelect j i F) ▸ C i
      simp [on_select K]

private theorem on_outer (k : Nat) (i : Fin 23) :
    On (relaySupport k) (outerAddress k i) :=
  ⟨i.succ.succ,rfl⟩
private theorem on_wire (k : Nat) : On (relaySupport k) (wire (fixedPorts k)) :=
  ⟨1,rfl⟩
private theorem on_mark (k : Nat) : On (relaySupport k) (fixedPorts k).wmark :=
  on_outer k 22
private theorem on_a (k : Nat) (v : Bool) : On (relaySupport k) ((fixedPorts k).a v) :=
  on_outer k _
private theorem on_tmp (k : Nat) (v : Bool) : On (relaySupport k) ((fixedPorts k).tmp v) :=
  on_outer k _
private theorem on_high (k : Nat) (v : Bool) : On (relaySupport k) ((fixedPorts k).highMarks v) :=
  on_outer k _
private theorem on_decode (k : Nat) (j : Fin 3) :
    On (relaySupport k) ((fixedPorts k).decode.address j) := by
  fin_cases j
  · exact ⟨0,rfl⟩
  · exact on_a k false
  · exact on_a k true
private theorem on_app (k : Nat) (i : Fin 8) (j : Fin 3) :
    On (relaySupport k) (((fixedPorts k).append i).address j) := by
  fin_cases j
  · exact on_wire k
  · exact on_outer k _
  · exact on_outer k _
private theorem on_last (k : Nat) (i : Fin 8) (v : Bool) :
    On (relaySupport k) (last (fixedPorts k) i v) :=
  on_app k i _
private theorem on_wd (k : Nat) (v : Bool) :
    On (relaySupport k) (wd (fixedPorts k) v) :=
  on_last k _ v
private theorem rows_byte {k : Nat} {h : Fin (tapeCount k) → Bool} {a b : Row (tapeCount k)}
    (W : Rows (relaySupport k) h a b) (v : Bool) :
    Rows (relaySupport k) h (byte (fixedPorts k) a v) (byte (fixedPorts k) b v) :=
  rows_put (rows_put W (on_wire k) _) (on_mark k) _
private theorem rows_seek {k : Nat} {h g : Fin (tapeCount k) → Bool}
    (H : Heads (relaySupport k) h g) (d : Dir) :
    Rows (relaySupport k) h (seekWire (fixedPorts k) h d) (seekWire (fixedPorts k) g d) :=
  rows_keep H (rows_keep H (rows_hold H) (on_wire k) _) (on_mark k) _

private theorem related_bind {Q R : Type} {S : ResidentTapeLanes m N} {h : Fin N → Bool}
    {x y : Option (Q × Row N)} (W : Related S h x y)
    (f : Q × Row N → Option (R × Row N))
    (V : ∀ q a b, Rows S h a b → Related S h (f (q,a)) (f (q,b))) :
    Related S h (x.bind f) (y.bind f) := by
  cases W with
  | halt => exact .halt
  | move q a b W => exact V q a b W

private theorem related_append {k : Nat} {h g : Fin (tapeCount k) → Bool}
    (H : Heads (relaySupport k) h g) (i : Fin 8) (digit : Bool) :
    Related (relaySupport k) h (appendForward (fixedPorts k) i digit h)
      (appendForward (fixedPorts k) i digit g) := by
  unfold appendForward
  rw [read_on H (on_mark k)]
  split
  · exact .halt
  · let q : Unit ⊕ PrepackedDrainPhase := .inr (if digit then .digit else .tag)
    let L := residentTapeMachine ((fixedPorts k).append i) oldForward
    let finish : (Unit ⊕ PrepackedDrainPhase) × Row (tapeCount k) → Option (Mid × Row (tapeCount k)) :=
      fun (p,r) =>
        match p with
        | .inr .digit => some (.field i true,put r (fixedPorts k).wmark (true,some .right))
        | .inr .tag => some (.field i false,put r (fixedPorts k).wmark (true,some .right))
        | .inr .back => some (.restoreStart i,byte (fixedPorts k) r (r (wire (fixedPorts k))).1)
        | _ => none
    change Related (relaySupport k) h ((L.transition q h).bind finish) ((L.transition q g).bind finish)
    refine related_bind (related_sublayout ((fixedPorts k).append i) oldForward (on_app k i) H q)
      finish ?_
    intro p a b W
    cases p with
    | inl _ => exact .halt
    | inr p =>
      cases p with
      | tag => exact .move _ _ _ (rows_put W (on_mark k) _)
      | digit => exact .move _ _ _ (rows_put W (on_mark k) _)
      | back =>
        refine .move (Mid.restoreStart i) _ _ ?_
        rw [row_on W (on_wire k)]
        exact rows_byte W _
      | check => exact .halt
      | probe => exact .halt
      | home => exact .halt
      | done => exact .halt

private theorem related_mid {k : Nat} {h g : Fin (tapeCount k) → Bool}
    (H : Heads (relaySupport k) h g) (q : Mid) :
    Related (relaySupport k) h (advanceMid (fixedPorts k) q h) (advanceMid (fixedPorts k) q g) := by
  have Last (i : Fin 8) := read_on H (on_last k i false)
  cases q <;> simp only [advanceMid,
    read_on H (on_a k false), read_on H (on_a k true),
    read_on H (on_tmp k false), read_on H (on_tmp k true),
    read_on H (on_high k false), read_on H (on_high k true),
    read_on H (on_wd k false), read_on H (on_mark k), Last]
  all_goals
    first
    | exact related_append H _ _
    | repeat' first
      | exact Related.halt
      | apply Related.move
      | exact rows_hold H
      | exact rows_seek H _
      | apply rows_byte _ _
      | apply rows_pair H _ (on_a k)
      | apply rows_pair H _ (on_wd k)
      | apply rows_pair H _ (on_tmp k)
      | apply rows_pair H _ (on_high k)
      | apply rows_pair H _ (on_last k _)
      | apply rows_set _ (on_tmp k)
      | split

private def withinRelay : Phase k hk → Bool
  | .inl (.inr .done) => true
  | .inr (.inl _) => true
  | _ => false

/-- Stops on the original boot gate, before the next cold engine runs. -/
def relayCut (hk : 0<k) (Hk : 1<k) : FixedBitMultitape (Phase k hk) (tapeCount k) :=
  let M := machine hk Hk
  { M with transition := fun q h => if withinRelay q then M.transition q h else none }

private theorem related_cut {k : Nat} {hk : 0<k} (Hk : 1<k)
    {h g : Fin (tapeCount k) → Bool} (H : Heads (relaySupport k) h g) (q : Phase k hk) :
    Related (relaySupport k) h ((relayCut hk Hk).transition q h)
      ((relayCut hk Hk).transition q g) := by
  cases q with
  | inl c =>
    cases c with
    | inl _ => exact .halt
    | inr c =>
      cases c <;> first | exact .halt | exact .move _ _ _ (rows_hold H)
  | inr w =>
    cases w with
    | inr _ => exact .halt
    | inl z =>
      cases z with
      | inl r =>
        simp only [relayCut,withinRelay,ite_true,machine,build]
        let L := residentTapeMachine (fixedPorts k).decode oneField
        have W := related_sublayout (fixedPorts k).decode oneField (on_decode k) H r
        generalize Ea : L.transition r h=a at W ⊢
        generalize Eb : L.transition r g=b at W ⊢
        cases W with
        | halt =>
          cases r with
          | inl _ => exact .halt
          | inr z =>
            cases z
            exact .move _ _ _ (rows_hold H)
        | move p a b W => exact .move _ _ _ W
      | inr r =>
        cases r <;>
          simp only [relayCut,withinRelay,ite_true,machine,build]
        all_goals
          first
          | exact .move _ _ _ (rows_hold H)
          | exact related_map (related_mid H _) (midTag (hk:=hk))

private def extendRelayHeads (k : Nat) (h : Fin 25 → Bool) : Fin (tapeCount k) → Bool :=
  fun j => ((relaySupport k).select j).elim false h

/-- Exactly the old bridge rows, restricted to the canonical footprint. -/
def relay25 (hk : 0<k) (Hk : 1<k) : FixedBitMultitape (Phase k hk) 25 where
  controlFinite := (relayCut hk Hk).controlFinite
  transition q h :=
    ((relayCut hk Hk).transition q (extendRelayHeads k h)).map
      fun (q',row) => (q',fun i => row ((relaySupport k).address i))

private theorem restore_rows {Q : Type} {S : ResidentTapeLanes m N} {h : Fin N → Bool}
    {a b : Option (Q × Row N)} (W : Related S h a b) :
    a = (b.map (fun (p,a) => (p,fun i => a (S.address i)))).map
      (fun (p,b) => (p,fun j => match S.select j with | some i => b i | none => (h j,none))) := by
  cases W with
  | halt => rfl
  | move p a b W =>
    apply congrArg some
    refine Prod.ext rfl (funext fun j => ?_)
    change a j = (match S.select j with | some i => b (S.address i) | none => (h j,none))
    cases F : S.select j with
    | none =>
      have Z := W j
      rw [F] at Z
      exact Z
    | some i =>
      have A : S.address i=j := S.exactSelect j i F
      exact (row_on W ⟨i,A⟩).trans (congrArg b A.symm)

/-- The factorization is on whole physical rows, including unselected tapes. -/
theorem relay_factor (hk : 0<k) (Hk : 1<k) (q : Phase k hk) (h : Fin (tapeCount k) → Bool) :
    (relayCut hk Hk).transition q h=
      (residentTapeMachine (relaySupport k) (relay25 hk Hk)).transition q h := by
  have E : Heads (relaySupport k) h (extendRelayHeads k (fun i => h ((relaySupport k).address i))) := by
    intro i
    unfold extendRelayHeads
    rw [(relaySupport k).selected]
    rfl
  simp only [residentTapeMachine,relay25]
  exact restore_rows (S:=relaySupport k) (related_cut Hk E q)

/-- F7 replay consumes this projection/frame lemma, not an assumed
    equality or a probe of a blank-looking inactive tape. -/
theorem relay_cut_run (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase k hk) (tapeCount k)) (n : Nat) :
    let S := relaySupport k
    let out := (relayCut hk Hk).run n s
    residentTapeView S out=(relay25 hk Hk).run n (residentTapeView S s) ∧
    ∀ j, S.select j=none → out.2 j=s.2 j := by
  let C := relayCut hk Hk
  let R := residentTapeMachine (relaySupport k) (relay25 hk Hk)
  have stepEq (s : FixedBitMultitape.Config (Phase k hk) (tapeCount k)) : C.step s=R.step s := by
    change (relayCut hk Hk).step s=
      (residentTapeMachine (relaySupport k) (relay25 hk Hk)).step s
    unfold FixedBitMultitape.step
    rw [relay_factor]
  have runEq (n : Nat) (s : FixedBitMultitape.Config (Phase k hk) (tapeCount k)) :
      C.run n s=R.run n s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [FixedBitMultitape.run,FixedBitMultitape.run]
      rw [show C.advance s=R.advance s from by unfold FixedBitMultitape.advance; rw [stepEq]]
      exact ih _
  change residentTapeView (relaySupport k) (C.run n s) =
      (relay25 hk Hk).run n (residentTapeView (relaySupport k) s) ∧
    ∀ j, (relaySupport k).select j=none → (C.run n s).2 j=s.2 j
  rw [runEq n s]
  exact residentTapeRun (relaySupport k) (relay25 hk Hk) s n

private theorem differentEnginePosition {k : Nat} {r r' : Fin 3} {i i' : Fin (engineSpan k)}
    (H : (r,i) ≠ (r',i')) : engineAddress k r i ≠ engineAddress k r' i' := by
  intro E
  have F : canonicalAddress k (.inl (r,i))=canonicalAddress k (.inl (r',i')) := E
  exact H (Sum.inl.inj (canonicalAddress_injective k F))

private theorem parkedEngineSelect (k : Nat) (r : Fin 3) (i : Fin (engineSpan k))
    (A : (r,i) ≠ (0,0)) (B : (r,i) ≠ (1,1)) :
    (relaySupport k).select (engineAddress k r i)=none := by
  have K : (engineAddress k r i).val < 3*engineSpan k := by
    have I := i.isLt
    fin_cases r <;> simp [engineAddress] <;> omega
  change relaySelect k (engineAddress k r i)=none
  simp [relaySelect,differentEnginePosition A,differentEnginePosition B,not_le_of_gt K]

/-- Every part of the next engine except its real incoming wire, the
    entire third engine, and the old engine except its answer are frames. -/
theorem relay_engine_frames (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase k hk) (tapeCount k)) (n : Nat) :
    let out := (relayCut hk Hk).run n s
    (∀ i, i≠1 → out.2 (engineAddress k 1 i)=s.2 (engineAddress k 1 i)) ∧
    (∀ i, out.2 (engineAddress k 2 i)=s.2 (engineAddress k 2 i)) ∧
    (∀ i, i≠0 → out.2 (engineAddress k 0 i)=s.2 (engineAddress k 0 i)) := by
  have F := (relay_cut_run hk Hk s n).2
  refine ⟨?_,?_,?_⟩
  · intro i I
    exact F _ (parkedEngineSelect k 1 i
      (fun E => (by decide : (1 : Fin 3)≠0) (congrArg Prod.fst E))
      (fun E => I (congrArg Prod.snd E)))
  · intro i
    exact F _ (parkedEngineSelect k 2 i
      (fun E => (by decide : (2 : Fin 3)≠0) (congrArg Prod.fst E))
      (fun E => (by decide : (2 : Fin 3)≠1) (congrArg Prod.fst E)))
  · intro i I
    exact F _ (parkedEngineSelect k 0 i
      (fun E => I (congrArg Prod.snd E))
      (fun E => (by decide : (0 : Fin 3)≠1) (congrArg Prod.fst E)))

namespace ColdSecondRelay

/-- Only three extra occupied/data pairs; the first controller keeps its
original tape number and its original branch transitions. -/
abbrev tapes (k : Nat) := tapeCount k + 6

def oldAddress {n : Nat} (i : Fin n) : Fin (n + 6) :=
  ⟨i.val, by have H := i.isLt; omega⟩

private theorem oldAddress_injective (n : Nat) :
    Function.Injective (@oldAddress n) := by
  intro i j E
  apply Fin.ext
  exact congrArg (fun x : Fin (n + 6) => x.val) E

def tailAddress (k : Nat) (i : Fin 6) : Fin (tapes k) :=
  ⟨tapeCount k + i.val, by
    have H := i.isLt
    change tapeCount k + i.val < tapeCount k + 6
    omega⟩

def divisorAddress (k : Nat) (v : Bool) : Fin (tapes k) :=
  tailAddress k (if v then 1 else 0)

def c2CountAddress (k : Nat) (v : Bool) : Fin (tapes k) :=
  tailAddress k (if v then 3 else 2)

def quotientAddress (k : Nat) (v : Bool) : Fin (tapes k) :=
  tailAddress k (if v then 5 else 4)

private theorem old_ne_tail (k : Nat) (i : Fin (tapeCount k)) (j : Fin 6) :
    oldAddress i ≠ tailAddress k j := by
  intro E
  have H := i.isLt
  have V := congrArg Fin.val E
  change i.val = tapeCount k + j.val at V
  omega

private theorem tail_ne_tail (k : Nat) {i j : Fin 6} (H : i ≠ j) :
    tailAddress k i ≠ tailAddress k j := by
  intro E
  apply H
  apply Fin.ext
  have V := congrArg Fin.val E
  change tapeCount k + i.val = tapeCount k + j.val at V
  omega

private def inclSelect {l n : Nat} (E : ResidentTapeLanes l n) (j : Fin (n + 6)) :
    Option (Fin l) :=
  if H : j.val < n then E.select ⟨j.val, H⟩ else none

private def includeLanes {l n : Nat} (E : ResidentTapeLanes l n) :
    ResidentTapeLanes l (n + 6) where
  address i := oldAddress (E.address i)
  select := inclSelect E
  selected i := by
    have H : (oldAddress (E.address i)).val < n := (E.address i).isLt
    rw [inclSelect, dite_eq_left H]
    exact E.selected i
  exactSelect j i V := by
    change inclSelect E j = some i at V
    by_cases H : j.val < n
    · rw [inclSelect, dite_eq_left H] at V
      apply Fin.ext
      exact congrArg (fun x : Fin n => x.val) (E.exactSelect ⟨j.val, H⟩ i V)
    · simp [inclSelect, H] at V

def initialLanes (k : Nat) : ResidentTapeLanes (tapeCount k) (tapes k) :=
  includeLanes {
    address := id
    select := some
    selected := fun _ => rfl
    exactSelect := fun _ _ H => (Option.some.inj H).symm }

private def input2 (k : Nat) : Fin (tapes k) :=
  oldAddress (engineAddress k 2 1)

private def decoder2 (k : Nat) : ResidentTapeLanes 3 (tapes k) :=
  three (oldAddress (engineAddress k 1 0)) (quotientAddress k false)
    (quotientAddress k true) (old_ne_tail k _ _) (old_ne_tail k _ _)
    (tail_ne_tail k (by decide))

private def append2 (k : Nat) (i : Fin 8) : ResidentTapeLanes 3 (tapes k) :=
  if i = loanIndex .polynomialPreinversePrefix then
    three (input2 k) (divisorAddress k false) (divisorAddress k true)
      (old_ne_tail k _ _) (old_ne_tail k _ _) (tail_ne_tail k (by decide))
  else if i = loanIndex .productCount then
    three (input2 k) (c2CountAddress k false) (c2CountAddress k true)
      (old_ne_tail k _ _) (old_ne_tail k _ _) (tail_ne_tail k (by decide))
  else
    three (input2 k) (oldAddress (loanAtIndex k i false)) (oldAddress (loanAtIndex k i true))
      (fun H => engineAddress_ne_outer k 2 1 _ (oldAddress_injective _ H))
      (fun H => engineAddress_ne_outer k 2 1 _ (oldAddress_injective _ H))
      (fun H => loanAtIndex_ne_of_role_ne k i i false true (Or.inr (by decide))
        (oldAddress_injective _ H))

/-- The generic old field relay calls its destination C1; here that
static address is physically engine 2. Nothing changes the old engine. -/
private def ports2 (k : Nat) : Ports k (tapes k) where
  C0 := includeLanes (engine k 1)
  C1 := includeLanes (engine k 2)
  C2 := includeLanes (engine k 2)
  decode := decoder2 k
  append := append2 k
  a := quotientAddress k
  tmp v := oldAddress (temporaryAddress k v)
  highMarks v := oldAddress (highMarksAddress k v)
  wmark := oldAddress (wireMarksAddress k)

/-- End of the F field starts the ordinary reverse-record subroutine.
End of Q skips the old preinverse loan, already used in engine 1. -/
private def relay2 (P : Ports k N) (q : Mid) (h : Fin N → Bool) :
    Option (Mid × Row N) :=
  match q with
  | .restore i =>
    if i = loanIndex .polynomialPreinversePrefix then
      if h (last P i false) then
        some (.restore i, movePair h (hold h) (last P i) .left)
      else some (.record, movePair h (hold h) (last P i) .right)
    else advanceMid P q h
  | .delimiter =>
    if h P.wmark then none else
      some (.field (loanIndex .integerReciprocalSeed) false, byte P (hold h) false)
  | _ => advanceMid P q h


private def secondFieldMachine (P : Ports k N) : FixedBitMultitape Mid N :=
  ⟨inferInstance,relay2 P⟩

private def secondFieldExit (i : Fin 8) : Mid :=
  if i=loanIndex .polynomialPreinversePrefix then .record else fieldNext i

private theorem ports2FieldLayout (k : Nat) (i : Fin 8) : FieldLayout (ports2 k) i := by
  refine ⟨?_,?_,?_⟩
  · change (append2 k i).address 0=input2 k
    unfold append2
    split
    · rfl
    · split <;> rfl
  · intro E
    exact engineAddress_ne_outer k 2 1 22 (oldAddress_injective _ E)
  · intro v
    change oldAddress (wireMarksAddress k)≠(append2 k i).address (localPair v).succ
    unfold append2
    split
    · cases v <;> exact old_ne_tail k _ _
    · split
      · cases v <;> exact old_ne_tail k _ _
      · cases v
        · exact fun E => wireMark_ne_loan k i false (oldAddress_injective _ E)
        · exact fun E => wireMark_ne_loan k i true (oldAddress_injective _ E)

private theorem secondFieldRows (P : Ports k N) (i : Fin 8) :
    FieldRows (secondFieldMachine P) P i (secondFieldExit i) := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro h
  change relay2 P (.restore i) h=_
  by_cases J : i=loanIndex .polynomialPreinversePrefix
  · simp only [relay2,J,ite_true,fieldRow,secondFieldExit]
  · simp only [relay2,J,ite_false,advanceMid,fieldRow,secondFieldExit,fieldNext]

private theorem secondFieldExit_F : secondFieldExit (loanIndex .polynomialPreinversePrefix)=.record := rfl

private theorem secondFieldExit_suffix (i : Fin 8) (I : i≠loanIndex .polynomialPreinversePrefix) :
    secondFieldExit i=fieldNext i := ite_eq_right I

/-- The actual second-relay F and loan rows share the field proof.
Only the original blank-left exit tag is different at index zero. -/
private theorem relay2_field_exact (k : Nat) (i : Fin 8) (b : Fin (tapes k) → Tape Bool)
    (xs wp mp : List Bool) (V : FieldView (ports2 k) i b [] xs wp mp) :
    let P := ports2 k
    ∃ z, fieldLive (secondFieldMachine P) (3*xs.length+3) (.field i false,b) (secondFieldExit i,z) ∧
      FieldView P i z [] xs ((prepackedField xs).reverse++wp)
        (List.replicate (2*xs.length+1) true++mp) ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) :=
  fieldExact (secondFieldMachine (ports2 k)) (ports2 k) i (ports2FieldLayout k i)
    (secondFieldRows (ports2 k) i) b xs wp mp V


def secondSuffix : List (Fin 8) := (List.finRange 8).drop 1

/-- At the authentic exhausted Q counter, the original delimiter targets
seed field 1. No second F or rewind row occurs in this suffix. -/
private theorem relay2_record_suffix_exact (k : Nat) (loans : Fin 8 → List Bool)
    (b : Fin (tapes k) → Tape Bool) (wp mp : List Bool)
    (L : fieldLoanHeads (ports2 k) loans b)
    (W : b (wire (ports2 k))=Tape.mk₂ wp []) (M : b (ports2 k).wmark=Tape.mk₂ mp [])
    (Empty : (b ((ports2 k).highMarks false)).head=false) :
    let P := ports2 k
    let packet := false :: listedFieldBits loans secondSuffix
    ∃ z, fieldLive (secondFieldMachine P) (2+listedFieldTicks loans secondSuffix)
      (.record,b) (.wireStart,z) ∧
      z (wire P)=Tape.mk₂ (packet.reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate packet.length true++mp) [] ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=b j) := by
  intro P packet
  let A := secondFieldMachine P
  let h := fun j => (b j).head
  let i := loanIndex .integerReciprocalSeed
  have H : h (P.highMarks false)=false := Empty
  have R : A.transition .record h=some (.delimiter,hold h) := by
    change relay2 P .record h=_
    simp only [relay2,advanceMid,H,Bool.false_eq_true,ite_false]
  have S : h P.wmark=false := by
    change (b P.wmark).head=false
    rw [M]
    rfl
  have Q : A.transition .delimiter h=some (.field i false,fieldRow P i h none (some false)) := by
    change relay2 P .delimiter h=_
    simp only [relay2,S,Bool.false_eq_true,ite_false,fieldRow]
    rfl
  obtain ⟨c,openRun,Cw,Cm,Frame⟩ :=
    fieldOpenAfterRecord A P i (ports2FieldLayout k i) b wp mp W M R Q
  have L' := fieldLoanHeads_park P (ports2FieldLayout k) loans b c L Frame
  have Valid : fieldChainFor secondFieldExit secondSuffix=true := by decide
  obtain ⟨z,run,Zw,Zm,Zfr⟩ :=
    fieldListed A P secondFieldExit (ports2FieldLayout k) (secondFieldRows P)
      loans secondSuffix Valid c (false::wp) (true::mp) L' Cw Cm
  refine ⟨z,?_,?_,?_,fun j JW JM => (Zfr j JW JM).trans (Frame j JW JM)⟩
  · have R' : fieldLive A (listedFieldTicks loans secondSuffix) (.field i false,c) (.wireStart,z) := run
    exact fieldLive_join A openRun R'
  · simpa only [packet,List.reverse_cons,List.append_assoc,List.singleton_append] using Zw
  · have Len : packet.length=(listedFieldBits loans secondSuffix).length+1 := rfl
    rw [Len,List.replicate_add,List.append_assoc]
    exact Zm

/-- Same-board F, Q receipt, and seven-loan composition. The Q hook ends
at the original exhausted counter; the original wire rewind still has
to consume this exact right-fenced packet. -/
private theorem relay2_appendix_exact (k : Nat) (loans : Fin 8 → List Bool)
    (b : Fin (tapes k) → Tape Bool) (wp mp : List Bool) (qTicks : Nat)
    (blocks : List (List Bool))
    (L : fieldLoanHeads (ports2 k) loans b)
    (W : b (wire (ports2 k))=Tape.mk₂ wp []) (M : b (ports2 k).wmark=Tape.mk₂ mp [])
    (consumeQ : let P := ports2 k
      let i := loanIndex .polynomialPreinversePrefix
      let fbits := prepackedField (loans i)
      let qbits := blocks.flatMap recordPopEsc
      ∀ c, c (wire P)=Tape.mk₂ (fbits.reverse++wp) [] →
        c P.wmark=Tape.mk₂ (List.replicate fbits.length true++mp) [] →
        (∀ j, j ≠ wire P → j ≠ P.wmark → c j=b j) →
        ∃ q, fieldLive (secondFieldMachine P) qTicks (.record,c) (.record,q) ∧
          q (wire P)=Tape.mk₂ (qbits.reverse++fbits.reverse++wp) [] ∧
          q P.wmark=Tape.mk₂ (List.replicate qbits.length true++List.replicate fbits.length true++mp) [] ∧
          fieldLoanHeads P loans q ∧ recordFrame P c q ∧
          ∀ v, q (P.highMarks v)=prepackedWordTape (List.replicate blocks.length true) [] v) :
    let P := ports2 k
    let i := loanIndex .polynomialPreinversePrefix
    let packet := prepackedField (loans i) ++ blocks.flatMap recordPopEsc ++
      (false::listedFieldBits loans secondSuffix)
    ∃ q z, fieldLive (secondFieldMachine P)
      ((3*(loans i).length+3)+qTicks) (.field i false,b) (.record,q) ∧
      fieldLive (secondFieldMachine P)
        ((3*(loans i).length+3)+qTicks+(2+listedFieldTicks loans secondSuffix))
        (.field i false,b) (.wireStart,z) ∧
      z (wire P)=Tape.mk₂ (packet.reverse++wp) [] ∧
      z P.wmark=Tape.mk₂ (List.replicate packet.length true++mp) [] ∧
      fieldLoanHeads P loans z ∧
      (∀ j, j ≠ wire P → j ≠ P.wmark → z j=q j) ∧ recordFrame P b z ∧
      ∀ v, q (P.highMarks v)=prepackedWordTape (List.replicate blocks.length true) [] v := by
  intro P i packet
  let A := secondFieldMachine P
  obtain ⟨c,F,Fview,Fpark⟩ := relay2_field_exact k i b (loans i) wp mp ⟨L i,W,M⟩
  have Fw := Fview.data
  have Fm : c P.wmark=Tape.mk₂ (List.replicate (prepackedField (loans i)).length true++mp) [] := by
    rw [fieldEncodedLength]
    exact Fview.marks
  obtain ⟨q,Q,Qw,Qm,Qloans,Qpark,Qcount⟩ := consumeQ c Fw Fm Fpark
  have Qempty : (q (P.highMarks false)).head=false := by
    rw [Qcount false,recordWordHead]
    rfl
  obtain ⟨z,Last,Zw,Zm,Zpark⟩ := relay2_record_suffix_exact k loans q _ _ Qloans Qw Qm Qempty
  have F' : fieldLive A (3*(loans i).length+3) (.field i false,b) (.record,c) := by
    rw [← secondFieldExit_F]
    exact F
  have FQ := fieldLive_join A F' Q
  refine ⟨q,z,FQ,fieldLive_join A FQ Last,?_,?_,?_,Zpark,?_,Qcount⟩
  · simpa only [packet,List.reverse_append,List.append_assoc] using Zw
  · have N : packet.length=(false::listedFieldBits loans secondSuffix).length +
        (blocks.flatMap recordPopEsc).length+(prepackedField (loans i)).length := by
      simp only [packet,List.length_append]
      omega
    simpa only [N,List.replicate_add,List.append_assoc] using Zm
  · exact fieldLoanHeads_park P (ports2FieldLayout k) loans q z Qloans Zpark
  · intro j T H W M
    exact (Zpark j W M).trans ((Qpark j T H W M).trans (Fpark j W M))

inductive Scan where
  | seekMark | clearMark | decodeGate
  | countStart | block | digits | widthBack | relay (q : Mid)
  deriving DecidableEq, Fintype

abbrev Phase₂ (k : Nat) (hk : 0 < k) :=
  Phase k hk ⊕ ((LoadQ ⊕ Scan) ⊕ SourceQ k hk)

private def load₂ {hk : 0 < k} (q : LoadQ) : Phase₂ k hk :=
  .inr (.inl (.inl q))

private def scan₂ {hk : 0 < k} (q : Scan) : Phase₂ k hk :=
  .inr (.inl (.inr q))

private def core₂ {hk : 0 < k} (q : SourceQ k hk) : Phase₂ k hk :=
  .inr (.inr q)

def start₂ (k : Nat) (hk : 0 < k) : Phase₂ k hk :=
  .inl (start k hk)

def afterC1 (k : Nat) (hk : 0 < k) : Phase₂ k hk :=
  .inl (.inr (.inr (.inr .done)))

def nextStart₂ (k : Nat) (hk : 0 < k) : Phase₂ k hk :=
  core₂ (.inl (.inl (0, .tag)))

/-- Clear only the retired occupancy ruler, not the C1 bank. Then walk
the already right-fenced e markers left as the decoded C1 prefix moves
right; the old reversal starts just inside the selected prefix. -/
private def scanRow (P : Ports k N) (q : Scan) (h : Fin N → Bool) :
    Option (Scan × Row N) :=
  let r := hold h
  let a := P.a
  let c := P.highMarks
  let w := wd P
  match q with
  | .seekMark =>
    if h P.wmark then some (.seekMark, keepMove h r P.wmark .right)
    else some (.clearMark, keepMove h r P.wmark .left)
  | .clearMark =>
    if h P.wmark then some (.clearMark, put r P.wmark (false, some .left))
    else some (.decodeGate, keepMove h r P.wmark .right)
  | .decodeGate => none
  | .countStart => some (.block, movePair h r c .left)
  | .block =>
    if h (c false) then
      if h (c true) then some (.digits, movePair h r c .left) else none
    else
      some (.relay (.field (loanIndex .polynomialPreinversePrefix) false),
        movePair h (movePair h r c .right) a .left)
  | .digits =>
    if h (w false) then
      if h (a false) then some (.digits, movePair h (movePair h r w .right) a .right)
      else none
    else some (.widthBack, movePair h r w .left)
  | .widthBack =>
    if h (w false) then some (.widthBack, movePair h r w .left)
    else some (.block, movePair h r w .right)
  | .relay q => (relay2 P q h).map fun (s, act) => (.relay s, act)

/-- Literal optional extended machine: no host result, no reload of
C0/C1, and no fabricated next bank. The third source is unchanged. -/
def machine₂ {k : Nat} (hk : 0 < k) (Hk : 1 < k) :
    FixedBitMultitape (Phase₂ k hk) (tapes k) :=
  let P := ports2 k
  let A := residentTapeMachine (initialLanes k) (machine hk Hk)
  let L := residentTapeMachine P.decode oneField
  let C := residentTapeMachine P.C2 (residentDenseSource k hk Hk)
  { controlFinite := by
      let : Finite (Phase k hk) := A.controlFinite
      let : Finite LoadQ := L.controlFinite
      let : Finite (SourceQ k hk) := C.controlFinite
      infer_instance
    transition := fun q h =>
      match q with
      | .inl a =>
        match A.transition a h with
        | some (s, act) => some (.inl s, act)
        | none =>
          match a with
          | .inr (.inr (.inr .done)) => some (scan₂ .seekMark, hold h)
          | _ => none
      | .inr (.inl (.inl r)) =>
        match L.transition r h with
        | some (s, act) => some (load₂ s, act)
        | none =>
          match r with
          | .inr () => some (scan₂ .countStart, hold h)
          | _ => none
      | .inr (.inl (.inr .decodeGate)) =>
        some (load₂ (.inl (0, .tag)), hold h)
      | .inr (.inl (.inr (.relay .issue))) =>
        some (nextStart₂ k hk, hold h)
      | .inr (.inl (.inr q)) =>
        (scanRow P q h).map fun (s, act) => (scan₂ s, act)
      | .inr (.inr q) =>
        (C.transition q h).map fun (s, act) => (core₂ s, act) }

-- Private draft: insert immediately after machine₂ and before relayCut₂.
private def scanPair (k : Nat) (i : Fin 3) : Pair (tapes k) :=
  (![ (ports2 k).a, wd (ports2 k), (ports2 k).highMarks ] : Fin 3 → Pair (tapes k)) i

private theorem scanPairVal (k : Nat) (i : Fin 3) (v : Bool) :
    (scanPair k i v).val = 3*engineSpan k + (![27,12,20] : Fin 3 → Nat) i + bitOffset v := by
  fin_cases i <;> cases v <;> rfl

private theorem scanPairEq (k : Nat) (i j : Fin 3) (v u : Bool) :
    scanPair k i v=scanPair k j u ↔ i=j ∧ v=u := by
  constructor
  · intro E
    have B := congrArg Fin.val E
    rw [scanPairVal,scanPairVal] at B
    fin_cases i <;> fin_cases j <;> cases v <;> cases u <;>
      simp [bitOffset] at B ⊢
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem recordTakeVal₂ (k : Nat) (i : Fin 3) (v : Bool) :
    (takePair (ports2 k) i v).val =
      3*engineSpan k + (![27,12,18] : Fin 3 → Nat) i + bitOffset v := by
  fin_cases i <;> cases v <;> rfl

private theorem recordTakeEq₂ (k : Nat) (i j : Fin 3) (u v : Bool) :
    takePair (ports2 k) i u=takePair (ports2 k) j v ↔ i=j ∧ u=v := by
  constructor
  · intro E
    have H := congrArg Fin.val E
    rw [recordTakeVal₂,recordTakeVal₂] at H
    fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
      simp [bitOffset] at H ⊢
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem secondHighVal (k : Nat) (v : Bool) :
    ((ports2 k).highMarks v).val=3*engineSpan k+20+bitOffset v := by
  cases v <;> rfl

private theorem secondWireLowVal (k : Nat) :
    (wire (ports2 k)).val < 3*engineSpan k := by
  change 2*engineSpan k+1 < 3*engineSpan k
  have H := (1 : Fin (engineSpan k)).isLt
  change 1 < engineSpan k at H
  omega

private theorem secondWireMarkApart (k : Nat) : wire (ports2 k)≠(ports2 k).wmark := by
  intro E
  have H := congrArg Fin.val E
  change (wire (ports2 k)).val=3*engineSpan k+22 at H
  have L := secondWireLowVal k
  omega

/-- Literal addresses of the active Q, width, scratch, old count and
    packet rails on the original engine-2 relay board. -/
private theorem fixedRecordApart₂ (k : Nat) : RecordApart (ports2 k) := by
  let P := ports2 k
  have Take : TakeDisjoint P := by
    rintro ⟨i,u⟩ ⟨j,v⟩ E
    obtain ⟨rfl,rfl⟩ := (recordTakeEq₂ k i j u v).1 E
    rfl
  have D {i j : Fin 3} {u v : Bool} (I : i≠j ∨ u≠v) :
      takePair P i u≠takePair P j v := by
    intro E
    obtain ⟨rfl,rfl⟩ := (recordTakeEq₂ k i j u v).1 E
    exact I.elim (fun J => J rfl) (fun J => J rfl)
  have Wire (i : Fin 3) (v : Bool) : takePair P i v≠wire P := by
    intro E
    have H : (takePair (ports2 k) i v).val=(wire (ports2 k)).val := congrArg Fin.val E
    have B : 3*engineSpan k≤(takePair (ports2 k) i v).val := by
      rw [recordTakeVal₂]
      omega
    exact (Nat.not_lt_of_ge (H ▸ B)) (secondWireLowVal k)
  have Mark (i : Fin 3) (v : Bool) : takePair P i v≠P.wmark := by
    intro E
    have H := congrArg Fin.val E
    change (takePair (ports2 k) i v).val=3*engineSpan k+22 at H
    rw [recordTakeVal₂] at H
    fin_cases i <;> cases v <;> simp [bitOffset] at H
  have Pop : RecordPopApart P :=
    ⟨D (i:=1) (j:=1) (u:=false) (v:=true) (Or.inr (by decide)),
     D (i:=2) (j:=2) (u:=false) (v:=true) (Or.inr (by decide)),
     fun u v => D (i:=1) (j:=2) (u:=u) (v:=v) (Or.inl (by decide)),
     Wire 1,Mark 1,Wire 2,Mark 2,secondWireMarkApart k⟩
  refine ⟨Take,Pop,?_,?_,Wire 0,Mark 0,?_,?_⟩
  · intro E
    have H := congrArg Fin.val E
    rw [secondHighVal,secondHighVal] at H
    simp [bitOffset] at H
  · intro i u v E
    have H := congrArg Fin.val E
    rw [recordTakeVal₂,secondHighVal] at H
    fin_cases i <;> cases u <;> cases v <;> simp [bitOffset] at H
  · intro v E
    have H := congrArg Fin.val E
    rw [secondHighVal] at H
    have L := secondWireLowVal k
    omega
  · intro v E
    have H := congrArg Fin.val E
    change ((ports2 k).highMarks v).val=3*engineSpan k+22 at H
    rw [secondHighVal] at H
    cases v <;> simp [bitOffset] at H

/-- Exact outside-lane tests accepted by the existing unprojected scan
    and record frames, plus separation from the one decoder input. -/
private structure SecondFrameApart (k : Nat) (j : Fin (tapes k)) : Prop where
  scan : ∀ i v, j≠scanPair k i v
  take : ∀ i v, j≠takePair (ports2 k) i v
  high : ∀ v, j≠(ports2 k).highMarks v
  wire : j≠ColdFirstRelay.wire (ports2 k)
  mark : j≠(ports2 k).wmark
  answer : j≠oldAddress (engineAddress k 1 0)

private theorem secondFrameApart_of_gap (k : Nat) (j : Fin (tapes k))
    (L : j.val<3*engineSpan k+12 ∨ j.val=3*engineSpan k+16 ∨ j.val=3*engineSpan k+17)
    (W : j≠wire (ports2 k)) (A : j≠oldAddress (engineAddress k 1 0)) :
    SecondFrameApart k j := by
  refine ⟨?_,?_,?_,W,?_,A⟩
  · intro i v E
    have H := congrArg Fin.val E
    rw [scanPairVal] at H
    fin_cases i <;> cases v <;> simp [bitOffset] at H <;> omega
  · intro i v E
    have H := congrArg Fin.val E
    rw [recordTakeVal₂] at H
    fin_cases i <;> cases v <;> simp [bitOffset] at H <;> omega
  · intro v E
    have H := congrArg Fin.val E
    rw [secondHighVal] at H
    cases v <;> simp [bitOffset] at H <;> omega
  · intro E
    have H := congrArg Fin.val E
    change j.val=3*engineSpan k+22 at H
    omega

private theorem secondEnginePeerApart (k : Nat) (i : Fin (engineSpan k)) (I : i≠1) :
    SecondFrameApart k (oldAddress (engineAddress k 2 i)) := by
  have L : (oldAddress (engineAddress k 2 i)).val < 3*engineSpan k := by
    change 2*engineSpan k+i.val < 3*engineSpan k
    have H := i.isLt
    omega
  refine secondFrameApart_of_gap k _ (Or.inl (by omega)) ?_ ?_
  · intro E
    apply differentEnginePosition (fun H => I (congrArg Prod.snd H))
    exact oldAddress_injective _ E
  · intro E
    exact engineAddress_ne_of_engine_ne (by decide : (2 : Fin 3)≠1) i 0 (oldAddress_injective _ E)

private theorem secondOriginalAApart (k : Nat) (v : Bool) :
    SecondFrameApart k (oldAddress (dividendAddress k v)) := by
  have L : (oldAddress (dividendAddress k v)).val=3*engineSpan k+16 ∨
      (oldAddress (dividendAddress k v)).val=3*engineSpan k+17 := by
    cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine secondFrameApart_of_gap k _ (Or.inr L) ?_ ?_
  · intro E
    cases v
    · exact engineAddress_ne_outer k 2 1 16 ((oldAddress_injective _ E).symm)
    · exact engineAddress_ne_outer k 2 1 17 ((oldAddress_injective _ E).symm)
  · intro E
    cases v
    · exact engineAddress_ne_outer k 1 0 16 ((oldAddress_injective _ E).symm)
    · exact engineAddress_ne_outer k 1 0 17 ((oldAddress_injective _ E).symm)


/-- Engine 2 borrows the tail F and n-ruler instead of these two C1 loans. -/
private theorem secondParkedOriginalLoanApart (k : Nat) (i : Fin 8)
    (I : i=0 ∨ i=4) (v : Bool) :
    SecondFrameApart k (oldAddress (loanAtIndex k i v)) := by
  refine secondFrameApart_of_gap k _ (Or.inl ?_) ?_ ?_
  · change 3*engineSpan k+(2*i.val+bitOffset v)<3*engineSpan k+12
    rcases I with rfl|rfl <;> cases v
    · change 3*engineSpan k+(0+0)<3*engineSpan k+12
      omega
    · change 3*engineSpan k+(0+1)<3*engineSpan k+12
      omega
    · change 3*engineSpan k+(8+0)<3*engineSpan k+12
      omega
    · change 3*engineSpan k+(8+1)<3*engineSpan k+12
      omega
  · intro E
    exact engineAddress_ne_outer k 2 1 _ ((oldAddress_injective _ E).symm)
  · intro E
    exact engineAddress_ne_outer k 1 0 _ ((oldAddress_injective _ E).symm)

private def secondLoanOffset (i : Fin 8) : Nat :=
  (![23,2,4,6,25,10,12,14] : Fin 8 → Nat) i

private theorem secondLoanVal (k : Nat) (i : Fin 8) (v : Bool) :
    (last (ports2 k) i v).val=3*engineSpan k+secondLoanOffset i+bitOffset v := by
  fin_cases i <;> cases v <;> rfl

private theorem secondLoanRange (i : Fin 8) (v : Bool) :
    secondLoanOffset i+bitOffset v<16 ∨
    23≤secondLoanOffset i+bitOffset v ∧ secondLoanOffset i+bitOffset v<27 := by
  fin_cases i <;> cases v <;> decide

private theorem secondLoanNotWidth (i : Fin 8) (v : Bool) (I : i≠loanIndex .coefficientWidth) :
    secondLoanOffset i+bitOffset v≠12 ∧ secondLoanOffset i+bitOffset v≠13 := by
  fin_cases i <;> cases v <;> simp_all [secondLoanOffset,bitOffset,loanIndex]

/-- Every parked field pair is disjoint from the active scan/record
    footprint, except for the literal coefficient ruler at pair 1.
    Its actual rewind is proved by the physical phases, not disjointness. -/
private structure SecondLoanApart (k : Nat) (i : Fin 8) (v : Bool) : Prop where
  scan : ∀ p u, (i≠loanIndex .coefficientWidth ∨ p≠1) → last (ports2 k) i v≠scanPair k p u
  take : ∀ p u, (i≠loanIndex .coefficientWidth ∨ p≠1) → last (ports2 k) i v≠takePair (ports2 k) p u
  high : ∀ u, last (ports2 k) i v≠(ports2 k).highMarks u
  wire : last (ports2 k) i v≠ColdFirstRelay.wire (ports2 k)
  mark : last (ports2 k) i v≠(ports2 k).wmark
  answer : last (ports2 k) i v≠oldAddress (engineAddress k 1 0)

private theorem secondLoanApart (k : Nat) (i : Fin 8) (v : Bool) :
    SecondLoanApart k i v := by
  have B := secondLoanRange i v
  have Away (p : Fin 3) (u : Bool) (I : i≠loanIndex .coefficientWidth ∨ p≠1) :
      secondLoanOffset i+bitOffset v≠(![27,12,20] : Fin 3 → Nat) p+bitOffset u ∧
      secondLoanOffset i+bitOffset v≠(![27,12,18] : Fin 3 → Nat) p+bitOffset u := by
    fin_cases p
    · cases u
      · change secondLoanOffset i+bitOffset v≠27 ∧ secondLoanOffset i+bitOffset v≠27
        omega
      · change secondLoanOffset i+bitOffset v≠28 ∧ secondLoanOffset i+bitOffset v≠28
        omega
    · have C := secondLoanNotWidth i v (I.resolve_right (fun H => H rfl))
      cases u
      · exact ⟨C.1,C.1⟩
      · exact ⟨C.2,C.2⟩
    · cases u
      · change secondLoanOffset i+bitOffset v≠20 ∧ secondLoanOffset i+bitOffset v≠18
        omega
      · change secondLoanOffset i+bitOffset v≠21 ∧ secondLoanOffset i+bitOffset v≠19
        omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p u I E
    have H := congrArg Fin.val E
    rw [secondLoanVal,scanPairVal] at H
    have K : 3*engineSpan k+(secondLoanOffset i+bitOffset v)=
        3*engineSpan k+((![27,12,20] : Fin 3 → Nat) p+bitOffset u) := by
      simpa only [Nat.add_assoc] using H
    exact (Away p u I).1 (Nat.add_left_cancel K)
  · intro p u I E
    have H := congrArg Fin.val E
    rw [secondLoanVal,recordTakeVal₂] at H
    have K : 3*engineSpan k+(secondLoanOffset i+bitOffset v)=
        3*engineSpan k+((![27,12,18] : Fin 3 → Nat) p+bitOffset u) := by
      simpa only [Nat.add_assoc] using H
    exact (Away p u I).2 (Nat.add_left_cancel K)
  · intro u E
    have H := congrArg Fin.val E
    rw [secondLoanVal,secondHighVal] at H
    have K : 3*engineSpan k+(secondLoanOffset i+bitOffset v)=3*engineSpan k+(20+bitOffset u) := by
      simpa only [Nat.add_assoc] using H
    have X := Nat.add_left_cancel K
    have U : 20+bitOffset u≤21 := by cases u <;> decide
    omega
  · intro E
    have H := congrArg Fin.val E
    rw [secondLoanVal] at H
    have W := secondWireLowVal k
    omega
  · intro E
    have H := congrArg Fin.val E
    change (last (ports2 k) i v).val=3*engineSpan k+22 at H
    rw [secondLoanVal] at H
    omega
  · intro E
    have H := congrArg Fin.val E
    change (last (ports2 k) i v).val=1*engineSpan k+0 at H
    rw [secondLoanVal] at H
    have K := (0 : Fin (engineSpan k)).isLt
    change 0<engineSpan k at K
    omega

private theorem scanApply_at (k : Nat) (b : Fin (tapes k) → Tape Bool)
    (r : Row (tapes k)) (i : Fin 3) (v : Bool) (d : Dir) :
    recordApply (movePair (fun j => (b j).head) r (scanPair k i) d (scanPair k i v))
        (b (scanPair k i v))=(b (scanPair k i v)).move d := by
  cases v <;> simp [movePair,keepMove,put,scanPairEq,recordApply,Tape.write_self]

private theorem scanApply_off (k : Nat) (b : Fin (tapes k) → Tape Bool)
    (r : Row (tapes k)) (i : Fin 3) (j : Fin (tapes k)) (d : Dir)
    (J : ∀ v, j≠scanPair k i v) :
    recordApply (movePair (fun l => (b l).head) r (scanPair k i) d j) (b j)=
      recordApply (r j) (b j) := by
  simp [movePair,keepMove,put,J]

private theorem scanPairApart {k : Nat} {i j : Fin 3} (v : Bool) (I : i≠j) :
    ∀ u, scanPair k i v≠scanPair k j u :=
  fun u E => I ((scanPairEq k i j v u).1 E).1

def scanLive {k : Nat} (hk : 0<k) (Hk : 1<k) (n : Nat)
    (s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) : Prop :=
  (machine₂ hk Hk).run n s=t ∧
  ∀ j < n, (machine₂ hk Hk).step ((machine₂ hk Hk).run j s)≠none

private theorem scanLive_one {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)}
    (E : (machine₂ hk Hk).step s=some t) : scanLive hk Hk 1 s t := by
  refine ⟨by simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some],?_⟩
  intro j J
  obtain rfl := Nat.lt_one_iff.mp J
  change (machine₂ hk Hk).step s≠none
  rw [E]
  exact Option.some_ne_none _

private theorem scanLive_join {k : Nat} {hk : 0<k} {Hk : 1<k} {i j : Nat}
    {s t u : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)}
    (A : scanLive hk Hk i s t) (B : scanLive hk Hk j t u) :
    scanLive hk Hk (i+j) s u := by
  refine ⟨by rw [FixedBitMultitape.run_add,A.1]; exact B.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact A.2 l H
  · have K : l-i < j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,A.1]
    exact B.2 _ K

private theorem priorResidentStep₂ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (Phase k hk) (tapes k)}
    (E : (residentTapeMachine (initialLanes k) (machine hk Hk)).step s=some t) :
    (machine₂ hk Hk).step (.inl s.1,s.2)=some (.inl t.1,t.2) := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  let A := residentTapeMachine (initialLanes k) (machine hk Hk)
  change (A.transition q h).map _=some t at E
  cases V : A.transition q h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨r,row⟩
    rw [V] at E
    cases E
    change ((machine₂ hk Hk).transition (.inl q) h).map _=_
    have D : (residentTapeMachine (initialLanes k) (machine hk Hk)).transition q h=
        some (r,row) := V
    simp only [machine₂,D]
    rfl

/-- Transport only an earlier live prefix on the actual expanded board.
    The original left phase and every tail head are retained; in
    particular the later C1-halt dispatch is not a transition here. -/
private theorem priorPrefix₂ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase k hk) (tapes k)) (n : Nat)
    (Live : ∀ i < n, (machine hk Hk).step
      ((machine hk Hk).run i (residentTapeView (initialLanes k) s))≠none) :
    ∃ z : FixedBitMultitape.Config (Phase k hk) (tapes k),
      scanLive hk Hk n (.inl s.1,s.2) (.inl z.1,z.2) ∧
      residentTapeView (initialLanes k) z=
        (machine hk Hk).run n (residentTapeView (initialLanes k) s) ∧
      (∀ j : Fin (tapeCount k), z.2 (oldAddress j)=
        ((machine hk Hk).run n (residentTapeView (initialLanes k) s)).2 j) ∧
      ∀ j : Fin 6, z.2 (tailAddress k j)=s.2 (tailAddress k j) := by
  let O := machine hk Hk
  let A := residentTapeMachine (initialLanes k) O
  let M := machine₂ hk Hk
  let emb : FixedBitMultitape.Config (Phase k hk) (tapes k) →
      FixedBitMultitape.Config (Phase₂ k hk) (tapes k) := fun u => (.inl u.1,u.2)
  have V (j : Nat) : residentTapeView (initialLanes k) (A.run j s)=
      O.run j (residentTapeView (initialLanes k) s) :=
    (residentTapeRun (initialLanes k) O s j).1
  have Idle (u : FixedBitMultitape.Config (Phase k hk) (tapes k)) :
      A.step u=none ↔ O.step (residentTapeView (initialLanes k) u)=none := by
    simp only [A,FixedBitMultitape.step,residentTapeMachine,residentTapeView]
    cases O.transition u.1 (fun j => (u.2 ((initialLanes k).address j)).head) <;> simp
  have Alive (j : Nat) (J : j < n) : A.step (A.run j s)≠none := by
    intro N
    have H := (Idle _).1 N
    rw [V] at H
    exact Live j J H
  have P (j : Nat) (J : j ≤ n) : M.run j (emb s)=emb (A.run j s) :=
    live_prefix A M emb (fun E => priorResidentStep₂ hk Hk E)
      j s (fun q H => Alive q (lt_of_lt_of_le H J))
  refine ⟨A.run n s,⟨P n le_rfl,?_⟩,V n,?_,?_⟩
  · intro j J
    change M.step (M.run j (emb s))≠none
    rw [P j (Nat.le_of_lt J)]
    cases E : A.step (A.run j s) with
    | none => exact (Alive j J E).elim
    | some t =>
      change M.step (.inl (A.run j s).1,(A.run j s).2)≠none
      rw [priorResidentStep₂ hk Hk E]
      exact Option.some_ne_none _
  · intro j
    exact congrFun (congrArg Prod.snd (V n)) j
  · intro j
    have H : ¬(tailAddress k j).val<tapeCount k := by
      change ¬tapeCount k+j.val<tapeCount k
      omega
    exact (residentTapeRun (initialLanes k) O s n).2 _ (by
      simp only [initialLanes,includeLanes,inclSelect,dite_eq_right H])

/-- Absorb the rewind in the scan induction. At the endpoint the width
    head is one cell left of the old interval, not yet reset for free. -/
private theorem scanWidthRound_exact {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (chunk high qp wp ruler : List Bool)
    (L : chunk.length=ruler.length)
    (A : ∀ v, b (scanPair k 0 v)=prepackedWordTape qp (chunk++high) v)
    (W : ∀ v, b (scanPair k 1 v)=prepackedWordTape wp ruler v) :
    ∃ z, scanLive hk Hk (2*ruler.length+1) (scan₂ .digits,b) (scan₂ .widthBack,z) ∧
    (∀ v, z (scanPair k 0 v)=prepackedWordTape (chunk.reverse++qp) high v) ∧
    (∀ v, z (scanPair k 1 v)=(prepackedWordTape wp ruler v).move .left) ∧
    (∀ j, (∀ v, j≠scanPair k 0 v) → (∀ v, j≠scanPair k 1 v) → z j=b j) := by
  induction ruler generalizing b chunk qp wp with
  | nil =>
    have Empty : chunk=[] := List.length_eq_zero_iff.mp L
    subst chunk
    let h := fun j => (b j).head
    let row := movePair h (hold h) (scanPair k 1) .left
    let z := fun j => recordApply (row j) (b j)
    have H : h (wd (ports2 k) false)=false := by
      change (b (scanPair k 1 false)).head=false
      rw [W,recordWordHead]
      rfl
    have E : scanRow (ports2 k) .digits h=some (.widthBack,row) := by
      simp only [scanRow,H,Bool.false_eq_true,ite_false]
      rfl
    have S : (machine₂ hk Hk).step (scan₂ .digits,b)=some (scan₂ .widthBack,z) := by
      change ((scanRow (ports2 k) .digits h).map _).map _=_
      rw [E]
      rfl
    refine ⟨z,scanLive_one hk Hk S,?_,?_,?_⟩
    · intro v
      change recordApply (row _) (b _)=_
      rw [scanApply_off k b _ 1 _ .left (scanPairApart v (by decide : (0 : Fin 3)≠1))]
      simpa only [hold,h,recordApply,Tape.write_self,List.reverse_nil,List.nil_append] using A v
    · intro v
      change recordApply (row _) (b _)=_
      rw [scanApply_at k, W]
    · intro j _ J
      change recordApply (row j) (b j)=_
      rw [scanApply_off k b _ 1 j .left J]
      exact Tape.write_self _
  | cons r rs ih =>
    cases chunk with
    | nil => simp at L
    | cons x xs =>
      let h := fun j => (b j).head
      let row₀ := movePair h (hold h) (scanPair k 1) .right
      let row := movePair h row₀ (scanPair k 0) .right
      let z := fun j => recordApply (row j) (b j)
      have HW : h (wd (ports2 k) false)=true := by
        change (b (scanPair k 1 false)).head=true
        rw [W,recordWordHead]
        rfl
      have HA : h ((ports2 k).a false)=true := by
        change (b (scanPair k 0 false)).head=true
        rw [A,recordWordHead]
        rfl
      have E : scanRow (ports2 k) .digits h=some (.digits,row) := by
        simp only [scanRow,HW,HA,ite_true]
        rfl
      have S : (machine₂ hk Hk).step (scan₂ .digits,b)=some (scan₂ .digits,z) := by
        change ((scanRow (ports2 k) .digits h).map _).map _=_
        rw [E]
        rfl
      have QA (v : Bool) : z (scanPair k 0 v)=prepackedWordTape (x::qp) (xs++high) v := by
        change recordApply (row _) (b _)=_
        rw [scanApply_at k,A]
        exact recordWordRight _ _ _ _
      have QW (v : Bool) : z (scanPair k 1 v)=prepackedWordTape (r::wp) rs v := by
        change recordApply (row _) (b _)=_
        rw [scanApply_off k b _ 0 _ .right (scanPairApart v (by decide : (1 : Fin 3)≠0)),
          scanApply_at k,W,recordWordRight]
      have F (j : Fin (tapes k)) (J : ∀ v, j≠scanPair k 0 v) (K : ∀ v, j≠scanPair k 1 v) :
          z j=b j := by
        change recordApply (row j) (b j)=_
        rw [scanApply_off k b _ 0 j .right J,scanApply_off k b _ 1 j .right K]
        exact Tape.write_self _
      obtain ⟨out,Run,Q,U,Frame⟩ := ih z xs (x::qp) (r::wp) (Nat.succ.inj L) QA QW
      have U' (v : Bool) : out (scanPair k 1 v)=prepackedWordTape wp (r::rs) v :=
        (U v).trans (recordWordLeft wp rs r v)
      let h' := fun j => (out j).head
      let lastRow := movePair h' (hold h') (scanPair k 1) .left
      let stop := fun j => recordApply (lastRow j) (out j)
      have H' : h' (wd (ports2 k) false)=true := by
        change (out (scanPair k 1 false)).head=true
        rw [U',recordWordHead]
        rfl
      have T : scanRow (ports2 k) .widthBack h'=some (.widthBack,lastRow) := by
        simp only [scanRow,H',ite_true]
        rfl
      have End : (machine₂ hk Hk).step (scan₂ .widthBack,out)=some (scan₂ .widthBack,stop) := by
        change ((scanRow (ports2 k) .widthBack h').map _).map _=_
        rw [T]
        rfl
      refine ⟨stop,?_,?_,?_,?_⟩
      · have K : 1+(2*rs.length+1)+1=2*(r::rs).length+1 := by simp only [List.length_cons]; omega
        rw [← K]
        exact scanLive_join (scanLive_join (scanLive_one hk Hk S) Run) (scanLive_one hk Hk End)
      · intro v
        change recordApply (lastRow _) (out _)=_
        rw [scanApply_off k out _ 1 _ .left (scanPairApart v (by decide : (0 : Fin 3)≠1))]
        simpa only [hold,h',recordApply,Tape.write_self,List.reverse_cons,List.append_assoc,
          List.singleton_append] using Q v
      · intro v
        change recordApply (lastRow _) (out _)=_
        rw [scanApply_at k,U']
      · intro j J K
        change recordApply (lastRow j) (out j)=_
        rw [scanApply_off k out _ 1 j .left K]
        exact (Tape.write_self _).trans ((Frame j J K).trans (F j J K))


/-- Spend exactly one old true count mark, traverse one physical block,
    and restore the original width ruler; never enter a field writer. -/
private theorem scanBlock_exact {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (chunk high qp ruler cp cs : List Bool)
    (L : chunk.length=ruler.length)
    (A : ∀ v, b (scanPair k 0 v)=prepackedWordTape qp (chunk++high) v)
    (W : ∀ v, b (scanPair k 1 v)=prepackedWordTape [] ruler v)
    (C : ∀ v, b (scanPair k 2 v)=prepackedWordTape cp (true::cs) v) :
    ∃ z, scanLive hk Hk (2*ruler.length+3) (scan₂ .block,b) (scan₂ .block,z) ∧
    (∀ v, z (scanPair k 0 v)=prepackedWordTape (chunk.reverse++qp) high v) ∧
    (∀ v, z (scanPair k 1 v)=prepackedWordTape [] ruler v) ∧
    (∀ v, z (scanPair k 2 v)=(prepackedWordTape cp (true::cs) v).move .left) ∧
    (∀ j, (∀ i v, j≠scanPair k i v) → z j=b j) := by
  let h := fun j => (b j).head
  let row := movePair h (hold h) (scanPair k 2) .left
  let start := fun j => recordApply (row j) (b j)
  have C' (v : Bool) : h ((ports2 k).highMarks v)=true := by
    change (b (scanPair k 2 v)).head=true
    rw [C,recordWordHead]
    cases v <;> rfl
  have E : scanRow (ports2 k) .block h=some (.digits,row) := by
    simp only [scanRow,C',ite_true]
    rfl
  have S : (machine₂ hk Hk).step (scan₂ .block,b)=some (scan₂ .digits,start) := by
    change ((scanRow (ports2 k) .block h).map _).map _=_
    rw [E]
    rfl
  have FC (j : Fin (tapes k)) (J : ∀ v, j≠scanPair k 2 v) : start j=b j := by
    change recordApply (row j) (b j)=_
    rw [scanApply_off k b _ 2 j .left J]
    exact Tape.write_self _
  have SA (v : Bool) : start (scanPair k 0 v)=prepackedWordTape qp (chunk++high) v :=
    (FC _ (scanPairApart v (by decide : (0 : Fin 3)≠2))).trans (A v)
  have SW (v : Bool) : start (scanPair k 1 v)=prepackedWordTape [] ruler v :=
    (FC _ (scanPairApart v (by decide : (1 : Fin 3)≠2))).trans (W v)
  obtain ⟨mid,R,Q,Width,F⟩ := scanWidthRound_exact hk Hk start chunk high qp [] ruler L SA SW
  let g := fun j => (mid j).head
  let row' := movePair g (hold g) (scanPair k 1) .right
  let z := fun j => recordApply (row' j) (mid j)
  have BW : g (wd (ports2 k) false)=false := by
    change (mid (scanPair k 1 false)).head=false
    rw [Width]
    rfl
  have T : scanRow (ports2 k) .widthBack g=some (.block,row') := by
    simp only [scanRow,BW,Bool.false_eq_true,ite_false]
    rfl
  have End : (machine₂ hk Hk).step (scan₂ .widthBack,mid)=some (scan₂ .block,z) := by
    change ((scanRow (ports2 k) .widthBack g).map _).map _=_
    rw [T]
    rfl
  have FW (j : Fin (tapes k)) (J : ∀ v, j≠scanPair k 1 v) : z j=mid j := by
    change recordApply (row' j) (mid j)=_
    rw [scanApply_off k mid _ 1 j .right J]
    exact Tape.write_self _
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · have K : 1+(2*ruler.length+1)+1=2*ruler.length+3 := by omega
    rw [← K]
    exact scanLive_join (scanLive_join (scanLive_one hk Hk S) R) (scanLive_one hk Hk End)
  · intro v
    exact (FW _ (scanPairApart v (by decide : (0 : Fin 3)≠1))).trans (Q v)
  · intro v
    change recordApply (row' _) (mid _)=_
    rw [scanApply_at k,Width,Tape.move_left_right]
  · intro v
    have H := scanPairApart (k:=k) v (by decide : (2 : Fin 3)≠1)
    rw [FW _ H,F _ (scanPairApart v (by decide : (2 : Fin 3)≠0)) H]
    change recordApply (row _) (b _)=_
    rw [scanApply_at k,C]
  · intro j J
    exact (FW j (J 1)).trans ((F j (J 0) (J 1)).trans (FC j (J 2)))

/-- Consume the literal selected low blocks while preserving any high
    tail and keeping the old marked counter on its original pair. -/
private theorem scanBlocks_exact {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (blocks : List (List Bool)) (high qp ruler spent : List Bool)
    (L : ∀ x ∈ blocks, x.length=ruler.length)
    (A : ∀ v, b (scanPair k 0 v)=prepackedWordTape qp (blocks.flatten++high) v)
    (W : ∀ v, b (scanPair k 1 v)=prepackedWordTape [] ruler v)
    (C : ∀ v, b (scanPair k 2 v)=
      (prepackedWordTape (List.replicate blocks.length true) spent v).move .left) :
    ∃ z, scanLive hk Hk (blocks.length*(2*ruler.length+3)) (scan₂ .block,b) (scan₂ .block,z) ∧
    (∀ v, z (scanPair k 0 v)=prepackedWordTape (blocks.flatten.reverse++qp) high v) ∧
    (∀ v, z (scanPair k 1 v)=prepackedWordTape [] ruler v) ∧
    (∀ v, z (scanPair k 2 v)=
      (prepackedWordTape [] (List.replicate blocks.length true++spent) v).move .left) ∧
    (∀ j, (∀ i v, j≠scanPair k i v) → z j=b j) := by
  induction blocks generalizing b qp spent with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,List.flatten_nil,List.reverse_nil,List.nil_append,
      List.replicate_zero] at A C ⊢
    exact ⟨b,⟨rfl,fun j J => (Nat.not_lt_zero j J).elim⟩,A,W,C,fun _ _ => rfl⟩
  | cons x xs ih =>
    have Ax (v : Bool) : b (scanPair k 0 v)=prepackedWordTape qp (x++(xs.flatten++high)) v := by
      simpa only [List.flatten_cons,List.append_assoc] using A v
    have Hx (v : Bool) : b (scanPair k 2 v)=
        prepackedWordTape (List.replicate xs.length true) (true::spent) v := by
      simpa only [List.length_cons,List.replicate_succ,recordWordLeft] using C v
    obtain ⟨mid,O,Q,R,C',F⟩ := scanBlock_exact hk Hk b x (xs.flatten++high) qp ruler
      (List.replicate xs.length true) spent (L x (List.mem_cons_self ..)) Ax W Hx
    obtain ⟨z,O',Q',R',C'',F'⟩ := ih mid (x.reverse++qp) (true::spent)
      (fun a M => L a (List.mem_cons_of_mem _ M)) Q R C'
    refine ⟨z,?_,?_,R',?_,fun j J => (F' j J).trans (F j J)⟩
    · simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using scanLive_join O O'
    · simpa only [List.flatten_cons,List.reverse_append,List.append_assoc] using Q'
    · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,
        List.singleton_append] using C''

/-- Exact first arrival at F's field on the old machine. No decoder,
    C1 replay or field row is included; both outer cursor turns are paid. -/
private theorem scanCountPrefix_exact {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (blocks : List (List Bool)) (high ruler : List Bool)
    (L : ∀ x ∈ blocks, x.length=ruler.length) (Pos : blocks.flatten≠[])
    (A : ∀ v, b (scanPair k 0 v)=prepackedWordTape [] (blocks.flatten++high) v)
    (W : ∀ v, b (scanPair k 1 v)=prepackedWordTape [] ruler v)
    (C : ∀ v, b (scanPair k 2 v)=prepackedWordTape (List.replicate blocks.length true) [] v) :
    ∃ z, scanLive hk Hk (blocks.length*(2*ruler.length+3)+2) (scan₂ .countStart,b)
      (scan₂ (.relay (.field (loanIndex .polynomialPreinversePrefix) false)),z) ∧
    (∀ v, z (scanPair k 0 v)=(prepackedWordTape blocks.flatten.reverse high v).move .left) ∧
    (z (scanPair k 0 false)).head=true ∧
    (∀ v, z (scanPair k 1 v)=b (scanPair k 1 v)) ∧
    (∀ v, z (scanPair k 2 v)=prepackedWordTape [] (List.replicate blocks.length true) v) ∧
    (∀ j, (∀ i v, j≠scanPair k i v) → z j=b j) := by
  let h := fun j => (b j).head
  let row := movePair h (hold h) (scanPair k 2) .left
  let start := fun j => recordApply (row j) (b j)
  have S : (machine₂ hk Hk).step (scan₂ .countStart,b)=some (scan₂ .block,start) := rfl
  have FC (j : Fin (tapes k)) (J : ∀ v, j≠scanPair k 2 v) : start j=b j := by
    change recordApply (row j) (b j)=_
    rw [scanApply_off k b _ 2 j .left J]
    exact Tape.write_self _
  have SA (v : Bool) : start (scanPair k 0 v)=prepackedWordTape [] (blocks.flatten++high) v :=
    (FC _ (scanPairApart v (by decide : (0 : Fin 3)≠2))).trans (A v)
  have SW (v : Bool) : start (scanPair k 1 v)=prepackedWordTape [] ruler v :=
    (FC _ (scanPairApart v (by decide : (1 : Fin 3)≠2))).trans (W v)
  have SC (v : Bool) : start (scanPair k 2 v)=
      (prepackedWordTape (List.replicate blocks.length true) [] v).move .left := by
    change recordApply (row _) (b _)=_
    rw [scanApply_at k,C]
  obtain ⟨mid,R,Q,Width,Count,F⟩ := scanBlocks_exact hk Hk start blocks high [] ruler [] L SA SW SC
  let g := fun j => (mid j).head
  let row₀ := movePair g (hold g) (scanPair k 2) .right
  let row' := movePair g row₀ (scanPair k 0) .left
  let z := fun j => recordApply (row' j) (mid j)
  have BC : g ((ports2 k).highMarks false)=false := by
    change (mid (scanPair k 2 false)).head=false
    rw [Count]
    rfl
  have T : scanRow (ports2 k) .block g=
      some (.relay (.field (loanIndex .polynomialPreinversePrefix) false),row') := by
    simp only [scanRow,BC,Bool.false_eq_true,ite_false]
    rfl
  have End : (machine₂ hk Hk).step (scan₂ .block,mid)=
      some (scan₂ (.relay (.field (loanIndex .polynomialPreinversePrefix) false)),z) := by
    change ((scanRow (ports2 k) .block g).map _).map _=_
    rw [T]
    rfl
  have Z (v : Bool) : z (scanPair k 0 v)=(prepackedWordTape blocks.flatten.reverse high v).move .left := by
    change recordApply (row' _) (mid _)=_
    rw [scanApply_at k,Q,List.append_nil]
  have FF (j : Fin (tapes k)) (J : ∀ v, j≠scanPair k 0 v) (K : ∀ v, j≠scanPair k 2 v) :
      z j=mid j := by
    change recordApply (row' j) (mid j)=_
    rw [scanApply_off k mid _ 0 j .left J,scanApply_off k mid _ 2 j .right K]
    exact Tape.write_self _
  refine ⟨z,?_,Z,?_,?_,?_,?_⟩
  · have K : 1+blocks.length*(2*ruler.length+3)+1=blocks.length*(2*ruler.length+3)+2 := by omega
    rw [← K]
    exact scanLive_join (scanLive_join (scanLive_one hk Hk S) R) (scanLive_one hk Hk End)
  · rw [Z]
    cases E : blocks.flatten.reverse with
    | nil => exact (Pos (List.reverse_eq_nil_iff.mp E)).elim
    | cons x xs => rw [recordWordLeft,recordWordHead]; rfl
  · intro v
    rw [FF _ (scanPairApart v (by decide : (1 : Fin 3)≠0))
      (scanPairApart v (by decide : (1 : Fin 3)≠2)),Width,W]
  · intro v
    change recordApply (row' _) (mid _)=_
    rw [scanApply_off k mid _ 0 _ .left (scanPairApart v (by decide : (2 : Fin 3)≠0)),
      scanApply_at k,Count,Tape.move_left_right,List.append_nil]
  · intro j J
    exact (FF j (J 0) (J 2)).trans ((F j J).trans (FC j (J 2)))

/-- Relabel the old live record bank, without copying any tape. -/
private def recordLift₂ {hk : 0<k} (s : FixedBitMultitape.Config Mid (tapes k)) :
    FixedBitMultitape.Config (Phase₂ k hk) (tapes k) :=
  (scan₂ (.relay s.1),s.2)

private def recordsAgree₂ (q : Mid) : Prop :=
  q≠.delimiter ∧ q≠.restore (loanIndex .polynomialPreinversePrefix)

private theorem fieldStep_lift₂ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config Mid (tapes k)}
    (E : (secondFieldMachine (ports2 k)).step s=some t) :
    (machine₂ hk Hk).step (recordLift₂ s)=some (recordLift₂ t) := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  change (relay2 (ports2 k) q h).map _=some t at E
  have H : q≠.issue := by
    rintro rfl
    cases E
  have R : (machine₂ hk Hk).transition (scan₂ (.relay q)) h =
      (relay2 (ports2 k) q h).map (fun (t,row) => (scan₂ (.relay t),row)) := by
    cases q <;> first | exact (H rfl).elim | simp only [machine₂,scan₂,scanRow,Option.map_map,Function.comp_def]
  cases V : relay2 (ports2 k) q h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨u,row⟩
    rw [V] at E
    cases E
    unfold FixedBitMultitape.step
    change ((machine₂ hk Hk).transition (scan₂ (.relay q)) h).map _=_
    rw [R,V]
    rfl

/-- Transport the exact live F/Q/field appendix of the original C2
    relay. The local .issue has no live row and is not run here. -/
private theorem fieldLive_lift₂ {k : Nat} (hk : 0<k) (Hk : 1<k) {i : Nat}
    {s t : FixedBitMultitape.Config Mid (tapes k)}
    (A : fieldLive (secondFieldMachine (ports2 k)) i s t) :
    scanLive hk Hk i (recordLift₂ s) (recordLift₂ t) := by
  let L := secondFieldMachine (ports2 k)
  let M := machine₂ hk Hk
  have P (j : Nat) (J : j ≤ i) : M.run j (recordLift₂ s)=recordLift₂ (L.run j s) :=
    live_prefix L M recordLift₂ (fun E => fieldStep_lift₂ hk Hk E)
      j s (fun p H => A.2 p (lt_of_lt_of_le H J))
  refine ⟨(P i le_rfl).trans (congrArg recordLift₂ A.1),?_⟩
  intro j J
  change M.step (M.run j (recordLift₂ s))≠none
  rw [P j (Nat.le_of_lt J)]
  cases E : L.step (L.run j s) with
  | none => exact (A.2 j J E).elim
  | some z =>
    rw [fieldStep_lift₂ hk Hk E]
    exact Option.some_ne_none _

private theorem recordStep_local₂ {k : Nat}
    {s t : FixedBitMultitape.Config Mid (tapes k)} (G : recordsAgree₂ s.1)
    (E : (recordMachine (ports2 k)).step s=some t) :
    (secondFieldMachine (ports2 k)).step s=some t := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  change (advanceMid (ports2 k) q h).map _=some t at E
  change (relay2 (ports2 k) q h).map _=some t
  have Rel : relay2 (ports2 k) q h=advanceMid (ports2 k) q h := by
    cases q with
    | delimiter => exact (G.1 rfl).elim
    | restore j =>
      have F : j≠loanIndex .polynomialPreinversePrefix := fun J => G.2 (congrArg Mid.restore J)
      simp only [relay2,F,ite_false]
    | _ => rfl
  rw [Rel]
  exact E

private theorem recordStep_lift₂ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config Mid (tapes k)} (G : recordsAgree₂ s.1)
    (E : (recordMachine (ports2 k)).step s=some t) :
    (machine₂ hk Hk).step (recordLift₂ s)=some (recordLift₂ t) :=
  fieldStep_lift₂ hk Hk (recordStep_local₂ G E)

/-- Reuse an existing live advanceMid prefix only on unchanged rows of
    the local C2 relay. The different delimiter/restore remain real. -/
private theorem recordLive_local₂ {k : Nat} {i : Nat}
    {s t : FixedBitMultitape.Config Mid (tapes k)}
    (A : recordLive (ports2 k) i s t)
    (G : ∀ j < i, recordsAgree₂ ((recordMachine (ports2 k)).run j s).1) :
    fieldLive (secondFieldMachine (ports2 k)) i s t := by
  let M := recordMachine (ports2 k)
  induction i generalizing s with
  | zero =>
    have E : s=t := A.1
    subst t
    exact ⟨rfl,fun j J => (Nat.not_lt_zero j J).elim⟩
  | succ i ih =>
    cases E : M.step s with
    | none => exact (A.2 0 (Nat.zero_lt_succ i) E).elim
    | some z =>
      have Shift (j : Nat) : M.run (j+1) s=M.run j z := by
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
      have S : recordLive (ports2 k) i z t := ⟨(Shift i).symm.trans A.1,
        fun j J => by
          change M.step (M.run j z)≠none
          rw [← Shift j]
          exact A.2 (j+1) (Nat.succ_lt_succ J)⟩
      have P' (j : Nat) (J : j < i) : recordsAgree₂ (M.run j z).1 := by
        rw [← Shift j]
        exact G (j+1) (Nat.succ_lt_succ J)
      have V := recordStep_local₂ (G 0 (Nat.zero_lt_succ i)) E
      simpa only [Nat.one_add,Nat.succ_eq_add_one,FixedBitMultitape.run] using fieldLive_join (secondFieldMachine (ports2 k)) (fieldLive_one (secondFieldMachine (ports2 k)) V) (ih S P')

private theorem recordLive_guarded₂ {k : Nat} (hk : 0<k) (Hk : 1<k) {i : Nat}
    {s t : FixedBitMultitape.Config Mid (tapes k)}
    (A : recordLive (ports2 k) i s t)
    (G : ∀ j < i, recordsAgree₂ ((recordMachine (ports2 k)).run j s).1) :
    scanLive hk Hk i (recordLift₂ s) (recordLift₂ t) :=
  fieldLive_lift₂ hk Hk (recordLive_local₂ A G)

private def afterRecords₂ : Mid → Bool
  | .delimiter | .field _ _ | .restoreStart _ | .restore _ | .wireStart | .wireLeft | .issue => true
  | _ => false

private def wireRows₂ : Mid → Bool
  | .wireStart | .wireLeft | .issue => true
  | _ => false

/-- Once the old relay leaves the reverse-record subroutine, none of
    its outgoing rows can return to .record. -/
private theorem afterRecords_step₂ (P : Ports k N) (q : Mid) (h : Fin N → Bool)
    (t : Mid) (row : Row N) (G : afterRecords₂ q=true) (E : advanceMid P q h=some (t,row)) :
    afterRecords₂ t=true := by
  cases q <;> cases G
  all_goals simp only [advanceMid] at E
  case delimiter =>
    split at E
    · cases E
    · cases E
      rfl
  case field i digit =>
    unfold appendForward at E
    split at E
    · cases E
    · cases V : (residentTapeMachine (P.append i) oldForward).transition
          (.inr (if digit then .digit else .tag)) h with
      | none => simp [V] at E
      | some a =>
        rcases a with ⟨p,r⟩
        simp only [V] at E
        cases p with
        | inl _ => cases E
        | inr p => cases p <;> cases E <;> rfl
  case restoreStart => cases E; rfl
  case restore i =>
    split at E
    · cases E; rfl
    · by_cases J : i.val+1<8
      · simp only [dite_eq_left J] at E
        cases E
        rfl
      · simp only [dite_eq_right J] at E
        cases E
        rfl
  case wireStart => cases E; rfl
  case wireLeft => split at E <;> cases E <;> rfl
  case issue => cases E

private theorem wireRows_step₂ (P : Ports k N) (q : Mid) (h : Fin N → Bool)
    (t : Mid) (row : Row N) (G : wireRows₂ q=true) (E : advanceMid P q h=some (t,row)) :
    wireRows₂ t=true := by
  cases q <;> cases G
  all_goals simp only [advanceMid] at E
  case wireStart => cases E; rfl
  case wireLeft => split at E <;> cases E <;> rfl
  case issue => cases E

private theorem midRun_preserves₂ (P : Ports k N) (p : Mid → Bool)
    (Step : ∀ q h t row, p q=true → advanceMid P q h=some (t,row) → p t=true)
    (i : Nat) (s : FixedBitMultitape.Config Mid N) (G : p s.1=true) :
    p ((recordMachine P).run i s).1=true := by
  induction i generalizing s with
  | zero => exact G
  | succ i ih =>
    rw [FixedBitMultitape.run]
    apply ih
    rcases s with ⟨q,b⟩
    let h := fun j => (b j).head
    cases V : advanceMid P q h with
    | none =>
      have D : (recordMachine P).step (q,b)=none := by
        change (advanceMid P q h).map _=none
        rw [V]
        rfl
      simpa only [FixedBitMultitape.advance,D,Option.getD_none] using G
    | some a =>
      rcases a with ⟨t,row⟩
      have D := recordStepOfRow P b q t row V
      simpa only [FixedBitMultitape.advance,D,Option.getD_some] using Step q h t row G V

/-- The selected record loop uses the literal local C2 relay. Ending back at
    .record excludes any earlier exit into the divergent field rows. -/
private theorem recordLoop_local₂ {k : Nat} {i : Nat}
    {b z : Fin (tapes k) → Tape Bool} (A : recordLive (ports2 k) i (.record,b) (.record,z)) :
    fieldLive (secondFieldMachine (ports2 k)) i (.record,b) (.record,z) := by
  apply recordLive_local₂ A
  intro j J
  let M := recordMachine (ports2 k)
  let s : FixedBitMultitape.Config Mid (tapes k) := (.record,b)
  have No : afterRecords₂ (M.run j s).1≠true := by
    intro G
    have H := midRun_preserves₂ (ports2 k) afterRecords₂ (afterRecords_step₂ (ports2 k))
      (i-j) (M.run j s) G
    change afterRecords₂ (M.run (i-j) (M.run j s)).1=true at H
    rw [← FixedBitMultitape.run_add,show j+(i-j)=i by omega,A.1] at H
    cases H
  exact ⟨fun E => No (by rw [E]; rfl),fun E => No (by rw [E]; rfl)⟩

private theorem recordLoop_lift₂ {k : Nat} (hk : 0<k) (Hk : 1<k) {i : Nat}
    {b z : Fin (tapes k) → Tape Bool} (A : recordLive (ports2 k) i (.record,b) (.record,z)) :
    scanLive hk Hk i (scan₂ (.relay .record),b) (scan₂ (.relay .record),z) :=
  fieldLive_lift₂ hk Hk (recordLoop_local₂ A)

/-- The same old wire rewind followed by the genuine single C2 issue
    row. The issue row preserves the entire physical bank. -/
private theorem recordWire_issue₂ {k : Nat} (hk : 0<k) (Hk : 1<k) {i : Nat}
    {b z : Fin (tapes k) → Tape Bool} (A : recordLive (ports2 k) i (.wireStart,b) (.issue,z)) :
    scanLive hk Hk (i+1) (scan₂ (.relay .wireStart),b) (nextStart₂ k hk,z) := by
  have R := recordLive_guarded₂ hk Hk A (fun j _ => by
    have G := midRun_preserves₂ (ports2 k) wireRows₂ (wireRows_step₂ (ports2 k)) j (.wireStart,b) rfl
    constructor <;> (intro E; rw [E] at G; cases G))
  have Gate : (machine₂ hk Hk).step (scan₂ (.relay .issue),z)=some (nextStart₂ k hk,z) := by
    change some (nextStart₂ k hk,fun j => (z j).write (z j).head)=_
    rw [funext fun j => Tape.write_self (z j)]
  exact scanLive_join R (scanLive_one hk Hk Gate)

/-- Stop before the original third loader: useful for an exact bank
receipt, or a small replay. This only changes behavior at that gate. -/
def relayCut₂ {k : Nat} (hk : 0 < k) (Hk : 1 < k) :
    FixedBitMultitape (Phase₂ k hk) (tapes k) :=
  let M := machine₂ hk Hk
  { controlFinite := M.controlFinite
    transition := fun q h =>
      match q with
      | .inr (.inr _) => none
      | _ => M.transition q h }


private def markerFrontLive (hk : 0<k) (Hk : 1<k) (n : Nat)
    (s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) : Prop :=
  (machine₂ hk Hk).run n s=t ∧
  ∀ j < n, (machine₂ hk Hk).step ((machine₂ hk Hk).run j s)≠none

private theorem markerFront_cons (hk : 0<k) (Hk : 1<k) {n : Nat}
    {s t u : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)}
    (E : (machine₂ hk Hk).step s=some t) (T : markerFrontLive hk Hk n t u) :
    markerFrontLive hk Hk (n+1) s u := by
  refine ⟨by simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
    using T.1,?_⟩
  intro j J
  cases j with
  | zero =>
    change (machine₂ hk Hk).step s≠none
    rw [E]
    exact Option.some_ne_none _
  | succ j =>
    simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using
      T.2 j (Nat.lt_of_succ_lt_succ J)

private theorem markerFront_hold (hk : 0<k) (Hk : 1<k)
    (s t : Phase₂ k hk) (b : Fin (tapes k) → Tape Bool)
    (E : (machine₂ hk Hk).transition s (fun j => (b j).head)=
      some (t,hold (fun j => (b j).head))) :
    (machine₂ hk Hk).step (s,b)=some (t,b) := by
  unfold FixedBitMultitape.step
  dsimp only [Prod.fst,Prod.snd]
  rw [E]
  exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self (b j)))

/-- Proof of a literal one-marker row. No selector, state, or row
table is added to the existing second controller. -/
private theorem markerFront_step (hk : 0<k) (Hk : 1<k)
    (s t : Scan) (S : s=.seekMark ∨ s=.clearMark)
    (b : Fin (tapes k) → Tape Bool) (x : Bool) (d : Dir)
    (E : let a := (ports2 k).wmark
         let h := fun j => (b j).head
         scanRow (ports2 k) s h=some (t,put (hold h) a (x,some d))) :
    let a := (ports2 k).wmark
    (machine₂ hk Hk).step (scan₂ s,b)=
      some (scan₂ t,Function.update b a (((b a).write x).move d)) := by
  let a := (ports2 k).wmark
  let h := fun j => (b j).head
  let row := put (hold h) a (x,some d)
  have V : (machine₂ hk Hk).transition (scan₂ s) h=
      (scanRow (ports2 k) s h).map (fun (t,row) => (scan₂ t,row)) := by
    rcases S with rfl|rfl <;> rfl
  change (scanRow (ports2 k) s h)=some (t,row) at E
  unfold FixedBitMultitape.step
  change ((machine₂ hk Hk).transition (scan₂ s) h).map _=_
  rw [V,E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  change recordApply (row j) (b j)=Function.update b a (((b a).write x).move d) j
  by_cases J : j=a
  · subst j
    simp only [row,put,ite_true,recordApply,Function.update_self]
  · simp only [row,put,ite_eq_right J,Function.update_of_ne J,hold,recordApply,h,Tape.write_self]

private theorem markerFront_clear (hk : 0<k) (Hk : 1<k)
    (n : Nat) (b : Fin (tapes k) → Tape Bool)
    (B : b (ports2 k).wmark=(Tape.mk₂ (List.replicate n true) []).move .left) :
    markerFrontLive hk Hk (n+2) (scan₂ .clearMark,b)
      (load₂ (.inl (0,.tag)),Function.update b (ports2 k).wmark (Tape.mk₁ [])) := by
  induction n generalizing b with
  | zero =>
    let z := Function.update b (ports2 k).wmark (Tape.mk₁ [])
    have H : (b (ports2 k).wmark).head=false := by rw [show b (ports2 k).wmark=_ from B]; rfl
    have B' : ((b (ports2 k).wmark).write false).move .right=Tape.mk₁ [] := by
      rw [← H,Tape.write_self,B,Tape.move_left_right]
      rfl
    have Move : (machine₂ hk Hk).step (scan₂ .clearMark,b)=some (scan₂ .decodeGate,z) := by
      have E := markerFront_step hk Hk .clearMark .decodeGate (Or.inr rfl) b false .right
        (by
          change scanRow (ports2 k) .clearMark (fun j => (b j).head)=_
          simp only [scanRow,H,Bool.false_eq_true,ite_false,keepMove])
      simpa only [B',z] using E
    have Gate : (machine₂ hk Hk).step (scan₂ .decodeGate,z)=some (load₂ (.inl (0,.tag)),z) :=
      markerFront_hold hk Hk _ _ z rfl
    exact markerFront_cons hk Hk Move (markerFront_cons hk Hk Gate ⟨rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩)
  | succ n ih =>
    let z := Function.update b (ports2 k).wmark (((b (ports2 k).wmark).write false).move .left)
    have H : (b (ports2 k).wmark).head=true := by
      rw [show b (ports2 k).wmark=_ from B,List.replicate_succ,recordTapeLeft]
      rfl
    have Move : (machine₂ hk Hk).step (scan₂ .clearMark,b)=some (scan₂ .clearMark,z) := by
      refine markerFront_step hk Hk .clearMark .clearMark (Or.inr rfl) b false .left ?_
      change scanRow (ports2 k) .clearMark (fun j => (b j).head)=_
      simp only [scanRow,H,ite_true]
    have Z : z (ports2 k).wmark=(Tape.mk₂ (List.replicate n true) []).move .left := by
      dsimp only [z]
      rw [Function.update_self,B,List.replicate_succ,recordTapeLeft]
      rfl
    have Tail := markerFront_cons hk Hk Move (ih z Z)
    change markerFrontLive hk Hk ((n+2)+1) (scan₂ .clearMark,b)
      (load₂ (.inl (0,.tag)),Function.update z (ports2 k).wmark (Tape.mk₁ [])) at Tail
    dsimp only [z] at Tail
    rw [Function.update_idem] at Tail
    simpa only [Nat.succ_add] using Tail

private theorem markerFront_seek (hk : 0<k) (Hk : 1<k)
    (p r : Nat) (b : Fin (tapes k) → Tape Bool)
    (B : b (ports2 k).wmark=Tape.mk₂ (List.replicate p true) (List.replicate r true)) :
    markerFrontLive hk Hk (p+2*r+3) (scan₂ .seekMark,b)
      (load₂ (.inl (0,.tag)),Function.update b (ports2 k).wmark (Tape.mk₁ [])) := by
  induction r generalizing p b with
  | zero =>
    let z := Function.update b (ports2 k).wmark ((b (ports2 k).wmark).move .left)
    have H : (b (ports2 k).wmark).head=false := by rw [show b (ports2 k).wmark=_ from B]; rfl
    have Move : (machine₂ hk Hk).step (scan₂ .seekMark,b)=some (scan₂ .clearMark,z) := by
      have E := markerFront_step hk Hk .seekMark .clearMark (Or.inl rfl) b false .left
        (by
          change scanRow (ports2 k) .seekMark (fun j => (b j).head)=_
          simp only [scanRow,H,Bool.false_eq_true,ite_false,keepMove])
      simpa only [← H,Tape.write_self,z] using E
    have Z : z (ports2 k).wmark=(Tape.mk₂ (List.replicate p true) []).move .left := by
      dsimp only [z]
      rw [Function.update_self,B]
      rfl
    have Tail := markerFront_cons hk Hk Move (markerFront_clear hk Hk p z Z)
    change markerFrontLive hk Hk (p+2+1) (scan₂ .seekMark,b)
      (load₂ (.inl (0,.tag)),Function.update z (ports2 k).wmark (Tape.mk₁ [])) at Tail
    dsimp only [z] at Tail
    rw [Function.update_idem] at Tail
    simpa only [Nat.mul_zero,Nat.add_zero] using Tail
  | succ r ih =>
    let z := Function.update b (ports2 k).wmark ((b (ports2 k).wmark).move .right)
    have H : (b (ports2 k).wmark).head=true := by rw [show b (ports2 k).wmark=_ from B,List.replicate_succ (n:=r)]; rfl
    have Move : (machine₂ hk Hk).step (scan₂ .seekMark,b)=some (scan₂ .seekMark,z) := by
      have E := markerFront_step hk Hk .seekMark .seekMark (Or.inl rfl) b true .right
        (by
          change scanRow (ports2 k) .seekMark (fun j => (b j).head)=_
          simp only [scanRow,H,ite_true,keepMove])
      simpa only [← H,Tape.write_self,z] using E
    have Z : z (ports2 k).wmark=Tape.mk₂ (List.replicate (p+1) true) (List.replicate r true) := by
      dsimp only [z]
      rw [Function.update_self,B,List.replicate_succ (n:=r),List.replicate_succ (n:=p)]
      rfl
    have Tail := markerFront_cons hk Hk Move (ih (p+1) z Z)
    change markerFrontLive hk Hk ((p+1+2*r+3)+1) (scan₂ .seekMark,b)
      (load₂ (.inl (0,.tag)),Function.update z (ports2 k).wmark (Tape.mk₁ [])) at Tail
    dsimp only [z] at Tail
    rw [Function.update_idem] at Tail
    have K : (p+1+2*r+3)+1=p+2*(r+1)+3 := by omega
    exact K ▸ Tail

/-- Retire only the rewound marker of the previous C1 input packet.
The live original C1 answer and every other head are untouched until
the literal single-field decoder has been entered. -/
private theorem secondRelay_marker_front (hk : 0<k) (Hk : 1<k)
    (n : Nat) (b : Fin (tapes k) → Tape Bool)
    (B : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate n true)) :
    markerFrontLive hk Hk (2*n+4) (afterC1 k hk,b)
      (load₂ (.inl (0,.tag)), Function.update b (oldAddress (wireMarksAddress k)) (Tape.mk₁ [])) := by
  have Gate : (machine₂ hk Hk).step (afterC1 k hk,b)=some (scan₂ .seekMark,b) :=
    markerFront_hold hk Hk _ _ b rfl
  change markerFrontLive hk Hk (2*n+4) (afterC1 k hk,b)
    (load₂ (.inl (0,.tag)),Function.update b (ports2 k).wmark (Tape.mk₁ []))
  have K : (0+2*n+3)+1=2*n+4 := by omega
  exact K ▸ markerFront_cons hk Hk Gate (markerFront_seek hk Hk 0 n b B)

/-- The decoder's genuine stopped control crosses the original
stationary gate. This does not execute (or authenticate) the decoder. -/
private theorem secondRelay_count_gate (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) :
    (machine₂ hk Hk).step (load₂ (.inr ()),b)=some (scan₂ .countStart,b) :=
  markerFront_hold hk Hk _ _ b rfl

/-- Use the already checked one-field copy/rewind theorem at its actual
resident addresses. The padded observation is only used to recover the
first halt, never to bill extra decoder rows. -/
private theorem residentOneField_first {N : Nat} (D : ResidentTapeLanes 3 N)
    (b : Fin N → Tape Bool) (raw : List Bool)
    (Raw : b (D.address 0)=Tape.mk₁ (prepackedField raw))
    (Virgin : ∀ v, b (D.address (localPair v).succ)=prepackedWordTape [] [] v) :
    let L := residentTapeMachine D oneField
    let x : FixedBitMultitape.Config LoadQ N := (.inl (0,.tag),b)
    ∃ (i : Nat) (out : Fin N → Tape Bool),
      i ≤ prepackedFieldTicks raw ∧
      L.run i x=(.inr (),out) ∧ (∀ j < i, L.step (L.run j x)≠none) ∧
      out (D.address 0)=Tape.mk₂ (prepackedField raw).reverse [] ∧
      (∀ v, out (D.address (localPair v).succ)=prepackedWordTape [] raw v) ∧
      ∀ j, D.select j=none → out j=b j := by
  intro L x
  let t := prepackedFieldTicks raw
  let park : Fin 2 → Tape Bool := fun j => b (D.address j.succ)
  let src := Tape.mk₂ [] (prepackedField raw++[])
  let tap := Tape.mk₂ (prepackedField raw).reverse []
  have B : residentTapeView D x =
      (.inl (0,.tag),Fin.cases src (prepackedInstall localPair (prepackedWordTape [] []) park)) := by
    refine Prod.ext rfl (funext fun j => ?_)
    fin_cases j
    · change b (D.address 0)=Tape.mk₂ [] (prepackedField raw++[])
      simpa only [Tape.mk₁,List.append_nil] using Raw
    · exact Virgin false
    · exact Virgin true
  have V : residentTapeView D (L.run t x)=
      (.inr (),Fin.cases tap (prepackedInstall localPair (prepackedWordTape [] raw) park)) := by
    rw [(residentTapeRun D oneField x t).1,B]
    have R := prepackedMultitape_field noCore () (fun (_ : Fin 1) => localPair)
      0 (by decide : Function.Injective localPair) raw [] [] park
    refine R.trans (Prod.ext rfl (funext fun j => ?_))
    fin_cases j
    · simp only [tap,List.append_nil]
    · rfl
    · rfl
  let out := (L.run t x).2
  have Exit : (L.run t x).1=.inr () := congrArg Prod.fst V
  have Y : L.run t x=(.inr (),out) := Prod.ext Exit rfl
  have Halt : L.step (L.run t x)=none := by rw [Y]; rfl
  obtain ⟨i,Bnd,First⟩ := FixedBitMultitape.runToHalt_of_run L x t Halt
  obtain ⟨Run,_,Live⟩ := FixedBitMultitape.runToHalt_spec L x t i (L.run t x) First
  refine ⟨i,out,Bnd,Run.trans Y,Live,congrFun (congrArg Prod.snd V) 0,?_,
    (residentTapeRun D oneField x t).2⟩
  intro v
  cases v
  · exact congrFun (congrArg Prod.snd V) 1
  · exact congrFun (congrArg Prod.snd V) 2

private def secondLoadLift {hk : 0<k} (s : FixedBitMultitape.Config LoadQ N) :
    FixedBitMultitape.Config (Phase₂ k hk) N :=
  (load₂ s.1,s.2)

private theorem secondLoadStep (hk : 0<k) (Hk : 1<k)
    {s z : FixedBitMultitape.Config LoadQ (tapes k)}
    (E : (residentTapeMachine (decoder2 k) oneField).step s=some z) :
    (machine₂ hk Hk).step (secondLoadLift s)=some (secondLoadLift z) := by
  rcases s with ⟨p,b⟩
  let h := fun j => (b j).head
  let L := residentTapeMachine (decoder2 k) oneField
  change (L.transition p h).map _=some z at E
  cases V : L.transition p h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨q,row⟩
    rw [V] at E
    cases E
    unfold FixedBitMultitape.step
    change (match L.transition p h with
      | some (s,act) => some (load₂ s,act)
      | none => match p with
        | .inr () => some (scan₂ .countStart,hold h)
        | _ => none).map _=_
    rw [V]
    rfl

/-- After retiring the old marker, consume the actual C1 answer once
into the original virgin quotient pair and take the literal count-entry
gate. No count move or C2 input write is included. -/
private theorem secondRelay_front (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (m : Nat) (raw : List Bool)
    (Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate m true))
    (Raw : b (oldAddress (engineAddress k 1 0))=Tape.mk₁ (prepackedField raw))
    (Virgin : ∀ v, b (quotientAddress k v)=prepackedWordTape [] [] v) :
    ∃ (i : Nat) (out : Fin (tapes k) → Tape Bool),
      i ≤ prepackedFieldTicks raw ∧
      markerFrontLive hk Hk ((2*m+4)+(i+1)) (afterC1 k hk,b) (scan₂ .countStart,out) ∧
      out (oldAddress (engineAddress k 1 0))=Tape.mk₂ (prepackedField raw).reverse [] ∧
      (∀ v, out (quotientAddress k v)=prepackedWordTape [] raw v) ∧
      out (oldAddress (wireMarksAddress k))=Tape.mk₁ [] ∧
      ∀ j, j≠oldAddress (wireMarksAddress k) → (decoder2 k).select j=none → out j=b j := by
  let D := decoder2 k
  let mark := oldAddress (wireMarksAddress k)
  let b₁ := Function.update b mark (Tape.mk₁ [])
  let L := residentTapeMachine D oneField
  let x : FixedBitMultitape.Config LoadQ (tapes k) := (.inl (0,.tag),b₁)
  have Away (j : Fin 3) : D.address j≠mark := by
    fin_cases j
    · intro E
      exact engineAddress_ne_outer k 1 0 22 (oldAddress_injective _ E)
    · exact (old_ne_tail k (wireMarksAddress k) 4).symm
    · exact (old_ne_tail k (wireMarksAddress k) 5).symm
  have R : b₁ (D.address 0)=Tape.mk₁ (prepackedField raw) :=
    (Function.update_of_ne (Away 0) _ _).trans Raw
  have Q (v : Bool) : b₁ (D.address (localPair v).succ)=prepackedWordTape [] [] v :=
    (Function.update_of_ne (Away _) _ _).trans (by cases v <;> exact Virgin _)
  obtain ⟨i,out,Bnd,Run,Live,W,Words,Frame⟩ := residentOneField_first D b₁ raw R Q
  have Start : markerFrontLive hk Hk (2*m+4) (afterC1 k hk,b) (secondLoadLift x) :=
    secondRelay_marker_front hk Hk m b Mark
  have Lift (j : Nat) (J : j ≤ i) :
      (machine₂ hk Hk).run j (secondLoadLift x)=secondLoadLift (L.run j x) :=
    live_prefix L (machine₂ hk Hk) secondLoadLift (fun E => secondLoadStep hk Hk E)
      j x (fun p H => Live p (lt_of_lt_of_le H J))
  have Leave := secondRelay_count_gate hk Hk out
  have Suffix : markerFrontLive hk Hk (i+1) (secondLoadLift x) (scan₂ .countStart,out) := by
    refine ⟨?_,?_⟩
    · rw [FixedBitMultitape.run_add,Lift i le_rfl,Run]
      change (machine₂ hk Hk).run 1 (load₂ (.inr ()),out) = _
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Leave,Option.getD_some]
    · intro j J
      have K := Nat.lt_succ_iff.mp J
      rw [Lift j K]
      rcases lt_or_eq_of_le K with H|rfl
      · cases E : L.step (L.run j x) with
        | none => exact (Live j H E).elim
        | some z =>
          rw [secondLoadStep hk Hk E]
          exact Option.some_ne_none _
      · rw [Run]
        change (machine₂ hk Hk).step (load₂ (.inr ()),out)≠none
        rw [Leave]
        exact Option.some_ne_none _
  have Off : D.select mark=none := by
    cases E : D.select mark with
    | none => rfl
    | some j => exact (Away j (D.exactSelect mark j E)).elim
  refine ⟨i,out,Bnd,⟨?_,?_⟩,W,?_,?_,?_⟩
  · rw [FixedBitMultitape.run_add,Start.1]
    exact Suffix.1
  · intro j J
    by_cases H : j < 2*m+4
    · exact Start.2 j H
    · have K : j-(2*m+4) < i+1 := by omega
      rw [show j=(2*m+4)+(j-(2*m+4)) by omega,FixedBitMultitape.run_add,Start.1]
      exact Suffix.2 _ K
  · intro v
    cases v
    · exact Words false
    · exact Words true
  · exact (Frame mark Off).trans (Function.update_self mark _ b)
  · intro j J F
    exact (Frame j F).trans (Function.update_of_ne J _ _)

private theorem reverseRelayBlocks (blocks : List (List Bool)) :
    blocks.reverse.flatMap List.reverse=blocks.flatten.reverse := by
  induction blocks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.flatten_cons,List.reverse_append,ih]

private theorem decoder2_other (k : Nat) (j : Fin (tapes k))
    (Answer : j≠oldAddress (engineAddress k 1 0)) (A : ∀ v, j≠(ports2 k).a v) :
    (decoder2 k).select j=none := by
  change selectThree (oldAddress (engineAddress k 1 0)) ((ports2 k).a false) ((ports2 k).a true) j=none
  simp only [selectThree,ite_eq_right Answer,ite_eq_right (A false),ite_eq_right (A true)]

/-- Same machine and original numbered tapes, from the genuine C1
first halt to the genuine C2 loader (but not a step of C2). The prefix
blocks are low coefficients first in the actual C1 answer; the Q field
is emitted in the reverse block order from the reached boundary. -/
theorem secondRelay_uniform_withC0Input (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (m : Nat) (blocks : List (List Bool)) (high : List Bool)
    (loans : Fin 8 → List Bool)
    (lengths : ∀ xs ∈ blocks, xs.length=(loans 6).length) (Pos : blocks.flatten≠[])
    (Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate m true))
    (Raw : b (oldAddress (engineAddress k 1 0))=Tape.mk₁ (prepackedField (blocks.flatten++high)))
    (Virgin : ∀ v, b (quotientAddress k v)=prepackedWordTape [] [] v)
    (BlankTmp : ∀ v, b (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v)
    (Count : ∀ v, b (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v)
    (BlankWire : b (oldAddress (engineAddress k 2 1))=Tape.mk₁ [])
    (Loans : fieldLoanHeads (ports2 k) loans b) :
    let packet := bootWire (loans 0 :: blocks.reverse.flatten :: secondSuffix.map loans)
    let scanTicks := blocks.length*(2*(loans 6).length+3)+2
    let appendixTicks :=
      (3*(loans 0).length+3)+(3*(loans 6).length+4)*blocks.reverse.length+
        (2+listedFieldTicks loans secondSuffix)
    ∃ (i : Nat) (out : Fin (tapes k) → Tape Bool),
      i ≤ prepackedFieldTicks (blocks.flatten++high) ∧
      scanLive hk Hk ((((2*m+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1))
        (afterC1 k hk,b) (nextStart₂ k hk,out) ∧
      out (oldAddress (engineAddress k 2 1))=Tape.mk₁ packet ∧
      out (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate packet.length true) ∧
      fieldLoanHeads (ports2 k) loans out ∧
      (∀ v, out (divisorAddress k v)=b (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (dividendAddress k v))=b (oldAddress (dividendAddress k v))) ∧
      (∀ j : Fin (engineSpan k), j≠1 →
        out (oldAddress (engineAddress k 2 j))=b (oldAddress (engineAddress k 2 j))) ∧
      (∀ v, out (oldAddress (highMarksAddress k v))=
        prepackedWordTape (List.replicate blocks.length true) [] v) ∧
      (∀ i : Fin 8, (i=0 ∨ i=4) → ∀ v,
        out (oldAddress (loanAtIndex k i v))=b (oldAddress (loanAtIndex k i v))) ∧
      out (oldAddress (engineAddress k 0 1))=b (oldAddress (engineAddress k 0 1)) := by
  intro packet scanTicks appendixTicks
  let P := ports2 k
  let Apart := fixedRecordApart₂ k
  let WireMarkApart := secondWireMarkApart k
  let r := loans 6
  let qblocks := blocks.reverse
  let qTicks := (3*r.length+4)*qblocks.length
  let fbits := prepackedField (loans 0)
  let esc := qblocks.flatMap recordPopEsc
  let suffix := false::listedFieldBits loans secondSuffix
  have LR (xs : List Bool) (X : xs∈qblocks) : xs.length=r.length :=
    lengths _ (List.mem_reverse.mp X)
  have Rev : qblocks.flatMap List.reverse=blocks.flatten.reverse := reverseRelayBlocks blocks
  obtain ⟨i,c,IB,Front,_,Q,BlankMark,FrontFrame⟩ :=
    secondRelay_front hk Hk b m (blocks.flatten++high) Mark Raw Virgin
  have FrontKeeps (j : Fin (tapes k)) (A : ∀ v, j≠P.a v)
      (S : j≠oldAddress (engineAddress k 1 0)) (M : j≠P.wmark) : c j=b j :=
    FrontFrame j M (decoder2_other k j S A)
  have CountAt (v : Bool) : c (scanPair k 2 v)=
      prepackedWordTape (List.replicate blocks.length true) [] v := by
    refine (FrontKeeps _ (fun u => (Apart.takeHigh 0 u v).symm) ?_ (Apart.highMark v)).trans (Count v)
    intro E
    cases v
    · exact engineAddress_ne_outer k 1 0 20 (oldAddress_injective _ E.symm)
    · exact engineAddress_ne_outer k 1 0 21 (oldAddress_injective _ E.symm)
  have Lc : fieldLoanHeads P loans c := by
    intro j v
    let A := secondLoanApart k j v
    exact (FrontKeeps _ (fun u => A.scan 0 u (Or.inr (by decide)))
      A.answer A.mark).trans (Loans j v)
  have WidthAt (v : Bool) : c (scanPair k 1 v)=prepackedWordTape [] r v := Lc 6 v
  obtain ⟨s,Scan,Qat,_,Width,Counts,ScanFrame⟩ :=
    scanCountPrefix_exact hk Hk c blocks high r lengths Pos Q WidthAt CountAt
  have Ls : fieldLoanHeads P loans s := by
    intro j v
    by_cases J : j=6
    · subst j
      exact (Width v).trans (Lc 6 v)
    · exact (ScanFrame _ (fun p u => (secondLoanApart k j v).scan p u (Or.inl J))).trans (Lc j v)
  have TmpAt (v : Bool) : s (P.tmp v)=prepackedWordTape [] [] v := by
    have H (u : Bool) (p : Fin 3) (N : (2 : Fin 3)≠p) : P.tmp v≠takePair P p u := by
      intro E
      have F : ((2 : Fin 3),v)=(p,u) := Apart.take E
      exact N (congrArg Prod.fst F)
    have S : ∀ p u, P.tmp v≠scanPair k p u := by
      intro p u
      fin_cases p
      · exact H u 0 (by decide)
      · exact H u 1 (by decide)
      · exact Apart.takeHigh 2 v u
    have Answer : P.tmp v≠oldAddress (engineAddress k 1 0) := by
      intro E
      cases v
      · exact engineAddress_ne_outer k 1 0 18 (oldAddress_injective _ E.symm)
      · exact engineAddress_ne_outer k 1 0 19 (oldAddress_injective _ E.symm)
    exact (ScanFrame _ S).trans
      ((FrontKeeps _ (fun u => H u 0 (by decide)) Answer (Apart.pop.tmpMark v)).trans (BlankTmp v))
  have WireTake (p : Fin 3) (v : Bool) : wire P≠takePair P p v := by
    fin_cases p
    · exact (Apart.sourceWire v).symm
    · exact (Apart.pop.widthWire v).symm
    · exact (Apart.pop.tmpWire v).symm
  have WireScan (p : Fin 3) (v : Bool) : wire P≠scanPair k p v := by
    fin_cases p
    · exact WireTake 0 v
    · exact WireTake 1 v
    · exact (Apart.highWire v).symm
  have MarkScan (p : Fin 3) (v : Bool) : P.wmark≠scanPair k p v := by
    fin_cases p
    · exact (Apart.sourceMark v).symm
    · exact (Apart.pop.widthMark v).symm
    · exact (Apart.highMark v).symm
  have Ws : s (wire P)=Tape.mk₂ [] [] :=
    (ScanFrame _ WireScan).trans
      ((FrontKeeps _ (WireTake 0) (fun E => engineAddress_ne_of_engine_ne
        (by decide : (2 : Fin 3)≠1) 1 0 (oldAddress_injective _ E)) WireMarkApart).trans BlankWire)
  have Ms : s P.wmark=Tape.mk₂ [] [] := (ScanFrame _ MarkScan).trans BlankMark
  have Consume : ∀ a, a (wire P)=Tape.mk₂ (fbits.reverse++[]) [] →
      a P.wmark=Tape.mk₂ (List.replicate fbits.length true++[]) [] →
      (∀ j, j≠wire P → j≠P.wmark → a j=s j) →
      ∃ q, fieldLive (secondFieldMachine P) qTicks (.record,a) (.record,q) ∧
        q (wire P)=Tape.mk₂ (esc.reverse++fbits.reverse++[]) [] ∧
        q P.wmark=Tape.mk₂ (List.replicate esc.length true++List.replicate fbits.length true++[]) [] ∧
        fieldLoanHeads P loans q ∧ recordFrame P a q ∧
        ∀ v, q (P.highMarks v)=prepackedWordTape (List.replicate qblocks.length true) [] v := by
    intro a Wa Ma Keep
    have V : TakeView P a (qblocks.flatMap List.reverse) [] high [] r [] := by
      refine ⟨?_,?_,?_⟩
      · intro v
        change a (P.a v)=_
        rw [Keep _ (Apart.sourceWire v) (Apart.sourceMark v),Rev,List.append_nil]
        exact Qat v
      · intro v
        exact (Keep _ (Apart.pop.widthWire v) (Apart.pop.widthMark v)).trans (Ls 6 v)
      · intro v
        exact (Keep _ (Apart.pop.tmpWire v) (Apart.pop.tmpMark v)).trans (TmpAt v)
    have H (v : Bool) : a (P.highMarks v)=
        prepackedWordTape [] (List.replicate qblocks.length true++[]) v := by
      rw [Keep _ (Apart.highWire v) (Apart.highMark v)]
      change s (scanPair k 2 v)=_
      simpa only [qblocks,List.length_reverse,List.append_nil] using Counts v
    obtain ⟨q,ScanQ,_,WidthQ,_,CountQ,Wq,Mq,QFrame⟩ :=
      advanceMid_blocks_exact P Apart qblocks a [] high r [] [] _ _
        (fun xs X => (LR xs X).symm) V H Wa Ma
    refine ⟨q,recordLoop_local₂ ScanQ,?_,?_,?_,QFrame,?_⟩
    · simpa only [esc,List.append_assoc] using Wq
    · simpa only [esc,firstRelay_escape_length r qblocks LR,List.append_assoc] using Mq
    · intro j v
      by_cases J : j=6
      · subst j
        exact WidthQ v
      · let G := secondLoanApart k j v
        exact (QFrame _ (fun p u => G.take p u (Or.inl J)) G.high G.wire G.mark).trans
          ((Keep _ G.wire G.mark).trans (Ls j v))
    · intro v
      simpa only [List.append_nil] using CountQ v
  obtain ⟨q,z,_,Append,Wz,Mz,LoansZ,AfterQ,AppendFrame,CountQ⟩ :=
    relay2_appendix_exact k loans s [] [] qTicks qblocks Ls Ws Ms Consume
  have Packet : fbits++esc++suffix=packet := by
    simp only [fbits,esc,suffix,packet,bootWire,List.flatMap_cons,List.flatMap_map,
      ← firstRelay_escape_blocks,List.append_assoc,List.singleton_append]
    rfl
  have Wz' : z (wire P)=Tape.mk₂ packet.reverse [] := by
    have E : z (wire P)=Tape.mk₂ ((fbits++esc++suffix).reverse++[]) [] := Wz
    rw [E,Packet,List.append_nil]
  have Mz' : z P.wmark=Tape.mk₂ (List.replicate packet.length true) [] := by
    have E : z P.wmark=Tape.mk₂ (List.replicate (fbits++esc++suffix).length true++[]) [] := Mz
    rw [E,Packet,List.append_nil]
  obtain ⟨out,Rewind,Wire,Rewound,RewindFrame⟩ :=
    advanceMid_wire_exact P WireMarkApart z packet Wz' Mz'
  have Whole : scanLive hk Hk ((((2*m+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1))
      (afterC1 k hk,b) (nextStart₂ k hk,out) :=
    scanLive_join (scanLive_join (scanLive_join Front Scan) (fieldLive_lift₂ hk Hk Append))
      (recordWire_issue₂ hk Hk Rewind)
  have Stay (j : Fin (tapes k)) (G : SecondFrameApart k j) : out j=b j :=
    (RewindFrame j G.wire G.mark).trans ((AppendFrame j G.take G.high G.wire G.mark).trans
      ((ScanFrame j G.scan).trans (FrontKeeps j (G.scan 0) G.answer G.mark)))
  have FinalLoans := fieldLoanHeads_park P (ports2FieldLayout k) loans z out LoansZ RewindFrame
  have SameF (v : Bool) : out (divisorAddress k v)=b (divisorAddress k v) := by
    cases v
    · exact (FinalLoans 0 false).trans (Loans 0 false).symm
    · exact (FinalLoans 0 true).trans (Loans 0 true).symm
  have CountOut (v : Bool) : out (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v := by
    change out (P.highMarks v)=_
    exact (RewindFrame _ (Apart.highWire v) (Apart.highMark v)).trans
      ((AfterQ _ (Apart.highWire v) (Apart.highMark v)).trans (by
        change q (P.highMarks v)=_
        simpa only [qblocks,List.length_reverse] using CountQ v))
  have InputApart : SecondFrameApart k (oldAddress (engineAddress k 0 1)) := by
    refine secondFrameApart_of_gap k _ (Or.inl ?_) ?_ ?_
    · have H : 1<engineSpan k := (1 : Fin (engineSpan k)).isLt
      change 0*engineSpan k+1<3*engineSpan k+12
      omega
    · intro E
      exact engineAddress_ne_of_engine_ne (r:=0) (r':=2) (by decide) 1 1
        (oldAddress_injective _ E)
    · intro E
      exact engineAddress_ne_of_engine_ne (r:=0) (r':=1) (by decide) 1 0
        (oldAddress_injective _ E)
  exact ⟨i,out,IB,Whole,Wire,Rewound,FinalLoans,SameF,
    fun v => Stay _ (secondOriginalAApart k v),
    fun j J => Stay _ (secondEnginePeerApart k j J),CountOut,
    (fun i I v => Stay _ (secondParkedOriginalLoanApart k i I v)),Stay _ InputApart⟩

/-- Same machine and original numbered tapes, from the genuine C1
first halt to the genuine C2 loader (but not a step of C2). The prefix
blocks are low coefficients first in the actual C1 answer; the Q field
is emitted in the reverse block order from the reached boundary. -/
theorem secondRelay_uniform_retained (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (m : Nat) (blocks : List (List Bool)) (high : List Bool)
    (loans : Fin 8 → List Bool)
    (lengths : ∀ xs ∈ blocks, xs.length=(loans 6).length) (Pos : blocks.flatten≠[])
    (Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate m true))
    (Raw : b (oldAddress (engineAddress k 1 0))=Tape.mk₁ (prepackedField (blocks.flatten++high)))
    (Virgin : ∀ v, b (quotientAddress k v)=prepackedWordTape [] [] v)
    (BlankTmp : ∀ v, b (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v)
    (Count : ∀ v, b (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v)
    (BlankWire : b (oldAddress (engineAddress k 2 1))=Tape.mk₁ [])
    (Loans : fieldLoanHeads (ports2 k) loans b) :
    let packet := bootWire (loans 0 :: blocks.reverse.flatten :: secondSuffix.map loans)
    let scanTicks := blocks.length*(2*(loans 6).length+3)+2
    let appendixTicks :=
      (3*(loans 0).length+3)+(3*(loans 6).length+4)*blocks.reverse.length+
        (2+listedFieldTicks loans secondSuffix)
    ∃ (i : Nat) (out : Fin (tapes k) → Tape Bool),
      i ≤ prepackedFieldTicks (blocks.flatten++high) ∧
      scanLive hk Hk ((((2*m+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1))
        (afterC1 k hk,b) (nextStart₂ k hk,out) ∧
      out (oldAddress (engineAddress k 2 1))=Tape.mk₁ packet ∧
      out (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate packet.length true) ∧
      fieldLoanHeads (ports2 k) loans out ∧
      (∀ v, out (divisorAddress k v)=b (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (dividendAddress k v))=b (oldAddress (dividendAddress k v))) ∧
      (∀ j : Fin (engineSpan k), j≠1 →
        out (oldAddress (engineAddress k 2 j))=b (oldAddress (engineAddress k 2 j))) ∧
      (∀ v, out (oldAddress (highMarksAddress k v))=
        prepackedWordTape (List.replicate blocks.length true) [] v) ∧
      ∀ i : Fin 8, (i=0 ∨ i=4) → ∀ v,
        out (oldAddress (loanAtIndex k i v))=b (oldAddress (loanAtIndex k i v)) := by
  dsimp only
  obtain ⟨i,out,B,Run,Wire,MarkOut,LoansOut,F,A,Peers,CountOut,OldLoans,_⟩ :=
    secondRelay_uniform_withC0Input hk Hk b m blocks high loans lengths Pos Mark Raw Virgin
      BlankTmp Count BlankWire Loans
  exact ⟨i,out,B,Run,Wire,MarkOut,LoansOut,F,A,Peers,CountOut,OldLoans⟩

/-- Same machine and original numbered tapes, from the genuine C1
first halt to the genuine C2 loader (but not a step of C2). The prefix
blocks are low coefficients first in the actual C1 answer; the Q field
is emitted in the reverse block order from the reached boundary. -/
theorem secondRelay_uniform (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (m : Nat) (blocks : List (List Bool)) (high : List Bool)
    (loans : Fin 8 → List Bool)
    (lengths : ∀ xs ∈ blocks, xs.length=(loans 6).length) (Pos : blocks.flatten≠[])
    (Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate m true))
    (Raw : b (oldAddress (engineAddress k 1 0))=Tape.mk₁ (prepackedField (blocks.flatten++high)))
    (Virgin : ∀ v, b (quotientAddress k v)=prepackedWordTape [] [] v)
    (BlankTmp : ∀ v, b (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v)
    (Count : ∀ v, b (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v)
    (BlankWire : b (oldAddress (engineAddress k 2 1))=Tape.mk₁ [])
    (Loans : fieldLoanHeads (ports2 k) loans b) :
    let packet := bootWire (loans 0 :: blocks.reverse.flatten :: secondSuffix.map loans)
    let scanTicks := blocks.length*(2*(loans 6).length+3)+2
    let appendixTicks :=
      (3*(loans 0).length+3)+(3*(loans 6).length+4)*blocks.reverse.length+
        (2+listedFieldTicks loans secondSuffix)
    ∃ (i : Nat) (out : Fin (tapes k) → Tape Bool),
      i ≤ prepackedFieldTicks (blocks.flatten++high) ∧
      scanLive hk Hk ((((2*m+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1))
        (afterC1 k hk,b) (nextStart₂ k hk,out) ∧
      out (oldAddress (engineAddress k 2 1))=Tape.mk₁ packet ∧
      out (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate packet.length true) ∧
      fieldLoanHeads (ports2 k) loans out ∧
      (∀ v, out (divisorAddress k v)=b (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (dividendAddress k v))=b (oldAddress (dividendAddress k v))) ∧
      ∀ j : Fin (engineSpan k), j≠1 →
        out (oldAddress (engineAddress k 2 j))=b (oldAddress (engineAddress k 2 j)) := by
  dsimp only
  obtain ⟨i,out,B,Run,Wire,MarkOut,LoansOut,F,A,Peers,_,_⟩ :=
    secondRelay_uniform_retained hk Hk b m blocks high loans lengths Pos Mark Raw Virgin
      BlankTmp Count BlankWire Loans
  exact ⟨i,out,B,Run,Wire,MarkOut,LoansOut,F,A,Peers⟩

-- Insert inside ColdFirstRelay.ColdSecondRelay, before its closing namespace.
-- Source-only replay support; no change to machine₂ or its row definitions.

private def outer29 (k : Nat) (i : Fin 29) : Fin (tapes k) :=
  ⟨3*engineSpan k+i.val, by
    have H := i.isLt
    change 3*engineSpan k+i.val < (3*engineSpan k+23)+6
    omega⟩

private def c1Answer (k : Nat) : Fin (tapes k) :=
  oldAddress (engineAddress k 1 0)

def addr31 (k : Nat) : Fin 31 → Fin (tapes k) :=
  Fin.cases (c1Answer k) (Fin.cases (input2 k) (outer29 k))

private theorem c1Answer_ne_input2 (k : Nat) : c1Answer k≠input2 k :=
  fun H => engineAddress_ne_of_engine_ne (by decide : (1 : Fin 3)≠2) 0 1
    (oldAddress_injective _ H)

private theorem c1Answer_lt (k : Nat) : (c1Answer k).val<3*engineSpan k := by
  have P := (0 : Fin (engineSpan k)).isLt
  change 1*engineSpan k+0<3*engineSpan k
  omega

private theorem input2_lt (k : Nat) : (input2 k).val<3*engineSpan k := by
  have P : 1 < engineSpan k := by
    change 1 < residentDenseTapeCount k + 2
    omega
  change 2*engineSpan k+1<3*engineSpan k
  omega

private def select31 (k : Nat) (j : Fin (tapes k)) : Option (Fin 31) :=
  if j=c1Answer k then some 0
  else if j=input2 k then some 1
  else if H : 3*engineSpan k≤j.val then
    some ((⟨j.val-3*engineSpan k, by
      have I := j.isLt
      change j.val<(3*engineSpan k+23)+6 at I
      omega⟩ : Fin 29).succ.succ)
  else none

/-- Only one tape from each engine enters the replay: the old literal
answer and the new literal wire. No dormant engine is projected. -/
def support31 (k : Nat) : ResidentTapeLanes 31 (tapes k) where
  address := addr31 k
  select := select31 k
  selected i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
    · simp [addr31,select31]
    · change select31 k (input2 k)=some 1
      rw [select31,ite_eq_right (Ne.symm (c1Answer_ne_input2 k)),ite_eq_left rfl]
    · change select31 k (outer29 k a)=some a.succ.succ
      have H : 3*engineSpan k≤(outer29 k a).val := by
        change 3*engineSpan k≤3*engineSpan k+a.val
        omega
      have U : outer29 k a≠c1Answer k := fun E =>
        (Nat.not_lt_of_ge (E ▸ H)) (c1Answer_lt k)
      have V : outer29 k a≠input2 k := fun E =>
        (Nat.not_lt_of_ge (E ▸ H)) (input2_lt k)
      rw [select31,ite_eq_right U,ite_eq_right V,dite_eq_left H]
      apply congrArg some
      apply Fin.ext
      change 3*engineSpan k+a.val-3*engineSpan k+1+1=a.val+1+1
      omega
  exactSelect j i E := by
    by_cases A : j=c1Answer k
    · rw [select31,ite_eq_left A] at E
      have I := (Option.some.inj E).symm
      subst i
      exact A.symm
    · by_cases B : j=input2 k
      · rw [select31,ite_eq_right A,ite_eq_left B] at E
        have I := (Option.some.inj E).symm
        subst i
        exact B.symm
      · by_cases H : 3*engineSpan k≤j.val
        · rw [select31,ite_eq_right A,ite_eq_right B,dite_eq_left H] at E
          have I := (Option.some.inj E).symm
          subst i
          apply Fin.ext
          change 3*engineSpan k+(j.val-3*engineSpan k)=j.val
          omega
        · simp [select31,A,B,H] at E

private theorem on_old (k : Nat) (a : Fin 23) :
    On (support31 k) (oldAddress (outerAddress k a)) :=
  ⟨(⟨a.val,by have H := a.isLt; omega⟩ : Fin 29).succ.succ,Fin.ext rfl⟩

private theorem on_new (k : Nat) (a : Fin 6) :
    On (support31 k) (tailAddress k a) :=
  ⟨(⟨23+a.val,by have H := a.isLt; omega⟩ : Fin 29).succ.succ,
    Fin.ext (by change 3*engineSpan k+(23+a.val)=(3*engineSpan k+23)+a.val; omega)⟩

private theorem on_input (k : Nat) : On (support31 k) (wire (ports2 k)) := ⟨1,rfl⟩

private theorem on_marker (k : Nat) : On (support31 k) (ports2 k).wmark :=
  on_old k 22

private theorem on_q (k : Nat) (v : Bool) : On (support31 k) ((ports2 k).a v) :=
  on_new k _

private theorem on_tmp₂ (k : Nat) (v : Bool) : On (support31 k) ((ports2 k).tmp v) :=
  on_old k _

private theorem on_count (k : Nat) (v : Bool) : On (support31 k) ((ports2 k).highMarks v) :=
  on_old k _

private theorem on_decoder (k : Nat) (j : Fin 3) :
    On (support31 k) ((ports2 k).decode.address j) := by
  fin_cases j
  · exact ⟨0,rfl⟩
  · exact on_q k false
  · exact on_q k true

private theorem on_appender (k : Nat) (i : Fin 8) (j : Fin 3) :
    On (support31 k) (((ports2 k).append i).address j) := by
  change On (support31 k) ((append2 k i).address j)
  unfold append2
  split
  · fin_cases j <;> first | exact on_input k | exact on_new k _
  · split
    · fin_cases j <;> first | exact on_input k | exact on_new k _
    · fin_cases j <;> first | exact on_input k | exact on_old k _

private theorem on_last₂ (k : Nat) (i : Fin 8) (v : Bool) :
    On (support31 k) (last (ports2 k) i v) :=
  on_appender k i _

private theorem on_wd₂ (k : Nat) (v : Bool) :
    On (support31 k) (wd (ports2 k) v) :=
  on_last₂ k _ v

private theorem rows_byte₂ {k : Nat} {h : Fin (tapes k) → Bool} {a b : Row (tapes k)}
    (R : Rows (support31 k) h a b) (v : Bool) :
    Rows (support31 k) h (byte (ports2 k) a v) (byte (ports2 k) b v) :=
  rows_put (rows_put R (on_input k) _) (on_marker k) _

private theorem rows_seek₂ {k : Nat} {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (d : Dir) :
    Rows (support31 k) h (seekWire (ports2 k) h d) (seekWire (ports2 k) g d) :=
  rows_keep H (rows_keep H (rows_hold H) (on_input k) _) (on_marker k) _

private theorem related_append₂ {k : Nat} {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (i : Fin 8) (digit : Bool) :
    Related (support31 k) h (appendForward (ports2 k) i digit h)
      (appendForward (ports2 k) i digit g) := by
  unfold appendForward
  rw [read_on H (on_marker k)]
  split
  · exact .halt
  · let q : Unit ⊕ PrepackedDrainPhase := .inr (if digit then .digit else .tag)
    let L := residentTapeMachine ((ports2 k).append i) oldForward
    let finish : (Unit ⊕ PrepackedDrainPhase) × Row (tapes k) → Option (Mid × Row (tapes k)) :=
      fun (p,r) =>
        match p with
        | .inr .digit => some (.field i true,put r (ports2 k).wmark (true,some .right))
        | .inr .tag => some (.field i false,put r (ports2 k).wmark (true,some .right))
        | .inr .back => some (.restoreStart i,byte (ports2 k) r (r (wire (ports2 k))).1)
        | _ => none
    change Related (support31 k) h ((L.transition q h).bind finish) ((L.transition q g).bind finish)
    refine related_bind (related_sublayout ((ports2 k).append i) oldForward
      (on_appender k i) H q) finish ?_
    intro p a b W
    cases p with
    | inl _ => exact .halt
    | inr p =>
      cases p with
      | tag => exact .move _ _ _ (rows_put W (on_marker k) _)
      | digit => exact .move _ _ _ (rows_put W (on_marker k) _)
      | back =>
        refine .move (Mid.restoreStart i) _ _ ?_
        rw [row_on W (on_input k)]
        exact rows_byte₂ W _
      | check => exact .halt
      | probe => exact .halt
      | home => exact .halt
      | done => exact .halt

private theorem related_mid₂ {k : Nat} {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (q : Mid) :
    Related (support31 k) h (advanceMid (ports2 k) q h) (advanceMid (ports2 k) q g) := by
  have I := rows_hold H
  have A0 := read_on H (on_q k false)
  have A1 := read_on H (on_q k true)
  have T0 := read_on H (on_tmp₂ k false)
  have T1 := read_on H (on_tmp₂ k true)
  have C0 := read_on H (on_count k false)
  have C1 := read_on H (on_count k true)
  have W0 := read_on H (on_wd₂ k false)
  have M0 := read_on H (on_marker k)
  cases q with
  | seekA =>
    simp only [advanceMid,A0,C0,C1,W0]
    split
    · exact .move _ _ _ (rows_pair H I (on_q k) .right)
    · split
      · exact .move _ _ _ (rows_pair H I (on_q k) .left)
      · exact .halt
  | record =>
    simp only [advanceMid,C0,C1]
    split
    · split
      · exact .move _ _ _ (rows_pair H I (on_count k) .right)
      · exact .halt
    · exact .move _ _ _ I
  | take =>
    simp only [advanceMid,W0,A0,A1,T0]
    split
    · split
      · exact .move _ _ _ (rows_set
          (rows_pair H (rows_pair H I (on_q k) .left) (on_wd₂ k) .right)
          (on_tmp₂ k) true (g ((ports2 k).a true)) .right)
      · exact .halt
    · exact .move _ _ _ I
  | popStart =>
    exact .move _ _ _ (rows_pair H (rows_pair H I (on_wd₂ k) .left) (on_tmp₂ k) .left)
  | popTag =>
    simp only [advanceMid,T0,W0,M0]
    split
    · split
      · exact .move _ _ _ (rows_byte₂ I true)
      · exact .halt
    · split
      · exact .halt
      · exact .move _ _ _ (rows_pair H (rows_pair H I (on_wd₂ k) .right) (on_tmp₂ k) .right)
  | popBit =>
    simp only [advanceMid,M0,T1]
    split
    · exact .halt
    · exact .move _ _ _ (rows_set
        (rows_pair H (rows_byte₂ I (g ((ports2 k).tmp true))) (on_wd₂ k) .left)
        (on_tmp₂ k) false false .left)
  | delimiter =>
    simp only [advanceMid,M0]
    split
    · exact .halt
    · exact .move _ _ _ (rows_byte₂ I false)
  | field i digit => exact related_append₂ H i digit
  | restoreStart i => exact .move _ _ _ (rows_pair H I (on_last₂ k i) .left)
  | restore i =>
    simp only [advanceMid,read_on H (on_last₂ k i false)]
    split
    · exact .move _ _ _ (rows_pair H I (on_last₂ k i) .left)
    · exact .move _ _ _ (rows_pair H I (on_last₂ k i) .right)
  | wireStart => exact .move _ _ _ (rows_seek₂ H .left)
  | wireLeft =>
    simp only [advanceMid,M0]
    split
    · exact .move _ _ _ (rows_seek₂ H .left)
    · exact .move _ _ _ (rows_seek₂ H .right)
  | issue => exact .halt

private theorem related_relay₂ {k : Nat} {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (q : Mid) :
    Related (support31 k) h (relay2 (ports2 k) q h) (relay2 (ports2 k) q g) := by
  cases q with
  | seekA => simpa only [relay2] using related_mid₂ H .seekA
  | record => simpa only [relay2] using related_mid₂ H .record
  | take => simpa only [relay2] using related_mid₂ H .take
  | popStart => simpa only [relay2] using related_mid₂ H .popStart
  | popTag => simpa only [relay2] using related_mid₂ H .popTag
  | popBit => simpa only [relay2] using related_mid₂ H .popBit
  | delimiter =>
    simp only [relay2,read_on H (on_marker k)]
    split
    · exact .halt
    · exact .move _ _ _ (rows_byte₂ (rows_hold H) false)
  | field i b => simpa only [relay2] using related_mid₂ H (.field i b)
  | restoreStart i => simpa only [relay2] using related_mid₂ H (.restoreStart i)
  | restore i =>
    by_cases J : i=loanIndex .polynomialPreinversePrefix
    · simp only [relay2,ite_eq_left J,read_on H (on_last₂ k i false)]
      split
      · exact .move _ _ _ (rows_pair H (rows_hold H) (on_last₂ k i) .left)
      · exact .move _ _ _ (rows_pair H (rows_hold H) (on_last₂ k i) .right)
    · simpa only [relay2,ite_eq_right J] using related_mid₂ H (.restore i)
  | wireStart => simpa only [relay2] using related_mid₂ H .wireStart
  | wireLeft => simpa only [relay2] using related_mid₂ H .wireLeft
  | issue => simpa only [relay2] using related_mid₂ H .issue

private theorem related_scan₂ {k : Nat} {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (q : Scan) :
    Related (support31 k) h (scanRow (ports2 k) q h) (scanRow (ports2 k) q g) := by
  have I := rows_hold H
  have M0 := read_on H (on_marker k)
  have C0 := read_on H (on_count k false)
  have C1 := read_on H (on_count k true)
  have A0 := read_on H (on_q k false)
  have W0 := read_on H (on_wd₂ k false)
  cases q with
  | seekMark =>
    simp only [scanRow,M0]
    split
    · exact .move _ _ _ (rows_keep H I (on_marker k) .right)
    · exact .move _ _ _ (rows_keep H I (on_marker k) .left)
  | clearMark =>
    simp only [scanRow,M0]
    split
    · exact .move _ _ _ (rows_put I (on_marker k) (false,some .left))
    · exact .move _ _ _ (rows_keep H I (on_marker k) .right)
  | decodeGate => exact .halt
  | countStart => exact .move _ _ _ (rows_pair H I (on_count k) .left)
  | block =>
    simp only [scanRow,C0,C1]
    split
    · split
      · exact .move _ _ _ (rows_pair H I (on_count k) .left)
      · exact .halt
    · exact .move _ _ _ (rows_pair H (rows_pair H I (on_count k) .right) (on_q k) .left)
  | digits =>
    simp only [scanRow,W0,A0]
    split
    · split
      · exact .move _ _ _ (rows_pair H (rows_pair H I (on_wd₂ k) .right) (on_q k) .right)
      · exact .halt
    · exact .move _ _ _ (rows_pair H I (on_wd₂ k) .left)
  | widthBack =>
    simp only [scanRow,W0]
    split
    · exact .move _ _ _ (rows_pair H I (on_wd₂ k) .left)
    · exact .move _ _ _ (rows_pair H I (on_wd₂ k) .right)
  | relay q => exact related_map (related_relay₂ H q) Scan.relay

def withinSecond {hk : 0<k} : Phase₂ k hk → Bool
  | .inl (.inr (.inr (.inr .done))) => true
  | .inr (.inl _) => true
  | _ => false

/-- The selected control window ends just before the real C2 loader.
All of its live rows are unchanged rows of machine₂. -/
def relayWindow (hk : 0<k) (Hk : 1<k) : FixedBitMultitape (Phase₂ k hk) (tapes k) :=
  let M := machine₂ hk Hk
  { M with transition := fun q h => if withinSecond q then M.transition q h else none }

private theorem related_window {hk : 0<k} (Hk : 1<k) {h g : Fin (tapes k) → Bool}
    (H : Heads (support31 k) h g) (q : Phase₂ k hk) :
    Related (support31 k) h ((relayWindow hk Hk).transition q h)
      ((relayWindow hk Hk).transition q g) := by
  rcases q with p | (p | p)
  · rcases p with p | (p | (p | p))
    · exact .halt
    · exact .halt
    · exact .halt
    · cases p <;> first | exact .halt | exact .move _ _ _ (rows_hold H)
  · cases p with
    | inl r =>
      simp only [relayWindow,withinSecond,ite_true,machine₂]
      let L := residentTapeMachine (ports2 k).decode oneField
      have W := related_sublayout (ports2 k).decode oneField (on_decoder k) H r
      generalize Ea : L.transition r h=a at W ⊢
      generalize Eb : L.transition r g=b at W ⊢
      cases W with
      | halt =>
        rcases r with r | ⟨⟩
        · exact .halt
        · exact .move _ _ _ (rows_hold H)
      | move p a b W => exact .move _ _ _ W
    | inr r =>
      cases r <;> simp only [relayWindow,withinSecond,ite_true,machine₂]
      all_goals
        first
        | exact .move _ _ _ (rows_hold H)
        | exact related_map (related_scan₂ H _) (scan₂ (hk:=hk))
        | rename_i q
          cases q <;> first
            | exact .move _ _ _ (rows_hold H)
            | exact related_map (related_scan₂ H _) (scan₂ (hk:=hk))
  · exact .halt

/-- Replay exactly the original transition on only the static support.
The only C2 physical address here is the original input wire. -/
def relay31 (hk : 0<k) (Hk : 1<k) : FixedBitMultitape (Phase₂ k hk) 31 where
  controlFinite := (relayWindow hk Hk).controlFinite
  transition q h :=
    ((relayWindow hk Hk).transition q
      (fun j => ((support31 k).select j).elim false h)).map
        fun (p,r) => (p,fun i => r ((support31 k).address i))

theorem relay31_factor (hk : 0<k) (Hk : 1<k) (q : Phase₂ k hk) (h : Fin (tapes k) → Bool) :
    (relayWindow hk Hk).transition q h=
      (residentTapeMachine (support31 k) (relay31 hk Hk)).transition q h := by
  have H : Heads (support31 k) h (fun j =>
      ((support31 k).select j).elim false (fun i => h ((support31 k).address i))) := by
    intro i
    change h ((support31 k).address i) = ((support31 k).select ((support31 k).address i)).elim false (fun j => h ((support31 k).address j))
    rw [(support31 k).selected]
    rfl
  simp only [residentTapeMachine,relay31]
  exact restore_rows (S:=support31 k) (related_window Hk H q)

theorem relay31_run (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) (n : Nat) :
    let S := support31 k
    let out := (relayWindow hk Hk).run n s
    residentTapeView S out=(relay31 hk Hk).run n (residentTapeView S s) ∧
    ∀ j, S.select j=none → out.2 j=s.2 j := by
  let W := relayWindow hk Hk
  let R := residentTapeMachine (support31 k) (relay31 hk Hk)
  have stepEq (z : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) : W.step z=R.step z := by
    change (relayWindow hk Hk).step z = (residentTapeMachine (support31 k) (relay31 hk Hk)).step z
    unfold FixedBitMultitape.step
    rw [relay31_factor]
  have runEq (i : Nat) (z : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) :
      W.run i z=R.run i z := by
    induction i generalizing z with
    | zero => rfl
    | succ i IH =>
      rw [FixedBitMultitape.run,FixedBitMultitape.run]
      rw [show W.advance z=R.advance z from by unfold FixedBitMultitape.advance; rw [stepEq]]
      exact IH _
  change residentTapeView (support31 k) (W.run n s) =
    (relay31 hk Hk).run n (residentTapeView (support31 k) s) ∧
    ∀ j, (support31 k).select j=none → (W.run n s).2 j=s.2 j
  rw [runEq n s]
  exact residentTapeRun (support31 k) (relay31 hk Hk) s n

theorem relay31_halt (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)) :
    (relayWindow hk Hk).step s=none ↔
      (relay31 hk Hk).step (residentTapeView (support31 k) s)=none := by
  simp only [FixedBitMultitape.step,relay31_factor,residentTapeMachine,residentTapeView]
  cases (relay31 hk Hk).transition s.1 (fun i => (s.2 ((support31 k).address i)).head) <;> simp

theorem window_live {hk : 0<k} (Hk : 1<k)
    {s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes k)}
    (E : (relayWindow hk Hk).step s=some t) : (machine₂ hk Hk).step s=some t := by
  unfold FixedBitMultitape.step at E
  change ((if withinSecond s.1 then (machine₂ hk Hk).transition s.1
    (fun i => (s.2 i).head) else none).map _)=some t at E
  by_cases H : withinSecond s.1=true
  · rw [ite_eq_left H] at E
    exact E
  · rw [ite_eq_right H] at E
    cases E


/-- Away from its one serialized input tape, engine 2 was not visited
by the second relay. -/
theorem c2WindowOutside (k : Nat) (i : Fin (engineSpan k)) (I : i≠1) :
    (support31 k).select (oldAddress (engineAddress k 2 i))=none := by
  change select31 k (oldAddress (engineAddress k 2 i))=none
  have A : oldAddress (engineAddress k 2 i)≠c1Answer k := by
    intro E
    exact engineAddress_ne_of_engine_ne (by decide : (2 : Fin 3)≠1) i 0
      (oldAddress_injective _ E)
  have B : oldAddress (engineAddress k 2 i)≠input2 k := by
    intro E
    have H := congrArg Fin.val E
    apply I
    apply Fin.ext
    change 2*engineSpan k+i.val=2*engineSpan k+1 at H
    exact Nat.add_left_cancel H
  have D : ¬3*engineSpan k≤(oldAddress (engineAddress k 2 i)).val := by
    have L := i.isLt
    change ¬3*engineSpan k≤2*engineSpan k+i.val
    omega
  rw [select31,ite_eq_right A,ite_eq_right B,dite_eq_right D]

end ColdSecondRelay

namespace F7Fixture
open Polynomial

private theorem kpos : 0 < (2 : Nat) := by decide
private theorem kgt : 1 < (2 : Nat) := by decide
private def seed : List Bool := canonicalBits 7 18
private def div : List Bool := canonicalBits 4 7
private noncomputable def x : (ZMod 7)[X] := monomial 0 2 + monomial 1 1 + monomial 2 1
private noncomputable def y : (ZMod 7)[X] := monomial 0 5 + monomial 1 5 + monomial 2 3
private def rawA : List Bool := packFixedBlocks 3 [3,1,2,1,3]
private def high : List Bool := packFixedBlocks 3 [3,1]
private def b : List Bool := packFixedBlocks 3 [1,4]
private noncomputable def payload0 : Fin 9 → List Bool :=
  denseFieldPayload (residentDenseCoefficients 3 2 x).flatten
    (residentDenseCoefficients 3 2 y).flatten seed div
    (List.replicate 7 false) (List.replicate 5 true)
    (List.replicate 3 false) (List.replicate 3 false) (List.replicate 4 false)
private def restFields : Fin 8 → List Bool :=
  ![b,seed,div,List.replicate 7 false,List.replicate 3 true,
    List.replicate 3 false,List.replicate 3 false,List.replicate 4 false]
private def payload1 : Fin 9 → List Bool := Fin.cases high restFields
private def oldStart (p : Fin 9 → List Bool) :
    FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2) :=
  prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn p)))
private def C := residentDenseSource 2 kpos kgt
private def M := machine kpos kgt
private abbrev J := FixedBitMultitape.Config (Phase 2 kpos) (tapeCount 2)

private theorem dx : x.natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0 ≠ i := by omega
  have E1 : 1 ≠ i := by omega
  have E2 : 2 ≠ i := by omega
  simp only [x,coeff_add,coeff_monomial,Finsupp.single_apply,ite_eq_right (Ne.symm E0),ite_eq_right (Ne.symm E1),ite_eq_right (Ne.symm E2),add_zero]

private theorem dy : y.natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0 ≠ i := by omega
  have E1 : 1 ≠ i := by omega
  have E2 : 2 ≠ i := by omega
  simp only [y,coeff_add,coeff_monomial,Finsupp.single_apply,ite_eq_right (Ne.symm E0),ite_eq_right (Ne.symm E1),ite_eq_right (Ne.symm E2),add_zero]

private theorem literalProductBits :
    packFixedBlocks 3 ((denseCoeffs (x*y) 5).map ZMod.val) = rawA := by
  -- Small coefficient computation; no tape evaluation and no native axiom.
  change packFixedBlocks 3 ([(x*y).coeff 0,(x*y).coeff 1,(x*y).coeff 2,
    (x*y).coeff 3,(x*y).coeff 4].map ZMod.val)=rawA
  simp only [x,y,add_mul,mul_add,monomial_mul_monomial,coeff_add,coeff_monomial,Finsupp.single_apply]
  decide

/-- Derive the actual prior nine-field producer and first halt. This is
    the existing arithmetic/loader/drain argument, not an installed answer. -/
private theorem cold0 :
    ∃ fuel t out, t≤fuel ∧
      C.runToHalt fuel (oldStart payload0) = some (t,out) ∧
      out.2 0 = Tape.mk₁ (prepackedField rawA) := by
  obtain ⟨s,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt (p:=7) kpos kgt x y 3 4 3 2 2 seed div
      (by decide) (by decide) dx dy (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa [seed] using (canonicalReciprocalCertificate (p:=7) (by decide) 7).2)
  obtain ⟨fuel,t,out,T,_,R,W⟩ := mountedResidentDenseSourceAt 2 _ _ _
    kpos kgt s old word Run Proj On V Observe
  exact ⟨fuel,t,out,T,by simpa [C,oldStart,payload0] using R,literalProductBits ▸ W⟩

private theorem cold0TagExact (s : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2))
    (H : C.step s = none) : s.1 = .inr .done := by
  rcases s with ⟨q,tapes⟩
  rcases q with before|after
  · -- Every old step or old halt issues an existing outer transition.
    unfold C residentDenseSource FixedBitMultitape.step at H
    simp only [prepackedOutputMultitape] at H
    split at H <;> contradiction
  · cases after <;> first | rfl |
      simp [C,residentDenseSource,FixedBitMultitape.step,prepackedOutputMultitape] at H

/-- Concrete test setup on the precise outer tape numbers. These are
    admitted local test inputs, not evidence that the public route
    has already allocated their counterparts. -/
private def ownerSetup (i : Fin 23) : Tape Bool :=
  if R : i.val < 16 then
    prepackedWordTape [] (restFields ⟨i.val/2, by omega⟩) (decide (i.val%2=1))
  else if i.val=20 then prepackedWordTape [] [true,true] false
  else if i.val=21 then prepackedWordTape [] [true,true] true
  else Tape.mk₁ []

/-- Insert the *actual* evolving old configuration in its assigned range;
    discharge every other tape by fixture startup ownership. The same
    mapping applies at the original boot and at the observed first halt. -/
private def lift0 (s : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2)) : J :=
  (.inl s.1,fun j =>
    match engineSelect 2 0 j with
    | some i => s.2 i
    | none =>
      if H : 3*engineSpan 2 ≤ j.val then
        ownerSetup ⟨j.val-3*engineSpan 2,by have B : j.val<3*engineSpan 2+23 := j.isLt; omega⟩
      else Tape.mk₁ [])

private def isC1Start (q : Phase 2 kpos) : Bool :=
  match q with
  | .inr (.inr (.inl (.inl (i,.tag)))) => decide (i = 0)
  | _ => false

-- Append inside F7Fixture, after lift0 and isC1Start.
-- Requires the same-module Fin25 frame and the old actual C0 receipt.
-- Source-only; not compiled. No native evaluator, no Tape equality oracle.

private abbrev Rep := List Bool × List Bool -- nearest first; right includes current head

/-- Only suppress a new final blank. Thus all list operations stay
    transparent and no general quotient representative extraction occurs. -/
private def pushCell (b : Bool) (xs : List Bool) : List Bool :=
  if b=false ∧ xs=[] then [] else b::xs

private theorem pushCell_mk (b : Bool) (xs : List Bool) :
    ListBlank.mk (pushCell b xs)=(ListBlank.mk xs).cons b := by
  rw [ListBlank.cons_mk]
  by_cases H : b=false ∧ xs=[]
  · rcases H with ⟨rfl,rfl⟩
    change ListBlank.mk ([] : List Bool)=ListBlank.mk [false]
    exact Quotient.sound (show BlankRel ([] : List Bool) [false] from .inl ⟨1,rfl⟩)
  · rw [pushCell,ite_eq_right H]

private def cleanCells : List Bool → List Bool
  | [] => []
  | b::r => pushCell b (cleanCells r)

private theorem cleanCells_mk (l : List Bool) :
    ListBlank.mk (cleanCells l)=ListBlank.mk l := by
  induction l with
  | nil => rfl
  | cons b r ih => simp only [cleanCells,pushCell_mk,ih,ListBlank.cons_mk]

private def repOf (l r : List Bool) : Rep := (cleanCells l,cleanCells r)
private def repTape (x : Rep) : Tape Bool := Tape.mk₂ x.1 x.2
private def repHead (x : Rep) : Bool := x.2.headI

private theorem repOf_tape (l r : List Bool) : repTape (repOf l r)=Tape.mk₂ l r := by
  simp only [repTape,repOf,Tape.mk₂,cleanCells_mk]
private theorem repHead_eq (x : Rep) : (repTape x).head=repHead x := by
  simp only [repTape,Tape.mk₂,Tape.mk'_head,ListBlank.head_mk,repHead]

private def repWord (l r : List Bool) (v : Bool) : Rep :=
  repOf (l.map (fun x => wordBitCode x v)) (r.map (fun x => wordBitCode x v))
private theorem repWord_tape (l r : List Bool) (v : Bool) :
    repTape (repWord l r v)=prepackedWordTape l r v :=
  repOf_tape _ _

private def repAct (x : Rep) (a : Bool × Option Dir) : Rep :=
  let (l,r) := x
  let (b,d) := a
  match d with
  | none => (l,pushCell b r.tail)
  | some .right => (pushCell b l,r.tail)
  | some .left => (l.tail,pushCell l.headI (pushCell b r.tail))

/-- This is the kernel proof for each tape action. In particular crossing
    a blank uses ListBlank's head/tail equations, not a sampled word. -/
private theorem repAct_denote (x : Rep) (a : Bool × Option Dir) :
    repTape (repAct x a)=
      match a.2 with
      | none => (repTape x).write a.1
      | some d => ((repTape x).write a.1).move d := by
  rcases x with ⟨l,r⟩
  rcases a with ⟨b,d⟩
  cases d with
  | none =>
    simp only [repAct,repTape,Tape.mk₂,pushCell_mk,Tape.write_mk',ListBlank.tail_mk]
  | some d =>
    cases d with
    | left =>
      simp only [repAct,repTape,Tape.mk₂,pushCell_mk,Tape.write_mk',Tape.move_left_mk',
        ListBlank.head_mk,ListBlank.tail_mk]
    | right =>
      simp only [repAct,repTape,Tape.mk₂,pushCell_mk,Tape.write_mk',Tape.move_right_mk',
        ListBlank.tail_mk,ListBlank.head_cons,ListBlank.tail_cons]

private abbrev RCfg (Q : Type) (n : Nat) := Q × Vector Rep n
private def repCfg {Q : Type} {n : Nat} (s : RCfg Q n) : FixedBitMultitape.Config Q n :=
  (s.1,fun i => repTape (s.2.get i))

private def repStep {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (s : RCfg Q n) :
    Option (RCfg Q n) :=
  (M.transition s.1 (fun i => repHead (s.2.get i))).map fun (q,row) =>
    (q,Vector.ofFn fun i => repAct (s.2.get i) (row i))

private theorem repGetOfFn {n : Nat} (f : Fin n → Rep) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by
  simp only [Vector.get,Vector.ofFn,Array.getElem_ofFn]
  exact congrArg f (Fin.ext rfl)

private theorem repStep_denote {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (s : RCfg Q n) :
    M.step (repCfg s)=(repStep M s).map repCfg := by
  simp only [FixedBitMultitape.step,repStep,repCfg,repHead_eq]
  cases E : M.transition s.1 (fun i => repHead (s.2.get i)) with
  | none => rfl
  | some row =>
    rcases row with ⟨q,r⟩
    apply congrArg some
    refine Prod.ext rfl (funext fun i => ?_)
    change (match (r i).2 with
      | none => (repTape (s.2.get i)).write (r i).1
      | some d => ((repTape (s.2.get i)).write (r i).1).move d) =
      repTape ((Vector.ofFn fun j => repAct (s.2.get j) (r j)).get i)
    rw [repGetOfFn]
    exact (repAct_denote (s.2.get i) (r i)).symm

/-- The termination test is the actual projected machine's transition,
    not a synthetic successful label. Each row moves a materialized vector. -/
private def repRunToHalt {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Nat → RCfg Q n → Option (Nat × RCfg Q n)
  | 0,s => match repStep M s with | none => some (0,s) | some _ => none
  | m+1,s =>
    match repStep M s with
    | none => some (0,s)
    | some t => (repRunToHalt M m t).map fun (i,c) => (i+1,c)

private theorem repRunToHalt_denote {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (fuel : Nat) (s : RCfg Q n) :
    M.runToHalt fuel (repCfg s) =
      (repRunToHalt M fuel s).map (fun (t,z) => (t,repCfg z)) := by
  induction fuel generalizing s with
  | zero =>
    rw [FixedBitMultitape.runToHalt,repStep_denote,repRunToHalt]
    cases repStep M s <;> rfl
  | succ m ih =>
    rw [FixedBitMultitape.runToHalt,repStep_denote,repRunToHalt]
    cases repStep M s with
    | none => rfl
    | some t =>
      change (M.runToHalt m (repCfg t)).map (fun (i,c) => (i+1,c)) =
        ((repRunToHalt M m t).map (fun (i,c) => (i+1,c))).map (fun (i,c) => (i,repCfg c))
      rw [ih]
      cases repRunToHalt M m t <;> rfl

private def ownedRep (i : Fin 23) : Rep :=
  if R : i.val<16 then
    repWord [] (restFields ⟨i.val/2, by omega⟩) (decide (i.val%2=1))
  else if i.val=20 then repWord [] [true,true] false
  else if i.val=21 then repWord [] [true,true] true
  else repOf [] []

private theorem ownedRep_tape (i : Fin 23) : repTape (ownedRep i)=ownerSetup i := by
  by_cases R : i.val<16
  · simp only [ownedRep,ownerSetup,dite_eq_left R,repWord_tape]
  · by_cases A : i.val=20
    · simp only [ownedRep,ownerSetup,dite_eq_right R,ite_eq_left A,repWord_tape]
    · by_cases B : i.val=21
      · simp only [ownedRep,ownerSetup,dite_eq_right R,ite_eq_right A,ite_eq_left B,repWord_tape]
      · simp only [ownedRep,ownerSetup,dite_eq_right R,ite_eq_right A,ite_eq_right B,repOf_tape]
        rfl

private def issuedWire : List Bool := bootWire (List.ofFn payload1)

-- This representative must be reached by projecting the observed old
-- C0.done. It is not a new actual .done constructor on the large board.
private def repStartLanes : Fin 25 → Rep :=
  Fin.cases (repOf [] (prepackedField rawA)) (Fin.cases (repOf [] []) ownedRep)

private def repStart : RCfg (Phase 2 kpos) 25 :=
  (.inl (.inr .done),Vector.ofFn repStartLanes)

private theorem repStart_read (i : Fin 25) :
    (repCfg repStart).2 i=repTape (repStartLanes i) :=
  congrArg repTape (repGetOfFn repStartLanes i)

private def retainedRep (i : Fin 23) : Rep :=
  if i.val=16 then repWord (rawA.take 8).reverse (rawA.drop 8) false
  else if i.val=17 then repWord (rawA.take 8).reverse (rawA.drop 8) true
  else if i.val=20 then repWord [true,true] [] false
  else if i.val=21 then repWord [true,true] [] true
  else if i.val=22 then repOf [] (List.replicate 95 true)
  else ownedRep i

private def repStopLanes : Fin 25 → Rep :=
  Fin.cases (repOf (prepackedField rawA).reverse []) (Fin.cases (repOf [] issuedWire) retainedRep)

private def repStop : Vector Rep 25 := Vector.ofFn repStopLanes

private theorem repStop_read (i : Fin 25) :
    (repCfg (nextStart 2 kpos,repStop)).2 i=repTape (repStopLanes i) :=
  congrArg repTape (repGetOfFn repStopLanes i)

private def replaySummary : Option (Nat × Vector Rep 25) :=
  (repRunToHalt (relay25 kpos kgt) 336 repStart).bind fun (t,s) =>
    if isC1Start s.1 then some (t,s.2) else none

/-- Require exactly this many successful original projected rows. This
    tail loop never unwinds a tower of Option.map additions. -/
private def repPrefix {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Nat → RCfg Q n → Option (RCfg Q n)
  | 0,s => some s
  | i+1,s =>
    match repStep M s with
    | none => none
    | some t => repPrefix M i t

private theorem repPrefix_first {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (i extra : Nat) (s z : RCfg Q n)
    (R : repPrefix M i s=some z) (H : repStep M z=none) :
    repRunToHalt M (i+extra) s=some (i,z) := by
  induction i generalizing s with
  | zero =>
    have E : s=z := Option.some.inj R
    subst s
    cases extra <;> simp only [repRunToHalt,H]
  | succ i ih =>
    cases E : repStep M s with
    | none =>
      rw [repPrefix,E] at R
      cases R
    | some y =>
      rw [repPrefix,E] at R
      simp only [Nat.succ_add,repRunToHalt,E,ih y R,Option.map_some]

private def replayAccept : Bool :=
  match repPrefix (relay25 kpos kgt) 328 repStart with
  | none => false
  | some z => (isC1Start z.1 && (repStep (relay25 kpos kgt) z).isNone) &&
      (z.2.toList == repStop.toList)

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
set_option maxHeartbeats 1500000 in
/-- Proof-producing call-by-value reduction of an ordinary Bool.
    Only closed finite representatives are reduced, never a Tape quotient
    equality or a compiled/native result. -/
private theorem replayAccept_true : replayAccept=true := by
  cbv

/-- Exact whole representatives, the genuine C1 tag, and the first halt. -/
private theorem replaySummary_exact : replaySummary=some (328,repStop) := by
  have H := replayAccept_true
  unfold replayAccept at H
  generalize E : repPrefix (relay25 kpos kgt) 328 repStart = result at H
  cases result with
  | none => cases H
  | some z =>
    obtain ⟨TG,B⟩ := Bool.and_eq_true_iff.mp H
    obtain ⟨Tag,StopB⟩ := Bool.and_eq_true_iff.mp TG
    have Stop : repStep (relay25 kpos kgt) z=none := Option.isNone_iff_eq_none.mp StopB
    have Same : z.2=repStop := Vector.toList_inj.mp (beq_iff_eq.mp B)
    have R : repRunToHalt (relay25 kpos kgt) 336 repStart=some (328,z) :=
      repPrefix_first (relay25 kpos kgt) 328 8 repStart z E Stop
    unfold replaySummary
    rw [R]
    change (if isC1Start z.1 then some (328,z.2) else none)=some (328,repStop)
    rw [ite_eq_left Tag,Same]

private theorem c1Tag_of_check (q : Phase 2 kpos) (H : isC1Start q=true) :
    q=nextStart 2 kpos := by
  rcases q with cold | (front | cold)
  · cases H
  · cases H
  · rcases cold with load | drain
    · rcases load with (⟨i,p⟩ | compute)
      · cases p with
        | tag =>
          have I : i=0 := of_decide_eq_true H
          subst i
          rfl
        | digit => cases H
        | back _ => cases H
      · cases H
    · cases H

private theorem small_first_exact :
    (relay25 kpos kgt).runToHalt 336 (repCfg repStart) =
      some (328,repCfg (nextStart 2 kpos,repStop)) := by
  have Check := replaySummary_exact
  unfold replaySummary at Check
  obtain ⟨r,R,V⟩ := Option.bind_eq_some_iff.mp Check
  rcases r with ⟨t,⟨q,b⟩⟩
  change (if isC1Start q then some (t,b) else none)=some (328,repStop) at V
  by_cases H : isC1Start q=true
  · rw [ite_eq_left H] at V
    have L := Option.some.inj V
    have T : t=328 := congrArg Prod.fst L
    have B : b=repStop := congrArg Prod.snd L
    have Q := c1Tag_of_check q H
    subst t
    subst b
    subst q
    rw [repRunToHalt_denote,R]
    rfl
  · rw [ite_eq_right H] at V
    cases V

private theorem outside_c0 {k : Nat} (j : Fin (tapeCount k))
    (A : ∀ i, engineAddress k 0 i≠j) : engineSelect k 0 j=none := by
  cases E : engineSelect k 0 j with
  | none => rfl
  | some i =>
    have W : engineAddress k 0 i=j := (engine k 0).exactSelect j i E
    exact (A i W).elim

private theorem lift0_c1_blank
    (out : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2)) (i : Fin (engineSpan 2)) :
    (lift0 out).2 (engineAddress 2 1 i)=Tape.mk₁ [] := by
  have E := outside_c0 (k:=2) (engineAddress 2 1 i) (fun j => engineAddress_ne_of_engine_ne (by decide) j i)
  have K : ¬3*engineSpan 2≤(engineAddress 2 1 i).val := by
    have I := i.isLt
    change ¬3*engineSpan 2≤1*engineSpan 2+i.val
    omega
  simp only [lift0,E,dite_eq_right K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- From the authenticated word of the true C0 halt, recover exactly
    the 25 selected tape representatives. Nothing is mounted on the old
    active work board or supplied as a substitute C0 computation. -/
private theorem start_projection
    (out : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2))
    (Tag : out.1=.inr .done) (Word : out.2 0=Tape.mk₁ (prepackedField rawA)) :
    residentTapeView (relaySupport 2) (lift0 out)=repCfg repStart := by
  refine Prod.ext (congrArg Sum.inl Tag) (funext fun i => ?_)
  rw [repStart_read]
  change (lift0 out).2 (relayAddr 2 i)=repTape (repStartLanes i)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · change (lift0 out).2 (engineAddress 2 0 0)=repTape (repOf [] (prepackedField rawA))
    have L : engineSelect 2 0 (engineAddress 2 0 0)=some 0 := (engine 2 0).selected 0
    simp only [lift0,L]
    exact Word.trans (repOf_tape [] (prepackedField rawA)).symm
  · exact (lift0_c1_blank out 1).trans (repOf_tape [] []).symm
  · change (lift0 out).2 (outerAddress 2 a)=repTape (ownedRep a)
    have E := outside_c0 (k:=2) (outerAddress 2 a) (fun j => engineAddress_ne_outer 2 0 j a)
    have H : 3*engineSpan 2≤(outerAddress 2 a).val := by
      change 3*engineSpan 2≤3*engineSpan 2+a.val
      omega
    rw [ownedRep_tape]
    simp only [lift0,E,dite_eq_left H]
    congr 1
    apply Fin.ext
    change 3*engineSpan 2+a.val-3*engineSpan 2=a.val
    omega

private theorem expected_word :
    (repCfg (nextStart 2 kpos,repStop)).2 (1 : Fin 25)=Tape.mk₁ issuedWire := by
  rw [repStop_read]
  change repTape (repOf [] issuedWire)=Tape.mk₁ issuedWire
  exact repOf_tape [] issuedWire

private theorem wireProjection (s : J) :
    (residentTapeView (relaySupport 2) s).2 (1 : Fin 25)=s.2 (engineAddress 2 1 1) := rfl

private theorem oldStart_other {payload : Fin 9 → List Bool} (i : Fin (engineSpan 2)) (H : i≠1) :
    (oldStart payload).2 i=Tape.mk₁ [] := by
  revert H
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
  · intro _
    rfl
  · intro H
    exact False.elim (H rfl)
  · intro _
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Genuine original paid C0 halt, followed by the exact projected
    328-step relay and every complete C1 tape at the literal next inlet.
    The separate C0-global and cut-to-M lift are not silently included. -/
private theorem actual_C1_certificate :
    ∃ fuel t out,
      C.runToHalt fuel (oldStart payload0)=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField rawA) ∧
      let z := (relayCut kpos kgt).run 328 (lift0 out)
      residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop) ∧
      (∀ i, z.2 (engineAddress 2 1 i)=(oldStart payload1).2 i) ∧
      (∀ i, z.2 (engineAddress 2 2 i)=(lift0 out).2 (engineAddress 2 2 i)) := by
  obtain ⟨fuel,t,out,_,R,W⟩ := cold0
  have Stop := (FixedBitMultitape.runToHalt_spec C (oldStart payload0) fuel t out R).2.1
  have P := start_projection out (cold0TagExact out Stop) W
  let z := (relayCut kpos kgt).run 328 (lift0 out)
  have Z : residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop) := by
    calc
      _ = (relay25 kpos kgt).run 328 (residentTapeView (relaySupport 2) (lift0 out)) :=
        (relay_cut_run kpos kgt (lift0 out) 328).1
      _ = (relay25 kpos kgt).run 328 (repCfg repStart) := by rw [P]
      _ = _ := (FixedBitMultitape.runToHalt_spec (relay25 kpos kgt) (repCfg repStart)
        336 328 (repCfg (nextStart 2 kpos,repStop)) small_first_exact).1
  have Frame := relay_engine_frames kpos kgt (lift0 out) 328
  refine ⟨fuel,t,out,R,W,Z,?_,Frame.2.1⟩
  intro i
  by_cases H : i=1
  · subst i
    have K := congrFun (congrArg Prod.snd Z) (1 : Fin 25)
    rw [wireProjection] at K
    exact K.trans expected_word
  · exact (Frame.1 i H).trans ((lift0_c1_blank out i).trans (oldStart_other i H).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem lift0_at
    (s : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2)) (i : Fin (engineSpan 2)) :
    (lift0 s).2 ((engine 2 0).address i)=s.2 i := by
  have E : engineSelect 2 0 ((engine 2 0).address i)=some i := (engine 2 0).selected i
  simp only [lift0,E]

private theorem lift0_park
    (s t : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2))
    (j : Fin (tapeCount 2)) (H : engineSelect 2 0 j=none) :
    (lift0 s).2 j=(lift0 t).2 j := by
  simp only [lift0,H]

private def onTape (a : Bool × Option Dir) (t : Tape Bool) : Tape Bool :=
  let w := t.write a.1
  match a.2 with | none => w | some d => w.move d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Literal continuation of one genuine C0 row. This is the original
    left branch of build and its original numbered engine selector. -/
private theorem lift0_step
    {s t : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2)}
    (Hit : C.step s=some t) : M.step (lift0 s)=some (lift0 t) := by
  let L := engine 2 0
  let h : Fin (engineSpan 2) → Bool := fun i => (s.2 i).head
  let g : Fin (tapeCount 2) → Bool := fun j => ((lift0 s).2 j).head
  have Hg : (fun i => g (L.address i))=h :=
    funext fun i => congrArg Tape.head (lift0_at s i)
  cases E : C.transition s.1 h with
  | none =>
    unfold FixedBitMultitape.step at Hit
    change (C.transition s.1 h).map _=some t at Hit
    rw [E] at Hit
    cases Hit
  | some p =>
    rcases p with ⟨q,r⟩
    have D : C.step s=some (q,fun i => onTape (r i) (s.2 i)) := by
      unfold FixedBitMultitape.step
      change (C.transition s.1 h).map _=_
      rw [E]
      rfl
    have T := Option.some.inj (Hit.symm.trans D)
    subst t
    let row : Row (tapeCount 2) := fun j =>
      match L.select j with
      | some i => r i
      | none => (g j,none)
    have R : (residentTapeMachine L C).transition s.1 g=some (q,row) := by
      change (C.transition s.1 (fun i => g (L.address i))).map _=_
      rw [Hg,E]
      simp only [Option.map_some, row]
      apply congrArg some
      refine Prod.ext rfl (funext fun j => ?_)
      cases F : L.select j <;> simp only [F]
    have P : M.transition (.inl s.1) g=some (.inl q,row) := by
      have R' : (residentTapeMachine (fixedPorts 2).C0
          (residentDenseSource 2 kpos kgt)).transition s.1 g=some (q,row) := R
      simp only [M,machine,build,R']
    unfold FixedBitMultitape.step
    change (M.transition (.inl s.1) g).map _=_
    rw [P]
    apply congrArg some
    refine Prod.ext rfl (funext fun j => ?_)
    change onTape (row j) ((lift0 s).2 j)=
      (lift0 (q,fun i => onTape (r i) (s.2 i))).2 j
    cases F : L.select j with
    | none =>
      have G : engineSelect 2 0 j=none := F
      rw [show row j=(g j,none) by unfold row; rw [F]]
      change ((lift0 s).2 j).write ((lift0 s).2 j).head=
        (lift0 (q,fun i => onTape (r i) (s.2 i))).2 j
      rw [Tape.write_self]
      exact lift0_park _ _ _ G
    | some i =>
      have A : L.address i=j := L.exactSelect j i F
      rw [show row j=r i by unfold row; rw [F]]
      rw [← A,lift0_at s i,lift0_at (q,fun j => onTape (r j) (s.2 j)) i]

private theorem cut_step_live {s t : J}
    (H : (relayCut kpos kgt).step s=some t) : M.step s=some t := by
  unfold FixedBitMultitape.step at H
  change ((if withinRelay s.1 then M.transition s.1 (fun i => (s.2 i).head) else none).map _)
    =some t at H
  by_cases B : withinRelay s.1=true
  · rw [ite_eq_left B] at H
    exact H
  · rw [ite_eq_right B] at H
    cases H

private theorem cut_halt_iff (s : J) :
    (relayCut kpos kgt).step s=none ↔
      (relay25 kpos kgt).step (residentTapeView (relaySupport 2) s)=none := by
  simp only [FixedBitMultitape.step,relay_factor,residentTapeMachine,residentTapeView]
  cases (relay25 kpos kgt).transition s.1
    (fun i => (s.2 ((relaySupport 2).address i)).head) <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The prior actual C0 run, the physical first relay, and the original
    C1 loader are one uninterrupted run. t is the original producer's
    elapsed time; 328 counts live relay rows, not stopped padding. -/
theorem joined_C1_exact :
    ∃ fuel t out,
      C.runToHalt fuel (oldStart payload0)=some (t,out) ∧
      M.run t (lift0 (oldStart payload0))=lift0 out ∧
      let z := (relayCut kpos kgt).run 328 (lift0 out)
      (relayCut kpos kgt).runToHalt 328 (lift0 out)=some (328,z) ∧
      M.run (t+328) (lift0 (oldStart payload0))=z ∧
      z.1=nextStart 2 kpos ∧
      residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop) ∧
      (∀ i, z.2 (engineAddress 2 1 i)=(oldStart payload1).2 i) ∧
      (∀ i, z.2 (engineAddress 2 2 i)=(lift0 out).2 (engineAddress 2 2 i)) := by
  obtain ⟨fuel,t,out,R,W,Projected,Inlet,C2⟩ := actual_C1_certificate
  obtain ⟨ColdEnd,ColdStop,ColdLive⟩ :=
    FixedBitMultitape.runToHalt_spec C (oldStart payload0) fuel t out R
  have ColdPrefix : M.run t (lift0 (oldStart payload0))=lift0 out :=
    (live_prefix C M lift0 (fun E => lift0_step E) t (oldStart payload0) ColdLive).trans
      (congrArg lift0 ColdEnd)
  have SmallStart := start_projection out (cold0TagExact out ColdStop) W
  let S := relaySupport 2
  let K := relayCut kpos kgt
  let B := relay25 kpos kgt
  let z := K.run 328 (lift0 out)
  obtain ⟨_,SmallStop,SmallLive⟩ := FixedBitMultitape.runToHalt_spec
    B (repCfg repStart) 336 328 (repCfg (nextStart 2 kpos,repStop)) small_first_exact
  have CutLive (i : Nat) (I : i<328) : K.step (K.run i (lift0 out))≠none := by
    intro E
    have F := (cut_halt_iff (K.run i (lift0 out))).1 E
    have P : residentTapeView S (K.run i (lift0 out)) =
        B.run i (residentTapeView S (lift0 out)) :=
      (relay_cut_run kpos kgt (lift0 out) i).1
    rw [P,SmallStart] at F
    exact SmallLive i I F
  have EndStop : K.step z=none := (cut_halt_iff z).2 (Projected.symm ▸ SmallStop)
  obtain ⟨i,I,J⟩ := FixedBitMultitape.runToHalt_of_run K (lift0 out) 328 EndStop
  have Time : i=328 := by
    refine le_antisymm I ?_
    by_contra Bad
    have H := (FixedBitMultitape.runToHalt_spec K (lift0 out) 328 i z J).1
    have L := (FixedBitMultitape.runToHalt_spec K (lift0 out) 328 i z J).2.1
    exact CutLive i (lt_of_not_ge Bad) (H.symm ▸ L)
  have Carry : M.run 328 (lift0 out)=z :=
    live_prefix K M id (fun E => cut_step_live E) 328 (lift0 out) CutLive
  refine ⟨fuel,t,out,R,ColdPrefix,Time ▸ J,?_,congrArg Prod.fst Projected,Projected,Inlet,C2⟩
  rw [FixedBitMultitape.run_add,ColdPrefix]
  exact Carry

#print axioms joined_C1_exact

private noncomputable def U₁ : (ZMod 7)[X] := monomial 0 3 + monomial 1 1
private noncomputable def B₁ : (ZMod 7)[X] := monomial 0 1 + monomial 1 4

private theorem degU₁ : U₁.natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0 ≠ i := by omega
  have E1 : 1 ≠ i := by omega
  simp only [U₁,coeff_add,coeff_monomial,Finsupp.single_apply,ite_eq_right (Ne.symm E0),
    ite_eq_right (Ne.symm E1),add_zero]

private theorem degB₁ : B₁.natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0 ≠ i := by omega
  have E1 : 1 ≠ i := by omega
  simp only [B₁,coeff_add,coeff_monomial,Finsupp.single_apply,ite_eq_right (Ne.symm E0),
    ite_eq_right (Ne.symm E1),add_zero]

private theorem inletU₁ : (residentDenseCoefficients 3 1 U₁).flatten = high := by
  change packFixedBlocks 3 ([U₁.coeff 0,U₁.coeff 1].map ZMod.val)=packFixedBlocks 3 [3,1]
  simp only [U₁,coeff_add,coeff_monomial,Finsupp.single_apply]
  decide

private theorem inletB₁ : (residentDenseCoefficients 3 1 B₁).flatten = b := by
  change packFixedBlocks 3 ([B₁.coeff 0,B₁.coeff 1].map ZMod.val)=packFixedBlocks 3 [1,4]
  simp only [B₁,coeff_add,coeff_monomial,Finsupp.single_apply]
  decide

private def rawC1 : List Bool := packFixedBlocks 3 [3,6,4]

private theorem literalC1 :
    packFixedBlocks 3 ((denseCoeffs (U₁*B₁) 3).map ZMod.val) = rawC1 := by
  change packFixedBlocks 3 ([(U₁*B₁).coeff 0,(U₁*B₁).coeff 1,(U₁*B₁).coeff 2].map ZMod.val)=rawC1
  simp only [U₁,B₁,add_mul,mul_add,monomial_mul_monomial,coeff_add,coeff_monomial,Finsupp.single_apply]
  decide

/-- This is the existing original C1 loader, product and drain on the
exact payload already authenticated by the predecessor, not a simulator
certificate for an invented output or a truncated second product. -/
private theorem cold1 :
    ∃ fuel t out, C.runToHalt fuel (oldStart payload1)=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField rawC1) := by
  obtain ⟨s,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt (p:=7) kpos kgt U₁ B₁ 3 4 3 1 1 seed div
      (by decide) (by decide) degU₁ degB₁ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa [seed] using (canonicalReciprocalCertificate (p:=7) (by decide) 7).2)
  obtain ⟨fuel,t,out,_,_,R,W⟩ := mountedResidentDenseSourceAt 2 _ _ _
    kpos kgt s old word Run Proj On V Observe
  have Eq : denseFieldPayload (residentDenseCoefficients 3 1 U₁).flatten
      (residentDenseCoefficients 3 1 B₁).flatten seed div
      (List.replicate 7 false) (List.replicate 3 true)
      (List.replicate 3 false) (List.replicate 3 false) (List.replicate 4 false) = payload1 := by
    rw [inletU₁,inletB₁]
    funext j
    fin_cases j <;> rfl
  refine ⟨fuel,t,out,?_,literalC1 ▸ W⟩
  rw [← Eq]
  exact R

private abbrev ColdAt := FixedBitMultitape.Config (SourceQ 2 kpos) (tapeCount 2)
private def c1Engine := residentTapeMachine (engine 2 1) C
private def c1Stamp (s : ColdAt) : J := (.inr (.inr s.1),s.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem c1_stamp_step (s : ColdAt) :
    M.step (c1Stamp s)=(c1Engine.step s).map c1Stamp := by
  let h : Fin (tapeCount 2) → Bool := fun i => (s.2 i).head
  have E : M.transition (c1Stamp s).1 (fun i => ((c1Stamp s).2 i).head)=
      (c1Engine.transition s.1 h).map (fun (p,r) => (cold1Tag p,r)) := by
    simp only [c1Stamp,M,machine,build,c1Engine,C,h,fixedPorts]
  unfold FixedBitMultitape.step
  rw [E]
  change ((c1Engine.transition s.1 h).map (fun (p,r) => (cold1Tag p,r))).map _ =
    ((c1Engine.transition s.1 h).map _).map c1Stamp
  cases V : c1Engine.transition s.1 h with
  | none => rfl
  | some pr =>
    obtain ⟨p,r⟩ := pr
    simp only [Option.map_some,c1Stamp,cold1Tag]

private theorem c1_stamp_run (t : Nat) (s : ColdAt) :
    M.run t (c1Stamp s)=c1Stamp (c1Engine.run t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have H : M.advance (c1Stamp s)=c1Stamp (c1Engine.advance s) := by
      unfold FixedBitMultitape.advance
      rw [c1_stamp_step]
      cases c1Engine.step s <;> rfl
    simp only [FixedBitMultitape.run,H,ih]

private theorem c1_engine_idle (s : ColdAt) :
    c1Engine.step s=none ↔ C.step (residentTapeView (engine 2 1) s)=none := by
  simp only [FixedBitMultitape.step,c1Engine,residentTapeMachine,residentTapeView]
  cases C.transition s.1 (fun i => (s.2 ((engine 2 1).address i)).head) <;> simp

/-- From the literal reached C1 bank, keep every non-C1 address and the
whole actual C1 output. Live rows are exposed to lift through the new
outer halt gate without completing the cut or starting a new machine. -/
private theorem observed_cold1 (z : J) (Tag : z.1=nextStart 2 kpos)
    (Bank : ∀ i, z.2 (engineAddress 2 1 i)=(oldStart payload1).2 i) :
    ∃ t w, M.run t z=w ∧ w.1=.inr (.inr (.inr .done)) ∧
      w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1) ∧
      M.step w=none ∧ (∀ i<t, M.step (M.run i z)≠none) ∧
      ∀ j, (engine 2 1).select j=none → w.2 j=z.2 j := by
  obtain ⟨fuel,t,out,T,W⟩ := cold1
  obtain ⟨Done,Idle,Live⟩ :=
    FixedBitMultitape.runToHalt_spec C (oldStart payload1) fuel t out T
  let init : ColdAt := ((oldStart payload1).1,z.2)
  have Z : c1Stamp init=z := Prod.ext Tag.symm rfl
  have I : residentTapeView (engine 2 1) init=oldStart payload1 :=
    Prod.ext rfl (funext Bank)
  let done := c1Engine.run t init
  have V (i : Nat) : residentTapeView (engine 2 1) (c1Engine.run i init) =
      C.run i (oldStart payload1) :=
    ((residentTapeRun (engine 2 1) C init i).1).trans (congrArg (C.run i) I)
  have D : residentTapeView (engine 2 1) done=out := (V t).trans Done
  have H : done.1=.inr .done := (congrArg Prod.fst D).trans (cold0TagExact out Idle)
  refine ⟨t,c1Stamp done,?_,congrArg (fun q => (.inr (.inr q) : Phase 2 kpos)) H,
    (congrFun (congrArg Prod.snd D) 0).trans W,?_,?_,?_⟩
  · rw [← Z,c1_stamp_run]
  · have U : c1Engine.step done=none := (c1_engine_idle done).2 (D.symm ▸ Idle)
    rw [c1_stamp_step,U]
    rfl
  · intro i Hi G
    rw [← Z,c1_stamp_run,c1_stamp_step] at G
    have H' : c1Engine.step (c1Engine.run i init)=none := by
      cases E : c1Engine.step (c1Engine.run i init) with
      | none => rfl
      | some w => simp [E] at G
    have L := (c1_engine_idle (c1Engine.run i init)).1 H'
    rw [V i] at L
    exact Live i Hi L
  · exact (residentTapeRun (engine 2 1) C init t).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Uninterrupted original C0→old relay→C1 execution, retaining the
nonzero final coefficient 4 on the actual C1 output tape. -/
theorem joined_C1_drained_exact :
    ∃ t₀ z t₁ w,
      M.run t₀ (lift0 (oldStart payload0))=z ∧
      z.1=nextStart 2 kpos ∧ (∀ i, z.2 (engineAddress 2 1 i)=(oldStart payload1).2 i) ∧
      M.run t₁ z=w ∧ M.run (t₀+t₁) (lift0 (oldStart payload0))=w ∧
      w.1=.inr (.inr (.inr .done)) ∧
      w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1) ∧
      M.step w=none ∧ (∀ i<t₁, M.step (M.run i z)≠none) ∧
      ∀ j, (engine 2 1).select j=none → w.2 j=z.2 j := by
  obtain ⟨_,t,out,_,_,_,Start,Tag,_,Bank,_⟩ := joined_C1_exact
  let z := (relayCut kpos kgt).run 328 (lift0 out)
  obtain ⟨u,w,Run,End,Raw,Idle,Live,Frame⟩ := observed_cold1 z Tag Bank
  refine ⟨t+328,z,u,w,Start,Tag,Bank,Run,?_,End,Raw,Idle,Live,Frame⟩
  rw [FixedBitMultitape.run_add,Start,Run]


/-- The expected *wire* of the third engine, without running it. -/
private def payload₂ : Fin 9 → List Bool :=
  denseFieldPayload (packFixedBlocks 3 [1,2,3,1]) (packFixedBlocks 3 [6,3]) seed div
    (List.replicate 7 false) (List.replicate 5 true)
    (List.replicate 3 false) (List.replicate 3 false) (List.replicate 4 false)

-- Insert inside F7Fixture after the C1 drain fixture draft's rawC1/payload₂.
-- Requires the original joined_C1_exact to retain its already established
-- Projected conjunct, as staged in c9e9caee74a382e65b07dee9e2ad642b9ca44b09b3a0410f13f8b3c6701272a3.
open ColdSecondRelay

private def extraRep₂ (i : Fin 6) : Rep :=
  if i.val<2 then repWord [] (packFixedBlocks 3 [1,2,3,1]) (decide (i.val=1))
  else if i.val<4 then repWord [] (List.replicate 5 true) (decide (i.val=3))
  else repOf [] []

private def liftSecond (s : J) : FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2) :=
  (.inl s.1,fun j =>
    if h : j.val<tapeCount 2 then s.2 ⟨j.val,h⟩
    else repTape (extraRep₂ ⟨j.val-tapeCount 2,by
      have I := j.isLt
      change j.val<tapeCount 2+6 at I
      omega⟩))

private theorem liftSecond_old (s : J) (i : Fin (tapeCount 2)) :
    (liftSecond s).2 (oldAddress i)=s.2 i := by
  have H : (oldAddress i).val<tapeCount 2 := i.isLt
  simp only [liftSecond,dite_eq_left H]
  exact congrArg s.2
    (show (⟨(oldAddress i).val,H⟩ : Fin (tapeCount 2))=i from Fin.ext rfl)

private theorem liftSecond_new (s : J) (i : Fin 6) :
    (liftSecond s).2 (tailAddress 2 i)=repTape (extraRep₂ i) := by
  have H : ¬(tailAddress 2 i).val<tapeCount 2 := by
    change ¬tapeCount 2+i.val<tapeCount 2
    omega
  simp only [liftSecond,dite_eq_right H]
  apply congrArg (fun a => repTape (extraRep₂ a))
  apply Fin.ext
  change tapeCount 2+i.val-tapeCount 2=i.val
  omega

private def source29 (a : Fin 29) : Rep :=
  if H : a.val<23 then retainedRep ⟨a.val,H⟩
  else extraRep₂ ⟨a.val-23,by have I := a.isLt; omega⟩

private def repIn₂Lanes : Fin 31 → Rep :=
  Fin.cases (repOf [] (prepackedField rawC1)) (Fin.cases (repOf [] []) source29)

private def repIn₂ : RCfg (Phase₂ 2 kpos) 31 :=
  (afterC1 2 kpos,Vector.ofFn repIn₂Lanes)

private theorem repIn₂_read (i : Fin 31) : (repCfg repIn₂).2 i=repTape (repIn₂Lanes i) :=
  congrArg repTape (repGetOfFn repIn₂Lanes i)

private theorem firstOuter (z : J)
    (Projected : residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop))
    (a : Fin 23) : z.2 (outerAddress 2 a)=repTape (retainedRep a) := by
  have R := congrFun (congrArg Prod.snd Projected) a.succ.succ
  rw [repStop_read] at R
  exact R

private theorem outside_C1 (j : Fin (tapeCount 2))
    (H : ∀ i, engineAddress 2 1 i≠j) : (engine 2 1).select j=none := by
  cases E : (engine 2 1).select j with
  | none => rfl
  | some i => exact (H i ((engine 2 1).exactSelect j i E)).elim

private theorem originalC2_blank
    (out : FixedBitMultitape.Config (SourceQ 2 kpos) (engineSpan 2)) (i : Fin (engineSpan 2)) :
    (lift0 out).2 (engineAddress 2 2 i)=Tape.mk₁ [] := by
  have E := outside_c0 (k:=2) (engineAddress 2 2 i)
    (fun j => engineAddress_ne_of_engine_ne (by decide) j i)
  have K : ¬3*engineSpan 2≤(engineAddress 2 2 i).val := by
    have I := i.isLt
    change ¬3*engineSpan 2≤2*engineSpan 2+i.val
    omega
  simp only [lift0,E,dite_eq_right K]

/-- Seed the small replay from the actual w returned by C1. The old
heads are obtained from the same first run's Projected block and the
literal C1 frame. Only the six tail addresses are startup test data. -/
private theorem actual_second_projection (z w : J)
    (Projected : residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop))
    (Frame : ∀ j, (engine 2 1).select j=none → w.2 j=z.2 j)
    (Tag : w.1=.inr (.inr (.inr .done)))
    (Raw : w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1))
    (Virgin : z.2 (engineAddress 2 2 1)=Tape.mk₁ []) :
    residentTapeView (support31 2) (liftSecond w)=repCfg repIn₂ := by
  refine Prod.ext (congrArg Sum.inl Tag) (funext fun i => ?_)
  rw [repIn₂_read]
  change (liftSecond w).2 (addr31 2 i)=repTape (repIn₂Lanes i)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · change (liftSecond w).2 (oldAddress (engineAddress 2 1 0))=
      repTape (repOf [] (prepackedField rawC1))
    rw [liftSecond_old,Raw]
    exact (repOf_tape [] (prepackedField rawC1)).symm
  · change (liftSecond w).2 (oldAddress (engineAddress 2 2 1))=
      repTape (repOf [] [])
    have Keep : w.2 (engineAddress 2 2 1)=z.2 (engineAddress 2 2 1) :=
      Frame (engineAddress 2 2 1) (outside_C1 _ (fun j =>
        engineAddress_ne_of_engine_ne (by decide : (1 : Fin 3)≠2) j 1))
    rw [liftSecond_old,Keep,Virgin]
    exact (repOf_tape [] []).symm
  · change (liftSecond w).2 (outer29 2 a)=repTape (source29 a)
    by_cases H : a.val<23
    · let j : Fin 23 := ⟨a.val,H⟩
      have A : outer29 2 a=oldAddress (outerAddress 2 j) := Fin.ext rfl
      rw [A,liftSecond_old,Frame _ (outside_C1 _ (fun i => engineAddress_ne_outer 2 1 i j)),
        firstOuter z Projected j]
      simp only [source29,dite_eq_left H,j]
    · let j : Fin 6 := ⟨a.val-23,by have I := a.isLt; omega⟩
      have A : outer29 2 a=tailAddress 2 j := by
        apply Fin.ext
        change 3*engineSpan 2+a.val=(3*engineSpan 2+23)+(a.val-23)
        omega
      rw [A,liftSecond_new]
      simp only [source29,dite_eq_right H,j]

private def c2Tag : Phase₂ 2 kpos → Bool
  | .inr (.inr (.inl (.inl (i,.tag)))) => decide (i=0)
  | _ => false

private theorem c2Tag_exact (q : Phase₂ 2 kpos) (H : c2Tag q=true) :
    q=nextStart₂ 2 kpos := by
  rcases q with p | (p | (p | p))
  · cases H
  · cases H
  · rcases p with (⟨i,p⟩ | compute)
    · cases p with
      | tag =>
        have I : i=0 := of_decide_eq_true H
        subst i
        rfl
      | digit => cases H
      | back _ => cases H
    · cases H
  · cases H

private def reads₂ (v : Vector Rep 31) : List Rep :=
  [v.get 1,v.get 18,v.get 19,v.get 25,v.get 26,v.get 6,v.get 7,v.get 14,v.get 15]

private def expected₂ : List Rep :=
  [repOf [] (bootWire (List.ofFn payload₂)),retainedRep 16,retainedRep 17,extraRep₂ 0,extraRep₂ 1,
    retainedRep 4,retainedRep 5,retainedRep 12,retainedRep 13]

private theorem repPrefix_join {Q : Type} {n : Nat}
    (M : FixedBitMultitape Q n) (i j : Nat) (s u v : RCfg Q n)
    (A : repPrefix M i s = some u) (B : repPrefix M j u = some v) :
    repPrefix M (i+j) s = some v := by
  induction i generalizing s with
  | zero =>
    have H : s=u := Option.some.inj A
    simpa only [Nat.zero_add,H] using B
  | succ i ih =>
    rw [Nat.succ_add,repPrefix]
    cases E : repStep M s with
    | none =>
      rw [repPrefix,E] at A
      cases A
    | some t =>
      rw [repPrefix,E] at A
      exact ih t A

/-- Proof-only ground replay snapshots. The runner below still uses the
original relay31; the snapshots do not occur in its transitions.
Each changed lane is explicit, and every omitted lane is the source lane. -/
private def c2Ground (q : Phase₂ 2 kpos) (changed : List (Fin 31 × Rep)) :
    RCfg (Phase₂ 2 kpos) 31 :=
  (q,Vector.ofFn fun i =>
    match changed.find? (fun p => decide (p.1=i)) with
    | none => repIn₂Lanes i
    | some p => p.2)

private def c2Snap016 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 15 true) (List.replicate 80 true))]

private def c2Snap032 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 31 true) (List.replicate 64 true))]

private def c2Snap048 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 47 true) (List.replicate 48 true))]

private def c2Snap064 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 63 true) (List.replicate 32 true))]

private def c2Snap080 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 79 true) (List.replicate 16 true))]

private def c2Snap096 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .seekMark))) [(24,repOf (List.replicate 95 true) [])]

private def c2Snap112 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf (List.replicate 79 true) [true])]

private def c2Snap128 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf (List.replicate 63 true) [true])]

private def c2Snap144 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf (List.replicate 47 true) [true])]

private def c2Snap160 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf (List.replicate 31 true) [true])]

private def c2Snap176 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf (List.replicate 15 true) [true])]

private def c2Snap192 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .clearMark))) [(24,repOf [] [])]

private def c2Snap208 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inl (.inl (0,.tag))))) [(0,repOf [false,true,true,true,true,true,false,true,false,true,true,true,true,true] [true,false,true,true]),
    (24,repOf [] []),
    (29,repOf (List.replicate 7 true) []),
    (30,repOf [false,true,true,false,false,true,true] [])]

private def c2Snap224 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inl (.inl (0,.back .ready))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (24,repOf [] []),
    (29,repOf [] (List.replicate 9 true)),
    (30,repOf [] [true,true,false,false,true,true,false,false,true])]

private def c2Snap240 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr .digits))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (14,repOf [true,true,true] []),
    (22,repOf [] [false,true,true]),
    (23,repOf [] [false,true,true]),
    (24,repOf [] []),
    (29,repOf (List.replicate 6 true) [true,true,true]),
    (30,repOf [true,true,false,false,true,true] [false,false,true])]

private def c2Snap256 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.field 0 false))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,false,true,false,true,false,true,true,true] []),
    (22,repOf [] [true,true]),
    (23,repOf [] [true,true]),
    (24,repOf (List.replicate 10 true) []),
    (25,repOf (List.replicate 5 true) (List.replicate 7 true)),
    (26,repOf [true,false,false,false,true] [false,true,true,false,true]),
    (29,repOf (List.replicate 5 true) [true,true,true,true]),
    (30,repOf [true,false,false,true,true] [true,false,false,true])]

private def c2Snap272 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.restore 0))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (22,repOf [] [true,true]),
    (23,repOf [] [true,true]),
    (24,repOf (List.replicate 25 true) []),
    (25,repOf (List.replicate 11 true) [true]),
    (26,repOf [false,true,false,true,true,false,true,false,false,false,true] []),
    (29,repOf (List.replicate 5 true) [true,true,true,true]),
    (30,repOf [true,false,false,true,true] [true,false,false,true])]

private def c2Snap288 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .take)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (14,repOf [true,true] [true]),
    (20,repOf [true,true] []),
    (21,repOf [true,true] []),
    (22,repOf [true] [true]),
    (23,repOf [true] [true]),
    (24,repOf (List.replicate 25 true) []),
    (29,repOf [true,true,true] (List.replicate 6 true)),
    (30,repOf [false,true,true] [false,true,true,false,false,true])]

private def c2Snap304 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .popTag)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (14,repOf [true,true] [true]),
    (20,repOf [true,true] [true]),
    (21,repOf [true] [true]),
    (24,repOf (List.replicate 31 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap320 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.field 1 true))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (4,repOf [true,true,true] [true,true,true,true]),
    (5,repOf [false,true] [false,true]),
    (24,repOf (List.replicate 45 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap336 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.restore 1))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (4,repOf [] [false,true,true,true,true,true,true,true]),
    (5,repOf [] [false,false,true,false,false,true]),
    (24,repOf (List.replicate 53 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap352 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.field 3 false))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (24,repOf (List.replicate 62 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap368 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.restore 3))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (8,repOf (List.replicate 6 true) [true]),
    (24,repOf (List.replicate 77 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap384 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.field 4 false))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (24,repOf (List.replicate 85 true) []),
    (27,repOf [true,true,true,true] [true]),
    (28,repOf [true,true,true,true] [true]),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap400 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.field 5 false))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (12,repOf [true,true,true] []),
    (24,repOf (List.replicate 94 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap416 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.restore 6))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (24,repOf (List.replicate 102 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap432 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay (.restore 7))))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] []),
    (16,repOf [] [false,true,true,true,true]),
    (24,repOf (List.replicate 111 true) []),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap448 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 96 true) (List.replicate 15 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap464 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 80 true) (List.replicate 31 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap480 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 64 true) (List.replicate 47 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap496 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 48 true) (List.replicate 63 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap512 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 32 true) (List.replicate 79 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap528 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true] [true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf (List.replicate 16 true) (List.replicate 95 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap544 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (.inr (.inl (.inr (.relay .wireLeft)))) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [] [true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf [] (List.replicate 111 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

private def c2Snap547 : RCfg (Phase₂ 2 kpos) 31 :=
  c2Ground (nextStart₂ 2 kpos) [(0,repOf [false,true,true,false,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true] []),
    (1,repOf [] [true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true]),
    (24,repOf [] (List.replicate 111 true)),
    (29,repOf [] [false,true,true,true,true,true,true,true,true,true]),
    (30,repOf [] [false,true,true,false,false,true,true,false,false,true])]

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk016 :
    repPrefix (relay31 kpos kgt) 16 repIn₂=some c2Snap016 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk032 :
    repPrefix (relay31 kpos kgt) 16 c2Snap016=some c2Snap032 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk048 :
    repPrefix (relay31 kpos kgt) 16 c2Snap032=some c2Snap048 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk064 :
    repPrefix (relay31 kpos kgt) 16 c2Snap048=some c2Snap064 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk080 :
    repPrefix (relay31 kpos kgt) 16 c2Snap064=some c2Snap080 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk096 :
    repPrefix (relay31 kpos kgt) 16 c2Snap080=some c2Snap096 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk112 :
    repPrefix (relay31 kpos kgt) 16 c2Snap096=some c2Snap112 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk128 :
    repPrefix (relay31 kpos kgt) 16 c2Snap112=some c2Snap128 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk144 :
    repPrefix (relay31 kpos kgt) 16 c2Snap128=some c2Snap144 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk160 :
    repPrefix (relay31 kpos kgt) 16 c2Snap144=some c2Snap160 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk176 :
    repPrefix (relay31 kpos kgt) 16 c2Snap160=some c2Snap176 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk192 :
    repPrefix (relay31 kpos kgt) 16 c2Snap176=some c2Snap192 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk208 :
    repPrefix (relay31 kpos kgt) 16 c2Snap192=some c2Snap208 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk224 :
    repPrefix (relay31 kpos kgt) 16 c2Snap208=some c2Snap224 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk240 :
    repPrefix (relay31 kpos kgt) 16 c2Snap224=some c2Snap240 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk256 :
    repPrefix (relay31 kpos kgt) 16 c2Snap240=some c2Snap256 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk272 :
    repPrefix (relay31 kpos kgt) 16 c2Snap256=some c2Snap272 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk288 :
    repPrefix (relay31 kpos kgt) 16 c2Snap272=some c2Snap288 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk304 :
    repPrefix (relay31 kpos kgt) 16 c2Snap288=some c2Snap304 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk320 :
    repPrefix (relay31 kpos kgt) 16 c2Snap304=some c2Snap320 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk336 :
    repPrefix (relay31 kpos kgt) 16 c2Snap320=some c2Snap336 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk352 :
    repPrefix (relay31 kpos kgt) 16 c2Snap336=some c2Snap352 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk368 :
    repPrefix (relay31 kpos kgt) 16 c2Snap352=some c2Snap368 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk384 :
    repPrefix (relay31 kpos kgt) 16 c2Snap368=some c2Snap384 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk400 :
    repPrefix (relay31 kpos kgt) 16 c2Snap384=some c2Snap400 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk416 :
    repPrefix (relay31 kpos kgt) 16 c2Snap400=some c2Snap416 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk432 :
    repPrefix (relay31 kpos kgt) 16 c2Snap416=some c2Snap432 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk448 :
    repPrefix (relay31 kpos kgt) 16 c2Snap432=some c2Snap448 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk464 :
    repPrefix (relay31 kpos kgt) 16 c2Snap448=some c2Snap464 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk480 :
    repPrefix (relay31 kpos kgt) 16 c2Snap464=some c2Snap480 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk496 :
    repPrefix (relay31 kpos kgt) 16 c2Snap480=some c2Snap496 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk512 :
    repPrefix (relay31 kpos kgt) 16 c2Snap496=some c2Snap512 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk528 :
    repPrefix (relay31 kpos kgt) 16 c2Snap512=some c2Snap528 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk544 :
    repPrefix (relay31 kpos kgt) 16 c2Snap528=some c2Snap544 := by cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
set_option maxHeartbeats 1500000 in
private theorem c2Chunk547 :
    repPrefix (relay31 kpos kgt) 3 c2Snap544=some c2Snap547 := by cbv

set_option maxRecDepth 8192 in
/-- No evaluation at budget 547: compose the opaque short equalities. -/
private theorem c2Chunks :
    repPrefix (relay31 kpos kgt) 547 repIn₂=some c2Snap547 := by
  have H016 := c2Chunk016
  have H032 := repPrefix_join (relay31 kpos kgt) 16 16 repIn₂ c2Snap016 c2Snap032
    H016 c2Chunk032
  have H048 := repPrefix_join (relay31 kpos kgt) 32 16 repIn₂ c2Snap032 c2Snap048
    H032 c2Chunk048
  have H064 := repPrefix_join (relay31 kpos kgt) 48 16 repIn₂ c2Snap048 c2Snap064
    H048 c2Chunk064
  have H080 := repPrefix_join (relay31 kpos kgt) 64 16 repIn₂ c2Snap064 c2Snap080
    H064 c2Chunk080
  have H096 := repPrefix_join (relay31 kpos kgt) 80 16 repIn₂ c2Snap080 c2Snap096
    H080 c2Chunk096
  have H112 := repPrefix_join (relay31 kpos kgt) 96 16 repIn₂ c2Snap096 c2Snap112
    H096 c2Chunk112
  have H128 := repPrefix_join (relay31 kpos kgt) 112 16 repIn₂ c2Snap112 c2Snap128
    H112 c2Chunk128
  have H144 := repPrefix_join (relay31 kpos kgt) 128 16 repIn₂ c2Snap128 c2Snap144
    H128 c2Chunk144
  have H160 := repPrefix_join (relay31 kpos kgt) 144 16 repIn₂ c2Snap144 c2Snap160
    H144 c2Chunk160
  have H176 := repPrefix_join (relay31 kpos kgt) 160 16 repIn₂ c2Snap160 c2Snap176
    H160 c2Chunk176
  have H192 := repPrefix_join (relay31 kpos kgt) 176 16 repIn₂ c2Snap176 c2Snap192
    H176 c2Chunk192
  have H208 := repPrefix_join (relay31 kpos kgt) 192 16 repIn₂ c2Snap192 c2Snap208
    H192 c2Chunk208
  have H224 := repPrefix_join (relay31 kpos kgt) 208 16 repIn₂ c2Snap208 c2Snap224
    H208 c2Chunk224
  have H240 := repPrefix_join (relay31 kpos kgt) 224 16 repIn₂ c2Snap224 c2Snap240
    H224 c2Chunk240
  have H256 := repPrefix_join (relay31 kpos kgt) 240 16 repIn₂ c2Snap240 c2Snap256
    H240 c2Chunk256
  have H272 := repPrefix_join (relay31 kpos kgt) 256 16 repIn₂ c2Snap256 c2Snap272
    H256 c2Chunk272
  have H288 := repPrefix_join (relay31 kpos kgt) 272 16 repIn₂ c2Snap272 c2Snap288
    H272 c2Chunk288
  have H304 := repPrefix_join (relay31 kpos kgt) 288 16 repIn₂ c2Snap288 c2Snap304
    H288 c2Chunk304
  have H320 := repPrefix_join (relay31 kpos kgt) 304 16 repIn₂ c2Snap304 c2Snap320
    H304 c2Chunk320
  have H336 := repPrefix_join (relay31 kpos kgt) 320 16 repIn₂ c2Snap320 c2Snap336
    H320 c2Chunk336
  have H352 := repPrefix_join (relay31 kpos kgt) 336 16 repIn₂ c2Snap336 c2Snap352
    H336 c2Chunk352
  have H368 := repPrefix_join (relay31 kpos kgt) 352 16 repIn₂ c2Snap352 c2Snap368
    H352 c2Chunk368
  have H384 := repPrefix_join (relay31 kpos kgt) 368 16 repIn₂ c2Snap368 c2Snap384
    H368 c2Chunk384
  have H400 := repPrefix_join (relay31 kpos kgt) 384 16 repIn₂ c2Snap384 c2Snap400
    H384 c2Chunk400
  have H416 := repPrefix_join (relay31 kpos kgt) 400 16 repIn₂ c2Snap400 c2Snap416
    H400 c2Chunk416
  have H432 := repPrefix_join (relay31 kpos kgt) 416 16 repIn₂ c2Snap416 c2Snap432
    H416 c2Chunk432
  have H448 := repPrefix_join (relay31 kpos kgt) 432 16 repIn₂ c2Snap432 c2Snap448
    H432 c2Chunk448
  have H464 := repPrefix_join (relay31 kpos kgt) 448 16 repIn₂ c2Snap448 c2Snap464
    H448 c2Chunk464
  have H480 := repPrefix_join (relay31 kpos kgt) 464 16 repIn₂ c2Snap464 c2Snap480
    H464 c2Chunk480
  have H496 := repPrefix_join (relay31 kpos kgt) 480 16 repIn₂ c2Snap480 c2Snap496
    H480 c2Chunk496
  have H512 := repPrefix_join (relay31 kpos kgt) 496 16 repIn₂ c2Snap496 c2Snap512
    H496 c2Chunk512
  have H528 := repPrefix_join (relay31 kpos kgt) 512 16 repIn₂ c2Snap512 c2Snap528
    H512 c2Chunk528
  have H544 := repPrefix_join (relay31 kpos kgt) 528 16 repIn₂ c2Snap528 c2Snap544
    H528 c2Chunk544
  have H547 := repPrefix_join (relay31 kpos kgt) 544 3 repIn₂ c2Snap544 c2Snap547
    H544 c2Chunk547
  exact H547

set_option maxRecDepth 8192 in
private theorem c2ChunkEndIdle : repStep (relay31 kpos kgt) c2Snap547=none := by rfl

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 800000 in
private theorem c2ChunkEndReads : reads₂ c2Snap547.2=expected₂ := by cbv

private theorem exact_second_small :
    ∃ b : Vector Rep 31,
      (relay31 kpos kgt).runToHalt 555 (repCfg repIn₂)=
        some (547,repCfg (nextStart₂ 2 kpos,b)) ∧ reads₂ b=expected₂ := by
  have R : repRunToHalt (relay31 kpos kgt) 555 repIn₂=some (547,c2Snap547) :=
    repPrefix_first (relay31 kpos kgt) 547 8 repIn₂ c2Snap547 c2Chunks c2ChunkEndIdle
  refine ⟨c2Snap547.2,?_,c2ChunkEndReads⟩
  (rw [repRunToHalt_denote,R]; rfl)

private theorem replay_second_wire {v : Vector Rep 31} (E : reads₂ v=expected₂) :
    v.get 1=repOf [] (bootWire (List.ofFn payload₂)) :=
  Option.some.inj (congrArg (fun l : List Rep => l[0]?) E)

private theorem secondWireProjection
    (s : FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2)) :
    (residentTapeView (support31 2) s).2 (1 : Fin 31)=
      s.2 (oldAddress (engineAddress 2 2 1)) := rfl

private theorem secondWireOfView
    (s : FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2)) (b : Vector Rep 31)
    (H : residentTapeView (support31 2) s=repCfg (nextStart₂ 2 kpos,b))
    (E : reads₂ b=expected₂) :
    s.2 (oldAddress (engineAddress 2 2 1))=Tape.mk₁ (bootWire (List.ofFn payload₂)) := by
  have P := congrArg (fun c : FixedBitMultitape.Config (Phase₂ 2 kpos) 31 => c.2 (1 : Fin 31)) H
  have T : s.2 (oldAddress (engineAddress 2 2 1))=repTape (b.get 1) :=
    (secondWireProjection s).symm.trans P
  rw [replay_second_wire E,repOf_tape] at T
  exact T

private theorem secondTagOfView
    (s : FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2)) (b : Vector Rep 31)
    (H : residentTapeView (support31 2) s=repCfg (nextStart₂ 2 kpos,b)) :
    s.1=nextStart₂ 2 kpos :=
  congrArg (fun c : FixedBitMultitape.Config (Phase₂ 2 kpos) 31 => c.1) H

private theorem secondFrameOfRun
    (start stop : FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2)) (i : Nat)
    (H : (relayWindow kpos kgt).run i start=stop) :
    ∀ a, (support31 2).select a=none → stop.2 a=start.2 a := by
  subst stop
  exact (relay31_run kpos kgt start i).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- On the exact reached old board, run precisely the paid second relay;
its C2 wire and the old dividend and fixed F read from the same final
board. No row of the next loader or multiplication is run. -/
theorem observed_C2_inlet (z w : J)
    (Projected : residentTapeView (relaySupport 2) z=repCfg (nextStart 2 kpos,repStop))
    (Frame : ∀ j, (engine 2 1).select j=none → w.2 j=z.2 j)
    (Tag : w.1=.inr (.inr (.inr .done)))
    (Raw : w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1))
    (Virgin : z.2 (engineAddress 2 2 1)=Tape.mk₁ []) :
    ∃ stop, (machine₂ kpos kgt).run 547 (liftSecond w)=stop ∧
      stop.1=nextStart₂ 2 kpos ∧
      stop.2 (oldAddress (engineAddress 2 2 1))=Tape.mk₁ (bootWire (List.ofFn payload₂)) ∧
      (∀ a, (support31 2).select a=none → stop.2 a=(liftSecond w).2 a) ∧
      ∃ b : Vector Rep 31, residentTapeView (support31 2) stop=repCfg (nextStart₂ 2 kpos,b) ∧
        reads₂ b=expected₂ := by
  let W := relayWindow kpos kgt
  let K := relay31 kpos kgt
  let M₂ := machine₂ kpos kgt
  let start := liftSecond w
  let stop := W.run 547 start
  have Begin := actual_second_projection z w Projected Frame Tag Raw Virgin
  obtain ⟨b,Small,Read⟩ := exact_second_small
  obtain ⟨End,_,Live⟩ := FixedBitMultitape.runToHalt_spec K (repCfg repIn₂) 555 547
    (repCfg (nextStart₂ 2 kpos,b)) Small
  have Large (i : Nat) : residentTapeView (support31 2) (W.run i start)=K.run i (repCfg repIn₂) :=
    ((relay31_run kpos kgt start i).1).trans (congrArg (K.run i) Begin)
  have Big : residentTapeView (support31 2) stop=repCfg (nextStart₂ 2 kpos,b) :=
    (Large 547).trans End
  have Active (i : Nat) (I : i<547) : W.step (W.run i start)≠none := by
    intro E
    have H := (relay31_halt kpos kgt (W.run i start)).1 E
    rw [Large i] at H
    exact Live i I H
  have Same : M₂.run 547 start=stop :=
    @live_prefix (Phase₂ 2 kpos) (Phase₂ 2 kpos) (tapes 2) (tapes 2)
      W M₂ (fun s => s) (fun {s t} E => window_live (hk:=kpos) kgt (s:=s) (t:=t) E)
      547 start Active
  have Word := secondWireOfView stop b Big Read
  have Ready : stop.1=nextStart₂ 2 kpos := secondTagOfView stop b Big
  have Kept := secondFrameOfRun start stop 547 rfl
  exact ⟨stop,Same,Ready,Word,Kept,b,Big,Read⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Only consume the same earlier returned z: Projected, virgin C2, and
the C1 frame all come from its exact issued prefix. -/
theorem reached_C2_inlet :
    ∃ t₀ z t₁ w stop,
      M.run t₀ (lift0 (oldStart payload0))=z ∧ M.run t₁ z=w ∧
      w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1) ∧
      (machine₂ kpos kgt).run 547 (liftSecond w)=stop ∧ stop.1=nextStart₂ 2 kpos ∧
      stop.2 (oldAddress (engineAddress 2 2 1))=Tape.mk₁ (bootWire (List.ofFn payload₂)) := by
  obtain ⟨_,t,out,_,_,_,Start,Tag,Projected,Inlet,C2⟩ := joined_C1_exact
  let z := (relayCut kpos kgt).run 328 (lift0 out)
  obtain ⟨u,w,Run,End,Raw,_,_,Frame⟩ := observed_cold1 z Tag Inlet
  have Virgin := (C2 1).trans (originalC2_blank out 1)
  obtain ⟨stop,Second,Ready,Wire,_,_,_,_⟩ := observed_C2_inlet z w Projected Frame End Raw Virgin
  exact ⟨t+328,z,u,w,stop,Start,Run,Raw,Second,Ready,Wire⟩

/-- The three original keepers needed after C2, ordered A/ruler/p. -/
private def returnOuter7 (i : Fin 3) (v : Bool) : Fin 23 :=
  (![if v then 17 else 16,if v then 13 else 12,if v then 5 else 4] : Fin 3 → Fin 23) i

private def c2OldSlot7 (a : Fin 23) : Fin 31 :=
  (⟨a.val,by have H := a.isLt; omega⟩ : Fin 29).succ.succ

private theorem replay_second_outer {v : Vector Rep 31} (E : reads₂ v=expected₂)
    (i : Fin 3) (d : Bool) :
    v.get (c2OldSlot7 (returnOuter7 i d))=retainedRep (returnOuter7 i d) := by
  fin_cases i <;> cases d
  · exact Option.some.inj (congrArg (fun l : List Rep => l[1]?) E)
  · exact Option.some.inj (congrArg (fun l : List Rep => l[2]?) E)
  · exact Option.some.inj (congrArg (fun l : List Rep => l[7]?) E)
  · exact Option.some.inj (congrArg (fun l : List Rep => l[8]?) E)
  · exact Option.some.inj (congrArg (fun l : List Rep => l[5]?) E)
  · exact Option.some.inj (congrArg (fun l : List Rep => l[6]?) E)

-- Optional strengthening of reached_C2_inlet, in the same F7Fixture
-- namespace after the exact 31-lane draft. No extra machine transition.

private abbrev Jwide := FixedBitMultitape.Config (Phase 2 kpos) (tapes 2)
private def oldOnWide := residentTapeMachine (initialLanes 2) M

private def detach (s : J) : Jwide := (s.1,(liftSecond s).2)

private theorem detach_view (s : J) : residentTapeView (initialLanes 2) (detach s)=s :=
  Prod.ext rfl (funext fun i => liftSecond_old s i)

private theorem oldOnWide_idle (s : Jwide) :
    oldOnWide.step s=none ↔ M.step (residentTapeView (initialLanes 2) s)=none := by
  simp only [FixedBitMultitape.step,oldOnWide,residentTapeMachine,residentTapeView]
  cases M.transition s.1 (fun i => (s.2 ((initialLanes 2).address i)).head) <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- On each actual old live row, the additional start-up pairs are
literally parked. No synthetic first halt or tape content is supplied. -/
private theorem wide_step {s t : J} (E : M.step s=some t) :
    (machine₂ kpos kgt).step (liftSecond s)=some (liftSecond t) := by
  have H : oldOnWide.step (detach s)≠none := by
    intro N
    have B := (oldOnWide_idle (detach s)).1 N
    rw [detach_view,E] at B
    cases B
  cases P : oldOnWide.step (detach s) with
  | none => exact (H P).elim
  | some z =>
    obtain ⟨V,Frame⟩ := residentTapeAdvance (initialLanes 2) M (detach s)
    change residentTapeView (initialLanes 2) (oldOnWide.advance (detach s))=
      M.advance (residentTapeView (initialLanes 2) (detach s)) at V
    have X : oldOnWide.advance (detach s)=z := by
      unfold FixedBitMultitape.advance
      rw [P]
      rfl
    have Y : M.advance s=t := by
      unfold FixedBitMultitape.advance
      rw [E]
      rfl
    rw [X,detach_view,Y] at V
    have D : z=detach t := by
      have Ztag : z.1=t.1 := congrArg (fun a : J => a.1) V
      refine Prod.ext Ztag (funext fun j => ?_)
      by_cases inner : j.val<tapeCount 2
      · let i : Fin (tapeCount 2) := ⟨j.val,inner⟩
        have L : oldAddress i=j := Fin.ext rfl
        have K := congrFun (congrArg (fun a : J => a.2) V) i
        change z.2 (oldAddress i)=t.2 i at K
        rw [← L]
        exact K.trans (liftSecond_old t i).symm
      · have L : (initialLanes 2).select j=none := by
          change (if K : j.val<tapeCount 2 then
            some (⟨j.val,K⟩ : Fin (tapeCount 2)) else none)=none
          rw [dite_eq_right inner]
        have F := Frame j L
        change (oldOnWide.advance (detach s)).2 j=(detach s).2 j at F
        rw [X] at F
        exact F.trans (by simp only [detach,liftSecond,dite_eq_right inner])
    rw [D] at P
    let h : Fin (tapes 2) → Bool := fun i => ((detach s).2 i).head
    cases Q : oldOnWide.transition s.1 h with
    | none =>
      have N : oldOnWide.step (detach s)=none := by
        unfold FixedBitMultitape.step
        change (oldOnWide.transition s.1 h).map _=none
        rw [Q]
        rfl
      exact (H N).elim
    | some p =>
      rcases p with ⟨q,r⟩
      have Old : oldOnWide.step (detach s)=
          some (q,fun i => onTape (r i) ((detach s).2 i)) := by
        unfold FixedBitMultitape.step
        change (oldOnWide.transition s.1 h).map _=_
        rw [Q]
        rfl
      have DP : (q,fun i => onTape (r i) ((detach s).2 i))=detach t :=
        Option.some.inj (Old.symm.trans P)
      have New : (machine₂ kpos kgt).transition (liftSecond s).1 h=
          some ((.inl q : Phase₂ 2 kpos),r) := by
        have OldRow : (residentTapeMachine (initialLanes 2) (machine kpos kgt)).transition s.1 h =
            some (q,r) := Q
        simp only [machine₂,liftSecond,OldRow]
      unfold FixedBitMultitape.step
      change ((machine₂ kpos kgt).transition (liftSecond s).1 h).map _=_
      rw [New]
      exact congrArg (fun z : Jwide => some ((.inl z.1 : Phase₂ 2 kpos),z.2)) DP

private theorem stopped_run {Q : Type} {n : Nat} (C₀ : FixedBitMultitape Q n)
    (s : FixedBitMultitape.Config Q n) (H : C₀.step s=none) (i : Nat) :
    C₀.run i s=s := by
  induction i with
  | zero => rfl
  | succ i IH =>
    have A : C₀.advance s=s := by
      unfold FixedBitMultitape.advance
      rw [H]
      rfl
    rw [FixedBitMultitape.run,A]
    exact IH

private theorem before_live {Q : Type} {n : Nat} (C₀ : FixedBitMultitape Q n)
    (s : FixedBitMultitape.Config Q n) (i j : Nat) (I : i<j)
    (H : C₀.step (C₀.run j s)≠none) : C₀.step (C₀.run i s)≠none := by
  intro E
  have X : C₀.run j s=C₀.run i s := by
    conv_lhs => rw [show j=i+(j-i) by omega,FixedBitMultitape.run_add]
    exact stopped_run C₀ _ E _
  exact H (X.symm ▸ E)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One actual optional machine runs continuously from old C0 startup
through both paid relays. Its six extra tapes are set only at startup.
The final state is C2's literal boot gate, not a C2 product. -/
theorem reached_C2_same_machine :
    ∃ t₀ z t₁ w stop,
      M.run t₀ (lift0 (oldStart payload0))=z ∧ M.run t₁ z=w ∧
      w.2 (engineAddress 2 1 0)=Tape.mk₁ (prepackedField rawC1) ∧
      (machine₂ kpos kgt).run (t₀+t₁+547) (liftSecond (lift0 (oldStart payload0)))=stop ∧
      stop.1=nextStart₂ 2 kpos ∧
      stop.2 (oldAddress (engineAddress 2 2 1))=Tape.mk₁ (bootWire (List.ofFn payload₂)) ∧
      (∀ i, stop.2 (oldAddress (engineAddress 2 2 i))=(oldStart payload₂).2 i) ∧
      (∀ (i : Fin 3) (v : Bool),
        stop.2 (oldAddress (outerAddress 2 (returnOuter7 i v)))=
          repTape (retainedRep (returnOuter7 i v))) ∧
      ∀ v, stop.2 (divisorAddress 2 v)=prepackedWordTape [] (packFixedBlocks 3 [1,2,3,1]) v := by
  obtain ⟨_,t,out,_,_,_,Start,Tag,Projected,Inlet,C2⟩ := joined_C1_exact
  let z := (relayCut kpos kgt).run 328 (lift0 out)
  obtain ⟨u,w,Run,End,Raw,_,Live,Frame⟩ := observed_cold1 z Tag Inlet
  have Up : 0<u := by
    cases u with
    | zero =>
      have Z : z=w := by simpa only [FixedBitMultitape.run] using Run
      rw [← Z,Tag] at End
      cases End
    | succ u => exact Nat.zero_lt_succ _
  have ZLive : M.step z≠none := Live 0 Up
  let K := machine₂ kpos kgt
  let first := lift0 (oldStart payload0)
  have L₀ (i : Nat) (I : i<t+328) : M.step (M.run i first)≠none :=
    before_live M first i (t+328) I (Start.symm ▸ ZLive)
  have Lift₀ : K.run (t+328) (liftSecond first)=liftSecond z :=
    (live_prefix M K liftSecond (fun E => wide_step E) (t+328) first L₀).trans (congrArg liftSecond Start)
  have Lift₁ : K.run u (liftSecond z)=liftSecond w :=
    (live_prefix M K liftSecond (fun E => wide_step E) u z Live).trans (congrArg liftSecond Run)
  have Virgin := (C2 1).trans (originalC2_blank out 1)
  obtain ⟨stop,Second,Ready,Wire,WindowPark,b,Board,Read⟩ :=
    observed_C2_inlet z w Projected Frame End Raw Virgin
  have C2Bank (i : Fin (engineSpan 2)) :
      stop.2 (oldAddress (engineAddress 2 2 i))=(oldStart payload₂).2 i := by
    by_cases I : i=1
    · subst i
      exact Wire
    · rw [WindowPark _ (c2WindowOutside 2 i I),liftSecond_old,
        Frame _ (outside_C1 _ (fun j => engineAddress_ne_of_engine_ne
          (by decide : (1 : Fin 3)≠2) j i)),C2,originalC2_blank,oldStart_other _ I]
  have Keepers (i : Fin 3) (v : Bool) :
      stop.2 (oldAddress (outerAddress 2 (returnOuter7 i v)))=
        repTape (retainedRep (returnOuter7 i v)) := by
    have P := congrFun (congrArg Prod.snd Board) (c2OldSlot7 (returnOuter7 i v))
    change stop.2 (oldAddress (outerAddress 2 (returnOuter7 i v)))=
      repTape (b.get (c2OldSlot7 (returnOuter7 i v))) at P
    rw [replay_second_outer Read] at P
    exact P
  have FKeep (v : Bool) : stop.2 (divisorAddress 2 v)=
      prepackedWordTape [] (packFixedBlocks 3 [1,2,3,1]) v := by
    cases v
    · have P := congrFun (congrArg Prod.snd Board) (25 : Fin 31)
      change stop.2 (divisorAddress 2 false)=repTape (b.get 25) at P
      have W : b.get 25=extraRep₂ 0 :=
        Option.some.inj (congrArg (fun l : List Rep => l[3]?) Read)
      rw [W] at P
      exact P.trans (repWord_tape _ _ _)
    · have P := congrFun (congrArg Prod.snd Board) (26 : Fin 31)
      change stop.2 (divisorAddress 2 true)=repTape (b.get 26) at P
      have W : b.get 26=extraRep₂ 1 :=
        Option.some.inj (congrArg (fun l : List Rep => l[4]?) Read)
      rw [W] at P
      exact P.trans (repWord_tape _ _ _)
  refine ⟨t+328,z,u,w,stop,Start,Run,Raw,?_,Ready,Wire,C2Bank,Keepers,FKeep⟩
  rw [FixedBitMultitape.run_add,FixedBitMultitape.run_add,Lift₀,Lift₁,Second]

end F7Fixture

namespace ColdFinalRelay

open ColdSecondRelay

/-- At startup, two packed returns and one coefficient scratch. All
actual ColdSecondRelay addresses keep their numbers. -/
abbrev tapes₃ (k : Nat) := tapes k+6

private abbrev Place (k : Nat) := ((Fin 3 × Fin (engineSpan k)) ⊕ Fin 23) ⊕ Fin 6

/-- Order: old A, resident FQ, width ruler, field prime, packed A,
packed FQ, and the blank per-coefficient scratch. -/
private def place (k : Nat) : Fin 7 × Bool → Place k
  | (i,v) =>
    match i.val with
    | 0 => .inl (.inr (if v then 17 else 16))
    | 1 => .inl (.inl (2,residentDenseOutputAddress k v))
    | 2 => .inl (.inr (if v then 13 else 12))
    | 3 => .inl (.inr (if v then 5 else 4))
    | 4 => .inr (if v then 1 else 0)
    | 5 => .inr (if v then 3 else 2)
    | _ => .inr (if v then 5 else 4)

private def locate (k : Nat) : Place k → Fin (tapes₃ k)
  | .inl a => oldAddress (oldAddress (canonicalAddress k a))
  | .inr a => ⟨tapes k+a.val, Nat.add_lt_add_left a.isLt (tapes k)⟩

private theorem place_injective (k : Nat) : Function.Injective (place k) := by
  have E (v u : Bool) : residentDenseOutputAddress k v=residentDenseOutputAddress k u ↔ v=u :=
    ⟨fun h => residentDenseOutputAddress_injective k h,congrArg (residentDenseOutputAddress k)⟩
  rintro ⟨i,v⟩ ⟨j,u⟩ H
  fin_cases i <;> fin_cases j <;> cases v <;> cases u <;>
    first | rfl | (simp [place,E] at H)

private theorem locate_injective (k : Nat) : Function.Injective (locate k) := by
  intro i j H
  have V := congrArg Fin.val H
  rcases i with a|a <;> rcases j with b|b
  · have E : canonicalAddress k a=canonicalAddress k b := Fin.ext V
    exact congrArg Sum.inl (canonicalAddress_injective k E)
  · change (canonicalAddress k a).val=tapes k+b.val at V
    have B := (canonicalAddress k a).isLt
    unfold tapes at V
    omega
  · change tapes k+a.val=(canonicalAddress k b).val at V
    have B := (canonicalAddress k b).isLt
    unfold tapes at V
    omega
  · change tapes k+a.val=tapes k+b.val at V
    exact congrArg Sum.inr (Fin.ext (by omega))

def address₃ (k : Nat) (i : Fin 7) (v : Bool) : Fin (tapes₃ k) :=
  locate k (place k (i,v))

private theorem address₃_injective (k : Nat) :
    Function.Injective (fun x : Fin 7 × Bool => address₃ k x.1 x.2) :=
  (locate_injective k).comp (place_injective k)

theorem inputA_address (k : Nat) (v : Bool) :
    address₃ k 0 v=oldAddress (oldAddress (dividendAddress k v)) := by
  cases v <;> rfl

theorem inputFQ_address (k : Nat) (v : Bool) :
    address₃ k 1 v=oldAddress (oldAddress
      (engineAddress k 2 (residentDenseOutputAddress k v))) := rfl

theorem ruler_address (k : Nat) (v : Bool) :
    address₃ k 2 v=oldAddress (oldAddress (loanAddress k .coefficientWidth v)) := by
  cases v <;> rfl

theorem prime_address (k : Nat) (v : Bool) :
    address₃ k 3 v=oldAddress (oldAddress (loanAddress k .primeDivisor v)) := by
  cases v <;> rfl

/-- The extra three ColdSecondRelay input-ownership pairs (F, count,
Q) are outside every final-stage address. -/
theorem address₃_parks_secondLoans (k : Nat) (i : Fin 7) (v : Bool)
    (j : Fin (tapes k)) (older : tapeCount k≤j.val) :
    address₃ k i v≠oldAddress j := by
  intro H
  have V := congrArg Fin.val H
  cases P : place k (i,v) with
  | inl a =>
    change (locate k (place k (i,v))).val=j.val at V
    rw [P] at V
    change (canonicalAddress k a).val=j.val at V
    have L := (canonicalAddress k a).isLt
    omega
  | inr a =>
    change (locate k (place k (i,v))).val=j.val at V
    rw [P] at V
    change tapes k+a.val=j.val at V
    have L := j.isLt
    omega

private def pairs (m : Nat) : Fin (m*2) ≃ Fin m × Bool :=
  (finProdFinEquiv (m:=m) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def mapped {m : Nat} (k : Nat) (f : Fin m ↪ Fin 7) :
    ResidentTapeLanes (m*2) (tapes₃ k) :=
  macStaticLanes (fun j => address₃ k (f (pairs m j).1) (pairs m j).2) (by
    intro i j H
    have E : (f (pairs m i).1,(pairs m i).2)=(f (pairs m j).1,(pairs m j).2) :=
      address₃_injective k H
    apply (pairs m).injective
    have S : (pairs m i).2=(pairs m j).2 := congrArg (fun z : Fin 7 × Bool => z.2) E
    exact Prod.ext (f.injective (congrArg Prod.fst E)) S)

private def frameRole (fq : Bool) : Fin 3 ↪ Fin 7 where
  toFun := if fq then ![1,2,5] else ![0,2,4]
  inj' := by cases fq <;> decide

private def finalSubRole : Fin 4 ↪ Fin 7 :=
  ⟨![4,5,3,6],by decide⟩

def frameLanes₃ (k : Nat) (fq : Bool) : ResidentTapeLanes 6 (tapes₃ k) :=
  mapped k (frameRole fq)

def subLanes₃ (k : Nat) : ResidentTapeLanes 8 (tapes₃ k) :=
  mapped k finalSubRole

theorem frameAddress₃ (k : Nat) (fq : Bool) (i : Fin 3) (v : Bool) :
    (frameLanes₃ k fq).address (seedPort i v)=address₃ k (frameRole fq i) v := by
  have E : pairs 3 (seedPort i v)=(i,v) := (pairs 3).apply_symm_apply (i,v)
  change address₃ k (frameRole fq (pairs 3 (seedPort i v)).1) (pairs 3 (seedPort i v)).2=_
  rw [E]

theorem subAddress₃ (k : Nat) (i : Fin 4) (v : Bool) :
    (subLanes₃ k).address (coldSubPort i v)=address₃ k (finalSubRole i) v := by
  have E : pairs 4 (coldSubPort i v)=(i,v) := (pairs 4).apply_symm_apply (i,v)
  change address₃ k (finalSubRole (pairs 4 (coldSubPort i v)).1) (pairs 4 (coldSubPort i v)).2=_
  rw [E]

def outputAddress₃ (k : Nat) (v : Bool) : Fin (tapes₃ k) := address₃ k 4 v

private def priorLanes₃ (k : Nat) : ResidentTapeLanes (tapes k) (tapes₃ k) :=
  macStaticLanes (@oldAddress (tapes k)) (fun _ _ H => Fin.ext (congrArg (fun a : Fin (tapes₃ k) => a.val) H))

abbrev SubTrim₃ := ColdPackedSubPhase ⊕ PublicHigherDerivativeTrim.Phase
abbrev Return₃ := Unit ⊕ ((Bool × FramingPhase) ⊕ SubTrim₃)
abbrev Phase₃ (k : Nat) (hk : 0<k) := Phase₂ k hk ⊕ Return₃

def afterC2 (k : Nat) (hk : 0<k) : Phase₂ k hk :=
  .inr (.inr (.inr .done))

def start₃ (k : Nat) (hk : 0<k) : Phase₃ k hk := .inl (start₂ k hk)

/-- Allocate the extra tapes before the first product. No returned
configuration is ever reconstructed by this constructor. -/
def initialBank₃ (k : Nat) (b : Fin (tapes k) → Tape Bool) : Fin (tapes₃ k) → Tape Bool :=
  fun i => if h : i.val<tapes k then b ⟨i.val,h⟩ else Tape.mk₁ []

private def backA₃ {hk : 0<k} : Phase₃ k hk := .inr (.inl ())
/-- Number the seven final roles independently of k and of the old
board size; order inside each pair is occupancy, then data. -/
def returnNumber₃ : Fin 14 ≃ Fin 7 × Bool := pairs 7

def returnPort₃ (i : Fin 7) (v : Bool) : Fin 14 := returnNumber₃.symm (i,v)

def returnLanes₃ (k : Nat) : ResidentTapeLanes 14 (tapes₃ k) :=
  macStaticLanes (fun j => address₃ k (returnNumber₃ j).1 (returnNumber₃ j).2) (by
    intro i j H
    exact returnNumber₃.injective (address₃_injective k H))

theorem returnKeepsSecondLoans₃ (k : Nat) (j : Fin (tapes k))
    (H : tapeCount k≤j.val) : (returnLanes₃ k).select (oldAddress j)=none := by
  cases E : (returnLanes₃ k).select (oldAddress j) with
  | none => rfl
  | some i =>
    have B := (returnLanes₃ k).exactSelect (oldAddress j) i E
    exact (address₃_parks_secondLoans k (returnNumber₃ i).1 (returnNumber₃ i).2 j H B).elim

theorem returnLaneAt₃ (k : Nat) (i : Fin 7) (v : Bool) :
    (returnLanes₃ k).address (returnPort₃ i v)=address₃ k i v := by
  change address₃ k (pairs 7 (returnPort₃ i v)).1 (pairs 7 (returnPort₃ i v)).2=_
  rw [show pairs 7 (returnPort₃ i v)=(i,v) from (pairs 7).apply_symm_apply _]

private def returnLocalLanes₃ {m : Nat} (f : Fin m ↪ Fin 7) :
    ResidentTapeLanes (m*2) 14 :=
  macStaticLanes (fun j => returnPort₃ (f (pairs m j).1) (pairs m j).2) (by
    intro i j H
    have E : (f (pairs m i).1,(pairs m i).2)=(f (pairs m j).1,(pairs m j).2) :=
      (pairs 7).symm.injective H
    apply (pairs m).injective
    have S : (pairs m i).2=(pairs m j).2 := congrArg (fun z : Fin 7 × Bool => z.2) E
    exact Prod.ext (f.injective (congrArg Prod.fst E)) S)

/-- The actual return row table, shared by the mounted controller and
the local replay. No phase clock or tape model has changed. -/
def returnLocal₃ : FixedBitMultitape Return₃ 14 :=
  let frame (fq : Bool) := residentTapeMachine (returnLocalLanes₃ (frameRole fq)) denseMACFrame
  let back := coldPackedSubtractTrim (returnLocalLanes₃ finalSubRole)
  { controlFinite := by
      let : Finite FramingPhase := denseMACFrame.controlFinite
      let : Finite SubTrim₃ := back.controlFinite
      infer_instance
    transition := fun q h =>
      match q with
      | .inl () =>
        let a := returnPort₃ 0
        if h (a false) then some (.inl (),movePair h (hold h) a .left)
        else if h (a true) then none
        else some (.inr (.inl (false,.start)),movePair h (hold h) a .right)
      | .inr (.inl (fq,s)) =>
        match (frame fq).transition s h with
        | some (q,row) => some (.inr (.inl (fq,q)),row)
        | none =>
          match s with
          | .outputBack =>
            some (if fq then .inr (.inr (.inl .probe))
                  else .inr (.inl (true,.start)),hold h)
          | _ => none
      | .inr (.inr s) =>
        (back.transition s h).map fun (q,row) => (.inr (.inr q),row) }

/-- After an actual C2 source halt, rewind the retained A, frame the
two real words, subtract and trim on the fixed board. C2's escaped
answer is left parked; its own paid drain restored the resident pair. -/
def machine₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (Phase₃ k hk) (tapes₃ k) :=
  let prior := residentTapeMachine (priorLanes₃ k) (machine₂ hk Hk)
  let suffix := residentTapeMachine (returnLanes₃ k) returnLocal₃
  { controlFinite := by
      let : Finite (Phase₂ k hk) := prior.controlFinite
      let : Finite Return₃ := returnLocal₃.controlFinite
      infer_instance
    transition := fun q h =>
      match q with
      | .inl a =>
        match prior.transition a h with
        | some (s,row) => some (.inl s,row)
        | none =>
          match a with
          | .inr (.inr (.inr .done)) => some (backA₃,hold h)
          | _ => none
      | .inr s => (suffix.transition s h).map fun (q,row) => (.inr q,row) }

theorem afterC2_admits₃ {k : Nat} (hk : 0<k) (Hk : 1<k) (h : Fin (tapes₃ k) → Bool) :
    (machine₃ hk Hk).transition (.inl (afterC2 k hk)) h=some (backA₃,hold h) := rfl

private theorem priorResidentStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)}
    (E : (residentTapeMachine (priorLanes₃ k) (machine₂ hk Hk)).step s=some t) :
    (machine₃ hk Hk).step (.inl s.1,s.2)=some (.inl t.1,t.2) := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  let A := residentTapeMachine (priorLanes₃ k) (machine₂ hk Hk)
  change (A.transition q h).map _=some t at E
  cases V : A.transition q h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨r,row⟩
    rw [V] at E
    cases E
    change ((machine₃ hk Hk).transition (.inl q) h).map _=_
    have D : (residentTapeMachine (priorLanes₃ k) (machine₂ hk Hk)).transition q h=
        some (r,row) := V
    simp only [machine₃,D]
    rfl

/-- Transport only an earlier live prefix on the actual expanded board.
    The original left phase and every tail head are retained; in
    particular the later C2-halt dispatch is not a transition here. -/
private theorem priorPrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)) (n : Nat)
    (Live : ∀ i < n, (machine₂ hk Hk).step
      ((machine₂ hk Hk).run i (residentTapeView (priorLanes₃ k) s))≠none) :
    ∃ z : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k),
      (machine₃ hk Hk).run n (.inl s.1,s.2)=(.inl z.1,z.2) ∧
      (∀ j < n, (machine₃ hk Hk).step
        ((machine₃ hk Hk).run j (.inl s.1,s.2))≠none) ∧
      residentTapeView (priorLanes₃ k) z=
        (machine₂ hk Hk).run n (residentTapeView (priorLanes₃ k) s) ∧
      (∀ j : Fin (tapes k), z.2 (oldAddress j)=
        ((machine₂ hk Hk).run n (residentTapeView (priorLanes₃ k) s)).2 j) ∧
      ∀ j : Fin (tapes₃ k), tapes k≤j.val → z.2 j=s.2 j := by
  let O := machine₂ hk Hk
  let A := residentTapeMachine (priorLanes₃ k) O
  let M := machine₃ hk Hk
  let emb : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k) →
      FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) := fun u => (.inl u.1,u.2)
  have V (j : Nat) : residentTapeView (priorLanes₃ k) (A.run j s)=
      O.run j (residentTapeView (priorLanes₃ k) s) :=
    (residentTapeRun (priorLanes₃ k) O s j).1
  have Idle (u : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)) :
      A.step u=none ↔ O.step (residentTapeView (priorLanes₃ k) u)=none := by
    simp only [A,FixedBitMultitape.step,residentTapeMachine,residentTapeView]
    cases O.transition u.1 (fun j => (u.2 ((priorLanes₃ k).address j)).head) <;> simp
  have Alive (j : Nat) (J : j < n) : A.step (A.run j s)≠none := by
    intro N
    have H := (Idle _).1 N
    rw [V] at H
    exact Live j J H
  have P (j : Nat) (J : j ≤ n) : M.run j (emb s)=emb (A.run j s) :=
    live_prefix A M emb (fun E => priorResidentStep₃ hk Hk E)
      j s (fun q H => Alive q (lt_of_lt_of_le H J))
  refine ⟨A.run n s,P n le_rfl,?_,V n,?_,?_⟩
  · intro j J
    change M.step (M.run j (emb s))≠none
    rw [P j (Nat.le_of_lt J)]
    cases E : A.step (A.run j s) with
    | none => exact (Alive j J E).elim
    | some t =>
      change M.step (.inl (A.run j s).1,(A.run j s).2)≠none
      rw [priorResidentStep₃ hk Hk E]
      exact Option.some_ne_none _
  · intro j
    exact congrFun (congrArg Prod.snd (V n)) j
  · intro j H
    exact (residentTapeRun (priorLanes₃ k) O s n).2 j (by
      cases E : (priorLanes₃ k).select j with
      | none => rfl
      | some i =>
        have X := (priorLanes₃ k).exactSelect j i E
        have Y := congrArg Fin.val X
        change i.val=j.val at Y
        have I := i.isLt
        omega)

/-- Proof-side observation only. A live trim .tail is not an output,
nor is a blocked earlier work phase. Blank output is allowed. -/
def returnedResidue₃ {k : Nat} {hk : 0<k} (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k)) :
    Option (Bool → Tape Bool) :=
  match s.1 with
  | .inr (.inr (.inr (.inr .tail))) | .inr (.inr (.inr (.inr .done))) =>
    if ((machine₃ hk Hk).step s).isNone then some (fun v => s.2 (outputAddress₃ k v)) else none
  | _ => none

private def finalIn₃ {k : Nat} {hk : 0<k} :
    FixedBitMultitape.Config Return₃ (tapes₃ k) →
      FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) :=
  fun s => (.inr s.1,s.2)

private theorem finalStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config Return₃ (tapes₃ k)) :
    (machine₃ hk Hk).step (finalIn₃ s)=
      ((residentTapeMachine (returnLanes₃ k) returnLocal₃).step s).map finalIn₃ := by
  simp only [FixedBitMultitape.step,finalIn₃,machine₃,Option.map_map]
  rfl

private theorem finalHalt₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config Return₃ (tapes₃ k)) :
    ((machine₃ hk Hk).step (finalIn₃ s)).isNone =
      (returnLocal₃.step (residentTapeView (returnLanes₃ k) s)).isNone := by
  rw [finalStep₃]
  rcases s with ⟨q,b⟩
  simp only [FixedBitMultitape.step,residentTapeView,residentTapeMachine,Option.map_map]
  cases returnLocal₃.transition q (fun i => (b ((returnLanes₃ k).address i)).head) <;> rfl

private theorem finalRun₃ {k : Nat} (hk : 0<k) (Hk : 1<k) (j : Nat)
    (s : FixedBitMultitape.Config Return₃ (tapes₃ k)) :
    (machine₃ hk Hk).run j (finalIn₃ s)=
      finalIn₃ ((residentTapeMachine (returnLanes₃ k) returnLocal₃).run j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    cases E : (residentTapeMachine (returnLanes₃ k) returnLocal₃).step s <;>
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,finalStep₃,E,
        Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,ih]

private def returnFrameTag₃ (fq : Bool) (q : FramingPhase) : Return₃ :=
  .inr (.inl (fq,q))

private def returnFrontLive₃ (i : Nat)
    (s t : FixedBitMultitape.Config Return₃ 14) : Prop :=
  returnLocal₃.run i s=t ∧ ∀ j < i, returnLocal₃.step (returnLocal₃.run j s)≠none

private theorem returnFrontOne₃ {s t : FixedBitMultitape.Config Return₃ 14}
    (E : returnLocal₃.step s=some t) : returnFrontLive₃ 1 s t := by
  refine ⟨by simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some],?_⟩
  intro j J
  obtain rfl := Nat.lt_one_iff.mp J
  change returnLocal₃.step s≠none
  rw [E]
  exact Option.some_ne_none _

private theorem returnFrontJoin₃ {i j : Nat} {s t u : FixedBitMultitape.Config Return₃ 14}
    (A : returnFrontLive₃ i s t) (B : returnFrontLive₃ j t u) :
    returnFrontLive₃ (i+j) s u := by
  refine ⟨by rw [FixedBitMultitape.run_add,A.1]; exact B.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact A.2 l H
  · have K : l-i < j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,A.1]
    exact B.2 _ K

private def returnMoveA₃ (b : Fin 14 → Tape Bool) (d : Dir) : Fin 14 → Tape Bool :=
  let h := fun j => (b j).head
  fun j => recordApply (movePair h (hold h) (returnPort₃ 0) d j) (b j)

private theorem returnMoveA_at₃ (b : Fin 14 → Tape Bool) (d : Dir) (v : Bool) :
    returnMoveA₃ b d (returnPort₃ 0 v)=(b (returnPort₃ 0 v)).move d := by
  have H : returnPort₃ 0 false≠returnPort₃ 0 true := by decide
  cases v <;> simp [returnMoveA₃,movePair,keepMove,put,recordApply,Tape.write_self,H]

private theorem returnMoveA_off₃ (b : Fin 14 → Tape Bool) (d : Dir) (j : Fin 14)
    (J : ∀ v, j≠returnPort₃ 0 v) : returnMoveA₃ b d j=b j := by
  simp [returnMoveA₃,movePair,keepMove,put,hold,recordApply,Tape.write_self,J]

/-- Rewind the actually parked old A, including its genuine blank-left
    probe and return-right row. No packed framing is performed here. -/
private theorem returnBackA_exact₃ (b : Fin 14 → Tape Bool) (p r : List Bool)
    (A : ∀ v, b (returnPort₃ 0 v)=(prepackedWordTape p r v).move .left) :
    ∃ z, returnFrontLive₃ (p.length+1) (.inl (),b) (returnFrameTag₃ false .start,z) ∧
      (∀ v, z (returnPort₃ 0 v)=prepackedWordTape [] (p.reverse++r) v) ∧
      (∀ j, (∀ v, j≠returnPort₃ 0 v) → z j=b j) := by
  induction p generalizing b r with
  | nil =>
    let h := fun j => (b j).head
    have O (v : Bool) : h (returnPort₃ 0 v)=false := by
      change (b (returnPort₃ 0 v)).head=false
      rw [A]
      cases v <;> rfl
    have E : returnLocal₃.step (.inl (),b)=
        some (returnFrameTag₃ false .start,returnMoveA₃ b .right) := by
      change (returnLocal₃.transition (.inl ()) h).map _=_
      simp only [returnLocal₃,O,Bool.false_eq_true,ite_false]
      rfl
    refine ⟨_,returnFrontOne₃ E,?_,returnMoveA_off₃ b .right⟩
    intro v
    rw [returnMoveA_at₃,A,Tape.move_left_right,List.reverse_nil,List.nil_append]
  | cons x p ih =>
    let h := fun j => (b j).head
    have O : h (returnPort₃ 0 false)=true := by
      change (b (returnPort₃ 0 false)).head=true
      rw [A,recordWordLeft,recordWordHead]
      rfl
    have E : returnLocal₃.step (.inl (),b)=some (.inl (),returnMoveA₃ b .left) := by
      change (returnLocal₃.transition (.inl ()) h).map _=_
      simp only [returnLocal₃,O,ite_true]
      rfl
    have X (v : Bool) : returnMoveA₃ b .left (returnPort₃ 0 v)=
        (prepackedWordTape p (x::r) v).move .left := by
      rw [returnMoveA_at₃,A,recordWordLeft]
    obtain ⟨z,R,U,F⟩ := ih (returnMoveA₃ b .left) (x::r) X
    refine ⟨z,?_,?_,fun j J => (F j J).trans (returnMoveA_off₃ b .left j J)⟩
    · have K : 1+(p.length+1)=(x::p).length+1 := by
        simp only [List.length_cons]
        omega
      rw [← K]
      exact returnFrontJoin₃ (returnFrontOne₃ E) R
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using U

private theorem localFrameAddress₃ (fq : Bool) (i : Fin 3) (v : Bool) :
    (returnLocalLanes₃ (frameRole fq)).address (seedPort i v)=returnPort₃ (frameRole fq i) v := by
  have E : pairs 3 (seedPort i v)=(i,v) := (pairs 3).apply_symm_apply (i,v)
  change returnPort₃ (frameRole fq (pairs 3 (seedPort i v)).1) (pairs 3 (seedPort i v)).2=_
  rw [E]

private theorem localFrameOther₃ (fq : Bool) (i : Fin 7) (v : Bool)
    (I : ∀ j, i≠frameRole fq j) :
    (returnLocalLanes₃ (frameRole fq)).select (returnPort₃ i v)=none := by
  cases R : (returnLocalLanes₃ (frameRole fq)).select (returnPort₃ i v) with
  | none => rfl
  | some a =>
    have H := (returnLocalLanes₃ (frameRole fq)).exactSelect _ _ R
    rw [← (pairs 3).symm_apply_apply a] at H
    change (returnLocalLanes₃ (frameRole fq)).address (seedPort (pairs 3 a).1 (pairs 3 a).2)=_ at H
    rw [localFrameAddress₃] at H
    exact (I _ (congrArg Prod.fst ((pairs 7).symm.injective H)).symm).elim

private theorem returnFrameStep₃ (fq : Bool)
    {s t : FixedBitMultitape.Config FramingPhase 14}
    (E : (residentTapeMachine (returnLocalLanes₃ (frameRole fq)) denseMACFrame).step s=some t) :
    returnLocal₃.step (returnFrameTag₃ fq s.1,s.2)=some (returnFrameTag₃ fq t.1,t.2) := by
  rcases s with ⟨q,b⟩
  let L := residentTapeMachine (returnLocalLanes₃ (frameRole fq)) denseMACFrame
  let h := fun j => (b j).head
  change (L.transition q h).map _=some t at E
  cases V : L.transition q h with
  | none => rw [V] at E; cases E
  | some a =>
    rcases a with ⟨u,row⟩
    rw [V] at E
    cases E
    change (returnLocal₃.transition (returnFrameTag₃ fq q) h).map _=_
    have V' : (residentTapeMachine (returnLocalLanes₃ (frameRole fq)) denseMACFrame).transition q h=some (u,row) := V
    simp only [returnLocal₃,returnFrameTag₃,V']
    rfl

/-- Observe the original framer's first source stop and transport only
    its real live rows. Its final right fence is not a caller halt. -/
private theorem returnFrameTail₃ (fq : Bool) (b : Fin 14 → Tape Bool) (n : Nat)
    (ws : List (List Bool)) (r : List Bool) (W : r.length=n) (Pos : 0<n)
    (Each : ∀ bits ∈ ws, bits.length=n)
    (A : ∀ v, b (returnPort₃ (frameRole fq 0) v)=prepackedWordTape [] ws.flatten v)
    (Width : ∀ v, b (returnPort₃ (frameRole fq 1) v)=prepackedWordTape [] r v)
    (Blank : ∀ v, b (returnPort₃ (frameRole fq 2) v)=Tape.mk₁ []) :
    ∃ (i : Nat) (z : Fin 14 → Tape Bool), i≤(2*n+4)*ws.length+1 ∧
      returnFrontLive₃ i (returnFrameTag₃ fq .start,b) (returnFrameTag₃ fq .outputBack,z) ∧
      (∀ v, z (returnPort₃ (frameRole fq 0) v)=prepackedWordTape ws.flatten.reverse [] v) ∧
      (∀ v, z (returnPort₃ (frameRole fq 1) v)=prepackedWordTape [] r v) ∧
      (∀ v, z (returnPort₃ (frameRole fq 2) v)=macPackedTape ⟨(framedWords ws).reverse,[]⟩ v) ∧
      (∀ j, (returnLocalLanes₃ (frameRole fq)).select j=none → z j=b j) := by
  let P := returnLocalLanes₃ (frameRole fq)
  let L := residentTapeMachine P denseMACFrame
  let s : FixedBitMultitape.Config FramingPhase 14 := (.start,b)
  let ticks := (2*n+4)*ws.length+1
  let z := L.run ticks s
  obtain ⟨Tag,View,Keep⟩ := mountedDenseMACFrameTail P b n ws r W Pos Each (by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [← (pairs 3).symm_apply_apply j]
    generalize pairs 3 j=w
    rcases w with ⟨i,v⟩
    change b (P.address (seedPort i v))=_
    rw [localFrameAddress₃]
    fin_cases i <;> cases v
    · exact (A false).trans (prepackedWordTape_eq _ _ _)
    · exact (A true).trans (prepackedWordTape_eq _ _ _)
    · exact (Width false).trans (prepackedWordTape_eq _ _ _)
    · exact (Width true).trans (prepackedWordTape_eq _ _ _)
    · exact Blank false
    · exact Blank true)
  change z.1=.outputBack at Tag
  have Stop : L.step z=none := by
    simp only [L,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACFrame,Option.map_none]
  obtain ⟨i,I,J⟩ := FixedBitMultitape.runToHalt_of_run L s ticks Stop
  obtain ⟨R,_,Live⟩ := FixedBitMultitape.runToHalt_spec L s ticks i z J
  let emb : FixedBitMultitape.Config FramingPhase 14 → FixedBitMultitape.Config Return₃ 14 :=
    fun t => (returnFrameTag₃ fq t.1,t.2)
  have Pfx (j : Nat) (B : j ≤ i) : returnLocal₃.run j (emb s)=emb (L.run j s) :=
    live_prefix L returnLocal₃ emb (fun E => returnFrameStep₃ fq E) j s
      (fun p H => Live p (lt_of_lt_of_le H B))
  refine ⟨i,z.2,I,⟨?_,?_⟩,?_,?_,?_,Keep⟩
  · rw [show (returnFrameTag₃ fq .start,b)=emb s from rfl,Pfx i le_rfl,R]
    have Z : z=(.outputBack,z.2) := Prod.ext Tag rfl
    exact congrArg emb Z
  · intro j J
    change returnLocal₃.step (returnLocal₃.run j (emb s))≠none
    rw [Pfx j (Nat.le_of_lt J)]
    cases E : L.step (L.run j s) with
    | none => exact (Live j J E).elim
    | some t =>
      change returnLocal₃.step (returnFrameTag₃ fq (L.run j s).1,(L.run j s).2)≠none
      rw [returnFrameStep₃ fq E]
      exact Option.some_ne_none _
  · intro v
    have H := congrFun (congrArg Prod.snd View) (seedPort 0 v)
    change z.2 ((returnLocalLanes₃ (frameRole fq)).address (seedPort 0 v))=_ at H
    rw [localFrameAddress₃] at H
    cases v
    · exact H.trans (prepackedWordTape_eq _ _ _).symm
    · exact H.trans (prepackedWordTape_eq _ _ _).symm
  · intro v
    have H := congrFun (congrArg Prod.snd View) (seedPort 1 v)
    change z.2 ((returnLocalLanes₃ (frameRole fq)).address (seedPort 1 v))=_ at H
    rw [localFrameAddress₃] at H
    cases v
    · exact H.trans (prepackedWordTape_eq _ _ _).symm
    · exact H.trans (prepackedWordTape_eq _ _ _).symm
  · intro v
    have H := congrFun (congrArg Prod.snd View) (seedPort 2 v)
    change z.2 ((returnLocalLanes₃ (frameRole fq)).address (seedPort 2 v))=_ at H
    rw [localFrameAddress₃] at H
    cases v <;> exact H


private def returnFrameExit₃ (fq : Bool) : Return₃ :=
  if fq then .inr (.inr (.inl .probe)) else returnFrameTag₃ true .start

private theorem returnFrameExitStep₃ (fq : Bool) (b : Fin 14 → Tape Bool) :
    returnLocal₃.step (returnFrameTag₃ fq .outputBack,b)=some (returnFrameExit₃ fq,b) := by
  change some (returnFrameExit₃ fq,fun j => (b j).write (b j).head)=_
  rw [funext fun j => Tape.write_self (b j)]

/-- Rewind and frame the two actually retained words. Both stationary
    caller switches are paid; the subtraction probe itself is not. -/
private theorem returnFront_exact₃ (b : Fin 14 → Tape Bool)
    (low high ruler : List Bool) (n : Nat) (aws fs : List (List Bool))
    (W : ruler.length=n) (Pos : 0<n)
    (LA : ∀ x ∈ aws, x.length=n) (LF : ∀ x ∈ fs, x.length=n)
    (AL : aws.flatten=low++high)
    (A : ∀ v, b (returnPort₃ 0 v)=(prepackedWordTape low.reverse high v).move .left)
    (F : ∀ v, b (returnPort₃ 1 v)=prepackedWordTape [] fs.flatten v)
    (Width : ∀ v, b (returnPort₃ 2 v)=prepackedWordTape [] ruler v)
    (BlankA : ∀ v, b (returnPort₃ 4 v)=Tape.mk₁ []) (BlankF : ∀ v, b (returnPort₃ 5 v)=Tape.mk₁ []) :
    ∃ (a f : Nat) (z : Fin 14 → Tape Bool),
      a≤(2*n+4)*aws.length+1 ∧ f≤(2*n+4)*fs.length+1 ∧
      returnFrontLive₃ (low.length+1+a+1+f+1) (.inl (),b) (.inr (.inr (.inl .probe)),z) ∧
      (∀ v, z (returnPort₃ 0 v)=prepackedWordTape aws.flatten.reverse [] v) ∧
      (∀ v, z (returnPort₃ 1 v)=prepackedWordTape fs.flatten.reverse [] v) ∧
      (∀ v, z (returnPort₃ 2 v)=b (returnPort₃ 2 v)) ∧
      (∀ v, z (returnPort₃ 3 v)=b (returnPort₃ 3 v)) ∧
      (∀ v, z (returnPort₃ 4 v)=macPackedTape ⟨(framedWords aws).reverse,[]⟩ v) ∧
      (∀ v, z (returnPort₃ 5 v)=macPackedTape ⟨(framedWords fs).reverse,[]⟩ v) ∧
      (∀ v, z (returnPort₃ 6 v)=b (returnPort₃ 6 v)) := by
  obtain ⟨c,Back,Ahead,Pc⟩ := returnBackA_exact₃ b low.reverse high A
  have Park0 (i : Fin 7) (I : i≠0) (v : Bool) : c (returnPort₃ i v)=b (returnPort₃ i v) :=
    Pc _ fun _ E => I (congrArg Prod.fst ((pairs 7).symm.injective E))
  have C : ∀ v, c (returnPort₃ 0 v)=prepackedWordTape [] aws.flatten v := by
    intro v
    simpa only [List.reverse_reverse,AL] using Ahead v
  obtain ⟨a,u,AB,AR,As,Ru,Au,Pu⟩ := returnFrameTail₃ false c n aws ruler W Pos LA
    C (fun v => (Park0 2 (by decide) v).trans (Width v))
    (fun v => (Park0 4 (by decide) v).trans (BlankA v))
  have ParkA (i : Fin 7) (I : ∀ j, i≠frameRole false j) (v : Bool) :
      u (returnPort₃ i v)=c (returnPort₃ i v) :=
    Pu _ (localFrameOther₃ false i v I)
  have UF (v : Bool) : u (returnPort₃ 1 v)=prepackedWordTape [] fs.flatten v :=
    (ParkA 1 (by intro j; fin_cases j <;> decide) v).trans ((Park0 1 (by decide) v).trans (F v))
  have UB (v : Bool) : u (returnPort₃ 5 v)=Tape.mk₁ [] :=
    (ParkA 5 (by intro j; fin_cases j <;> decide) v).trans ((Park0 5 (by decide) v).trans (BlankF v))
  obtain ⟨f,z,FB,FR,Fs,Rz,Fz,Pz⟩ := returnFrameTail₃ true u n fs ruler W Pos LF UF Ru UB
  have ParkF (i : Fin 7) (I : ∀ j, i≠frameRole true j) (v : Bool) :
      z (returnPort₃ i v)=u (returnPort₃ i v) :=
    Pz _ (localFrameOther₃ true i v I)
  have C₁ := returnFrontJoin₃ (returnFrontOne₃ (returnFrameExitStep₃ false u)) FR
  have C₂ := returnFrontJoin₃ (returnFrontJoin₃ Back AR) C₁
  refine ⟨a,f,z,AB,FB,?_,?_,Fs,?_,?_,?_,Fz,?_⟩
  · simpa only [List.length_reverse,Nat.add_assoc,returnFrameExit₃,ite_true] using
      returnFrontJoin₃ C₂ (returnFrontOne₃ (returnFrameExitStep₃ true z))
  · intro v
    exact (ParkF 0 (by intro j; fin_cases j <;> decide) v).trans (As v)
  · intro v
    exact (Rz v).trans (Width v).symm
  · intro v
    exact (ParkF 3 (by intro j; fin_cases j <;> decide) v).trans
      ((ParkA 3 (by intro j; fin_cases j <;> decide) v).trans (Park0 3 (by decide) v))
  · intro v
    exact (ParkF 4 (by intro j; fin_cases j <;> decide) v).trans (Au v)
  · intro v
    exact (ParkF 6 (by intro j; fin_cases j <;> decide) v).trans
      ((ParkA 6 (by intro j; fin_cases j <;> decide) v).trans (Park0 6 (by decide) v))

/-- The measured local prefix is on the physical mounted bank. The
    original C2 dispatch is a single additional stationary row. -/
private theorem mountedReturnPrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k) → Tape Bool) {n : Nat} {t : FixedBitMultitape.Config Return₃ 14}
    (A : returnFrontLive₃ n (residentTapeView (returnLanes₃ k) (.inl (),b)) t) :
    ∃ z : Fin (tapes₃ k) → Tape Bool,
      (machine₃ hk Hk).run (n+1) (.inl (afterC2 k hk),b)=(.inr t.1,z) ∧
      (∀ j < n+1, (machine₃ hk Hk).step
        ((machine₃ hk Hk).run j (.inl (afterC2 k hk),b))≠none) ∧
      residentTapeView (returnLanes₃ k) (t.1,z)=t ∧
      ∀ a, (returnLanes₃ k).select a=none → z a=b a := by
  let M := machine₃ hk Hk
  let P := residentTapeMachine (returnLanes₃ k) returnLocal₃
  let s : FixedBitMultitape.Config Return₃ (tapes₃ k) := (.inl (),b)
  let start : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) := (.inl (afterC2 k hk),b)
  let z := P.run n s
  have Gate : M.step start=some (finalIn₃ s) := by
    change (machine₃ hk Hk).step (.inl (afterC2 k hk),b)=_
    simp only [FixedBitMultitape.step,afterC2_admits₃,Option.map_some]
    refine congrArg some (Prod.ext rfl (funext fun j => ?_))
    exact Tape.write_self _
  have Run (j : Nat) : M.run (j+1) start=finalIn₃ (P.run j s) := by
    rw [FixedBitMultitape.run,FixedBitMultitape.advance,Gate,Option.getD_some]
    exact finalRun₃ hk Hk j s
  have V (j : Nat) : residentTapeView (returnLanes₃ k) (P.run j s)=
      returnLocal₃.run j (residentTapeView (returnLanes₃ k) s) :=
    (residentTapeRun (returnLanes₃ k) returnLocal₃ s j).1
  have Z : residentTapeView (returnLanes₃ k) z=t := (V n).trans A.1
  have Tag : z.1=t.1 := congrArg Prod.fst Z
  refine ⟨z.2,?_,?_,?_,(residentTapeRun (returnLanes₃ k) returnLocal₃ s n).2⟩
  · rw [show (machine₃ hk Hk).run (n+1) (.inl (afterC2 k hk),b)=M.run (n+1) start from rfl,Run]
    exact congrArg (fun q => ((Sum.inr q : Phase₃ k hk),z.2)) Tag
  · intro j J
    cases j with
    | zero =>
      change M.step start≠none
      rw [Gate]
      exact Option.some_ne_none _
    | succ i =>
      change M.step (M.run (i+1) start)≠none
      rw [Run]
      intro E
      have N : returnLocal₃.step
          (returnLocal₃.run i (residentTapeView (returnLanes₃ k) s))=none := by
        apply Option.isNone_iff_eq_none.mp
        rw [←V,←finalHalt₃ hk Hk]
        change (M.step (finalIn₃ (P.run i s))).isNone=true
        rw [E]
        rfl
      exact A.2 i (by omega) N
  · rw [←Tag]
    exact Z

/-- Lift a first halt of the exact small return table to the original
board, starting immediately at its actual C2 terminal control. The
only extra transition is the original stationary C2 dispatch gate. -/
theorem mountedAfterC2₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k) → Tape Bool) (n : Nat)
    (out : FixedBitMultitape.Config Return₃ 14)
    (L : returnLocal₃.runToHalt n
      (residentTapeView (returnLanes₃ k) (.inl (),b))=some (n,out)) :
    ∃ b' : Fin (tapes₃ k) → Tape Bool,
      (machine₃ hk Hk).runToHalt (n+1) (.inl (afterC2 k hk),b)=
        some (n+1,(.inr out.1,b')) ∧
      residentTapeView (returnLanes₃ k) (out.1,b')=out ∧
      ∀ a, (returnLanes₃ k).select a=none → b' a=b a := by
  let M := machine₃ hk Hk
  let P := residentTapeMachine (returnLanes₃ k) returnLocal₃
  let s : FixedBitMultitape.Config Return₃ (tapes₃ k) := (.inl (),b)
  let start : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) :=
    (.inl (afterC2 k hk),b)
  let z := P.run n s
  obtain ⟨R,Stop,Live⟩ := returnLocal₃.runToHalt_spec _ _ _ _ L
  have GateStep : M.step start=some (finalIn₃ s) := by
    change (machine₃ hk Hk).step (.inl (afterC2 k hk),b)=_
    simp only [FixedBitMultitape.step,afterC2_admits₃,Option.map_some]
    refine congrArg some (Prod.ext rfl (funext fun j => ?_))
    exact Tape.write_self _
  have Run (j : Nat) : M.run (j+1) start=finalIn₃ (P.run j s) := by
    rw [FixedBitMultitape.run,FixedBitMultitape.advance,GateStep,Option.getD_some]
    exact finalRun₃ hk Hk j s
  have V (j : Nat) : residentTapeView (returnLanes₃ k) (P.run j s)=
      returnLocal₃.run j (residentTapeView (returnLanes₃ k) s) :=
    (residentTapeRun (returnLanes₃ k) returnLocal₃ s j).1
  have Z : residentTapeView (returnLanes₃ k) z=out := (V n).trans R
  have End : M.step (finalIn₃ z)=none := by
    apply Option.isNone_iff_eq_none.mp
    change ((machine₃ hk Hk).step (finalIn₃ z)).isNone=true
    rw [finalHalt₃,Z,Stop]
    rfl
  obtain ⟨j,J,E⟩ := M.runToHalt_of_run start (n+1) (by rw [Run]; exact End)
  have Exact : j=n+1 := by
    by_contra Ne
    have Small : j<n+1 := lt_of_le_of_ne J Ne
    have Bad := (M.runToHalt_spec _ _ _ _ E).2.1
    rw [←(M.runToHalt_spec _ _ _ _ E).1] at Bad
    cases j with
    | zero =>
      change M.step start=none at Bad
      rw [GateStep] at Bad
      cases Bad
    | succ i =>
      rw [Run] at Bad
      have N : returnLocal₃.step
          (returnLocal₃.run i (residentTapeView (returnLanes₃ k) s))=none := by
        apply Option.isNone_iff_eq_none.mp
        rw [←V,←finalHalt₃ hk Hk]
        change (M.step (finalIn₃ (P.run i s))).isNone=true
        rw [Bad]
        rfl
      exact Live i (by omega) N
  have Tag : z.1=out.1 := congrArg Prod.fst Z
  refine ⟨z.2,?_,?_,(residentTapeRun (returnLanes₃ k) returnLocal₃ s n).2⟩
  · rw [Exact,Run] at E
    change M.runToHalt (n+1) start=some (n+1,(.inr out.1,z.2))
    rw [← Tag]
    exact E
  · rw [←Tag]
    exact Z

private theorem localSubAddress₃ (i : Fin 4) (v : Bool) :
    (returnLocalLanes₃ finalSubRole).address (coldSubPort i v)=returnPort₃ (finalSubRole i) v := by
  change returnPort₃ (finalSubRole (pairs 4 (coldSubPort i v)).1) (pairs 4 (coldSubPort i v)).2=_
  rw [show pairs 4 (coldSubPort i v)=(i,v) from (pairs 4).apply_symm_apply _]

private def returnSubStamp₃ (s : FixedBitMultitape.Config SubTrim₃ 14) :
    FixedBitMultitape.Config Return₃ 14 :=
  (.inr (.inr s.1),s.2)

private theorem returnSubStep₃ (s : FixedBitMultitape.Config SubTrim₃ 14) :
    returnLocal₃.step (returnSubStamp₃ s)=
      ((coldPackedSubtractTrim (returnLocalLanes₃ finalSubRole)).step s).map returnSubStamp₃ := by
  simp only [FixedBitMultitape.step,returnSubStamp₃,returnLocal₃,Option.map_map]
  rfl

private theorem returnSubFirst₃ (j : Nat) (s : FixedBitMultitape.Config SubTrim₃ 14) :
    returnLocal₃.runToHalt j (returnSubStamp₃ s)=
      ((coldPackedSubtractTrim (returnLocalLanes₃ finalSubRole)).runToHalt j s).map
        (fun c => (c.1,returnSubStamp₃ c.2)) := by
  induction j generalizing s with
  | zero =>
    cases E : (coldPackedSubtractTrim (returnLocalLanes₃ finalSubRole)).step s <;>
      simp only [FixedBitMultitape.runToHalt,returnSubStep₃,E,Option.map_none,Option.map_some]
  | succ j ih =>
    cases E : (coldPackedSubtractTrim (returnLocalLanes₃ finalSubRole)).step s with
    | none => simp only [FixedBitMultitape.runToHalt,returnSubStep₃,E,Option.map_none,Option.map_some]
    | some t =>
      simp only [FixedBitMultitape.runToHalt,returnSubStep₃,E,Option.map_some,ih,Option.map_map]
      rfl

private theorem returnFrontFirstAppend₃ {i j : Nat}
    {s t u : FixedBitMultitape.Config Return₃ 14}
    (A : returnFrontLive₃ i s t) (B : returnLocal₃.runToHalt j t=some (j,u)) :
    returnLocal₃.runToHalt (i+j) s=some (i+j,u) := by
  induction i generalizing s with
  | zero =>
    have E : s=t := A.1
    simpa only [Nat.zero_add,E] using B
  | succ i ih =>
    cases E : returnLocal₃.step s with
    | none => exact (A.2 0 (Nat.zero_lt_succ i) E).elim
    | some z =>
      have F (r : Nat) : returnLocal₃.run (r+1) s=returnLocal₃.run r z := by
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
      have T : returnFrontLive₃ i z t := by
        refine ⟨(F i).symm.trans A.1,?_⟩
        intro r R
        rw [←F]
        exact A.2 (r+1) (Nat.succ_lt_succ R)
      rw [Nat.succ_add,FixedBitMultitape.runToHalt,E]
      change (returnLocal₃.runToHalt (i+j) z).map (fun c => (c.1+1,c.2))=_
      rw [ih T]
      rfl

/-- The actual old subtract endpoint, before the cold trim probe. -/
def warmReadyTag₃ {k : Nat} {hk : 0<k} : Phase₃ k hk :=
  .inr (.inr (.inr (.inl .ready)))

private def warmTrimTag₃ {k : Nat} {hk : 0<k} (q : PublicHigherDerivativeTrim.Phase) :
    Phase₃ k hk :=
  .inr (.inr (.inr (.inr q)))

private def warmIsReady₃ {k : Nat} {hk : 0<k} : Phase₃ k hk → Bool
  | .inr (.inr (.inr (.inl .ready))) => true
  | _ => false

private theorem warmIsReady_true₃ {k : Nat} {hk : 0<k} (q : Phase₃ k hk) :
    warmIsReady₃ q=true ↔ q=warmReadyTag₃ := by
  rcases q with q|q
  · simp [warmIsReady₃,warmReadyTag₃]
  rcases q with ⟨⟩|q
  · simp [warmIsReady₃,warmReadyTag₃]
  rcases q with q|q
  · simp [warmIsReady₃,warmReadyTag₃]
  rcases q with q|q
  · cases q <;> simp [warmIsReady₃,warmReadyTag₃]
  · simp [warmIsReady₃,warmReadyTag₃]

private theorem coldReady_advanceTag₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k) → Tape Bool) :
    ((machine₃ hk Hk).advance (warmReadyTag₃,b)).1=warmTrimTag₃ .tail := rfl

private theorem coldTrim_advanceTag₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (q : PublicHigherDerivativeTrim.Phase) (b : Fin (tapes₃ k) → Tape Bool) :
    ∃ r : PublicHigherDerivativeTrim.Phase,
      ((machine₃ hk Hk).advance (warmTrimTag₃ q,b)).1=warmTrimTag₃ r := by
  let L := coldSubTargetPorts (returnLocalLanes₃ finalSubRole)
  let h := fun j : Fin 2 => (b ((returnLanes₃ k).address (L.address j))).head
  cases E : denseMACTail.transition q h with
  | none =>
    refine ⟨q,?_⟩
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,warmTrimTag₃,
      machine₃,returnLocal₃,coldPackedSubtractTrim,macPaidTrim,residentTapeMachine,
      show denseMACTail.transition q
        (fun j => (b ((returnLanes₃ k).address (L.address j))).head)=none from E,
      L,Option.map_none,Option.getD_none]
  | some z =>
    refine ⟨z.1,?_⟩
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,warmTrimTag₃,
      machine₃,returnLocal₃,coldPackedSubtractTrim,macPaidTrim,residentTapeMachine,
      show denseMACTail.transition q
        (fun j => (b ((returnLanes₃ k).address (L.address j))).head)=some z from E,
      L,Option.map_some,Option.getD_some]

private theorem coldTrim_runTag₃ {k : Nat} (hk : 0<k) (Hk : 1<k) (n : Nat)
    (q : PublicHigherDerivativeTrim.Phase) (b : Fin (tapes₃ k) → Tape Bool) :
    ∃ r : PublicHigherDerivativeTrim.Phase,
      ((machine₃ hk Hk).run n (warmTrimTag₃ q,b)).1=warmTrimTag₃ r := by
  induction n generalizing q b with
  | zero => exact ⟨q,rfl⟩
  | succ n ih =>
    let t := (machine₃ hk Hk).advance (warmTrimTag₃ q,b)
    obtain ⟨r,R⟩ := coldTrim_advanceTag₃ hk Hk q b
    change t.1=warmTrimTag₃ r at R
    change ∃ r, ((machine₃ hk Hk).run n t).1=warmTrimTag₃ r
    rw [show t=(warmTrimTag₃ r,t.2) from Prod.ext R rfl]
    exact ih r t.2

private theorem warmReady_first₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (n : Nat) (s : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
    (b : Fin (tapes₃ k) → Tape Bool)
    (End : (machine₃ hk Hk).run n s=(warmReadyTag₃,b)) :
    ∀ j<n, ((machine₃ hk Hk).run j s).1≠warmReadyTag₃ := by
  intro j J E
  let M := machine₃ hk Hk
  let z := M.run j s
  let u := M.advance z
  have Tag : u.1=warmTrimTag₃ .tail := by
    change (M.advance z).1=_
    rw [show z=(warmReadyTag₃,z.2) from Prod.ext E rfl]
    exact coldReady_advanceTag₃ hk Hk z.2
  obtain ⟨r,R⟩ := coldTrim_runTag₃ hk Hk (n-(j+1)) .tail u.2
  have R' : (M.run (n-(j+1)) u).1=warmTrimTag₃ r := by
    rw [show u=(warmTrimTag₃ .tail,u.2) from Prod.ext Tag rfl]
    exact R
  have U : M.run (j+1) s=u := by
    rw [FixedBitMultitape.run_add]
    rfl
  have S : M.run n s=M.run (n-(j+1)) u := by
    calc
      M.run n s = M.run ((j+1)+(n-(j+1))) s :=
        congrArg (fun t => M.run t s) (by omega)
      _ = _ := by rw [FixedBitMultitape.run_add,U]
  have X : warmReadyTag₃ (k:=k) (hk:=hk)=warmTrimTag₃ r :=
    (congrArg Prod.fst (End.symm.trans S)).trans R'
  simp [warmReadyTag₃,warmTrimTag₃] at X

/-- Extend the original controller at the literal subtract-ready phase
only. The replacement row is stationary; cold trim never starts. -/
def warmEntryMachine₃ {k : Nat} (hk : 0<k) (Hk : 1<k) {W : Type}
    (C : FixedBitMultitape W (tapes₃ k)) (entry : W) :
    FixedBitMultitape (Phase₃ k hk ⊕ W) (tapes₃ k) where
  controlFinite := by
    let : Finite (Phase₃ k hk) := (machine₃ hk Hk).controlFinite
    let : Finite W := C.controlFinite
    infer_instance
  transition q h := match q with
    | .inl a => if warmIsReady₃ a then some (.inr entry,fun j => (h j,none))
      else ((machine₃ hk Hk).transition a h).map fun (b,row) => (.inl b,row)
    | .inr a => (C.transition a h).map fun (b,row) => (.inr b,row)

/-- The gate uses the very first actual ready boundary. The prefix uses
exactly the old rows, and the extra paid gate keeps every tape. -/
theorem warmEntryMachine₃_at_ready {k : Nat} (hk : 0<k) (Hk : 1<k) {W : Type}
    (C : FixedBitMultitape W (tapes₃ k)) (entry : W) (n : Nat)
    (s : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
    (b : Fin (tapes₃ k) → Tape Bool)
    (End : (machine₃ hk Hk).run n s=(warmReadyTag₃,b))
    (Live : ∀ j<n, (machine₃ hk Hk).step ((machine₃ hk Hk).run j s)≠none) :
    let G := warmEntryMachine₃ hk Hk C entry
    let init := ((Sum.inl s.1 : Phase₃ k hk ⊕ W),s.2)
    G.run (n+1) init=(.inr entry,b) ∧
    ∀ j<n+1, G.step (G.run j init)≠none := by
  intro G init
  let M := machine₃ hk Hk
  let I := fun x : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) =>
    ((Sum.inl x.1 : Phase₃ k hk ⊕ W),x.2)
  have Before := warmReady_first₃ hk Hk n s b End
  have Step (u : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
      (Not : u.1≠warmReadyTag₃) :
      G.step (I u)=(M.step u).map I := by
    have B : warmIsReady₃ u.1=false := Bool.eq_false_iff.mpr
      (fun X => Not ((warmIsReady_true₃ u.1).mp X))
    simp only [I,G,M,warmEntryMachine₃,FixedBitMultitape.step,B,Bool.false_eq_true,
      ite_false,Option.map_map]
    rfl
  have Prefix (j : Nat) (J : j≤n) : G.run j init=I (M.run j s) := by
    -- Restrict the step rule to the indices of the actual old prefix.
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [FixedBitMultitape.run_add,ih (Nat.le_of_succ_le J),
        FixedBitMultitape.run_add]
      change G.advance (I (M.run j s))=I (M.advance (M.run j s))
      unfold FixedBitMultitape.advance
      rw [Step _ (Before j (Nat.lt_of_succ_le J))]
      cases E : M.step (M.run j s) <;> rfl
  have Gate : G.step (I (warmReadyTag₃,b))=some (.inr entry,b) := by
    change some ((.inr entry : Phase₃ k hk ⊕ W),fun j => (b j).write (b j).head)=_
    exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self _))
  refine ⟨?_,?_⟩
  · rw [FixedBitMultitape.run_add,Prefix n le_rfl,End]
    change G.advance (I (warmReadyTag₃,b))=_
    rw [FixedBitMultitape.advance,Gate,Option.getD_some]
  · intro j J
    have K : j≤n := Nat.lt_succ_iff.mp J
    rw [Prefix j K]
    rcases lt_or_eq_of_le K with L|rfl
    · rw [Step _ (Before j L)]
      exact fun E => Live j L (Option.map_eq_none_iff.mp E)
    · rw [End,Gate]
      exact Option.some_ne_none _


private def warmLocalSubStamp₃ (s : FixedBitMultitape.Config ColdPackedSubPhase 14) :
    FixedBitMultitape.Config Return₃ 14 :=
  returnSubStamp₃ (.inl s.1,s.2)

private theorem warmLocalSubStep₃
    {s t : FixedBitMultitape.Config ColdPackedSubPhase 14}
    (E : (residentTapeMachine (returnLocalLanes₃ finalSubRole) coldPackedSubtract).step s=some t) :
    returnLocal₃.step (warmLocalSubStamp₃ s)=some (warmLocalSubStamp₃ t) := by
  rcases s with ⟨q,b⟩
  let L := returnLocalLanes₃ finalSubRole
  let B := residentTapeMachine L coldPackedSubtract
  have E' : B.step (q,b)=some t := E
  cases H : B.transition q (fun j => (b j).head) with
  | none =>
    rw [FixedBitMultitape.step,H] at E'
    cases E'
  | some z =>
    change returnLocal₃.step (returnSubStamp₃ (.inl q,b))=_
    rw [returnSubStep₃]
    have K : (coldPackedSubtractTrim L).step (.inl q,b) =
        (B.step (q,b)).map (fun c => ((Sum.inl c.1 : SubTrim₃),c.2)) := by
      unfold FixedBitMultitape.step
      have HH : (residentTapeMachine L coldPackedSubtract).transition q (fun j => (b j).head)=
          some z := H
      simp only [coldPackedSubtractTrim,macPaidTrim,HH,H,Option.map_some]
    rw [K,E',Option.map_some,Option.map_some]
    rfl

private theorem warmLocalSubLive₃
    (b : Fin 14 → Tape Bool) (i : Nat)
    (u : FixedBitMultitape.Config ColdPackedSubPhase 14)
    (R : (residentTapeMachine (returnLocalLanes₃ finalSubRole) coldPackedSubtract).runToHalt i
      (.probe,b)=some (i,u)) :
    returnFrontLive₃ i (warmLocalSubStamp₃ (.probe,b)) (warmLocalSubStamp₃ u) := by
  let B := residentTapeMachine (returnLocalLanes₃ finalSubRole) coldPackedSubtract
  obtain ⟨Run,_,Live⟩ := B.runToHalt_spec _ _ _ _ R
  have L (j : Nat) (J : j ≤ i) :
      returnLocal₃.run j (warmLocalSubStamp₃ (.probe,b))=warmLocalSubStamp₃ (B.run j (.probe,b)) :=
    live_prefix B returnLocal₃ warmLocalSubStamp₃ (fun E => warmLocalSubStep₃ E) j _
      (fun a K => Live a (K.trans_le J))
  refine ⟨(L i le_rfl).trans (congrArg warmLocalSubStamp₃ Run),?_⟩
  intro j J
  rw [L j J.le]
  cases E : B.step (B.run j (.probe,b)) with
  | none => exact (Live j J E).elim
  | some z =>
    rw [warmLocalSubStep₃ E]
    exact Option.some_ne_none _


/-- Actual cold prefix up to the first subtraction-ready board. It
keeps all padded coefficients at the right fence; no trim row occurs. -/
theorem mountedColdRemainderReady₃ {p k : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (b : Fin (tapes₃ k) → Tape Bool)
    (xs ys : List (ZMod p)) (low high ruler : List Bool) (Eq : xs.length=ys.length)
    (W : ruler.length=PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p)
    (SplitA : PrimeFieldFactorization.PublicFactorInputCodec.rawCoefficients xs=low++high)
    (A : ∀ v, b (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left)
    (FQ : ∀ v, b (address₃ k 1 v)=prepackedWordTape [] (PrimeFieldFactorization.PublicFactorInputCodec.rawCoefficients ys) v)
    (Width : ∀ v, b (address₃ k 2 v)=prepackedWordTape [] ruler v)
    (OnP : ∀ v, b (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (BlankA : ∀ v, b (address₃ k 4 v)=Tape.mk₁ [])
    (BlankFQ : ∀ v, b (address₃ k 5 v)=Tape.mk₁ [])
    (BlankS : ∀ v, b (address₃ k 6 v)=Tape.mk₁ []) :
    let n := PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let zs := xs.zipWith (· - ·) ys
    ∃ (a f i : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      a ≤ (2*n+4)*xs.length+1 ∧ f ≤ (2*n+4)*ys.length+1 ∧
      i ≤ (PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients xs).length+3+
        xs.length*(1+(PublicRemainderCancel.diffCost w+1)) ∧
      (let t := (low.length+1+a+1+f+1)+i+1
       (machine₃ hk Hk).run t (.inl (afterC2 k hk),b)=(warmReadyTag₃,out) ∧
       ∀ j < t, (machine₃ hk Hk).step ((machine₃ hk Hk).run j (.inl (afterC2 k hk),b))≠none) ∧
      PrimeFieldFactorization.PublicFactorOutputCodec.ofDense zs=
        PrimeFieldFactorization.PublicFactorOutputCodec.ofDense xs-
          PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ys ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape
        ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) ∧
      (∀ v, out (address₃ k 2 v)=b (address₃ k 2 v)) ∧
      (∀ v, out (address₃ k 3 v)=b (address₃ k 3 v)) ∧
      (∀ v, out (address₃ k 5 v)=macPackedTape
        ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=b (address₃ k 6 v)) ∧
      ∀ a, (returnLanes₃ k).select a=none → out a=b a := by
  intro n w zs
  let loc : Fin 14 → Tape Bool := fun u => b ((returnLanes₃ k).address u)
  let aws := xs.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord
  let fws := ys.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord
  let S := returnLocalLanes₃ finalSubRole
  have B (i : Fin 7) (v : Bool) : loc (returnPort₃ i v)=b (address₃ k i v) := by
    change b ((returnLanes₃ k).address (returnPort₃ i v))=_
    rw [returnLaneAt₃]
  have Pos : 0<n := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have RawWidths (cs : List (ZMod p)) : ∀ z ∈ cs.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord, z.length=n := by
    intro z Z
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp Z
    exact canonicalBits_length _ _
  obtain ⟨a,f,z,AB,FB,Front,_,_,WidthZ,Prime,PadA,PadFQ,Scratch⟩ :=
    returnFront_exact₃ loc low high ruler n aws fws W Pos (RawWidths xs) (RawWidths ys) SplitA
      (fun v => (B 0 v).trans (A v)) (fun v => (B 1 v).trans (FQ v))
      (fun v => (B 2 v).trans (Width v)) (fun v => (B 4 v).trans (BlankA v))
      (fun v => (B 5 v).trans (BlankFQ v))
  have XA (v : Bool) : z (S.address (coldSubPort 0 v))=
      macPackedTape ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 0 v))=_
    rw [localSubAddress₃]
    exact PadA v
  have YG (v : Bool) : z (S.address (coldSubPort 1 v))=
      macPackedTape ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 1 v))=_
    rw [localSubAddress₃]
    exact PadFQ v
  have P (v : Bool) : z (S.address (coldSubPort 2 v))=prepackedWordTape [] (canonicalBits w p) v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 2 v))=_
    rw [localSubAddress₃]
    exact (Prime v).trans ((B 3 v).trans (OnP v))
  have Sblank (v : Bool) : z (S.address (coldSubPort 3 v))=Tape.mk₂ [] [] := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 3 v))=_
    rw [localSubAddress₃]
    exact (Scratch v).trans ((B 6 v).trans (BlankS v))
  obtain ⟨i,u,IB,Run,Tag,Raw,Value,FQBack,PrimeBack,ScratchBack,SubFrame⟩ :=
    mountedColdPackedSubtractReady S z xs ys Eq XA YG P Sblank
  have Together := returnFrontJoin₃ Front (warmLocalSubLive₃ z i u Run)
  obtain ⟨out,Whole,Before,View,Keep⟩ := mountedReturnPrefix₃ hk Hk b Together
  have Ready : (.inr (warmLocalSubStamp₃ u).1 : Phase₃ k hk)=warmReadyTag₃ := by
    change (.inr (.inr (.inr (.inl u.1))) : Phase₃ k hk)=_
    rw [Tag]
    rfl
  have At (i : Fin 7) (v : Bool) : out (address₃ k i v)=u.2 (returnPort₃ i v) := by
    have H := congrFun (congrArg Prod.snd View) (returnPort₃ i v)
    change out ((returnLanes₃ k).address (returnPort₃ i v))=u.2 (returnPort₃ i v) at H
    rwa [returnLaneAt₃] at H
  have Away (v : Bool) : S.select (returnPort₃ 2 v)=none := by
    cases E : S.select (returnPort₃ 2 v) with
    | none => rfl
    | some j =>
      have H := S.exactSelect _ _ E
      let i := (pairs 4 j).1
      let l := (pairs 4 j).2
      have J : coldSubPort i l=j := by
        change (pairs 4).symm (pairs 4 j)=j
        exact (pairs 4).symm_apply_apply j
      change (returnLocalLanes₃ finalSubRole).address j=returnPort₃ 2 v at H
      rw [← J,localSubAddress₃] at H
      have X : finalSubRole i=(2 : Fin 7) :=
        congrArg Prod.fst (returnNumber₃.symm.injective H)
      have Im : ∀ i : Fin 4, finalSubRole i≠(2 : Fin 7) := by decide
      exact (Im i X).elim
  refine ⟨a,f,i,out,?_,?_,IB,⟨?_,Before⟩,Value,?_,?_,?_,?_,?_,Keep⟩
  · simpa only [aws,List.length_map] using AB
  · simpa only [fws,List.length_map] using FB
  · exact Whole.trans (Prod.ext Ready rfl)
  · intro v
    have H := Raw v
    change u.2 ((returnLocalLanes₃ finalSubRole).address (coldSubPort 0 v))=_ at H
    rw [localSubAddress₃] at H
    exact (At 4 v).trans H
  · intro v
    exact (At 2 v).trans ((SubFrame _ (Away v)).trans ((WidthZ v).trans (B 2 v)))
  · intro v
    have H : u.2 (returnPort₃ 3 v)=z (returnPort₃ 3 v) := by
      have E := PrimeBack v
      change u.2 ((returnLocalLanes₃ finalSubRole).address (coldSubPort 2 v))=
        z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 2 v)) at E
      rw [localSubAddress₃] at E
      exact E
    exact (At 3 v).trans (H.trans ((Prime v).trans (B 3 v)))
  · intro v
    have H : u.2 (returnPort₃ 5 v)=z (returnPort₃ 5 v) := by
      have E := FQBack v
      change u.2 ((returnLocalLanes₃ finalSubRole).address (coldSubPort 1 v))=
        z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 1 v)) at E
      rw [localSubAddress₃] at E
      exact E
    exact (At 5 v).trans (H.trans (PadFQ v))
  · intro v
    have H : u.2 (returnPort₃ 6 v)=z (returnPort₃ 6 v) := by
      have E := ScratchBack v
      change u.2 ((returnLocalLanes₃ finalSubRole).address (coldSubPort 3 v))=
        z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 3 v)) at E
      rw [localSubAddress₃] at E
      exact E
    exact (At 6 v).trans (H.trans ((Scratch v).trans (B 6 v)))

/-- Return from the actual C2 halt on its existing board. The polynomial
witness is read from the same packed result of that first halt. This
does not reconstruct, remount, or re-run a returned coefficient bank. -/
theorem mountedColdRemainderReturn₃ {p k : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (b : Fin (tapes₃ k) → Tape Bool)
    (xs ys : List (ZMod p)) (low high ruler : List Bool) (Eq : xs.length=ys.length)
    (W : ruler.length=PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p)
    (SplitA : PrimeFieldFactorization.PublicFactorInputCodec.rawCoefficients xs=low++high)
    (A : ∀ v, b (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left)
    (FQ : ∀ v, b (address₃ k 1 v)=prepackedWordTape [] (PrimeFieldFactorization.PublicFactorInputCodec.rawCoefficients ys) v)
    (Width : ∀ v, b (address₃ k 2 v)=prepackedWordTape [] ruler v)
    (OnP : ∀ v, b (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (BlankA : ∀ v, b (address₃ k 4 v)=Tape.mk₁ [])
    (BlankFQ : ∀ v, b (address₃ k 5 v)=Tape.mk₁ [])
    (BlankS : ∀ v, b (address₃ k 6 v)=Tape.mk₁ []) :
    let n := PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (a f i j : Nat) (out : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
        (kept : List (ZMod p)),
      a ≤ (2*n+4)*xs.length+1 ∧ f ≤ (2*n+4)*ys.length+1 ∧
      i ≤ (PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients xs).length+3+
        xs.length*(1+(PublicRemainderCancel.diffCost w+1)) ∧
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*xs.length) xs.length ∧
      (let t := (low.length+1+a+1+f+1)+j+1
       (machine₃ hk Hk).runToHalt t (.inl (afterC2 k hk),b)=some (t,out)) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr .tail)))) ∨
        (PrimeFieldFactorization.PublicFactorInputCodec.CanonicalDense kept ∧
          PrimeFieldFactorization.PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr (.inr (.inr (.inr .done))))) ∧
      PrimeFieldFactorization.PublicFactorOutputCodec.ofDense kept=PrimeFieldFactorization.PublicFactorOutputCodec.ofDense xs-PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ys ∧
      (∀ v, out.2 (outputAddress₃ k v)=macPackedTape ⟨[],PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (oldAddress (divisorAddress k v))=b (oldAddress (divisorAddress k v))) ∧
      ∀ a, (returnLanes₃ k).select a=none → out.2 a=b a := by
  intro n w
  let loc : Fin 14 → Tape Bool := fun u => b ((returnLanes₃ k).address u)
  let aws := xs.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord
  let fws := ys.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord
  let S := returnLocalLanes₃ finalSubRole
  have B (i : Fin 7) (v : Bool) : loc (returnPort₃ i v)=b (address₃ k i v) := by
    change b ((returnLanes₃ k).address (returnPort₃ i v))=_
    rw [returnLaneAt₃]
  have Pos : 0<n := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have RawWidths (cs : List (ZMod p)) : ∀ z ∈ cs.map PrimeFieldFactorization.PublicFactorInputCodec.rawWord, z.length=n := by
    intro z Z
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp Z
    exact canonicalBits_length _ _
  obtain ⟨a,f,z,AB,FB,Front,_,_,_,Prime,PadA,PadFQ,Scratch⟩ :=
    returnFront_exact₃ loc low high ruler n aws fws W Pos (RawWidths xs) (RawWidths ys) SplitA
      (fun v => (B 0 v).trans (A v)) (fun v => (B 1 v).trans (FQ v))
      (fun v => (B 2 v).trans (Width v)) (fun v => (B 4 v).trans (BlankA v))
      (fun v => (B 5 v).trans (BlankFQ v))
  have XA (v : Bool) : z (S.address (coldSubPort 0 v))=
      macPackedTape ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 0 v))=_
    rw [localSubAddress₃]
    exact PadA v
  have YG (v : Bool) : z (S.address (coldSubPort 1 v))=
      macPackedTape ⟨(PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 1 v))=_
    rw [localSubAddress₃]
    exact PadFQ v
  have P (v : Bool) : z (S.address (coldSubPort 2 v))=prepackedWordTape [] (canonicalBits w p) v := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 2 v))=_
    rw [localSubAddress₃]
    exact (Prime v).trans ((B 3 v).trans (OnP v))
  have Sblank (v : Bool) : z (S.address (coldSubPort 3 v))=Tape.mk₂ [] [] := by
    change z ((returnLocalLanes₃ finalSubRole).address (coldSubPort 3 v))=_
    rw [localSubAddress₃]
    exact (Scratch v).trans ((B 6 v).trans (BlankS v))
  obtain ⟨i,_,j,r,kept,IB,_,_,JB,Back,Shape,Value,Write,_,_⟩ :=
    mountedColdPackedSubtractTrimNonzero S z xs ys Eq XA YG P Sblank
  have Back' : returnLocal₃.runToHalt j (.inr (.inr (.inl .probe)),z)=
      some (j,returnSubStamp₃ r) := by
    have H := returnSubFirst₃ j (.inl .probe,z)
    change _=((coldPackedSubtractTrim S).runToHalt j (.inl .probe,z)).map _ at H
    rw [Back] at H
    exact H
  have Full := returnFrontFirstAppend₃ Front Back'
  obtain ⟨out,Whole,View,Keep⟩ :=
    mountedAfterC2₃ hk Hk b ((low.length+1+a+1+f+1)+j) (returnSubStamp₃ r) Full
  refine ⟨a,f,i,j,(.inr (returnSubStamp₃ r).1,out),kept,?_,?_,IB,JB,Whole,?_,Value,?_,?_,Keep⟩
  · simpa only [aws,List.length_map] using AB
  · simpa only [fws,List.length_map] using FB
  · rcases Shape with ⟨K,T⟩|⟨K,NZ,T⟩
    · exact .inl ⟨K,congrArg (fun q : SubTrim₃ => (.inr (.inr (.inr q)) : Phase₃ k hk)) T⟩
    · exact .inr ⟨K,NZ,congrArg (fun q : SubTrim₃ => (.inr (.inr (.inr q)) : Phase₃ k hk)) T⟩
  · intro v
    have X := congrFun (congrArg Prod.snd View) (returnPort₃ 4 v)
    change out ((returnLanes₃ k).address (returnPort₃ 4 v))=r.2 (returnPort₃ 4 v) at X
    rw [returnLaneAt₃] at X
    refine X.trans ?_
    have Z := Write v
    change r.2 ((returnLocalLanes₃ finalSubRole).address (coldSubPort 0 v))=_ at Z
    rw [localSubAddress₃] at Z
    exact Z
  · intro v
    apply Keep
    apply returnKeepsSecondLoans₃
    cases v <;> exact Nat.le_add_right _ _

inductive WarmCarry₃ where
  | probe | high | skip | bits | pad | ready
  deriving DecidableEq, Fintype

private def warmCarryRow₃ (h : Fin 6 → Bool) (a c d : Option Dir)
    (w : Option Bool) (j : Fin 6) : Bool × Option Dir :=
  let (i,v) := pairs 3 j
  if i=0 then (h j,a) else if i=1 then (h j,c) else
    ((w.map fun x => wordBitCode x v).getD (h j),d)

/-- Optional post-subtract carry. Roles are the actual packed target,
    its spent high counter and its returned blank scratch. -/
private def warmCarryCore₃ : FixedBitMultitape WarmCarry₃ 6 where
  controlFinite := inferInstance
  transition q h :=
    let read (i : Fin 3) := macPackedRead fun v => h (seedPort i v)
    let row := warmCarryRow₃ h
    let l := some Dir.left
    let r := some Dir.right
    match q with
    | .probe =>
      match read 0,read 1,read 2 with
      | none,none,none => some (.high,row l l none none)
      | _,_,_ => none
    | .high =>
      match read 1,read 0 with
      | some (.data true),some .sep => some (.skip,row l l none none)
      | none,_ => some (.bits,row none r none none)
      | _,_ => none
    | .skip =>
      match read 0 with
      | some (.data false) => some (.skip,row l none none none)
      | some .sep | none => some (.high,row none none none none)
      | _ => none
    | .bits =>
      match read 0 with
      | some .sep => some (.pad,row l none none none)
      | some (.data x) =>
        if (read 2).isNone then some (.bits,row l none l (some x)) else none
      | none => some (.ready,row r none r none)
    | .pad =>
      match read 0 with
      | some (.data false) => some (.bits,row l none none none)
      | _ => none
    | .ready => none

private def warmImage₃ (q : WarmCarry₃) (a c d : Bool → Tape Bool) :
    FixedBitMultitape.Config WarmCarry₃ 6 :=
  (q,fun j => (![a,c,d] : Fin 3 → Bool → Tape Bool) (pairs 3 j).1 (pairs 3 j).2)

private theorem warmImageAt₃ (q : WarmCarry₃) (a c d : Bool → Tape Bool) (i : Fin 3) (v : Bool) :
    (warmImage₃ q a c d).2 (seedPort i v)=(![a,c,d] : Fin 3 → Bool → Tape Bool) i v := by
  change (![a,c,d] : Fin 3 → Bool → Tape Bool) (pairs 3 (seedPort i v)).1
    (pairs 3 (seedPort i v)).2=_
  rw [show pairs 3 (seedPort i v)=(i,v) from (pairs 3).apply_symm_apply _]


private theorem warmImageA₃ (q : WarmCarry₃) (a c d : Bool → Tape Bool) (v : Bool) :
    (warmImage₃ q a c d).2 (seedPort 0 v)=a v := warmImageAt₃ q a c d 0 v
private theorem warmImageC₃ (q : WarmCarry₃) (a c d : Bool → Tape Bool) (v : Bool) :
    (warmImage₃ q a c d).2 (seedPort 1 v)=c v := warmImageAt₃ q a c d 1 v
private theorem warmImageD₃ (q : WarmCarry₃) (a c d : Bool → Tape Bool) (v : Bool) :
    (warmImage₃ q a c d).2 (seedPort 2 v)=d v := warmImageAt₃ q a c d 2 v

private def warmPut₃ (w : Option Bool) (v : Bool) (t : Tape Bool) : Tape Bool :=
  match w with | none => t | some x => t.write (wordBitCode x v)

private def warmMove₃ (d : Option Dir) (t : Tape Bool) : Tape Bool :=
  match d with | none => t | some x => t.move x

private theorem warmRowAt₃ (h : Fin 6 → Bool) (a c d : Option Dir) (w : Option Bool)
    (i : Fin 3) (v : Bool) :
    warmCarryRow₃ h a c d w (seedPort i v)=
      if i=0 then (h (seedPort i v),a) else if i=1 then (h (seedPort i v),c) else
        ((w.map fun x => wordBitCode x v).getD (h (seedPort i v)),d) := by
  unfold warmCarryRow₃
  rw [show pairs 3 (seedPort i v)=(i,v) from (pairs 3).apply_symm_apply _]

private theorem warmDrive₃ {q t : WarmCarry₃} (a c d : Bool → Tape Bool)
    (da dc dd : Option Dir) (w : Option Bool)
    (E : warmCarryCore₃.transition q (fun j => ((warmImage₃ q a c d).2 j).head)=
      some (t,warmCarryRow₃ (fun j => ((warmImage₃ q a c d).2 j).head) da dc dd w)) :
    warmCarryCore₃.advance (warmImage₃ q a c d)=
      warmImage₃ t (fun v => warmMove₃ da (a v)) (fun v => warmMove₃ dc (c v))
        (fun v => warmMove₃ dd (warmPut₃ w v (d v))) := by
  unfold FixedBitMultitape.advance FixedBitMultitape.step
  change ((warmCarryCore₃.transition q (fun j => ((warmImage₃ q a c d).2 j).head)).map _).getD
      (warmImage₃ q a c d)=_
  rw [E]
  simp only [Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  rw [← (pairs 3).symm_apply_apply j]
  generalize pairs 3 j=u
  rcases u with ⟨i,v⟩
  change recordApply (warmCarryRow₃ _ da dc dd w (seedPort i v)) ((warmImage₃ q a c d).2 (seedPort i v))=
    (warmImage₃ t _ _ _).2 (seedPort i v)
  rw [warmRowAt₃,warmImageAt₃,warmImageAt₃]
  fin_cases i
  · cases da <;> simp [recordApply,warmMove₃]
  · cases dc <;> simp [recordApply,warmMove₃]
  · cases dd <;> cases w <;> simp [recordApply,warmMove₃,warmPut₃]

private abbrev warmPacked₃ (p r : List PackedCell) (v : Bool) :=
  (macPackedTape ⟨p,r⟩ v).move .left
private abbrev warmWord₃ (p r : List Bool) (v : Bool) :=
  (prepackedWordTape p r v).move .left

private theorem warmPackedLeft₃ (p r : List PackedCell) (x : PackedCell) (v : Bool) :
    warmPacked₃ (x::p) r v=macPackedTape ⟨p,x::r⟩ v := by
  simp only [warmPacked₃,macPackedTape,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem warmPackedRead₃ (p r : List PackedCell) (x : PackedCell) :
    macPackedRead (fun v => (warmPacked₃ (x::p) r v).head)=some x := by
  simp only [warmPackedLeft₃]
  cases x with
  | sep => rfl
  | data x => cases x <;> rfl

private theorem warmPackedBlank₃ (r : List PackedCell) :
    macPackedRead (fun v => (warmPacked₃ [] r v).head)=none := rfl
private theorem warmWordBlank₃ (r : List Bool) :
    macPackedRead (fun v => (warmWord₃ [] r v).head)=none := rfl
private theorem warmWordTrue₃ (p r : List Bool) :
    macPackedRead (fun v => (warmWord₃ (true::p) r v).head)=some (.data true) := by
  simp only [warmWord₃,recordWordLeft]
  rfl

private theorem warmPrepend₃ (r : List Bool) (x v : Bool) :
    ((warmWord₃ [] r v).write (wordBitCode x v)).move .left=warmWord₃ [] (x::r) v := by
  suffices H : (warmWord₃ [] r v).write (wordBitCode x v)=prepackedWordTape [] (x::r) v by
    exact congrArg (fun t : Tape Bool => t.move .left) H
  simp only [warmWord₃,prepackedWordTape,Tape.mk₂,List.map_nil,List.map_cons,
    Tape.move_left_mk',ListBlank.tail_mk,ListBlank.head_mk,List.tail_nil,List.headI_nil,
    Tape.write_mk',ListBlank.cons_mk]
  rfl

private theorem warmMovePacked₃ (p r : List PackedCell) (x : PackedCell) :
    (fun v => (warmPacked₃ (x::p) r v).move .left)=warmPacked₃ p (x::r) := by
  funext v
  rw [warmPackedLeft₃]
private theorem warmMoveMark₃ (p r : List Bool) :
    (fun v => (warmWord₃ (true::p) r v).move .left)=warmWord₃ p (true::r) := by
  funext v
  rw [warmWord₃,recordWordLeft]


private theorem warmWordEmptyLeft₃ (v : Bool) : warmWord₃ [] [] v=prepackedWordTape [] [] v := by
  simp only [warmWord₃,prepackedWordTape,List.map_nil,Tape.mk₂,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_nil,List.headI_nil,ListBlank.cons_mk]
  exact congrArg (Tape.mk' (ListBlank.mk []))
    (show ListBlank.mk ([false] : List Bool)=ListBlank.mk [] from Quotient.sound' (Or.inr ⟨1,rfl⟩))

private theorem warmProbe₃ (s : List PackedCell) (e : Nat) :
    warmCarryCore₃.advance (warmImage₃ .probe (fun v => macPackedTape ⟨s,[]⟩ v)
      (prepackedWordTape (List.replicate e true) []) (prepackedWordTape [] []))=
    warmImage₃ .high (warmPacked₃ s []) (warmWord₃ (List.replicate e true) []) (warmWord₃ [] []) := by
  have E := warmDrive₃ (q:=.probe) (t:=.high) (fun v => macPackedTape ⟨s,[]⟩ v)
    (prepackedWordTape (List.replicate e true) []) (prepackedWordTape [] [])
    (some .left) (some .left) none none (by
      simp only [warmCarryCore₃,warmImageAt₃]
      rfl)
  rw [E]
  congr 1
  funext v
  exact (warmWordEmptyLeft₃ v).symm

private theorem warmSkipSep₃ (s r : List PackedCell) (c d x : List Bool) :
    warmCarryCore₃.advance (warmImage₃ .high (warmPacked₃ (.sep::s) r)
      (warmWord₃ (true::c) d) (warmWord₃ [] x))=
    warmImage₃ .skip (warmPacked₃ s (.sep::r)) (warmWord₃ c (true::d)) (warmWord₃ [] x) := by
  rw [warmDrive₃ _ _ _ (some .left) (some .left) none none (t:=.skip) (by
    simp only [warmCarryCore₃,warmImageA₃,warmImageC₃,warmPackedRead₃,warmWordTrue₃])]
  simp only [warmMove₃,warmPut₃,warmMovePacked₃,warmMoveMark₃]

private theorem warmSkipZeros₃ (n : Nat) (s r : List PackedCell) (c d : Bool → Tape Bool) :
    warmCarryCore₃.run n (warmImage₃ .skip (warmPacked₃ (List.replicate n (.data false)++s) r) c d)=
    warmImage₃ .skip (warmPacked₃ s (List.replicate n (.data false)++r)) c d := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,FixedBitMultitape.run,
      warmDrive₃ _ _ _ (some .left) none none none (t:=.skip) (by
        simp only [warmCarryCore₃,warmImageA₃,warmPackedRead₃])]
    simp only [warmMove₃,warmPut₃,warmMovePacked₃]
    have H : List.replicate n (.data false)++(.data false::r)=
        .data false::(List.replicate n (.data false)++r) := by
      change List.replicate n (.data false)++([.data false]++r)=
        List.replicate (n+1) (.data false)++r
      rw [List.replicate_succ',List.append_assoc]
    simpa only [H,List.cons_append] using ih (.data false::r)

private theorem warmSkipDone₃ (s r : List PackedCell) (c d : Bool → Tape Bool)
    (F : s=[] ∨ ∃ l, s=.sep::l) :
    warmCarryCore₃.advance (warmImage₃ .skip (warmPacked₃ s r) c d)=
      warmImage₃ .high (warmPacked₃ s r) c d := by
  rw [warmDrive₃ _ _ _ none none none none (t:=.high) (by
    simp only [warmCarryCore₃,warmImageA₃]
    rcases F with rfl|⟨l,rfl⟩
    · rw [warmPackedBlank₃]
    · rw [warmPackedRead₃])]
  rfl

private theorem warmHighDone₃ (s r : List PackedCell) (d x : List Bool) :
    warmCarryCore₃.advance (warmImage₃ .high (warmPacked₃ s r)
      (warmWord₃ [] d) (warmWord₃ [] x))=
    warmImage₃ .bits (warmPacked₃ s r) (prepackedWordTape [] d) (warmWord₃ [] x) := by
  rw [warmDrive₃ _ _ _ none (some .right) none none (t:=.bits) (by
    simp only [warmCarryCore₃,warmImageC₃,warmWordBlank₃])]
  simp only [warmMove₃,warmPut₃,warmWord₃,Tape.move_left_right]

private theorem warmCopySep₃ (s r : List PackedCell) (c d : Bool → Tape Bool) :
    warmCarryCore₃.advance (warmImage₃ .bits (warmPacked₃ (.sep::s) r) c d)=
    warmImage₃ .pad (warmPacked₃ s (.sep::r)) c d := by
  rw [warmDrive₃ _ _ _ (some .left) none none none (t:=.pad) (by
    simp only [warmCarryCore₃,warmImageA₃,warmPackedRead₃])]
  simp only [warmMove₃,warmPut₃,warmMovePacked₃]

private theorem warmCopyPad₃ (s r : List PackedCell) (c d : Bool → Tape Bool) :
    warmCarryCore₃.advance (warmImage₃ .pad (warmPacked₃ (.data false::s) r) c d)=
    warmImage₃ .bits (warmPacked₃ s (.data false::r)) c d := by
  rw [warmDrive₃ _ _ _ (some .left) none none none (t:=.bits) (by
    simp only [warmCarryCore₃,warmImageA₃,warmPackedRead₃])]
  simp only [warmMove₃,warmPut₃,warmMovePacked₃]

private theorem warmCopyBits₃ (xs : List Bool) (s r : List PackedCell)
    (c : Bool → Tape Bool) (out : List Bool) :
    warmCarryCore₃.run xs.length
      (warmImage₃ .bits (warmPacked₃ (xs.map PackedCell.data++s) r) c (warmWord₃ [] out))=
    warmImage₃ .bits (warmPacked₃ s ((xs.map PackedCell.data).reverse++r)) c
      (warmWord₃ [] (xs.reverse++out)) := by
  induction xs generalizing r out with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.map_cons,List.cons_append,FixedBitMultitape.run,
      warmDrive₃ _ _ _ (some .left) none (some .left) (some x) (t:=.bits) (by
        simp only [warmCarryCore₃,warmImageA₃,warmImageD₃,warmPackedRead₃,warmWordBlank₃,Option.isNone_none,
          ite_true])]
    simp only [warmMove₃,warmPut₃,warmMovePacked₃,warmPrepend₃]
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (.data x::r) (x::out)

private theorem warmCopyDone₃ (r : List PackedCell) (c : Bool → Tape Bool) (out : List Bool) :
    warmCarryCore₃.advance (warmImage₃ .bits (warmPacked₃ [] r) c (warmWord₃ [] out))=
    warmImage₃ .ready (fun v => macPackedTape ⟨[],r⟩ v) c (prepackedWordTape [] out) := by
  rw [warmDrive₃ _ _ _ (some .right) none (some .right) none (t:=.ready) (by
    simp only [warmCarryCore₃,warmImageA₃,warmPackedBlank₃])]
  simp only [warmMove₃,warmPut₃,warmPacked₃,warmWord₃,Tape.move_left_right]


private def warmLowPast₃ (xs : List (List Bool)) : List PackedCell :=
  xs.flatMap fun x => .sep::.data false::x.map PackedCell.data

private def warmZeroPast₃ (m : Nat) : Nat → List PackedCell
  | 0 => []
  | e+1 => .sep::(List.replicate (m+1) (.data false)++warmZeroPast₃ m e)

private theorem warmRunOne₃ (s : FixedBitMultitape.Config WarmCarry₃ 6) :
    warmCarryCore₃.run 1 s=warmCarryCore₃.advance s := rfl

private theorem warmRecordBoundary₃ (m e : Nat) (ws : List (List Bool)) :
    warmZeroPast₃ m e++warmLowPast₃ ws=[] ∨ ∃ l, warmZeroPast₃ m e++warmLowPast₃ ws=.sep::l := by
  cases e with
  | zero =>
    cases ws with
    | nil => exact .inl rfl
    | cons _ _ => exact .inr ⟨_,rfl⟩
  | succ _ => exact .inr ⟨_,rfl⟩

private theorem warmHighRecords₃ (m e : Nat) (ws : List (List Bool))
    (r : List PackedCell) (spent out : List Bool) :
    warmCarryCore₃.run (e*(m+3)) (warmImage₃ .high
      (warmPacked₃ (warmZeroPast₃ m e++warmLowPast₃ ws) r)
      (warmWord₃ (List.replicate e true) spent) (warmWord₃ [] out))=
    warmImage₃ .high (warmPacked₃ (warmLowPast₃ ws) ((warmZeroPast₃ m e).reverse++r))
      (warmWord₃ [] (List.replicate e true++spent)) (warmWord₃ [] out) := by
  induction e generalizing r spent with
  | zero => simp only [Nat.zero_mul,warmZeroPast₃,List.nil_append,List.reverse_nil,
      List.replicate_zero,FixedBitMultitape.run]
  | succ e ih =>
    let p := warmZeroPast₃ m e++warmLowPast₃ ws
    let rr := List.replicate (m+1) (.data false)++(.sep::r)
    let c := warmWord₃ (List.replicate e true) (true::spent)
    let d := warmWord₃ [] out
    have B : (e+1)*(m+3)=((1+(m+1))+1)+e*(m+3) := by rw [Nat.succ_mul]; omega
    have Turn := warmSkipSep₃ (List.replicate (m+1) (.data false)++p) r
      (List.replicate e true) spent out
    have Sweep := warmSkipZeros₃ (m+1) p (.sep::r) c d
    have Stop := warmSkipDone₃ p rr c d (warmRecordBoundary₃ m e ws)
    have Q := ih rr (true::spent)
    have EP : warmZeroPast₃ m (e+1)++warmLowPast₃ ws=
        .sep::(List.replicate (m+1) (.data false)++p) := by
      simp only [warmZeroPast₃,p,List.cons_append,List.append_assoc]
    have First : warmCarryCore₃.run 1
        (warmImage₃ .high (warmPacked₃ (warmZeroPast₃ m (e+1)++warmLowPast₃ ws) r)
          (warmWord₃ (List.replicate (e+1) true) spent) d)=
        warmImage₃ .skip (warmPacked₃ (List.replicate (m+1) (.data false)++p) (.sep::r)) c d := by
      rw [warmRunOne₃,EP,List.replicate_succ]
      exact Turn
    have Last : warmCarryCore₃.run 1 (warmImage₃ .skip (warmPacked₃ p rr) c d)=
        warmImage₃ .high (warmPacked₃ p rr) c d := Stop
    rw [B,FixedBitMultitape.run_add,FixedBitMultitape.run_add,FixedBitMultitape.run_add,
      First,Sweep,Last,Q]
    simp only [rr,warmZeroPast₃,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      List.replicate_succ' (n:=e),List.append_assoc,List.singleton_append]

private theorem warmLowRecords₃ (m : Nat) (ws : List (List Bool)) (r : List PackedCell)
    (c : Bool → Tape Bool) (out : List Bool) (L : ∀ x ∈ ws, x.length=m) :
    warmCarryCore₃.run ((m+2)*ws.length)
      (warmImage₃ .bits (warmPacked₃ (warmLowPast₃ ws) r) c (warmWord₃ [] out))=
    warmImage₃ .bits (warmPacked₃ [] ((warmLowPast₃ ws).reverse++r)) c
      (warmWord₃ [] (ws.flatten.reverse++out)) := by
  induction ws generalizing r out with
  | nil => rfl
  | cons x xs ih =>
    have H := L x List.mem_cons_self
    have B : (m+2)*(x::xs).length=((1+1)+x.length)+(m+2)*xs.length := by
      rw [List.length_cons,Nat.mul_succ,H]
      omega
    let p := warmLowPast₃ xs
    let tor := (.data false :: .sep :: r : List PackedCell)
    have Sep := warmCopySep₃ (.data false::(x.map PackedCell.data++p)) r c (warmWord₃ [] out)
    have Pad := warmCopyPad₃ (x.map PackedCell.data++p) (.sep::r) c (warmWord₃ [] out)
    have Copy := warmCopyBits₃ x p tor c out
    have Q := ih ((x.map PackedCell.data).reverse++tor) (x.reverse++out)
      (fun a K => L a (List.mem_cons_of_mem _ K))
    rw [B,FixedBitMultitape.run_add,FixedBitMultitape.run_add,FixedBitMultitape.run_add,
      warmRunOne₃]
    change warmCarryCore₃.run ((m+2)*xs.length) (warmCarryCore₃.run x.length
      (warmCarryCore₃.run 1 (warmCarryCore₃.advance
        (warmImage₃ .bits (warmPacked₃ (.sep::.data false::(x.map PackedCell.data++p)) r)
          c (warmWord₃ [] out)))))=_
    rw [Sep,warmRunOne₃,Pad,Copy,Q]
    simp only [warmLowPast₃,tor,List.flatMap_cons,List.cons_append,List.reverse_cons,
      List.reverse_append,List.append_assoc,List.nil_append,List.flatten_cons]

private theorem warmLowPast_reverse₃ (ws : List (List Bool)) :
    warmLowPast₃ (ws.reverse.map List.reverse)=(framedWords ws).reverse := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,warmLowPast₃,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ⊢
    change warmLowPast₃ (ws.reverse.map List.reverse)++(.sep::.data false::w.reverse.map PackedCell.data)=_
    rw [ih]
    simp only [framedWords,List.flatMap_cons,packet,List.map_append,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.nil_append,List.append_assoc,
      List.map_reverse,List.cons_append]

private theorem warmZeroPast_reverse₃ (m e : Nat) :
    warmZeroPast₃ m e=(framedWords (List.replicate e (List.replicate m false))).reverse := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [warmZeroPast₃,List.replicate_succ' (n:=e)]
    simp only [framedWords,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.reverse_append]
    rw [ih]
    simp only [framedWords,packet,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_replicate,List.nil_append,
      List.replicate_succ,List.cons_append]


def warmCarryClock₃ (m e : Nat) : Nat :=
  e*(m+3)+(e+1)*(m+2)+3

private theorem warmFlattenReverse₃ (ws : List (List Bool)) :
    ((ws.reverse.map List.reverse).flatten).reverse=ws.flatten := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.reverse_append,List.reverse_reverse]
    exact congrArg (x ++ ·) ih

private theorem warmCarryCore_exact₃ (m e : Nat) (ws : List (List Bool))
    (W : ws.length=e+1) (L : ∀ x ∈ ws, x.length=m) :
    let cs := framedWords (ws++List.replicate e (List.replicate m false))
    warmCarryCore₃.run (warmCarryClock₃ m e)
      (warmImage₃ .probe (fun v => macPackedTape ⟨cs.reverse,[]⟩ v)
        (prepackedWordTape (List.replicate e true) []) (prepackedWordTape [] []))=
    warmImage₃ .ready (fun v => macPackedTape ⟨[],cs⟩ v)
      (prepackedWordTape [] (List.replicate e true)) (prepackedWordTape [] ws.flatten) := by
  intro cs
  let rev := ws.reverse.map List.reverse
  let a := warmZeroPast₃ m e
  let b := warmLowPast₃ rev
  have P : cs.reverse=a++b := by
    simp only [cs,framedWords,List.flatMap_append,List.reverse_append]
    exact congrArg₂ List.append (warmZeroPast_reverse₃ m e).symm (warmLowPast_reverse₃ ws).symm
  have LV : ∀ x ∈ rev, x.length=m := by
    intro x X
    obtain ⟨y,Y,rfl⟩ := List.mem_map.mp X
    rw [List.length_reverse]
    exact L y (List.mem_reverse.mp Y)
  have RV : rev.length=e+1 := by simp only [rev,List.length_map,List.length_reverse,W]
  have Data : rev.flatten.reverse=ws.flatten := warmFlattenReverse₃ ws
  have Pack : b.reverse++a.reverse=cs := by
    rw [←List.reverse_append,←P,List.reverse_reverse]
  have B : warmCarryClock₃ m e=(((1+e*(m+3))+1)+(m+2)*rev.length)+1 := by
    unfold warmCarryClock₃
    rw [RV,Nat.mul_comm (m+2)]
    omega
  have Entry := warmProbe₃ cs.reverse e
  rw [←warmRunOne₃] at Entry
  rw [B,FixedBitMultitape.run_add,FixedBitMultitape.run_add,FixedBitMultitape.run_add,
    FixedBitMultitape.run_add,Entry,P,warmHighRecords₃ m e rev [] [] []]
  simp only [List.append_nil]
  have Done := warmHighDone₃ (warmLowPast₃ rev) (a.reverse) (List.replicate e true) []
  rw [←warmRunOne₃] at Done
  rw [Done,warmLowRecords₃ m rev _ _ [] LV,warmRunOne₃]
  simp only [List.append_nil,Data]
  change warmCarryCore₃.advance (warmImage₃ .bits (warmPacked₃ [] (b.reverse++a.reverse))
    (prepackedWordTape [] (List.replicate e true)) (warmWord₃ [] ws.flatten))=_
  rw [Pack]
  exact warmCopyDone₃ cs _ ws.flatten

def warmCarryAddress₃ (k : Nat) (i : Fin 3) (v : Bool) : Fin (tapes₃ k) :=
  (![address₃ k 4,fun u => oldAddress (oldAddress (highMarksAddress k u)),address₃ k 6]
    : Fin 3 → Bool → Fin (tapes₃ k)) i v

private theorem warmCarryAddressVal₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (warmCarryAddress₃ k i v).val=3*engineSpan k+(![29,20,33] : Fin 3 → Nat) i+bitOffset v := by
  fin_cases i <;> cases v <;> rfl

private theorem warmCarryAddressInj₃ (k : Nat) :
    Function.Injective (fun a : Fin 3 × Bool => warmCarryAddress₃ k a.1 a.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ E
  have H := congrArg Fin.val E
  change (warmCarryAddress₃ k i u).val=(warmCarryAddress₃ k j v).val at H
  rw [warmCarryAddressVal₃,warmCarryAddressVal₃] at H
  fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> simp [bitOffset] at H ⊢

def warmCarryLanes₃ (k : Nat) : ResidentTapeLanes 6 (tapes₃ k) :=
  macStaticLanes (fun j => warmCarryAddress₃ k (pairs 3 j).1 (pairs 3 j).2) (by
    intro i j E
    exact (pairs 3).injective (warmCarryAddressInj₃ k E))

private theorem warmCarryLaneAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (warmCarryLanes₃ k).address (seedPort i v)=warmCarryAddress₃ k i v := by
  change warmCarryAddress₃ k (pairs 3 (seedPort i v)).1 (pairs 3 (seedPort i v)).2=_
  rw [show pairs 3 (seedPort i v)=(i,v) from (pairs 3).apply_symm_apply _]

/-- The optional carry leaves the old packed result intact at its left
    fence and the original high count rewound. It does not reset any
    multiplication bank, write a new startup wire, or run a next product. -/
def warmCarry₃ (k : Nat) : FixedBitMultitape WarmCarry₃ (tapes₃ k) :=
  residentTapeMachine (warmCarryLanes₃ k) warmCarryCore₃

theorem mountedWarmCarry₃ (k m e : Nat) (b : Fin (tapes₃ k) → Tape Bool) (ws : List (List Bool))
    (W : ws.length=e+1) (L : ∀ x ∈ ws, x.length=m)
    (A : ∀ v, b (address₃ k 4 v)=
      macPackedTape ⟨(framedWords (ws++List.replicate e (List.replicate m false))).reverse,[]⟩ v)
    (C : ∀ v, b (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape (List.replicate e true) [] v)
    (D : ∀ v, b (address₃ k 6 v)=Tape.mk₁ []) :
    let cs := framedWords (ws++List.replicate e (List.replicate m false))
    ∃ (i : Nat) (z : Fin (tapes₃ k) → Tape Bool), i≤warmCarryClock₃ m e ∧
      (warmCarry₃ k).runToHalt (warmCarryClock₃ m e) (.probe,b)=some (i,(.ready,z)) ∧
      (∀ v, z (address₃ k 4 v)=macPackedTape ⟨[],cs⟩ v) ∧
      (∀ v, z (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      (∀ v, z (address₃ k 6 v)=prepackedWordTape [] ws.flatten v) ∧
      ∀ j, (warmCarryLanes₃ k).select j=none → z j=b j := by
  intro cs
  let P := warmCarryLanes₃ k
  let M := warmCarry₃ k
  let a := fun v => macPackedTape ⟨cs.reverse,[]⟩ v
  let c := prepackedWordTape (List.replicate e true) []
  let d := prepackedWordTape [] []
  let s : FixedBitMultitape.Config WarmCarry₃ (tapes₃ k) := (.probe,b)
  let N := warmCarryClock₃ m e
  let t := M.run N s
  have V : residentTapeView P s=warmImage₃ .probe a c d := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←(pairs 3).symm_apply_apply j]
    generalize pairs 3 j=u
    rcases u with ⟨i,v⟩
    change b ((warmCarryLanes₃ k).address (seedPort i v))=(warmImage₃ .probe a c d).2 (seedPort i v)
    rw [warmCarryLaneAt₃,warmImageAt₃]
    fin_cases i
    · exact A v
    · exact C v
    · exact D v
  have Pfx := residentTapeRun P warmCarryCore₃ s N
  have H : residentTapeView P t=warmImage₃ .ready (fun v => macPackedTape ⟨[],cs⟩ v)
      (prepackedWordTape [] (List.replicate e true)) (prepackedWordTape [] ws.flatten) :=
    Pfx.1.trans ((congrArg (warmCarryCore₃.run N) V).trans (warmCarryCore_exact₃ m e ws W L))
  have Tag : t.1=.ready := congrArg Prod.fst H
  have Stop : M.step t=none := by
    simp only [M,warmCarry₃,FixedBitMultitape.step,residentTapeMachine,Tag,warmCarryCore₃,Option.map_none]
  obtain ⟨i,B,E⟩ := M.runToHalt_of_run s N Stop
  have T : t=(.ready,t.2) := Prod.ext Tag rfl
  have At (j : Fin 3) (v : Bool) :
      t.2 (warmCarryAddress₃ k j v)=
        (![fun u => macPackedTape ⟨[],cs⟩ u,prepackedWordTape [] (List.replicate e true),
          prepackedWordTape [] ws.flatten] : Fin 3 → Bool → Tape Bool) j v := by
    have X := congrFun (congrArg Prod.snd H) (seedPort j v)
    change t.2 ((warmCarryLanes₃ k).address (seedPort j v))=_ at X
    rwa [warmCarryLaneAt₃,warmImageAt₃] at X
  refine ⟨i,t.2,B,?_,fun v => At 0 v,fun v => At 1 v,fun v => At 2 v,Pfx.2⟩
  rw [←T]
  exact E


/- The marker and residue retirement use the serializer's actual output board. -/

inductive WarmMarkerPhase where
  | erase | ready
  deriving DecidableEq, Fintype

/-- Only the old unary wire marker is read and moved. The false branch
    is the paid caller boundary; it must not move any source tape. -/
def warmMarkerRow {Q : Type} {N : Nat} (a : Fin N) (again ready : Q)
    (h : Fin N → Bool) : Q × Row N :=
  if h a then (again,put (hold h) a (false,some .right)) else (ready,hold h)

private def warmMarkerMachine {N : Nat} (a : Fin N) : FixedBitMultitape WarmMarkerPhase N :=
  ⟨inferInstance,fun q h =>
    match q with
    | .erase => some (warmMarkerRow a .erase .ready h)
    | .ready => none⟩

private theorem warmMarker_word_succ (n : Nat) :
    ((Tape.mk₁ (List.replicate (n+1) true)).write false).move .right=
      Tape.mk₁ (List.replicate n true) := by
  have B : ListBlank.mk ([false] : List Bool)=ListBlank.mk [] :=
    Quotient.sound' (Or.inr ⟨1,rfl⟩)
  simp only [Tape.mk₁,List.replicate_succ,Tape.mk₂,Tape.write_mk',
    ListBlank.tail_mk,List.tail_cons,ListBlank.cons_mk,Tape.move_right_mk',
    ListBlank.head_mk,List.headI_cons,B]

private theorem warmMarker_step_true {N : Nat} (a : Fin N) (b : Fin N → Tape Bool)
    (H : (b a).head=true) :
    (warmMarkerMachine a).step (.erase,b)=some
      (.erase,Function.update b a (((b a).write false).move .right)) := by
  unfold FixedBitMultitape.step
  change (some (warmMarkerRow a WarmMarkerPhase.erase .ready (fun j => (b j).head))).map _=_
  simp only [warmMarkerRow,H,ite_true,Option.map_some]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  change recordApply (put (hold (fun j => (b j).head)) a (false,some .right) j) (b j)=
    Function.update b a (((b a).write false).move .right) j
  by_cases J : j=a
  · subst j
    simp only [put,ite_true,Function.update_self,recordApply]
  · simp only [put,ite_eq_right J,Function.update_of_ne J,hold,recordApply,Tape.write_self]

private theorem warmMarker_step_false {N : Nat} (a : Fin N) (b : Fin N → Tape Bool)
    (H : (b a).head=false) :
    (warmMarkerMachine a).step (.erase,b)=some (.ready,b) := by
  unfold FixedBitMultitape.step
  change (some (warmMarkerRow a WarmMarkerPhase.erase .ready (fun j => (b j).head))).map _=_
  simp only [warmMarkerRow,H,Bool.false_eq_true,ite_false,Option.map_some]
  exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self (b j)))

/-- Destructive forward scan. The erased prefix consists only of
    physical false blanks, so the endpoint is literally `Tape.mk₁ []`;
    there is no coordinate field to restore on this now-empty tape. -/
private theorem warmMarker_first {N : Nat} (a : Fin N) (n : Nat) (b : Fin N → Tape Bool)
    (M : b a=Tape.mk₁ (List.replicate n true)) :
    (warmMarkerMachine a).runToHalt (n+1) (.erase,b)=
      some (n+1,(.ready,Function.update b a (Tape.mk₁ []))) := by
  induction n generalizing b with
  | zero =>
    have H : (b a).head=false := by rw [M]; rfl
    have B : Function.update b a (Tape.mk₁ [])=b := by
      funext j
      by_cases J : j=a
      · subst j
        rw [Function.update_self,M]
        rfl
      · exact Function.update_of_ne J _ _
    rw [B,FixedBitMultitape.runToHalt,warmMarker_step_false a b H]
    rfl
  | succ n ih =>
    let z := Function.update b a (((b a).write false).move .right)
    have H : (b a).head=true := by rw [M,List.replicate_succ]; rfl
    have Z : z a=Tape.mk₁ (List.replicate n true) := by
      dsimp only [z]
      rw [Function.update_self,M,warmMarker_word_succ]
    have R := ih z Z
    have U : Function.update z a (Tape.mk₁ [])=
        Function.update b a (Tape.mk₁ []) := by
      dsimp only [z]
      rw [Function.update_idem]
    rw [U] at R
    rw [FixedBitMultitape.runToHalt,warmMarker_step_true a b H]
    change ((warmMarkerMachine a).runToHalt (n+1) (.erase,z)).map
      (fun p => (p.1+1,p.2))=_
    rw [R]
    rfl

/-- Transfer only actual live marker rows into the serializer's own
    outer control. In particular `ready` need not halt that outer
    machine, and no row of the next loader is consumed. -/
theorem warmMarker_live_handoff {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (a : Fin N) (serialized markerReady : Q)
    (Row : ∀ h, A.transition serialized h=some (warmMarkerRow a serialized markerReady h))
    (n : Nat) (b : Fin N → Tape Bool) (M : b a=Tape.mk₁ (List.replicate n true)) :
    let z := Function.update b a (Tape.mk₁ [])
    A.run (n+1) (serialized,b)=(markerReady,z) ∧
    ∀ j<n+1, A.step (A.run j (serialized,b))≠none := by
  intro z
  let S := warmMarkerMachine a
  let lift (u : FixedBitMultitape.Config WarmMarkerPhase N) :
      FixedBitMultitape.Config Q N :=
    ((match u.1 with | .erase => serialized | .ready => markerReady),u.2)
  have Carry {s t : FixedBitMultitape.Config WarmMarkerPhase N}
      (E : S.step s=some t) : A.step (lift s)=some (lift t) := by
    rcases s with ⟨q,d⟩
    cases q with
    | ready => change none=some t at E; cases E
    | erase =>
      have X : A.step (serialized,d)=(S.step (.erase,d)).map lift := by
        let h := fun j => (d j).head
        unfold FixedBitMultitape.step
        change (A.transition serialized h).map _=
          ((some (warmMarkerRow a WarmMarkerPhase.erase .ready h)).map _).map lift
        rw [Row]
        cases H : h a <;> simp only [warmMarkerRow,H,Bool.false_eq_true,ite_true,ite_false,
          Option.map_some,lift]
      change A.step (serialized,d)=some (lift t)
      rw [X,E]
      rfl
  obtain ⟨R,_,Live⟩ := S.runToHalt_spec (.erase,b) (n+1) (n+1) (.ready,z)
    (warmMarker_first a n b M)
  have V (i : Nat) (I : i≤n+1) :
      A.run i (serialized,b)=lift (S.run i (.erase,b)) :=
    live_prefix S A lift (fun E => Carry E) i (.erase,b) (fun j J => Live j (J.trans_le I))
  refine ⟨(V _ le_rfl).trans (congrArg lift R),?_⟩
  intro i I
  rw [V i (Nat.le_of_lt I)]
  cases E : S.step (S.run i (.erase,b)) with
  | none => exact (Live i I E).elim
  | some t =>
    rw [Carry E]
    exact Option.some_ne_none _

/-- The extra rightmost tape is the already existing metered controller's
    track, not a new allocation of this marker-only phase. -/
def warmSerialMark₃ (k : Nat) : Fin (tapes₃ k+1) :=
  (oldAddress (oldAddress (wireMarksAddress k))).castSucc

def warmSerialC0Input₃ (k : Nat) : Fin (tapes₃ k+1) :=
  (oldAddress (oldAddress (engineAddress k 0 1))).castSucc

theorem warmSerial_wire_ne_mark₃ (k : Nat) : warmSerialC0Input₃ k≠warmSerialMark₃ k := by
  intro E
  have H := congrArg Fin.val E
  change 0*engineSpan k+1=3*engineSpan k+22 at H
  omega

theorem warmSerial_tick_ne_mark₃ (k : Nat) : Fin.last (tapes₃ k)≠warmSerialMark₃ k := by
  intro E
  have H := congrArg Fin.val E
  have L : (oldAddress (oldAddress (wireMarksAddress k))).val < tapes₃ k :=
    (oldAddress (oldAddress (wireMarksAddress k))).isLt
  change tapes₃ k=(oldAddress (oldAddress (wireMarksAddress k))).val at H
  exact (Nat.ne_of_lt L) H.symm

/-- Actual marker-only suffix from the ordinary serializer's reached
    rewound two-tape observation. The literal C0 wire and its head are
    unchanged, all off-marker owners are retained, and the marker is
    virgin. This is not a claim that carry role 6 has been retired. -/
theorem mountedWarmSerialMarker₃ (k : Nat) (p : List Bool)
    (b : Fin (tapes₃ k+1) → Tape Bool)
    (W : b (warmSerialC0Input₃ k)=Tape.mk₁ p)
    (M : b (warmSerialMark₃ k)=Tape.mk₁ (List.replicate p.length true)) :
    let z := Function.update b (warmSerialMark₃ k) (Tape.mk₁ [])
    (warmMarkerMachine (warmSerialMark₃ k)).runToHalt (p.length+1) (.erase,b)=
      some (p.length+1,(.ready,z)) ∧
    z (warmSerialC0Input₃ k)=Tape.mk₁ p ∧ z (warmSerialMark₃ k)=Tape.mk₁ [] ∧
    ∀ j, j≠warmSerialMark₃ k → z j=b j := by
  intro z
  refine ⟨warmMarker_first (warmSerialMark₃ k) p.length b M,?_,?_,?_⟩
  · simpa only [z,Function.update_of_ne (warmSerial_wire_ne_mark₃ k)] using W
  · change Function.update b (warmSerialMark₃ k) (Tape.mk₁ []) (warmSerialMark₃ k)=_
    rw [Function.update_self]
  · intros j J
    exact Function.update_of_ne J _ _

/- Marker and role 6 retire together on the same live rows. -/

/-- The existing marker row still determines the clock. On a marked
    row, retire one occupied cell of the already consumed role6 pair in
    parallel. At its real blank, leave it parked. The unchanged final
    marker boundary is the only readiness guard. -/
def warmMarkerAndPairRow {Q : Type} {N : Nat} (m : Fin N) (a : Pair N)
    (serialized markerReady : Q) (h : Fin N → Bool) : Option (Q × Row N) :=
  let base := warmMarkerRow m serialized markerReady h
  if h m then
    some (base.1,if h (a false) then setPair base.2 a false false .right else base.2)
  else if h (a false) || h (a true) then none else some base

private theorem warmRetire_eraseHead (x : Bool) (xs : List Bool) :
    ((Tape.mk₁ (x::xs)).write false).move .right=Tape.mk₁ xs := by
  have B : ListBlank.mk ([false] : List Bool)=ListBlank.mk [] :=
    Quotient.sound' (Or.inr ⟨1,rfl⟩)
  simp only [Tape.mk₁,Tape.mk₂,Tape.write_mk',ListBlank.tail_mk,List.tail_cons,
    ListBlank.cons_mk,Tape.move_right_mk',ListBlank.head_mk,List.headI_cons,B]

private structure WarmRetireApart {N : Nat} (m : Fin N) (a : Pair N) : Prop where
  mark : ∀ v, a v≠m
  pair : a false≠a true

private def WarmRetireFrame {N : Nat} (m : Fin N) (a : Pair N)
    (b z : Fin N → Tape Bool) : Prop :=
  ∀ j, j≠m → (∀ v, j≠a v) → z j=b j

private theorem warmRetire_step {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (b : Fin N → Tape Bool) (s t : Q) (row : Row N)
    (E : A.transition s (fun j => (b j).head)=some (t,row)) :
    A.step (s,b)=some (t,fun j => recordApply (row j) (b j)) := by
  unfold FixedBitMultitape.step
  change (A.transition s (fun j => (b j).head)).map _=_
  rw [E]
  rfl

private def WarmRetireLive {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (n : Nat) (s t : FixedBitMultitape.Config Q N) : Prop :=
  A.run n s=t ∧ ∀ j<n, A.step (A.run j s)≠none

private theorem warmRetire_cons {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    {n : Nat} {s t u : FixedBitMultitape.Config Q N}
    (E : A.step s=some t) (T : WarmRetireLive A n t u) :
    WarmRetireLive A (n+1) s u := by
  refine ⟨by simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
    using T.1,?_⟩
  intro j J
  cases j with
  | zero =>
    change A.step s≠none
    rw [E]
    exact Option.some_ne_none _
  | succ j =>
    simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using
      T.2 j (Nat.lt_of_succ_lt_succ J)

private theorem warmRetire_one {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    {s t : FixedBitMultitape.Config Q N} (E : A.step s=some t) :
    WarmRetireLive A 1 s t :=
  warmRetire_cons A E ⟨rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩

/-- Proof is in the caller's actual controller. There is no separate
    retirement machine, no local halt transported after markerReady,
    and no extra clock for role6. -/
private theorem warmMarkerAndPair_live {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (m : Fin N) (a : Pair N) (D : WarmRetireApart m a) (serialized markerReady : Q)
    (Go : ∀ h, A.transition serialized h=warmMarkerAndPairRow m a serialized markerReady h)
    (n : Nat) (xs : List Bool) (b : Fin N → Tape Bool) (Fit : xs.length≤n)
    (Mark : b m=Tape.mk₁ (List.replicate n true))
    (Raw : ∀ v, b (a v)=prepackedWordTape [] xs v) :
    ∃ z, WarmRetireLive A (n+1) (serialized,b) (markerReady,z) ∧
      z m=Tape.mk₁ [] ∧ (∀ v, z (a v)=Tape.mk₁ []) ∧ WarmRetireFrame m a b z := by
  induction n generalizing xs b with
  | zero =>
    have E : xs=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero Fit)
    subst xs
    let h := fun j => (b j).head
    have Hm : h m=false := by rw [show h m=(b m).head from rfl,Mark]; rfl
    have Ha (v : Bool) : h (a v)=false := by
      change (b (a v)).head=false
      rw [Raw]
      cases v <;> rfl
    have G : A.transition serialized h=some (markerReady,hold h) := by
      rw [Go]
      simp only [warmMarkerAndPairRow,warmMarkerRow,Hm,Ha,Bool.false_eq_true,Bool.or_self,ite_false]
    have J : A.step (serialized,b)=some (markerReady,b) := by
      have K := warmRetire_step A b serialized markerReady (hold h) G
      exact K.trans (congrArg (fun z => some (markerReady,z)) (funext fun j => Tape.write_self (b j)))
    exact ⟨b,warmRetire_one A J,Mark,fun v => (Raw v).trans (by cases v <;> rfl),
      fun _ _ _ => rfl⟩
  | succ n ih =>
    let h := fun j => (b j).head
    let active := match xs with | [] => false | _::_ => true
    let mr := put (hold h) m (false,some .right)
    let row := if active then setPair mr a false false .right else mr
    let z := fun j => recordApply (row j) (b j)
    have Hm : h m=true := by rw [show h m=(b m).head from rfl,Mark,List.replicate_succ]; rfl
    have Ha : h (a false)=active := by
      change (b (a false)).head=active
      rw [Raw,recordWordHead]
      cases xs <;> rfl
    have G : A.transition serialized h=some (serialized,row) := by
      rw [Go]
      simp only [warmMarkerAndPairRow,warmMarkerRow,Hm,Ha,ite_true,mr,row]
    have Step : A.step (serialized,b)=some (serialized,z) := warmRetire_step A b _ _ row G
    have Rm : row m=(false,some .right) := by
      cases H : active <;> simp [row,H,mr,setPair,put,(D.mark false).symm,(D.mark true).symm]
    have Ra (v : Bool) : row (a v)=if active then (false,some .right) else (h (a v),none) := by
      cases H : active <;> cases v <;>
        simp [row,H,mr,setPair,put,hold,D.mark,D.pair]
    have M' : z m=Tape.mk₁ (List.replicate n true) := by
      change recordApply (row m) (b m)=_
      rw [Rm,Mark,List.replicate_succ]
      exact warmRetire_eraseHead true (List.replicate n true)
    have A' (v : Bool) : z (a v)=prepackedWordTape [] xs.tail v := by
      change recordApply (row (a v)) (b (a v))=_
      rw [Ra,Raw]
      cases xs with
      | nil =>
        change (prepackedWordTape [] [] v).write (b (a v)).head=prepackedWordTape [] [] v
        rw [Raw,Tape.write_self]
      | cons x ys =>
        change ((Tape.mk₁ (wordBitCode x v :: ys.map (fun t => wordBitCode t v))).write
          false).move .right = Tape.mk₁ (ys.map (fun t => wordBitCode t v))
        exact warmRetire_eraseHead (wordBitCode x v) (ys.map fun t => wordBitCode t v)
    have K : WarmRetireFrame m a b z := by
      intro j J U
      change recordApply (row j) (b j)=b j
      have R : row j=(h j,none) := by
        cases H : active <;> simp [row,H,mr,put,setPair,hold,J,U false,U true]
      rw [R]
      exact Tape.write_self _
    have S : xs.tail.length≤n := by
      cases xs with
      | nil => exact Nat.zero_le _
      | cons x ys => exact Nat.le_of_succ_le_succ Fit
    obtain ⟨out,L,P,V,F⟩ := ih xs.tail z S M' A'
    exact ⟨out,warmRetire_cons A Step L,P,V,fun j J U => (F j J U).trans (K j J U)⟩

/-- The selected warm operand pair, already allocated before the
    first cold call, now distinct from the original marker and C0. -/
def warmSerialOperand₃ (k : Nat) (v : Bool) : Fin (tapes₃ k+1) :=
  (address₃ k 6 v).castSucc

private theorem warmSerial_operand_retire_apart₃ (k : Nat) :
    WarmRetireApart (warmSerialMark₃ k) (warmSerialOperand₃ k) := by
  constructor
  · intro v E
    have H := congrArg Fin.val E
    cases v
    · change 3*engineSpan k+33=3*engineSpan k+22 at H
      omega
    · change 3*engineSpan k+34=3*engineSpan k+22 at H
      omega
  · intro E
    have H := congrArg Fin.val E
    change 3*engineSpan k+33=3*engineSpan k+34 at H
    omega

private theorem warmSerial_c0_ne_operand₃ (k : Nat) (v : Bool) :
    warmSerialC0Input₃ k≠warmSerialOperand₃ k v := by
  intro E
  have H := congrArg Fin.val E
  cases v
  · change 0*engineSpan k+1=3*engineSpan k+33 at H
    omega
  · change 0*engineSpan k+1=3*engineSpan k+34 at H
    omega

private theorem warmSerial_divisor_frame₃ (k : Nat) (b z : Fin (tapes₃ k+1) → Tape Bool)
    (K : WarmRetireFrame (warmSerialMark₃ k) (warmSerialOperand₃ k) b z) (v : Bool) :
    z (oldAddress (divisorAddress k v)).castSucc=b (oldAddress (divisorAddress k v)).castSucc := by
  apply K
  · intro E
    have H := congrArg Fin.val E
    cases v
    · change 3*engineSpan k+23=3*engineSpan k+22 at H
      omega
    · change 3*engineSpan k+24=3*engineSpan k+22 at H
      omega
  · intro u E
    have H := congrArg Fin.val E
    cases v <;> cases u
    · change 3*engineSpan k+23=3*engineSpan k+33 at H; omega
    · change 3*engineSpan k+23=3*engineSpan k+34 at H; omega
    · change 3*engineSpan k+24=3*engineSpan k+33 at H; omega
    · change 3*engineSpan k+24=3*engineSpan k+34 at H; omega

/-- Occupancy witness for a genuine operand field, regardless of its
    order or whether the other input was an independent fixed base. -/
theorem warmSerial_fieldFits (xs : List Bool) (fields : List (List Bool)) (M : xs ∈ fields) :
    xs.length≤(bootWire fields).length := by
  induction fields with
  | nil => exact (List.not_mem_nil M).elim
  | cons hd tl ih =>
    change xs.length≤(prepackedField hd++bootWire tl).length
    rw [List.length_append,fieldEncodedLength]
    rcases List.mem_cons.mp M with H | H
    · subst hd; omega
    · have R := ih H
      omega

/-- The exact final serialized wire survives, both consumed role6
    rails and the old marker are now virgin, on the same board. The
    charge is the original marker pass, not a second erase call. -/
theorem mountedWarmSerialRetire₃ {Q : Type} (k : Nat)
    (A : FixedBitMultitape Q (tapes₃ k+1)) (serialized markerReady : Q)
    (Go : ∀ h, A.transition serialized h=
      warmMarkerAndPairRow (warmSerialMark₃ k) (warmSerialOperand₃ k) serialized markerReady h)
    (raw packet : List Bool) (b : Fin (tapes₃ k+1) → Tape Bool)
    (Fit : raw.length≤packet.length)
    (Wire : b (warmSerialC0Input₃ k)=Tape.mk₁ packet)
    (Mark : b (warmSerialMark₃ k)=Tape.mk₁ (List.replicate packet.length true))
    (Raw : ∀ v, b (warmSerialOperand₃ k v)=prepackedWordTape [] raw v) :
    ∃ z, WarmRetireLive A (packet.length+1) (serialized,b) (markerReady,z) ∧
      z (warmSerialC0Input₃ k)=Tape.mk₁ packet ∧ z (warmSerialMark₃ k)=Tape.mk₁ [] ∧
      (∀ v, z (warmSerialOperand₃ k v)=Tape.mk₁ []) ∧
      (∀ v, z (oldAddress (divisorAddress k v)).castSucc=
        b (oldAddress (divisorAddress k v)).castSucc) ∧
      WarmRetireFrame (warmSerialMark₃ k) (warmSerialOperand₃ k) b z := by
  obtain ⟨z,L,M,V,K⟩ := warmMarkerAndPair_live A (warmSerialMark₃ k) (warmSerialOperand₃ k)
    (warmSerial_operand_retire_apart₃ k) serialized markerReady Go packet.length raw b Fit Mark Raw
  exact ⟨z,L,(K _ (warmSerial_wire_ne_mark₃ k) (warmSerial_c0_ne_operand₃ k)).trans Wire,M,V,
    warmSerial_divisor_frame₃ k b z K,K⟩

/- The serializer's board includes the existing reset-meter tape. -/

open Polynomial
open PrimeFieldFactorization.PublicFactorOutputCodec
open PrimeFieldFactorization.PublicFactorInputCodec

private structure WarmSerialSourceApart₃ (k : Nat) (a : Pair (tapes₃ k+1)) : Prop where
  wire : ∀ v, warmSerialC0Input₃ k ≠ a v
  mark : ∀ v, warmSerialMark₃ k ≠ a v
  pair : a false ≠ a true

set_option maxHeartbeats 1500000 in
/-- An optional *already owned* fixed multiply operand. The disjointness
from the actual residue makes the later destructive role6 retirement safe.
The square path uses no such loan. -/
structure WarmSerialBase₃ (k : Nat) where
  address : Pair (tapes₃ k+1)
  wire : ∀ v : Bool, warmSerialC0Input₃ k ≠ address v
  mark : ∀ v : Bool, warmSerialMark₃ k ≠ address v
  pair : address false ≠ address true
  operand : ∀ v u : Bool, address v ≠ warmSerialOperand₃ k u

private def warmSerialLoan₃ (k : Nat) (i : Fin 8) (v : Bool) : Fin (tapes₃ k+1) :=
  (oldAddress (oldAddress (loanAtIndex k i v))).castSucc

def warmSerialCount₃ (k : Nat) (v : Bool) : Fin (tapes₃ k+1) :=
  (oldAddress (c2CountAddress k v)).castSucc

/-- Logical parser positions, not physical owner identifiers. With no
independent base, positions 0 and 1 visit the same physical pair twice. -/
def warmSerialSource₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (j : Fin 9) : Pair (tapes₃ k+1) :=
  match j.val with
  | 0 => warmSerialOperand₃ k
  | 1 => match base with
    | none => warmSerialOperand₃ k
    | some a => a.address
  | 2 => warmSerialLoan₃ k 1
  | 3 => warmSerialLoan₃ k 2
  | 4 => warmSerialLoan₃ k 3
  | 5 => warmSerialCount₃ k
  | 6 => warmSerialLoan₃ k 5
  | 7 => warmSerialLoan₃ k 6
  | _ => warmSerialLoan₃ k 7

private def warmSerialSourceOffset₃ (j : Fin 9) : Nat :=
  match j.val with
  | 0 | 1 => 33
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 25
  | 6 => 10
  | 7 => 12
  | _ => 14

private theorem warmSerialSourceVal₃ (k : Nat) (j : Fin 9) (v : Bool) :
    (warmSerialSource₃ k none j v).val=3*engineSpan k+warmSerialSourceOffset₃ j+bitOffset v := by
  fin_cases j <;> cases v <;> rfl

private theorem warmSerialFixedApart₃ (k : Nat) (j : Fin 9) :
    WarmSerialSourceApart₃ k (warmSerialSource₃ k none j) := by
  constructor
  · intro v E
    have H := congrArg Fin.val E
    change 0*engineSpan k+1=(warmSerialSource₃ k none j v).val at H
    rw [warmSerialSourceVal₃] at H
    fin_cases j <;> simp only [warmSerialSourceOffset₃] at H <;> omega
  · intro v E
    have H := congrArg Fin.val E
    change 3*engineSpan k+22=(warmSerialSource₃ k none j v).val at H
    rw [warmSerialSourceVal₃] at H
    fin_cases j <;> cases v <;> simp only [warmSerialSourceOffset₃,bitOffset,ite_true,
      Bool.false_eq_true,ite_false] at H <;> omega
  · intro E
    have H := congrArg Fin.val E
    rw [warmSerialSourceVal₃,warmSerialSourceVal₃] at H
    simp only [bitOffset,ite_true,Bool.false_eq_true,ite_false] at H
    omega

private theorem warmSerialSourceApart₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (j : Fin 9) : WarmSerialSourceApart₃ k (warmSerialSource₃ k base j) := by
  cases base with
  | none => exact warmSerialFixedApart₃ k j
  | some a =>
    by_cases J : j=1
    · subst j
      exact ⟨a.wire,a.mark,a.pair⟩
    · have E : warmSerialSource₃ k (some a) j=warmSerialSource₃ k none j := by
        fin_cases j <;> first | exact (J rfl).elim | rfl
      rw [E]
      exact warmSerialFixedApart₃ k j

private def warmSerialWiden₃ {l n : Nat} (E : ResidentTapeLanes l n) :
    ResidentTapeLanes l (n+1) where
  address i := (E.address i).castSucc
  select j := if H : j.val<n then E.select ⟨j.val,H⟩ else none
  selected i := by
    change (if H : (E.address i).val<n then E.select ⟨(E.address i).val,H⟩ else none)=some i
    rw [dite_eq_left (E.address i).isLt]
    exact E.selected i
  exactSelect j i H := by
    change (if J : j.val < n then E.select ⟨j.val,J⟩ else none)=some i at H
    by_cases J : j.val < n
    · rw [dite_eq_left J] at H
      have Key : E.address i = ⟨j.val,J⟩ := E.exactSelect ⟨j.val,J⟩ i H
      exact Fin.ext (congrArg (fun v : Fin n => v.val) Key)
    · rw [dite_eq_right J] at H
      cases H

private def warmSerialPortIndex₃ (suffix : Bool) (i : Fin 8) : Fin 9 :=
  if suffix then i.succ else 0

private def warmSerialPorts₃ (k : Nat) (base : Option (WarmSerialBase₃ k)) (suffix : Bool) :
    Ports k (tapes₃ k+1) :=
  let append (i : Fin 8) :=
    let j := warmSerialPortIndex₃ suffix i
    let a := warmSerialSource₃ k base j
    let G := warmSerialSourceApart₃ k base j
    three (warmSerialC0Input₃ k) (a false) (a true) (G.wire false) (G.wire true) G.pair
  { C0 := warmSerialWiden₃ (includeLanes (includeLanes (engine k 0)))
    -- The old relay calls its output wire C1's input. Here its role is
    -- the original *C0* input; no engine runs in the serializer.
    C1 := warmSerialWiden₃ (includeLanes (includeLanes (engine k 0)))
    C2 := warmSerialWiden₃ (includeLanes (includeLanes (engine k 2)))
    decode := append 0
    append := append
    a := warmSerialOperand₃ k
    tmp := fun v => (oldAddress (oldAddress (temporaryAddress k v))).castSucc
    highMarks := fun v => (oldAddress (oldAddress (highMarksAddress k v))).castSucc
    wmark := warmSerialMark₃ k }

private theorem warmSerialLast₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (suffix : Bool) (i : Fin 8) (v : Bool) :
    last (warmSerialPorts₃ k base suffix) i v=
      warmSerialSource₃ k base (warmSerialPortIndex₃ suffix i) v := by
  cases v <;> rfl

private theorem warmSerialLayout₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (suffix : Bool) (i : Fin 8) :
    FieldLayout (warmSerialPorts₃ k base suffix) i := by
  refine ⟨rfl,warmSerial_wire_ne_mark₃ k,?_⟩
  intro v
  rw [warmSerialLast₃]
  exact (warmSerialSourceApart₃ k base (warmSerialPortIndex₃ suffix i)).mark v

inductive WarmSerialPhase₃ where
  | prefix (phase : Mid)
  | rest (phase : Mid)
  | serialized
  | markerReady
  deriving DecidableEq, Fintype

/-- Position zero uses the old last-field exit. The unchanged eight
old field labels then drive actual logical positions one through eight. -/
def warmSerialStart₃ : WarmSerialPhase₃ := .prefix (.field 7 false)

private def warmSerialPrefixTag₃ (q : Mid) : WarmSerialPhase₃ :=
  if q=.wireStart then .rest (.field 0 false) else .prefix q

private def warmSerialRestTag₃ (q : Mid) : WarmSerialPhase₃ :=
  if q=.issue then .serialized else .rest q

private def warmSerialPrefixCore₃ (P : Ports k N) : FixedBitMultitape Mid N :=
  ⟨inferInstance, fun q h => if q=.wireStart then none else advanceMid P q h⟩

private theorem warmSerialPrefixRows₃ (P : Ports k N) :
    FieldRows (warmSerialPrefixCore₃ P) P 7 .wireStart :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The first paid field exit switches to the old eight-field loop in
the same physical restore row. The original final rewind changes control
directly to 'serialized'. There are no extra phase-advance rows. -/
def warmSerialRow₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (q : WarmSerialPhase₃) (h : Fin (tapes₃ k+1) → Bool) :
    Option (WarmSerialPhase₃ × Row (tapes₃ k+1)) :=
  match q with
  | .prefix r =>
    ((warmSerialPrefixCore₃ (warmSerialPorts₃ k base false)).transition r h).map
      (fun (t,row) => (warmSerialPrefixTag₃ t,row))
  | .rest r =>
    (advanceMid (warmSerialPorts₃ k base true) r h).map
      (fun (t,row) => (warmSerialRestTag₃ t,row))
  | .serialized =>
    warmMarkerAndPairRow (warmSerialMark₃ k) (warmSerialOperand₃ k) .serialized .markerReady h
  | .markerReady => none

def warmSerialMachine₃ (k : Nat) (base : Option (WarmSerialBase₃ k)) :
    FixedBitMultitape WarmSerialPhase₃ (tapes₃ k+1) :=
  ⟨inferInstance,warmSerialRow₃ k base⟩

private theorem warmSerialLift₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (A : FixedBitMultitape Mid (tapes₃ k+1)) (tag : Mid → WarmSerialPhase₃)
    (Rows : ∀ {q t h r}, A.transition q h=some (t,r) →
      warmSerialRow₃ k base (tag q) h=some (tag t,r))
    {n : Nat} {s z : FixedBitMultitape.Config Mid (tapes₃ k+1)}
    (L : fieldLive A n s z) :
    WarmRetireLive (warmSerialMachine₃ k base) n (tag s.1,s.2) (tag z.1,z.2) := by
  let B := warmSerialMachine₃ k base
  let lift (u : FixedBitMultitape.Config Mid (tapes₃ k+1)) :
      FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1) := (tag u.1,u.2)
  have Step {s t : FixedBitMultitape.Config Mid (tapes₃ k+1)}
      (E : A.step s=some t) : B.step (lift s)=some (lift t) := by
    rcases s with ⟨q,b⟩
    unfold FixedBitMultitape.step at E ⊢
    cases H : A.transition q (fun j => (b j).head) with
    | none => rw [H] at E; cases E
    | some a =>
      rcases a with ⟨u,r⟩
      rw [H] at E
      cases E
      change (warmSerialRow₃ k base (tag q) (fun j => (b j).head)).map _=_
      rw [Rows H]
      rfl
  have Run (j : Nat) (J : j≤n) :
      B.run j (lift s)=lift (A.run j s) :=
    live_prefix A B lift (fun E => Step E) j s (fun a K => L.2 a (K.trans_le J))
  change WarmRetireLive B n (lift s) (lift z)
  refine ⟨(Run n le_rfl).trans (congrArg lift L.1),?_⟩
  intro j J
  rw [Run j J.le]
  cases E : A.step (A.run j s) with
  | none => exact (L.2 j J E).elim
  | some t => rw [Step E]; exact Option.some_ne_none _

private theorem warmSerialJoin₃ {k : Nat} {base : Option (WarmSerialBase₃ k)}
    {i j : Nat} {s t u : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1)}
    (P : WarmRetireLive (warmSerialMachine₃ k base) i s t)
    (Q : WarmRetireLive (warmSerialMachine₃ k base) j t u) :
    WarmRetireLive (warmSerialMachine₃ k base) (i+j) s u := by
  refine ⟨by rw [FixedBitMultitape.run_add,P.1]; exact Q.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact P.2 l H
  · have K : l - i < j := by omega
    rw [show l = i + (l - i) by omega,FixedBitMultitape.run_add,P.1]
    exact Q.2 _ K

/-- All flags and coefficient digits are carried by the *physical*
occupied pairs. Equal payload words do not imply equal addresses. -/
def WarmSerialWords₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (b : Fin (tapes₃ k+1) → Tape Bool) (payload : Fin 9 → List Bool) : Prop :=
  ∀ j v, b (warmSerialSource₃ k base j v)=prepackedWordTape [] (payload j) v

private theorem warmSerialTicks_fields₃ (ws : Fin 8 → List Bool) (js : List (Fin 8)) :
    listedFieldTicks ws js=3*(js.map (fun j => (ws j).length)).sum+3*js.length := by
  induction js with
  | nil => rfl
  | cons j js IH =>
    change (3*(ws j).length+3)+listedFieldTicks ws js=
      3*((ws j).length+(js.map (fun i => (ws i).length)).sum)+3*(js.length+1)
    rw [IH]
    omega

def warmSerialClock₃ (payload : Fin 9 → List Bool) : Nat := 5*denseFieldSize payload+38

/-- The actual reset-board serializer. It stops before either the
destructive marker/role6 retirement or the next C0 loader. No mounted
word is recreated, including the meter, F/B, and every read loan. -/
theorem mountedWarmSerial₃ (k : Nat) (base : Option (WarmSerialBase₃ k))
    (b : Fin (tapes₃ k+1) → Tape Bool) (payload : Fin 9 → List Bool)
    (Heads : WarmSerialWords₃ k base b payload)
    (W : b (warmSerialC0Input₃ k)=Tape.mk₁ [])
    (M : b (warmSerialMark₃ k)=Tape.mk₁ []) :
    let packet := bootWire (List.ofFn payload)
    ∃ z, WarmRetireLive (warmSerialMachine₃ k base) (warmSerialClock₃ payload)
      (warmSerialStart₃,b) (.serialized,z) ∧
      z (warmSerialC0Input₃ k)=Tape.mk₁ packet ∧
      z (warmSerialMark₃ k)=Tape.mk₁ (List.replicate packet.length true) ∧
      WarmSerialWords₃ k base z payload ∧
      ∀ a, a≠warmSerialC0Input₃ k → a≠warmSerialMark₃ k → z a=b a := by
  intro packet
  let P := warmSerialPorts₃ k base false
  let Q := warmSerialPorts₃ k base true
  let A := warmSerialPrefixCore₃ P
  let fields : Fin 8 → List Bool := fun i => payload i.succ
  let js : List (Fin 8) := List.finRange 8
  have Pview : FieldView P 7 b [] (payload 0) [] [] := by
    refine ⟨?_,W,M⟩
    intro v
    rw [show last P 7 v=warmSerialSource₃ k base 0 v from warmSerialLast₃ k base false 7 v]
    exact Heads 0 v
  obtain ⟨c,L,C,Park₁⟩ := fieldExact A P 7 (warmSerialLayout₃ k base false 7)
    (warmSerialPrefixRows₃ P) b (payload 0) [] [] Pview
  have PrefixRow {q t h r} (H : A.transition q h=some (t,r)) :
      warmSerialRow₃ k base (warmSerialPrefixTag₃ q) h=some (warmSerialPrefixTag₃ t,r) := by
    by_cases J : q=.wireStart
    · subst q
      change none=some _ at H
      cases H
    · have E : (warmSerialPrefixCore₃ (warmSerialPorts₃ k base false)).transition q h=
          some (t,r) := H
      simp only [warmSerialPrefixTag₃,J,ite_false,warmSerialRow₃,E,Option.map_some]
  have First := warmSerialLift₃ k base A warmSerialPrefixTag₃ (fun E => PrefixRow E) L
  have First' : WarmRetireLive (warmSerialMachine₃ k base) (3*(payload 0).length+3)
      (warmSerialStart₃,b) (.rest (.field 0 false),c) := First
  have Parked : fieldLoanHeads Q fields c := by
    intro i v
    rw [show last Q i v=warmSerialSource₃ k base i.succ v from warmSerialLast₃ k base true i v]
    have D := warmSerialSourceApart₃ k base i.succ
    exact (Park₁ _ (D.wire v).symm (D.mark v).symm).trans (Heads i.succ v)
  have Chain : fieldChain js=true := by decide
  obtain ⟨d,R,Dw,Dm,Park₂⟩ := fieldListed (recordMachine Q) Q fieldNext
    (warmSerialLayout₃ k base true) (recordFieldRows Q) fields js Chain c
    ((prepackedField (payload 0)).reverse++[]) (List.replicate (2*(payload 0).length+1) true++[])
    Parked C.data C.marks
  have Split : packet=prepackedField (payload 0)++listedFieldBits fields js := by
    dsimp only [packet]
    rw [List.ofFn_succ]
    simp only [bootWire,List.flatMap_cons,listedFieldBits,js,List.ofFn_eq_map,List.flatMap_map,
      fields]
  have RewindW : d (wire Q)=Tape.mk₂ packet.reverse [] := by
    rw [Split,List.reverse_append]
    simpa only [List.append_nil] using Dw
  have RewindM : d Q.wmark=Tape.mk₂ (List.replicate packet.length true) [] := by
    rw [Split,List.length_append,fieldEncodedLength,
      Nat.add_comm (2*(payload 0).length+1),List.replicate_add]
    simpa only [List.append_nil] using Dm
  obtain ⟨z,End,Zw,Zm,Park₃⟩ := advanceMid_wire_exact Q (warmSerial_wire_ne_mark₃ k)
    d packet RewindW RewindM
  have RestRow {q t h r} (H : (recordMachine Q).transition q h=some (t,r)) :
      warmSerialRow₃ k base (warmSerialRestTag₃ q) h=some (warmSerialRestTag₃ t,r) := by
    by_cases J : q=.issue
    · subst q
      change none=some _ at H
      cases H
    · have E : advanceMid (warmSerialPorts₃ k base true) q h=some (t,r) := H
      simp only [warmSerialRestTag₃,J,ite_false,warmSerialRow₃,E,Option.map_some]
  have Tail : recordLive Q (listedFieldTicks fields js) (.field 0 false,c) (.wireStart,d) := R
  have Rest := warmSerialLift₃ k base (recordMachine Q) warmSerialRestTag₃
    (fun E => RestRow E) (recordLive_join Q Tail End)
  have Rest' : WarmRetireLive (warmSerialMachine₃ k base)
      (listedFieldTicks fields js+(packet.length+2))
      (.rest (.field 0 false),c) (.serialized,z) := Rest
  have Sum : denseFieldSize payload=(payload 0).length+(js.map (fun j => (fields j).length)).sum := by
    rw [denseFieldSize,List.ofFn_succ]
    simp only [List.map_cons,List.sum_cons,js,List.ofFn_eq_map,List.map_map,Function.comp_def,fields]
  have Clock : (3*(payload 0).length+3)+(listedFieldTicks fields js+(packet.length+2))=
      warmSerialClock₃ payload := by
    rw [warmSerialTicks_fields₃,show js.length=8 by decide,
      show packet.length=2*denseFieldSize payload+9 from denseFieldWireLength payload,warmSerialClock₃]
    omega
  have Joined := warmSerialJoin₃ First' Rest'
  rw [Clock] at Joined
  have Frame (j) (JW : j≠warmSerialC0Input₃ k) (JM : j≠warmSerialMark₃ k) :
      z j=b j := (Park₃ j JW JM).trans ((Park₂ j JW JM).trans (Park₁ j JW JM))
  refine ⟨z,Joined,Zw,Zm,?_,Frame⟩
  intro i v
  have D := warmSerialSourceApart₃ k base i
  exact (Frame _ (D.wire v).symm (D.mark v).symm).trans (Heads i v)

/-- The arithmetic loader's input word is in exactly the same padded
coefficient format as the warm carry. Interior and high zero records
are explicit width-m all-false records of the same word. -/
theorem warmSerialOperand_pad₃ {p : Nat} [Fact p.Prime] (e : Nat) (R : (ZMod p)[X]) :
    rawCoefficients (denseCoeffs R (e+1))=
      (residentDenseCoefficients (rawWidth p) e R).flatten := by
  change ((denseCoeffs R (e+1)).map (fun c : ZMod p => canonicalBits (rawWidth p) c.val)).flatten=_
  simp only [residentDenseCoefficients,List.map_map,Function.comp_def]

/-- These are the old outer loans, *not* the nine loader slots.
Slot 4 here is the shorter product count, and is not borrowed. -/
def warmSerialOldLoans₃ (p e a : Nat) (Bword : List Bool) : Fin 8 → List Bool :=
  let m := rawWidth p
  let w := m+a
  ![Bword,canonicalBits w (2^w/p),canonicalBits (m+1) p,List.replicate w false,
    List.replicate (2*e-1) true,List.replicate m false,List.replicate m false,List.replicate a false]

/-- Native C0 encoding of the selected multiply or square. Both inputs
use e+1 fixed-width records, even for the zero polynomial. -/
def warmSerialFixedFPayload₃ {k p : Nat} [Fact p.Prime]
    (e a : Nat) (R : (ZMod p)[X]) (rhs : Option (WarmSerialBase₃ k × (ZMod p)[X])) :
    Fin 9 → List Bool :=
  let m := rawWidth p
  let w := m+a
  let Y := match rhs with | none => R | some (_,G) => G
  denseFieldPayload (residentDenseCoefficients m e R).flatten
    (residentDenseCoefficients m e Y).flatten (canonicalBits w (2^w/p))
    (canonicalBits (m+1) p) (List.replicate w false) (List.replicate (2*e+1) true)
    (List.replicate m false) (List.replicate m false) (List.replicate a false)

/-- Authenticate the nine emitted words from the same reached/reset
physical board. In the square case both admissible positions use Raw;
in the multiply case the separate Base is an explicit live premise.
No fixed base is extracted from F, B, or a duplicate residue. -/
theorem warmSerialFixedFWords₃ {k p : Nat} [Fact p.Prime] (e a : Nat)
    (R : (ZMod p)[X]) (rhs : Option (WarmSerialBase₃ k × (ZMod p)[X]))
    (b : Fin (tapes₃ k+1) → Tape Bool) (Bword : List Bool)
    (Raw : ∀ v, b (warmSerialOperand₃ k v)=
      prepackedWordTape [] (rawCoefficients (denseCoeffs R (e+1))) v)
    (Base : ∀ U G, rhs=some (U,G) → ∀ v, b (U.address v)=
      prepackedWordTape [] (rawCoefficients (denseCoeffs G (e+1))) v)
    (Loans : originalLoanHeads k (warmSerialOldLoans₃ p e a Bword)
      (fun j => b (oldAddress (oldAddress j)).castSucc))
    (Count : ∀ v, b (warmSerialCount₃ k v)=prepackedWordTape [] (List.replicate (2*e+1) true) v) :
    WarmSerialWords₃ k (rhs.map Prod.fst) b (warmSerialFixedFPayload₃ e a R rhs) := by
  have Padded (v : Bool) : b (warmSerialOperand₃ k v)=
      prepackedWordTape [] (residentDenseCoefficients (rawWidth p) e R).flatten v := by
    rw [← warmSerialOperand_pad₃]
    exact Raw v
  have Loan (i : Fin 8) (v : Bool) :
      b (warmSerialLoan₃ k i v)=prepackedWordTape [] (warmSerialOldLoans₃ p e a Bword i) v := by
    cases v
    · exact Loans i false
    · exact Loans i true
  intro j v
  fin_cases j
  · exact Padded v
  · cases rhs with
    | none => exact Padded v
    | some U =>
      rcases U with ⟨loan,G⟩
      have H := Base loan G rfl v
      rw [warmSerialOperand_pad₃] at H
      exact H
  · exact Loan 1 v
  · exact Loan 2 v
  · exact Loan 3 v
  · exact Count v
  · exact Loan 5 v
  · exact Loan 6 v
  · exact Loan 7 v

/-- Sufficient marker extent for the fused role6 retirement, using
literal logical field zero of the very same packet. -/
theorem warmSerialOperand_fits₃ {k p : Nat} [Fact p.Prime] (e a : Nat)
    (R : (ZMod p)[X]) (rhs : Option (WarmSerialBase₃ k × (ZMod p)[X])) :
    (rawCoefficients (denseCoeffs R (e+1))).length≤
      (bootWire (List.ofFn (warmSerialFixedFPayload₃ e a R rhs))).length := by
  rw [warmSerialOperand_pad₃]
  apply warmSerial_fieldFits
  rw [List.ofFn_eq_map]
  exact List.mem_map.mpr ⟨0,by decide,rfl⟩

end ColdFinalRelay

namespace F7Fixture

open ColdSecondRelay ColdFinalRelay

private def c2ReturnRaw (xs : List Nat) : List Bool := packFixedBlocks 3 xs
private def c2ReturnPacked (xs : List Nat) : List PackedCell :=
  framedWords (xs.map (canonicalBits 3))

private def c2A7 := c2ReturnRaw [3,1,2,1,3]
private def c2FQ7 := c2ReturnRaw [6,1,3,1,3]
private def c2Width7 := List.replicate 3 false
private def c2Prime7 := canonicalBits 4 7
def c2R7 := c2ReturnPacked [4,0,6]

/-- These are observations of the seven real pairs *after C2*. At
this point A is still on bit 8, not at either end. The FQ pair is
the paid C2 drain's original restored arithmetic output. -/
def c2ReturnIn7 (b : Fin (tapes₃ 2) → Tape Bool) : Prop :=
  ∀ (i : Fin 7) (v : Bool), b (address₃ 2 i v)=
    match i.val with
    | 0 => prepackedWordTape (c2A7.take 8).reverse (c2A7.drop 8) v
    | 1 => prepackedWordTape [] c2FQ7 v
    | 2 => prepackedWordTape [] c2Width7 v
    | 3 => prepackedWordTape [] c2Prime7 v
    | _ => Tape.mk₂ [] []

private def repPacked₃ (l r : List PackedCell) (v : Bool) : Rep :=
  repOf (l.map (fun x => macPackedCode x v)) (r.map (fun x => macPackedCode x v))

private theorem repPacked₃_eq (l r : List PackedCell) (v : Bool) :
    repTape (repPacked₃ l r v)=macPackedTape ⟨l,r⟩ v := repOf_tape _ _

private def retIn7 (i : Fin 7) (v : Bool) : Rep :=
  match i.val with
  | 0 => repWord (c2A7.take 8).reverse (c2A7.drop 8) v
  | 1 => repWord [] c2FQ7 v
  | 2 => repWord [] c2Width7 v
  | 3 => repWord [] c2Prime7 v
  | _ => repOf [] []

private def retOut7 (i : Fin 7) (v : Bool) : Rep :=
  match i.val with
  | 0 => repWord c2A7.reverse [] v
  | 1 => repWord c2FQ7.reverse [] v
  | 2 => repWord [] c2Width7 v
  | 3 => repWord [] c2Prime7 v
  | 4 => repPacked₃ [] c2R7 v
  | 5 => repPacked₃ (c2ReturnPacked [6,1,3,1,3]).reverse [] v
  | _ => repOf [] []

private def returnVector7 (t : Fin 7 → Bool → Rep) : Vector Rep 14 :=
  Vector.ofFn fun j =>
    t ((returnNumber₃ j).1) ((returnNumber₃ j).2)

private theorem returnVectorAt7 (t : Fin 7 → Bool → Rep) (i : Fin 7) (v : Bool) :
    (returnVector7 t).get (returnPort₃ i v)=t i v := by
  unfold returnVector7
  rw [repGetOfFn]
  rw [show returnNumber₃ (returnPort₃ i v)=(i,v) from returnNumber₃.apply_symm_apply _]

private def returnStart7 : RCfg Return₃ 14 := (.inl (),returnVector7 retIn7)
private def returnStop7 : RCfg Return₃ 14 := (.inr (.inr (.inr .done)),returnVector7 retOut7)

/-- Ground suggestions for the prefix proof only; this does not change
`returnLocal₃`. Cell codes 0,1,2,3 stand for blank, false, true, separator.
Each omitted pair is the corresponding original source pair. -/
private def returnGround7 (q : Return₃) (ds : List (Fin 7 × List Nat × List Nat)) :
    RCfg Return₃ 14 :=
  let cell (c : Nat) (v : Bool) : Bool :=
    match c with
    | 0 => false
    | 1 => !v
    | 2 => true
    | _ => v
  (q,Vector.ofFn fun j =>
    let (i,v) := returnNumber₃ j
    match ds.find? (fun p => decide (p.1=i)) with
    | none => retIn7 i v
    | some (_,l,r) => repOf (l.map fun c => cell c v) (r.map fun c => cell c v))

section
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
set_option maxHeartbeats 1500000

private def returnSnap012 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (false,.copy))) [
    (0,[2],[2,1,2,1,1,1,2,1,2,1,1,2,2,1]),
    (2,[1],[1,1]),
    (4,[2],[])]

private def returnSnap024 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (false,.copy))) [
    (0,[1,1,2,1,2,2],[1,2,1,2,1,1,2,2,1]),
    (2,[1,1,1],[]),
    (4,[1,1,2,3,1,1,2,2],[])]

private def returnSnap036 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (false,.rulerBack))) [
    (0,[1,2,1,1,1,2,1,2,2],[2,1,1,2,2,1]),
    (2,[1,1],[1]),
    (4,[3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[])]

private def returnSnap048 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (false,.rulerBack))) [
    (0,[1,1,2,1,2,1,1,1,2,1,2,2],[2,2,1]),
    (4,[3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[])]

private def returnSnap060 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (false,.start))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (4,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[])]

private def returnSnap072 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (true,.start))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[2,2,1],[2,1,1,2,2,1,2,1,1,2,2,1]),
    (4,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[]),
    (5,[3,1,2,2,1],[])]

private def returnSnap084 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (true,.copy))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[2,1,1,2,2,2,1],[2,1,2,1,1,2,2,1]),
    (2,[1],[1,1]),
    (4,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[]),
    (5,[2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap096 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (true,.copy))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,1,2,1,2,2,1,1,2,2,2,1],[2,2,1]),
    (2,[1,1,1],[]),
    (4,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[]),
    (5,[1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap108 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inl (true,.rulerBack))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (2,[1,1],[1]),
    (4,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap120 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.rewind)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,1,1,2,3,1,1,2,1,3,1,1,1,2,3,1,1,2,2],[3,2,2,1,1,3]),
    (5,[1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[3,2,2,1,1,3])]

private def returnSnap132 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.rewind)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,2,3,1,1,2,2],[1,1,3,1,2,1,1,3,2,1,1,1,3,2,2,1,1,3]),
    (5,[1,2,3,1,2,2,1],[1,1,3,2,2,1,1,3,2,1,1,1,3,2,2,1,1,3])]

private def returnSnap144 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.scan false true)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (3,[2,2],[2,1]),
    (4,[1,2],[1,1,3,2,1,1,1,3,1,2,1,1,3,2,1,1,1,3,2,2,1,1,3]),
    (5,[2,1],[2,1,3,2,1,1,1,3,2,2,1,1,3,2,1,1,1,3,2,2,1,1,3]),
    (6,[1,1],[])]

private def returnSnap156 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.replay)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,2,1,1],[3,2,1,1,1,3,1,2,1,1,3,2,1,1,1,3,2,2,1,1,3]),
    (5,[3,1,2,2,1],[2,1,1,1,3,2,2,1,1,3,2,1,1,1,3,2,2,1,1,3])]

private def returnSnap168 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.back false)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (3,[],[0,2,2,2,1]),
    (4,[1,2,1,1],[3,1,1,1,1,3,1,2,1,1,3,2,1,1,1,3,2,2,1,1,3]),
    (5,[3,1,1,1,2,3,1,2,2,1],[2,2,1,1,3,2,1,1,1,3,2,2,1,1,3])]

private def returnSnap180 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.scan true true)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (3,[1,2,2,2],[]),
    (4,[2,2,2,2,3,1,1,1,1,3,1,2,1,1],[3,2,1,1,1,3,2,2,1,1,3]),
    (5,[1,1,2,2,3,1,1,1,2,3,1,2,2,1],[3,2,1,1,1,3,2,2,1,1,3]),
    (6,[1,2,2,1],[])]

private def returnSnap192 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.choose)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[2,1,1,1,3,2,2,1,1,3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[2,1,1,1,3,2,2,1,1,3])]

private def returnSnap204 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.replay)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[1,1,1,3,2,2,1,1,3]),
    (5,[3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[2,2,1,1,3])]

private def returnSnap216 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inl (.back false)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (3,[2,2],[2,1]),
    (4,[1,1,3,1,1,1,1,3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[1,1,3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[]),
    (6,[2,2],[2])]

private def returnSnap228 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inr (.tail)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,1,1,1,3,1,1,1,1,3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap240 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inr (.eraseBits)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,1,1,3,1,1,1,1,3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[1]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap252 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inr (.replayZero)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1,3,1,2,2,1,3,1,1,1,1,3,1,2,1,1],[1,1,1,3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap264 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inr (.probe true false)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[2,1,3,1,1,1,1,3,1,2,1,1],[2,1,3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private def returnSnap276 : RCfg Return₃ 14 :=
  returnGround7 (.inr (.inr (.inr (.rewind)))) [
    (0,[1,2,2,1,1,2,1,2,1,1,1,2,1,2,2],[]),
    (1,[1,2,2,1,1,2,1,2,2,1,1,2,2,2,1],[]),
    (4,[1],[1,2,1,3,1,1,1,1,3,1,2,2,1,3]),
    (5,[3,1,1,2,2,3,1,1,1,2,3,1,1,2,2,3,1,1,1,2,3,1,2,2,1],[])]

private theorem returnChunk012 :
    repPrefix returnLocal₃ 12 returnStart7=some returnSnap012 := by cbv

private theorem returnChunk024 :
    repPrefix returnLocal₃ 12 returnSnap012=some returnSnap024 := by cbv

private theorem returnChunk036 :
    repPrefix returnLocal₃ 12 returnSnap024=some returnSnap036 := by cbv

private theorem returnChunk048 :
    repPrefix returnLocal₃ 12 returnSnap036=some returnSnap048 := by cbv

private theorem returnChunk060 :
    repPrefix returnLocal₃ 12 returnSnap048=some returnSnap060 := by cbv

private theorem returnChunk072 :
    repPrefix returnLocal₃ 12 returnSnap060=some returnSnap072 := by cbv

private theorem returnChunk084 :
    repPrefix returnLocal₃ 12 returnSnap072=some returnSnap084 := by cbv

private theorem returnChunk096 :
    repPrefix returnLocal₃ 12 returnSnap084=some returnSnap096 := by cbv

private theorem returnChunk108 :
    repPrefix returnLocal₃ 12 returnSnap096=some returnSnap108 := by cbv

private theorem returnChunk120 :
    repPrefix returnLocal₃ 12 returnSnap108=some returnSnap120 := by cbv

private theorem returnChunk132 :
    repPrefix returnLocal₃ 12 returnSnap120=some returnSnap132 := by cbv

private theorem returnChunk144 :
    repPrefix returnLocal₃ 12 returnSnap132=some returnSnap144 := by cbv

private theorem returnChunk156 :
    repPrefix returnLocal₃ 12 returnSnap144=some returnSnap156 := by cbv

private theorem returnChunk168 :
    repPrefix returnLocal₃ 12 returnSnap156=some returnSnap168 := by cbv

private theorem returnChunk180 :
    repPrefix returnLocal₃ 12 returnSnap168=some returnSnap180 := by cbv

private theorem returnChunk192 :
    repPrefix returnLocal₃ 12 returnSnap180=some returnSnap192 := by cbv

private theorem returnChunk204 :
    repPrefix returnLocal₃ 12 returnSnap192=some returnSnap204 := by cbv

private theorem returnChunk216 :
    repPrefix returnLocal₃ 12 returnSnap204=some returnSnap216 := by cbv

private theorem returnChunk228 :
    repPrefix returnLocal₃ 12 returnSnap216=some returnSnap228 := by cbv

private theorem returnChunk240 :
    repPrefix returnLocal₃ 12 returnSnap228=some returnSnap240 := by cbv

private theorem returnChunk252 :
    repPrefix returnLocal₃ 12 returnSnap240=some returnSnap252 := by cbv

private theorem returnChunk264 :
    repPrefix returnLocal₃ 12 returnSnap252=some returnSnap264 := by cbv

private theorem returnChunk276 :
    repPrefix returnLocal₃ 12 returnSnap264=some returnSnap276 := by cbv

private theorem returnChunk279 :
    repPrefix returnLocal₃ 3 returnSnap276=some returnStop7 := by cbv

end

private theorem returnAll7 : repPrefix returnLocal₃ 279 returnStart7=some returnStop7 := by
  have H012 := returnChunk012
  have H024 := repPrefix_join returnLocal₃ 12 12 returnStart7 returnSnap012 returnSnap024
    H012 returnChunk024
  have H036 := repPrefix_join returnLocal₃ 24 12 returnStart7 returnSnap024 returnSnap036
    H024 returnChunk036
  have H048 := repPrefix_join returnLocal₃ 36 12 returnStart7 returnSnap036 returnSnap048
    H036 returnChunk048
  have H060 := repPrefix_join returnLocal₃ 48 12 returnStart7 returnSnap048 returnSnap060
    H048 returnChunk060
  have H072 := repPrefix_join returnLocal₃ 60 12 returnStart7 returnSnap060 returnSnap072
    H060 returnChunk072
  have H084 := repPrefix_join returnLocal₃ 72 12 returnStart7 returnSnap072 returnSnap084
    H072 returnChunk084
  have H096 := repPrefix_join returnLocal₃ 84 12 returnStart7 returnSnap084 returnSnap096
    H084 returnChunk096
  have H108 := repPrefix_join returnLocal₃ 96 12 returnStart7 returnSnap096 returnSnap108
    H096 returnChunk108
  have H120 := repPrefix_join returnLocal₃ 108 12 returnStart7 returnSnap108 returnSnap120
    H108 returnChunk120
  have H132 := repPrefix_join returnLocal₃ 120 12 returnStart7 returnSnap120 returnSnap132
    H120 returnChunk132
  have H144 := repPrefix_join returnLocal₃ 132 12 returnStart7 returnSnap132 returnSnap144
    H132 returnChunk144
  have H156 := repPrefix_join returnLocal₃ 144 12 returnStart7 returnSnap144 returnSnap156
    H144 returnChunk156
  have H168 := repPrefix_join returnLocal₃ 156 12 returnStart7 returnSnap156 returnSnap168
    H156 returnChunk168
  have H180 := repPrefix_join returnLocal₃ 168 12 returnStart7 returnSnap168 returnSnap180
    H168 returnChunk180
  have H192 := repPrefix_join returnLocal₃ 180 12 returnStart7 returnSnap180 returnSnap192
    H180 returnChunk192
  have H204 := repPrefix_join returnLocal₃ 192 12 returnStart7 returnSnap192 returnSnap204
    H192 returnChunk204
  have H216 := repPrefix_join returnLocal₃ 204 12 returnStart7 returnSnap204 returnSnap216
    H204 returnChunk216
  have H228 := repPrefix_join returnLocal₃ 216 12 returnStart7 returnSnap216 returnSnap228
    H216 returnChunk228
  have H240 := repPrefix_join returnLocal₃ 228 12 returnStart7 returnSnap228 returnSnap240
    H228 returnChunk240
  have H252 := repPrefix_join returnLocal₃ 240 12 returnStart7 returnSnap240 returnSnap252
    H240 returnChunk252
  have H264 := repPrefix_join returnLocal₃ 252 12 returnStart7 returnSnap252 returnSnap264
    H252 returnChunk264
  have H276 := repPrefix_join returnLocal₃ 264 12 returnStart7 returnSnap264 returnSnap276
    H264 returnChunk276
  have H279 := repPrefix_join returnLocal₃ 276 3 returnStart7 returnSnap276 returnStop7
    H276 returnChunk279
  exact H279

private theorem returnFirst7 :
    returnLocal₃.runToHalt 279 (repCfg returnStart7)=some (279,repCfg returnStop7) := by
  have Idle : repStep returnLocal₃ returnStop7=none := by rfl
  have R : repRunToHalt returnLocal₃ 279 returnStart7=some (279,returnStop7) :=
    repPrefix_first returnLocal₃ 279 0 returnStart7 returnStop7 returnAll7 Idle
  (rw [repRunToHalt_denote,R]; rfl)

private theorem c2InProjection7 (b : Fin (tapes₃ 2) → Tape Bool) (C : c2ReturnIn7 b) :
    residentTapeView (returnLanes₃ 2) (.inl (),b)=repCfg returnStart7 := by
  have Lane (i : Fin 7) (v : Bool) : b ((returnLanes₃ 2).address (returnPort₃ i v))=
      repTape ((returnVector7 retIn7).get (returnPort₃ i v)) := by
    rw [returnLaneAt₃,returnVectorAt7,C i v]
    fin_cases i <;> first | exact (repWord_tape _ _ v).symm | exact (repOf_tape [] []).symm
  refine Prod.ext rfl (funext fun j => ?_)
  rw [←returnNumber₃.symm_apply_apply j]
  exact Lane (returnNumber₃ j).1 (returnNumber₃ j).2

/-- Only examine the true C2 halt returned by the preceding run. No
earlier product is evaluated again, no wire is decoded a second time,
and the old protected F/Q/count lanes are not used by the suffix. -/
theorem c2_residue_first_f7
    (u : FixedBitMultitape.Config (ColdSecondRelay.Phase₂ 2 kpos) (tapes₃ 2))
    (Tag : u.1=afterC2 2 kpos) (On : c2ReturnIn7 u.2) :
    ∃ z : FixedBitMultitape.Config (Phase₃ 2 kpos) (tapes₃ 2),
      (machine₃ kpos kgt).runToHalt 280 (.inl u.1,u.2)=some (280,z) ∧
      z.1=.inr (.inr (.inr (.inr .done))) ∧
      (∀ v, z.2 (outputAddress₃ 2 v)=macPackedTape ⟨[],c2R7⟩ v) ∧
      (∀ (i : Fin 7) (v : Bool), z.2 (address₃ 2 i v)=
        match i.val with
        | 0 => prepackedWordTape c2A7.reverse [] v
        | 1 => prepackedWordTape c2FQ7.reverse [] v
        | 2 => prepackedWordTape [] c2Width7 v
        | 3 => prepackedWordTape [] c2Prime7 v
        | 4 => macPackedTape ⟨[],c2R7⟩ v
        | 5 => macPackedTape ⟨(c2ReturnPacked [6,1,3,1,3]).reverse,[]⟩ v
        | _ => Tape.mk₂ [] []) ∧
      ∀ a, (returnLanes₃ 2).select a=none → z.2 a=u.2 a := by
  have L : returnLocal₃.runToHalt 279 (residentTapeView (returnLanes₃ 2) (.inl (),u.2))=
      some (279,repCfg returnStop7) := by rw [c2InProjection7 _ On]; exact returnFirst7
  obtain ⟨b,Run,Read,Keep⟩ := mountedAfterC2₃ kpos kgt u.2 279 (repCfg returnStop7) L
  have At (i : Fin 7) (v : Bool) : b (address₃ 2 i v)=repTape (retOut7 i v) := by
    have E := congrFun (congrArg Prod.snd Read) (returnPort₃ i v)
    change b ((returnLanes₃ 2).address (returnPort₃ i v))=
      repTape ((returnVector7 retOut7).get (returnPort₃ i v)) at E
    rwa [returnLaneAt₃,returnVectorAt7] at E
  refine ⟨(.inr (repCfg returnStop7).1,b),?_,rfl,?_,?_,Keep⟩
  · rw [Tag]; exact Run
  · intro v
    exact (At 4 v).trans (repPacked₃_eq _ _ _)
  · intro i v
    change b (address₃ 2 i v)=_
    rw [At i v]
    fin_cases i <;> first | exact repWord_tape _ _ v |
      exact repPacked₃_eq _ _ v | exact repOf_tape [] []

private noncomputable def polyF₂ : Polynomial (ZMod 7) :=
  Polynomial.monomial 0 1 + Polynomial.monomial 1 2 +
    Polynomial.monomial 2 3 + Polynomial.monomial 3 1
private noncomputable def polyQ₂ : Polynomial (ZMod 7) :=
  Polynomial.monomial 0 6 + Polynomial.monomial 1 3

private theorem degF₂ : polyF₂.natDegree≤3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0≠i := by omega
  have E1 : 1≠i := by omega
  have E2 : 2≠i := by omega
  have E3 : 3≠i := by omega
  simp only [polyF₂,Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply,
    ite_eq_right (Ne.symm E0),ite_eq_right (Ne.symm E1),ite_eq_right (Ne.symm E2),
    ite_eq_right (Ne.symm E3),add_zero]

private theorem degQ₂ : polyQ₂.natDegree≤1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : 0≠i := by omega
  have E1 : 1≠i := by omega
  simp only [polyQ₂,Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply,
    ite_eq_right (Ne.symm E0),ite_eq_right (Ne.symm E1),add_zero]

private theorem rowF₂ : (residentDenseCoefficients 3 3 polyF₂).flatten=packFixedBlocks 3 [1,2,3,1] := by
  change packFixedBlocks 3 ([polyF₂.coeff 0,polyF₂.coeff 1,polyF₂.coeff 2,polyF₂.coeff 3].map ZMod.val)=_
  simp only [polyF₂,Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply]
  decide

private theorem rowQ₂ : (residentDenseCoefficients 3 1 polyQ₂).flatten=packFixedBlocks 3 [6,3] := by
  change packFixedBlocks 3 ([polyQ₂.coeff 0,polyQ₂.coeff 1].map ZMod.val)=_
  simp only [polyQ₂,Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply]
  decide

private theorem literalFQ₂ :
    packFixedBlocks 3 ((denseCoeffs (polyF₂*polyQ₂) 5).map ZMod.val)=c2FQ7 := by
  change packFixedBlocks 3 ([(polyF₂*polyQ₂).coeff 0,(polyF₂*polyQ₂).coeff 1,
    (polyF₂*polyQ₂).coeff 2,(polyF₂*polyQ₂).coeff 3,(polyF₂*polyQ₂).coeff 4].map ZMod.val)=_
  simp only [polyF₂,polyQ₂,add_mul,mul_add,Polynomial.monomial_mul_monomial,Polynomial.coeff_add,
    Polynomial.coeff_monomial,Finsupp.single_apply]
  decide

/-- Certified original engine rows at the precise wire already emitted
by the second relay. In particular this retains the real restored pair,
not a new mount of the computed FQ digits. -/
private theorem cold2 :
    ∃ fuel t out, C.runToHalt fuel (oldStart payload₂)=some (t,out) ∧
      out.1=.inr .done ∧ ∀ v, out.2 (residentDenseOutputAddress 2 v)=prepackedWordTape [] c2FQ7 v := by
  obtain ⟨s,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt (p:=7) kpos kgt polyF₂ polyQ₂ 3 4 3 3 1 seed div
      (by decide) (by decide) degF₂ degQ₂ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa [seed] using (canonicalReciprocalCertificate (p:=7) (by decide) 7).2)
  obtain ⟨fuel,t,out,_,_,R,_,Tag,Keep⟩ := mountedResidentDenseSourceAt_withView 2 _ _ _
    kpos kgt s old word Run Proj On V Observe
  have W : denseFieldPayload (residentDenseCoefficients 3 3 polyF₂).flatten
      (residentDenseCoefficients 3 1 polyQ₂).flatten seed div
      (List.replicate 7 false) (List.replicate 5 true)
      (List.replicate 3 false) (List.replicate 3 false) (List.replicate 4 false)=payload₂ := by
    rw [rowF₂,rowQ₂]
    rfl
  refine ⟨fuel,t,out,?_,Tag,fun v => literalFQ₂ ▸ Keep v⟩
  rw [←W]
  exact R

private abbrev J₂ := FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes 2)
private abbrev S₂ := FixedBitMultitape.Config (SourceQ 2 kpos) (tapes 2)
private def K₂ := machine₂ kpos kgt
private def c2Lanes7 := (ColdSecondRelay.ports2 2).C2
private def c2Engine7 := residentTapeMachine c2Lanes7 C
private def c2Stamp7 (s : S₂) : J₂ := (.inr (.inr s.1),s.2)

private theorem c2_stamp_step (s : S₂) : K₂.step (c2Stamp7 s)=(c2Engine7.step s).map c2Stamp7 := by
  simp only [FixedBitMultitape.step,K₂,c2Stamp7,c2Engine7,machine₂,Option.map_map]
  rfl

private theorem c2_stamp_run (t : Nat) (s : S₂) :
    K₂.run t (c2Stamp7 s)=c2Stamp7 (c2Engine7.run t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    cases E : c2Engine7.step s <;>
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,c2_stamp_step,E,
        Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,ih]

private theorem ambient_idle {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (A : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n) :
    (residentTapeMachine E A).step s=none ↔ A.step (residentTapeView E s)=none := by
  simp only [FixedBitMultitape.step,residentTapeMachine,residentTapeView]
  cases A.transition s.1 (fun i => (s.2 (E.address i)).head) <;> simp

private theorem c2_engine_away (a : Fin 23) :
    c2Lanes7.select (oldAddress (outerAddress 2 a))=none := by
  cases E : c2Lanes7.select (oldAddress (outerAddress 2 a)) with
  | none => rfl
  | some i =>
    have H := c2Lanes7.exactSelect _ _ E
    change oldAddress (engineAddress 2 2 i)=oldAddress (outerAddress 2 a) at H
    exact (engineAddress_ne_outer 2 2 i a (ColdSecondRelay.oldAddress_injective _ H)).elim

private theorem c2_engine_keeps_loan (j : Fin (tapes 2)) (H : tapeCount 2≤j.val) :
    c2Lanes7.select j=none := by
  cases E : c2Lanes7.select j with
  | none => rfl
  | some i =>
    have B := c2Lanes7.exactSelect j i E
    change oldAddress (engineAddress 2 2 i)=j at B
    have V : (engineAddress 2 2 i).val=j.val := congrArg Fin.val B
    exact ((Nat.not_lt_of_ge H) (V ▸ (engineAddress 2 2 i).isLt)).elim

private theorem observed_C2_product (s : J₂) (Tag : s.1=nextStart₂ 2 kpos)
    (Bank : ∀ i, s.2 (oldAddress (engineAddress 2 2 i))=(oldStart payload₂).2 i) :
    ∃ t w, 0<t ∧ K₂.run t s=w ∧ w.1=afterC2 2 kpos ∧
      (∀ v, w.2 (oldAddress (engineAddress 2 2 (residentDenseOutputAddress 2 v)))=
        prepackedWordTape [] c2FQ7 v) ∧
      (∀ i<t, K₂.step (K₂.run i s)≠none) ∧
      ∀ j, c2Lanes7.select j=none → w.2 j=s.2 j := by
  obtain ⟨fuel,t,out,R,End,Raw⟩ := cold2
  obtain ⟨Done,_,Live⟩ := C.runToHalt_spec _ _ _ _ R
  let init : S₂ := ((oldStart payload₂).1,s.2)
  have S : c2Stamp7 init=s := Prod.ext Tag.symm rfl
  have I : residentTapeView c2Lanes7 init=oldStart payload₂ := Prod.ext rfl (funext Bank)
  let done := c2Engine7.run t init
  have V (i : Nat) : residentTapeView c2Lanes7 (c2Engine7.run i init)=C.run i (oldStart payload₂) :=
    ((residentTapeRun c2Lanes7 C init i).1).trans (congrArg (C.run i) I)
  have D : residentTapeView c2Lanes7 done=out := (V t).trans Done
  have Positive : 0<t := by
    cases t with
    | zero =>
      have B := congrArg Prod.fst Done
      rw [End] at B
      cases B
    | succ t => exact Nat.zero_lt_succ _
  have Phase := (congrArg Prod.fst D).trans End
  refine ⟨t,c2Stamp7 done,Positive,?_,congrArg (fun q => (.inr (.inr q) : Phase₂ 2 kpos)) Phase,?_,?_,?_⟩
  · rw [←S,c2_stamp_run]
  · intro v
    exact (congrFun (congrArg Prod.snd D) (residentDenseOutputAddress 2 v)).trans (Raw v)
  · intro i Hi H
    rw [←S,c2_stamp_run,c2_stamp_step] at H
    have Idle : c2Engine7.step (c2Engine7.run i init)=none := by
      cases E : c2Engine7.step (c2Engine7.run i init) with
      | none => rfl
      | some z => simp [E] at H
    have L := (ambient_idle c2Lanes7 C (c2Engine7.run i init)).1 Idle
    rw [V i] at L
    exact Live i Hi L
  · exact (residentTapeRun c2Lanes7 C init t).2

private def finalMachine7 := machine₃ kpos kgt
private def prior7 := ColdFinalRelay.priorLanes₃ 2
private def oldOnFinal7 := residentTapeMachine prior7 K₂
private abbrev Jprior₃ := FixedBitMultitape.Config (Phase₂ 2 kpos) (tapes₃ 2)
private abbrev J₃ := FixedBitMultitape.Config (Phase₃ 2 kpos) (tapes₃ 2)
private def priorStamp₃ (s : Jprior₃) : J₃ := (.inl s.1,s.2)

set_option maxRecDepth 8192 in
private theorem prior_stamp_live (s t : Jprior₃) (H : oldOnFinal7.step s=some t) :
    finalMachine7.step (priorStamp₃ s)=some (priorStamp₃ t) := by
  unfold FixedBitMultitape.step at H
  cases E : oldOnFinal7.transition s.1 (fun j => (s.2 j).head) with
  | none => rw [E] at H; cases H
  | some p =>
    rcases p with ⟨q,row⟩
    rw [E] at H
    have T : (q,fun j => onTape (row j) (s.2 j))=t := Option.some.inj H
    subst t
    have E' : (residentTapeMachine (ColdFinalRelay.priorLanes₃ 2)
        (machine₂ kpos kgt)).transition s.1 (fun j => (s.2 j).head)=some (q,row) := by
      simpa only [oldOnFinal7,prior7,K₂] using E
    have F : finalMachine7.transition (.inl s.1) (fun j => (s.2 j).head)=some (.inl q,row) := by
      simp only [finalMachine7,machine₃,E']
    simp only [FixedBitMultitape.step,priorStamp₃,F,Option.map_some]
    rfl

private theorem initial_final_at (b : Fin (tapes 2) → Tape Bool) (a : Fin (tapes 2)) :
    initialBank₃ 2 b (oldAddress a)=b a := by
  have H : (oldAddress a).val<tapes 2 := a.isLt
  simp only [initialBank₃,dite_eq_left H]
  rfl

private theorem initial_final_park (b : Fin (tapes 2) → Tape Bool) (a : Fin (tapes₃ 2))
    (H : tapes 2≤a.val) : initialBank₃ 2 b a=Tape.mk₁ [] := by
  simp only [initialBank₃,dite_eq_right (Nat.not_lt_of_ge H)]

private theorem prior_select_park (a : Fin (tapes₃ 2)) (H : tapes 2≤a.val) :
    prior7.select a=none := by
  cases E : prior7.select a with
  | none => rfl
  | some j =>
    have J := prior7.exactSelect a j E
    have V : j.val=a.val := congrArg Fin.val J
    exact ((Nat.not_lt_of_ge H) (V ▸ j.isLt)).elim

/-- Only the original prior live rows are transported. At the C2
terminal the new return gate has not yet been taken. -/
private theorem before_return7 (s : J₂) (n : Nat) (L : ∀ i<n, K₂.step (K₂.run i s)≠none) :
    ∃ b : Fin (tapes₃ 2) → Tape Bool,
      finalMachine7.run n (.inl s.1,initialBank₃ 2 s.2)=(.inl (K₂.run n s).1,b) ∧
      (∀ a, b (oldAddress a)=(K₂.run n s).2 a) ∧
      (∀ a, tapes 2≤a.val → b a=Tape.mk₁ []) ∧
      ∀ i<n, finalMachine7.step (finalMachine7.run i (.inl s.1,initialBank₃ 2 s.2))≠none := by
  let init : Jprior₃ := (s.1,initialBank₃ 2 s.2)
  have On : residentTapeView prior7 init=s := Prod.ext rfl (funext fun j => initial_final_at s.2 j)
  have V (i : Nat) : residentTapeView prior7 (oldOnFinal7.run i init)=K₂.run i s :=
    ((residentTapeRun prior7 K₂ init i).1).trans (congrArg (K₂.run i) On)
  have Active (i : Nat) (I : i<n) : oldOnFinal7.step (oldOnFinal7.run i init)≠none := by
    intro N
    have E := (ambient_idle prior7 K₂ (oldOnFinal7.run i init)).1 N
    rw [V i] at E
    exact L i I E
  have R (i : Nat) (I : i≤n) : finalMachine7.run i (priorStamp₃ init)=priorStamp₃ (oldOnFinal7.run i init) :=
    live_prefix oldOnFinal7 finalMachine7 priorStamp₃ (fun E => prior_stamp_live _ _ E) i init
      (fun j J => Active j (lt_of_lt_of_le J I))
  refine ⟨(oldOnFinal7.run n init).2,?_,?_,?_,?_⟩
  · change finalMachine7.run n (priorStamp₃ init)=_
    rw [R n le_rfl]
    exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst (V n))) rfl
  · intro j
    exact congrFun (congrArg Prod.snd (V n)) j
  · intro a A
    exact ((residentTapeRun prior7 K₂ init n).2 _ (prior_select_park a A)).trans (initial_final_park s.2 a A)
  · intro i I
    change finalMachine7.step (finalMachine7.run i (priorStamp₃ init))≠none
    rw [R i I.le]
    cases E : oldOnFinal7.step (oldOnFinal7.run i init) with
    | none => exact (Active i I E).elim
    | some t =>
      rw [prior_stamp_live _ _ E]
      simp

private theorem append_first7 {Q : Type} {n : Nat} (A : FixedBitMultitape Q n)
    (s z out : FixedBitMultitape.Config Q n) (i j : Nat)
    (Run : A.run i s=z) (Live : ∀ l < i, A.step (A.run l s)≠none)
    (Tail : A.runToHalt j z=some (j,out)) :
    A.runToHalt (i+j) s=some (i+j,out) := by
  induction i generalizing s with
  | zero =>
    change s=z at Run
    subst s
    simpa only [Nat.zero_add] using Tail
  | succ i ih =>
    cases E : A.step s with
    | none => exact (Live 0 (Nat.zero_lt_succ i) E).elim
    | some next =>
      have R : A.run i next=z := by
        simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using Run
      have L (l : Nat) (H : l < i) : A.step (A.run l next)≠none := by
        have F := Live (l+1) (Nat.succ_lt_succ H)
        simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using F
      rw [Nat.succ_add,FixedBitMultitape.runToHalt,E]
      change (A.runToHalt (i+j) next).map (fun p => (p.1+1,p.2)) = _
      rw [ih next R L]
      rfl

private theorem exact_return_outer7 (i : Fin 3) (v : Bool) :
    repTape (retainedRep (returnOuter7 i v))=
      match i.val with
      | 0 => prepackedWordTape (c2A7.take 8).reverse (c2A7.drop 8) v
      | 1 => prepackedWordTape [] c2Width7 v
      | _ => prepackedWordTape [] c2Prime7 v := by
  fin_cases i <;> cases v
  · exact repWord_tape _ _ _
  · exact repWord_tape _ _ _
  · exact ownedRep_tape 12
  · exact ownedRep_tape 13
  · exact ownedRep_tape 4
  · exact ownedRep_tape 5

private noncomputable def coldStartup₃ : J₃ :=
  let s := liftSecond (lift0 (oldStart payload0))
  (.inl s.1,initialBank₃ 2 s.2)

/-- The three original arithmetic invocations and the paid residue
return are one first halt on the already numbered board. The six
final tapes are blank from startup, not rebuilt at the C2 terminal. -/
theorem one_cold_residue_first_f7_withDivisor :
    ∃ (oldTicks c2Ticks : Nat) (out : J₃),
      finalMachine7.runToHalt (oldTicks+c2Ticks+280) coldStartup₃=
        some (oldTicks+c2Ticks+280,out) ∧
      out.1=.inr (.inr (.inr (.inr .done))) ∧
      (∀ v, out.2 (outputAddress₃ 2 v)=macPackedTape ⟨[],c2R7⟩ v) ∧
      ∀ v, out.2 (oldAddress (divisorAddress 2 v))=
        prepackedWordTape [] (packFixedBlocks 3 [1,2,3,1]) v := by
  obtain ⟨t₀,_,t₁,_,s,_,_,_,Reached,Tag,_,Bank,Keepers,FKeep⟩ := reached_C2_same_machine
  obtain ⟨t,w,Pos,Run,End,FQ,Live,OldPark⟩ := observed_C2_product s Tag Bank
  let first := liftSecond (lift0 (oldStart payload0))
  let a := t₀+t₁+547
  have Before : K₂.run a first=s := Reached
  have ActiveAt : K₂.step (K₂.run a first)≠none := by
    rw [Before]
    exact Live 0 Pos
  have Prefix : K₂.run (a+t) first=w := by rw [FixedBitMultitape.run_add,Before,Run]
  have OldLive (i : Nat) (I : i<a+t) : K₂.step (K₂.run i first)≠none := by
    by_cases H : i<a
    · exact before_live K₂ first i a H ActiveAt
    · have J : i-a<t := by omega
      rw [show i=a+(i-a) by omega,FixedBitMultitape.run_add,Before]
      exact Live _ J
  obtain ⟨b,Big,At,Blank,BigLive⟩ := before_return7 first (a+t) OldLive
  rw [Prefix] at Big At
  have K (i : Fin 3) (v : Bool) :
      b (oldAddress (oldAddress (outerAddress 2 (returnOuter7 i v))))=
        repTape (retainedRep (returnOuter7 i v)) :=
    (At _).trans ((OldPark _ (c2_engine_away (returnOuter7 i v))).trans (Keepers i v))
  have Ready : c2ReturnIn7 b := by
    intro i v
    fin_cases i
    · change b (address₃ 2 0 v)=_
      rw [inputA_address]
      cases v
      · exact (K 0 false).trans (exact_return_outer7 0 false)
      · exact (K 0 true).trans (exact_return_outer7 0 true)
    · change b (address₃ 2 1 v)=_
      rw [inputFQ_address,At]
      exact FQ v
    · change b (address₃ 2 2 v)=_
      rw [ruler_address]
      cases v
      · exact (K 1 false).trans (exact_return_outer7 1 false)
      · exact (K 1 true).trans (exact_return_outer7 1 true)
    · change b (address₃ 2 3 v)=_
      rw [prime_address]
      cases v
      · exact (K 2 false).trans (exact_return_outer7 2 false)
      · exact (K 2 true).trans (exact_return_outer7 2 true)
    · exact Blank _ (by cases v <;> decide)
    · exact Blank _ (by cases v <;> decide)
    · exact Blank _ (by cases v <;> decide)
  obtain ⟨out,Suffix,Done,W,_,Keep⟩ := c2_residue_first_f7 (w.1,b) End Ready
  refine ⟨a,t,out,append_first7 finalMachine7 _ _ _ (a+t) 280 Big BigLive Suffix,Done,W,?_⟩
  intro v
  let a := divisorAddress 2 v
  have I : tapeCount 2≤a.val := by
    cases v <;> decide
  exact (Keep _ (returnKeepsSecondLoans₃ 2 a I)).trans
    ((At a).trans ((OldPark a (c2_engine_keeps_loan a I)).trans (FKeep v)))

/-- The legacy residue-only observation of the same first halt. -/
theorem one_cold_residue_first_f7 :
    ∃ (oldTicks c2Ticks : Nat) (out : J₃),
      finalMachine7.runToHalt (oldTicks+c2Ticks+280) coldStartup₃=
        some (oldTicks+c2Ticks+280,out) ∧
      out.1=.inr (.inr (.inr (.inr .done))) ∧
      ∀ v, out.2 (outputAddress₃ 2 v)=macPackedTape ⟨[],c2R7⟩ v := by
  obtain ⟨a,t,out,Run,Done,R,_⟩ := one_cold_residue_first_f7_withDivisor
  exact ⟨a,t,out,Run,Done,R⟩

open Polynomial

private noncomputable def polyR7 : Polynomial (ZMod 7) := monomial 0 4 + monomial 2 6

private theorem degR7 : polyR7.natDegree≤2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have E0 : i≠0 := by omega
  have E2 : i≠2 := by omega
  simp only [polyR7,coeff_add,coeff_monomial,Finsupp.single_apply,
    ite_eq_right E0,ite_eq_right E2,add_zero]

/-- At the literal degrees the actual C2 quotient already identifies
    the monic residue. This uses finite coefficient arithmetic, not
    another execution of any arithmetic transaction. -/
private theorem actual_modByMonic7 : (x*y) %ₘ polyF₂=polyR7 := by
  let : Fact (1 < (7 : Nat)) := ⟨by decide⟩
  have F3 : polyF₂.coeff 3=1 := by
    simp only [polyF₂,coeff_add,coeff_monomial,Finsupp.single_apply]
    decide
  have Fn : polyF₂.natDegree=3 :=
    natDegree_eq_of_le_of_coeff_ne_zero degF₂
      (by simpa only [F3] using (one_ne_zero : (1 : ZMod 7)≠0))
  have Fm : polyF₂.Monic := monic_of_natDegree_le_of_coeff_eq_one 3 degF₂ F3
  have dXY : (x*y).natDegree≤4 := natDegree_mul_le.trans (Nat.add_le_add dx dy)
  have dFQ : (polyF₂*polyQ₂).natDegree≤4 := natDegree_mul_le.trans (Nat.add_le_add degF₂ degQ₂)
  have sum : polyR7 + polyF₂*polyQ₂=x*y := by
    have low (i : Fin 5) : (polyR7+polyF₂*polyQ₂).coeff i.val=(x*y).coeff i.val := by
      fin_cases i <;> (simp only [polyR7,polyF₂,polyQ₂,x,y,add_mul,mul_add,
        monomial_mul_monomial,coeff_add,coeff_monomial,Finsupp.single_apply]; decide)
    ext i
    by_cases I : i<5
    · exact low ⟨i,I⟩
    · have R0 : polyR7.coeff i=0 := coeff_eq_zero_of_natDegree_lt (degR7.trans_lt (by omega))
      have P0 : (polyF₂*polyQ₂).coeff i=0 := coeff_eq_zero_of_natDegree_lt (dFQ.trans_lt (by omega))
      have A0 : (x*y).coeff i=0 := coeff_eq_zero_of_natDegree_lt (dXY.trans_lt (by omega))
      rw [coeff_add,R0,P0,A0,add_zero]
  have dr : polyR7.degree<polyF₂.degree := by
    rw [degree_eq_natDegree Fm.ne_zero,Fn,degree_lt_iff_coeff_zero]
    intro i I
    exact coeff_eq_zero_of_natDegree_lt (degR7.trans_lt (by omega))
  exact (div_modByMonic_unique polyQ₂ polyR7 Fm ⟨sum,dr⟩).2

private theorem actual_modByMonic_packed7 :
    c2R7=c2ReturnPacked ((denseCoeffs ((x*y) %ₘ polyF₂) 3).map ZMod.val) := by
  rw [actual_modByMonic7]
  have Bits : (denseCoeffs polyR7 3).map ZMod.val = [4,0,6] := by
    change ([polyR7.coeff 0,polyR7.coeff 1,polyR7.coeff 2].map ZMod.val) = [4,0,6]
    simp only [polyR7,coeff_add,coeff_monomial,Finsupp.single_apply]
    decide
  rw [Bits]
  rfl

/-- Literal same first halt and same returned packed head. The three
    displayed coefficient slots encode the canonical monic remainder
    of the original x*y modulo this run's polyF₂. -/
theorem one_cold_modByMonic_first_f7 :
    ∃ (oldTicks c2Ticks : Nat) (out : J₃),
      finalMachine7.runToHalt (oldTicks+c2Ticks+280) coldStartup₃=
        some (oldTicks+c2Ticks+280,out) ∧
      out.1=.inr (.inr (.inr (.inr .done))) ∧
      ∀ v, out.2 (outputAddress₃ 2 v)=macPackedTape
        ⟨[],c2ReturnPacked ((denseCoeffs ((x*y) %ₘ polyF₂) 3).map ZMod.val)⟩ v := by
  obtain ⟨oldTicks,c2Ticks,out,Run,Done,Word⟩ := one_cold_residue_first_f7
  refine ⟨oldTicks,c2Ticks,out,Run,Done,?_⟩
  intro v
  rw [← actual_modByMonic_packed7]
  exact Word v

end F7Fixture

-- Add inside CSLibDenseColdFirstRelay, after ColdFinalRelay.afterC2.
-- Same-file fragment: uses the private, literal ColdSecondRelay.ports2.
/-- Lift the first halt of an already certified resident source through
a control tag. This reads the actual board through its lane projection.
The source observation is consumed once and all other tapes are held. -/
private theorem residentColdFirstHalt {Q R : Type} {m n : Nat}
    (L : ResidentTapeLanes m n) (C : FixedBitMultitape Q m) (M : FixedBitMultitape R n)
    (tag : Q → R)
    (Step : ∀ s : FixedBitMultitape.Config Q n,
      M.step (tag s.1,s.2) =
        ((residentTapeMachine L C).step s).map (fun z => (tag z.1,z.2)))
    (init : FixedBitMultitape.Config Q n) (src out : FixedBitMultitape.Config Q m)
    (fuel t : Nat) (Start : residentTapeView L init=src)
    (Observed : C.runToHalt fuel src=some (t,out)) :
    ∃ b : Fin n → Tape Bool,
      M.run t (tag init.1,init.2)=(tag out.1,b) ∧
      (∀ j<t, M.step (M.run j (tag init.1,init.2))≠none) ∧
      M.step (tag out.1,b)=none ∧ (∀ i, b (L.address i)=out.2 i) ∧
      ∀ j, L.select j=none → b j=init.2 j := by
  obtain ⟨Done,Halt,Live⟩ := FixedBitMultitape.runToHalt_spec C src fuel t out Observed
  let A := residentTapeMachine L C
  let stamp (s : FixedBitMultitape.Config Q n) : FixedBitMultitape.Config R n :=
    (tag s.1,s.2)
  have Idle (s : FixedBitMultitape.Config Q n) :
      A.step s=none ↔ C.step (residentTapeView L s)=none := by
    simp only [FixedBitMultitape.step,A,residentTapeMachine,residentTapeView]
    cases C.transition s.1 (fun i => (s.2 (L.address i)).head) <;> simp
  have At (i : Nat) : residentTapeView L (A.run i init)=C.run i src :=
    ((residentTapeRun L C init i).1).trans (congrArg (C.run i) Start)
  have Local (i : Nat) (I : i<t) : A.step (A.run i init)≠none := by
    intro N
    have X := (Idle _).mp N
    rw [At i] at X
    exact Live i I X
  have S (i : Nat) (I : i≤t) : M.run i (stamp init)=stamp (A.run i init) := by
    apply live_prefix A M stamp
    · intro s z H
      change M.step (tag s.1,s.2)=some (tag z.1,z.2)
      rw [Step s]
      exact congrArg (fun a : Option (FixedBitMultitape.Config Q n) =>
        a.map (fun x => (tag x.1,x.2))) H
    · exact fun j J => Local j (J.trans_le I)
  let finish := A.run t init
  have AtEnd : residentTapeView L finish=out := (At t).trans Done
  have End : stamp finish=(tag out.1,finish.2) :=
    Prod.ext (congrArg (fun q : Q => tag q) (congrArg Prod.fst AtEnd)) rfl
  have Stop : A.step finish=none := by
    apply (Idle finish).mpr
    rw [AtEnd]
    exact Halt
  refine ⟨finish.2,(S t le_rfl).trans End,?_,?_,?_,(residentTapeRun L C init t).2⟩
  · intro j J X
    change M.step (M.run j (stamp init))=none at X
    rw [S j J.le] at X
    change M.step (tag (A.run j init).1,(A.run j init).2)=none at X
    rw [Step,Option.map_eq_none_iff] at X
    exact Local j J X
  · rw [← End]
    change M.step (tag finish.1,finish.2)=none
    rw [Step,Option.map_eq_none_iff]
    exact Stop
  · exact congrFun (congrArg Prod.snd AtEnd)

namespace ColdSecondRelay
open Turing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The actual C2 inlet already emitted by the second relay. No tape
is reinstated here: the source initial board is only a projection. -/
theorem c2_product_uniform {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k) (e : Nat)
    (F Q : Polynomial (ZMod p)) (m a o : Nat) (seed div : List Bool)
    (Pos : 0<m) (ModWidth : p≤2^m) (DF : F.natDegree≤e+1) (DQ : Q.natDegree≤e-1)
    (Safe : (min (e+1) (e-1)+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o)
    (First : seed.length≤(2*(m+a))*((e+1)+(e-1)+1))
    (Trial : div.length≤((e+1)+(e-1)+1)*(m+a))
    (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p (m+a) (represented id seed))
    (b : Fin (tapes k) → Tape Bool) :
    let D := e+1
    let E := e-1
    let n := D+E+1
    let w := m+a
    let payload := denseFieldPayload (residentDenseCoefficients m D F).flatten
      (residentDenseCoefficients m E Q).flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false)
      (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (F*Q) n).map ZMod.val)
    let budget := residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o
    let L := (ports2 k).C2
    b (oldAddress (engineAddress k 2 1))=Tape.mk₁ (bootWire (List.ofFn payload)) →
    (∀ i : Fin (engineSpan k), i≠1 →
      b (oldAddress (engineAddress k 2 i))=Tape.mk₁ []) →
    ∃ (t : Nat) (out : Fin (tapes k) → Tape Bool),
      0<t ∧ t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      (machine₂ hk Hk).run t (nextStart₂ k hk,b)=(ColdFinalRelay.afterC2 k hk,out) ∧
      (∀ j<t, (machine₂ hk Hk).step ((machine₂ hk Hk).run j (nextStart₂ k hk,b))≠none) ∧
      (machine₂ hk Hk).step (ColdFinalRelay.afterC2 k hk,out)=none ∧
      out (oldAddress (engineAddress k 2 0))=Tape.mk₁ (prepackedField bits) ∧
      (∀ v, out (oldAddress (engineAddress k 2 (residentDenseOutputAddress k v)))=
        prepackedWordTape [] bits v) ∧
      ∀ j, L.select j=none → out j=b j := by
  intro D E n w payload bits budget L Wire Virgin
  obtain ⟨arith,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt hk Hk F Q m a o D E seed div Pos ModWidth DF DQ
      (show E≤D by dsimp [D,E]; omega) Safe Small Prime Fits First Trial Divisor Seed
  obtain ⟨fuel,t,out,tFuel,Fuel,R,Esc,Tag,Keep⟩ :=
    mountedResidentDenseSourceAt_withView k payload bits budget hk Hk arith old word
      Run Proj On V Observe
  let C := residentDenseSource k hk Hk
  let C₂ := residentTapeMachine L C
  let M := machine₂ hk Hk
  let src : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
    prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload)))
  let init : FixedBitMultitape.Config (SourceQ k hk) (tapes k) := (src.1,b)
  have B (i : Fin (engineSpan k)) :
      b (oldAddress (engineAddress k 2 i))=src.2 i := by
    by_cases I : i=1
    · subst i
      exact Wire
    · rw [Virgin i I]
      symm
      revert I
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
      · intro _
        rfl
      · intro X
        exact (X rfl).elim
      · intro _
        rfl
  have Start : residentTapeView L init=src := Prod.ext rfl (funext B)
  have Step (s : FixedBitMultitape.Config (SourceQ k hk) (tapes k)) :
      M.step (core₂ s.1,s.2)=(C₂.step s).map (fun z => (core₂ z.1,z.2)) := by
    change M.step (.inr (.inr s.1),s.2)=(C₂.step s).map
      (fun z => ((.inr (.inr z.1) : Phase₂ k hk),z.2))
    simp only [FixedBitMultitape.step,M,C₂,L,machine₂,Option.map_map]
    rfl
  obtain ⟨finish,AtRun,Live,Idle,Reads,Frame⟩ :=
    residentColdFirstHalt L C M (fun q => core₂ q) Step init src out fuel t Start R
  change M.run t (nextStart₂ k hk,b)=(core₂ out.1,finish) at AtRun
  have End : core₂ out.1=ColdFinalRelay.afterC2 k hk :=
    congrArg (fun q : SourceQ k hk => core₂ q) Tag
  rw [End] at AtRun Idle
  have PosRun : 0<t := by
    cases t with
    | zero =>
      have H := congrArg Prod.fst AtRun
      cases H
    | succ t => exact Nat.zero_lt_succ _
  refine ⟨t,finish,PosRun,tFuel.trans Fuel,AtRun,Live,Idle,?_,?_,Frame⟩
  · exact (Reads 0).trans Esc
  · intro v
    exact (Reads (residentDenseOutputAddress k v)).trans (Keep v)

/-- The selected C2 engine cannot touch the retained old lanes or either
    physical loan tail. This exposes its frame using existing addresses. -/
theorem c2_frame_outside {k : Nat} {b z : Fin (tapes k) → Tape Bool}
    (Frame : ∀ j, (ports2 k).C2.select j=none → z j=b j)
    (j : Fin (tapes k)) (Away : j.val<2*engineSpan k ∨ 3*engineSpan k≤j.val) :
    z j=b j := by
  apply Frame
  cases S : (ports2 k).C2.select j with
  | none => rfl
  | some i =>
    have H := congrArg Fin.val ((ports2 k).C2.exactSelect j i S)
    have I := i.isLt
    change 2*engineSpan k+i.val=j.val at H
    rcases Away with A|A <;> omega

end ColdSecondRelay
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Consume exactly the nine-field packet from the first relay on its
existing C1 engine. The packed answer and the A/counter/marker/C2 heirs
are on that same board; this stops before the next relay. -/
theorem c1_product_uniform {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k) (e : Nat)
    (U B : Polynomial (ZMod p)) (m a o : Nat) (seed div : List Bool)
    (Pos : 0<m) (ModWidth : p≤2^m) (DU : U.natDegree≤e-1) (DB : B.natDegree≤e-1)
    (Safe : (e-1+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o)
    (First : seed.length≤(2*(m+a))*((e-1)+(e-1)+1))
    (Trial : div.length≤((e-1)+(e-1)+1)*(m+a))
    (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p (m+a) (represented id seed))
    (b : Fin (tapeCount k) → Tape Bool) :
    let D := e-1
    let n := D+D+1
    let w := m+a
    let payload := denseFieldPayload (residentDenseCoefficients m D U).flatten
      (residentDenseCoefficients m D B).flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false)
      (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (U*B) n).map ZMod.val)
    let budget := residentDensePackingBudget m a (D+1) (D+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(D+1)) seed.length div.length w n o
    let L := engine k 1
    let exit : Phase k hk := .inr (.inr (.inr .done))
    b (engineAddress k 1 1)=Tape.mk₁ (bootWire (List.ofFn payload)) →
    (∀ i : Fin (engineSpan k), i≠1 → b (engineAddress k 1 i)=Tape.mk₁ []) →
    ∃ (t : Nat) (out : Fin (tapeCount k) → Tape Bool),
      0<t ∧ t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      (machine hk Hk).run t (nextStart k hk,b)=(exit,out) ∧
      (∀ j<t, (machine hk Hk).step ((machine hk Hk).run j (nextStart k hk,b))≠none) ∧
      (machine hk Hk).step (exit,out)=none ∧
      out (engineAddress k 1 0)=Tape.mk₁ (prepackedField bits) ∧
      (∀ j, L.select j=none → out j=b j) ∧
      (∀ i : Fin 23, out (outerAddress k i)=b (outerAddress k i)) ∧
      ∀ i : Fin (engineSpan k), out (engineAddress k 2 i)=b (engineAddress k 2 i) := by
  intro D n w payload bits budget L exit Wire Virgin
  have Safe' : (min D D+1)*(p-1)^2<2^(m+a) := by simpa only [Nat.min_self,D] using Safe
  obtain ⟨arith,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt hk Hk U B m a o D D seed div Pos ModWidth DU DB
      le_rfl Safe' Small Prime Fits First Trial Divisor Seed
  obtain ⟨fuel,t,out,tFuel,Fuel,R,Esc,Tag,_⟩ :=
    mountedResidentDenseSourceAt_withView k payload bits budget hk Hk arith old word
      Run Proj On V Observe
  let C := residentDenseSource k hk Hk
  let C₁ := residentTapeMachine L C
  let M := machine hk Hk
  let src : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
    prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload)))
  let init : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k) := (src.1,b)
  have Bank (i : Fin (engineSpan k)) : b (engineAddress k 1 i)=src.2 i := by
    by_cases I : i=1
    · subst i
      exact Wire
    · rw [Virgin i I]
      symm
      revert I
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
      · intro _
        rfl
      · intro X
        exact (X rfl).elim
      · intro _
        rfl
  have Start : residentTapeView L init=src := Prod.ext rfl (funext Bank)
  have Step (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
      M.step (cold1Tag s.1,s.2)=(C₁.step s).map (fun z => (cold1Tag z.1,z.2)) := by
    change M.step (.inr (.inr s.1),s.2)=(C₁.step s).map
      (fun z => ((.inr (.inr z.1) : Phase k hk),z.2))
    have Row :
        M.transition (.inr (.inr s.1)) (fun i => (s.2 i).head) =
          (C₁.transition s.1 (fun i => (s.2 i).head)).map
            (fun z => ((.inr (.inr z.1) : Phase k hk),z.2)) := rfl
    unfold FixedBitMultitape.step
    rw [Row]
    cases C₁.transition s.1 (fun i => (s.2 i).head) <;> rfl
  obtain ⟨finish,AtRun,Live,Idle,Reads,Frame⟩ :=
    residentColdFirstHalt L C M (fun q => cold1Tag q) Step init src out fuel t Start R
  change M.run t (nextStart k hk,b)=(cold1Tag out.1,finish) at AtRun
  have End : cold1Tag out.1=exit :=
    congrArg (fun q : SourceQ k hk => cold1Tag q) Tag
  rw [End] at AtRun Idle
  have PosRun : 0<t := by
    cases t with
    | zero =>
      have H := congrArg Prod.fst AtRun
      cases H
    | succ t => exact Nat.zero_lt_succ _
  have Outside (j : Fin (tapeCount k)) (Disjoint : ∀ i, engineAddress k 1 i≠j) :
      L.select j=none := by
    cases H : L.select j with
    | none => rfl
    | some i => exact (Disjoint i (L.exactSelect j i H)).elim
  exact ⟨t,finish,PosRun,tFuel.trans Fuel,AtRun,Live,Idle,(Reads 0).trans Esc,Frame,
    fun i => Frame _ (Outside _ (fun j => engineAddress_ne_outer k 1 j i)),
    fun i => Frame _ (Outside _ (fun j =>
      engineAddress_ne_of_engine_ne (r:=1) (r':=2) (by decide) j i))⟩
private theorem c0ResidentLiveStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)}
    (Hit : (residentTapeMachine (engine k 0) (residentDenseSource k hk Hk)).step s=some t) :
    (machine hk Hk).step (.inl s.1,s.2)=some (.inl t.1,t.2) := by
  let C₀ := residentTapeMachine (engine k 0) (residentDenseSource k hk Hk)
  let M₀ := machine hk Hk
  let stamp (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
    FixedBitMultitape.Config (Phase k hk) (tapeCount k) := (.inl s.1,s.2)
  rcases s with ⟨q,d⟩
  let h : Fin (tapeCount k) → Bool := fun i => (d i).head
  change (C₀.transition q h).map _=some t at Hit
  cases G : C₀.transition q h with
  | none => rw [G] at Hit; cases Hit
  | some row =>
    rcases row with ⟨r,act⟩
    have G' : (residentTapeMachine (fixedPorts k).C0
        (residentDenseSource k hk Hk)).transition q h=some (r,act) := G
    have W : M₀.transition (.inl q) h=some (.inl r,act) := by
      unfold M₀ machine build
      simp only [G']
    unfold FixedBitMultitape.step
    change (M₀.transition (.inl q) h).map _=_
    rw [W]
    rw [G] at Hit
    exact congrArg (fun u : Option (FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) =>
      u.map stamp) Hit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The actual C0 receipt, retaining the already-consumed input tape
and the paid loader duration before the first C0 drain boundary. -/
theorem c0_product_uniform_withInput {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k) (e : Nat)
    (x y : Polynomial (ZMod p)) (m a o : Nat) (seed div : List Bool)
    (Pos : 0<m) (ModWidth : p≤2^m) (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (Safe : (e+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o)
    (First : seed.length≤(2*(m+a))*(e+e+1))
    (Trial : div.length≤(e+e+1)*(m+a))
    (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p (m+a) (represented id seed))
    (b : Fin (tapeCount k) → Tape Bool) :
    let D := e
    let n := D+D+1
    let w := m+a
    let payload := denseFieldPayload (residentDenseCoefficients m D x).flatten
      (residentDenseCoefficients m D y).flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false)
      (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (x*y) n).map ZMod.val)
    let budget := residentDensePackingBudget m a (D+1) (D+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(D+1)) seed.length div.length w n o
    let L := engine k 0
    let exit : Phase k hk := .inl (.inr .done)
    b (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn payload)) →
    (∀ i : Fin (engineSpan k), i≠1 → b (engineAddress k 0 i)=Tape.mk₁ []) →
    ∃ (t : Nat) (out : Fin (tapeCount k) → Tape Bool),
      0<t ∧ t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      (machine hk Hk).run t (start k hk,b)=(exit,out) ∧
      (∀ j<t, (machine hk Hk).step ((machine hk Hk).run j (start k hk,b))≠none) ∧
      out (engineAddress k 0 0)=Tape.mk₁ (prepackedField bits) ∧
      (∀ j, L.select j=none → out j=b j) ∧
      (∀ i : Fin 23, out (outerAddress k i)=b (outerAddress k i)) ∧
      (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
        out (engineAddress k r i)=b (engineAddress k r i)) ∧
      out (engineAddress k 0 1)=Tape.mk₂ (bootWire (List.ofFn payload)).reverse [] ∧
      3*denseFieldSize payload+36≤t := by
  intro D n w payload bits budget L exit Wire Virgin
  have Safe' : (min D D+1)*(p-1)^2<2^(m+a) := by simpa only [Nat.min_self,D] using Safe
  obtain ⟨arith,old,word,Run,Proj,On,V,Observe⟩ :=
    mountedDenseProductArithmeticAt hk Hk x y m a o D D seed div Pos ModWidth DX DY
      le_rfl Safe' Small Prime Fits First Trial Divisor Seed
  obtain ⟨fuel,t,out,tFuel,Fuel,R,Esc,Tag,_,Input,PaidLoad⟩ :=
    mountedResidentDenseSourceAt_withInputView k payload bits budget hk Hk arith old word
      Run Proj On V Observe
  let C := residentDenseSource k hk Hk
  let C₀ := residentTapeMachine L C
  let M := machine hk Hk
  let src : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
    prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload)))
  let init : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k) := (src.1,b)
  have Bank (i : Fin (engineSpan k)) : b (engineAddress k 0 i)=src.2 i := by
    by_cases I : i=1
    · subst i
      exact Wire
    · rw [Virgin i I]
      symm
      revert I
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
      · intro _
        rfl
      · intro X
        exact (X rfl).elim
      · intro _
        rfl
  have Start : residentTapeView L init=src := Prod.ext rfl (funext Bank)
  have Identity (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
      C₀.step (id s.1,s.2)=(C₀.step s).map (fun z => (id z.1,z.2)) := by
    rcases s with ⟨q,b⟩
    change C₀.step (q,b)=(C₀.step (q,b)).map (fun z => (z.1,z.2))
    cases C₀.step (q,b) with
    | none => rfl
    | some z => rcases z with ⟨u,d⟩; rfl
  obtain ⟨finish,AtRun,Live,_,Reads,Frame⟩ :=
    residentColdFirstHalt L C C₀ id Identity init src out fuel t Start R
  change C₀.run t init=(out.1,finish) at AtRun
  let embed (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
      FixedBitMultitape.Config (Phase k hk) (tapeCount k) := (.inl s.1,s.2)
  have Carry {s z : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)}
      (Hit : C₀.step s=some z) : M.step (embed s)=some (embed z) :=
    c0ResidentLiveStep₃ hk Hk Hit
  have Enter : embed init=(start k hk,b) := rfl
  have Prefix (i : Nat) (I : i≤t) : M.run i (embed init)=embed (C₀.run i init) :=
    live_prefix C₀ M embed Carry i init (fun j J => Live j (J.trans_le I))
  have RunDone : M.run t (start k hk,b)=(exit,finish) := by
    rw [← Enter,Prefix t le_rfl,AtRun]
    exact congrArg (fun q : SourceQ k hk => ((.inl q : Phase k hk),finish)) Tag
  have Earlier (i : Nat) (I : i<t) : M.step (M.run i (start k hk,b))≠none := by
    rw [← Enter,Prefix i I.le]
    cases K : C₀.step (C₀.run i init) with
    | none => exact (Live i I K).elim
    | some z => rw [Carry K]; exact Option.some_ne_none _
  have PosRun : 0<t := by
    cases t with
    | zero =>
      have H := congrArg Prod.fst RunDone
      cases H
    | succ t => exact Nat.zero_lt_succ _
  have Outside (j : Fin (tapeCount k)) (Disjoint : ∀ i, engineAddress k 0 i≠j) :
      L.select j=none := by
    cases H : L.select j with
    | none => rfl
    | some i => exact (Disjoint i (L.exactSelect j i H)).elim
  exact ⟨t,finish,PosRun,tFuel.trans Fuel,RunDone,Earlier,(Reads 0).trans Esc,Frame,
    fun i => Frame _ (Outside _ (fun j => engineAddress_ne_outer k 0 j i)),
    fun r HR i => Frame _ (Outside _ (fun j =>
      engineAddress_ne_of_engine_ne (r:=0) (r':=r) (Ne.symm HR) j i)),(Reads 1).trans Input,PaidLoad⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Consume the actual startup wire on engine C0 and stop precisely
at its drain's done tag. The original controller can then pay the next
relay gate; this result does not execute or assert a halt at that gate. -/
theorem c0_product_uniform {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k) (e : Nat)
    (x y : Polynomial (ZMod p)) (m a o : Nat) (seed div : List Bool)
    (Pos : 0<m) (ModWidth : p≤2^m) (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (Safe : (e+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o)
    (First : seed.length≤(2*(m+a))*(e+e+1))
    (Trial : div.length≤(e+e+1)*(m+a))
    (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p (m+a) (represented id seed))
    (b : Fin (tapeCount k) → Tape Bool) :
    let D := e
    let n := D+D+1
    let w := m+a
    let payload := denseFieldPayload (residentDenseCoefficients m D x).flatten
      (residentDenseCoefficients m D y).flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false)
      (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (x*y) n).map ZMod.val)
    let budget := residentDensePackingBudget m a (D+1) (D+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(D+1)) seed.length div.length w n o
    let L := engine k 0
    let exit : Phase k hk := .inl (.inr .done)
    b (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn payload)) →
    (∀ i : Fin (engineSpan k), i≠1 → b (engineAddress k 0 i)=Tape.mk₁ []) →
    ∃ (t : Nat) (out : Fin (tapeCount k) → Tape Bool),
      0<t ∧ t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      (machine hk Hk).run t (start k hk,b)=(exit,out) ∧
      (∀ j<t, (machine hk Hk).step ((machine hk Hk).run j (start k hk,b))≠none) ∧
      out (engineAddress k 0 0)=Tape.mk₁ (prepackedField bits) ∧
      (∀ j, L.select j=none → out j=b j) ∧
      (∀ i : Fin 23, out (outerAddress k i)=b (outerAddress k i)) ∧
      ∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
        out (engineAddress k r i)=b (engineAddress k r i) := by
  intro D n w payload bits budget L exit Wire Virgin
  obtain ⟨t,out,PosRun,Cap,Run,Live,Esc,Frame,Outer,Peers,_,_⟩ :=
    c0_product_uniform_withInput hk Hk e x y m a o seed div Pos ModWidth DX DY
      Safe Small Prime Fits First Trial Divisor Seed b Wire Virgin
  exact ⟨t,out,PosRun,Cap,Run,Live,Esc,Frame,Outer,Peers⟩

end ColdFirstRelay

section FixedMonicHandoffReads
set_option autoImplicit false

open Polynomial
open PrimeFieldFactorization.PublicFactorOutputCodec

private theorem coeff_ofDense_read {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) (i : Nat) :
    (ofDense xs).coeff i = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  rfl

private theorem padded_take_dense {p : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    {m n : Nat} (h : m ≤ n) : (denseCoeffs f n).take m = denseCoeffs f m := by
  simp only [denseCoeffs, ← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem padded_reverse_head {p : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    {D m i : Nat} (hi : i < m) (hD : i ≤ D) :
    (ofDense ((denseCoeffs f (D+1)).reverse.take m)).coeff i =
      (f.reflect D).coeff i := by
  have H : i < (denseCoeffs f (D+1)).length :=
    by simpa [denseCoeffs] using Nat.lt_succ_of_le hD
  have J : D-i < (List.range (D+1)).length := by simp
  rw [coeff_ofDense_read, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    List.getElem?_reverse H, coeff_reflect, revAt_le hD]
  simp only [denseCoeffs,List.length_map,List.length_range,Nat.add_sub_cancel,
    List.getElem?_map,List.getElem?_eq_getElem J,List.getElem_range,
    Option.map_some,Option.getD_some]

private theorem padded_reverse_head_width {p : Nat} [Fact p.Prime]
    (f : (ZMod p)[X]) (D m : Nat) :
    (ofDense ((denseCoeffs f (D+1)).reverse.take m)).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_ofDense_read,List.getD_eq_getElem?_getD,List.getElem?_eq_none,Option.getD_none]
  exact (List.length_take_le _ _).trans (by omega)

/-- Use the same literal coefficient blocks for the mounted product receipt
and both handoff listings. The double reversal is on records, not digits. -/
theorem fixedMonic_packed_listing {p : Nat} (f : (ZMod p)[X]) (w n j : Nat) :
    let cs := denseCoeffs f n
    let enc := fun (c : ZMod p) => canonicalBits w c.val
    let low := (cs.take j).map enc
    let high := (cs.drop j).reverse.map enc
    packFixedBlocks w (cs.map ZMod.val) =
      low.flatten ++ (high.flatMap List.reverse).reverse := by
  intro cs enc low high
  have H : high.reverse = (cs.drop j).map enc := by simp [high,List.map_reverse]
  rw [List.flatMap_def,← List.flatten_reverse,H]
  change ((cs.map ZMod.val).map (canonicalBits w)).flatten =
    ((cs.take j).map enc).flatten ++ ((cs.drop j).map enc).flatten
  rw [List.map_map,← List.flatten_append,← List.map_append,List.take_append_drop]
  rfl

private theorem padded_dense_ofDense {p : Nat} [Fact p.Prime] (cs : List (ZMod p)) :
    denseCoeffs (ofDense cs) cs.length = cs := by
  apply List.ext_getElem
  · simp [denseCoeffs]
  · intro j h₁ h₂
    simp only [denseCoeffs, List.getElem_map,List.getElem_range,coeff_ofDense_read,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂,Option.getD_some]

/-- Proof-only readback for the two block reversals already executed by
    the uniform handoffs. Neither stated ceiling requires a nonzero top slot. -/
theorem fixedMonic_handoff_reads {p : Nat} [Fact p.Prime] (e : Nat) (he : 0<e)
    (A P : (ZMod p)[X]) :
    let U := ofDense ((denseCoeffs A (2*e+1)).drop (e+1)).reverse
    let Q := ofDense ((denseCoeffs P (2*e-1)).take e).reverse
    U.natDegree ≤ e-1 ∧ (∀ i<e, U.coeff i=(A.reflect (2*e)).coeff i) ∧
      Q.natDegree ≤ e-1 ∧ (∀ i<e, (Q.reflect (e-1)).coeff i=P.coeff i) ∧
      denseCoeffs U e = ((denseCoeffs A (2*e+1)).drop (e+1)).reverse ∧
      denseCoeffs Q e = ((denseCoeffs P (2*e-1)).take e).reverse := by
  intro U Q
  have UA : ((denseCoeffs A (2*e+1)).drop (e+1)).reverse =
      (denseCoeffs A (2*e+1)).reverse.take e := by
    rw [List.take_reverse]
    simp only [denseCoeffs,List.length_map,List.length_range,
      show 2*e+1-e=e+1 by omega]
  have QP : ((denseCoeffs P (2*e-1)).take e).reverse =
      (denseCoeffs P ((e-1)+1)).reverse.take e := by
    rw [padded_take_dense P (show e≤2*e-1 by omega)]
    rw [show (e-1)+1=e by omega, List.take_of_length_le (by simp [denseCoeffs])]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [U,UA] using padded_reverse_head_width A (2*e) e
  · intro i hi
    simpa only [U,UA] using padded_reverse_head A hi (show i≤2*e by omega)
  · simpa only [Q,QP] using padded_reverse_head_width P (e-1) e
  · intro i hi
    have H : i≤e-1 := by omega
    rw [coeff_reflect,revAt_le H]
    change (ofDense (((denseCoeffs P (2*e-1)).take e).reverse)).coeff (e-1-i)=_
    rw [QP,padded_reverse_head P (show e-1-i<e by omega) (show e-1-i≤e-1 by omega),
      coeff_reflect,revAt_le (show e-1-i≤e-1 by omega),show e-1-(e-1-i)=i by omega]
  · have L : (((denseCoeffs A (2*e+1)).drop (e+1)).reverse).length=e := by
      simp only [List.length_reverse,List.length_drop,denseCoeffs,
        List.length_map,List.length_range]
      omega
    simpa only [U,L] using padded_dense_ofDense (((denseCoeffs A (2*e+1)).drop (e+1)).reverse)
  · have L : (((denseCoeffs P (2*e-1)).take e).reverse).length=e := by
      simp only [List.length_reverse,List.length_take,denseCoeffs,List.length_map,List.length_range,
        Nat.min_eq_left (show e≤2*e-1 by omega)]
    simpa only [Q,L] using padded_dense_ofDense (((denseCoeffs P (2*e-1)).take e).reverse)

end FixedMonicHandoffReads

namespace ColdFirstRelay.ColdSecondRelay

open Turing Polynomial PrimeFieldFactorization.PublicFactorOutputCodec

/-- Loader, packer, mounted arithmetic and source drain cap for one product. -/
def threeProductCap (k m a D E : Nat) (seed div : List Bool)
    (payload : Fin 9 → List Bool) (bits : List Bool) : Nat :=
  let w := m+a
  let n := D+E+1
  let budget := residentDensePackingBudget m a (D+1) (E+1)+1+
    residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n m
  3*denseFieldSize payload+36+budget+(4*bits.length+6)

private theorem mountedPrefix_join {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {i j : Nat} {s t u : FixedBitMultitape.Config Q N}
    (A : M.run i s=t ∧ ∀ l < i, M.step (M.run l s)≠none)
    (B : M.run j t=u ∧ ∀ l < j, M.step (M.run l t)≠none) :
    M.run (i+j) s=u ∧ ∀ l < i+j, M.step (M.run l s)≠none := by
  refine ⟨by rw [FixedBitMultitape.run_add,A.1]; exact B.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact A.2 l H
  · have K : l-i < j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,A.1]
    exact B.2 _ K

private theorem fixedFLastOther (k : Nat) (i : Fin 8) (v : Bool)
    (I : i≠0) (J : i≠4) :
    last (ports2 k) i v=oldAddress (loanAtIndex k i v) := by
  change (append2 k i).address (localPair v).succ=_
  unfold append2
  rw [ite_eq_right (show i≠loanIndex .polynomialPreinversePrefix from I),
    ite_eq_right (show i≠loanIndex .productCount from J)]
  cases v <;> rfl

/-- Only the two actual second-stage loans change owners. -/
def fixedFSecondLoans (loans : Fin 8 → List Bool) (Fword : List Bool) (n : Nat) :
    Fin 8 → List Bool :=
  fun i => if i=0 then Fword else if i=4 then List.replicate n true else loans i

/-- The same second relay from its original numbered fixed-F head set.
    No extra tape is selected to prepare the new loan table. -/
theorem secondRelay_fixedF_atC1 (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes k) → Tape Bool) (m n : Nat)
    (blocks : List (List Bool)) (high : List Bool)
    (loans : Fin 8 → List Bool) (Fword : List Bool)
    (Lengths : ∀ bits ∈ blocks, bits.length=(loans 6).length) (Pos : blocks.flatten≠[])
    (Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate m true))
    (Raw : b (oldAddress (engineAddress k 1 0))=Tape.mk₁ (prepackedField (blocks.flatten++high)))
    (Q : ∀ v, b (quotientAddress k v)=prepackedWordTape [] [] v)
    (Tmp : ∀ v, b (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v)
    (Count : ∀ v, b (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v)
    (Blank : b (oldAddress (engineAddress k 2 1))=Tape.mk₁ [])
    (Old : originalLoanHeads k loans (fun q => b (oldAddress q)))
    (F : ∀ v, b (divisorAddress k v)=prepackedWordTape [] Fword v)
    (Long : ∀ v, b (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) :
    let l₂ := fixedFSecondLoans loans Fword n
    let packet := bootWire (l₂ 0 :: blocks.reverse.flatten :: secondSuffix.map l₂)
    let scanTicks := blocks.length*(2*(l₂ 6).length+3)+2
    let appendixTicks :=
      (3*(l₂ 0).length+3)+(3*(l₂ 6).length+4)*blocks.reverse.length+
        (2+listedFieldTicks l₂ secondSuffix)
    ∃ (i : Nat) (out : Fin (tapes k) → Tape Bool),
      i ≤ prepackedFieldTicks (blocks.flatten++high) ∧
      scanLive hk Hk ((((2*m+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1))
        (afterC1 k hk,b) (nextStart₂ k hk,out) ∧
      out (oldAddress (engineAddress k 2 1))=Tape.mk₁ packet ∧
      out (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate packet.length true) ∧
      (∀ v, out (divisorAddress k v)=prepackedWordTape [] Fword v) ∧
      (∀ v, out (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) ∧
      (∀ v, out (oldAddress (dividendAddress k v))=b (oldAddress (dividendAddress k v))) ∧
      (∀ j : Fin (engineSpan k), j≠1 →
        out (oldAddress (engineAddress k 2 j))=b (oldAddress (engineAddress k 2 j))) ∧
      (∀ v, out (oldAddress (highMarksAddress k v))=
        prepackedWordTape (List.replicate blocks.length true) [] v) ∧
      originalLoanHeads k loans (fun q => out (oldAddress q)) ∧
      out (oldAddress (engineAddress k 0 1))=b (oldAddress (engineAddress k 0 1)) := by
  intro l₂ packet scanTicks appendixTicks
  have OrigLast (i : Fin 8) (v : Bool) : last (fixedPorts k) i v=loanAtIndex k i v := by
    cases v <;> rfl
  have Loans : fieldLoanHeads (ports2 k) l₂ b := by
    intro i v
    by_cases I : i=0
    · subst i
      cases v <;> exact F _
    · by_cases J : i=4
      · subst i
        cases v <;> exact Long _
      · rw [fixedFLastOther k i v I J]
        have H := Old i v
        change b (oldAddress (last (fixedPorts k) i v))=_ at H
        rw [OrigLast] at H
        simpa only [l₂,fixedFSecondLoans,ite_eq_right I,ite_eq_right J] using H
  obtain ⟨i,out,Cap,Live,Wire,AtMark,Back,KeepF,KeepA,Peer,CountOut,Park,Input⟩ :=
    secondRelay_uniform_withC0Input hk Hk b m blocks high l₂ Lengths Pos
      Mark Raw Q Tmp Count Blank Loans
  refine ⟨i,out,Cap,Live,Wire,AtMark,fun v => (KeepF v).trans (F v),?_,
    KeepA,Peer,CountOut,?_,Input⟩
  · intro v
    cases v
    · exact Back 4 false
    · exact Back 4 true
  · intro j v
    by_cases J : j=0 ∨ j=4
    · have H := Old j v
      change b (oldAddress (last (fixedPorts k) j v))=_ at H
      rw [OrigLast] at H
      change out (oldAddress (last (fixedPorts k) j v))=_
      rw [OrigLast]
      exact (Park j J v).trans H
    · have J₀ : j≠0 := fun E => J (Or.inl E)
      have J₄ : j≠4 := fun E => J (Or.inr E)
      have K := Back j v
      rw [fixedFLastOther k j v J₀ J₄] at K
      change out (oldAddress (last (fixedPorts k) j v))=_
      rw [OrigLast]
      simpa only [l₂,fixedFSecondLoans,ite_eq_right J₀,ite_eq_right J₄] using K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Compose the five actual mounted segments on the initially expanded
board. It stops at C2, before the next machine's return gate. -/
theorem mountedFixedFThreeProducts_withC0Input {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (DF : F.natDegree≤e+1) (DB : B.natDegree≤e-1)
    (Safe : (e+1)*(p-1)^2<2^(Nat.clog 2 p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := Nat.clog 2 p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let enc := fun (c : ZMod p) => canonicalBits m c.val
    let A := x*y
    let cs := denseCoeffs A n
    let loA := ((cs.take (e+1)).map enc).flatten
    let hiA := (cs.drop (e+1)).reverse.map enc
    let rawA := packFixedBlocks m (cs.map ZMod.val)
    let U := ofDense ((cs.drop (e+1)).reverse)
    let P := U*B
    let pc := denseCoeffs P h
    let loP := (pc.take e).map enc
    let rawP := packFixedBlocks m (pc.map ZMod.val)
    let Q := ofDense ((pc.take e).reverse)
    let rawZ := packFixedBlocks m ((denseCoeffs (F*Q) n).map ZMod.val)
    let fld := fun x₀ y₀ d =>
      denseFieldPayload x₀ y₀ seed div (List.replicate w false) (List.replicate d true)
        (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let pay₀ := fld (pad x e) (pad y e) n
    let pay₁ := fld (pad U (e-1)) (pad B (e-1)) h
    let pay₂ := fld (pad F (e+1)) (pad Q (e-1)) n
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let l₂ : Fin 8 → List Bool :=
      ![pad F (e+1),seed,div,List.replicate w false,List.replicate n true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let ws₁ := bootWire (hiA.flatten::List.ofFn l₁)
    let ws₂ := bootWire (l₂ 0::loP.reverse.flatten::secondSuffix.map l₂)
    let R₁ := prepackedFieldTicks rawA+2+
      ((rawA.length+1+(3*m+4)*e+
        (2+listedFieldTicks l₁ (List.finRange 8))+(ws₁.length+2))+1)
    let R₂ := (((2*ws₁.length+4)+(prepackedFieldTicks rawP+1))+
      (e*(2*m+3)+2))+
      ((3*(l₂ 0).length+3)+(3*m+4)*e+(2+listedFieldTicks l₂ secondSuffix))+
      (ws₂.length+2+1)
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    ∃ (t₀ r₁ t₁ r₂ t₂ : Nat) (out : Fin (tapes k) → Tape Bool),
      t₀≤threeProductCap k m a e e seed div pay₀ rawA ∧ r₁≤R₁ ∧
      t₁≤threeProductCap k m a (e-1) (e-1) seed div pay₁ rawP ∧ r₂≤R₂ ∧
      t₂≤threeProductCap k m a (e+1) (e-1) seed div pay₂ rawZ ∧
      scanLive hk Hk (t₀+r₁+t₁+r₂+t₂) (start₂ k hk,s) (ColdFinalRelay.afterC2 k hk,out) ∧
      (machine₂ hk Hk).step (ColdFinalRelay.afterC2 k hk,out)=none ∧
      (∀ v, out (oldAddress (dividendAddress k v))=
        (prepackedWordTape loA.reverse ((hiA.flatMap List.reverse).reverse) v).move .left) ∧
      (∀ v, out (divisorAddress k v)=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (loanAtIndex k 2 v))=prepackedWordTape [] div v) ∧
      (∀ v, out (oldAddress (loanAtIndex k 6 v))=prepackedWordTape [] (List.replicate m false) v) ∧
      out (oldAddress (engineAddress k 2 0))=Tape.mk₁ (prepackedField rawZ) ∧
      (∀ v, out (oldAddress (engineAddress k 2 (residentDenseOutputAddress k v)))=
        prepackedWordTape [] rawZ v) ∧
      U.natDegree≤e-1 ∧ Q.natDegree≤e-1 ∧
      (∀ i<e, U.coeff i=(A.reflect (2*e)).coeff i) ∧
      (∀ i<e, (Q.reflect (e-1)).coeff i=P.coeff i) ∧
      (∀ v, out (oldAddress (highMarksAddress k v))=
        prepackedWordTape (List.replicate e true) [] v) ∧
      originalLoanHeads k l₁ (fun j => out (oldAddress j)) ∧
      (∀ v, out (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) ∧
      out (oldAddress (engineAddress k 0 1))=Tape.mk₂ (bootWire (List.ofFn pay₀)).reverse [] ∧
      3*denseFieldSize pay₀+36≤t₀ := by
  intro m w n h seed div pad enc A cs loA hiA rawA U P pc loP rawP Q rawZ fld
    pay₀ pay₁ pay₂ l₁ l₂ ws₁ ws₂ R₁ R₂ b₀ Wire0 Work0 Peers Loans StartA Tmp Mark Count DFtail CountTail QTail
  let hiP := ((pc.drop e).map enc).flatten
  let M := machine hk Hk
  have Prime : 1<p := (Fact.out : Nat.Prime p).one_lt
  let : NeZero p := ⟨by omega⟩
  have Pos : 0<m := Nat.clog_pos (by decide) Prime
  have Fit : p≤2^m := Nat.le_pow_clog (by decide) p
  have Small : m+1≤w := by dsimp [w]; omega
  have SeedCert : ReciprocalCertificate p w (represented id seed) :=
    (canonicalReciprocalCertificate Prime w).2
  have DivP : represented id div=p := by
    have Fit' : p<2^(m+1) := by rw [pow_succ]; have H := Nat.two_pow_pos m; omega
    unfold div canonicalBits
    rw [represented_map]
    exact (encode_read (m+1) p 0 0 Fit' (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have SeedFit (j : Nat) (J : 0<j) : seed.length≤(2*w)*j := by
    rw [show seed.length=w from canonicalBits_length _ _]
    exact (by omega : w≤2*w).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) (Nat.succ_le_of_lt J))
  have DivFit (j : Nat) (J : 0<j) : div.length≤j*w := by
    rw [show div.length=m+1 from canonicalBits_length _ _]
    exact Small.trans
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right w (Nat.succ_le_of_lt J))
  have N0 : e+e+1=n := by dsimp [n]; omega
  have N1 : e-1+(e-1)+1=h := by dsimp [h]; omega
  have N2 : e+1+(e-1)+1=n := by dsimp [n]; omega
  have S1 : (e-1+1)*(p-1)^2<2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : e-1+1≤e+1)) Safe
  have S2 : (min (e+1) (e-1)+1)*(p-1)^2<2^w := by
    simpa only [Nat.min_eq_right (by omega : e-1≤e+1)] using S1
  have H0 : 0<e+e+1 := by omega
  have H1 : 0<e-1+(e-1)+1 := by omega
  have H2 : 0<e+1+(e-1)+1 := by omega
  obtain ⟨t₀,bA,_,Cap0,Run0,Live0,Raw0,_,Outer0,Peers0,Input0,Paid0⟩ :=
    c0_product_uniform_withInput hk Hk e x y m a m seed div Pos Fit DX DY Safe Small Prime Fit
      (SeedFit _ H0) (DivFit _ H0) DivP SeedCert b₀
      (by simpa only [N0] using Wire0) Work0
  have LenA : hiA.length=e := by
    simp only [hiA,List.length_map,List.length_reverse,List.length_drop,cs,denseCoeffs,
      List.length_range,n]
    omega
  have NonemptyA : hiA≠[] := by
    intro H
    rw [H,List.length_nil] at LenA
    omega
  have WidthA (xs : List Bool) (H : xs∈hiA) : xs.length=(l₁ 6).length := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp H
    change (canonicalBits m c.val).length=(List.replicate m false).length
    simp only [canonicalBits_length,List.length_replicate]
  have Width1Pos : l₁ 6≠[] := by
    intro W
    have H := congrArg List.length W
    change (List.replicate m false).length=0 at H
    rw [List.length_replicate] at H
    omega
  have MarkA : bA (wireMarksAddress k)=Tape.mk₁ [] := (Outer0 22).trans Mark
  have BlankA (v : Bool) : bA (dividendAddress k v)=prepackedWordTape [] [] v :=
    (Outer0 _).trans (StartA v)
  have TmpA (v : Bool) : bA (temporaryAddress k v)=prepackedWordTape [] [] v :=
    (Outer0 _).trans (Tmp v)
  have OrigLast (i : Fin 8) (v : Bool) :
      last (fixedPorts k) i v=loanAtIndex k i v := by
    cases v <;> rfl
  have LoanA : originalLoanHeads k l₁ bA := by
    intro i v
    have H := Loans i v
    change b₀ (last (fixedPorts k) i v)=_ at H
    rw [OrigLast] at H ⊢
    exact (Outer0 _).trans H
  obtain ⟨r₁,bU,CapR1,RunR1,LiveR1,WireU,KeepA,KeepLoans,KeepC1,KeepMark,KeepCount,KeepTmp,KeepC2,KeepInputR1⟩ :=
    firstRelay_uniform_retained hk Hk bA loA hiA l₁ NonemptyA Width1Pos
      WidthA
      (by rw [← fixedMonic_packed_listing A m n (e+1)]; simpa only [N0] using Raw0)
      BlankA TmpA (fun v => by rw [LenA]; exact (Outer0 _).trans (Count v)) LoanA
      ((Peers0 1 (by decide) 1).trans (Peers 1 (by decide) 1)) MarkA
  obtain ⟨DU,High,DQ,Qread,ReadU,ReadQ⟩ := fixedMonic_handoff_reads e he A P
  have EW : e-1+1=e := by omega
  have UWire : hiA.flatten=pad U (e-1) := by
    change (((cs.drop (e+1)).reverse).map enc).flatten=_
    rw [← ReadU]
    simp only [pad,residentDenseCoefficients,List.map_map,Function.comp_def,enc,EW,U,cs,n]
  have QWire : loP.reverse.flatten=pad Q (e-1) := by
    rw [show loP.reverse=((pc.take e).reverse.map enc) by simp [loP,List.map_reverse]]
    rw [← ReadQ]
    simp only [pad,residentDenseCoefficients,List.map_map,Function.comp_def,enc,EW,Q,pc,h]
  have Packet1 : ws₁=bootWire (List.ofFn pay₁) := by
    change bootWire (hiA.flatten::List.ofFn l₁)=_
    rw [UWire]
    rfl
  obtain ⟨t₁,bP,_,Cap1,Run1,Live1,Idle1,Raw1,Frame1,Outer1,Peer1⟩ :=
    c1_product_uniform hk Hk e U B m a m seed div Pos Fit DU DB S1 Small Prime Fit
      (SeedFit _ H1) (DivFit _ H1) DivP SeedCert bU
      (by rw [N1,← Packet1]; exact WireU)
      (fun i I => (KeepC1 i I).trans ((Peers0 1 (by decide) i).trans (Peers 1 (by decide) i)))
  have Old := mountedPrefix_join M
    (mountedPrefix_join M ⟨Run0,Live0⟩ ⟨RunR1,LiveR1⟩) ⟨Run1,Live1⟩
  let u₀ : FixedBitMultitape.Config (Phase k hk) (tapes k) := (start k hk,s)
  have Prev : residentTapeView (initialLanes k) u₀=(start k hk,b₀) := rfl
  obtain ⟨z,Wide,WideView,WideAt,Tail⟩ := priorPrefix₂ hk Hk u₀ (t₀+r₁+t₁)
    (by rw [Prev]; exact Old.2)
  rw [Prev,Old.1] at WideView WideAt
  have Ztag : z.1=.inr (.inr (.inr .done)) := congrArg Prod.fst WideView
  have WideLive : scanLive hk Hk (t₀+r₁+t₁) (start₂ k hk,s) (afterC1 k hk,z.2) := by
    rw [Ztag] at Wide
    exact Wide
  have LenP : loP.length=e := by
    simp only [loP,List.length_map,List.length_take,pc,denseCoeffs,List.length_range,
      Nat.min_eq_left (show e≤h by dsimp [h]; omega)]
  have WidthP (xs : List Bool) (H : xs∈loP) : xs.length=(l₂ 6).length := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp H
    change (canonicalBits m c.val).length=(List.replicate m false).length
    simp only [canonicalBits_length,List.length_replicate]
  have PosP : loP.flatten≠[] := by
    intro H
    cases L : loP with
    | nil => rw [L,List.length_nil] at LenP; omega
    | cons x xs =>
      have K := List.flatten_eq_nil_iff.mp H x (by rw [L]; simp)
      have W := WidthP x (by rw [L]; simp)
      change x.length=(List.replicate m false).length at W
      rw [K,List.length_nil,List.length_replicate] at W
      omega
  have PackP : rawP=loP.flatten++hiP := by
    have H := fixedMonic_packed_listing P m h e
    dsimp only at H
    rw [List.flatMap_def,← List.flatten_reverse,List.map_reverse,List.reverse_reverse] at H
    exact H
  have C2Virgin (i : Fin (engineSpan k)) :
      z.2 (oldAddress (engineAddress k 2 i))=Tape.mk₁ [] :=
    (WideAt _).trans ((Peer1 i).trans ((KeepC2 i).trans
      ((Peers0 2 (by decide) i).trans (Peers 2 (by decide) i))))
  have TailF (v : Bool) : z.2 (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v :=
    (Tail (if v then 1 else 0)).trans (DFtail v)
  have TailC (v : Bool) : z.2 (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v :=
    (Tail (if v then 3 else 2)).trans (CountTail v)
  have TailQ (v : Bool) : z.2 (quotientAddress k v)=prepackedWordTape [] [] v :=
    (Tail (if v then 5 else 4)).trans (QTail v)
  have Loans2 : fieldLoanHeads (ports2 k) l₂ z.2 := by
    intro i v
    by_cases I : i=0
    · subst i
      cases v <;> exact TailF _
    · by_cases J : i=4
      · subst i
        cases v <;> exact TailC _
      · rw [fixedFLastOther k i v I J]
        have W : l₁ i=l₂ i := by fin_cases i <;> first | exact (I rfl).elim | exact (J rfl).elim | rfl
        rw [← W]
        have H := KeepLoans i v
        change bU (last (fixedPorts k) i v)=_ at H
        rw [OrigLast] at H
        exact (WideAt _).trans ((Outer1 _).trans H)
  obtain ⟨i,bQ,Di,LR2,WireQ,_,OutLoans,KeepF,KeepA2,Peer2,CountQ,KeepParked,KeepInputR2⟩ :=
    secondRelay_uniform_withC0Input hk Hk z.2 ws₁.length loP hiP l₂ WidthP PosP
      ((WideAt _).trans ((Outer1 22).trans KeepMark))
      (by rw [← PackP]; exact (WideAt _).trans (by simpa only [N1] using Raw1))
      TailQ (fun v => (WideAt _).trans ((Outer1 _).trans (KeepTmp v)))
      (fun v => by
        rw [LenP]
        have H : bU (highMarksAddress k v)=prepackedWordTape (List.replicate e true) [] v :=
          by simpa only [LenA] using KeepCount v
        exact (WideAt _).trans ((Outer1 _).trans H))
      (C2Virgin 1) Loans2
  have Packet2 : ws₂=bootWire (List.ofFn pay₂) := by
    change bootWire (l₂ 0::loP.reverse.flatten::secondSuffix.map l₂)=_
    rw [QWire]
    rfl
  obtain ⟨t₂,out,_,Cap2,Run2,Live2,Idle2,Esc2,FQ2,Frame2⟩ :=
    c2_product_uniform hk Hk e F Q m a m seed div Pos Fit DF DQ S2 Small Prime Fit
      (SeedFit _ H2) (DivFit _ H2) DivP SeedCert bQ
      (by rw [N2,← Packet2]; exact WireQ)
      (fun j J => (Peer2 j J).trans (C2Virgin j))
  have Outside (j : Fin 23) : (ports2 k).C2.select (oldAddress (outerAddress k j))=none := by
    cases H : (ports2 k).C2.select (oldAddress (outerAddress k j)) with
    | none => rfl
    | some i =>
      have G := (ports2 k).C2.exactSelect _ _ H
      exact (engineAddress_ne_outer k 2 i j (oldAddress_injective _ G)).elim
  have OutsideTail (j : Fin 6) : (ports2 k).C2.select (tailAddress k j)=none := by
    have H : ¬(tailAddress k j).val<tapeCount k := by
      change ¬tapeCount k+j.val<tapeCount k
      omega
    change inclSelect (engine k 2) (tailAddress k j)=none
    unfold inclSelect
    rw [dite_eq_right H]
  have Width2 : (l₂ 6).length=m := by
    change (List.replicate m false).length=m
    exact List.length_replicate
  have R2At : (((2*ws₁.length+4)+(i+1))+
      (loP.length*(2*(l₂ 6).length+3)+2))+
      ((3*(l₂ 0).length+3)+(3*(l₂ 6).length+4)*loP.reverse.length+
        (2+listedFieldTicks l₂ secondSuffix))+(ws₂.length+2+1) ≤ R₂ := by
    have Di' : i≤prepackedFieldTicks rawP := by rw [PackP]; exact Di
    dsimp only [R₂]
    rw [List.length_reverse,LenP,Width2]
    omega
  refine ⟨t₀,r₁,t₁,_,t₂,out,?_,?_,?_,R2At,?_,scanLive_join (scanLive_join WideLive LR2) ⟨Run2,Live2⟩,
    Idle2,?_,?_,?_,?_,?_,?_,DU,DQ,High,Qread,?_,?_,?_,?_,?_⟩
  · simpa only [threeProductCap,N0] using Cap0
  · have Width1 : (l₁ 6).length=m := by
      change (List.replicate m false).length=m
      exact List.length_replicate
    have PackA : rawA=loA++(hiA.flatMap List.reverse).reverse :=
      fixedMonic_packed_listing A m n (e+1)
    dsimp only [R₁]
    rw [PackA]
    simpa only [LenA,Width1] using CapR1
  · simpa only [threeProductCap,N1] using Cap1
  · simpa only [threeProductCap,N2] using Cap2
  · intro v
    exact (Frame2 _ (Outside _)).trans ((KeepA2 v).trans
      ((WideAt _).trans ((Outer1 _).trans (KeepA v))))
  · intro v
    exact (Frame2 _ (OutsideTail (if v then 1 else 0))).trans
      ((KeepF v).trans (Tail (if v then 1 else 0)))
  · intro v
    have K := OutLoans 2 v
    rw [fixedFLastOther k 2 v (by decide) (by decide)] at K
    exact (Frame2 _ (Outside _)).trans K
  · intro v
    have K := OutLoans 6 v
    rw [fixedFLastOther k 6 v (by decide) (by decide)] at K
    exact (Frame2 _ (Outside _)).trans K
  · simpa only [N2] using Esc2
  · simpa only [N2] using FQ2
  · intro v
    have H := CountQ v
    rw [LenP] at H
    exact (Frame2 _ (Outside _)).trans H
  · intro i v
    change out (oldAddress (last (fixedPorts k) i v))=_
    rw [OrigLast]
    refine (Frame2 _ (Outside _)).trans ?_
    by_cases I : i=0 ∨ i=4
    · have K := KeepLoans i v
      change bU (last (fixedPorts k) i v)=_ at K
      rw [OrigLast] at K
      exact (KeepParked i I v).trans ((WideAt _).trans ((Outer1 _).trans K))
    · have I₀ : i≠0 := fun E => I (Or.inl E)
      have I₄ : i≠4 := fun E => I (Or.inr E)
      have K := OutLoans i v
      rw [fixedFLastOther k i v I₀ I₄] at K
      have W : l₂ i=l₁ i := by
        fin_cases i <;> first | exact (I₀ rfl).elim | exact (I₄ rfl).elim | rfl
      rw [W] at K
      exact K
  · intro v
    have H : bQ (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v := by
      cases v
      · exact OutLoans 4 false
      · exact OutLoans 4 true
    exact (Frame2 _ (OutsideTail (if v then 3 else 2))).trans H
  · have Away1 : (engine k 1).select (engineAddress k 0 1)=none := by
      cases E : (engine k 1).select (engineAddress k 0 1) with
      | none => rfl
      | some i =>
        exact (engineAddress_ne_of_engine_ne (r:=1) (r':=0) (by decide) i 1
          ((engine k 1).exactSelect _ _ E)).elim
    have Away2 : (ports2 k).C2.select (oldAddress (engineAddress k 0 1))=none := by
      cases E : (ports2 k).C2.select (oldAddress (engineAddress k 0 1)) with
      | none => rfl
      | some i =>
        exact (engineAddress_ne_of_engine_ne (r:=2) (r':=0) (by decide) i 1
          (oldAddress_injective _ ((ports2 k).C2.exactSelect _ _ E))).elim
    have H := Input0
    rw [N0] at H
    exact (Frame2 _ Away2).trans (KeepInputR2.trans
      ((WideAt _).trans ((Frame1 _ Away1).trans (KeepInputR1.trans H))))
  · rw [N0] at Paid0
    exact Paid0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Compose the five actual mounted segments on the initially expanded
board. It stops at C2, before the next machine's return gate. -/
theorem mountedFixedFThreeProducts_retained {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (DF : F.natDegree≤e+1) (DB : B.natDegree≤e-1)
    (Safe : (e+1)*(p-1)^2<2^(Nat.clog 2 p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := Nat.clog 2 p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let enc := fun (c : ZMod p) => canonicalBits m c.val
    let A := x*y
    let cs := denseCoeffs A n
    let loA := ((cs.take (e+1)).map enc).flatten
    let hiA := (cs.drop (e+1)).reverse.map enc
    let rawA := packFixedBlocks m (cs.map ZMod.val)
    let U := ofDense ((cs.drop (e+1)).reverse)
    let P := U*B
    let pc := denseCoeffs P h
    let loP := (pc.take e).map enc
    let rawP := packFixedBlocks m (pc.map ZMod.val)
    let Q := ofDense ((pc.take e).reverse)
    let rawZ := packFixedBlocks m ((denseCoeffs (F*Q) n).map ZMod.val)
    let fld := fun x₀ y₀ d =>
      denseFieldPayload x₀ y₀ seed div (List.replicate w false) (List.replicate d true)
        (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let pay₀ := fld (pad x e) (pad y e) n
    let pay₁ := fld (pad U (e-1)) (pad B (e-1)) h
    let pay₂ := fld (pad F (e+1)) (pad Q (e-1)) n
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let l₂ : Fin 8 → List Bool :=
      ![pad F (e+1),seed,div,List.replicate w false,List.replicate n true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let ws₁ := bootWire (hiA.flatten::List.ofFn l₁)
    let ws₂ := bootWire (l₂ 0::loP.reverse.flatten::secondSuffix.map l₂)
    let R₁ := prepackedFieldTicks rawA+2+
      ((rawA.length+1+(3*m+4)*e+
        (2+listedFieldTicks l₁ (List.finRange 8))+(ws₁.length+2))+1)
    let R₂ := (((2*ws₁.length+4)+(prepackedFieldTicks rawP+1))+
      (e*(2*m+3)+2))+
      ((3*(l₂ 0).length+3)+(3*m+4)*e+(2+listedFieldTicks l₂ secondSuffix))+
      (ws₂.length+2+1)
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    ∃ (t₀ r₁ t₁ r₂ t₂ : Nat) (out : Fin (tapes k) → Tape Bool),
      t₀≤threeProductCap k m a e e seed div pay₀ rawA ∧ r₁≤R₁ ∧
      t₁≤threeProductCap k m a (e-1) (e-1) seed div pay₁ rawP ∧ r₂≤R₂ ∧
      t₂≤threeProductCap k m a (e+1) (e-1) seed div pay₂ rawZ ∧
      scanLive hk Hk (t₀+r₁+t₁+r₂+t₂) (start₂ k hk,s) (ColdFinalRelay.afterC2 k hk,out) ∧
      (machine₂ hk Hk).step (ColdFinalRelay.afterC2 k hk,out)=none ∧
      (∀ v, out (oldAddress (dividendAddress k v))=
        (prepackedWordTape loA.reverse ((hiA.flatMap List.reverse).reverse) v).move .left) ∧
      (∀ v, out (divisorAddress k v)=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (loanAtIndex k 2 v))=prepackedWordTape [] div v) ∧
      (∀ v, out (oldAddress (loanAtIndex k 6 v))=prepackedWordTape [] (List.replicate m false) v) ∧
      out (oldAddress (engineAddress k 2 0))=Tape.mk₁ (prepackedField rawZ) ∧
      (∀ v, out (oldAddress (engineAddress k 2 (residentDenseOutputAddress k v)))=
        prepackedWordTape [] rawZ v) ∧
      U.natDegree≤e-1 ∧ Q.natDegree≤e-1 ∧
      (∀ i<e, U.coeff i=(A.reflect (2*e)).coeff i) ∧
      (∀ i<e, (Q.reflect (e-1)).coeff i=P.coeff i) ∧
      (∀ v, out (oldAddress (highMarksAddress k v))=
        prepackedWordTape (List.replicate e true) [] v) ∧
      originalLoanHeads k l₁ (fun j => out (oldAddress j)) ∧
      ∀ v, out (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v := by
  intro m w n h seed div pad enc A cs loA hiA rawA U P pc loP rawP Q rawZ fld
    pay₀ pay₁ pay₂ l₁ l₂ ws₁ ws₂ R₁ R₂ b₀ Wire0 Work0 Peers Loans StartA Tmp Mark Count DFtail CountTail QTail
  obtain ⟨t₀,r₁,t₁,r₂,t₂,out,C0,R1,C1,R2,C2,Trace,Idle,Aout,Fout,Pout,Wout,Esc,FQ,
    DU,DQ,High,Read,CountOut,LoanOut,TailCount,_,_⟩ :=
    mountedFixedFThreeProducts_withC0Input hk Hk e a he ha x y F B DX DY DF DB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count DFtail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,out,C0,R1,C1,R2,C2,Trace,Idle,Aout,Fout,Pout,Wout,Esc,FQ,
    DU,DQ,High,Read,CountOut,LoanOut,TailCount⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Compose the five actual mounted segments on the initially expanded
board. It stops at C2, before the next machine's return gate. -/
theorem mountedFixedFThreeProducts {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (DF : F.natDegree≤e+1) (DB : B.natDegree≤e-1)
    (Safe : (e+1)*(p-1)^2<2^(Nat.clog 2 p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := Nat.clog 2 p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let enc := fun (c : ZMod p) => canonicalBits m c.val
    let A := x*y
    let cs := denseCoeffs A n
    let loA := ((cs.take (e+1)).map enc).flatten
    let hiA := (cs.drop (e+1)).reverse.map enc
    let rawA := packFixedBlocks m (cs.map ZMod.val)
    let U := ofDense ((cs.drop (e+1)).reverse)
    let P := U*B
    let pc := denseCoeffs P h
    let loP := (pc.take e).map enc
    let rawP := packFixedBlocks m (pc.map ZMod.val)
    let Q := ofDense ((pc.take e).reverse)
    let rawZ := packFixedBlocks m ((denseCoeffs (F*Q) n).map ZMod.val)
    let fld := fun x₀ y₀ d =>
      denseFieldPayload x₀ y₀ seed div (List.replicate w false) (List.replicate d true)
        (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let pay₀ := fld (pad x e) (pad y e) n
    let pay₁ := fld (pad U (e-1)) (pad B (e-1)) h
    let pay₂ := fld (pad F (e+1)) (pad Q (e-1)) n
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let l₂ : Fin 8 → List Bool :=
      ![pad F (e+1),seed,div,List.replicate w false,List.replicate n true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let ws₁ := bootWire (hiA.flatten::List.ofFn l₁)
    let ws₂ := bootWire (l₂ 0::loP.reverse.flatten::secondSuffix.map l₂)
    let R₁ := prepackedFieldTicks rawA+2+
      ((rawA.length+1+(3*m+4)*e+
        (2+listedFieldTicks l₁ (List.finRange 8))+(ws₁.length+2))+1)
    let R₂ := (((2*ws₁.length+4)+(prepackedFieldTicks rawP+1))+
      (e*(2*m+3)+2))+
      ((3*(l₂ 0).length+3)+(3*m+4)*e+(2+listedFieldTicks l₂ secondSuffix))+
      (ws₂.length+2+1)
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    ∃ (t₀ r₁ t₁ r₂ t₂ : Nat) (out : Fin (tapes k) → Tape Bool),
      t₀≤threeProductCap k m a e e seed div pay₀ rawA ∧ r₁≤R₁ ∧
      t₁≤threeProductCap k m a (e-1) (e-1) seed div pay₁ rawP ∧ r₂≤R₂ ∧
      t₂≤threeProductCap k m a (e+1) (e-1) seed div pay₂ rawZ ∧
      scanLive hk Hk (t₀+r₁+t₁+r₂+t₂) (start₂ k hk,s) (ColdFinalRelay.afterC2 k hk,out) ∧
      (machine₂ hk Hk).step (ColdFinalRelay.afterC2 k hk,out)=none ∧
      (∀ v, out (oldAddress (dividendAddress k v))=
        (prepackedWordTape loA.reverse ((hiA.flatMap List.reverse).reverse) v).move .left) ∧
      (∀ v, out (divisorAddress k v)=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (loanAtIndex k 2 v))=prepackedWordTape [] div v) ∧
      (∀ v, out (oldAddress (loanAtIndex k 6 v))=prepackedWordTape [] (List.replicate m false) v) ∧
      out (oldAddress (engineAddress k 2 0))=Tape.mk₁ (prepackedField rawZ) ∧
      (∀ v, out (oldAddress (engineAddress k 2 (residentDenseOutputAddress k v)))=
        prepackedWordTape [] rawZ v) ∧
      U.natDegree≤e-1 ∧ Q.natDegree≤e-1 ∧
      (∀ i<e, U.coeff i=(A.reflect (2*e)).coeff i) ∧
      ∀ i<e, (Q.reflect (e-1)).coeff i=P.coeff i := by
  intro m w n h seed div pad enc A cs loA hiA rawA U P pc loP rawP Q rawZ fld
    pay₀ pay₁ pay₂ l₁ l₂ ws₁ ws₂ R₁ R₂ b₀ Wire0 Work0 Peers Loans StartA Tmp Mark Count DFtail CountTail QTail
  obtain ⟨t₀,r₁,t₁,r₂,t₂,out,C0,R1,C1,R2,C2,Trace,Idle,Aout,Fout,Pout,Wout,Esc,FQ,
    DU,DQ,High,Read,_,_,_⟩ :=
    mountedFixedFThreeProducts_retained hk Hk e a he ha x y F B DX DY DF DB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count DFtail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,out,C0,R1,C1,R2,C2,Trace,Idle,Aout,Fout,Pout,Wout,Esc,FQ,
    DU,DQ,High,Read⟩

end ColdFirstRelay.ColdSecondRelay

section FixedMonicReturnAlgebra
open Polynomial PrimeFieldFactorization.PublicFactorOutputCodec

/-- The selected quotient is already forced by the literal high and
low reads and the supplied width-e inverse congruence. This part
does not inspect or require a degree bound on the returned residue. -/
theorem fixedMonic_quotient_reads {K : Type*} [CommRing K] [Nontrivial K]
    (e : Nat) (he : 0<e) (x y F B A U P Q : K[X])
    (hx : x.natDegree≤e) (hy : y.natDegree≤e)
    (mono : F.Monic) (degF : F.natDegree=e+1)
    (run0 : A=x*y)
    (high : ∀ i<e, U.coeff i=(A.reflect (2*e)).coeff i)
    (invB : (X^e : K[X]) ∣ F.reflect (e+1)*B-1)
    (run1 : P=U*B)
    (qwidth : Q.natDegree≤e-1)
    (qread : ∀ i<e, (Q.reflect (e-1)).coeff i=P.coeff i) :
    A /ₘ F=Q := by
  let q := A /ₘ F
  let r := A %ₘ F
  let Fr := F.reflect (e+1)
  let qr := q.reflect (e-1)
  have fdeg : F.degree = ((e+1 : Nat) : WithBot Nat) := by
    rw [degree_eq_natDegree mono.ne_zero,degF]
  have da : A.natDegree≤2*e := by
    rw [run0]
    exact natDegree_mul_le.trans (by omega)
  have dq : q.natDegree≤e-1 := by
    dsimp only [q]
    rw [natDegree_divByMonic A mono,degF]
    omega
  have dr : r.degree < (e+1 : Nat) := by
    rw [← fdeg]
    exact degree_modByMonic_lt A mono
  have reflect_product : (F*q).reflect (2*e)=Fr*qr := by
    rw [show 2*e=(e+1)+(e-1) by omega]
    exact reflect_mul F q degF.le dq
  have reflect_eq : A.reflect (2*e)=r.reflect (2*e)+Fr*qr := by
    calc
      _ = (r+F*q).reflect (2*e) :=
        congrArg (reflect (2*e)) (modByMonic_add_div A F).symm
      _ = _ := by rw [reflect_add,reflect_product]
  have hU : (X^e : K[X]) ∣ U-Fr*qr := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have rr : (r.reflect (2*e)).coeff i=0 := by
      rw [coeff_reflect,revAt_le (show i≤2*e by omega)]
      exact (degree_lt_iff_coeff_zero r (e+1)).mp dr _ (by omega)
    rw [coeff_sub,sub_eq_zero,high i hi]
    have C := congrArg (fun f : K[X] => f.coeff i) reflect_eq
    simpa only [coeff_add,rr,zero_add] using C
  have hP : (X^e : K[X]) ∣ P-qr := by
    rw [run1,show U*B-qr=(U-Fr*qr)*B+(Fr*B-1)*qr by ring]
    exact dvd_add (dvd_mul_of_dvd_left hU B) (dvd_mul_of_dvd_left invB qr)
  have dqref : qr.natDegree≤e-1 :=
    (natDegree_reflect_le (N:=e-1) (p:=q)).trans (max_le le_rfl dq)
  have dQref : (Q.reflect (e-1)).natDegree≤e-1 :=
    (natDegree_reflect_le (N:=e-1) (p:=Q)).trans (max_le le_rfl qwidth)
  have Qref : Q.reflect (e-1)=qr := by
    ext i
    by_cases I : i<e
    · have C := Polynomial.X_pow_dvd_iff.mp hP i I
      rw [coeff_sub,sub_eq_zero] at C
      exact (qread i I).trans C
    · have L : e-1 < i := by omega
      rw [coeff_eq_zero_of_natDegree_lt (dQref.trans_lt L),
        coeff_eq_zero_of_natDegree_lt (dqref.trans_lt L)]
  have qe : Q=A /ₘ F := by
    simpa only [qr,q,reflect_reflect] using congrArg (reflect (e-1)) Qref
  exact qe.symm

/-- Reify the already padded coefficient words without interpreting
a high zero as a different coefficient position. -/
private theorem ofDense_fixedPadded {p : Nat} [Fact p.Prime]
    (f : (ZMod p)[X]) (n : Nat) (H : f.natDegree<n) :
    ofDense (denseCoeffs f n)=f := by
  ext i
  change (denseCoeffs f n)[i]?.getD 0=f.coeff i
  by_cases I : i<n
  · have L : i<(denseCoeffs f n).length := by simpa [denseCoeffs] using I
    rw [List.getElem?_eq_getElem L]
    simp only [denseCoeffs,List.getElem_map,List.getElem_range,Option.getD_some]
  · have L : (denseCoeffs f n).length ≤ i :=
      by simpa [denseCoeffs] using Nat.le_of_not_gt I
    rw [List.getElem?_eq_none L,Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (H.trans_le (Nat.le_of_not_gt I))).symm

/-- Algebra on the same polynomial readback of an actual packed
return. The caller supplies the same padded A/FQ lists and their
returned subtraction equality, not a second run or a residue width. -/
theorem fixedMonic_return_of_dense {p : Nat} [Fact p.Prime] (e : Nat) (he : 0<e)
    (x y F B U Q : (ZMod p)[X]) (kept : List (ZMod p))
    (hx : x.natDegree≤e) (hy : y.natDegree≤e)
    (mono : F.Monic) (degF : F.natDegree=e+1)
    (high : ∀ i<e, U.coeff i=((x*y).reflect (2*e)).coeff i)
    (invB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (qwidth : Q.natDegree≤e-1)
    (qread : ∀ i<e, (Q.reflect (e-1)).coeff i=(U*B).coeff i)
    (Value : ofDense kept=ofDense (denseCoeffs (x*y) (2*e+1))-
      ofDense (denseCoeffs (F*Q) (2*e+1))) :
    (x*y) /ₘ F=Q ∧ ofDense kept=(x*y) %ₘ F := by
  have Hq := fixedMonic_quotient_reads e he x y F B (x*y) U (U*B) Q
    hx hy mono degF rfl high invB rfl qwidth qread
  have HA : (x*y).natDegree<2*e+1 := natDegree_mul_le.trans_lt (by omega)
  have HZ : (F*Q).natDegree<2*e+1 := natDegree_mul_le.trans_lt (by omega)
  refine ⟨Hq,?_⟩
  rw [Value,ofDense_fixedPadded _ _ HA,ofDense_fixedPadded _ _ HZ]
  have E := modByMonic_add_div (x*y) F
  rw [Hq] at E
  exact sub_eq_iff_eq_add.mpr E.symm

end FixedMonicReturnAlgebra

namespace ColdFirstRelay.ColdSecondRelay
open Turing Polynomial PrimeFieldFactorization.PublicFactorOutputCodec

private theorem fixedFWordsLength {p : Nat} (m : Nat) (xs : List (ZMod p)) :
    ((xs.map (fun x => canonicalBits m x.val)).flatten).length=m*xs.length := by
  simpa only [packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def,List.length_map]
    using packFixedBlocksLength m (xs.map ZMod.val)

private theorem fixedFPadLength {p : Nat} (m d : Nat) (f : Polynomial (ZMod p)) :
    (residentDenseCoefficients m d f).flatten.length=m*(d+1) := by
  simpa only [residentDenseCoefficients,List.map_map,Function.comp_def] using
    (fixedFWordsLength m (denseCoeffs f (d+1))).trans (by simp [denseCoeffs])

private theorem fixedFSumMapLe {α : Type*} (L : List α) (f : α → Nat) (c : Nat)
    (H : ∀ a ∈ L, f a≤c) : (L.map f).sum≤L.length*c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (L.length*c) c]
    exact Nat.add_le_add (H x (by simp)) (ih (fun a A => H a (by simp [A])))

private theorem fixedFProductCapBucket {p k m a D E N : Nat}
    (K : 2≤k) (W : 1≤m+a) (Order : E≤D) (Slots : D+E+1≤N)
    (f g : Polynomial (ZMod p)) (seed div : List Bool)
    (S : seed.length≤(2*(m+a))*(D+E+1)) (V : div.length≤(D+E+1)*(m+a)) :
    let w := m+a
    let j := D+E+1
    let msg := denseFieldPayload (residentDenseCoefficients m D f).flatten
      (residentDenseCoefficients m E g).flatten seed div (List.replicate w false)
      (List.replicate j true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let raw := packFixedBlocks m ((denseCoeffs (f*g) j).map ZMod.val)
    threeProductCap k m a D E seed div msg raw ≤
      residentDenseSourceCoefficientAt k*(toomPointCount k)^(Nat.clog k (2*(N*w)+1)) := by
  intro w j msg raw
  have FieldSize : denseFieldSize msg = residentDenseInputSize m a m D E seed.length div.length := by
    change ([ (residentDenseCoefficients m D f).flatten.length,
      (residentDenseCoefficients m E g).flatten.length,seed.length,div.length,
      (List.replicate w false).length,(List.replicate j true).length,
      (List.replicate m false).length,(List.replicate m false).length,
      (List.replicate a false).length ] : List Nat).sum=_
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_replicate,fixedFPadLength,
      residentDenseInputSize,w,j]
    omega
  have RawSize : raw.length=m*j := by simp [raw,packFixedBlocksLength,denseCoeffs]
  have C : threeProductCap k m a D E seed div msg raw =
      residentDenseSourceClockAt k m a m D E seed.length div.length := by
    unfold threeProductCap residentDenseSourceClockAt
    rw [FieldSize,RawSize]
  rw [C]
  have M : m≤m+a := Nat.le_add_right _ _
  refine (residentDenseSourceClockAt_le_bucket K W Order M S V).trans ?_
  have H : 2*(j*w)+1≤2*(N*w)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Slots)) _
  have Base : 0<toomPointCount k := by unfold toomPointCount; omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Base (Nat.clog_mono_right k H))

private theorem fixedFRelayCapLinear (m e N : Nat) (rawA rawP Uword Qword : List Bool)
    (l₁ l₂ : Fin 8 → List Bool)
    (En : e≤N) (Em : m*e≤N)
    (RawA : rawA.length≤N) (RawP : rawP.length≤N)
    (WU : Uword.length≤N) (WQ : Qword.length≤N)
    (L₁ : ∀ i, (l₁ i).length≤N) (L₂ : ∀ i, (l₂ i).length≤N) :
    let ws₁ := bootWire (Uword::List.ofFn l₁)
    let ws₂ := bootWire (l₂ 0::Qword::secondSuffix.map l₂)
    let R₁ := prepackedFieldTicks rawA+2+
      ((rawA.length+1+(3*m+4)*e+
        (2+listedFieldTicks l₁ (List.finRange 8))+(ws₁.length+2))+1)
    let R₂ := (((2*ws₁.length+4)+(prepackedFieldTicks rawP+1))+
      (e*(2*m+3)+2))+
      ((3*(l₂ 0).length+3)+(3*m+4)*e+(2+listedFieldTicks l₂ secondSuffix))+
      (ws₂.length+2+1)
    R₁≤53*N+45 ∧ R₂≤96*N+70 := by
  intro ws₁ ws₂ R₁ R₂
  have P₁ : ws₁.length≤18*N+9 := by
    dsimp only [ws₁]
    rw [bootWireLength]
    have H := fixedFSumMapLe (Uword::List.ofFn l₁) List.length N (by
      intro x X
      rcases List.mem_cons.mp X with rfl|X
      · exact WU
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp X
        exact L₁ i)
    simp only [List.length_cons,List.length_ofFn] at H ⊢
    omega
  have Ls : secondSuffix.length=7 := by decide
  have P₂ : ws₂.length≤18*N+9 := by
    dsimp only [ws₂]
    rw [bootWireLength]
    have H := fixedFSumMapLe (l₂ 0::Qword::secondSuffix.map l₂) List.length N (by
      intro x X
      rcases List.mem_cons.mp X with rfl|X
      · exact L₂ 0
      · rcases List.mem_cons.mp X with rfl|X
        · exact WQ
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp X
          exact L₂ i)
    simp only [List.length_cons,List.length_map,Ls] at H ⊢
    omega
  have TL₁ : listedFieldTicks l₁ (List.finRange 8)≤24*N+24 := by
    unfold listedFieldTicks
    have H := fixedFSumMapLe (List.finRange 8) (fun i => 3*(l₁ i).length+3) (3*N+3)
      (fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left 3 (L₁ i)) 3)
    rw [List.length_finRange] at H
    omega
  have TL₂ : listedFieldTicks l₂ secondSuffix≤24*N+24 := by
    unfold listedFieldTicks
    have H := fixedFSumMapLe secondSuffix (fun i => 3*(l₂ i).length+3) (3*N+3)
      (fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left 3 (L₂ i)) 3)
    rw [Ls] at H
    omega
  have Pop : (3*m+4)*e≤7*N := by
    rw [show (3*m+4)*e=3*(m*e)+4*e by ring]
    omega
  have Scan : e*(2*m+3)≤5*N := by
    rw [show e*(2*m+3)=2*(m*e)+3*e by ring]
    omega
  have LF := L₂ 0
  dsimp only [R₁,R₂]
  unfold prepackedFieldTicks
  constructor <;> omega

open PrimeFieldFactorization.PublicFactorInputCodec

private theorem fixedFPaddedLength {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=(rawWidth p+2)*xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    change (packet (rawWord c ++ [false]) ++ paddedCoefficients cs).length=_
    rw [List.length_append,ih]
    simp only [packet,List.length_append,List.length_map,List.length_cons,List.length_nil,
      rawWord,canonicalBits_length]
    ring

end ColdFirstRelay.ColdSecondRelay

namespace ColdFirstRelay.ColdFinalRelay

open Turing Polynomial ColdSecondRelay
open PrimeFieldFactorization.PublicFactorOutputCodec
open PrimeFieldFactorization.PublicFactorInputCodec

theorem fixedFRawCells {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    rawCoefficients xs=packFixedBlocks (rawWidth p) (xs.map ZMod.val) := by
  change (xs.map (fun c : ZMod p => canonicalBits (rawWidth p) c.val)).flatten = _
  simp only [packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Normalize the five caps of one already witnessed mounted prefix.
   This is independent of whether that same prefix enters cold trim
   or the warm carry. It runs neither terminal controller. -/
theorem fixedFPaidPrefixClock {k p : Nat} [Fact p.Prime]
    (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p)) (t₀ r₁ t₁ r₂ t₂ : Nat) :
    let m := Nat.clog 2 p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let enc := fun (c : ZMod p) => canonicalBits m c.val
    let A := x*y
    let cs := denseCoeffs A n
    let hiA := (cs.drop (e+1)).reverse.map enc
    let rawA := packFixedBlocks m (cs.map ZMod.val)
    let U := ofDense ((cs.drop (e+1)).reverse)
    let P := U*B
    let pc := denseCoeffs P h
    let loP := (pc.take e).map enc
    let rawP := packFixedBlocks m (pc.map ZMod.val)
    let Q := ofDense ((pc.take e).reverse)
    let rawZ := packFixedBlocks m ((denseCoeffs (F*Q) n).map ZMod.val)
    let fld := fun x₀ y₀ d =>
      denseFieldPayload x₀ y₀ seed div (List.replicate w false) (List.replicate d true)
        (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let pay₀ := fld (pad x e) (pad y e) n
    let pay₁ := fld (pad U (e-1)) (pad B (e-1)) h
    let pay₂ := fld (pad F (e+1)) (pad Q (e-1)) n
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let l₂ : Fin 8 → List Bool :=
      ![pad F (e+1),seed,div,List.replicate w false,List.replicate n true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let ws₁ := bootWire (hiA.flatten::List.ofFn l₁)
    let ws₂ := bootWire (l₂ 0::loP.reverse.flatten::secondSuffix.map l₂)
    let R₁ := prepackedFieldTicks rawA+2+
      ((rawA.length+1+(3*m+4)*e+
        (2+listedFieldTicks l₁ (List.finRange 8))+(ws₁.length+2))+1)
    let R₂ := (((2*ws₁.length+4)+(prepackedFieldTicks rawP+1))+
      (e*(2*m+3)+2))+
      ((3*(l₂ 0).length+3)+(3*m+4)*e+(2+listedFieldTicks l₂ secondSuffix))+
      (ws₂.length+2+1)
    t₀≤threeProductCap k m a e e seed div pay₀ rawA → r₁≤R₁ →
    t₁≤threeProductCap k m a (e-1) (e-1) seed div pay₁ rawP → r₂≤R₂ →
    t₂≤threeProductCap k m a (e+1) (e-1) seed div pay₂ rawZ →
    let N := n*w
    let G := (toomPointCount k)^(Nat.clog k (2*N+1))
    6≤N ∧ N≤G ∧ t₀+r₁+t₁+r₂+t₂≤3*(residentDenseSourceCoefficientAt k*G)+149*N+115 := by
  intro m w n h seed div pad enc A cs hiA rawA U P pc loP rawP Q rawZ fld
    pay₀ pay₁ pay₂ l₁ l₂ ws₁ ws₂ R₁ R₂ Cap0 CapR1 Cap1 CapR2 Cap2 N G
  let xs := cs
  have XL : xs.length=n := by simp [xs,cs,denseCoeffs]
  let H := Nat.clog k (2*N+1)
  let C := residentDenseSourceCoefficientAt k
  have K : 2≤k := by omega
  have hp : 1<p := (Fact.out : Nat.Prime p).one_lt
  have Mp : 0<m := Nat.clog_pos (by decide) hp
  have W2 : 2≤w := by dsimp [w]; omega
  have W : 1≤m+a := by omega
  have N0 : e+e+1=n := by dsimp [n]; omega
  have N1 : e-1+(e-1)+1=h := by dsimp [h]; omega
  have N2 : e+1+(e-1)+1=n := by dsimp [n]; omega
  have HN : h≤n := by dsimp [h,n]; omega
  have WN : w≤N := by
    change w≤n*w
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1≤n by dsimp [n]; omega)
  have nN : n≤N := by
    change n≤n*w
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1≤w by omega)
  have MW : m≤w := by dsimp [w]; omega
  have AW : a≤w := by dsimp [w]; omega
  have MW1 : m+1≤w := by dsimp [w]; omega
  have N6 : 6≤N := Nat.mul_le_mul (by dsimp [n]; omega : 3≤n) W2
  have MC (l : Nat) (L : l≤n) : m*l≤N := by
    rw [Nat.mul_comm m]
    exact Nat.mul_le_mul L MW
  have SeedLen : seed.length=w := canonicalBits_length _ _
  have DivLen : div.length=m+1 := canonicalBits_length _ _
  have SF (l : Nat) (L : 0<l) : seed.length≤(2*(m+a))*l := by
    rw [SeedLen]
    exact (by dsimp [w]; omega : w≤2*(m+a)).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*(m+a)) (Nat.succ_le_of_lt L))
  have VF (l : Nat) (L : 0<l) : div.length≤l*(m+a) := by
    rw [DivLen]
    exact MW1.trans
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (m+a) (Nat.succ_le_of_lt L))
  have P₀ := fixedFProductCapBucket (N:=n) K W (D:=e) (E:=e) le_rfl N0.le x y seed div
    (SF _ (by omega)) (VF _ (by omega))
  have P₁ := fixedFProductCapBucket (N:=n) K W (D:=e-1) (E:=e-1) le_rfl (N1.le.trans HN)
    U B seed div (SF _ (by omega)) (VF _ (by omega))
  have P₂ := fixedFProductCapBucket (N:=n) K W (D:=e+1) (E:=e-1) (by omega) N2.le
    F Q seed div (SF _ (by omega)) (VF _ (by omega))
  dsimp only at P₀ P₁ P₂
  rw [N0] at P₀
  rw [N1] at P₁
  rw [N2] at P₂
  have T₀ : t₀≤C*G := Cap0.trans P₀
  have T₁ : t₁≤C*G := Cap1.trans P₁
  have T₂ : t₂≤C*G := Cap2.trans P₂
  let Uword := (((xs.drop (e+1)).reverse).map (fun c : ZMod p => canonicalBits m c.val)).flatten
  let Qword := ((((denseCoeffs P h).take e).map
    (fun c : ZMod p => canonicalBits m c.val)).reverse).flatten
  have OA : rawA.length≤N := by
    rw [show rawA.length=m*n by simp [rawA,packFixedBlocksLength,cs,denseCoeffs]]
    exact MC n le_rfl
  have OP : rawP.length≤N := by
    rw [show rawP.length=m*h by simp [rawP,packFixedBlocksLength,pc,denseCoeffs]]
    exact MC h HN
  have UW : Uword.length≤N := by
    have L : ((xs.drop (e+1)).reverse).length=e := by
      simp only [List.length_reverse,List.length_drop,XL,n]
      omega
    change (((xs.drop (e+1)).reverse.map _).flatten).length≤N
    rw [fixedFWordsLength,L]
    exact MC _ (by dsimp [n]; omega)
  have QW : Qword.length≤N := by
    have L : ((denseCoeffs P h).take e).reverse.length=e := by
      simp only [List.length_reverse,List.length_take,denseCoeffs,List.length_map,
        List.length_range,Nat.min_eq_left (show e≤h by dsimp [h]; omega)]
    dsimp only [Qword]
    rw [← List.map_reverse,fixedFWordsLength,L]
    exact MC _ (by dsimp [n]; omega)
  have SeedN : seed.length≤N := SeedLen.le.trans WN
  have DivN : div.length≤N := DivLen.le.trans (MW1.trans WN)
  have MN : m≤N := MW.trans WN
  have AN : a≤N := AW.trans WN
  have Wn : (List.replicate w false).length≤N := by simpa only [List.length_replicate] using WN
  have Mn : (List.replicate m false).length≤N := by simpa only [List.length_replicate] using MN
  have An : (List.replicate a false).length≤N := by simpa only [List.length_replicate] using AN
  have Hn : (List.replicate h true).length≤N :=
    by simpa only [List.length_replicate] using HN.trans nN
  have Nn : (List.replicate n true).length≤N := by simpa only [List.length_replicate] using nN
  have BP : (pad B (e-1)).length≤N := by
    change (residentDenseCoefficients m (e-1) B).flatten.length≤N
    rw [fixedFPadLength]
    exact MC _ (by dsimp [n]; omega)
  have FP : (pad F (e+1)).length≤N := by
    change (residentDenseCoefficients m (e+1) F).flatten.length≤N
    rw [fixedFPadLength]
    exact MC _ (by dsimp [n]; omega)
  have L₁ (i : Fin 8) : (l₁ i).length≤N := by
    fin_cases i
    · exact BP
    · exact SeedN
    · exact DivN
    · exact Wn
    · exact Hn
    · exact Mn
    · exact Mn
    · exact An
  have L₂ (i : Fin 8) : (l₂ i).length≤N := by
    fin_cases i
    · exact FP
    · exact SeedN
    · exact DivN
    · exact Wn
    · exact Nn
    · exact Mn
    · exact Mn
    · exact An
  obtain ⟨RB1,RB2⟩ := fixedFRelayCapLinear m e N rawA rawP Uword Qword l₁ l₂
    (by omega) (MC _ (by omega)) OA OP UW QW L₁ L₂
  have RT₁ : r₁≤53*N+45 := CapR1.trans RB1
  have RT₂ : r₂≤96*N+70 := CapR2.trans RB2
  have NG : N≤G := by
    have Bk : 2*N+1≤k^H := Nat.le_pow_clog Hk _
    have Bt : k≤toomPointCount k := by unfold toomPointCount; omega
    exact (by omega : N≤2*N+1).trans (Bk.trans (Nat.pow_le_pow_left Bt _))
  refine ⟨N6,NG,?_⟩
  change t₀+r₁+t₁+r₂+t₂≤3*(C*G)+149*N+115
  calc
    _ ≤ C*G+(53*N+45)+C*G+(96*N+70)+C*G :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add T₀ RT₁) T₁) RT₂) T₂
    _ = _ := by ring

/-- Only the measured approach to the subtract-ready cut. A trimmer
   and the warm raw carry both use these same frame/subtraction bounds. -/
private theorem fixedFReadyBill (m a n rA rZ i : Nat) (W2 : 2≤m+a)
    (RA : rA≤(2*m+4)*n+1) (RZ : rZ≤(2*m+4)*n+1)
    (Iraw : i≤(m+2)*n+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1))) :
    let N := n*(m+a)
    2*n≤N ∧ m*n≤N ∧ rA≤4*N+1 ∧ rZ≤4*N+1 ∧ i≤9*N+3 := by
  intro N
  have N2 : 2*n≤N := by
    change 2*n≤n*(m+a)
    rw [Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_left n W2
  have MN : m*n≤N := by
    change m*n≤n*(m+a)
    rw [Nat.mul_comm m n]
    exact Nat.mul_le_mul_left n (Nat.le_add_right _ _)
  have RF : (2*m+4)*n+1≤4*N+1 := by
    rw [show (2*m+4)*n+1=2*(m*n)+4*n+1 by ring]
    omega
  rw [show (m+2)*n+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) =
      4*(m*n)+10*n+3 by unfold PublicRemainderCancel.diffCost; ring] at Iraw
  exact ⟨N2,MN,RA.trans RF,RZ.trans RF,by omega⟩

/-- Normalize the paid return-to-probe, probe gate, and warm carry
from the actual prefix clock, with no charge for a cold trim. -/
theorem fixedFWarmReadyClock {k p : Nat} [Fact p.Prime]
    (e a : Nat) (he : 0<e) (ha : 0<a)
    (xs : List (ZMod p)) (prior rA rZ i j : Nat) :
    let m := rawWidth p
    let n := 2*e+1
    let N := n*(m+a)
    let G := (toomPointCount k)^(Nat.clog k (2*N+1))
    let C := residentDenseSourceCoefficientAt k
    xs.length=n → 6≤N → N≤G → prior≤3*(C*G)+149*N+115 →
    rA≤(2*m+4)*n+1 → rZ≤(2*m+4)*n+1 →
    i≤(paddedCoefficients xs).length+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) →
    j≤warmCarryClock₃ m e →
    let low := rawCoefficients (xs.take (e+1))
    let dt := (low.length+1+rA+1+rZ+1)+i+1
    (prior+dt)+1+j≤(3*C+191)*G := by
  intro m n N G C XL N6 NG PriorBound BA BZ BI JC low dt
  have Mp : 0<m := Nat.clog_pos (by decide) (Fact.out : Nat.Prime p).one_lt
  have W2 : 2≤m+a := by omega
  have E1N : e+1≤n := by dsimp [n]; omega
  have LowLen : low.length=m*(e+1) := by
    change (rawCoefficients (xs.take (e+1))).length=m*(e+1)
    rw [fixedFRawCells,packFixedBlocksLength,List.length_map,List.length_take,XL,
      Nat.min_eq_left E1N]
  have LowN : low.length≤N := LowLen.le.trans (by
    change m*(e+1)≤n*(m+a)
    rw [Nat.mul_comm m (e+1)]
    exact Nat.mul_le_mul E1N (Nat.le_add_right _ _))
  have Iraw : i≤(m+2)*n+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) := by
    simpa only [fixedFPaddedLength,XL] using BI
  obtain ⟨N2N,Mnn,FrameA,FrameZ,IBound⟩ :=
    fixedFReadyBill m a n rA rZ i W2
      BA BZ Iraw
  have ReadyTime : dt≤18*N+9 := by
    change (low.length+1+rA+1+rZ+1)+i+1≤18*N+9
    calc
      _ ≤ (N+1+(4*N+1)+1+(4*N+1)+1)+(9*N+3)+1 :=
        Nat.add_le_add_right (Nat.add_le_add
          (Nat.add_le_add_right (Nat.add_le_add
            (Nat.add_le_add_right (Nat.add_le_add
              (Nat.add_le_add_right LowN 1) FrameA) 1) FrameZ) 1) IBound) 1
      _ = _ := by ring
  have CarryForm : warmCarryClock₃ m e=m*n+5*(e+1) := by
    unfold warmCarryClock₃
    dsimp only [n]
    ring
  have CarryLinear : warmCarryClock₃ m e≤3*N := by
    rw [CarryForm]
    have H : 5*(e+1)≤4*n := by dsimp [n]; omega
    calc
      _ ≤ N+4*n := Nat.add_le_add Mnn H
      _ = N+2*(2*n) := by ring
      _ ≤ N+2*N := Nat.add_le_add_left (Nat.mul_le_mul_left 2 N2N) _
      _ = _ := by ring
  have CarryTime : j≤3*N := JC.trans CarryLinear
  have SuffixTime : dt+1+j≤21*N+10 := by omega
  calc
    _ ≤3*(C*G)+170*N+125 := by omega
    _ ≤3*(C*G)+191*N := by omega
    _ ≤3*(C*G)+191*G := Nat.add_le_add_left (Nat.mul_le_mul_left _ NG) _
    _ =(3*C+191)*G := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The same mounted fixed-F first halt, retaining a uniform source-step bound.
The arity and equipped board are fixed by the caller. The bound does not
charge acquisition of B or a separate binary-machine boot or export. -/
theorem mountedFixedFModProductClock {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat)
        (out : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
        (kept : List (ZMod p)),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j ≤ i+1+PublicRemainderDecision.tailCost (m+1) (((m+1)+1)*n) n ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+j+1
       let t := (t₀+r₁+t₁+r₂+t₂)+dt
       t≤(3*residentDenseSourceCoefficientAt k+210)*
         (toomPointCount k)^(Nat.clog k (2*(n*w)+1)) ∧
       (machine₃ hk Hk).runToHalt t (start₃ k hk,initialBank₃ k s)=some (t,out)) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr .tail)))) ∨
        (CanonicalDense kept ∧ ofDense kept≠0 ∧ out.1=.inr (.inr (.inr (.inr .done))))) ∧
      ofDense kept=(x*y) %ₘ F ∧
      (kept=[] ↔ (x*y) %ₘ F=0) ∧
      (∀ v, out.2 (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients kept⟩ v) ∧
      ∀ v, out.2 (oldAddress (divisorAddress k v))=s (divisorAddress k v) := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  obtain ⟨t₀,r₁,t₁,r₂,t₂,b,Cap0,CapR1,Cap1,CapR2,Cap2,Trace,_,RetA,RetF,RetP,RetW,_,FQ,
    _,DQ,High,Qread⟩ :=
    mountedFixedFThreeProducts hk Hk e a he ha x y F B DX DY DegreeF.le DB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  let xs := denseCoeffs (x*y) n
  let U := ofDense ((xs.drop (e+1)).reverse)
  let P := U*B
  let Q := ofDense (((denseCoeffs P h).take e).reverse)
  let ys := denseCoeffs (F*Q) n
  let low := rawCoefficients (xs.take (e+1))
  let high := (((xs.drop (e+1)).reverse.map
    (fun c : ZMod p => canonicalBits m c.val)).flatMap List.reverse).reverse
  let ruler := List.replicate m false
  let prior := t₀+r₁+t₁+r₂+t₂
  let b₃ := initialBank₃ k s
  let boot : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k) := (start₂ k hk,b₃)
  have OnStart (i : Fin (tapes k)) : b₃ (oldAddress i)=s i := by
    have H : (oldAddress i).val<tapes k := i.isLt
    simp only [b₃,initialBank₃,dite_eq_left H]
    rfl
  have StartView : residentTapeView (priorLanes₃ k) boot=(start₂ k hk,s) :=
    Prod.ext rfl (funext OnStart)
  obtain ⟨z,RunPrior,LivePrior,View,At,Fresh⟩ :=
    priorPrefix₃ hk Hk boot prior (by rw [StartView]; exact Trace.2)
  rw [StartView,Trace.1] at View At
  have Tag : z.1=afterC2 k hk := congrArg Prod.fst View
  rw [Tag] at RunPrior
  have Eq : xs.length=ys.length := by simp [xs,ys,denseCoeffs]
  have W : ruler.length=rawWidth p := by simp [ruler,m]
  have Split : rawCoefficients xs=low++high :=
    (fixedFRawCells xs).trans (fixedMonic_packed_listing (x*y) m n (e+1))
  have Aready (v : Bool) : z.2 (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left := by
    rw [inputA_address]
    exact (At _).trans (RetA v)
  have FQready (v : Bool) : z.2 (address₃ k 1 v)=prepackedWordTape [] (rawCoefficients ys) v := by
    rw [inputFQ_address,fixedFRawCells]
    exact (At _).trans (FQ v)
  have Wready (v : Bool) : z.2 (address₃ k 2 v)=prepackedWordTape [] ruler v := by
    rw [ruler_address]
    exact (At _).trans (RetW v)
  have Pready (v : Bool) : z.2 (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v := by
    rw [prime_address]
    exact (At _).trans (RetP v)
  have Blank (i : Fin 7) (I : i=4 ∨ i=5 ∨ i=6) (v : Bool) :
      z.2 (address₃ k i v)=Tape.mk₁ [] := by
    have H : tapes k≤(address₃ k i v).val := by
      rcases I with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    exact (Fresh _ H).trans (by
      simp only [boot,b₃,initialBank₃,dite_eq_right (not_lt_of_ge H)])
  obtain ⟨rA,rZ,i,j,out,kept,BA,BZ,BI,BJ,Return,Mode,Value,Packed,FinalF,_⟩ :=
    mountedColdRemainderReturn₃ hk Hk z.2 xs ys low high ruler Eq W Split Aready FQready Wready Pready
      (Blank 4 (Or.inl rfl)) (Blank 5 (Or.inr (Or.inl rfl))) (Blank 6 (Or.inr (Or.inr rfl)))
  let dt := (low.length+1+rA+1+rZ+1)+j+1
  have Exact := F7Fixture.append_first7 (machine₃ hk Hk)
    (start₃ k hk,b₃) (.inl (afterC2 k hk),z.2) out prior dt RunPrior LivePrior Return
  have R := (fixedMonic_return_of_dense e he x y F B U Q kept
    DX DY MonicF DegreeF High InverseB DQ Qread Value).2
  have Zero : kept=[] ↔ (x*y) %ₘ F=0 := by
    constructor
    · intro K
      rw [← R,K]
      ext t
      rfl
    · intro K
      rcases Mode with Z|⟨_,NZ,_⟩
      · exact Z.1
      · exact (NZ (R.trans K)).elim
  have XL : xs.length=n := by simp [xs,denseCoeffs]
  have YL : ys.length=n := by simp [ys,denseCoeffs]
  let N := n*w
  let H := Nat.clog k (2*N+1)
  let G := (toomPointCount k)^H
  let C := residentDenseSourceCoefficientAt k
  have K : 2≤k := by omega
  have hp : 1<p := (Fact.out : Nat.Prime p).one_lt
  have Mp : 0<m := Nat.clog_pos (by decide) hp
  have W2 : 2≤w := by dsimp [w]; omega
  have W : 1≤m+a := by omega
  have N0 : e+e+1=n := by dsimp [n]; omega
  have N1 : e-1+(e-1)+1=h := by dsimp [h]; omega
  have N2 : e+1+(e-1)+1=n := by dsimp [n]; omega
  have HN : h≤n := by dsimp [h,n]; omega
  have E1N : e+1≤n := by dsimp [n]; omega
  have WN : w≤N := by
    change w≤n*w
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1≤n by dsimp [n]; omega)
  have N2N : 2*n≤N := by
    change 2*n≤n*w
    rw [Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_left n W2
  have nN : n≤N := by omega
  have MW : m≤w := by dsimp [w]; omega
  have AW : a≤w := by dsimp [w]; omega
  have MW1 : m+1≤w := by dsimp [w]; omega
  have N6 : 6≤N := Nat.mul_le_mul (by dsimp [n]; omega : 3≤n) W2
  have MC (l : Nat) (L : l≤n) : m*l≤N := by
    rw [Nat.mul_comm m]
    exact Nat.mul_le_mul L MW
  have SeedLen : seed.length=w := canonicalBits_length _ _
  have DivLen : div.length=m+1 := canonicalBits_length _ _
  have SF (l : Nat) (L : 0<l) : seed.length≤(2*(m+a))*l := by
    rw [SeedLen]
    exact (by dsimp [w]; omega : w≤2*(m+a)).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*(m+a)) (Nat.succ_le_of_lt L))
  have VF (l : Nat) (L : 0<l) : div.length≤l*(m+a) := by
    rw [DivLen]
    exact MW1.trans
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (m+a) (Nat.succ_le_of_lt L))
  have P₀ := fixedFProductCapBucket (N:=n) K W (D:=e) (E:=e) le_rfl N0.le x y seed div
    (SF _ (by omega)) (VF _ (by omega))
  have P₁ := fixedFProductCapBucket (N:=n) K W (D:=e-1) (E:=e-1) le_rfl (N1.le.trans HN)
    U B seed div (SF _ (by omega)) (VF _ (by omega))
  have P₂ := fixedFProductCapBucket (N:=n) K W (D:=e+1) (E:=e-1) (by omega) N2.le
    F Q seed div (SF _ (by omega)) (VF _ (by omega))
  dsimp only at P₀ P₁ P₂
  rw [N0] at P₀
  rw [N1] at P₁
  rw [N2] at P₂
  have T₀ : t₀≤C*G := Cap0.trans P₀
  have T₁ : t₁≤C*G := Cap1.trans P₁
  have T₂ : t₂≤C*G := Cap2.trans P₂
  let rawA := packFixedBlocks m (xs.map ZMod.val)
  let rawP := packFixedBlocks m ((denseCoeffs P h).map ZMod.val)
  let Uword := (((xs.drop (e+1)).reverse).map (fun c : ZMod p => canonicalBits m c.val)).flatten
  let Qword := ((((denseCoeffs P h).take e).map
    (fun c : ZMod p => canonicalBits m c.val)).reverse).flatten
  let l₂ : Fin 8 → List Bool :=
    ![pad F (e+1),seed,div,List.replicate w false,List.replicate n true,
        List.replicate m false,List.replicate m false,List.replicate a false]
  have OA : rawA.length≤N := by
    rw [show rawA.length=m*n by simp [rawA,packFixedBlocksLength,XL]]
    exact MC n le_rfl
  have OP : rawP.length≤N := by
    rw [show rawP.length=m*h by simp [rawP,packFixedBlocksLength,denseCoeffs]]
    exact MC h HN
  have UW : Uword.length≤N := by
    have L : ((xs.drop (e+1)).reverse).length=e := by
      simp only [List.length_reverse,List.length_drop,XL,n]
      omega
    change (((xs.drop (e+1)).reverse.map _).flatten).length≤N
    rw [fixedFWordsLength,L]
    exact MC _ (by dsimp [n]; omega)
  have QW : Qword.length≤N := by
    have L : ((denseCoeffs P h).take e).reverse.length=e := by
      simp only [List.length_reverse,List.length_take,denseCoeffs,List.length_map,
        List.length_range,Nat.min_eq_left (show e≤h by dsimp [h]; omega)]
    dsimp only [Qword]
    rw [← List.map_reverse,fixedFWordsLength,L]
    exact MC _ (by dsimp [n]; omega)
  have SeedN : seed.length≤N := SeedLen.le.trans WN
  have DivN : div.length≤N := DivLen.le.trans (MW1.trans WN)
  have MN : m≤N := MW.trans WN
  have AN : a≤N := AW.trans WN
  have Wn : (List.replicate w false).length≤N := by simpa only [List.length_replicate] using WN
  have Mn : (List.replicate m false).length≤N := by simpa only [List.length_replicate] using MN
  have An : (List.replicate a false).length≤N := by simpa only [List.length_replicate] using AN
  have Hn : (List.replicate h true).length≤N :=
    by simpa only [List.length_replicate] using HN.trans nN
  have Nn : (List.replicate n true).length≤N := by simpa only [List.length_replicate] using nN
  have BP : (pad B (e-1)).length≤N := by
    change (residentDenseCoefficients m (e-1) B).flatten.length≤N
    rw [fixedFPadLength]
    exact MC _ (by dsimp [n]; omega)
  have FP : (pad F (e+1)).length≤N := by
    change (residentDenseCoefficients m (e+1) F).flatten.length≤N
    rw [fixedFPadLength]
    exact MC _ (by dsimp [n]; omega)
  have L₁ (i : Fin 8) : (l₁ i).length≤N := by
    fin_cases i
    · exact BP
    · exact SeedN
    · exact DivN
    · exact Wn
    · exact Hn
    · exact Mn
    · exact Mn
    · exact An
  have L₂ (i : Fin 8) : (l₂ i).length≤N := by
    fin_cases i
    · exact FP
    · exact SeedN
    · exact DivN
    · exact Wn
    · exact Nn
    · exact Mn
    · exact Mn
    · exact An
  obtain ⟨RB1,RB2⟩ := fixedFRelayCapLinear m e N rawA rawP Uword Qword l₁ l₂
    (by omega) (MC _ (by omega)) OA OP UW QW L₁ L₂
  have RT₁ : r₁≤53*N+45 := CapR1.trans RB1
  have RT₂ : r₂≤96*N+70 := CapR2.trans RB2
  have LowLen : low.length=m*(e+1) := by
    change (rawCoefficients (xs.take (e+1))).length=m*(e+1)
    rw [fixedFRawCells,packFixedBlocksLength,List.length_map,List.length_take,XL,
      Nat.min_eq_left E1N]
  have LowN : low.length≤N := LowLen.le.trans (MC _ E1N)
  have Mnn : m*n≤N := MC n le_rfl
  have RA : rA≤(2*m+4)*n+1 := by simpa only [XL] using BA
  have RZ : rZ≤(2*m+4)*n+1 := by simpa only [YL] using BZ
  have RFrame : (2*m+4)*n+1≤4*N+1 := by
    rw [show (2*m+4)*n+1=2*(m*n)+4*n+1 by ring]
    omega
  have Iraw : i≤(m+2)*n+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) := by
    simpa only [fixedFPaddedLength,XL,m,PublicNonmonicPowerIngress.mountedWidth] using BI
  rw [show (m+2)*n+3+n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) =
      4*(m*n)+10*n+3 by unfold PublicRemainderCancel.diffCost; ring] at Iraw
  have IBound : i≤9*N+3 := by omega
  have Jraw : j ≤ i+1+PublicRemainderDecision.tailCost (m+1) (((m+1)+1)*n) n := by
    simpa only [XL,m,PublicNonmonicPowerIngress.mountedWidth] using BJ
  rw [show PublicRemainderDecision.tailCost (m+1) (((m+1)+1)*n) n=
      4*(m*n)+10*n+m+4 by
    unfold PublicRemainderDecision.tailCost PublicHigherDerivativeTrim.zeroCost
    ring] at Jraw
  have JBound : j≤19*N+8 := by omega
  have Dt : dt≤28*N+14 := by
    have B₁ := RA.trans RFrame
    have B₂ := RZ.trans RFrame
    dsimp only [dt]
    omega
  have NG : N≤G := by
    have Bk : 2*N+1≤k^H := Nat.le_pow_clog Hk _
    have Bt : k≤toomPointCount k := by unfold toomPointCount; omega
    exact (by omega : N≤2*N+1).trans (Bk.trans (Nat.pow_le_pow_left Bt _))
  have Time : (t₀+r₁+t₁+r₂+t₂)+dt≤(3*C+210)*G := by
    have S : (t₀+r₁+t₁+r₂+t₂)+dt≤3*(C*G)+210*N := by omega
    exact S.trans (calc
      3*(C*G)+210*N≤3*(C*G)+210*G := Nat.add_le_add_left (Nat.mul_le_mul_left _ NG) _
      _=(3*C+210)*G := by ring)
  refine ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,kept,?_,?_,?_,?_,⟨Time,Exact⟩,Mode,R,Zero,Packed,?_⟩
  · simpa only [XL] using BA
  · simpa only [YL] using BZ
  · simpa only [XL,xs,m,PublicNonmonicPowerIngress.mountedWidth] using BI
  · simpa only [XL,m,PublicNonmonicPowerIngress.mountedWidth] using BJ
  · intro v
    exact (FinalF v).trans ((At _).trans (RetF v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete first halt of the mounted fixed-F source, starting
from the actual equipped lower bank and the one original final reserve.
The inverse congruence authenticates the result, not acquisition of B. -/
theorem mountedFixedFModProduct {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat)
        (out : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
        (kept : List (ZMod p)),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j ≤ i+1+PublicRemainderDecision.tailCost (m+1) (((m+1)+1)*n) n ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+j+1
       let t := (t₀+r₁+t₁+r₂+t₂)+dt
       (machine₃ hk Hk).runToHalt t (start₃ k hk,initialBank₃ k s)=some (t,out)) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr .tail)))) ∨
        (CanonicalDense kept ∧ ofDense kept≠0 ∧ out.1=.inr (.inr (.inr (.inr .done))))) ∧
      ofDense kept=(x*y) %ₘ F ∧
      (kept=[] ↔ (x*y) %ₘ F=0) ∧
      (∀ v, out.2 (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients kept⟩ v) ∧
      ∀ v, out.2 (oldAddress (divisorAddress k v))=s (divisorAddress k v) := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,kept,BA,BZ,BI,BJ,Timed,Mode,R,Zero,Packed,FinalF⟩ :=
    mountedFixedFModProductClock hk Hk e a he ha x y F B DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,kept,BA,BZ,BI,BJ,Timed.2,Mode,R,Zero,Packed,FinalF⟩

private theorem warmEntryMachine₃_finish {k : Nat} (hk : 0<k) (Hk : 1<k) {W : Type}
    (C : FixedBitMultitape W (tapes₃ k)) (entry done : W) (n fuel i : Nat)
    (s : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k))
    (b z : Fin (tapes₃ k) → Tape Bool)
    (End : (machine₃ hk Hk).run n s=(warmReadyTag₃,b))
    (Live : ∀ j<n, (machine₃ hk Hk).step ((machine₃ hk Hk).run j s)≠none)
    (Carry : C.runToHalt fuel (entry,b)=some (i,(done,z))) :
    let G := warmEntryMachine₃ hk Hk C entry
    G.runToHalt (n+1+i) ((.inl s.1 : Phase₃ k hk ⊕ W),s.2)=some (n+1+i,(.inr done,z)) := by
  intro G
  let I := fun x : FixedBitMultitape.Config W (tapes₃ k) =>
    ((.inr x.1 : Phase₃ k hk ⊕ W),x.2)
  let init : FixedBitMultitape.Config (Phase₃ k hk ⊕ W) (tapes₃ k) := (.inl s.1,s.2)
  obtain ⟨Entry,Before⟩ := warmEntryMachine₃_at_ready hk Hk C entry n s b End Live
  obtain ⟨Run,Stop,CarryLive⟩ := C.runToHalt_spec _ _ _ _ Carry
  have Step (u : FixedBitMultitape.Config W (tapes₃ k)) :
      G.step (I u)=(C.step u).map I := by
    simp only [G,I,warmEntryMachine₃,FixedBitMultitape.step,Option.map_map]
    rfl
  have CarryRun (r : Nat) (u : FixedBitMultitape.Config W (tapes₃ k)) :
      G.run r (I u)=I (C.run r u) := by
    induction r generalizing u with
    | zero => rfl
    | succ r ih =>
      have A : G.advance (I u)=I (C.advance u) := by
        unfold FixedBitMultitape.advance
        rw [Step]
        cases C.step u <;> rfl
      rw [FixedBitMultitape.run,FixedBitMultitape.run,A,ih]
  have End' : G.run (n+1+i) init=I (done,z) := by
    rw [FixedBitMultitape.run_add,Entry]
    exact (CarryRun i _).trans (congrArg I Run)
  have Stop' : G.step (I (done,z))=none := by rw [Step,Stop,Option.map_none]
  have Pre (j : Nat) (J : j<n+1+i) : G.step (G.run j init)≠none := by
    by_cases H : j<n+1
    · exact Before j H
    · have R : j-(n+1) < i := by omega
      have Eq : G.run j init=I (C.run (j-(n+1)) (entry,b)) := by
        calc
          _ = G.run (n+1+(j-(n+1))) init := congrArg (fun r => G.run r init) (by omega)
          _ = _ := by rw [FixedBitMultitape.run_add,Entry]; exact CarryRun _ (entry,b)
      rw [Eq,Step]
      exact fun E => CarryLive _ R (Option.map_eq_none_iff.mp E)
  obtain ⟨j,J,H⟩ := G.runToHalt_of_run init (n+1+i) (End'.symm ▸ Stop')
  have Eq : j=n+1+i := by
    by_contra Different
    obtain ⟨R,Halt,_⟩ := G.runToHalt_spec _ _ _ _ H
    exact Pre j (lt_of_le_of_ne J Different) (R.symm ▸ Halt)
  rw [End'] at H
  simpa only [Eq,init,I] using H

private theorem fixedF_warmPaddedExact₃ {p : Nat} [Fact p.Prime] (z : List (ZMod p))
    (R : Polynomial (ZMod p)) (e : Nat) (L : z.length=2*e+1)
    (V : PrimeFieldFactorization.PublicFactorOutputCodec.ofDense z=R) (D : R.natDegree<e+1) :
    z=denseCoeffs R (e+1)++List.replicate e 0 := by
  apply List.ext_getElem
  · simp only [L,denseCoeffs,List.length_append,List.length_map,List.length_range,List.length_replicate]
    omega
  · intro j J K
    have H := congrArg (fun f : Polynomial (ZMod p) => f.coeff j) V
    change z[j]?.getD 0=R.coeff j at H
    rw [List.getElem?_eq_getElem J,Option.getD_some] at H
    by_cases T : j<e+1
    · have P : j<(denseCoeffs R (e+1)).length := by simpa [denseCoeffs] using T
      rw [List.getElem_append_left P]
      simpa only [denseCoeffs,List.getElem_map,List.getElem_range] using H
    · have P : (denseCoeffs R (e+1)).length≤j := by simpa [denseCoeffs] using (Nat.le_of_not_gt T)
      rw [List.getElem_append_right P,List.getElem_replicate]
      exact H.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))


/-- Run the original mounted carry on a genuine padded subtraction.
    The represented residue determines the low words; the paid machine
    skips the occupied high zero records and leaves the actual FQ parked. -/
theorem mountedWarmCarry_paddedSubtracted₃ {p : Nat} [Fact p.Prime] (k e : Nat)
    (R : Polynomial (ZMod p)) (zs ys : List (ZMod p)) (b : Fin (tapes₃ k) → Tape Bool)
    (Len : zs.length=2*e+1) (Value : ofDense zs=R) (Degree : R.natDegree<e+1)
    (Packed : ∀ v, b (outputAddress₃ k v)=macPackedTape ⟨(paddedCoefficients zs).reverse,[]⟩ v)
    (FQrow : ∀ v, b (address₃ k 5 v)=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v)
    (Count : ∀ v, b (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape (List.replicate e true) [] v)
    (Blank : ∀ v, b (address₃ k 6 v)=Tape.mk₁ []) :
    let m := rawWidth p
    let rc := denseCoeffs R (e+1)
    ∃ (j : Nat) (out : Fin (tapes₃ k) → Tape Bool), j≤warmCarryClock₃ m e ∧
      (warmCarry₃ k).runToHalt (warmCarryClock₃ m e) (.probe,b)=some (j,(.ready,out)) ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      (∀ v, out (address₃ k 5 v)=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v) ∧
      ∀ a, (warmCarryLanes₃ k).select a=none → out a=b a := by
  intro m rc
  let ws := rc.map rawWord
  have ZS : zs=rc++List.replicate e 0 := fixedF_warmPaddedExact₃ zs R e Len Value Degree
  have ZeroWord : rawWord (0 : ZMod p)=List.replicate m false := by
    rw [rawWord,ZMod.val_zero]
    have N : ∀ l : Nat, canonicalBits l 0=List.replicate l false := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih =>
        change false :: canonicalBits l 0=List.replicate (l+1) false
        rw [ih,List.replicate_succ]
    exact N m
  have Words : paddedCoefficients zs=framedWords (ws++List.replicate e (List.replicate m false)) := by
    rw [ZS]
    simp only [paddedCoefficients,List.map_append,List.map_replicate,ZeroWord,ws]
  obtain ⟨j,out,Cap,Halt,OutA,OutCount,OutD,Park⟩ :=
    mountedWarmCarry₃ k m e b ws (by simp [ws,rc,denseCoeffs])
      (by
        intro a A
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp A
        exact canonicalBits_length _ _)
      (by intro v; rw [← Words]; exact Packed v)
      Count Blank
  have FQaway (v : Bool) : (warmCarryLanes₃ k).select (address₃ k 5 v)=none := by
    cases E : (warmCarryLanes₃ k).select (address₃ k 5 v) with
    | none => rfl
    | some a =>
      have H := (warmCarryLanes₃ k).exactSelect _ _ E
      rcases J : pairs 3 a with ⟨i,u⟩
      change warmCarryAddress₃ k (pairs 3 a).1 (pairs 3 a).2=address₃ k 5 v at H
      rw [J] at H
      have X := congrArg Fin.val H
      change (warmCarryAddress₃ k i u).val=(address₃ k 5 v).val at X
      have S : (address₃ k 5 v).val=3*engineSpan k+31+bitOffset v := by
        cases v <;> rfl
      rw [warmCarryAddressVal₃,S] at X
      fin_cases i <;> cases u <;> cases v <;> simp [bitOffset] at X
  refine ⟨j,out,Cap,Halt,?_,OutD,OutCount,?_,Park⟩
  · intro v
    simpa only [outputAddress₃,← Words,ZS] using OutA v
  · intro v
    exact (Park _ (FQaway v)).trans (FQrow v)

private theorem fixedFReturnKeepsOuter₃ (k : Nat) (j : Fin 23)
    (Away : ∀ i : Fin 3, ∀ v, j.val≠(![16,12,4] : Fin 3 → Nat) i+bitOffset v) :
    (returnLanes₃ k).select (oldAddress (oldAddress (outerAddress k j)))=none := by
  cases E : (returnLanes₃ k).select (oldAddress (oldAddress (outerAddress k j))) with
  | none => rfl
  | some a =>
    have H := (returnLanes₃ k).exactSelect _ _ E
    rcases J : returnNumber₃ a with ⟨i,v⟩
    change address₃ k (returnNumber₃ a).1 (returnNumber₃ a).2=_ at H
    rw [J] at H
    have X := congrArg Fin.val H
    have F (r : Fin 7) (S : r=4 ∨ r=5 ∨ r=6) : tapes k≤(address₃ k r v).val := by
      rcases S with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    have Old : (oldAddress (oldAddress (outerAddress k j)) : Fin (tapes₃ k)).val<tapes k :=
      (oldAddress (outerAddress k j)).isLt
    fin_cases i
    · have XX : (address₃ k 0 v).val=3*engineSpan k+(16+bitOffset v) := by
        cases v <;> rfl
      change (address₃ k 0 v).val=3*engineSpan k+j.val at X
      rw [XX] at X
      have N := Away 0 v
      change j.val≠16+bitOffset v at N
      exact (N (Nat.add_left_cancel X).symm).elim
    · change address₃ k 1 v=_ at H
      rw [inputFQ_address] at H
      exact (engineAddress_ne_outer k 2 (residentDenseOutputAddress k v) j
        (oldAddress_injective _ (oldAddress_injective _ H))).elim
    · have XX : (address₃ k 2 v).val=3*engineSpan k+(12+bitOffset v) := by
        cases v <;> rfl
      change (address₃ k 2 v).val=3*engineSpan k+j.val at X
      rw [XX] at X
      have N := Away 1 v
      change j.val≠12+bitOffset v at N
      exact (N (Nat.add_left_cancel X).symm).elim
    · have XX : (address₃ k 3 v).val=3*engineSpan k+(4+bitOffset v) := by
        cases v <;> rfl
      change (address₃ k 3 v).val=3*engineSpan k+j.val at X
      rw [XX] at X
      have N := Away 2 v
      change j.val≠4+bitOffset v at N
      exact (N (Nat.add_left_cancel X).symm).elim
    · exact (Nat.not_lt_of_ge (F 4 (Or.inl rfl)) (X.symm ▸ Old)).elim
    · exact (Nat.not_lt_of_ge (F 5 (Or.inr (Or.inl rfl))) (X.symm ▸ Old)).elim
    · exact (Nat.not_lt_of_ge (F 6 (Or.inr (Or.inr rfl))) (X.symm ▸ Old)).elim

private theorem fixedFReturnKeepsC0Input₃ (k : Nat) :
    (returnLanes₃ k).select (oldAddress (oldAddress (engineAddress k 0 1)))=none := by
  cases E : (returnLanes₃ k).select (oldAddress (oldAddress (engineAddress k 0 1))) with
  | none => rfl
  | some a =>
    have H := (returnLanes₃ k).exactSelect _ _ E
    rcases J : returnNumber₃ a with ⟨i,v⟩
    change address₃ k (returnNumber₃ a).1 (returnNumber₃ a).2=_ at H
    rw [J] at H
    have X := congrArg Fin.val H
    change (address₃ k i v).val=(engineAddress k 0 1).val at X
    have Small : (engineAddress k 0 1).val<engineSpan k := by
      have K : 1<engineSpan k := (1 : Fin (engineSpan k)).isLt
      change 0*engineSpan k+1<engineSpan k
      omega
    have T : engineSpan k≤tapes k := by
      change engineSpan k≤(3*engineSpan k+23)+6
      omega
    have Away : engineSpan k≤(address₃ k i v).val := by
      fin_cases i
      · cases v <;> change engineSpan k≤3*engineSpan k+_ <;> omega
      · change engineSpan k≤2*engineSpan k+(residentDenseOutputAddress k v).val
        omega
      · cases v <;> change engineSpan k≤3*engineSpan k+_ <;> omega
      · cases v <;> change engineSpan k≤3*engineSpan k+_ <;> omega
      · cases v <;> exact T.trans (Nat.le_add_right _ _)
      · cases v <;> exact T.trans (Nat.le_add_right _ _)
      · cases v <;> exact T.trans (Nat.le_add_right _ _)
    exact (Nat.not_lt_of_ge Away (X.symm ▸ Small)).elim

/-- Exact old heads for the next fixed-F round: eight loans, its long
    count, and the original stationary divisor. -/
structure WarmSerialOldFrame₃ (k : Nat) (b z : Fin (tapes₃ k) → Tape Bool) : Prop where
  loans : ∀ i v, z (oldAddress (oldAddress (loanAtIndex k i v)))=
    b (oldAddress (oldAddress (loanAtIndex k i v)))
  count : ∀ v, z (oldAddress (c2CountAddress k v))=b (oldAddress (c2CountAddress k v))
  divisor : ∀ v, z (oldAddress (divisorAddress k v))=b (oldAddress (divisorAddress k v))

private theorem fixedFReturnSerializerFrame₃ (k : Nat) {b z : Fin (tapes₃ k) → Tape Bool}
    (Width : ∀ v, z (address₃ k 2 v)=b (address₃ k 2 v))
    (Prime : ∀ v, z (address₃ k 3 v)=b (address₃ k 3 v))
    (Keep : ∀ j, (returnLanes₃ k).select j=none → z j=b j) :
    WarmSerialOldFrame₃ k b z := by
  refine ⟨?_,?_,?_⟩
  · intro i v
    by_cases I₂ : i=2
    · subst i
      change z (oldAddress (oldAddress (loanAddress k .primeDivisor v)))=
        b (oldAddress (oldAddress (loanAddress k .primeDivisor v)))
      rw [← prime_address]
      exact Prime v
    by_cases I₆ : i=6
    · subst i
      change z (oldAddress (oldAddress (loanAddress k .coefficientWidth v)))=
        b (oldAddress (oldAddress (loanAddress k .coefficientWidth v)))
      rw [← ruler_address]
      exact Width v
    refine Keep _ (fixedFReturnKeepsOuter₃ k _ ?_)
    intro q u
    have A₂ : i.val≠2 := fun E => I₂ (Fin.ext E)
    have A₆ : i.val≠6 := fun E => I₆ (Fin.ext E)
    change 2*i.val+bitOffset v≠(![16,12,4] : Fin 3 → Nat) q+bitOffset u
    fin_cases q <;> cases v <;> cases u <;> simp [bitOffset] <;> omega
  · intro v
    exact Keep _ (returnKeepsSecondLoans₃ k _ (by cases v <;> exact Nat.le_add_right _ _))
  · intro v
    exact Keep _ (returnKeepsSecondLoans₃ k _ (by cases v <;> exact Nat.le_add_right _ _))

/-- Both genuine packed subtraction and the original stationary entry
    run on the reached C2 answer. Stop at the carry's probe, before
    changing either its occupied e-count or its blank raw output. -/
theorem mountedWarmEntryAfterC2_probe₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e : Nat) (b : Fin (tapes₃ k) → Tape Bool)
    (xs ys : List (ZMod p)) (low high ruler : List Bool) (Eq : xs.length=ys.length)
    (W : ruler.length=rawWidth p) (Split : rawCoefficients xs=low++high)
    (A : ∀ v, b (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left)
    (FQ : ∀ v, b (address₃ k 1 v)=prepackedWordTape [] (rawCoefficients ys) v)
    (Width : ∀ v, b (address₃ k 2 v)=prepackedWordTape [] ruler v)
    (OnP : ∀ v, b (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (BlankA : ∀ v, b (address₃ k 4 v)=Tape.mk₁ [])
    (BlankFQ : ∀ v, b (address₃ k 5 v)=Tape.mk₁ [])
    (BlankS : ∀ v, b (address₃ k 6 v)=Tape.mk₁ [])
    (Count : ∀ v, b (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape (List.replicate e true) [] v) :
    let M := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let m := rawWidth p
    let zs := xs.zipWith (· - ·) ys
    ∃ (rA rZ i : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      rA≤(2*m+4)*xs.length+1 ∧ rZ≤(2*m+4)*ys.length+1 ∧
      i≤(paddedCoefficients xs).length+3+
        xs.length*(1+(PublicRemainderCancel.diffCost (PublicNonmonicPowerIngress.mountedWidth p)+1)) ∧
      (let dt := (low.length+1+rA+1+rZ+1)+i+1
       M.run (dt+1) (.inl (.inl (afterC2 k hk)),b)=(.inr .probe,out) ∧
       ∀ j < dt+1, M.step (M.run j (.inl (.inl (afterC2 k hk)),b))≠none) ∧
      ofDense zs=ofDense xs-ofDense ys ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨(paddedCoefficients zs).reverse,[]⟩ v) ∧
      (∀ v, out (address₃ k 5 v)=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ v, out (address₃ k 6 v)=Tape.mk₁ []) ∧
      out (oldAddress (oldAddress (engineAddress k 0 1)))=
        b (oldAddress (oldAddress (engineAddress k 0 1))) ∧
      WarmSerialOldFrame₃ k b out := by
  intro M m zs
  obtain ⟨rA,rZ,i,out,BA,BZ,BI,Ready,Value,Packed,WidthBack,PrimeBack,FQrow,Scratch,Keep⟩ :=
    mountedColdRemainderReady₃ hk Hk b xs ys low high ruler Eq W Split A FQ Width OnP BlankA BlankFQ BlankS
  let dt := (low.length+1+rA+1+rZ+1)+i+1
  have Gate := warmEntryMachine₃_at_ready hk Hk (warmCarry₃ k) .probe dt
    (.inl (afterC2 k hk),b) out Ready.1 Ready.2
  refine ⟨rA,rZ,i,out,BA,BZ,BI,Gate,Value,Packed,FQrow,?_,
    (fun v => (Scratch v).trans (BlankS v)),Keep _ (fixedFReturnKeepsC0Input₃ k),
    fixedFReturnSerializerFrame₃ k WidthBack PrimeBack Keep⟩
  intro v
  refine (Keep _ ?_).trans (Count v)
  apply fixedFReturnKeepsOuter₃
  intro i u
  fin_cases i <;> cases v <;> cases u <;> decide

private theorem fixedFWarmKeepsOld₃ (k : Nat) (j : Fin (tapes k))
    (Away : ∀ v, j.val≠3*engineSpan k+20+bitOffset v) :
    (warmCarryLanes₃ k).select (oldAddress j)=none := by
  cases E : (warmCarryLanes₃ k).select (oldAddress j) with
  | none => rfl
  | some a =>
    have H := (warmCarryLanes₃ k).exactSelect _ _ E
    rcases J : pairs 3 a with ⟨i,v⟩
    change warmCarryAddress₃ k (pairs 3 a).1 (pairs 3 a).2=_ at H
    rw [J] at H
    have X := congrArg Fin.val H
    change (warmCarryAddress₃ k i v).val=j.val at X
    rw [warmCarryAddressVal₃] at X
    have B := j.isLt
    change j.val<(3*engineSpan k+23)+6 at B
    fin_cases i
    · change 3*engineSpan k+29+bitOffset v=j.val at X
      omega
    · exact (Away v X.symm).elim
    · change 3*engineSpan k+33+bitOffset v=j.val at X
      omega


/-- The actual carry leaves the old loans, long count and original
    fixed divisor on their existing heads. -/
theorem warmCarrySerializerFrame₃ (k : Nat) {b z : Fin (tapes₃ k) → Tape Bool}
    (Keep : ∀ j, (warmCarryLanes₃ k).select j=none → z j=b j) :
    WarmSerialOldFrame₃ k b z := by
  refine ⟨?_,?_,?_⟩
  · intro i v
    refine Keep _ (fixedFWarmKeepsOld₃ k _ ?_)
    intro l H
    have T := i.isLt
    change 3*engineSpan k+(2*i.val+bitOffset v)=3*engineSpan k+20+bitOffset l at H
    cases v <;> cases l <;> simp [bitOffset] at H <;> omega
  · intro v
    refine Keep _ (fixedFWarmKeepsOld₃ k _ ?_)
    intro l H
    cases v <;> cases l <;> simp [c2CountAddress,tailAddress,tapeCount,bitOffset] at H
  · intro v
    refine Keep _ (fixedFWarmKeepsOld₃ k _ ?_)
    intro l H
    cases v <;> cases l <;> simp [divisorAddress,tailAddress,tapeCount,bitOffset] at H

/-- The warm carry leaves the spent physical C0 wire on its old head. -/
theorem warmCarryKeepsC0Input₃ (k : Nat) :
    (warmCarryLanes₃ k).select (oldAddress (oldAddress (engineAddress k 0 1)))=none := by
  apply fixedFWarmKeepsOld₃
  intro v E
  change 0*engineSpan k+1=3*engineSpan k+20+bitOffset v at E
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The same warm first halt, retaining the actual packed FQ fence as well. -/
theorem mountedFixedFModProductCarryClockWithC0InputFQ₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let rc := denseCoeffs ((x*y) %ₘ F) (e+1)
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j≤warmCarryClock₃ m e ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+i+1
       let t := ((t₀+r₁+t₁+r₂+t₂)+dt)+1+j
       t≤(3*residentDenseSourceCoefficientAt k+191)*
         (toomPointCount k)^(Nat.clog k (2*(n*w)+1)) ∧
       (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt t
         (.inl (start₃ k hk),initialBank₃ k s)=some (t,(.inr .ready,out))) ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      originalLoanHeads k l₁ (fun f => out (oldAddress (oldAddress f))) ∧
      (∀ v, out (oldAddress (divisorAddress k v))=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (c2CountAddress k v))=prepackedWordTape [] (List.replicate n true) v) ∧
      out (oldAddress (oldAddress (engineAddress k 0 1)))=
        Tape.mk₂ (bootWire (List.ofFn pay₀)).reverse [] ∧
      3*denseFieldSize pay₀+36≤t₀ ∧
      (let xs := denseCoeffs (x*y) n
       let U := ofDense ((xs.drop (e+1)).reverse)
       let Q := ofDense (((denseCoeffs (U*B) h).take e).reverse)
       ∀ v, out (address₃ k 5 v)=
         macPackedTape ⟨(paddedCoefficients (denseCoeffs (F*Q) n)).reverse,[]⟩ v) := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail rc
  obtain ⟨t₀,r₁,t₁,r₂,t₂,b,Cap0,CapR1,Cap1,CapR2,Cap2,Trace,_,RetA,RetF,RetP,RetW,_,FQ,
    _,DQ,High,Qread,RetCount,RetLoans,RetC2Count,RetInput,PaidLoad⟩ :=
    mountedFixedFThreeProducts_withC0Input hk Hk e a he ha x y F B DX DY DegreeF.le DB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  let xs := denseCoeffs (x*y) n
  let U := ofDense ((xs.drop (e+1)).reverse)
  let P := U*B
  let Q := ofDense (((denseCoeffs P h).take e).reverse)
  let ys := denseCoeffs (F*Q) n
  let low := rawCoefficients (xs.take (e+1))
  let high := (((xs.drop (e+1)).reverse.map
    (fun c : ZMod p => canonicalBits m c.val)).flatMap List.reverse).reverse
  let ruler := List.replicate m false
  let prior := t₀+r₁+t₁+r₂+t₂
  let b₃ := initialBank₃ k s
  let boot : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k) := (start₂ k hk,b₃)
  have OnStart (i : Fin (tapes k)) : b₃ (oldAddress i)=s i := by
    have H : (oldAddress i).val<tapes k := i.isLt
    simp only [b₃,initialBank₃,dite_eq_left H]
    rfl
  have StartView : residentTapeView (priorLanes₃ k) boot=(start₂ k hk,s) :=
    Prod.ext rfl (funext OnStart)
  obtain ⟨z,RunPrior,LivePrior,View,At,Fresh⟩ :=
    priorPrefix₃ hk Hk boot prior (by rw [StartView]; exact Trace.2)
  rw [StartView,Trace.1] at View At
  have Tag : z.1=afterC2 k hk := congrArg Prod.fst View
  rw [Tag] at RunPrior
  have Eq : xs.length=ys.length := by simp [xs,ys,denseCoeffs]
  have W : ruler.length=rawWidth p := by simp [ruler,m]
  have Split : rawCoefficients xs=low++high :=
    (fixedFRawCells xs).trans (fixedMonic_packed_listing (x*y) m n (e+1))
  have Aready (v : Bool) : z.2 (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left := by
    rw [inputA_address]
    exact (At _).trans (RetA v)
  have FQready (v : Bool) : z.2 (address₃ k 1 v)=prepackedWordTape [] (rawCoefficients ys) v := by
    rw [inputFQ_address,fixedFRawCells]
    exact (At _).trans (FQ v)
  have Wready (v : Bool) : z.2 (address₃ k 2 v)=prepackedWordTape [] ruler v := by
    rw [ruler_address]
    exact (At _).trans (RetW v)
  have Pready (v : Bool) : z.2 (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v := by
    rw [prime_address]
    exact (At _).trans (RetP v)
  have Blank (i : Fin 7) (I : i=4 ∨ i=5 ∨ i=6) (v : Bool) :
      z.2 (address₃ k i v)=Tape.mk₁ [] := by
    have H : tapes k≤(address₃ k i v).val := by
      rcases I with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    exact (Fresh _ H).trans (by
      simp only [boot,b₃,initialBank₃,dite_eq_right (not_lt_of_ge H)])
  obtain ⟨rA,rZ,i,u,BA,BZ,BI,Ready,Value,Packed,WidthBack,PrimeBack,FQrow,Scratch,Keep⟩ :=
    mountedColdRemainderReady₃ hk Hk z.2 xs ys low high ruler Eq W Split Aready FQready Wready Pready
      (Blank 4 (Or.inl rfl)) (Blank 5 (Or.inr (Or.inl rfl))) (Blank 6 (Or.inr (Or.inr rfl)))
  let R := (x*y) %ₘ F
  let zs := xs.zipWith (· - ·) ys
  let dt := (low.length+1+rA+1+rZ+1)+i+1
  have XL : xs.length=n := by simp [xs,denseCoeffs]
  have YL : ys.length=n := by simp [ys,denseCoeffs]
  have ZL : zs.length=2*e+1 := by simp only [zs,List.length_zipWith,XL,YL,min_self,n]
  have Rvalue := (fixedMonic_return_of_dense e he x y F B U Q zs
    DX DY MonicF DegreeF High InverseB DQ Qread Value).2
  have Fne : F≠1 := by
    intro N
    rw [N,Polynomial.natDegree_one] at DegreeF
    omega
  have Degree : R.natDegree<e+1 := by
    rw [← DegreeF]
    exact Polynomial.natDegree_modByMonic_lt (x*y) MonicF Fne
  have CountAt (v : Bool) : u (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape (List.replicate e true) [] v := by
    refine (Keep _ ?_).trans ((At _).trans (RetCount v))
    apply fixedFReturnKeepsOuter₃
    intro i u
    fin_cases i <;> cases v <;> cases u <;> decide
  obtain ⟨j,out,JC,Carry,OutA,OutD,OutCount,FQout,Park⟩ :=
    mountedWarmCarry_paddedSubtracted₃ k e R zs ys u ZL Rvalue Degree Packed FQrow CountAt
      (fun v => (Scratch v).trans (Blank 6 (Or.inr (Or.inr rfl)) v))
  have Join := mountedPrefix_join (machine₃ hk Hk) ⟨RunPrior,LivePrior⟩ Ready
  have Final := warmEntryMachine₃_finish hk Hk (warmCarry₃ k) .probe .ready (prior+dt)
    (warmCarryClock₃ m e) j (start₃ k hk,b₃) u out Join.1 Join.2 Carry
  have SameLoanAddress (i : Fin 8) (v : Bool) : last (fixedPorts k) i v=loanAtIndex k i v := by
    cases v <;> rfl
  have KeepLoan (i : Fin 8) (v : Bool) : u (oldAddress (oldAddress (loanAtIndex k i v)))=
      prepackedWordTape [] (l₁ i) v := by
    have H := RetLoans i v
    change b (oldAddress (last (fixedPorts k) i v))=_ at H
    rw [SameLoanAddress] at H
    have K : u (oldAddress (oldAddress (loanAtIndex k i v)))=
        z.2 (oldAddress (oldAddress (loanAtIndex k i v))) := by
      by_cases I₂ : i=2
      · subst i
        change u (oldAddress (oldAddress (loanAddress k .primeDivisor v)))=
          z.2 (oldAddress (oldAddress (loanAddress k .primeDivisor v)))
        rw [← prime_address]
        exact PrimeBack v
      by_cases I₆ : i=6
      · subst i
        change u (oldAddress (oldAddress (loanAddress k .coefficientWidth v)))=
          z.2 (oldAddress (oldAddress (loanAddress k .coefficientWidth v)))
        rw [← ruler_address]
        exact WidthBack v
      refine Keep _ (fixedFReturnKeepsOuter₃ k _ ?_)
      intro q w
      have A₂ : i.val≠2 := fun E => I₂ (Fin.ext E)
      have A₆ : i.val≠6 := fun E => I₆ (Fin.ext E)
      change 2*i.val+bitOffset v≠(![16,12,4] : Fin 3 → Nat) q+bitOffset w
      fin_cases q <;> cases v <;> cases w <;> simp [bitOffset] <;> omega
    exact K.trans ((At _).trans H)
  let N := n*w
  let G := (toomPointCount k)^(Nat.clog k (2*N+1))
  let C := residentDenseSourceCoefficientAt k
  obtain ⟨N6,NG,PriorBound⟩ :
      6≤N ∧ N≤G ∧ t₀+r₁+t₁+r₂+t₂≤3*(C*G)+149*N+115 :=
    fixedFPaidPrefixClock Hk e a he ha x y F B t₀ r₁ t₁ r₂ t₂ Cap0 CapR1 Cap1 CapR2 Cap2
  have Time : (prior+dt)+1+j≤(3*C+191)*G :=
    fixedFWarmReadyClock (k:=k) e a he ha xs prior rA rZ i j XL N6 NG PriorBound
      (by simpa only [XL] using BA) (by simpa only [YL] using BZ)
      (by simpa only [XL,n,PublicNonmonicPowerIngress.mountedWidth] using BI) JC
  refine ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,?_,?_,?_,JC,⟨Time,Final⟩,?_,OutD,OutCount,?_,?_,?_,?_,PaidLoad,FQout⟩
  · simpa only [XL] using BA
  · simpa only [YL] using BZ
  · simpa only [XL,xs,m,PublicNonmonicPowerIngress.mountedWidth] using BI
  · exact OutA
  · intro i v
    change out (oldAddress (oldAddress (last (fixedPorts k) i v)))=_
    rw [SameLoanAddress]
    refine (Park _ (fixedFWarmKeepsOld₃ k _ ?_)).trans (KeepLoan i v)
    intro l H
    have T := i.isLt
    change 3*engineSpan k+(2*i.val+bitOffset v)=3*engineSpan k+20+bitOffset l at H
    cases v <;> cases l <;> simp [bitOffset] at H <;> omega
  · intro v
    have Away : (warmCarryLanes₃ k).select (oldAddress (divisorAddress k v))=none := by
      apply fixedFWarmKeepsOld₃
      intro l H
      cases v <;> cases l <;> simp [divisorAddress,tailAddress,tapeCount,bitOffset] at H
    exact (Park _ Away).trans ((Keep _ (returnKeepsSecondLoans₃ k _ (by
      cases v <;> exact Nat.le_add_right _ _))).trans ((At _).trans (RetF v)))
  · intro v
    have Away : (warmCarryLanes₃ k).select (oldAddress (c2CountAddress k v))=none := by
      apply fixedFWarmKeepsOld₃
      intro l H
      cases v <;> cases l <;> simp [c2CountAddress,tailAddress,tapeCount,bitOffset] at H
    exact (Park _ Away).trans ((Keep _ (returnKeepsSecondLoans₃ k _ (by
      cases v <;> exact Nat.le_add_right _ _))).trans ((At _).trans (RetC2Count v)))
  · exact (Park _ (warmCarryKeepsC0Input₃ k)).trans ((Keep _ (fixedFReturnKeepsC0Input₃ k)).trans
      ((At _).trans RetInput))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete warm return on the original equipped product bank. No cold trim,
   work reset, or next modular product is run. The same warm first halt
   retains both the spent C0 receipt and its uniform source clock. -/
theorem mountedFixedFModProductCarryClockWithC0Input₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let rc := denseCoeffs ((x*y) %ₘ F) (e+1)
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j≤warmCarryClock₃ m e ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+i+1
       let t := ((t₀+r₁+t₁+r₂+t₂)+dt)+1+j
       t≤(3*residentDenseSourceCoefficientAt k+191)*
         (toomPointCount k)^(Nat.clog k (2*(n*w)+1)) ∧
       (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt t
         (.inl (start₃ k hk),initialBank₃ k s)=some (t,(.inr .ready,out))) ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      originalLoanHeads k l₁ (fun f => out (oldAddress (oldAddress f))) ∧
      (∀ v, out (oldAddress (divisorAddress k v))=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (c2CountAddress k v))=prepackedWordTape [] (List.replicate n true) v) ∧
      out (oldAddress (oldAddress (engineAddress k 0 1)))=
        Tape.mk₂ (bootWire (List.ofFn pay₀)).reverse [] ∧
      3*denseFieldSize pay₀+36≤t₀ := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail rc
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Timed,OldA,Carry,
    CountOut,LoanOut,FOut,TailOut,Spent,PaidLoad,_⟩ :=
    mountedFixedFModProductCarryClockWithC0InputFQ₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Timed,OldA,Carry,
    CountOut,LoanOut,FOut,TailOut,Spent,PaidLoad⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete warm return on the original equipped product bank. No cold trim,
   work reset, or next modular product is run. -/
theorem mountedFixedFModProductCarry_withC0Input₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let rc := denseCoeffs ((x*y) %ₘ F) (e+1)
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j≤warmCarryClock₃ m e ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+i+1
       let t := ((t₀+r₁+t₁+r₂+t₂)+dt)+1+j
       (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt t
         (.inl (start₃ k hk),initialBank₃ k s)=some (t,(.inr .ready,out))) ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      originalLoanHeads k l₁ (fun f => out (oldAddress (oldAddress f))) ∧
      (∀ v, out (oldAddress (divisorAddress k v))=s (divisorAddress k v)) ∧
      (∀ v, out (oldAddress (c2CountAddress k v))=prepackedWordTape [] (List.replicate n true) v) ∧
      out (oldAddress (oldAddress (engineAddress k 0 1)))=
        Tape.mk₂ (bootWire (List.ofFn pay₀)).reverse [] ∧
      3*denseFieldSize pay₀+36≤t₀ := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail rc
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Timed,OldA,Carry,
    CountOut,LoanOut,FOut,TailOut,Spent,PaidLoad⟩ :=
    mountedFixedFModProductCarryClockWithC0Input₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Timed.2,OldA,Carry,
    CountOut,LoanOut,FOut,TailOut,Spent,PaidLoad⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete warm return on the original equipped product bank. No cold trim,
   work reset, or next modular product is run. -/
theorem mountedFixedFModProductCarry₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let rc := denseCoeffs ((x*y) %ₘ F) (e+1)
    ∃ (t₀ r₁ t₁ r₂ t₂ rA rZ i j : Nat) (out : Fin (tapes₃ k) → Tape Bool),
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients (denseCoeffs (x*y) n)).length+3+
        n*(1+(PublicRemainderCancel.diffCost (m+1)+1)) ∧
      j≤warmCarryClock₃ m e ∧
      (let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
       let dt := (low.length+1+rA+1+rZ+1)+i+1
       let t := ((t₀+r₁+t₁+r₂+t₂)+dt)+1+j
       (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt t
         (.inl (start₃ k hk),initialBank₃ k s)=some (t,(.inr .ready,out))) ∧
      (∀ v, out (outputAddress₃ k v)=macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v)=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, out (oldAddress (oldAddress (highMarksAddress k v)))=
        prepackedWordTape [] (List.replicate e true) v) ∧
      originalLoanHeads k l₁ (fun f => out (oldAddress (oldAddress f))) ∧
      (∀ v, out (oldAddress (divisorAddress k v))=s (divisorAddress k v)) ∧
      ∀ v, out (oldAddress (c2CountAddress k v))=prepackedWordTape [] (List.replicate n true) v := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail rc
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Run,OldA,Carry,CountOut,LoanOut,FOut,TailOut,_,_⟩ :=
    mountedFixedFModProductCarry_withC0Input₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark Count Ftail CountTail QTail
  exact ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,out,BA,BZ,BI,BJ,Run,OldA,Carry,CountOut,LoanOut,FOut,TailOut⟩

/-- Transport a live second-level interval on the existing final
    bank before the warm return selector. No actual halt is replayed. -/
theorem warmEntrySecond_livePrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (bank : Fin (tapes₃ k) → Tape Bool) (q : Phase₂ k hk) (ticks : Nat)
    (out : FixedBitMultitape.Config (Phase₂ k hk) (tapes k))
    (Live : scanLive hk Hk ticks (q,fun j => bank (oldAddress j)) out) :
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let tag : Phase₂ k hk → Phase₃ k hk ⊕ WarmCarry₃ := fun r => .inl (.inl r)
    ∃ z : Fin (tapes₃ k) → Tape Bool,
      A.run ticks (tag q,bank)=(tag out.1,z) ∧
      (∀ j < ticks, A.step (A.run j (tag q,bank))≠none) ∧
      (∀ j : Fin (tapes k), z (oldAddress j)=out.2 j) ∧
      ∀ j : Fin (tapes₃ k), tapes k ≤ j.val → z j=bank j := by
  intro A tag
  let L := priorLanes₃ k
  let M := machine₂ hk Hk
  let E := residentTapeMachine L M
  let src : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k) := (q,bank)
  let emb (s : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)) :
      FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (tag s.1,s.2)
  have V (j : Nat) : residentTapeView L (E.run j src)=
      M.run j (q,fun i => bank (oldAddress i)) :=
    (residentTapeRun L M src j).1
  have Idle (u : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)) :
      E.step u=none ↔ M.step (residentTapeView L u)=none := by
    simp only [E,FixedBitMultitape.step,residentTapeMachine,residentTapeView]
    cases M.transition u.1 (fun j => (u.2 (L.address j)).head) <;> simp
  have Local (j : Nat) (J : j < ticks) : E.step (E.run j src)≠none := by
    intro H
    have N := (Idle _).mp H
    rw [V j] at N
    exact Live.2 j J N
  have Step {s t : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k)}
      (Hit : E.step s=some t) : A.step (emb s)=some (emb t) := by
    let wrap (x : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k)) :
        FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
      (.inl x.1,x.2)
    have S : A.step (emb s)=((machine₃ hk Hk).step (.inl s.1,s.2)).map wrap := by
      simp only [FixedBitMultitape.step,A,emb,tag,warmEntryMachine₃,warmIsReady₃,
        Bool.false_eq_true,ite_false,Option.map_map]
      rfl
    have Hit₃ := priorResidentStep₃ hk Hk (s:=s) (t:=t) Hit
    rw [S,Hit₃]
    rfl
  have Prefix (j : Nat) (J : j ≤ ticks) : A.run j (emb src)=emb (E.run j src) :=
    live_prefix E A emb (fun X => Step X) j src (fun i I => Local i (I.trans_le J))
  let reached := E.run ticks src
  have Read : residentTapeView L reached=out := (V ticks).trans Live.1
  refine ⟨reached.2,(Prefix ticks le_rfl).trans ?_,?_,?_,?_⟩
  · exact congrArg (fun r : Phase₂ k hk => (tag r,reached.2)) (congrArg Prod.fst Read)
  · intro j J
    change A.step (A.run j (emb src))≠none
    rw [Prefix j J.le]
    cases Hit : E.step (E.run j src) with
    | none => exact (Local j J Hit).elim
    | some t =>
      rw [Step Hit]
      exact Option.some_ne_none _
  · intro j
    exact congrFun (congrArg Prod.snd Read) j
  · intro j H
    apply (residentTapeRun L M src ticks).2
    cases S : L.select j with
    | none => rfl
    | some i =>
      have I := i.isLt
      have K := congrArg Fin.val (L.exactSelect j i S)
      change i.val=j.val at K
      omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Earlier live rows on the actual nested board, before either outer
    dispatch. This includes the literal C0-to-C1 relay, unlike the
    engine-0-only source view. -/
theorem warmEntryPrior_livePrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (bank : Fin (tapes₃ k) → Tape Bool) (p : Phase k hk) (ticks : Nat)
    (out : FixedBitMultitape.Config (Phase k hk) (tapeCount k)) :
    let src : FixedBitMultitape.Config (Phase k hk) (tapeCount k) :=
      (p,fun j => bank (oldAddress (oldAddress j)))
    let M := machine hk Hk
    M.run ticks src=out →
    (∀ i < ticks, M.step (M.run i src)≠none) →
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let tag : Phase k hk → Phase₃ k hk ⊕ WarmCarry₃ := fun q => .inl (.inl (.inl q))
    ∃ b : Fin (tapes₃ k) → Tape Bool,
      A.run ticks (tag p,bank)=(tag out.1,b) ∧
      (∀ i < ticks, A.step (A.run i (tag p,bank))≠none) ∧
      (∀ i : Fin (tapeCount k), b (oldAddress (oldAddress i))=out.2 i) ∧
      (∀ i : Fin 6, b (oldAddress (tailAddress k i))=bank (oldAddress (tailAddress k i))) ∧
      ∀ i : Fin (tapes₃ k), tapes k ≤ i.val → b i=bank i := by
  intro src M Done Live A tag
  let M₃ := machine₃ hk Hk
  let b₂ : Fin (tapes k) → Tape Bool := fun i => bank (oldAddress i)
  let boot₂ : FixedBitMultitape.Config (Phase k hk) (tapes k) := (p,b₂)
  let boot₃ : FixedBitMultitape.Config (Phase₂ k hk) (tapes₃ k) := (.inl boot₂.1,bank)
  have V₂ : residentTapeView (initialLanes k) boot₂=src := rfl
  have V₃ : residentTapeView (priorLanes₃ k) boot₃=(.inl boot₂.1,boot₂.2) := rfl
  obtain ⟨mid,L₂,Middle,Read₂,Tail₂⟩ := priorPrefix₂ hk Hk boot₂ ticks
    (by rw [V₂]; exact Live)
  have MiddleTag : mid.1=out.1 := by
    rw [V₂,Done] at Middle
    exact congrArg Prod.fst Middle
  obtain ⟨z,Run₃,Alive₃,Right,Read₃,Tail₃⟩ := priorPrefix₃ hk Hk boot₃ ticks
    (by rw [V₃]; exact L₂.2)
  have RightTag : z.1=.inl mid.1 := by
    rw [V₃] at Right
    exact congrArg Prod.fst (Right.trans L₂.1)
  let root : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k) := (.inl boot₃.1,boot₃.2)
  let wrap (s : FixedBitMultitape.Config (Phase₃ k hk) (tapes₃ k)) :
      FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl s.1,s.2)
  have Left (j : Nat) (J : j < ticks) : warmIsReady₃ (M₃.run j root).1=false := by
    obtain ⟨u,P,_,_,_,_⟩ := priorPrefix₃ hk Hk boot₃ j
      (by rw [V₃]; exact fun i I => L₂.2 i (I.trans J))
    change M₃.run j root=(.inl u.1,u.2) at P
    exact (congrArg (fun v => warmIsReady₃ v.1) P).trans rfl
  have Step (i : Nat) (J : i < ticks) :
      A.step (wrap (M₃.run i root))=(M₃.step (M₃.run i root)).map wrap := by
    have N := Left i J
    simp only [FixedBitMultitape.step,wrap,A,warmEntryMachine₃,N,Bool.false_eq_true,
      ite_false,Option.map_map]
    rfl
  have Lift (i : Nat) (I : i≤ticks) : A.run i (wrap root)=wrap (M₃.run i root) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have J : i < ticks := by omega
      let U := M₃.run i root
      have P : A.step (wrap U)=(M₃.step U).map wrap := Step i J
      have Q : M₃.step U≠none := Alive₃ i J
      cases Hit : M₃.step U with
      | none => exact (Q Hit).elim
      | some v =>
        have EqA : A.run (i+1) (wrap root)=A.advance (A.run i (wrap root)) := by
          rw [FixedBitMultitape.run_add]
          rfl
        have EqB : M₃.run (i+1) root=M₃.advance U := by
          rw [FixedBitMultitape.run_add]
          rfl
        rw [EqA,EqB,ih J.le]
        change A.advance (wrap U)=wrap (M₃.advance U)
        simp only [FixedBitMultitape.advance,P,Hit,Option.map_some,Option.getD_some]
  have End : A.run ticks (tag p,bank)=(tag out.1,z.2) := by
    change A.run ticks (wrap root)=(tag out.1,z.2)
    calc
      A.run ticks (wrap root) = wrap (M₃.run ticks root) := Lift ticks le_rfl
      _ = wrap (.inl z.1,z.2) := congrArg wrap Run₃
      _ = (tag out.1,z.2) := by simp only [wrap,RightTag,MiddleTag,tag]
  refine ⟨z.2,End,?_,?_,?_,?_⟩
  · intro j J
    change A.step (A.run j (wrap root))≠none
    rw [Lift j J.le]
    intro H
    rw [Step j J,Option.map_eq_none_iff] at H
    exact Alive₃ j J H
  · intro i
    have H₃ := Read₃ (oldAddress i)
    have H₂ := Read₂ i
    rw [V₃,L₂.1] at H₃
    rw [V₂,Done] at H₂
    exact H₃.trans H₂
  · intro i
    have H := Read₃ (tailAddress k i)
    rw [V₃,L₂.1] at H
    exact H.trans (Tail₂ i)
  · exact Tail₃


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Lift an actual live C0 interval through the existing nested resident
    board and the unchanged left branch of warm entry. Left controls do
    not visit the warm carry switch during this interval. -/
theorem warmEntryC0_livePrefixWithFrame₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (bank : Fin (tapes₃ k) → Tape Bool) (p : SourceQ k hk) (ticks : Nat)
    (out : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k)) :
    let src : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
      (p,fun i => bank (oldAddress (oldAddress (engineAddress k 0 i))))
    let C := residentDenseSource k hk Hk
    C.run ticks src=out →
    (∀ i < ticks, C.step (C.run i src)≠none) →
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let tag : SourceQ k hk → Phase₃ k hk ⊕ WarmCarry₃ :=
      fun q => .inl (.inl (.inl (.inl q)))
    ∃ b : Fin (tapes₃ k) → Tape Bool,
      A.run ticks (tag p,bank)=(tag out.1,b) ∧
      (∀ i < ticks, A.step (A.run i (tag p,bank))≠none) ∧
      (∀ i, b (oldAddress (oldAddress (engineAddress k 0 i)))=out.2 i) ∧
      (∀ j : Fin (tapeCount k), (∀ i, engineAddress k 0 i≠j) →
        b (oldAddress (oldAddress j))=bank (oldAddress (oldAddress j))) ∧
      (∀ i : Fin 6, b (oldAddress (tailAddress k i))=bank (oldAddress (tailAddress k i))) ∧
      ∀ i : Fin (tapes₃ k), tapes k ≤ i.val → b i=bank i := by
  intro src C Done Live A tag
  let L := engine k 0
  let C₀ := residentTapeMachine L C
  let M₀ := machine hk Hk
  let b₂ : Fin (tapes k) → Tape Bool := fun i => bank (oldAddress i)
  let init : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k) :=
    (p,fun i => b₂ (oldAddress i))
  let stamp (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
    FixedBitMultitape.Config (Phase k hk) (tapeCount k) := (.inl s.1,s.2)
  have Start : residentTapeView L init=src := rfl
  have View (i : Nat) : residentTapeView L (C₀.run i init)=C.run i src :=
    ((residentTapeRun L C init i).1).trans (congrArg (C.run i) Start)
  have Local (i : Nat) (I : i < ticks) : C₀.step (C₀.run i init)≠none := by
    intro N
    have Idle (s : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)) :
        C₀.step s=none ↔ C.step (residentTapeView L s)=none := by
      simp only [FixedBitMultitape.step,C₀,residentTapeMachine,residentTapeView,Option.map_eq_none_iff]
    have H := (Idle _).mp N
    rw [View i] at H
    exact Live i I H
  have Carry {s t : FixedBitMultitape.Config (SourceQ k hk) (tapeCount k)}
      (Hit : C₀.step s=some t) : M₀.step (stamp s)=some (stamp t) :=
    c0ResidentLiveStep₃ hk Hk Hit
  have Prefix (i : Nat) (I : i≤ticks) : M₀.run i (stamp init)=stamp (C₀.run i init) :=
    live_prefix C₀ M₀ stamp Carry i init (fun j J => Local j (J.trans_le I))
  have Alive₀ (i : Nat) (I : i < ticks) : M₀.step (M₀.run i (stamp init))≠none := by
    rw [Prefix i I.le]
    cases K : C₀.step (C₀.run i init) with
    | none => exact (Local i I K).elim
    | some z => rw [Carry K]; exact Option.some_ne_none _
  let reached := C₀.run ticks init
  obtain ⟨b,Run,Alive,Read,Tail₂,Tail₃⟩ :=
    warmEntryPrior_livePrefix₃ hk Hk bank (.inl p) ticks (stamp reached) (Prefix ticks le_rfl) Alive₀
  have E : residentTapeView L reached=out := (View ticks).trans Done
  have Tag : reached.1=out.1 := congrArg Prod.fst E
  change A.run ticks (tag p,bank)=(tag reached.1,b) at Run
  rw [Tag] at Run
  refine ⟨b,Run,Alive,?_,?_,Tail₂,Tail₃⟩
  · intro i
    exact (Read (engineAddress k 0 i)).trans (congrFun (congrArg Prod.snd E) i)
  · intro j Away
    refine (Read j).trans ((residentTapeRun L C init ticks).2 j ?_)
    cases S : L.select j with
    | none => rfl
    | some i => exact (Away i (L.exactSelect j i S)).elim


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Lift an actual live C0 interval through the existing nested resident
    board and the unchanged left branch of warm entry. Left controls do
    not visit the warm carry switch during this interval. -/
theorem warmEntryC0_livePrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (bank : Fin (tapes₃ k) → Tape Bool) (p : SourceQ k hk) (ticks : Nat)
    (out : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k)) :
    let src : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
      (p,fun i => bank (oldAddress (oldAddress (engineAddress k 0 i))))
    let C := residentDenseSource k hk Hk
    C.run ticks src=out →
    (∀ i < ticks, C.step (C.run i src)≠none) →
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let tag : SourceQ k hk → Phase₃ k hk ⊕ WarmCarry₃ :=
      fun q => .inl (.inl (.inl (.inl q)))
    ∃ b : Fin (tapes₃ k) → Tape Bool,
      A.run ticks (tag p,bank)=(tag out.1,b) ∧
      (∀ i < ticks, A.step (A.run i (tag p,bank))≠none) ∧
      ∀ i, b (oldAddress (oldAddress (engineAddress k 0 i)))=out.2 i := by
  intro src C Done Live A tag
  obtain ⟨b,Run,Alive,Read,_,_,_⟩ := warmEntryC0_livePrefixWithFrame₃ hk Hk bank p ticks out Done Live
  exact ⟨b,Run,Alive,Read⟩


/-- Physical local roles: test word, held raw residue, prime ruler, old packed FQ. -/
private def ddfSubXPorts₃ (k : Nat) : ResidentTapeLanes 8 (tapes₃ k) :=
  mapped k ⟨![4,6,3,5],by decide⟩

/-- At the actual warm ready board the genuine first packed-skip row is
    already the next row. No stationary handoff or local replay halt. -/
def warmFixedFDdfSubX₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape ((Phase₃ k hk ⊕ WarmCarry₃) ⊕
      (DdfOnePhase ⊕ PublicHigherDerivativeTrim.Phase)) (tapes₃ k) :=
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let D := ddfRole4SubX (ddfSubXPorts₃ k)
  { controlFinite := by
      let : Finite (Phase₃ k hk ⊕ WarmCarry₃) := A.controlFinite
      let : Finite (DdfOnePhase ⊕ PublicHigherDerivativeTrim.Phase) := D.controlFinite
      infer_instance
    transition := fun q h =>
      let next := fun r => (D.transition r h).map fun (r',row) => (.inr r',row)
      match q with
      | .inl a =>
        match A.transition a h with
        | some (r,row) => some (.inl r,row)
        | none =>
          match a with
          | .inr .ready => next (.inl (.skip false))
          | _ => none
      | .inr d => next d }

private abbrev DdfWarmQ₃ (k : Nat) (hk : 0<k) := Phase₃ k hk ⊕ WarmCarry₃
private abbrev DdfWarmBody := DdfOnePhase ⊕ PublicHigherDerivativeTrim.Phase

private theorem ddfSubXPort_at₃ (k : Nat) (i : Fin 4) (v : Bool) :
    (ddfSubXPorts₃ k).address (coldSubPort i v)=address₃ k ((![4,6,3,5] : Fin 4 → Fin 7) i) v := by
  have E : pairs 4 (coldSubPort i v)=(i,v) := (pairs 4).apply_symm_apply (i,v)
  change address₃ k ((![4,6,3,5] : Fin 4 → Fin 7) (pairs 4 (coldSubPort i v)).1)
    (pairs 4 (coldSubPort i v)).2=_
  rw [E]

private theorem ddfWarmLeftStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s z : FixedBitMultitape.Config (DdfWarmQ₃ k hk) (tapes₃ k))
    (H : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).step s=some z) :
    (warmFixedFDdfSubX₃ hk Hk).step (.inl s.1,s.2)=some (.inl z.1,z.2) := by
  rcases s with ⟨q,b⟩
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  cases E : A.transition q (fun i => (b i).head) with
  | none => simp only [A,FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
  | some z' =>
    rcases z' with ⟨r,row⟩
    simp only [A,FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
    rw [←H]
    simp only [A,FixedBitMultitape.step,warmFixedFDdfSubX₃,E,Option.map_some]

private theorem ddfWarmRightStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config DdfWarmBody (tapes₃ k)) :
    (warmFixedFDdfSubX₃ hk Hk).step (.inr s.1,s.2)=
      ((ddfRole4SubX (ddfSubXPorts₃ k)).step s).map (fun c => (.inr c.1,c.2)) := by
  simp only [FixedBitMultitape.step,warmFixedFDdfSubX₃,Option.map_map]
  rfl

private theorem ddfWarmGateStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k) → Tape Bool)
    (H : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).step (.inr .ready,b)=none) :
    (warmFixedFDdfSubX₃ hk Hk).step (.inl (.inr .ready),b)=
      ((ddfRole4SubX (ddfSubXPorts₃ k)).step (.inl (.skip false),b)).map
        (fun c => (.inr c.1,c.2)) := by
  have E : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).transition
      (.inr .ready) (fun j => (b j).head)=none := by
    simpa only [FixedBitMultitape.step,Option.map_eq_none_iff] using H
  simp only [FixedBitMultitape.step,warmFixedFDdfSubX₃,E,Option.map_map]
  rfl

private theorem ddfWarmRightFirst₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (n : Nat) (s : FixedBitMultitape.Config DdfWarmBody (tapes₃ k)) :
    (warmFixedFDdfSubX₃ hk Hk).runToHalt n (.inr s.1,s.2)=
      ((ddfRole4SubX (ddfSubXPorts₃ k)).runToHalt n s).map
        (fun c => (c.1,(.inr c.2.1,c.2.2))) := by
  induction n generalizing s with
  | zero =>
    cases E : (ddfRole4SubX (ddfSubXPorts₃ k)).step s <;>
      simp only [FixedBitMultitape.runToHalt,ddfWarmRightStep₃,E,Option.map_none,Option.map_some]
  | succ n ih =>
    cases E : (ddfRole4SubX (ddfSubXPorts₃ k)).step s with
    | none => simp only [FixedBitMultitape.runToHalt,ddfWarmRightStep₃,E,Option.map_none,Option.map_some]
    | some t =>
      simp only [FixedBitMultitape.runToHalt,ddfWarmRightStep₃,E,Option.map_some,ih,Option.map_map]
      rfl

private theorem ddfWarmReadyFirst₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k) → Tape Bool) (j : Nat)
    (z : FixedBitMultitape.Config DdfWarmBody (tapes₃ k))
    (H : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).step (.inr .ready,b)=none)
    (P : 0<j)
    (Run : (ddfRole4SubX (ddfSubXPorts₃ k)).runToHalt j (.inl (.skip false),b)=some (j,z)) :
    (warmFixedFDdfSubX₃ hk Hk).runToHalt j (.inl (.inr .ready),b)=some (j,(.inr z.1,z.2)) := by
  cases j with
  | zero => omega
  | succ j =>
    let D := ddfRole4SubX (ddfSubXPorts₃ k)
    change D.runToHalt (j+1) (.inl (.skip false),b)=some (j+1,z) at Run
    cases E : D.step (.inl (.skip false),b) with
    | none =>
      simp only [FixedBitMultitape.runToHalt,E,Option.some.injEq,Prod.mk.injEq,
        Nat.zero_ne_add_one,false_and] at Run
    | some u =>
      cases F : D.runToHalt j u with
      | none =>
        simp only [FixedBitMultitape.runToHalt,E,F,Option.map_none,reduceCtorEq] at Run
      | some ans =>
        rcases ans with ⟨t,c⟩
        simp only [FixedBitMultitape.runToHalt,E,F,Option.map_some,Option.some.injEq,
          Prod.mk.injEq,Nat.succ.injEq] at Run
        have K : D.runToHalt j u=some (j,z) := by rw [F,Run.1,Run.2]
        have Gate := ddfWarmGateStep₃ hk Hk b H
        change (warmFixedFDdfSubX₃ hk Hk).step (.inl (.inr .ready),b)=
          (D.step (.inl (.skip false),b)).map (fun c => (.inr c.1,c.2)) at Gate
        have Tail := ddfWarmRightFirst₃ hk Hk j u
        change (warmFixedFDdfSubX₃ hk Hk).runToHalt j (.inr u.1,u.2)=
          (D.runToHalt j u).map (fun c => (c.1,(.inr c.2.1,c.2.2))) at Tail
        simp only [FixedBitMultitape.runToHalt,Gate,E,Option.map_some,Tail,K]

private theorem ddfWarmCarryThenChild₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (DdfWarmQ₃ k hk) (tapes₃ k))
    (b : Fin (tapes₃ k) → Tape Bool) (i j : Nat)
    (z : FixedBitMultitape.Config DdfWarmBody (tapes₃ k))
    (Warm : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt i s=
      some (i,(.inr .ready,b)))
    (P : 0<j)
    (Run : (ddfRole4SubX (ddfSubXPorts₃ k)).runToHalt j (.inl (.skip false),b)=some (j,z)) :
    (warmFixedFDdfSubX₃ hk Hk).runToHalt (i+j) (.inl s.1,s.2)=
      some (i+j,(.inr z.1,z.2)) := by
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  change A.runToHalt i s=some (i,(.inr .ready,b)) at Warm
  induction i generalizing s with
  | zero =>
    have H := (A.runToHalt_spec _ _ _ _ Warm).1
    change s=(.inr .ready,b) at H
    subst s
    have Stop := (A.runToHalt_spec _ _ _ _ Warm).2.1
    simpa only [Nat.zero_add] using ddfWarmReadyFirst₃ hk Hk b j z Stop P Run
  | succ i ih =>
    cases E : A.step s with
    | none =>
      simp only [FixedBitMultitape.runToHalt,E,Option.some.injEq,
        Prod.mk.injEq,Nat.zero_ne_add_one,false_and] at Warm
    | some u =>
      cases F : A.runToHalt i u with
      | none => simp only [FixedBitMultitape.runToHalt,E,F,Option.map_none,reduceCtorEq] at Warm
      | some ans =>
        rcases ans with ⟨t,c⟩
        simp only [FixedBitMultitape.runToHalt,E,F,Option.map_some,Option.some.injEq,
          Prod.mk.injEq,Nat.succ.injEq] at Warm
        have K : A.runToHalt i u=some (i,(.inr .ready,b)) := by rw [F,Warm.1,Warm.2]
        rw [Nat.succ_add,FixedBitMultitape.runToHalt,ddfWarmLeftStep₃ hk Hk s u E]
        change ((warmFixedFDdfSubX₃ hk Hk).runToHalt (i+j) (.inl u.1,u.2)).map
          (fun c => (c.1+1,c.2))=_
        rw [ih u K]
        rfl

/-- Consume the literal fixed-F warm observation from its original
    startup, then its first actual DDF branch on the same board. -/
theorem mountedWarmFixedFDdfSubX_at_carry₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (s : Fin (tapes k) → Tape Bool)
    (i : Nat) (b : Fin (tapes₃ k) → Tape Bool)
    (Warm : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt i
      (.inl (start₃ k hk),initialBank₃ k s)=some (i,(.inr .ready,b)))
    (x₀ x₁ : ZMod p) (xs : List (ZMod p)) (old : List PackedCell)
    (On : ∀ v, b (address₃ k 4 v)=macPackedTape ⟨[],paddedCoefficients (x₀::x₁::xs)⟩ v)
    (Prime : ∀ v, b (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (FQ : ∀ v, b (address₃ k 5 v)=macPackedTape ⟨old,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let zs := x₀::(x₁-1)::xs
    ∃ (j : Nat) (out : FixedBitMultitape.Config DdfWarmBody (tapes₃ k))
      (kept : List (ZMod p)),
      j≤(w+1)+PublicRemainderCancel.diffCost w+(paddedCoefficients xs).length+1+
        PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length ∧
      (warmFixedFDdfSubX₃ hk Hk).runToHalt (i+j)
        (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (i+j,(.inr out.1,out.2)) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PrimeFieldFactorization.PublicFactorInputCodec.CanonicalDense kept ∧
          ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      ofDense kept=ofDense zs ∧
      (∀ v, out.2 (address₃ k 4 v)=macPackedTape ⟨[],paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (address₃ k 6 v)=b (address₃ k 6 v)) ∧
      (∀ v, out.2 (address₃ k 3 v)=b (address₃ k 3 v)) ∧
      (∀ v, out.2 (address₃ k 5 v)=b (address₃ k 5 v)) ∧
      ∀ a, (ddfSubXPorts₃ k).select a=none → out.2 a=b a := by
  intro w zs
  let P := ddfSubXPorts₃ k
  obtain ⟨j,out,kept,Pos,Bound,Run,Shape,Value,Read,Hold,Park⟩ :=
    mountedDdfRole4SubX P b x₀ x₁ xs old
      (by intro v; rw [ddfSubXPort_at₃]; exact On v)
      (by intro v; rw [ddfSubXPort_at₃]; exact Prime v)
      (by intro v; rw [ddfSubXPort_at₃]; exact FQ v)
  have Joined := ddfWarmCarryThenChild₃ hk Hk
    (.inl (start₃ k hk),initialBank₃ k s) b i j out Warm Pos Run
  refine ⟨j,out,kept,Bound,Joined,Shape,Value,?_,?_,?_,?_,Park⟩
  · intro v
    simpa only [P,ddfSubXPort_at₃,
      show (![4,6,3,5] : Fin 4 → Fin 7) 0 = 4 from by decide] using Read v
  · intro v
    simpa only [P,ddfSubXPort_at₃,
      show (![4,6,3,5] : Fin 4 → Fin 7) 1 = 6 from by decide] using Hold 1 v (by decide)
  · intro v
    simpa only [P,ddfSubXPort_at₃,
      show (![4,6,3,5] : Fin 4 → Fin 7) 2 = 3 from by decide] using Hold 2 v (by decide)
  · intro v
    simpa only [P,ddfSubXPort_at₃,
      show (![4,6,3,5] : Fin 4 → Fin 7) 3 = 5 from by decide] using Hold 3 v (by decide)

/-- Only the old admitted halt changes its next row. The comparator's first
native row executes there, with the original board, not a held/replayed prefix. -/
private def ddfCompareFuse {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 4 N) (admit : Q → Bool) :
    FixedBitMultitape (Q ⊕ DenseMACComparePhase) N :=
  let C := residentTapeMachine P denseMACCompare
  { controlFinite := by
      let : Finite Q := A.controlFinite
      infer_instance
    transition := fun q h =>
      let next := fun p => (C.transition p h).map fun (z,row) => (.inr z,row)
      match q with
      | .inl a => match A.transition a h with
        | some (z,row) => some (.inl z,row)
        | none => if admit a then next .scan else none
      | .inr p => next p }

private theorem ddfCompareFuse_first {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 4 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (n fuel j : Nat)
    (z : FixedBitMultitape.Config DenseMACComparePhase N)
    (At : A.run n s=u) (Stop : A.step u=none)
    (Live : ∀ l<n, A.step (A.run l s)≠none) (Accept : admit u.1=true)
    (Pos : 0<j)
    (Compare : (residentTapeMachine P denseMACCompare).runToHalt fuel (.scan,u.2)=some (j,z)) :
    (ddfCompareFuse A P admit).runToHalt (n+j) (.inl s.1,s.2)=some (n+j,(.inr z.1,z.2)) := by
  let C := residentTapeMachine P denseMACCompare
  let W := ddfCompareFuse A P admit
  let left (a : FixedBitMultitape.Config Q N) : FixedBitMultitape.Config (Q ⊕ DenseMACComparePhase) N :=
    (.inl a.1,a.2)
  let right (a : FixedBitMultitape.Config DenseMACComparePhase N) :
      FixedBitMultitape.Config (Q ⊕ DenseMACComparePhase) N := (.inr a.1,a.2)
  have L {a b : FixedBitMultitape.Config Q N} (E : A.step a=some b) :
      W.step (left a)=some (left b) := by
    rcases a with ⟨q,bank⟩
    cases K : A.transition q (fun i => (bank i).head) with
    | none => simp only [FixedBitMultitape.step,K,Option.map_none,reduceCtorEq] at E
    | some row =>
      rcases row with ⟨r,row⟩
      simp only [FixedBitMultitape.step,K,Option.map_some,Option.some.injEq] at E
      rw [←E]
      simp only [W,left,FixedBitMultitape.step,ddfCompareFuse,K,Option.map_some]
  have R (a : FixedBitMultitape.Config DenseMACComparePhase N) :
      W.step (right a)=(C.step a).map right := by
    simp only [W,C,right,FixedBitMultitape.step,ddfCompareFuse,Option.map_map]
    rfl
  have Gate : W.step (left u)=(C.step (.scan,u.2)).map right := by
    have No : A.transition u.1 (fun i => (u.2 i).head)=none := by
      simpa only [FixedBitMultitape.step,Option.map_eq_none_iff] using Stop
    simp only [W,C,left,right,FixedBitMultitape.step,ddfCompareFuse,No,Accept,ite_true,Option.map_map]
    rfl
  have Prefix (t : Nat) (T : t≤n) : W.run t (left s)=left (A.run t s) :=
    live_prefix A W left (fun E => L E) t s (fun l O => Live l (O.trans_le T))
  obtain ⟨Crun,Chalt,Clive⟩ := C.runToHalt_spec (.scan,u.2) fuel j z Compare
  cases E : C.step (.scan,u.2) with
  | none => exact (Clive 0 Pos E).elim
  | some a =>
    have First : W.step (left u)=some (right a) :=
      Gate.trans (congrArg (fun x => x.map right) E)
    have Cf (t : Nat) : C.run (t+1) (.scan,u.2)=C.run t a := by
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
    have Suffix (t : Nat) (T : t+1≤j) :
        W.run (t+1) (left u)=right (C.run (t+1) (.scan,u.2)) := by
      have Ready (l : Nat) (B : l<t) : C.step (C.run l a)≠none := by
        rw [←Cf]
        exact Clive (l+1) (by omega)
      have F := live_prefix C W right
        (fun {x y} H => (R x).trans (congrArg (fun a => a.map right) H)) t a Ready
      rw [Cf]
      simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,First,Option.getD_some] using F
    have EndRun : W.run j (left u)=right z := by
      cases j with
      | zero => omega
      | succ t => exact (Suffix t le_rfl).trans (congrArg right Crun)
    have All : W.run (n+j) (left s)=right z := by
      rw [FixedBitMultitape.run_add,Prefix n le_rfl,At,EndRun]
    have End : W.step (right z)=none :=
      (R z).trans (congrArg (fun a => a.map right) Chalt)
    obtain ⟨t,T,Out⟩ := W.runToHalt_of_run (left s) (n+j) (All.symm ▸ End)
    have Exact : t=n+j := by
      by_contra Bad
      have Time : t<n+j := lt_of_le_of_ne T Bad
      obtain ⟨Reached,Halted,_⟩ := W.runToHalt_spec _ _ _ _ Out
      have Early : W.step (W.run t (left s))=none := Reached.symm ▸ Halted
      by_cases Before : t<n
      · rw [Prefix t Before.le] at Early
        cases H : A.step (A.run t s) with
        | none => exact Live t Before H
        | some b => rw [L H] at Early; cases Early
      · have Eq : t=n+(t-n) := by omega
        have J : t-n<j := by omega
        rw [Eq,FixedBitMultitape.run_add,Prefix n le_rfl,At] at Early
        generalize T' : t-n = l at Early J
        cases l with
        | zero =>
          change W.step (left u)=none at Early
          rw [First] at Early
          cases Early
        | succ l =>
          rw [Suffix l J.le,R,Option.map_eq_none_iff] at Early
          exact Clive (l+1) J Early
    change W.runToHalt (n+j) (left s)=some (n+j,right z)
    simpa only [Exact,All] using Out

private abbrev DdfWarmWithTrim₃ (k : Nat) (hk : 0<k) :=
  DdfWarmQ₃ k hk ⊕ DdfWarmBody

private def warmDdfCompareAccept₃ {k : Nat} {hk : 0<k} : DdfWarmWithTrim₃ k hk → Bool
  | .inr (.inr .done) => true
  | _ => false

/-- Only a nonzero canonical trim can issue comparison. A zero trim
remains the old halt, retaining its original held divisor word. -/
def warmDdfCompare₃ {k N : Nat} (hk : 0<k) (Hk : 1<k)
    (core : ResidentTapeLanes (tapes₃ k) N) (compare : ResidentTapeLanes 4 N) :
    FixedBitMultitape (DdfWarmWithTrim₃ k hk ⊕ DenseMACComparePhase) N :=
  ddfCompareFuse (residentTapeMachine core (warmFixedFDdfSubX₃ hk Hk)) compare warmDdfCompareAccept₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The nonzero observed DDF stop and a disjoint resident canonical divisor
admit the existing comparison directly from their identical left fences. -/
theorem mountedWarmDdfCompare₃ {k p N : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (core : ResidentTapeLanes (tapes₃ k) N) (compare : ResidentTapeLanes 4 N)
    (init : FixedBitMultitape.Config (DdfWarmWithTrim₃ k hk) N)
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept rs : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n (residentTapeView core init)=
      some (n,(.inr (.inr .done),old)))
    (Can : CanonicalDense kept) (CanR : CanonicalDense rs)
    (Value : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],paddedCoefficients kept⟩ v)
    (Target : ∀ v, compare.address (macComparePort false v)=core.address (address₃ k 4 v))
    (Away : ∀ v, core.select (compare.address (macComparePort true v))=none)
    (Held : ∀ v, init.2 (compare.address (macComparePort true v))=
      macPackedTape ⟨[],paddedCoefficients rs⟩ v) :
    let K := (rawWidth p+2)*min kept.length rs.length
    ∃ (j : Nat) (out : Fin N → Tape Bool),
      0<j ∧ j≤(K+1)+(K+1) ∧
      (warmDdfCompare₃ hk Hk core compare).runToHalt (n+j) (.inl init.1,init.2)=
        some (n+j,(.inr (.done (decide ((ofDense kept).natDegree<(ofDense rs).natDegree))),out)) ∧
      (∀ a, out (core.address a)=old a) ∧
      ∀ a, core.select a=none → out a=init.2 a := by
  intro K
  let D := warmFixedFDdfSubX₃ hk Hk
  let A := residentTapeMachine core D
  let C := residentTapeMachine compare denseMACCompare
  have Id (s : FixedBitMultitape.Config (DdfWarmWithTrim₃ k hk) N) :
      A.step (id s.1,s.2)=(A.step s).map (fun z => (id z.1,z.2)) := by
    rcases s with ⟨q,b⟩
    change A.step (q,b)=(A.step (q,b)).map (fun z => (z.1,z.2))
    cases A.step (q,b) with
    | none => rfl
    | some z => rcases z with ⟨r,c⟩; rfl
  obtain ⟨bank,At,Alive,Stopped,Read,Hold⟩ :=
    residentColdFirstHalt core D A id Id init (residentTapeView core init)
      (.inr (.inr .done),old) n n rfl Trace
  have On (side v : Bool) : bank (compare.address (macComparePort side v))=
      macPackedTape ⟨[],paddedCoefficients (if side then rs else kept)⟩ v := by
    cases side
    · rw [Target]
      exact (Read (address₃ k 4 v)).trans (Value v)
    · exact (Hold _ (Away v)).trans (Held v)
  let endC := C.run ((K+1)+(K+1)) (.scan,bank)
  obtain ⟨Tag,Stop,Same⟩ := mountedDenseMACCompare compare bank kept rs Can CanR On
  change endC.1=.done (decide ((ofDense kept).natDegree<(ofDense rs).natDegree)) at Tag
  change C.step endC=none at Stop
  change ∀ a, endC.2 a=bank a at Same
  obtain ⟨j,Bound,First⟩ := C.runToHalt_of_run (.scan,bank) ((K+1)+(K+1)) Stop
  have ScanLive : C.step (.scan,bank)≠none := by
    intro Dead
    have H : denseMACCompare.transition .scan (fun v => (bank (compare.address v)).head)=none := by
      simpa only [C,FixedBitMultitape.step,residentTapeMachine,Option.map_eq_none_iff] using Dead
    simp only [denseMACCompare] at H
    split at H <;> cases H
  have Pos : 0<j := by
    by_contra Bad
    have Eq : j=0 := by omega
    have E : (.scan,bank)=endC := by
      have R := (C.runToHalt_spec _ _ _ _ First).1
      rw [Eq] at R
      change (.scan,bank)=endC at R
      exact R
    exact ScanLive (E.symm ▸ Stop)
  have Join := ddfCompareFuse_first A compare (warmDdfCompareAccept₃ (hk:=hk)) init
    (.inr (.inr .done),bank) n ((K+1)+(K+1)) j endC At Stopped Alive rfl Pos First
  refine ⟨j,endC.2,Pos,Bound,?_,?_,?_⟩
  · rw [Tag] at Join
    exact Join
  · intro a
    exact (Same _).trans (Read a)
  · intro a Nonmember
    exact (Same _).trans (Hold a Nonmember)

/-- Initially allocate one genuinely new pair, outside the unchanged
three-product/carry board. The actual residual is not a role4, role5
or role6 alias. -/
abbrev tapesR₀ (k : Nat) := tapes₃ k+2

private def ddfR0Old₃ (k : Nat) (i : Fin (tapes₃ k)) : Fin (tapesR₀ k) :=
  ⟨i.val,by
    change i.val<tapes₃ k+2
    have H := i.isLt
    omega⟩

private def ddfR0Addr₃ (k : Nat) (v : Bool) : Fin (tapesR₀ k) :=
  ⟨tapes₃ k+bitOffset v,by
    change tapes₃ k+bitOffset v<tapes₃ k+2
    have H : bitOffset v<2 := by cases v <;> decide
    omega⟩

def ddfR0Core₃ (k : Nat) : ResidentTapeLanes (tapes₃ k) (tapesR₀ k) :=
  macStaticLanes (ddfR0Old₃ k)
    (fun _ _ H => Fin.ext (congrArg (fun z : Fin (tapesR₀ k) => z.val) H))

private theorem ddfR0OffCore₃ (k : Nat) (v : Bool) :
    (ddfR0Core₃ k).select (ddfR0Addr₃ k v)=none := by
  cases E : (ddfR0Core₃ k).select (ddfR0Addr₃ k v) with
  | none => rfl
  | some i =>
    have H := congrArg Fin.val ((ddfR0Core₃ k).exactSelect _ _ E)
    change i.val=tapes₃ k+bitOffset v at H
    have I := i.isLt
    omega

def ddfR0InitialBank₃ (k : Nat) (s : Fin (tapes k) → Tape Bool) :
    Fin (tapesR₀ k) → Tape Bool :=
  fun i => if h : i.val<tapes₃ k then initialBank₃ k s ⟨i.val,h⟩ else Tape.mk₁ []

private theorem ddfR0InitialBank_old₃ (k : Nat) (s : Fin (tapes k) → Tape Bool)
    (i : Fin (tapes₃ k)) : ddfR0InitialBank₃ k s (ddfR0Old₃ k i)=initialBank₃ k s i := by
  change (if h : i.val<tapes₃ k then initialBank₃ k s ⟨i.val,h⟩ else Tape.mk₁ [])=_
  calc
    _ = initialBank₃ k s ⟨i.val,i.isLt⟩ := dite_eq_left i.isLt
    _ = initialBank₃ k s i := rfl

private def ddfR0FrameAddress₃ (k : Nat) (i : Fin 3) (v : Bool) : Fin (tapesR₀ k) :=
  if i=0 then ddfR0Old₃ k (oldAddress (divisorAddress k v))
  else if i=1 then ddfR0Old₃ k (address₃ k 2 v) else ddfR0Addr₃ k v

private theorem ddfR0FrameValue₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfR0FrameAddress₃ k i v).val=
      3*engineSpan k+(if i=0 then 23 else if i=1 then 12 else 35)+bitOffset v := by
  fin_cases i <;> cases v <;> rfl

def ddfR0Frame₃ (k : Nat) : ResidentTapeLanes 6 (tapesR₀ k) :=
  macStaticLanes (fun j => ddfR0FrameAddress₃ k (pairs 3 j).1 (pairs 3 j).2) (by
    intro a b E
    apply (pairs 3).injective
    rcases X : pairs 3 a with ⟨i,v⟩
    rcases Y : pairs 3 b with ⟨j,w⟩
    simp only [X,Y] at *
    have H := congrArg Fin.val E
    change (ddfR0FrameAddress₃ k i v).val=(ddfR0FrameAddress₃ k j w).val at H
    rw [ddfR0FrameValue₃,ddfR0FrameValue₃] at H
    fin_cases i <;> fin_cases j <;> cases v <;> cases w <;>
      first | rfl | simp [bitOffset] at H)

private theorem ddfR0Frame_at₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfR0Frame₃ k).address (seedPort i v)=ddfR0FrameAddress₃ k i v := by
  have E : pairs 3 (seedPort i v)=(i,v) := (pairs 3).apply_symm_apply (i,v)
  change ddfR0FrameAddress₃ k (pairs 3 (seedPort i v)).1 (pairs 3 (seedPort i v)).2=_
  rw [E]

private def ddfR0CmpAddress₃ (k : Nat) (side : Fin 2) (v : Bool) : Fin (tapesR₀ k) :=
  if side=0 then ddfR0Old₃ k (address₃ k 4 v) else ddfR0Addr₃ k v

private theorem ddfR0CmpValue₃ (k : Nat) (side : Fin 2) (v : Bool) :
    (ddfR0CmpAddress₃ k side v).val=3*engineSpan k+(if side=0 then 29 else 35)+bitOffset v := by
  fin_cases side <;> cases v <;> rfl

def ddfR0Cmp₃ (k : Nat) : ResidentTapeLanes 4 (tapesR₀ k) :=
  macStaticLanes (fun j => ddfR0CmpAddress₃ k (pairs 2 j).1 (pairs 2 j).2) (by
    intro a b E
    apply (pairs 2).injective
    rcases X : pairs 2 a with ⟨i,v⟩
    rcases Y : pairs 2 b with ⟨j,w⟩
    simp only [X,Y] at *
    have H := congrArg Fin.val E
    change (ddfR0CmpAddress₃ k i v).val=(ddfR0CmpAddress₃ k j w).val at H
    rw [ddfR0CmpValue₃,ddfR0CmpValue₃] at H
    fin_cases i <;> fin_cases j <;> cases v <;> cases w <;>
      first | rfl | simp [bitOffset] at H)

theorem ddfR0Cmp_at₃ (k : Nat) (side v : Bool) :
    (ddfR0Cmp₃ k).address (macComparePort side v)=
      if side then ddfR0Addr₃ k v else (ddfR0Core₃ k).address (address₃ k 4 v) := by
  cases side <;> cases v <;> rfl

/-- Only the existing fixed-F startup's original raw divisor, existing
coefficient width and the new startup-virgin pair are touched. Core
projection displays the original input byte for byte, and the proof
reads the separate canonical packed F from this one paid run. -/
theorem mountedDdfR0₃ {k p : Nat} [Fact p.Prime] (e : Nat) (F : Polynomial (ZMod p))
    (hF : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (rawWidth p) false) v) :
    let rs := denseCoeffs F (e+2)
    let M := denseMACDdfInitialResidual (ddfR0Frame₃ k)
    ∃ (j : Nat) (z : FixedBitMultitape.Config MacDdfInitialResidualPhase (tapesR₀ k)),
      j≤(4*rawWidth p+6)*(e+2)+7 ∧
      M.runToHalt j (.inl (.inl .start),ddfR0InitialBank₃ k s)=some (j,z) ∧
      z.1=.inr (.inr .done) ∧ CanonicalDense rs ∧ ofDense rs=F ∧
      (∀ a, z.2 ((ddfR0Core₃ k).address a)=initialBank₃ k s a) ∧
      ∀ v, z.2 (ddfR0Addr₃ k v)=macPackedTape ⟨[],paddedCoefficients rs⟩ v := by
  intro rs M
  let m := rawWidth p
  let ws := rs.map rawWord
  let ruler := List.replicate m false
  let P := ddfR0Frame₃ k
  let b := ddfR0InitialBank₃ k s
  have Pos : 0<m := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have Each : ∀ w ∈ ws, w.length=m := by
    intro w W
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp W
    exact canonicalBits_length _ _
  have Raw : ws = residentDenseCoefficients m (e+1) F := by
    change (denseCoeffs F (e+1+1)).map (fun c : ZMod p => canonicalBits m c.val)=_
    simp only [residentDenseCoefficients,List.map_map,Function.comp_def]
  have Frame0 (v : Bool) : P.address (seedPort 0 v)=
      ddfR0Old₃ k (oldAddress (divisorAddress k v)) :=
    ddfR0Frame_at₃ k 0 v
  have Frame1 (v : Bool) : P.address (seedPort 1 v)=ddfR0Old₃ k (address₃ k 2 v) :=
    ddfR0Frame_at₃ k 1 v
  have Frame2 (v : Bool) : P.address (seedPort 2 v)=ddfR0Addr₃ k v :=
    ddfR0Frame_at₃ k 2 v
  have Source (v : Bool) : b (P.address (seedPort 0 v))=seedPlace ⟨[],ws.flatten⟩ v := by
    rw [Frame0 v]
    change ddfR0InitialBank₃ k s (ddfR0Old₃ k (oldAddress (divisorAddress k v)))=_
    rw [ddfR0InitialBank_old₃]
    have AtF : initialBank₃ k s (oldAddress (divisorAddress k v))=s (divisorAddress k v) := by
      exact dite_eq_left (divisorAddress k v).isLt
    calc
      _ = prepackedWordTape [] ws.flatten v := by rw [AtF,Ftail v,←Raw]
      _ = _ := prepackedWordTape_eq [] ws.flatten v
  have W0 (v : Bool) : b (P.address (seedPort 1 v))=seedPlace ⟨[],ruler⟩ v := by
    rw [Frame1 v]
    change ddfR0InitialBank₃ k s (ddfR0Old₃ k (address₃ k 2 v))=_
    rw [ddfR0InitialBank_old₃]
    exact (Width v).trans (prepackedWordTape_eq [] ruler v)
  have Virgin (v : Bool) : b (P.address (seedPort 2 v))=Tape.mk₁ [] := by
    rw [Frame2 v]
    change ddfR0InitialBank₃ k s (ddfR0Addr₃ k v)=_
    have H : ¬(ddfR0Addr₃ k v).val<tapes₃ k := by
      change ¬tapes₃ k+bitOffset v<tapes₃ k
      omega
    exact dite_eq_right H
  obtain ⟨j,z,J,Run,Ready,Packed,Held⟩ := mountedDenseMACDdfInitialResidual P b m ws ruler
    (by simp [ruler]) Pos Each Source W0 Virgin
  have L : ws.length=e+2 := by simp [ws,rs,denseCoeffs]
  have RawLen : ws.flatten.length=m*ws.length := by
    have H (as : List (List Bool)) (each : ∀ w ∈ as, w.length=m) : as.flatten.length=m*as.length := by
      induction as with
      | nil => simp
      | cons w as ih =>
        rw [List.flatten_cons,List.length_append,each w (by simp),ih (fun u U => each u (by simp [U]))]
        simp only [List.length_cons,Nat.mul_succ]
        omega
    exact H ws Each
  have PackedLen : (framedWords ws).length=(m+2)*ws.length := by
    change (paddedCoefficients rs).length=_
    simpa only [ws,List.length_map] using (fixedFPaddedLength rs)
  have Last : rs=denseCoeffs F (e+1)++[1] := by
    change (List.range ((e+1)+1)).map F.coeff=(List.range (e+1)).map F.coeff++[1]
    have C : F.coeff (e+1)=1 := by simpa only [Degree] using hF.coeff_natDegree
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,C]
  have Copy : ofDense rs=F := ofDense_fixedPadded F (e+2) (by omega)
  refine ⟨j,z,?_,Run,Ready,?_,Copy,?_,?_⟩
  · rw [PackedLen,RawLen] at J
    have T : (2*m+4)*ws.length+(m+2)*ws.length+m*ws.length+7=(4*m+6)*ws.length+7 := by ring
    rw [T,L] at J
    exact J
  · rw [Last]
    exact PublicHigherDerivativeTrim.canonical_kept _ 1 one_ne_zero
  · intro a
    change z.2 (ddfR0Old₃ k a)=_
    rw [←ddfR0InitialBank_old₃ k s a]
    apply Held
    intro v H
    rw [Frame2 v] at H
    have Q := congrArg Fin.val H
    change tapes₃ k+bitOffset v=a.val at Q
    have A := a.isLt
    omega
  · intro v
    change z.2 (ddfR0Addr₃ k v)=macPackedTape ⟨[],framedWords ws⟩ v
    have H := Packed v
    rw [Frame2 v] at H
    exact H

/-- First active-residual production and the positive fixed-F compare
share one original physical startup. Nothing installs a host-built R
or replaces the input of the already-admitted fixed-F trace. -/
def warmDdfFirstResidualCompare₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (denseMACDdfInitialResidual (ddfR0Frame₃ k))
    (warmDdfCompare₃ hk Hk (ddfR0Core₃ k) (ddfR0Cmp₃ k))
    denseMACDdfInitialResidualReady (.inl (.inl (.inl (start₃ k hk))))

theorem mountedWarmDdfFirstResidualCompare₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e : Nat) (F : Polynomial (ZMod p)) (hF : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (rawWidth p) false) v)
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],paddedCoefficients kept⟩ v) :
    let K := (rawWidth p+2)*min kept.length (e+2)
    ∃ (prep cmp t : Nat) (out : Fin (tapesR₀ k) → Tape Bool),
      prep≤(4*rawWidth p+6)*(e+2)+7 ∧ 0<cmp ∧ cmp≤(K+1)+(K+1) ∧ t≤prep+1+n+cmp ∧
      (warmDdfFirstResidualCompare₃ hk Hk).runToHalt t
        (.inl (.inl (.inl .start)),ddfR0InitialBank₃ k s)=
        some (t,(.inr (.inr (.done (decide ((ofDense kept).natDegree<F.natDegree)))),out)) ∧
      (∀ a, out ((ddfR0Core₃ k).address a)=old a) ∧
      ∀ v, out (ddfR0Addr₃ k v)=macPackedTape ⟨[],paddedCoefficients (denseCoeffs F (e+2))⟩ v := by
  intro K
  let Q : DdfWarmWithTrim₃ k hk := .inl (.inl (start₃ k hk))
  let C := ddfR0Core₃ k
  let P := ddfR0Cmp₃ k
  let rs := denseCoeffs F (e+2)
  obtain ⟨prep,z,Clock,Seed,Ready,CanR,IsF,Core,Held⟩ := mountedDdfR0₃ e F hF Degree s Ftail Width
  let init : FixedBitMultitape.Config (DdfWarmWithTrim₃ k hk) (tapesR₀ k) := (Q,z.2)
  have On : residentTapeView C init=(Q,initialBank₃ k s) := Prod.ext rfl (funext Core)
  have Real : (warmFixedFDdfSubX₃ hk Hk).runToHalt n (residentTapeView C init)=
      some (n,(.inr (.inr .done),old)) := by rw [On]; exact Trace
  have Target (v : Bool) : P.address (macComparePort false v)=C.address (address₃ k 4 v) := by
    simp only [P,C,ddfR0Cmp_at₃,Bool.false_eq_true,ite_false]
  have Away (v : Bool) : C.select (P.address (macComparePort true v))=none := by
    simpa only [P,C,ddfR0Cmp_at₃,ite_true] using ddfR0OffCore₃ k v
  have AtR (v : Bool) : init.2 (P.address (macComparePort true v))=macPackedTape ⟨[],paddedCoefficients rs⟩ v := by
    simpa only [init,P,ddfR0Cmp_at₃,ite_true] using Held v
  obtain ⟨cmp,out,Pos,B,Done,AtCore,Park⟩ := mountedWarmDdfCompare₃ hk Hk C P init n old kept rs
    Real Can CanR Read Target Away AtR
  rw [IsF] at Done
  obtain ⟨t,T,First⟩ := mountedDenseMACDdfInitialResidual_continue
    (ddfR0Frame₃ k) (warmDdfCompare₃ hk Hk C P) (.inl Q) (ddfR0InitialBank₃ k s) prep (n+cmp) z
    (.inr (.done (decide ((ofDense kept).natDegree<F.natDegree))),out) Seed Ready Done
  refine ⟨prep,cmp,t,out,Clock,Pos,?_,by omega,First,AtCore,?_⟩
  · have L : rs.length=e+2 := by simp [rs,denseCoeffs]
    simpa only [L,K] using B
  · intro v
    exact (Park _ (ddfR0OffCore₃ k v)).trans (Held v)

end ColdFirstRelay.ColdFinalRelay

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
