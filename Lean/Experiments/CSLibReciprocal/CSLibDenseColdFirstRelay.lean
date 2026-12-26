import CSLibDenseOperandPack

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
private def loanAtIndex (k : Nat) (i : Fin 8) (v : Bool) : Fin (tapeCount k) :=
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

private theorem oldStart_other (i : Fin (engineSpan 2)) (H : i≠1) :
    (oldStart payload1).2 i=Tape.mk₁ [] := by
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
  [v.get 1,v.get 18,v.get 19,v.get 25,v.get 26]

private def expected₂ : List Rep :=
  [repOf [] (bootWire (List.ofFn payload₂)),retainedRep 16,retainedRep 17,extraRep₂ 0,extraRep₂ 1]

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
      stop.2 (oldAddress (engineAddress 2 2 1))=Tape.mk₁ (bootWire (List.ofFn payload₂)) := by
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
  obtain ⟨stop,Second,Ready,Wire,_,_,_,_⟩ := observed_C2_inlet z w Projected Frame End Raw Virgin
  refine ⟨t+328,z,u,w,stop,Start,Run,Raw,?_,Ready,Wire⟩
  rw [FixedBitMultitape.run_add,FixedBitMultitape.run_add,Lift₀,Lift₁,Second]

end F7Fixture

end ColdFirstRelay

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
