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


end F7Fixture

end ColdFirstRelay

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
