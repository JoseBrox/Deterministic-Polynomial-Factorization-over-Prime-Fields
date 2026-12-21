import FactorizationAlgebra.MountedToomFlatBaseZeroRowsBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the copy gate, its occupied/data work, and the erase-entry gate.
No erase or return transition is performed. -/
inductive FlatBaseCopyPhase where
  | copy | back | probe | ready | wipe

structure FlatBaseCopyBits where
  phase : FlatBaseCopyPhase
  board : FlatBaseBitBank

def flatBaseCopyStable (i : Fin 6) : Prop := i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4

private def copyWrite (r d : BaseBitPair) (a : Option BaseBitPair) (i : Fin 6) : Option BaseBitPair :=
  match i.val with
  | 2 => some d
  | 3 => a
  | 4 => some r
  | _ => none

private def copySet (s : FlatBaseBitBank) (r d : BaseBitPair) (a : Option BaseBitPair) : FlatBaseBitBank :=
  flatBaseInstall s (copyWrite r d a)

private theorem copyRuler (s : FlatBaseBitBank) (r d : BaseBitPair) (a : Option BaseBitPair) :
    flatBaseCell (copySet s r d a) 4=r := by
  rw [copySet,flatBaseInstallCell]
  rfl

private theorem copyDestination (s : FlatBaseBitBank) (r d : BaseBitPair) (a : Option BaseBitPair) :
    flatBaseCell (copySet s r d a) 2=d := by
  rw [copySet,flatBaseInstallCell]
  rfl

private theorem copyAccumulator (s : FlatBaseBitBank) (r d : BaseBitPair) (a : Option BaseBitPair) :
    flatBaseCell (copySet s r d a) 3=a.getD (flatBaseCell s 3) := by
  rw [copySet,flatBaseInstallCell]
  rfl

private theorem copyKeep (s : FlatBaseBitBank) (r d : BaseBitPair) (a : Option BaseBitPair) :
    FlatBaseLaneKeep s (copySet s r d a) flatBaseCopyStable := by
  apply FlatBaseLaneKeep.install
  intro i H
  rcases H with ⟨H₂,H₃,H₄⟩
  fin_cases i <;> first | contradiction | rfl

private def copyForward (s : FlatBaseBitBank) : FlatBaseBitBank :=
  let a := flatBaseCell s 3
  let z := flatBaseCell s 2
  let r := flatBaseCell s 4
  let present := (a false).current
  copySet s (wordBitKeep r .right)
    (wordBitMove z (wordBitCode (present && (a true).current)) .right)
    (if present then some (wordBitKeep a .right) else none)

private def copySweep (s : FlatBaseBitBank) (d : ContinuationBitMove) : FlatBaseBitBank :=
  copySet s (wordBitKeep (flatBaseCell s 4) d) (wordBitKeep (flatBaseCell s 2) d) none

/-- Physical readback on the original role pairs. Copy reads only the
scanned ruler/accumulator bits, advances the occupied accumulator and
ruler, and writes the original product pair simultaneously. The rewind
moves just the ruler and product, probing the ruler as anchor. -/
def flatBaseCopyBitTick (s : FlatBaseCopyBits) : FlatBaseCopyBits × List Bool :=
  let b := s.board
  ((match s.phase with
    | .copy => if (flatBaseCell b 4 false).current then ⟨.copy,copyForward b⟩ else ⟨.back,b⟩
    | .back => ⟨.probe,copySweep b .left⟩
    | .probe => if (flatBaseCell b 4 false).current then ⟨.back,b⟩
        else ⟨.ready,copySweep b .right⟩
    | .ready => ⟨.wipe,b⟩
    | .wipe => s),[])

private theorem copyForwardRun (s : FlatBaseBitBank) (bits high ap rp dp : List Bool)
    (A : WordBitView (flatBaseCell s 3) ⟨ap,bits++high⟩)
    (R : WordBitView (flatBaseCell s 4) ⟨rp,List.replicate bits.length true⟩)
    (D : WordBitView (flatBaseCell s 2) ⟨dp,[]⟩) :
    ∃ t, execute flatBaseCopyBitTick (bits.length+1) ⟨.copy,s⟩=(⟨.back,t⟩,[]) ∧
      WordBitView (flatBaseCell t 3) ⟨bits.reverse++ap,high⟩ ∧
      WordBitView (flatBaseCell t 4) ⟨List.replicate bits.length true++rp,[]⟩ ∧
      WordBitView (flatBaseCell t 2) ⟨bits.reverse++dp,[]⟩ ∧
      FlatBaseLaneKeep s t flatBaseCopyStable := by
  induction bits generalizing s ap rp dp with
  | nil =>
    have G : (flatBaseCell s 4 false).current=false := R.current false
    refine ⟨s,?_,A,R,D,FlatBaseLaneKeep.refl _ _⟩
    simp only [List.length_nil,Nat.zero_add,execute.eq_2,execute.eq_1,flatBaseCopyBitTick,G,
      Bool.false_eq_true,ite_false,List.nil_append]
  | cons b bs ih =>
    let u := copyForward s
    have H : (flatBaseCell s 4 false).current=true := R.current false
    have P : (flatBaseCell s 3 false).current=true := A.current false
    have B : (flatBaseCell s 3 true).current=b := A.current true
    have E : flatBaseCopyBitTick ⟨.copy,s⟩=(⟨.copy,u⟩,[]) := by simp only [flatBaseCopyBitTick,H,ite_true,u]
    have AU : WordBitView (flatBaseCell u 3) ⟨b::ap,bs++high⟩ := by
      simp only [u,copyForward,copyAccumulator,P,Bool.true_and,ite_true,Option.getD_some]
      exact wordBitView_gather _ _ _ _ A
    have RU : WordBitView (flatBaseCell u 4) ⟨true::rp,List.replicate bs.length true⟩ := by
      simp only [u,copyForward,copyRuler]
      rw [List.length_cons,List.replicate_succ] at R
      exact wordBitView_gather _ _ _ _ R
    have DU : WordBitView (flatBaseCell u 2) ⟨b::dp,[]⟩ := by
      simp only [u,copyForward,copyDestination,P,Bool.true_and,B]
      exact wordBitView_writeRight _ ⟨dp,[]⟩ b D
    obtain ⟨t,T,TA,TR,TD,K⟩ := ih u (b::ap) (true::rp) (b::dp) AU RU DU
    refine ⟨t,?_,?_,?_,?_,(copyKeep s _ _ _).trans K⟩
    · rw [List.length_cons,execute.eq_2,E]
      change ((execute flatBaseCopyBitTick (bs.length+1) ⟨.copy,u⟩).1,
        []++(execute flatBaseCopyBitTick (bs.length+1) ⟨.copy,u⟩).2) = _
      rw [T]
      rfl
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using TA
    · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append] using TR
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using TD

private theorem copySweepRun (s : FlatBaseBitBank) (bits ru dst : List Bool)
    (R : WordBitView (flatBaseCell s 4) ⟨List.replicate bits.length true,ru⟩)
    (D : WordBitView (flatBaseCell s 2) ⟨bits,dst⟩) :
    ∃ t, execute flatBaseCopyBitTick (2*bits.length+3) ⟨.back,s⟩=(⟨.wipe,t⟩,[]) ∧
      WordBitView (flatBaseCell t 4) ⟨[],List.replicate bits.length true++ru⟩ ∧
      WordBitView (flatBaseCell t 2) ⟨[],bits.reverse++dst⟩ ∧
      flatBaseCell t 3=flatBaseCell s 3 ∧ FlatBaseLaneKeep s t flatBaseCopyStable := by
  induction bits generalizing s ru dst with
  | nil =>
    let u := copySweep s .left
    let t := copySweep u .right
    have G : (flatBaseCell u 4 false).current=false := by
      rw [show flatBaseCell u 4=wordBitKeep (flatBaseCell s 4) .left by exact copyRuler _ _ _ _]
      exact congrFun (wordBitView_probeEmpty _ _ R) false
    have E : flatBaseCopyBitTick ⟨.probe,u⟩=(⟨.ready,t⟩,[]) := by
      simp only [flatBaseCopyBitTick,G,Bool.false_eq_true,ite_false]
      rfl
    have W : flatBaseCopyBitTick ⟨.ready,t⟩=(⟨.wipe,t⟩,[]) := rfl
    have U : flatBaseCopyBitTick ⟨.back,s⟩=(⟨.probe,u⟩,[]) := rfl
    refine ⟨t,?_,?_,?_,?_,(copyKeep s _ _ _).trans (copyKeep u _ _ _)⟩
    · simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,execute.eq_2,execute.eq_1,U,E,W,List.nil_append]
    · simp only [t,u,copySweep,copyRuler,List.length_nil,List.replicate_zero,List.nil_append]
      exact wordBitView_restoreEmpty _ _ R
    · simp only [t,u,copySweep,copyDestination,List.reverse_nil,List.nil_append]
      exact wordBitView_restoreEmpty _ _ D
    · simp only [t,u,copySweep,copyAccumulator,Option.getD_none]
  | cons b bs ih =>
    let u := copySweep s .left
    have U : flatBaseCopyBitTick ⟨.back,s⟩=(⟨.probe,u⟩,[]) := rfl
    have RU : WordBitView (flatBaseCell u 4) ⟨List.replicate bs.length true,true::ru⟩ := by
      simp only [u,copySweep,copyRuler]
      rw [List.length_cons,List.replicate_succ] at R
      exact wordBitView_moveLeft _ _ _ _ R
    have DU : WordBitView (flatBaseCell u 2) ⟨bs,b::dst⟩ := by
      simp only [u,copySweep,copyDestination]
      exact wordBitView_moveLeft _ _ _ _ D
    have H : (flatBaseCell u 4 false).current=true := RU.current false
    have E : flatBaseCopyBitTick ⟨.probe,u⟩=(⟨.back,u⟩,[]) := by simp only [flatBaseCopyBitTick,H,ite_true]
    obtain ⟨t,T,TR,TD,TA,K⟩ := ih u (true::ru) (b::dst) RU DU
    refine ⟨t,?_,?_,?_,TA.trans (by simp only [u,copySweep,copyAccumulator,Option.getD_none]),
      (copyKeep s _ _ _).trans K⟩
    · rw [show 2*(b::bs).length+3=(2*bs.length+3)+1+1 by simp only [List.length_cons]; omega]
      rw [execute.eq_2,U]
      change ((execute flatBaseCopyBitTick (2*bs.length+3+1) ⟨.probe,u⟩).1,
        []++(execute flatBaseCopyBitTick (2*bs.length+3+1) ⟨.probe,u⟩).2) = _
      simp only [List.nil_append]
      rw [execute.eq_2,E]
      change ((execute flatBaseCopyBitTick (2*bs.length+3) ⟨.back,u⟩).1,
        []++(execute flatBaseCopyBitTick (2*bs.length+3) ⟨.back,u⟩).2) = _
      rw [T]
      rfl
    · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append] using TR
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using TD

/-- Readback moves the source forward exactly once, restores the ruler,
and leaves the actual result rewound. Both older tagged frames, the
depth cursor, all other roles, and the raw operand pairs are untouched. -/
theorem flatBaseCopyBitRun (s : FlatBaseBitBank) (bits high : List Bool)
    (A : WordBitView (flatBaseCell s 3) ⟨[],bits++high⟩)
    (R : WordBitView (flatBaseCell s 4) ⟨[],List.replicate bits.length true⟩)
    (D : WordBitView (flatBaseCell s 2) ⟨[],[]⟩) :
    ∃ t, execute flatBaseCopyBitTick (3*bits.length+4) ⟨.copy,s⟩=(⟨.wipe,t⟩,[]) ∧
      WordBitView (flatBaseCell t 3) ⟨bits.reverse,high⟩ ∧
      WordBitView (flatBaseCell t 4) ⟨[],List.replicate bits.length true⟩ ∧
      WordBitView (flatBaseCell t 2) ⟨[],bits⟩ ∧ FlatBaseLaneKeep s t flatBaseCopyStable := by
  obtain ⟨u,U,UA,UR,UD,UK⟩ := copyForwardRun s bits high [] [] [] A R D
  simp only [List.append_nil] at UA UR UD
  rw [← List.length_reverse (as := bits)] at UR
  obtain ⟨t,T,TR,TD,TA,K⟩ := copySweepRun u bits.reverse [] [] UR UD
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at T TR TD
  refine ⟨t,?_,by rw [TA]; exact UA,TR,TD,UK.trans K⟩
  rw [show 3*bits.length+4=(bits.length+1)+(2*bits.length+3) by omega,execute_add,U]
  change ((execute flatBaseCopyBitTick (2*bits.length+3) ⟨.back,u⟩).1,
    []++(execute flatBaseCopyBitTick (2*bits.length+3) ⟨.back,u⟩).2) = _
  rw [T]
  rfl

def flatBaseCopyProduct (xs : List Bool) (remaining : Nat) : List Bool :=
  canonicalBits (xs.length+(remaining+1)) (represented id xs)

private theorem copyProductLength (xs : List Bool) (remaining : Nat) :
    (flatBaseCopyProduct xs remaining).length=xs.length+(remaining+1) :=
  canonicalBits_length _ _

private theorem copyCanonicalValue (n v : Nat) (fit : v < 2^n) :
    represented id (canonicalBits n v)=v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read n v 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem copyCanonicalLast (bs : List Bool) : represented id (bs++[false])=represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append,represented,ih]

theorem flatBaseCopySignedWord (xs : List Bool) (remaining : Nat) :
    canonicalBits (xs.length+(remaining+1)+1) (represented id xs)=flatBaseCopyProduct xs remaining++[false] := by
  let n := xs.length+(remaining+1)
  have F : represented id xs < 2^n := (represented_lt id xs).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have G : represented id xs < 2^(n+1) := F.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply sameBits
  · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,canonicalBits_length,copyProductLength]
  · change represented id (canonicalBits (n+1) (represented id xs)) =
      represented id (flatBaseCopyProduct xs remaining++[false])
    rw [copyCanonicalValue _ _ G,copyCanonicalLast]
    exact (copyCanonicalValue n _ F).symm

private def copyReferenceWrap {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (s : SchoolbookProductState) : ToomFlatState B 2 :=
  let landed := (mountedToomRoleBase B 2).enter (flatCutoffPorts h ⟨[],xs⟩) h.layout h.stack
  ⟨.base {landed with live := s},marks⟩

private def copyRefRight (remaining : Nat) : WordHead :=
  ⟨(true::List.replicate (remaining+1-1) false).reverse,[]⟩

private def copyRefStay {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (s : RadixWindow) : ToomFlatState B 2 :=
  copyReferenceWrap h marks xs (.copy s ⟨[],xs⟩ (copyRefRight remaining)
    ⟨[],List.replicate (remaining+1) true⟩)

private def copyRefAfter (xs : List Bool) (remaining : Nat) : RadixWindow :=
  ⟨.ready,⟨(flatBaseCopyProduct xs remaining).reverse,[false]⟩,
    ⟨[],List.replicate (xs.length+(remaining+1)) true⟩,⟨[],flatBaseCopyProduct xs remaining⟩⟩

/-- Literal successor of the reference copy window. The three
cleanup heads are at their original gather start; none has wiped. -/
def flatBaseWipeReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) : ToomFlatState B 2 :=
  (toomFlatTick (by decide : 0 < 2)
    (copyRefStay h marks xs remaining (copyRefAfter xs remaining))).1

theorem flatBaseWipeReferencePhase {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) :
    (flatBaseWipeReference h marks xs remaining).marks=marks ∧
    (match (flatBaseWipeReference h marks xs remaining).live with
      | .base b => match b.live with
        | .wipe _ l d => b.layout=h.layout ∧ b.stack=h.stack ∧ l=⟨[],xs⟩ ∧
            d=⟨[],flatBaseCopyProduct xs remaining⟩
        | _ => False
      | _ => False) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def copyRefDone (s : RadixWindow) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem copyPaddedFull (bs tail : List Bool) : paddedWindow bs.length (bs++tail)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.length_cons,List.cons_append,paddedWindow,ih]

def flatBaseCopyPhysicalTicks (X remaining : Nat) : Nat := 3*(X+(remaining+1))+4

def flatBaseCopyReferenceBudget (X remaining : Nat) : Nat := 2*(X+(remaining+1))+3

theorem flatBaseCopyReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatBaseZeroRowsCopyRef h marks xs remaining) (flatBaseWipeReference h marks xs remaining)
      [] (flatBaseCopyReferenceBudget xs.length remaining) := by
  let n := xs.length+(remaining+1)
  let bits := flatBaseCopyProduct xs remaining
  let ruler := List.replicate n true
  let acc := canonicalBits (n+1) (represented id xs)
  let start : RadixWindow := ⟨.copy,⟨[],acc⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  let dest := copyRefAfter xs remaining
  have E : execute radixWindowTick (2*n+2) start=(dest,[]) := by
    have H := radixWindowRun ruler acc []
    have L : ruler.length=bits.length := by
      simp only [ruler,List.length_replicate,bits,copyProductLength,n]
    rw [L,show acc=bits++[false] from flatBaseCopySignedWord _ _,List.take_left,List.drop_left,copyPaddedFull,
      List.append_nil,show bits.length=n from copyProductLength xs remaining] at H
    change execute radixWindowTick (2*n+2) ⟨.copy,⟨[],acc⟩,⟨[],ruler⟩,⟨[],[]⟩⟩=(dest,[])
    rw [show acc=bits++[false] from flatBaseCopySignedWord _ _]
    exact H
  let stay := copyRefStay h marks xs remaining
  let exit (s : RadixWindow) := (toomFlatTick (by decide : 0 < 2) (stay s)).1
  have C : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (stay start) (exit dest) [] (2*n+2+1) :=
    toomChargedRoute radixWindowTick _ copyRefDone stay exit
      (by intro a H; rcases a with ⟨p,_⟩; cases p <;> first | rfl | contradiction)
      (by intro a H; rcases a with ⟨p,_⟩; cases p <;> first | rfl | contradiction)
      (by intro a H; rcases a with ⟨p,_⟩; cases p <;> first | rfl | contradiction)
      E rfl
  exact C

structure FlatBaseCopyReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (s t : FlatBaseBitBank) : Prop where
  physical : execute flatBaseCopyBitTick (flatBaseCopyPhysicalTicks xs.length remaining)
    ⟨.copy,s⟩ = (⟨.wipe,t⟩,[])
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatBaseZeroRowsCopyRef h marks xs remaining) (flatBaseWipeReference h marks xs remaining)
    [] (flatBaseCopyReferenceBudget xs.length remaining)
  keep : FlatBaseLaneKeep s t flatBaseCopyStable
  product : WordBitView (flatBaseCell t 2) ⟨[],flatBaseCopyProduct xs remaining⟩
  accumulator : WordBitView (flatBaseCell t 3) ⟨(flatBaseCopyProduct xs remaining).reverse,[false]⟩
  ruler : WordBitView (flatBaseCell t 4) ⟨[],List.replicate (xs.length+(remaining+1)) true⟩
  left : WordBitView (flatBaseCell t 0) ⟨[],xs⟩
  right : WordBitView (flatBaseCell t 1) (copyRefRight remaining)
  delay : WordBitView (flatBaseCell t 5) ⟨[],List.replicate (remaining+1) true⟩

/-- Complete actual readback from a verified same-bank zero-row
receipt. The result is neither injected nor remounted; the caller's
formerly blank raw result pair is written, and the original flat
reference lands at its wipe ingress with the same exact words. -/
theorem mountedToomFlatBaseCopyWipe {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (first s : FlatBaseBitBank)
    (C : FlatBaseZeroRowsCopyReceipt h marks xs remaining first s) :
    ∃ t, FlatBaseCopyReceipt h marks xs remaining s t := by
  let n := xs.length+(remaining+1)
  let bits := flatBaseCopyProduct xs remaining
  have A : WordBitView (flatBaseCell s 3) ⟨[],bits++[false]⟩ := by
    rw [← flatBaseCopySignedWord]
    exact C.words.acc
  have L : bits.length=n := copyProductLength xs remaining
  have R : WordBitView (flatBaseCell s 4) ⟨[],List.replicate bits.length true⟩ := by
    rw [L]
    exact C.words.ruler
  obtain ⟨t,T,TA,TR,TD,K⟩ := flatBaseCopyBitRun s bits [false] A R C.outputBlank
  rw [L] at T TR
  refine ⟨t,⟨T,flatBaseCopyReference h marks xs remaining,K,TD,TA,TR,?_,?_,?_⟩⟩
  · rw [K.cells 0 (by unfold flatBaseCopyStable; decide)]
    exact C.words.left
  · rw [K.cells 1 (by unfold flatBaseCopyStable; decide)]
    exact C.words.right
  · rw [K.cells 5 (by unfold flatBaseCopyStable; decide)]
    exact C.words.delay

end PrimeFieldTapeLedger.ReducedAddTape
