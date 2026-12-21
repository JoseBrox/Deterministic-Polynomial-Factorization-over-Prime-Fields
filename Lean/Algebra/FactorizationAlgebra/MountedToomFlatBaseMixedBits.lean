import FactorizationAlgebra.MountedToomFlatScheduledBaseBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the single presently scanned multiplier data bit fixes the
bounded carry type. A physically occupied zero has a real zero row. -/
def flatBaseMixedRate (b : Bool) : Int := (bitN b : Int)

structure FlatBaseMixedAdd (b : Bool) where
  phase : SignedBitPhase (flatBaseMixedRate b)
  board : FlatBaseBitBank

def flatBaseMixedRead {b : Bool} (s : FlatBaseMixedAdd b) : SignedBitState (flatBaseMixedRate b) :=
  ⟨s.phase,⟨flatBaseCell s.board 3,flatBaseCell s.board 5,flatBaseCell s.board 0⟩⟩

private def mixedWrite (p : SignedBitPorts BaseBitPair) (i : Fin 6) : Option BaseBitPair :=
  match i.val with | 0 => some p.sample | 3 => some p.accumulator | 5 => some p.delay | _ => none

def flatBaseMixedAddTick {b : Bool} (s : FlatBaseMixedAdd b) : FlatBaseMixedAdd b × List Bool :=
  match s.phase with
  | .ready => (s,[])
  | _ =>
    let q := signedBitTick (flatBaseMixedRead s)
    (⟨q.1.phase,flatBaseInstall s.board (mixedWrite q.1.ports)⟩,q.2)

private def mixedReadKeep (i : Fin 6) : Prop := i≠0 ∧ i≠3 ∧ i≠5

private theorem mixedReadTick {b : Bool} (s : FlatBaseMixedAdd b) :
    flatBaseMixedRead (flatBaseMixedAddTick s).1=(signedBitTick (flatBaseMixedRead s)).1 := by
  rcases s with ⟨p,v⟩
  cases p <;> first | rfl |
    (unfold flatBaseMixedRead flatBaseMixedAddTick; simp only [flatBaseInstallCell,mixedWrite]; rfl)

private theorem mixedStepKeep {b : Bool} (s : FlatBaseMixedAdd b) :
    FlatBaseLaneKeep s.board (flatBaseMixedAddTick s).1.board mixedReadKeep := by
  rcases s with ⟨p,v⟩
  cases p with
  | ready => exact FlatBaseLaneKeep.refl _ _
  | _ =>
    apply FlatBaseLaneKeep.install
    intro i I
    rcases I with ⟨I₀,I₃,I₅⟩
    fin_cases i <;> first | contradiction | rfl

private theorem mixedNoOutput {b : Bool} (s : FlatBaseMixedAdd b) : (flatBaseMixedAddTick s).2=[] := by
  rcases s with ⟨p,v⟩
  cases p <;> rfl

private theorem mixedLift {b : Bool} (n : Nat) (s : FlatBaseMixedAdd b) :
    let out := (execute flatBaseMixedAddTick n s).1
    execute signedBitTick n (flatBaseMixedRead s)=(flatBaseMixedRead out,[]) ∧
    (execute flatBaseMixedAddTick n s).2=[] ∧ FlatBaseLaneKeep s.board out.board mixedReadKeep := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,FlatBaseLaneKeep.refl _ _⟩
  | succ n ih =>
    intro out
    let u := (flatBaseMixedAddTick s).1
    obtain ⟨T,E,K⟩ := ih u
    have H : signedBitTick (flatBaseMixedRead s)=(flatBaseMixedRead u,[]) :=
      Prod.ext (mixedReadTick s).symm rfl
    have J : flatBaseMixedAddTick s=(u,[]) := Prod.ext rfl (mixedNoOutput s)
    refine ⟨?_,?_,(mixedStepKeep s).trans K⟩
    · rw [execute.eq_2,H]
      change ((execute signedBitTick n (flatBaseMixedRead u)).1,
        []++(execute signedBitTick n (flatBaseMixedRead u)).2) = _
      rw [T]
      rfl
    · rw [execute.eq_2,J]
      change []++(execute flatBaseMixedAddTick n u).2=[]
      rw [E]
      rfl

inductive FlatBaseMixedBits where
  | seed (s : FlatBaseSeedBits)
  | choose (b : FlatBaseBitBank)
  | add (digit : Bool) (s : FlatBaseMixedAdd digit)
  | delay (s : FlatBaseDelayBits)
  | copy (s : FlatBaseCopyBits)
  | wipe (s : FlatBaseWipeBits)

private def mixedMoveMultiplier (s : FlatBaseBitBank) : FlatBaseBitBank :=
  flatBaseInstall s (fun j => if j=1 then some (wordBitKeep (flatBaseCell s 1) .right) else none)

def flatBaseMixedStartRow (b : Bool) (s : FlatBaseBitBank) : FlatBaseMixedAdd b :=
  ⟨.scan (fixedCarryZero (flatBaseMixedRate b)),mixedMoveMultiplier s⟩

/-- The unified schoolbook child controller on its original six pairs.
Choosing one or zero inspects only the occupied/data tracks, and advances
that same head once. A blank alone starts physical copy. -/
def flatBaseMixedTick : FlatBaseMixedBits → FlatBaseMixedBits × List Bool
  | .seed s => match s.phase with
    | .ready => (.choose s.board,[])
    | _ => let q := flatBaseSeedBitTick s; (.seed q.1,q.2)
  | .choose s =>
    if (flatBaseCell s 1 false).current then
      let b := (flatBaseCell s 1 true).current
      (.add b (flatBaseMixedStartRow b s),[])
    else (.copy ⟨.copy,s⟩,[])
  | .add b s => match s.phase with
    | .ready => (.delay ⟨.seek,s.board⟩,[])
    | _ => let q := flatBaseMixedAddTick s; (.add b q.1,q.2)
  | .delay s => match s.phase with
    | .ready => (.choose s.board,[])
    | _ => let q := flatBaseDelayTick s; (.delay q.1,q.2)
  | .copy s => match s.phase with
    | .wipe => (.wipe (flatBaseWipeStart s.board),[])
    | _ => let q := flatBaseCopyBitTick s; (.copy q.1,q.2)
  | .wipe s => let q := flatBaseWipeBitTick s; (.wipe q.1,q.2)

theorem flatBaseMixedChooseDigit (s : FlatBaseBitBank) (past : List Bool) (b : Bool) (rest : List Bool)
    (W : WordBitView (flatBaseCell s 1) ⟨past,b::rest⟩) :
    flatBaseMixedTick (.choose s)=(.add b (flatBaseMixedStartRow b s),[]) := by
  have B : (flatBaseCell s 1 true).current=b := W.current true
  rw [flatBaseMixedTick,show (flatBaseCell s 1 false).current=true from W.current false,B]
  rfl

def flatBaseMixedAcc (xs pre : List Bool) (Y : Nat) : List Bool :=
  canonicalBits (xs.length+Y+1) (represented id xs*represented id pre)

def flatBaseMixedProduct (xs ys : List Bool) : List Bool :=
  canonicalBits (xs.length+ys.length) (represented id xs*represented id ys)

structure FlatBaseMixedRowsView (s : FlatBaseBitBank) (xs pre todo : List Bool) (Y : Nat) : Prop where
  left : WordBitView (flatBaseCell s 0) ⟨[],xs⟩
  right : WordBitView (flatBaseCell s 1) ⟨pre.reverse,todo⟩
  acc : WordBitView (flatBaseCell s 3) ⟨[],flatBaseMixedAcc xs pre Y⟩
  ruler : WordBitView (flatBaseCell s 4) ⟨[],List.replicate (xs.length+Y) true⟩
  delay : WordBitView (flatBaseCell s 5) ⟨[],List.replicate pre.length true⟩

def flatBaseMixedRowBudget (N j : Nat) : Nat := 1+(2*(2*(N+1)+2)+1)+(3*j+5+1)

private theorem mixedCanonicalValue (n v : Nat) (F : v<2^n) :
    represented id (canonicalBits n v)=v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read n v 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem mixedPrefixFits (xs pre : List Bool) (Y : Nat) (F : pre.length≤Y) :
    represented id xs*represented id pre<2^(xs.length+Y) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (represented_lt id xs).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left ((represented_lt id pre).trans_le (Nat.pow_le_pow_right (by decide) F))
      (Nat.two_pow_pos _))

private theorem mixedCanonicalSigned (n v : Nat) (F : v<2^n) :
    signedWordValue (canonicalBits (n+1) v)=(v:Int) := by
  have E := mixedCanonicalValue (n+1) v (F.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)))
  have L := canonicalBits_length (n+1) v
  have Z : (v : Int) < (2:Int)^n := by exact_mod_cast F
  change (if (represented id (canonicalBits (n+1) v) : Int) < (2:Int)^((canonicalBits (n+1) v).length-1)
    then (represented id (canonicalBits (n+1) v) : Int)
    else (represented id (canonicalBits (n+1) v) : Int) - (2:Int)^(canonicalBits (n+1) v).length) = _
  rw [L,E,Nat.add_sub_cancel]
  exact ite_eq_left Z

private theorem mixedCanonicalUnique (n v : Nat) (F : v<2^n) (bits : List Bool) (L : bits.length=n+1)
    (H : signedWordValue bits=(v:Int)) : bits=canonicalBits (n+1) v := by
  have P : 0 ≤ signedWordValue bits := by rw [H]; exact Int.natCast_nonneg _
  have E : represented id bits=v := by exact_mod_cast (signedWordNonnegative bits P).symm.trans H
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [E,mixedCanonicalValue (n+1) v (F.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)))]

private theorem mixedAppendBit (pre : List Bool) (b : Bool) :
    represented id (pre++[b])=represented id pre+2^pre.length*bitN b := by
  induction pre with
  | nil => simp [represented]
  | cons a as ih => simp only [List.cons_append,List.length_cons,represented,pow_succ,ih]; ring

private def mixedAddDone {b : Bool} (s : FlatBaseMixedAdd b) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem mixedRouteAdd (b : Bool) (m : Nat) (s t : FlatBaseMixedAdd b)
    (E : execute flatBaseMixedAddTick m s=(t,[])) (D : mixedAddDone t=true) :
    ChargedSegment flatBaseMixedTick (.add b s) (.delay ⟨.seek,t.board⟩) [] (m+1) :=
  toomChargedRoute flatBaseMixedAddTick flatBaseMixedTick mixedAddDone (.add b)
    (fun p => .delay ⟨.seek,p.board⟩)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction) E D

private def mixedDelayDone (s : FlatBaseDelayBits) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem mixedRouteDelay (j : Nat) (s t : FlatBaseBitBank)
    (E : execute flatBaseDelayTick (3*j+5) ⟨.seek,s⟩=(⟨.ready,t⟩,[])) :
    ChargedSegment flatBaseMixedTick (.delay ⟨.seek,s⟩) (.choose t) [] (3*j+5+1) :=
  toomChargedRoute flatBaseDelayTick flatBaseMixedTick mixedDelayDone .delay
    (fun p => .choose p.board)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction) E rfl

def flatBaseMixedRowKeep (i : Fin 6) : Prop := i=2 ∨ i=4

/-- One complete scanned-bit row. Its addend cannot be supplied by a
host; the newly consumed physical digit determines the coefficient,
and the existing delay grows by one genuine occupied cell. -/
theorem mountedToomFlatBaseMixedRow (s : FlatBaseBitBank) (xs pre todo : List Bool) (b : Bool) (Y : Nat)
    (F : pre.length+(b::todo).length≤Y) (V : FlatBaseMixedRowsView s xs pre (b::todo) Y) :
    ∃ t, ChargedSegment flatBaseMixedTick (.choose s) (.choose t) []
      (flatBaseMixedRowBudget (xs.length+Y) pre.length) ∧
      FlatBaseMixedRowsView t xs (pre++[b]) todo Y ∧ FlatBaseLaneKeep s t flatBaseMixedRowKeep := by
  let n := xs.length+Y
  let a := mixedMoveMultiplier s
  let start := flatBaseMixedStartRow b s
  let acc := flatBaseMixedAcc xs pre Y
  let delay := List.replicate pre.length true
  let want := represented id xs*represented id (pre++[b])
  have Choose : ChargedSegment flatBaseMixedTick (.choose s) (.add b start) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,flatBaseMixedChooseDigit s pre.reverse b todo V.right,List.nil_append,start]⟩
  have K : FlatBaseLaneKeep s a (fun i => i≠1) :=
    FlatBaseLaneKeep.install s _ _ (fun j N => ite_eq_right N)
  have Input : SignedBitView (flatBaseMixedRead start) (fixedContributionInput (flatBaseMixedRate b) acc delay xs) := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (flatBaseCell a 3) _
      rw [K.cells 3 (by decide)]; exact V.acc
    · change WordBitView (flatBaseCell a 5) _
      rw [K.cells 5 (by decide)]; exact V.delay
    · change WordBitView (flatBaseCell a 0) _
      rw [K.cells 0 (by decide)]; exact V.left
  have Right : WordBitView (flatBaseCell a 1) ⟨(pre++[b]).reverse,todo⟩ := by
    have B : flatBaseCell a 1=wordBitKeep (flatBaseCell s 1) .right := by
      unfold a mixedMoveMultiplier
      rw [flatBaseInstallCell]
      rfl
    rw [B,List.reverse_append]
    exact wordBitView_gather _ _ _ _ V.right
  have FP : pre.length≤Y := by omega
  have FQ : (pre++[b]).length≤Y := by simp only [List.length_append,List.length_cons,List.length_nil] at F ⊢; omega
  have Len : acc.length=n+1 := canonicalBits_length _ _
  have Pos : 0 < acc.length := by rw [Len]; omega
  have Space : delay.length+xs.length≤acc.length := by
    rw [List.length_replicate,Len]; change pre.length+xs.length≤xs.length+Y+1; omega
  have Value : signedWordValue acc+flatBaseMixedRate b*(represented id xs:Int)*2^delay.length=(want:Int) := by
    change signedWordValue (canonicalBits (n+1) (represented id xs*represented id pre))+_ = _
    rw [mixedCanonicalSigned n _ (mixedPrefixFits xs pre Y FP),List.length_replicate]
    unfold want flatBaseMixedRate
    rw [mixedAppendBit]
    push_cast
    ring
  have Low : -((2:Int)^(acc.length-1))≤signedWordValue acc+flatBaseMixedRate b*(represented id xs:Int)*2^delay.length := by
    rw [Value]
    have Z : 0 ≤ (2:Int)^(acc.length-1) := by positivity
    exact (by omega : -((2:Int)^(acc.length-1))≤0).trans (Int.natCast_nonneg _)
  have High : signedWordValue acc+flatBaseMixedRate b*(represented id xs:Int)*2^delay.length<(2:Int)^(acc.length-1) := by
    rw [Value,Len,Nat.add_sub_cancel]
    exact_mod_cast mixedPrefixFits xs (pre++[b]) Y FQ
  obtain ⟨res,ResL,ResV,Run⟩ := mountedSignedContribution (flatBaseMixedRate b) acc delay xs Pos Space Low High
  obtain ⟨m,z,M,Z,End⟩ := signedBitExecute _ _ _ _ Input Run
  let u := (execute flatBaseMixedAddTick m start).1
  obtain ⟨T,E,BK⟩ := mixedLift m start
  rw [Z] at T
  have G : z=flatBaseMixedRead u := congrArg Prod.fst T
  rw [G] at End
  rw [Len] at M ResL
  rw [Value] at ResV
  have Result : res=flatBaseMixedAcc xs (pre++[b]) Y :=
    mixedCanonicalUnique n want (mixedPrefixFits xs (pre++[b]) Y FQ) res ResL ResV
  have Phase : u.phase=.ready := End.phase
  have Done : mixedAddDone u=true := by unfold mixedAddDone; rw [Phase]
  obtain ⟨w,W,WR⟩ := mixedRouteAdd b m start u (Prod.ext rfl E) Done
  have AddRun : ChargedSegment flatBaseMixedTick (.add b start) (.delay ⟨.seek,u.board⟩)
      [] (2*(2*(n+1)+2)+1) := ⟨w,by omega,WR⟩
  obtain ⟨t,DE,DV,DK⟩ := mountedToomFlatBaseDelayBits u.board pre.length End.delay
  have Out := (Choose.join AddRun).join (mixedRouteDelay pre.length u.board t DE)
  have Final : FlatBaseMixedRowsView t xs (pre++[b]) todo Y := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [DK.cells 0 (by decide)]; exact End.sample
    · rw [DK.cells 1 (by decide),BK.cells 1 (by unfold mixedReadKeep; decide)]; exact Right
    · rw [DK.cells 3 (by decide)]
      have H := End.accumulator
      change WordBitView (flatBaseCell u.board 3) ⟨[],res⟩ at H
      rw [Result] at H
      exact H
    · rw [DK.cells 4 (by decide),BK.cells 4 (by unfold mixedReadKeep; decide)]
      change WordBitView (flatBaseCell a 4) _
      rw [K.cells 4 (by decide)]
      exact V.ruler
    · simpa only [List.length_append,List.length_singleton] using DV
  have K₀ := K.mono (q := flatBaseMixedRowKeep) (by intro i Hi; rcases Hi with H|H <;> subst i <;> decide)
  have K₁ := BK.mono (q := flatBaseMixedRowKeep) (by
    intro i Hi; rcases Hi with H|H <;> subst i <;> unfold mixedReadKeep <;> decide)
  have K₂ := DK.mono (q := flatBaseMixedRowKeep) (by intro i Hi; rcases Hi with H|H <;> subst i <;> decide)
  exact ⟨t,Out,Final,(K₀.trans K₁).trans K₂⟩

/-- Any prefix of the unread suffix uses the same mounted accumulator,
multiplier cursor and shift ruler. The width bound covers the actual
live prefix; there is never a reset between rows. -/
theorem mountedToomFlatBaseMixedInterval (s : FlatBaseBitBank) (xs pre run suffix : List Bool) (Y : Nat)
    (F : pre.length+(run++suffix).length≤Y) (V : FlatBaseMixedRowsView s xs pre (run++suffix) Y) :
    ∃ t, ChargedSegment flatBaseMixedTick (.choose s) (.choose t) []
      (run.length*flatBaseMixedRowBudget (xs.length+Y) Y) ∧
      FlatBaseMixedRowsView t xs (pre++run) suffix Y ∧ FlatBaseLaneKeep s t flatBaseMixedRowKeep := by
  induction run generalizing s pre with
  | nil => exact ⟨s,⟨0,by omega,rfl⟩,by simpa only [List.append_nil,List.nil_append] using V,FlatBaseLaneKeep.refl _ _⟩
  | cons b run ih =>
    obtain ⟨u,U,W,K⟩ := mountedToomFlatBaseMixedRow s xs pre (run++suffix) b Y F V
    have F' : (pre++[b]).length+(run++suffix).length≤Y := by
      simp only [List.length_append,List.length_cons,List.length_nil] at F ⊢; omega
    obtain ⟨t,T,Out,L⟩ := ih u (pre++[b]) F' W
    obtain ⟨m,M,E⟩ := U.join T
    have J : pre.length≤Y := by omega
    have B : flatBaseMixedRowBudget (xs.length+Y) pre.length≤flatBaseMixedRowBudget (xs.length+Y) Y := by
      unfold flatBaseMixedRowBudget
      omega
    refine ⟨t,⟨m,?_,E⟩,?_,K.trans L⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · simpa only [List.append_assoc,List.singleton_append] using Out

private theorem mixedCanonicalZero (n : Nat) : canonicalBits n 0=List.replicate n false := by
  have H (k : Nat) : represented id (List.replicate k false)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · rw [mixedCanonicalValue _ _ (Nat.two_pow_pos _),H]

private theorem mixedCanonicalLast (bits : List Bool) :
    represented id (bits++[false]) = represented id bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

theorem flatBaseMixedReadbackBits (xs ys : List Bool) :
    flatBaseMixedAcc xs ys ys.length=flatBaseMixedProduct xs ys++[false] := by
  let n := xs.length+ys.length
  let v := represented id xs*represented id ys
  have F : v<2^n := mixedPrefixFits xs ys ys.length (Nat.le_refl _)
  have G := F.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show n≤n+1 by omega))
  change canonicalBits (n+1) v=canonicalBits n v++[false]
  apply sameBits
  · simp only [canonicalBits_length,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  · rw [mixedCanonicalLast,mixedCanonicalValue _ _ G,mixedCanonicalValue _ _ F]

private theorem mixedInstallIdentity (s : FlatBaseBitBank) (f : Fin 6 → Option BaseBitPair)
    (H : ∀ i, (f i).getD (flatBaseCell s i)=flatBaseCell s i) : flatBaseInstall s f=s := by
  have E : (flatBaseInstall s f).bank=s.bank := by
    funext j
    by_cases A : ∃ i, j=flatBaseRole s.layout i
    · obtain ⟨i,rfl⟩ := A
      exact (flatBaseInstallCell s f i).trans (H i)
    · exact flatBaseInstallOther s f j (fun i R => A ⟨i,R⟩)
  have J := congrArg (fun q => FlatBaseBitBank.mk s.layout q s.stack s.depth) E
  exact J

private def mixedSeedDone (s : FlatBaseSeedBits) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem mixedSeedIdle (s : FlatBaseSeedBits) (H : mixedSeedDone s=true) :
    flatBaseSeedBitTick s=(s,[]) := by
  rcases s with ⟨p,board⟩
  cases p <;> try contradiction
  let f (i : Fin 6) : Option BaseBitPair :=
    match i.val with
    | 0 => some (flatBaseCell board 0)
    | 1 => some (flatBaseCell board 1)
    | 3 => some (flatBaseCell board 3)
    | 4 => some (flatBaseCell board 4)
    | _ => none
  change ((⟨.ready,flatBaseInstall board f⟩ : FlatBaseSeedBits),[]) = _
  rw [mixedInstallIdentity _ _ (by intro i; fin_cases i <;> rfl)]

private def mixedCopyDone (s : FlatBaseCopyBits) : Bool :=
  match s.phase with | .wipe => true | _ => false

private theorem mixedCopyRoute (s t : FlatBaseBitBank) (n : Nat)
    (E : execute flatBaseCopyBitTick n ⟨.copy,s⟩=(⟨.wipe,t⟩,[])) :
    ChargedSegment flatBaseMixedTick (.copy ⟨.copy,s⟩) (.wipe (flatBaseWipeStart t)) [] (n+1) :=
  toomChargedRoute flatBaseCopyBitTick flatBaseMixedTick mixedCopyDone .copy
    (fun q => .wipe (flatBaseWipeStart q.board))
    (fun ⟨p,b⟩ H => by cases p <;> first | rfl | contradiction)
    (fun ⟨p,b⟩ H => by cases p <;> first | rfl | contradiction)
    (fun ⟨p,b⟩ H => by cases p <;> first | rfl | contradiction) E rfl

private theorem mixedWipeLift (n : Nat) (s : FlatBaseWipeBits) :
    execute flatBaseMixedTick n (.wipe s) =
      (.wipe (execute flatBaseWipeBitTick n s).1,(execute flatBaseWipeBitTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatBaseMixedTick n (.wipe (flatBaseWipeBitTick s).1)).1,
      (flatBaseWipeBitTick s).2++(execute flatBaseMixedTick n (.wipe (flatBaseWipeBitTick s).1)).2)=_
    rw [ih]

def flatBaseMixedSeedBudget (N : Nat) : Nat := 2*(2*N+4)+1

def flatBaseMixedWipeCap (N : Nat) : Nat := max (N+4) (2*N+2)

/-- A conservative single bound for seed, every scanned digit, the
sentinel, actual product copy on the original output, and cleanup. -/
def flatBaseMixedPhysicalBudget (X Y : Nat) : Nat :=
  let N := X+Y
  flatBaseMixedSeedBudget N + Y*flatBaseMixedRowBudget N Y + 1 + (3*N+4+1) + (flatBaseMixedWipeCap N+1)

structure FlatBaseMixedInput (s : FlatBaseBitBank) (xs ys : List Bool) : Prop where
  left : WordBitView (flatBaseCell s 0) ⟨[],xs⟩
  right : WordBitView (flatBaseCell s 1) ⟨[],ys⟩
  product : WordBitView (flatBaseCell s 2) ⟨[],[]⟩
  acc : WordBitView (flatBaseCell s 3) ⟨[],[]⟩
  ruler : WordBitView (flatBaseCell s 4) ⟨[],[]⟩
  delay : WordBitView (flatBaseCell s 5) ⟨[],[]⟩

theorem mountedToomFlatBaseMixedSeed (s : FlatBaseBitBank) (xs ys : List Bool) (V : FlatBaseMixedInput s xs ys) :
    ∃ t, ChargedSegment flatBaseMixedTick (.seed ⟨.left,s⟩) (.choose t) [] (flatBaseMixedSeedBudget (xs.length+ys.length)) ∧
      FlatBaseMixedRowsView t xs [] ys ys.length ∧ FlatBaseLaneKeep s t (fun i => i=2) := by
  obtain ⟨u,⟨ticks,H,Run⟩,Phase,X,Y,A,R,L,S,D,O,U,K⟩ :=
    mountedToomFlatBaseSeedBits ⟨.left,s⟩ xs ys rfl V.left V.right V.acc V.ruler
  have Done : mixedSeedDone u=true := by unfold mixedSeedDone; rw [Phase]
  obtain ⟨m,M,E⟩ := toomChargedRoute flatBaseSeedBitTick flatBaseMixedTick mixedSeedDone .seed
    (fun q => .choose q.board) mixedSeedIdle
    (fun ⟨p,b⟩ H => by cases p <;> first | rfl | contradiction)
    (fun ⟨p,b⟩ H => by cases p <;> first | rfl | contradiction) Run Done
  have Zero : flatBaseMixedAcc xs [] ys.length = List.replicate (xs.length+ys.length+1) false := by
    unfold flatBaseMixedAcc
    rw [show represented id ([] : List Bool)=0 from rfl,Nat.mul_zero,mixedCanonicalZero]
  refine ⟨u.board,⟨m,?_,E⟩,⟨X,Y,?_,R,?_⟩,⟨L,S,D,?_,K⟩⟩
  · unfold flatBaseMixedSeedBudget
    omega
  · rw [Zero]; exact A
  · rw [U]; exact V.delay
  · intro j J
    subst j
    exact O

structure FlatBaseMixedPhysicalReceipt (s : FlatBaseBitBank) (xs ys : List Bool)
    (t : FlatBaseWipeSweep) : Prop where
  run : ChargedSegment flatBaseMixedTick (.seed ⟨.left,s⟩) (.wipe ⟨.ready,t⟩) []
    (flatBaseMixedPhysicalBudget xs.length ys.length)
  left : WordBitView (flatBaseCell t.board 0) ⟨[],xs⟩
  right : WordBitView (flatBaseCell t.board 1) ⟨[],ys⟩
  product : WordBitView (flatBaseCell t.board 2) ⟨[],flatBaseMixedProduct xs ys⟩
  value : represented id (flatBaseMixedProduct xs ys)=represented id xs*represented id ys
  clean : FlatBaseWipeBitView t.board ys
  ready : flatBaseWipeSweepDone t=true
  keep : FlatBaseLaneKeep s t.board (fun _ => False)

/-- Actual generic fixed-width start-to-ready mounted base
multiplication; no extra right word, arithmetic oracle, or head reset.
Both operands are physically rewound, the three work pairs are clear,
and the archived stack has not yet been popped. -/
theorem mountedToomFlatBaseMixedPhysical (s : FlatBaseBitBank) (xs ys : List Bool)
    (V : FlatBaseMixedInput s xs ys) :
    ∃ t, FlatBaseMixedPhysicalReceipt s xs ys t := by
  let N := xs.length+ys.length
  let bits := flatBaseMixedProduct xs ys
  let cap := flatBaseMixedWipeCap N
  let r := List.replicate N true
  let d := List.replicate ys.length true
  have Len : bits.length=N := canonicalBits_length _ _
  obtain ⟨seed,Seed,SV,SK⟩ := mountedToomFlatBaseMixedSeed s xs ys V
  have F : ([] : List Bool).length+(ys++[]).length≤ys.length := by simp
  obtain ⟨rows,Rows,RV,RK⟩ := mountedToomFlatBaseMixedInterval seed xs [] ys [] ys.length F
    (by simpa only [List.append_nil] using SV)
  rw [List.nil_append] at RV
  have O : WordBitView (flatBaseCell rows 2) ⟨[],[]⟩ := by
    rw [RK.cells 2 (Or.inl rfl),SK.cells 2 rfl]
    exact V.product
  have Blank : (flatBaseCell rows 1 false).current=false := RV.right.current false
  have Gate : ChargedSegment flatBaseMixedTick (.choose rows) (.copy ⟨.copy,rows⟩) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,flatBaseMixedTick,Blank,Bool.false_eq_true,ite_false,List.nil_append]⟩
  have A : WordBitView (flatBaseCell rows 3) ⟨[],bits++[false]⟩ := by
    rw [← flatBaseMixedReadbackBits]; exact RV.acc
  obtain ⟨afterCopy,C,CA,CR,CP,CK⟩ := flatBaseCopyBitRun rows bits [false] A
    (by rw [Len]; exact RV.ruler) O
  have Copy := mixedCopyRoute rows afterCopy _ C
  have DA : WordBitView (flatBaseCell afterCopy 5) ⟨[],d⟩ := by
    rw [CK.cells 5 (by unfold flatBaseCopyStable; decide)]; exact RV.delay
  have YA : WordBitView (flatBaseCell afterCopy 1) ⟨ys.reverse,[]⟩ := by
    rw [CK.cells 1 (by unfold flatBaseCopyStable; decide)]; exact RV.right
  have CapA : eraseCost bits.reverse [false]≤cap := by
    have H : N+4≤cap := Nat.le_max_left _ _
    simp only [eraseCost,List.length_reverse,List.length_cons,List.length_nil,Nat.zero_add,Len]
    omega
  have CapR : eraseCost [] r≤cap := by
    change 0+2*r.length+2≤cap
    rw [show r.length=N from List.length_replicate]
    have H : 2*N+2≤cap := Nat.le_max_right _ _
    omega
  have CapD : eraseCost [] d≤cap := by
    simp only [d,eraseCost,List.length_nil,List.length_replicate,Nat.zero_add]
    have K : 2*N+2≤cap := Nat.le_max_right _ _
    unfold N at K
    omega
  have CapY : ys.length+2≤cap := by
    have K : 2*N+2≤cap := Nat.le_max_right _ _
    unfold N at K
    omega
  obtain ⟨t,⟨j,J,Z⟩,Clean,Keep,Ready⟩ := flatBaseWipeBitRun afterCopy bits.reverse [false] r d ys cap
    CapA CapR CapD CapY CA (by rw [Len] at CR; exact CR) DA YA
  have Wipe : ChargedSegment flatBaseMixedTick (.wipe (flatBaseWipeStart afterCopy)) (.wipe ⟨.ready,t⟩) [] (cap+1) :=
    ⟨j,J,by rw [mixedWipeLift,Z]⟩
  obtain ⟨m,M,E⟩ := ((((Seed.join Rows).join Gate).join Copy).join Wipe)
  have LX : WordBitView (flatBaseCell t.board 0) ⟨[],xs⟩ := by
    rw [Keep.cells 0 (Or.inl rfl),CK.cells 0 (by unfold flatBaseCopyStable; decide)]
    exact RV.left
  have PX : WordBitView (flatBaseCell t.board 2) ⟨[],bits⟩ := by
    rw [Keep.cells 2 (Or.inr rfl)]
    exact CP
  have Value : represented id bits=represented id xs*represented id ys :=
    mixedCanonicalValue _ _ (mixedPrefixFits xs ys ys.length (Nat.le_refl _))
  have K₀ := SK.mono (q := fun _ => False) (by intro _ H; contradiction)
  have K₁ := RK.mono (q := fun _ => False) (by intro _ H; contradiction)
  have K₂ := CK.mono (q := fun _ => False) (by intro _ H; contradiction)
  have K₃ := Keep.mono (q := fun _ => False) (by intro _ H; contradiction)
  refine ⟨t,⟨⟨m,?_,E⟩,LX,Clean.right,PX,Value,Clean,Ready,((K₀.trans K₁).trans K₂).trans K₃⟩⟩
  rw [Len] at M
  exact M

def flatBaseMixedCutoffBoard (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) : FlatBaseBitBank :=
  ⟨s.layout,s.bank,s.stack,s.depth⟩

private def mixedReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (live : SchoolbookProductState) : ToomFlatState B 2 :=
  let enter := (mountedToomRoleBase B 2).enter (flatCutoffPorts h ⟨[],xs⟩) h.layout h.stack
  ⟨.base {enter with live:=live},marks⟩

def flatBaseMixedReadyRef {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) : ToomFlatState B 2 :=
  mixedReference h marks xs
    (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩)

private def mixedRefDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private theorem mixedRefIdle (s : SchoolbookProductState) (H : mixedRefDone s=true) :
    schoolbookProductTick s=(s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem mixedRefAdvance {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (s : SchoolbookProductState) (N : mixedRefDone s=false) :
    toomFlatTick (by decide : 0 < 2) (mixedReference h marks xs s) =
      let q := schoolbookProductTick s
      (mixedReference h marks xs q.1,q.2) := by
  cases s <;> first | rfl | contradiction

private theorem mixedReferencePrefix {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (n : Nat) (s stop : SchoolbookProductState)
    (E : execute schoolbookProductTick n s=(stop,[])) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (mixedReference h marks xs s) (mixedReference h marks xs stop) [] n := by
  induction n generalizing s with
  | zero =>
    have H : s=stop := congrArg Prod.fst E
    subst stop
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    cases D : mixedRefDone s
    · have H := congrArg Prod.fst E
      have O := congrArg Prod.snd E
      rw [execute.eq_2] at H O
      have T : execute schoolbookProductTick n (schoolbookProductTick s).1=(stop,[]) :=
        Prod.ext H (List.append_eq_nil_iff.mp O).2
      obtain ⟨m,M,F⟩ := ih _ T
      refine ⟨m+1,by omega,?_⟩
      rw [show m+1=Nat.succ m by omega,execute.eq_2,mixedRefAdvance h marks xs s D]
      change ((execute (toomFlatTick (by decide : 0 < 2)) m
        (mixedReference h marks xs (schoolbookProductTick s).1)).1,
        (schoolbookProductTick s).2++(execute (toomFlatTick (by decide : 0 < 2)) m
          (mixedReference h marks xs (schoolbookProductTick s).1)).2)=_
      rw [F,(List.append_eq_nil_iff.mp O).1]
      rfl
    · have K (m : Nat) : execute schoolbookProductTick m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m hm => simp only [execute.eq_2,mixedRefIdle _ D,hm,List.nil_append]
      have J : s=stop := congrArg Prod.fst ((K (n+1)).symm.trans E)
      subst stop
      exact ⟨0,by omega,rfl⟩

theorem flatBaseMixedReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) (Loan : h.bank.2=toomRoleBlankLoans 2)
    (R : h.right=⟨[],ys⟩) (O : h.product=⟨[],[]⟩) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      ⟨flatCutoffHeir (by decide : 0 < 2) h ⟨[],xs⟩ true,marks⟩ (flatBaseMixedReadyRef h marks xs ys)
      [] (schoolbookBaseBudget xs.length ys.length) := by
  let src := schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩
  let stop := SchoolbookProductState.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩
  obtain ⟨n,N,E⟩ := mountedSchoolbookBase xs ys
  have L := mixedReferencePrefix h marks xs n src stop E
  have Start : mixedReference h marks xs src = ⟨flatCutoffHeir (by decide : 0 < 2) h ⟨[],xs⟩ true,marks⟩ := by
    unfold mixedReference flatCutoffHeir flatCutoffPorts
    rw [ite_eq_left rfl]
    simp only [mountedToomRoleBase]
    rw [Loan,R,O]
    rfl
  rw [Start] at L
  obtain ⟨m,M,F⟩ := L
  exact ⟨m,by omega,F⟩

/-- The selected parked work pairs and original raw triple are exactly
those of a real issued small child. This turns the literal dispatcher
view into input evidence, without adding any physical transition. -/
theorem flatBaseMixedInputFromCutoff {B : Type} (h : ToomCutoffHold B 2)
    (xs ys : List Bool) (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (Lay : s.layout=h.layout) (W : ∀ j, WordBitView (s.bank j) (flatCutoffWords h ⟨[],xs⟩ j))
    (Loan : h.bank.2=toomRoleBlankLoans 2) (R : h.right=⟨[],ys⟩) (O : h.product=⟨[],[]⟩) :
    FlatBaseMixedInput (flatBaseMixedCutoffBoard s) xs ys := by
  have X : WordBitView (s.bank (s.layout (.inl 0))) ⟨[],xs⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 0))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Y : WordBitView (s.bank (s.layout (.inl 1))) ⟨[],ys⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 1))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.right at V
    rw [R] at V
    exact V
  have P : WordBitView (s.bank (s.layout (.inl 2))) ⟨[],[]⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 2))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.product at V
    rw [O] at V
    exact V
  have B (j : Fin 3) : WordBitView (s.bank (s.layout (toomRolePark j))) ⟨[],[]⟩ := by
    rw [Lay]
    have V := W (h.layout (toomRolePark j))
    simp only [flatCutoffWords,routeToomPhysical,toomRolePark,Equiv.symm_apply_apply,Loan] at V
    exact V
  exact ⟨X,Y,P,B 0,B 1,B 2⟩

structure FlatBaseMixedCutoffReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (t : FlatBaseWipeSweep) : Prop where
  enter : flatBaseEnterSeed s=some ⟨.left,flatBaseMixedCutoffBoard s⟩
  bit : FlatBaseMixedPhysicalReceipt (flatBaseMixedCutoffBoard s) xs ys t
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    ⟨flatCutoffHeir (by decide : 0 < 2) h ⟨[],xs⟩ true,marks⟩ (flatBaseMixedReadyRef h marks xs ys)
    [] (schoolbookBaseBudget xs.length ys.length)

/-- Fully checked same-bank base-case arithmetic from actual cutoff
admission to clean child-ready. The reference is the existing complete
schoolbook child, not a second claimed fast multiplier or a pop. -/
theorem mountedToomFlatBaseMixedCutoff {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (At : s.phase=.issued true) (Lay : s.layout=h.layout)
    (W : ∀ j, WordBitView (s.bank j) (flatCutoffWords h ⟨[],xs⟩ j))
    (Loan : h.bank.2=toomRoleBlankLoans 2) (R : h.right=⟨[],ys⟩) (O : h.product=⟨[],[]⟩) :
    ∃ t, FlatBaseMixedCutoffReceipt h marks xs ys s t := by
  have V := flatBaseMixedInputFromCutoff h xs ys s Lay W Loan R O
  obtain ⟨t,P⟩ := mountedToomFlatBaseMixedPhysical _ xs ys V
  refine ⟨t,⟨?_,P,flatBaseMixedReference h marks xs ys Loan R O⟩⟩
  unfold flatBaseEnterSeed
  rw [At]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
