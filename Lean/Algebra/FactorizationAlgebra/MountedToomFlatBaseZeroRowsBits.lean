import FactorizationAlgebra.MountedToomFlatBaseDelayBits

namespace PrimeFieldTapeLedger.ReducedAddTape

structure FlatBaseZeroAddBits where
  phase : SignedBitPhase 0
  board : FlatBaseBitBank

def flatBaseZeroAddRead (s : FlatBaseZeroAddBits) : SignedBitState 0 :=
  ⟨s.phase,⟨flatBaseCell s.board 3,flatBaseCell s.board 5,flatBaseCell s.board 0⟩⟩

private def zeroAddWrite (p : SignedBitPorts BaseBitPair) (i : Fin 6) : Option BaseBitPair :=
  match i.val with | 0 => some p.sample | 3 => some p.accumulator | 5 => some p.delay | _ => none

def flatBaseZeroAddTick (s : FlatBaseZeroAddBits) : FlatBaseZeroAddBits × List Bool :=
  match s.phase with
  | .ready => (s,[])
  | _ =>
    let v := signedBitTick (flatBaseZeroAddRead s)
    (⟨v.1.phase,flatBaseInstall s.board (zeroAddWrite v.1.ports)⟩,v.2)

private def zeroAddDone (s : FlatBaseZeroAddBits) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem zeroAddReadTick (s : FlatBaseZeroAddBits) :
    flatBaseZeroAddRead (flatBaseZeroAddTick s).1=(signedBitTick (flatBaseZeroAddRead s)).1 := by
  rcases s with ⟨p,b⟩
  cases p <;> first | rfl | (unfold flatBaseZeroAddRead flatBaseZeroAddTick; simp only [flatBaseInstallCell,zeroAddWrite]; rfl)

private def zeroAddStable (i : Fin 6) : Prop := i ≠ 0 ∧ i ≠ 3 ∧ i ≠ 5

private theorem zeroAddStepKeep (s : FlatBaseZeroAddBits) :
    FlatBaseLaneKeep s.board (flatBaseZeroAddTick s).1.board zeroAddStable := by
  rcases s with ⟨p,b⟩
  cases p with
  | ready => exact FlatBaseLaneKeep.refl _ _
  | _ =>
    apply FlatBaseLaneKeep.install
    intro i H
    rcases H with ⟨H₀,H₃,H₅⟩
    fin_cases i <;> first | contradiction | rfl

private theorem zeroAddTickNoOutput (s : FlatBaseZeroAddBits) : (flatBaseZeroAddTick s).2=[] := by
  rcases s with ⟨p,b⟩
  cases p <;> rfl

private theorem zeroAddLift (n : Nat) (s : FlatBaseZeroAddBits) :
    let out := (execute flatBaseZeroAddTick n s).1
    execute signedBitTick n (flatBaseZeroAddRead s)=(flatBaseZeroAddRead out,[]) ∧
    (execute flatBaseZeroAddTick n s).2=[] ∧ FlatBaseLaneKeep s.board out.board zeroAddStable := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,FlatBaseLaneKeep.refl _ _⟩
  | succ n ih =>
    intro out
    let u := (flatBaseZeroAddTick s).1
    obtain ⟨T,E,K⟩ := ih u
    have H : signedBitTick (flatBaseZeroAddRead s)=(flatBaseZeroAddRead u,[]) :=
      Prod.ext (zeroAddReadTick s).symm rfl
    have J : flatBaseZeroAddTick s=(u,[]) := Prod.ext rfl (zeroAddTickNoOutput s)
    refine ⟨?_,?_,(zeroAddStepKeep s).trans K⟩
    · rw [execute.eq_2,H]
      change ((execute signedBitTick n (flatBaseZeroAddRead u)).1,
        []++(execute signedBitTick n (flatBaseZeroAddRead u)).2) = _
      rw [T]
      rfl
    · rw [execute.eq_2,J]
      change []++(execute flatBaseZeroAddTick n u).2=[]
      rw [E]
      rfl

inductive FlatBaseZeroRowsPhase where
  | choose | add (p : SignedBitPhase 0) | delay (p : FlatBaseDelayPhase) | copy

structure FlatBaseZeroRowsBits where
  phase : FlatBaseZeroRowsPhase
  board : FlatBaseBitBank

private def zeroChooseWrite (s : FlatBaseBitBank) : FlatBaseBitBank :=
  flatBaseInstall s (fun j => if j=1 then some (wordBitKeep (flatBaseCell s 1) .right) else none)

/-- The original occupied-zero continuation. A real occupied zero
issues coefficient zero and advances the same multiplier head; a real
blank enters copy. The true branch is not part of this continuation. -/
def flatBaseZeroRowsTick (s : FlatBaseZeroRowsBits) : FlatBaseZeroRowsBits × List Bool :=
  match s.phase with
  | .choose =>
    let y := flatBaseCell s.board 1
    if (y false).current then
      if (y true).current then (s,[])
      else (⟨.add (.scan (fixedCarryZero 0)),zeroChooseWrite s.board⟩,[])
    else (⟨.copy,s.board⟩,[])
  | .add .ready => (⟨.delay .seek,s.board⟩,[])
  | .add p =>
    let q := flatBaseZeroAddTick ⟨p,s.board⟩
    (⟨.add q.1.phase,q.1.board⟩,q.2)
  | .delay .ready => (⟨.choose,s.board⟩,[])
  | .delay p =>
    let q := flatBaseDelayTick ⟨p,s.board⟩
    (⟨.delay q.1.phase,q.1.board⟩,q.2)
  | .copy => (s,[])

private def zeroAddState (s : FlatBaseZeroAddBits) : FlatBaseZeroRowsBits := ⟨.add s.phase,s.board⟩
private def zeroDelayState (s : FlatBaseDelayBits) : FlatBaseZeroRowsBits := ⟨.delay s.phase,s.board⟩
private def zeroDelayDone (s : FlatBaseDelayBits) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem zeroAddRoute (n : Nat) (s t : FlatBaseZeroAddBits)
    (E : execute flatBaseZeroAddTick n s=(t,[])) (D : zeroAddDone t=true) :
    ChargedSegment flatBaseZeroRowsTick (zeroAddState s) ⟨.delay .seek,t.board⟩ [] (n+1) :=
  toomChargedRoute flatBaseZeroAddTick flatBaseZeroRowsTick zeroAddDone zeroAddState
    (fun p => ⟨.delay .seek,p.board⟩)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction) E D

private theorem zeroDelayRoute (j : Nat) (s t : FlatBaseBitBank)
    (E : execute flatBaseDelayTick (3*j+5) ⟨.seek,s⟩=(⟨.ready,t⟩,[])) :
    ChargedSegment flatBaseZeroRowsTick ⟨.delay .seek,s⟩ ⟨.choose,t⟩ [] (3*j+5+1) :=
  toomChargedRoute flatBaseDelayTick flatBaseZeroRowsTick zeroDelayDone zeroDelayState
    (fun p => ⟨.choose,p.board⟩)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; rcases a with ⟨p,u⟩; cases p <;> first | rfl | contradiction) E rfl

private def zeroSeen (j : Nat) : List Bool := true::List.replicate (j-1) false
private def zeroAcc (xs : List Bool) (Y : Nat) : List Bool :=
  canonicalBits (xs.length+Y+1) (represented id xs)
private def zeroRowStable (i : Fin 6) : Prop := i=2 ∨ i=4

structure FlatBaseZeroRowsView (s : FlatBaseBitBank) (xs : List Bool) (Y j remaining : Nat) : Prop where
  left : WordBitView (flatBaseCell s 0) ⟨[],xs⟩
  right : WordBitView (flatBaseCell s 1) ⟨(zeroSeen j).reverse,List.replicate remaining false⟩
  acc : WordBitView (flatBaseCell s 3) ⟨[],zeroAcc xs Y⟩
  ruler : WordBitView (flatBaseCell s 4) ⟨[],List.replicate (xs.length+Y) true⟩
  delay : WordBitView (flatBaseCell s 5) ⟨[],List.replicate j true⟩

private theorem zeroSeenLength (j : Nat) (J : 0 < j) : (zeroSeen j).length=j := by
  simp only [zeroSeen,List.length_cons,List.length_replicate]
  omega

private theorem zeroSeenSucc (j : Nat) (J : 0 < j) : zeroSeen (j+1)=zeroSeen j++[false] := by
  unfold zeroSeen
  rw [show j+1-1=j from by omega,show j=(j-1)+1 by omega,List.replicate_succ']
  rfl

private theorem zeroCanonRead (n v : Nat) (F : v < 2^n) :
    represented id (canonicalBits n v)=v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read n v 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem zeroCanonSigned (n v : Nat) (F : v < 2^n) :
    signedWordValue (canonicalBits (n+1) v)=(v:Int) := by
  have E := zeroCanonRead (n+1) v (F.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)))
  have L := canonicalBits_length (n+1) v
  have Z : (v : Int) < (2:Int)^n := by exact_mod_cast F
  change (if (represented id (canonicalBits (n+1) v) : Int) < (2:Int)^((canonicalBits (n+1) v).length-1)
    then (represented id (canonicalBits (n+1) v) : Int)
    else (represented id (canonicalBits (n+1) v) : Int) - (2:Int)^(canonicalBits (n+1) v).length) = _
  rw [L,E,Nat.add_sub_cancel]
  exact ite_eq_left Z

private theorem zeroCanonUnique (n v : Nat) (F : v < 2^n) (bits : List Bool) (L : bits.length=n+1)
    (H : signedWordValue bits=(v:Int)) : bits=canonicalBits (n+1) v := by
  have P : 0 ≤ signedWordValue bits := by rw [H]; exact Int.natCast_nonneg _
  have E : represented id bits=v := by exact_mod_cast (signedWordNonnegative bits P).symm.trans H
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [E,zeroCanonRead (n+1) v (F.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)))]

def flatBaseZeroRowPhysicalBudget (n j : Nat) : Nat := 1+(2*(2*(n+1)+2)+1)+(3*j+5+1)

def flatBaseZeroRowReferenceBudget (n j : Nat) : Nat := 2*n+2*j+10

/-- One complete actual occupied-zero row, with the original accumulator
value, original raw output pair and resumed next choose. -/
theorem mountedToomFlatBaseZeroRow (s : FlatBaseBitBank) (xs : List Bool) (Y j remaining : Nat)
    (J : 0 < j) (Fit : j+(remaining+1)=Y) (V : FlatBaseZeroRowsView s xs Y j (remaining+1)) :
    ∃ t, ChargedSegment flatBaseZeroRowsTick ⟨.choose,s⟩ ⟨.choose,t⟩ []
      (flatBaseZeroRowPhysicalBudget (xs.length+Y) j) ∧
      FlatBaseZeroRowsView t xs Y (j+1) remaining ∧ FlatBaseLaneKeep s t zeroRowStable := by
  let n := xs.length+Y
  let a := zeroChooseWrite s
  let start : FlatBaseZeroAddBits := ⟨.scan (fixedCarryZero 0),a⟩
  have R : WordBitView (flatBaseCell s 1) ⟨(zeroSeen j).reverse,false::List.replicate remaining false⟩ := V.right
  have R₀ : (flatBaseCell s 1 false).current=true := R.current false
  have R₁ : (flatBaseCell s 1 true).current=false := R.current true
  have Gate : flatBaseZeroRowsTick ⟨.choose,s⟩=(zeroAddState start,[]) := by
    simp only [flatBaseZeroRowsTick,R₀,R₁,ite_true,Bool.false_eq_true,ite_false]
    rfl
  have Choose : ChargedSegment flatBaseZeroRowsTick ⟨.choose,s⟩ (zeroAddState start) [] 1 :=
    ⟨1,by decide,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  have K : FlatBaseLaneKeep s a (fun i => i≠1) :=
    FlatBaseLaneKeep.install s _ _ (fun j N => ite_eq_right N)
  have Input : SignedBitView (flatBaseZeroAddRead start)
      (fixedContributionInput 0 (zeroAcc xs Y) (List.replicate j true) xs) := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (flatBaseCell a 3) _
      rw [K.cells 3 (by decide)]
      exact V.acc
    · change WordBitView (flatBaseCell a 5) _
      rw [K.cells 5 (by decide)]
      exact V.delay
    · change WordBitView (flatBaseCell a 0) _
      rw [K.cells 0 (by decide)]
      exact V.left
  have Right : WordBitView (flatBaseCell a 1) ⟨(zeroSeen (j+1)).reverse,List.replicate remaining false⟩ := by
    have B : flatBaseCell a 1=wordBitKeep (flatBaseCell s 1) .right := by
      unfold a zeroChooseWrite
      rw [flatBaseInstallCell]
      rfl
    rw [B,zeroSeenSucc j J,List.reverse_append]
    exact wordBitView_gather _ _ _ _ R
  let acc := zeroAcc xs Y
  let v := represented id xs
  have F : v<2^n :=
    (represented_lt id xs).trans_le (Nat.pow_le_pow_right (by decide) (by change xs.length ≤ xs.length+Y; omega))
  have Len : acc.length=n+1 := canonicalBits_length _ _
  have P : 0 < acc.length := by rw [Len]; omega
  have Q : (List.replicate j true).length+xs.length ≤ acc.length := by
    rw [List.length_replicate,Len]; change j+xs.length ≤ xs.length+Y+1; omega
  have Value : signedWordValue acc+0*(represented id xs:Int)*2^(List.replicate j true).length=(v:Int) := by
    rw [Int.zero_mul,Int.zero_mul,Int.add_zero]
    exact zeroCanonSigned n v F
  have Low : -((2:Int)^(acc.length-1)) ≤
      signedWordValue acc+0*(represented id xs:Int)*2^(List.replicate j true).length := by
    rw [Value]
    have Z : 0 ≤ (2:Int)^(acc.length-1) := by positivity
    exact (by omega : -((2:Int)^(acc.length-1)) ≤ 0).trans (Int.natCast_nonneg _)
  have High : signedWordValue acc+0*(represented id xs:Int)*2^(List.replicate j true).length <
      (2:Int)^(acc.length-1) := by
    rw [Value,Len,Nat.add_sub_cancel]
    exact_mod_cast F
  obtain ⟨res,ResL,ResV,Run⟩ := mountedSignedContribution 0 acc (List.replicate j true) xs P Q Low High
  obtain ⟨m,z,M,Z,End⟩ := signedBitExecute _ _ _ _ Input Run
  let u := (execute flatBaseZeroAddTick m start).1
  obtain ⟨T,E,BK⟩ := zeroAddLift m start
  rw [Z] at T
  have G : z=flatBaseZeroAddRead u := congrArg Prod.fst T
  rw [G] at End
  rw [Len] at M ResL
  rw [Value] at ResV
  have Result : res=acc := zeroCanonUnique n v F res ResL ResV
  have Phase : u.phase=.ready := End.phase
  have Done : zeroAddDone u=true := by unfold zeroAddDone; rw [Phase]
  obtain ⟨w,W,WR⟩ := zeroAddRoute m start u (Prod.ext rfl E) Done
  have AddRun : ChargedSegment flatBaseZeroRowsTick (zeroAddState start) ⟨.delay .seek,u.board⟩
      [] (2*(2*(n+1)+2)+1) := ⟨w,by omega,WR⟩
  obtain ⟨t,DE,DV,DK⟩ := mountedToomFlatBaseDelayBits u.board j End.delay
  have Out := (Choose.join AddRun).join (zeroDelayRoute j u.board t DE)
  have Final : FlatBaseZeroRowsView t xs Y (j+1) remaining := by
    refine ⟨?_,?_,?_,?_,DV⟩
    · rw [DK.cells 0 (by decide)]; exact End.sample
    · rw [DK.cells 1 (by decide),BK.cells 1 (by unfold zeroAddStable; decide)]; exact Right
    · rw [DK.cells 3 (by decide)]
      have H := End.accumulator
      change WordBitView (flatBaseCell u.board 3) ⟨[],res⟩ at H
      rw [Result] at H
      exact H
    · rw [DK.cells 4 (by decide),BK.cells 4 (by unfold zeroAddStable; decide),K.cells 4 (by decide)]; exact V.ruler
  have K₀ := K.mono (q := zeroRowStable) (by intro i Hi; rcases Hi with H|H <;> subst i <;> decide)
  have K₁ := BK.mono (q := zeroRowStable) (by
    intro i Hi
    rcases Hi with H|H <;> subst i <;> unfold zeroAddStable <;> decide)
  have K₂ := DK.mono (q := zeroRowStable) (by intro i Hi; rcases Hi with H|H <;> subst i <;> decide)
  exact ⟨t,Out,Final,(K₀.trans K₁).trans K₂⟩


def flatBaseZeroRowsPhysicalSuffix (n j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => flatBaseZeroRowPhysicalBudget n j + flatBaseZeroRowsPhysicalSuffix n (j+1) k

def flatBaseZeroRowsReferenceSuffix (n j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => flatBaseZeroRowReferenceBudget n j + flatBaseZeroRowsReferenceSuffix n (j+1) k

/-- Finite repetition on the same six physical roles: every occupied
zero is consumed by the real controller, not skipped via its value. -/
theorem mountedToomFlatBaseZeroRowsSuffix (s : FlatBaseBitBank) (xs : List Bool) (Y j remaining : Nat)
    (J : 0 < j) (Fit : j+remaining=Y) (V : FlatBaseZeroRowsView s xs Y j remaining) :
    ∃ t, ChargedSegment flatBaseZeroRowsTick ⟨.choose,s⟩ ⟨.choose,t⟩ []
      (flatBaseZeroRowsPhysicalSuffix (xs.length+Y) j remaining) ∧
      FlatBaseZeroRowsView t xs Y (j+remaining) 0 ∧ FlatBaseLaneKeep s t zeroRowStable := by
  induction remaining generalizing s j with
  | zero => exact ⟨s,⟨0,Nat.zero_le _,rfl⟩,V,FlatBaseLaneKeep.refl _ _⟩
  | succ k ih =>
    obtain ⟨u,T,U,K⟩ := mountedToomFlatBaseZeroRow s xs Y j k J Fit V
    obtain ⟨v,R,S,L⟩ := ih u (j+1) (by omega) (by omega) U
    have E : j+1+k=j+(k+1) := by omega
    rw [E] at S
    exact ⟨v,T.join R,S,K.trans L⟩

private def zeroRef {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (live : SchoolbookProductState) : ToomFlatState B 2 :=
  let s := (mountedToomRoleBase B 2).enter (flatCutoffPorts h left) h.layout h.stack
  ⟨.base {s with live := live},marks⟩

private def zeroRefDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private theorem zeroRefTick {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (s : SchoolbookProductState) (N : zeroRefDone s=false) :
    toomFlatTick (by decide : 0 < 2) (zeroRef h left marks s) =
      let z := schoolbookProductTick s
      (zeroRef h left marks z.1,z.2) := by
  cases s <;> first | rfl | contradiction

private theorem zeroRefLift {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (n : Nat) (s t : SchoolbookProductState) (E : execute schoolbookProductTick n s=(t,[]))
    (N : zeroRefDone t=false) :
    execute (toomFlatTick (by decide : 0 < 2)) n (zeroRef h left marks s)=(zeroRef h left marks t,[]) := by
  induction n generalizing s with
  | zero =>
    have H : s=t := congrArg Prod.fst E
    subst t
    rfl
  | succ n ih =>
    have P : zeroRefDone s=false := by
      cases s <;> try rfl
      rename_i p
      have K (m : Nat) : execute schoolbookProductTick m (.ready p) = (.ready p,[]) := by
        induction m with
        | zero => rfl
        | succ m hm => simp only [execute.eq_2,schoolbookProductTick,hm,List.nil_append]
      have J : SchoolbookProductState.ready p=t := congrArg Prod.fst ((K (n+1)).symm.trans E)
      rw [← J] at N
      contradiction
    have H := congrArg Prod.fst E
    have J := congrArg Prod.snd E
    rw [execute.eq_2] at H J
    have T : execute schoolbookProductTick n (schoolbookProductTick s).1=(t,[]) :=
      Prod.ext H (List.append_eq_nil_iff.mp J).2
    rw [execute.eq_2,zeroRefTick h left marks s P]
    change ((execute (toomFlatTick (by decide : 0 < 2)) n (zeroRef h left marks (schoolbookProductTick s).1)).1,
      (schoolbookProductTick s).2++
        (execute (toomFlatTick (by decide : 0 < 2)) n (zeroRef h left marks (schoolbookProductTick s).1)).2) = _
    rw [ih _ T,(List.append_eq_nil_iff.mp J).1]
    rfl

private theorem zeroRepValue (j : Nat) : represented id (List.replicate j false)=0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ,represented,ih,bitN]

private theorem zeroSeenValue (j : Nat) : represented id (zeroSeen j)=1 := by
  simp [zeroSeen,represented,zeroRepValue,bitN]

private def zeroRowChoose (xs : List Bool) (Y j remaining : Nat) : SchoolbookProductState :=
  .choose ⟨[],xs⟩ ⟨(zeroSeen j).reverse,List.replicate remaining false⟩ ⟨[],zeroAcc xs Y⟩
    ⟨[],List.replicate (xs.length+Y) true⟩ ⟨[],List.replicate j true⟩ ⟨[],[]⟩

private theorem zeroRowWordReference (xs : List Bool) (Y j remaining : Nat)
    (J : 0 < j) (Fit : j+(remaining+1)=Y) :
    ChargedSegment schoolbookProductTick (zeroRowChoose xs Y j (remaining+1)) (zeroRowChoose xs Y (j+1) remaining)
      [] (flatBaseZeroRowReferenceBudget (xs.length+Y) j) := by
  have K : (zeroSeen j).length+(false::List.replicate remaining false).length=Y := by
    rw [zeroSeenLength j J,List.length_cons,List.length_replicate]
    exact Fit
  have R := mountedSchoolbookRow xs (zeroSeen j) (List.replicate remaining false) false Y ⟨[],[]⟩ K
  rw [← zeroSeenSucc j J] at R
  change ChargedSegment schoolbookProductTick
    (.choose ⟨[],xs⟩ ⟨(zeroSeen j).reverse,false::List.replicate remaining false⟩
      ⟨[],canonicalBits (xs.length+Y+1) (represented id xs * represented id (zeroSeen j))⟩
      ⟨[],List.replicate (xs.length+Y) true⟩ ⟨[],List.replicate (zeroSeen j).length true⟩ ⟨[],[]⟩)
    (.choose ⟨[],xs⟩ ⟨(zeroSeen (j+1)).reverse,List.replicate remaining false⟩
      ⟨[],canonicalBits (xs.length+Y+1) (represented id xs * represented id (zeroSeen (j+1)))⟩
      ⟨[],List.replicate (xs.length+Y) true⟩ ⟨[],List.replicate (zeroSeen (j+1)).length true⟩ ⟨[],[]⟩)
    [] (2*(xs.length+Y)+2*(zeroSeen j).length+10) at R
  rw [zeroSeenLength j J,zeroSeenLength (j+1) (by omega),zeroSeenValue j,zeroSeenValue (j+1),Nat.mul_one] at R
  exact R

private theorem zeroRowsWordReference (xs : List Bool) (Y j remaining : Nat)
    (J : 0 < j) (Fit : j+remaining=Y) :
    ChargedSegment schoolbookProductTick (zeroRowChoose xs Y j remaining) (zeroRowChoose xs Y (j+remaining) 0)
      [] (flatBaseZeroRowsReferenceSuffix (xs.length+Y) j remaining) := by
  induction remaining generalizing j with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ k ih =>
    have A := zeroRowWordReference xs Y j k J Fit
    have B := ih (j+1) (by omega) (by omega)
    rw [show j+1+k=j+(k+1) by omega] at B
    exact A.join B

private def zeroCopy (xs : List Bool) (Y : Nat) : SchoolbookProductState :=
  .copy ⟨.copy,⟨[],zeroAcc xs Y⟩,⟨[],List.replicate (xs.length+Y) true⟩,⟨[],[]⟩⟩
    ⟨[],xs⟩ ⟨(zeroSeen Y).reverse,[]⟩ ⟨[],List.replicate Y true⟩

def flatBaseZeroRowsCopyRef {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit) (xs : List Bool)
    (remaining : Nat) : ToomFlatState B 2 :=
  zeroRef h ⟨[],xs⟩ marks (zeroCopy xs (remaining+1))

def flatBaseZeroRowsPhysicalBudget (X remaining : Nat) : Nat :=
  flatBaseZeroRowsPhysicalSuffix (X+(remaining+1)) 1 remaining+1

def flatBaseZeroRowsReferenceBudget (X remaining : Nat) : Nat :=
  flatBaseZeroRowsReferenceSuffix (X+(remaining+1)) 1 remaining+1

theorem flatBaseZeroRowsCopyReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatBaseFirstRowRef h marks xs (List.replicate remaining false))
      (flatBaseZeroRowsCopyRef h marks xs remaining) [] (flatBaseZeroRowsReferenceBudget xs.length remaining) := by
  let Y := remaining+1
  have F : 1+remaining=Y := by omega
  have A := zeroRowsWordReference xs Y 1 remaining (by decide) F
  rw [F] at A
  have C : ChargedSegment schoolbookProductTick (zeroRowChoose xs Y Y 0) (zeroCopy xs Y) [] 1 :=
    ⟨1,by omega,rfl⟩
  obtain ⟨m,M,E⟩ := A.join C
  have Z := zeroRefLift h ⟨[],xs⟩ marks m (zeroRowChoose xs Y 1 remaining) (zeroCopy xs Y) E rfl
  have H : flatBaseFirstRowRef h marks xs (List.replicate remaining false) =
      zeroRef h ⟨[],xs⟩ marks (zeroRowChoose xs Y 1 remaining) := by
    simp only [flatBaseFirstRowRef,List.length_cons,List.length_replicate]
    rfl
  rw [H]
  exact ⟨m,M,Z⟩

structure FlatBaseZeroRowsCopyReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (input output : FlatBaseBitBank) : Prop where
  rows : ChargedSegment flatBaseZeroRowsTick ⟨.choose,input⟩ ⟨.copy,output⟩ []
    (flatBaseZeroRowsPhysicalBudget xs.length remaining)
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatBaseFirstRowRef h marks xs (List.replicate remaining false))
    (flatBaseZeroRowsCopyRef h marks xs remaining) [] (flatBaseZeroRowsReferenceBudget xs.length remaining)
  keep : FlatBaseLaneKeep input output zeroRowStable
  words : FlatBaseZeroRowsView output xs (remaining+1) (remaining+1) 0
  blank : (flatBaseCell output 1 false).current=false
  outputBlank : WordBitView (flatBaseCell output 2) ⟨[],[]⟩

/-- Continue the exact first-row receipt, consume every remaining
occupied zero, and execute only the blank-sentinel gate into copy.
There are no readback, erasure or frame-return ticks here. -/
theorem mountedToomFlatBaseZeroRowsCopy {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (start : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (first : FlatBaseFirstRowTrace)
    (A : FlatBaseFirstRowReceipt h marks xs (List.replicate remaining false) start first) :
    ∃ out, FlatBaseZeroRowsCopyReceipt h marks xs remaining first.after out := by
  let Y := remaining+1
  have E : (true::List.replicate remaining false).length=Y := by simp [Y]
  have V : FlatBaseZeroRowsView first.after xs Y 1 remaining := by
    have X := A.accumulator
    have R := A.rulerView
    rw [E] at X R
    exact ⟨A.leftView,A.rightView,X,R,A.delayView⟩
  obtain ⟨out,S,T,K⟩ := mountedToomFlatBaseZeroRowsSuffix first.after xs Y 1 remaining (by decide) (by omega) V
  have F : 1+remaining=Y := by omega
  rw [F] at T
  have Blank : (flatBaseCell out 1 false).current=false := T.right.current false
  have G : flatBaseZeroRowsTick ⟨.choose,out⟩=(⟨.copy,out⟩,[]) := by
    simp only [flatBaseZeroRowsTick,Blank,Bool.false_eq_true,ite_false]
  have Gate : ChargedSegment flatBaseZeroRowsTick ⟨.choose,out⟩ ⟨.copy,out⟩ [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,G,List.nil_append]⟩
  have P : WordBitView (flatBaseCell out 2) ⟨[],[]⟩ := by
    rw [K.cells 2 (Or.inl rfl)]
    exact A.outputView
  exact ⟨out,⟨S.join Gate,flatBaseZeroRowsCopyReference h marks xs remaining,K,T,Blank,P⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
