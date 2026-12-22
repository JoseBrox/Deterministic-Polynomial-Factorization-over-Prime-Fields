import FactorizationAlgebra.MountedToomFlatRootQuotientBits

namespace PrimeFieldTapeLedger.ReducedAddTape

structure FlatReciprocalWipeBoard (k : Nat) where
  phase : FlatBaseWipeLanePhase
  board : FlatAttachedRadixState k (FlatRootReciprocalLane k)

private def firstProductWipeLane {k : Nat} (s : FlatReciprocalWipeBoard k) : FlatBaseWipeLane :=
  ⟨s.phase,s.board.bank (.inr 4)⟩

private def firstProductWipeInstall {k : Nat} (s : FlatReciprocalWipeBoard k) (t : FlatBaseWipeLane) :
    FlatReciprocalWipeBoard k :=
  let bank (j : FlatRootReciprocalLane k) := if j=Sum.inr 4 then t.pair else s.board.bank j
  ⟨t.phase,{s.board with bank := bank}⟩

/-- Only the original first temporary product is moved or erased.
No other pair, including the quotient and the raw root product,
belongs to this local wipe. -/
def flatReciprocalWipeBoardTick {k : Nat} (s : FlatReciprocalWipeBoard k) :
    FlatReciprocalWipeBoard k × List Bool :=
  match s.phase with
  | .ready => (s,[])
  | _ => let t := flatBaseWipeLaneTick (firstProductWipeLane s)
         (firstProductWipeInstall s t.1,t.2)

private theorem flatReciprocalWipeProjection {k : Nat} (s : FlatReciprocalWipeBoard k) :
    let t := flatReciprocalWipeBoardTick s
    (firstProductWipeLane t.1,t.2)=flatBaseWipeLaneTick (firstProductWipeLane s) := by
  rcases s with ⟨p,b⟩
  cases p <;> rfl

private theorem flatReciprocalWipeSim {k : Nat} (n : Nat) (s : FlatReciprocalWipeBoard k) :
    let t := execute flatReciprocalWipeBoardTick n s
    (firstProductWipeLane t.1,t.2)=execute flatBaseWipeLaneTick n (firstProductWipeLane s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have M := flatReciprocalWipeProjection s
    have E := ih (flatReciprocalWipeBoardTick s).1
    rw [execute.eq_2,execute.eq_2]
    have X := congrArg Prod.fst M
    have Y := congrArg Prod.snd M
    dsimp only at E ⊢
    rw [Y,← X]
    have U := congrArg Prod.fst E
    have V := congrArg Prod.snd E
    exact Prod.ext U (congrArg (List.append (flatBaseWipeLaneTick (firstProductWipeLane s)).2) V)

structure FlatReciprocalWipeKeep {k : Nat} (s t : FlatReciprocalWipeBoard k) : Prop where
  stack : t.board.stack=s.board.stack
  depth : t.board.depth=s.board.depth
  other : ∀ j, j≠.inr 4 → t.board.bank j=s.board.bank j

private theorem flatReciprocalWipeKeepRun {k : Nat} (n : Nat) (s : FlatReciprocalWipeBoard k) :
    FlatReciprocalWipeKeep s (execute flatReciprocalWipeBoardTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have A : FlatReciprocalWipeKeep s (flatReciprocalWipeBoardTick s).1 := by
      rcases s with ⟨p,b⟩
      cases p <;> refine ⟨rfl,rfl,fun j N => ?_⟩ <;>
        first | rfl | simp [flatReciprocalWipeBoardTick,firstProductWipeInstall,N]
    have B := ih (flatReciprocalWipeBoardTick s).1
    exact ⟨B.stack.trans A.stack,B.depth.trans A.depth,fun j N => (B.other j N).trans (A.other j N)⟩

theorem flatReciprocalWipeExecute {k : Nat} (s : FlatAttachedRadixState k (FlatRootReciprocalLane k))
    (z : List Bool) (X : WordBitView (s.bank (.inr 4)) ⟨z.reverse,[]⟩) :
    ∃ t, execute flatReciprocalWipeBoardTick (z.length+2) ⟨.gather,s⟩=(t,[]) ∧
      t.phase=.ready ∧ WordBitView (t.board.bank (.inr 4)) ⟨[],[]⟩ ∧ FlatReciprocalWipeKeep ⟨.gather,s⟩ t := by
  let start : FlatReciprocalWipeBoard k := ⟨.gather,s⟩
  let t := (execute flatReciprocalWipeBoardTick (z.length+2) start).1
  obtain ⟨r,E,R⟩ := flatBaseWipeEraseRun (s.bank (.inr 4)) z.reverse [] X
  simp only [eraseCost,List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero] at E
  have F := flatReciprocalWipeSim (z.length+2) start
  change (firstProductWipeLane t,(execute flatReciprocalWipeBoardTick (z.length+2) start).2)=
    execute flatBaseWipeLaneTick (z.length+2) ⟨.gather,s.bank (.inr 4)⟩ at F
  rw [E] at F
  have P : firstProductWipeLane t=⟨.ready,r⟩ := congrArg Prod.fst F
  have O : (execute flatReciprocalWipeBoardTick (z.length+2) start).2=[] := congrArg Prod.snd F
  have L : t.board.bank (.inr 4)=r := congrArg FlatBaseWipeLane.pair P
  exact ⟨t,Prod.ext rfl O,congrArg FlatBaseWipeLane.phase P,by rw [L]; exact R,flatReciprocalWipeKeepRun _ _⟩

private def reciprocalTrialWire {k : Nat} (i : Fin 6) : FlatRootReciprocalLane k :=
  match i.val with
  | 0 => .inr 5
  | 1 => .inr 1
  | 2 => .inr 4
  | 3 => .inr 6
  | 4 => .inr 7
  | _ => .inr 8

/-- The rewound quotient and divisor now become the six-pair kernel's
operands, and the newly wiped first-product pair is its output. -/
def flatReciprocalTrialWire (k : Nat) : Fin 6 ↪ FlatRootReciprocalLane k :=
  ⟨reciprocalTrialWire,by intro i j H; fin_cases i <;> fin_cases j <;> simp_all [reciprocalTrialWire]⟩

private def trialWipeDone : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

private def trialProductDone : ToomBaseSixPhase → Bool
  | .wipe .ready _ => true
  | _ => false

private def trialSchoolbookStart {k : Nat} (s : FlatReciprocalWipeBoard k) :
    WiredSchoolbookState k (FlatRootReciprocalLane k) :=
  ⟨.seed .left,s.board.bank,s.board.stack,s.board.depth⟩

inductive FlatReciprocalTrialState (k : Nat) where
  | copy (s : FlatAttachedRadixState k (FlatRootReciprocalLane k)) (count output : BaseBitPair)
  | wipe (s : FlatReciprocalWipeBoard k) (count output : BaseBitPair)
  | second (s : WiredSchoolbookState k (FlatRootReciprocalLane k)) (count output : BaseBitPair)
  | correction (s : WiredSchoolbookState k (FlatRootReciprocalLane k)) (count output : BaseBitPair)

/-- Original copy-ready exit, actual wipe, actual second product, and
its stationary correction-admission gate. No correction tick runs. -/
def flatReciprocalTrialTick {k : Nat} :
    FlatReciprocalTrialState k → FlatReciprocalTrialState k × List Bool
  | .copy s count output =>
    match s.phase with
    | .windowReady => (.wipe ⟨.gather,s⟩ count output,[])
    | _ => (.copy s count output,[])
  | .wipe s count output =>
    if trialWipeDone s.phase then (.second (trialSchoolbookStart s) count output,[])
    else let t := flatReciprocalWipeBoardTick s; (.wipe t.1 count output,t.2)
  | .second s count output =>
    if trialProductDone s.phase then (.correction s count output,[])
    else let t := wiredSchoolbookTick (flatReciprocalTrialWire k) s; (.second t.1 count output,t.2)
  | s@(.correction ..) => (s,[])

private def trialReferenceDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private def trialReferenceExit (hw : ReciprocalHardware SchoolbookWork) (block output : WordHead) :
    SchoolbookProductState → MountedReciprocalState SchoolbookWork SchoolbookProductState
  | .ready p => .correction ⟨.scan false false,block,p.product,p.right,hw.width,hw.outputWidth,
      hw.workPast,hw.workRest,output⟩ p.bank hw.seed p.left
  | _ => .bad

/-- Concrete original reference worker, with the original correction
input ports. No supplied trial product or residue. -/
theorem mountedReciprocalTrialReference (z quotient divisor seed width outWidth : List Bool)
    (block output : WordHead) :
    let hw := mountedReciprocalHardware blankSchoolbookWork seed divisor width outWidth
    let bits := flatBaseMixedProduct quotient divisor
    ChargedSegment (mountedReciprocalTick schoolbookMountedProduct)
      (mountedReciprocalCopyFrame hw block output ⟨.ready,⟨z.reverse,[]⟩,hw.width,⟨[],quotient⟩⟩)
      (.correction ⟨.scan false false,block,⟨[],bits⟩,⟨[],divisor⟩,hw.width,hw.outputWidth,[],[],output⟩
        blankSchoolbookWork hw.seed ⟨[],quotient⟩) []
      (z.length+5+schoolbookBaseBudget quotient.length divisor.length) := by
  intro hw bits
  have A := mountedReciprocalCopyReadyToSecond schoolbookMountedProduct hw block output ⟨[],quotient⟩ z
  obtain ⟨n,N,Run⟩ := mountedSchoolbookBase quotient divisor
  have B := toomChargedRoute schoolbookProductTick (mountedReciprocalTick schoolbookMountedProduct) trialReferenceDone
    (mountedReciprocalSecondFrame hw block output) (trialReferenceExit hw block output)
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by cases s <;> first | rfl | contradiction) Run rfl
  obtain ⟨m,M,F⟩ := A.join B
  exact ⟨m,by omega,F⟩

structure FlatReciprocalTrialReceipt {k : Nat} (first : FlatReciprocalFirstState k)
    (s : FlatAttachedRadixState k (FlatRootReciprocalLane k))
    (wiped : FlatReciprocalWipeBoard k) (out : WiredSchoolbookState k (FlatRootReciprocalLane k))
    (z quotient divisor : List Bool) : Prop where
  wipe : execute flatReciprocalWipeBoardTick (z.length+2) ⟨.gather,s⟩=(wiped,[])
  wipeReady : wiped.phase=.ready
  blank : WordBitView (wiped.board.bank (.inr 4)) ⟨[],[]⟩
  wipeKeep : FlatReciprocalWipeKeep ⟨.gather,s⟩ wiped
  schoolbook : WiredSchoolbookReceipt (flatReciprocalTrialWire k) (trialSchoolbookStart wiped) out quotient divisor
  steps : ChargedSegment flatReciprocalTrialTick (.copy s first.count first.output) (.correction out first.count first.output)
    [] (z.length+5+flatBaseMixedPhysicalBudget quotient.length divisor.length)
  stack : out.stack=s.stack
  depth : out.depth=s.depth
  other : ∀ j, (∀ i, j≠flatReciprocalTrialWire k i) → out.bank j=s.bank j

/-- Preserve the actual occupied quotient and modulus during the wipe,
then use both original heads in the second product. The previously
occupied temporary pair is first erased, then becomes the trial-product
pair again. Stops before the first correction scan. -/
theorem mountedToomFlatReciprocalTrial {k : Nat} {first : FlatReciprocalFirstState k}
    {s : FlatAttachedRadixState k (FlatRootReciprocalLane k)} {z w : List Bool}
    (A : FlatReciprocalQuotientReceipt first s z w) (divisor : List Bool)
    (D : WordBitView (s.bank (.inr 1)) ⟨[],divisor⟩)
    (Blank : ∀ i : Fin 3, WordBitView (s.bank (.inr (Fin.natAdd 6 i))) ⟨[],[]⟩) :
    let q := paddedWindow w.length (z.drop w.length)
    ∃ wiped out, FlatReciprocalTrialReceipt first s wiped out z q divisor := by
  intro q
  obtain ⟨wiped,W,Phase,Clear,K⟩ := flatReciprocalWipeExecute s z A.product
  let start := trialSchoolbookStart wiped
  have Q : WordBitView (start.bank (.inr 5)) ⟨[],q⟩ := by
    change WordBitView (wiped.board.bank (.inr 5)) _
    rw [K.other _ (fun h => (by decide : (5 : Fin 9)≠4) (Sum.inr.inj h))]
    exact A.quotient
  have P : WordBitView (start.bank (.inr 1)) ⟨[],divisor⟩ := by
    change WordBitView (wiped.board.bank (.inr 1)) _
    rw [K.other _ (fun h => (by decide : (1 : Fin 9)≠4) (Sum.inr.inj h))]
    exact D
  have Bl (i : Fin 4) :
      WordBitView (start.bank (flatReciprocalTrialWire k (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i
    · exact Clear
    · change WordBitView (wiped.board.bank (.inr 6)) _
      rw [K.other _ (fun h => (by decide : (6 : Fin 9)≠4) (Sum.inr.inj h))]
      exact Blank 0
    · change WordBitView (wiped.board.bank (.inr 7)) _
      rw [K.other _ (fun h => (by decide : (7 : Fin 9)≠4) (Sum.inr.inj h))]
      exact Blank 1
    · change WordBitView (wiped.board.bank (.inr 8)) _
      rw [K.other _ (fun h => (by decide : (8 : Fin 9)≠4) (Sum.inr.inj h))]
      exact Blank 2
  obtain ⟨out,S⟩ := mountedWiredSchoolbookProduct (flatReciprocalTrialWire k) start q divisor rfl Q P Bl
  obtain ⟨n,N,Run⟩ := S.steps
  obtain ⟨lanes,Done⟩ := S.phase
  have Gate : ChargedSegment flatReciprocalTrialTick (.copy s first.count first.output)
      (.wipe ⟨.gather,s⟩ first.count first.output) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp [execute,flatReciprocalTrialTick,A.phase]
  have Wipe := toomChargedRoute flatReciprocalWipeBoardTick flatReciprocalTrialTick
    (fun u => trialWipeDone u.phase)
    (fun u => .wipe u first.count first.output)
    (fun u => .second (trialSchoolbookStart u) first.count first.output)
    (fun u H => by cases E : u.phase <;> simp [E,trialWipeDone,flatReciprocalWipeBoardTick] at H ⊢)
    (fun u H => by simp [flatReciprocalTrialTick,H])
    (fun u H => by simp [flatReciprocalTrialTick,H])
    W (by rw [Phase]; rfl)
  have Multiply := toomChargedRoute (wiredSchoolbookTick (flatReciprocalTrialWire k)) flatReciprocalTrialTick
    (fun u => trialProductDone u.phase) (fun u => .second u first.count first.output)
    (fun u => .correction u first.count first.output)
    (fun u H => by
      cases E : u.phase
      case wipe p lanes =>
        cases p
        case ready => exact wiredSchoolbookReadyIdle _ u lanes E
        case wipe => rw [E] at H; contradiction
      all_goals rw [E] at H; contradiction)
    (fun u H => by simp [flatReciprocalTrialTick,H])
    (fun u H => by simp [flatReciprocalTrialTick,H])
    Run (by rw [Done]; rfl)
  obtain ⟨m,M,E⟩ := (Gate.join Wipe).join Multiply
  refine ⟨wiped,out,⟨W,Phase,Clear,K,S,⟨m,by omega,E⟩,S.stack.trans K.stack,S.depth.trans K.depth,?_⟩⟩
  intro j J
  exact (S.other j J).trans (K.other j (J 2))

end PrimeFieldTapeLedger.ReducedAddTape
