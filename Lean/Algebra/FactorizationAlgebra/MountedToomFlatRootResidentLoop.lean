import FactorizationAlgebra.MountedToomFlatRootResidentRadix

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All states carry the same physical ambient bank. In decode only,
the old bank summand and already parked reciprocal summand use their
old names; rejoining is a wire projection, not a copy or reset. -/
inductive FlatResidentLoopState where
  | finish (s : FlatResidueFinishState 2)
  | decode (s : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) (parked : Fin 9 → BaseBitPair)
  | first (s : FlatReciprocalFirstState 2)
  | quotient (s : FlatReciprocalQuotientState 2)
  | trial (s : FlatReciprocalTrialState 2)
  | correction (s : FlatReciprocalCorrectionBoard 2)

private def finishGate : FlatResidueFinishState 2 → Bool
  | .nextWindow _ => true
  | _ => false
private def decodeGate (s : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) : Bool :=
  match s.mode,s.scan.phase with | .window,.site => true | _,_ => false
private def firstGate (s : FlatReciprocalFirstState 2) : Bool :=
  match s.phase with | .shiftSkip => true | _ => false
private def quotientGate : FlatReciprocalQuotientState 2 → Bool
  | .copy s _ _ => match s.phase with | .windowReady => true | _ => false
  | _ => false
private def trialGate : FlatReciprocalTrialState 2 → Bool
  | .correction .. => true
  | _ => false
private def correctionGate (s : FlatReciprocalCorrectionBoard 2) : Bool :=
  match s.phase with | .main .ready => true | _ => false

private def adoptDecode (s : FlatResidueFinishState 2) : FlatResidentLoopState :=
  match s with
  | .nextWindow c => .decode {flatResidentDecodeChoose c with mode := .window} (flatResidentParked c)
  | _ => .finish s
private def adoptFirst (s : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) (parked : Fin 9 → BaseBitPair) :
    FlatResidentLoopState :=
  match flatRootReciprocalFirstEnter s parked with | some t => .first t | none => .decode s parked
private def adoptQuotient (s : FlatReciprocalFirstState 2) : FlatResidentLoopState :=
  match flatReciprocalQuotientEnter s with | some t => .quotient t | none => .first s
private def adoptTrial (s : FlatReciprocalQuotientState 2) : FlatResidentLoopState :=
  match s with | .copy c count out => .trial (.copy c count out) | _ => .quotient s
private def adoptCorrection (s : FlatReciprocalTrialState 2) : FlatResidentLoopState :=
  match flatReciprocalCorrectionEnter s with | some t => .correction t | none => .trial s
private def adoptFinish (s : FlatReciprocalCorrectionBoard 2) : FlatResidentLoopState :=
  match flatResidueFinishEnter s with | some t => .finish t | none => .correction s

/-- One finite routing step. Within a phase the exact old scanned-bit
tick runs. Dispatch uses only the reached finite control tag, never
a host word, synthetic product or precomputed stage duration. -/
def flatResidentLoopTick (a : ToomRoleLayout 2) : FlatResidentLoopState → FlatResidentLoopState × List Bool
  | .finish s =>
    if finishGate s then (adoptDecode s,[])
    else let t := flatResidueFinishTick s; (.finish t.1,t.2)
  | .decode s parked =>
    if decodeGate s then (adoptFirst s parked,[])
    else let t := flatDecodeAdmissionTick (flatRootRadixRole a) s; (.decode t.1 parked,t.2)
  | .first s =>
    if firstGate s then (adoptQuotient s,[])
    else let t := flatRootReciprocalFirstTick s; (.first t.1,t.2)
  | .quotient s =>
    if quotientGate s then (adoptTrial s,[])
    else let t := flatReciprocalQuotientTick s; (.quotient t.1,t.2)
  | .trial s =>
    if trialGate s then (adoptCorrection s,[])
    else let t := flatReciprocalTrialTick s; (.trial t.1,t.2)
  | .correction s =>
    if correctionGate s then (adoptFinish s,[])
    else let t := flatReciprocalCorrectionTick s; (.correction t.1,t.2)

private theorem idleExecute {A : Type} (f : A → A × List Bool) (a : A) (H : f a=(a,[])) (n : Nat) :
    execute f n a=(a,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

/-- Route an actual trace through its first completed gate. An old
completion either stutters or leaves its gate forever; neither
case can hide another operation before the advertised endpoint. -/
private theorem residentRoute {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (done : A → Bool) (stay exit : A → B)
    (terminal : ∀ a n, done a=true → done (execute f n a).1=true → execute f n a=(a,[]))
    (advance : ∀ a, done a=false → g (stay a)=(stay (f a).1,(f a).2))
    (switch : ∀ a, done a=true → g (stay a)=(exit a,[]))
    {start stop : A} {n : Nat} {events : List Bool}
    (Run : execute f n start=(stop,events)) (Done : done stop=true) :
    ChargedSegment g (stay start) (exit stop) events (n+1) := by
  induction n generalizing start events with
  | zero =>
    cases Run
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,switch _ Done,List.nil_append]⟩
  | succ n ih =>
    cases D : done start with
    | true =>
      have F : done (execute f (n+1) start).1=true := by rw [Run]; exact Done
      have R := terminal start (n+1) D F
      rw [R] at Run
      cases Run
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,switch _ D,List.nil_append]⟩
    | false =>
      let out := (execute f n (f start).1).2
      have RHead : (execute f n (f start).1).1=stop := congrArg Prod.fst Run
      have E : execute f n (f start).1=(stop,out) := Prod.ext RHead rfl
      obtain ⟨m,M,F⟩ := ih E
      have Trace : (f start).2++out=events := congrArg Prod.snd Run
      refine ⟨m+1,by omega,?_⟩
      simp only [execute.eq_2,advance _ D,F,Trace]

private theorem residentRouteIdle {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (done : A → Bool) (stay exit : A → B)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (advance : ∀ a, done a=false → g (stay a)=(stay (f a).1,(f a).2))
    (switch : ∀ a, done a=true → g (stay a)=(exit a,[]))
    {start stop : A} {n : Nat} {events : List Bool}
    (Run : execute f n start=(stop,events)) (Done : done stop=true) :
    ChargedSegment g (stay start) (exit stop) events (n+1) :=
  residentRoute f g done stay exit (fun a n H _ => idleExecute f a (idle a H) n) advance switch Run Done

private theorem residentLiftThrough {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (barrier : A → Bool) (stay : A → B)
    (idle : ∀ a, barrier a=true → f a=(a,[]))
    (advance : ∀ a, barrier a=false → g (stay a)=(stay (f a).1,(f a).2))
    {start stop : A} {n : Nat} {events : List Bool}
    (Run : execute f n start=(stop,events)) (Done : barrier stop=false) :
    execute g n (stay start)=(stay stop,events) := by
  induction n generalizing start events with
  | zero => cases Run; rfl
  | succ n ih =>
    have D : barrier start=false := by
      cases H : barrier start
      · rfl
      · have F := idleExecute f start (idle _ H) (n+1)
        rw [F] at Run
        cases Run
        rw [Done] at H
        contradiction
    let out := (execute f n (f start).1).2
    have RHead : (execute f n (f start).1).1=stop := congrArg Prod.fst Run
    have E : execute f n (f start).1=(stop,out) := Prod.ext RHead rfl
    have F := ih E
    have Trace : (f start).2++out=events := congrArg Prod.snd Run
    simp only [execute.eq_2,advance _ D,F,Trace]

private theorem liftResidentFinish (a : ToomRoleLayout 2)
    {start stop : FlatResidueFinishState 2} {cap : Nat} {events : List Bool}
    (R : ChargedSegment flatResidueFinishTick start stop events cap) (Stopped : finishGate stop=false) :
    ChargedSegment (flatResidentLoopTick a) (.finish start) (.finish stop) events cap := by
  obtain ⟨n,N,Run⟩ := R
  exact ⟨n,N,residentLiftThrough flatResidueFinishTick (flatResidentLoopTick a) finishGate FlatResidentLoopState.finish
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by simp [flatResidentLoopTick,H]) Run Stopped⟩

private theorem residentDecodeIdle (a : ToomRoleLayout 2) (s : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
    (H : decodeGate s=true) : flatDecodeAdmissionTick (flatRootRadixRole a) s=(s,[]) := by
  rcases s with ⟨m,w,count,out⟩
  cases m <;> try contradiction
  cases Q : w.phase <;> simp [decodeGate,Q] at H
  simp only [flatDecodeAdmissionTick,flatAttachedRadixSiteIdle _ _ Q]

private theorem residentQuotientTerminal (s : FlatReciprocalQuotientState 2) (n : Nat)
    (H : quotientGate s=true) (F : quotientGate (execute flatReciprocalQuotientTick n s).1=true) :
    execute flatReciprocalQuotientTick n s=(s,[]) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases s with
    | shift => contradiction
    | copy w count out =>
      have Q : w.phase=.windowReady := by cases E : w.phase <;> simp_all [quotientGate]
      have G := flatDecodeReducerGate (flatReciprocalQuotientWire 2) w count out Q
      have A : (flatAttachedRadixTick (flatReciprocalQuotientWire 2) w).1={w with phase := .site} :=
        congrArg (fun t => t.1.scan) G
      have B : (flatAttachedRadixTick (flatReciprocalQuotientWire 2) w).2=[] := congrArg Prod.snd G
      let z : FlatAttachedRadixState 2 (FlatRootReciprocalLane 2) := {w with phase := .site}
      have C : flatReciprocalQuotientTick (.copy w count out)=(.copy z count out,[]) := by
        simp only [flatReciprocalQuotientTick,A,B,z]
      have I : flatReciprocalQuotientTick (.copy z count out)=(.copy z count out,[]) := by
        simp only [flatReciprocalQuotientTick,flatAttachedRadixSiteIdle _ z rfl]
      rw [execute.eq_2,C] at F
      dsimp only at F
      rw [idleExecute _ _ I] at F
      contradiction


/-- Conservative finite component sum: concrete quadratic schoolbook
workers, the two real radix windows, correction, erasures and all six
local routing gates. This is not a fast multiplication bound. -/
def flatResidentLoopCycleCost (g : FlatResidentRadixSpec) : Nat :=
  let w := g.width.length
  let m := g.outWidth.length
  3*g.ruler.length+5 + (flatBaseMixedPhysicalBudget w w+1) + (6*w+7)
    + (2*w+5+flatBaseMixedPhysicalBudget w (m+1)) + 2*(4*w+5)
    + (max (2*(w+(m+1))+2) (2*w+2)+3) + 6

/-- One complete traversal of the actual finite router, from true
choose back to choose on the same board. In particular its first tick
moves the count once; the offset decoder resumes after that move. -/
theorem mountedToomFlatResidentCycle (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (pre src seen marks past : List Bool)
    (I : FlatResidentRadixReady g s pre src seen (true::marks) past) :
    ∃ t out, FlatResidentBlockReceipt g s pre src seen marks past t ∧
      ChargedSegment (flatResidentLoopTick g.layout) (.finish (.choose s)) (.finish (.choose out))
        (flatResidentResidue g src) (flatResidentLoopCycleCost g) ∧
      FlatResidentRadixReady g out ((src.take g.ruler.length).reverse++pre) (src.drop g.ruler.length)
        (true::seen) marks ((flatResidentResidue g src).reverse++past) ∧
      FlatResidueWasteKeep t.ready out := by
  obtain ⟨t,R⟩ := mountedToomFlatResidentBlock g s pre src seen marks past I
  obtain ⟨out,Return,Ready,Keep⟩ := mountedToomFlatResidentReturn I R
  let q := {s with count := wordBitKeep s.count .right}
  let d : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) := {flatResidentDecodeChoose q with mode := .window}
  let b := flatRootRadixRole g.layout
  let next := FlatResidentLoopState.decode d (flatResidentParked s)
  obtain ⟨F,A⟩ := flatResidentTrueChooseGate g s seen marks I.count
  have Choose : ChargedSegment (flatResidentLoopTick g.layout) (.finish (.choose s)) next [] 2 := by
    refine ⟨2,Nat.le_refl _,?_⟩
    have First : flatResidentLoopTick g.layout (.finish (.choose s))=(.finish (.nextWindow q),[]) := by
      change (FlatResidentLoopState.finish (flatResidueFinishTick (.choose s)).1,(flatResidueFinishTick (.choose s)).2)=_
      rw [F]
    have Second : flatResidentLoopTick g.layout (.finish (.nextWindow q))=(next,[]) := rfl
    simp only [show (2:Nat)=1+1 from rfl,execute.eq_2,execute.eq_1,First,Second,List.nil_append]
  let n := 3*g.ruler.length+4
  have Decode : execute (flatDecodeAdmissionTick b) n d=(t.admitted,[]) := by
    have E := R.decode.physical
    rw [show 3*g.ruler.length+5=n+1 by rfl,execute.eq_2,A] at E
    simpa only [List.nil_append] using E
  have DGate : decodeGate t.admitted=true := by simp [decodeGate,R.decode.mode,R.decode.phase]
  have D := residentRouteIdle (flatDecodeAdmissionTick b) (flatResidentLoopTick g.layout) decodeGate
    (fun d => .decode d (flatResidentParked s)) (fun d => adoptFirst d (flatResidentParked s))
    (residentDecodeIdle g.layout)
    (fun s H => by simp [flatResidentLoopTick,H,b]) (fun s H => by simp [flatResidentLoopTick,H])
    Decode DGate
  rw [show adoptFirst t.admitted (flatResidentParked s)=.first t.entry by simp [adoptFirst,R.firstGate]] at D
  obtain ⟨i,IC,IR⟩ := R.first.steps
  have P := residentRouteIdle flatRootReciprocalFirstTick (flatResidentLoopTick g.layout) firstGate
    FlatResidentLoopState.first adoptQuotient
    (fun s H => by cases E : s.phase <;> simp [firstGate,E,flatRootReciprocalFirstTick] at H ⊢)
    (fun s H => by simp [flatResidentLoopTick,H]) (fun s H => by simp [flatResidentLoopTick,H])
    IR (by simp [firstGate,R.first.phase])
  rw [show adoptQuotient t.first=.quotient (.shift ⟨.skip,t.first⟩) by simp [adoptQuotient,flatReciprocalQuotientEnter,R.first.phase]] at P
  obtain ⟨j,JC,JR⟩ := R.quotient.steps
  have Q := residentRoute flatReciprocalQuotientTick (flatResidentLoopTick g.layout) quotientGate
    FlatResidentLoopState.quotient adoptTrial residentQuotientTerminal
    (fun s H => by simp [flatResidentLoopTick,H]) (fun s H => by simp [flatResidentLoopTick,H])
    JR (by simp [quotientGate,R.quotient.phase])
  change ChargedSegment (flatResidentLoopTick g.layout) (.quotient (.shift ⟨.skip,t.first⟩))
    (.trial (.copy t.quotient t.first.count t.first.output)) [] (j+1) at Q
  obtain ⟨k,KC,KR⟩ := R.trial.steps
  have T := residentRouteIdle flatReciprocalTrialTick (flatResidentLoopTick g.layout) trialGate
    FlatResidentLoopState.trial adoptCorrection
    (fun s H => by cases s <;> first | rfl | contradiction)
    (fun s H => by simp [flatResidentLoopTick,H]) (fun s H => by simp [flatResidentLoopTick,H])
    KR rfl
  rw [show adoptCorrection (.correction t.trial t.first.count t.first.output)=.correction t.correction by
    simp [adoptCorrection,R.correctionGate]] at T
  obtain ⟨l,LC,LR⟩ := R.correction
  have V := residentRouteIdle flatReciprocalCorrectionTick (flatResidentLoopTick g.layout) correctionGate
    FlatResidentLoopState.correction adoptFinish
    (fun s H => by
      apply flatReciprocalCorrectionReadyIdle
      cases E : s.phase <;> simp [correctionGate,E] at H ⊢
      case main q => cases q <;> simp_all)
    (fun s H => by simp [flatResidentLoopTick,H]) (fun s H => by simp [flatResidentLoopTick,H])
    LR (by simp [correctionGate,R.phase])
  rw [show adoptFinish t.ready=.finish (.correctionReady t.ready) by simp [adoptFinish,flatResidueFinishEnter,R.phase]] at V
  have W := liftResidentFinish g.layout Return rfl
  obtain ⟨m,M,Run⟩ := (((((Choose.join D).join P).join Q).join T).join V).join W
  have Len : (flatResidentBlock g src).length=g.width.length := (paddedWindowLength _ _).trans I.width.symm
  have Z : (flatResidentFirstProduct g src).length=2*g.width.length := by
    simp only [flatResidentFirstProduct,flatBaseMixedProduct,canonicalBits_length,Len,I.hardware.seedWidth]
    omega
  have U : (flatResidentQuotient g src).length=g.width.length := paddedWindowLength _ _
  have B : (flatResidentTrial g src).length=g.width.length+(g.outWidth.length+1) := by
    simp only [flatResidentTrial,flatBaseMixedProduct,canonicalBits_length,U,I.hardware.divisorWidth]
  rw [Len,I.hardware.seedWidth] at IC
  rw [Z] at KC
  rw [U,I.hardware.divisorWidth] at KC
  have MC : m≤flatResidentLoopCycleCost g := by
    have WBound : m≤2+(n+1)+(i+1)+(j+1)+(k+1)+(l+1)
        +(max (2*(flatResidentTrial g src).length+2) (2*(flatResidentQuotient g src).length+2)+3) := by omega
    rw [B,U] at WBound
    dsimp [n,flatResidentLoopCycleCost] at WBound ⊢
    omega
  exact ⟨t,out,R,⟨m,MC,by simpa only [List.nil_append,List.append_nil] using Run⟩,Ready,Keep⟩


private theorem residentResidueValue (g : FlatResidentRadixSpec) (src : List Bool) :
    flatResidentResidue g src=canonicalBits g.outWidth.length (represented id (src.take g.ruler.length)%g.p) := by
  unfold flatResidentResidue flatResidentBlock
  rw [paddedWindowValue]

/-- Every issued mark drives one physical cycle on the returned
board. Position and output prefix are kept literally across rounds;
the remaining list of marks is never reconstructed or remounted. -/
theorem mountedToomFlatResidentPrefix (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (n : Nat) (pre src seen marks past : List Bool)
    (I : FlatResidentRadixReady g s pre src seen (List.replicate n true++marks) past) :
    let bits := decodedRadixBits g.p g.outWidth.length g.ruler.length n src
    let width := g.ruler.length*n
    ∃ out, ChargedSegment (flatResidentLoopTick g.layout) (.finish (.choose s)) (.finish (.choose out))
      bits (n*flatResidentLoopCycleCost g) ∧
      FlatResidentRadixReady g out ((src.take width).reverse++pre) (src.drop width)
        (List.replicate n true++seen) marks (bits.reverse++past) ∧
      out.board.stack=s.board.stack ∧ out.board.depth=s.board.depth := by
  induction n generalizing s pre src seen past with
  | zero =>
    exact ⟨s,⟨0,by omega,rfl⟩,I,rfl,rfl⟩
  | succ n ih =>
    have I' : FlatResidentRadixReady g s pre src seen (true::(List.replicate n true++marks)) past := I
    obtain ⟨t,mid,Receipt,Step,Next,Keep⟩ := mountedToomFlatResidentCycle g s pre src seen (List.replicate n true++marks) past I'
    obtain ⟨out,Rest,Final,Stack,Depth⟩ := ih mid ((src.take g.ruler.length).reverse++pre)
      (src.drop g.ruler.length) (true::seen) ((flatResidentResidue g src).reverse++past) Next
    obtain ⟨m,M,E⟩ := Step.join Rest
    have Width : g.ruler.length*(n+1)=g.ruler.length+g.ruler.length*n := by rw [Nat.mul_succ]; omega
    have Seen : List.replicate n true++true::seen=List.replicate (n+1) true++seen := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    refine ⟨out,⟨m,by rw [Nat.succ_mul]; omega,?_⟩,?_,Stack.trans (Keep.stack.trans Receipt.stack),?_⟩
    · simpa only [decodedRadixBits,residentResidueValue,List.nil_append] using E
    · simpa only [Width,List.take_add,List.drop_drop,List.reverse_append,List.append_assoc,
        decodedRadixBits,residentResidueValue,← Seen] using Final
    · exact Depth.trans (Keep.depth.trans Receipt.depth)

private theorem residentDecodedLength (p m w n : Nat) (src : List Bool) :
    (decodedRadixBits p m w n src).length=m*n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    simp only [decodedRadixBits,List.length_append,canonicalBits_length,ih,Nat.mul_succ,Nat.add_comm]

/-- The actual finite resident decoder consumes every valid true mark,
then the literal blank. Its output word and emitted trace agree with
the original radix decoder, while explicit component sums charge the
quadratic workers. This does not claim fast arithmetic. -/
theorem mountedToomFlatResidentLoop (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (n : Nat) (pre src seen past : List Bool)
    (I : FlatResidentRadixReady g s pre src seen (List.replicate n true) past) :
    let bits := decodedRadixBits g.p g.outWidth.length g.ruler.length n src
    let width := g.ruler.length*n
    ∃ before out, ChargedSegment (flatResidentLoopTick g.layout) (.finish (.choose s)) (.finish (.ready out))
      bits (n*flatResidentLoopCycleCost g+1+2*(past.length+g.outWidth.length*n+1)) ∧
      FlatResidentRadixReady g before ((src.take width).reverse++pre) (src.drop width)
        (List.replicate n true++seen) [] (bits.reverse++past) ∧
      out={before with output := out.output} ∧ WordBitView out.output ⟨[],past.reverse++bits⟩ ∧
      out.board.stack=s.board.stack ∧ out.board.depth=s.board.depth := by
  intro bits width
  have I' : FlatResidentRadixReady g s pre src seen (List.replicate n true++[]) past := by simpa only [List.append_nil] using I
  obtain ⟨before,Run,Ready,Stack,Depth⟩ := mountedToomFlatResidentPrefix g s n pre src seen [] past I'
  obtain ⟨out,End,V,Same⟩ := mountedToomFlatResidueBlankReadback before _ _ Ready.count Ready.output
  obtain ⟨m,M,E⟩ := Run.join (liftResidentFinish g.layout End rfl)
  have L : (bits.reverse++past).length=past.length+g.outWidth.length*n := by
    simp only [bits,List.length_append,List.length_reverse,residentDecodedLength,Nat.add_comm]
  rw [L] at M
  refine ⟨before,out,⟨m,by omega,by simpa only [List.append_nil] using E⟩,Ready,Same,
    by simpa only [List.reverse_append,List.reverse_reverse] using V,?_,?_⟩
  · rw [Same]
    exact Stack
  · rw [Same]
    exact Depth

end PrimeFieldTapeLedger.ReducedAddTape
