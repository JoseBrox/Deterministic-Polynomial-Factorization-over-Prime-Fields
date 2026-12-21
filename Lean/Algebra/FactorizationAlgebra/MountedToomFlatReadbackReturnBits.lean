import FactorizationAlgebra.MountedToomFlatNonleafPopBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def rrAdmissionDone : FlatDividerAdmission → Bool
  | .first _ => true
  | _ => false

private def rrNormalizeDone (s : FlatNormalizeState) : Bool :=
  match s.phase with | .ready => true | _ => false

private def rrReclaimDone : FlatReclaimState → Bool
  | .returned _ => true
  | _ => false

private def rrDepthDone (s : ContinuationBitState Unit Unit) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private def rrIssueDone : FlatBasePopGate → Bool
  | .scan .. => true
  | _ => false

private def rrFrameDone (s : FlatBasePopFrame) : Bool :=
  match s.phase with | .main (.popped _) => true | _ => false

private def rrDepthTick := continuationBitTick toomDepthBitCodec (fun _ => true)
private def rrFrameTick (b : ToomRoleLayout 2) :=
  wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b)

/-- One arity-two readback suffix. In each phase there is one literal
board (the scanner owns the very same bank and stack while it pops).
No sampled word, saved port or result is passed in as a stage outcome. -/
inductive FlatReadbackReturnBits where
  | terminal (count : ToomStackTag 2) (board : FlatBaseBitBank)
  | sitesReady (board : FlatBaseBitBank)
  | childrenReady (board : FlatBaseBitBank)
  | admission (s : FlatDividerAdmission)
  | normalize (s : FlatNormalizeState)
  | reclaim (s : FlatReclaimState)
  | depth (board : FlatBaseBitBank) (phase : ContinuationBitPhase Unit)
  | issue (s : FlatBasePopGate)
  | scan (d : Unit → ContinuationBitTape) (b : ToomRoleLayout 2) (s : FlatBasePopFrame)
  | resume (s : FlatBaseResumeBits)

private def rrNormalizeEnter : FlatDividerAdmission → FlatReadbackReturnBits
  | .first b => .normalize ⟨.seek,b⟩
  | s => .admission s

private def rrReclaimEnter (s : FlatNormalizeState) : FlatReadbackReturnBits :=
  .reclaim (.normalizeReady s.board)

private def rrDepthEnter : FlatReclaimState → FlatReadbackReturnBits
  | .returned b => .depth b .probe
  | s => .reclaim s

private def rrDepthStay (b : FlatBaseBitBank) (s : ContinuationBitState Unit Unit) : FlatReadbackReturnBits :=
  .depth {b with depth := s.tracks} s.phase

private def rrIssueEnter (b : FlatBaseBitBank) (s : ContinuationBitState Unit Unit) : FlatReadbackReturnBits :=
  .issue (.issue s.phase {b with depth := s.tracks})

private def rrScanEnter : FlatBasePopGate → FlatReadbackReturnBits
  | .scan d b s => .scan d b s
  | s => .issue s

/-- All boundary transitions are charged. A nonterminal scheduler
counter is not a readback entry; it stays available to the caller's
ordinary child dispatcher. A retained depth sentinel cannot select a
caller-frame pop. -/
def flatReadbackReturnTick (s : FlatReadbackReturnBits) : FlatReadbackReturnBits × List Bool :=
  match s with
  | .terminal c b => if c.val=toomPointCount 2 then (.sitesReady b,[]) else (s,[])
  | .sitesReady b => (.childrenReady b,[])
  | .childrenReady b => (.admission (.interpolate (.choose 0 b)),[])
  | .admission a =>
    if rrAdmissionDone a then (rrNormalizeEnter a,[])
    else let v := flatDividerAdmissionTick a; (.admission v.1,v.2)
  | .normalize n =>
    if rrNormalizeDone n then (rrReclaimEnter n,[])
    else let v := flatNormalizeTick n; (.normalize v.1,v.2)
  | .reclaim r =>
    if rrReclaimDone r then (rrDepthEnter r,[])
    else let v := flatReclaimTick r; (.reclaim v.1,v.2)
  | .depth b q =>
    let t : ContinuationBitState Unit Unit := ⟨q,b.depth⟩
    if rrDepthDone t then (rrIssueEnter b t,[])
    else let v := rrDepthTick t; (rrDepthStay b v.1,v.2)
  | .issue q =>
    if rrIssueDone q then (rrScanEnter q,[])
    else let v := flatBasePopGateTick q; (.issue v.1,v.2)
  | .scan d b f =>
    if rrFrameDone f then (.resume (.readTag d f),[])
    else let v := rrFrameTick b f; (.scan d b v.1,v.2)
  | .resume q => let v := flatBaseResumeBitTick q; (.resume v.1,v.2)

private theorem rrLift {A S : Type} (f : A → A × List Bool) (g : S → S × List Bool)
    (done : A → Bool) (stay exit : A → S)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (step : ∀ a, g (stay a) = if done a then (exit a,[]) else (stay (f a).1,(f a).2))
    {start stop : A} {cap : Nat} (H : ChargedSegment f start stop [] cap)
    (finish : done stop=true) : ChargedSegment g (stay start) (exit stop) [] (cap+1) := by
  obtain ⟨n,C,E⟩ := H
  obtain ⟨m,M,F⟩ := toomChargedRoute f g done stay exit idle
    (fun a h => by rw [step,h]; rfl) (fun a h => by rw [step,h]; rfl) E finish
  exact ⟨m,by omega,F⟩

private theorem rrNormalizeIdle (s : FlatNormalizeState) (H : rrNormalizeDone s=true) :
    flatNormalizeTick s=(s,[]) := by
  rcases s with ⟨phase,board⟩
  cases phase <;> try contradiction
  let next : FlatBaseBitBank := {board with bank := fun j => (
    if j = (flatSweepAccumulator board.layout) then (board.bank (flatSweepAccumulator board.layout))
    else if j = (flatDividerScratch board.layout) then (board.bank (flatDividerScratch board.layout))
    else if j = (flatDividerRuler board.layout) then (board.bank (flatDividerRuler board.layout))
    else if j = (flatDividerOutput board.layout) then (board.bank (flatDividerOutput board.layout))
    else (board.bank j))}
  change ((⟨.ready,next⟩ : FlatNormalizeState), []) = _
  have E : next.bank=board.bank := by
    funext j
    dsimp only [next]
    split <;> rename_i A
    · rw [A]
    · split <;> rename_i S
      · rw [S]
      · split <;> rename_i R
        · rw [R]
        · split <;> rename_i O
          · rw [O]
          · rfl
  have G := congrArg (fun q => FlatBaseBitBank.mk board.layout q board.stack board.depth) E
  change next=board at G
  rw [G]

private theorem rrDepthIdle (s : ContinuationBitState Unit Unit) (H : rrDepthDone s=true) :
    rrDepthTick s=(s,[]) := by
  rcases s with ⟨phase,t⟩
  cases phase <;> try contradiction
  rfl

private theorem rrFrameIdle (b : ToomRoleLayout 2) (f : FlatBasePopFrame) (H : rrFrameDone f=true) :
    rrFrameTick b f=(f,[]) := by
  rcases f with ⟨phase,bank,stack⟩
  cases phase with
  | main p => cases p <;> first | rfl | contradiction
  | _ => contradiction

private theorem rrDepthCompat (b : FlatBaseBitBank) (s : ContinuationBitState Unit Unit) :
    flatReadbackReturnTick (rrDepthStay b s) =
      if rrDepthDone s then (rrIssueEnter b s,[]) else (rrDepthStay b (rrDepthTick s).1,(rrDepthTick s).2) := by
  rcases b with ⟨a,p,z,d⟩
  cases s
  rfl

private theorem rrResumeLift (n : Nat) (s : FlatBaseResumeBits) :
    execute flatReadbackReturnTick n (.resume s) =
      (.resume (execute flatBaseResumeBitTick n s).1,(execute flatBaseResumeBitTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatReadbackReturnTick n (.resume (flatBaseResumeBitTick s).1)).1,
      (flatBaseResumeBitTick s).2 ++
        (execute flatReadbackReturnTick n (.resume (flatBaseResumeBitTick s).1)).2) = _
    rw [ih]

/-- The three original control-only steps between terminal child
selection and the indexed interpolation's actual choose-zero state. -/
theorem flatReadbackReturnReferenceIngress {B : Type} (bank : B) (marks : List Unit)
    (b : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (acc : List Bool) (A : p (flatSweepAccumulator b)=⟨[],acc⟩) :
    execute (toomFlatTick (by decide : 0 < 2)) 3 (flatInterpolationTerminalRef bank marks b p z) =
      (flatSweepChooseRef bank marks b p z 0 acc,[]) := by
  change (flatSweepShell bank marks b p z (.choose 0 (flatSweepMantle b p)
    (p (flatSweepAccumulator b))),[]) = _
  rw [A]
  rfl

/-- Exact literal widths, charged local erase cap and physical frame
clock. This is a local tariff, not a recursive or whole-factorization bound. -/
def flatReadbackReturnPhysicalBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (saved : ToomPhysicalPorts 2) (W R E : Nat) : Nat :=
  9*(4*W+6)+3 + (8*W+4*R+16) + (2*E+2) + flatScheduledBasePopPhysicalBudget a site saved + 9

def flatReadbackReturnReferenceBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (saved : ToomPhysicalPorts 2) (W R E : Nat) : Nat :=
  9*(2*W+4)+3 + (4*W+2*R+8) + (E+2) + flatScheduledBasePopReferenceBudget a site saved + 3

/-- Same bounded sequence of bit transitions for either producer of
an authenticated caller-return packet. -/
theorem flatReadbackReturnPopRun (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    {marks : List Unit} {raw : Fin 3 → WordHead} {done : FlatBaseBitBank} {d : Unit → ContinuationBitTape}
    {f : FlatBasePopFrame} {parent : FlatBaseBitBank}
    (P : FlatSavedParentReceipt a i p older marks done raw d f parent) :
    ChargedSegment flatReadbackReturnTick (.depth done .probe)
      (.resume (.choose (nextStackSite i) parent)) [] (flatScheduledBasePopPhysicalBudget a i p+3) := by
  have Depth : ChargedSegment rrDepthTick ⟨.probe,done.depth⟩ ⟨.popped (),d⟩ [] 2 :=
    ⟨2,by omega,P.depthRun⟩
  have D := rrLift rrDepthTick flatReadbackReturnTick rrDepthDone (rrDepthStay done)
    (rrIssueEnter done) rrDepthIdle (rrDepthCompat done) Depth rfl
  have Pre : rrDepthStay done ⟨.probe,done.depth⟩=.depth done .probe := by cases done; rfl
  rw [Pre] at D
  let f₀ : FlatBasePopFrame := ⟨.main (flatScheduledBasePopInput a i p older).phase,done.bank,done.stack⟩
  have Issue : ChargedSegment flatBasePopGateTick (.issue (.popped ()) {done with depth:=d})
      (.scan d done.layout f₀) [] 1 := ⟨1,by omega,P.issue⟩
  have I := rrLift flatBasePopGateTick flatReadbackReturnTick rrIssueDone .issue rrScanEnter
    (fun q H => by cases q <;> first | rfl | contradiction) (fun _ => rfl) Issue rfl
  let n := wordFrameBitReceipt (flatScheduledBasePopTicks a i p) (flatScheduledBasePopInput a i p older)
  have Scan : ChargedSegment (rrFrameTick done.layout) f₀ f [] n :=
    ⟨n,by omega,P.scanRun⟩
  have F := rrLift (rrFrameTick done.layout) flatReadbackReturnTick rrFrameDone (.scan d done.layout)
    (fun q => .resume (.readTag d q)) (rrFrameIdle _) (fun _ => rfl) Scan (by simp [rrFrameDone,P.tag])
  have R : ChargedSegment flatReadbackReturnTick (.resume (.readTag d f))
      (.resume (.choose (nextStackSite i) parent)) [] 2 := ⟨2,by omega,by rw [rrResumeLift,P.resume]⟩
  obtain ⟨u,U,T⟩ := ((D.join I).join F).join R
  have Q := P.physicalBound
  change 2+1+n+2 ≤ _ at Q
  exact ⟨u,by omega,T⟩

private theorem rrPopLift (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    {B : Type} {bank : B} {marks : List Unit} {cp : ToomPhysicalPorts 2}
    {product : List Bool} {done : FlatBaseBitBank} {d : Unit → ContinuationBitTape}
    {f : FlatBasePopFrame} {parent : FlatBaseBitBank}
    (P : FlatNonleafPopReceipt bank marks a i p older cp product done d f parent) :
    ChargedSegment flatReadbackReturnTick (.depth done .probe)
      (.resume (.choose (nextStackSite i) parent)) [] (flatScheduledBasePopPhysicalBudget a i p+3) :=
  flatReadbackReturnPopRun a i p older
    (marks:=marks) (raw:=flatNonleafReturnedRaw (toomChildRoleLayout a i) cp product)
    ⟨P.depthRun,P.issue,P.scanRun,P.tag,P.resume,P.physicalBound,P.layout,P.older,P.depth,
      P.rawSame,P.rawWords,P.restored⟩

/-- The suffix starts with the certified words of the actual terminal
child bank. These are prerequisites on existing occupied heads, not
inputs to the bit transition table. -/
structure FlatReadbackReturnInput (b : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (w width eraseCap : Nat) (s : FlatBaseBitBank) : Prop where
  layout : s.layout=b
  words : ∀ j, WordBitView (s.bank j) (p j)
  zero : p (flatSweepAccumulator b)=⟨[],List.replicate (toomAccumulatorWidth 3 w width) false⟩
  sweep : FlatSweepFit b p w width
  ports : FlatDividerReferenceFit b p
  products : FlatDividerChildren b p w
  leftWidth : (p (b (.inl 0))).rest.length≤2*w
  rightWidth : (p (b (.inl 1))).rest.length≤2*w
  erase : ∀ j, eraseCost (flatReclaimLoanWord b p (p (flatDividerRuler b)).rest j).past
    (flatReclaimLoanWord b p (p (flatDividerRuler b)).rest j).rest≤eraseCap

def flatReadbackReturnProduct (b : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : List Bool :=
  canonicalBits (p (flatDividerRuler b)).rest.length (flatDividerOriginalValue b p)

structure FlatReadbackReturnReceipt {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2)) (saved : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (p : ToomPhysicalPorts 2) (w width eraseCap : Nat)
    (s parent : FlatBaseBitBank) : Prop where
  bitRun : ChargedSegment flatReadbackReturnTick (.terminal flatInterpolationEndCount s)
    (.resume (.choose (nextStackSite site) parent)) []
    (flatReadbackReturnPhysicalBudget a site saved (toomAccumulatorWidth 3 w width)
      (p (flatDividerRuler (toomChildRoleLayout a site))).rest.length eraseCap)
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatInterpolationTerminalRef bank (()::marks) (toomChildRoleLayout a site) p (toomRoleImage a site saved older))
    (flatMountedParentNextRef bank marks a site saved older (flatNonleafReturnedRaw (toomChildRoleLayout a site)
      p (flatReadbackReturnProduct (toomChildRoleLayout a site) p))) []
    (flatReadbackReturnReferenceBudget a site saved (toomAccumulatorWidth 3 w width)
      (p (flatDividerRuler (toomChildRoleLayout a site))).rest.length eraseCap)
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec 2) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawOperandPairs : ∀ j : Fin 3, j≠2 →
    parent.bank (a (toomRolePoint site j))=s.bank ((toomChildRoleLayout a site) (.inl j))
  rawWords : ∀ j : Fin 3, WordBitView (parent.bank (a (toomRolePoint site j)))
    (flatNonleafReturnedRaw (toomChildRoleLayout a site) p (flatReadbackReturnProduct (toomChildRoleLayout a site) p) j)
  restored : ∀ j, WordBitView (parent.bank j) (routeToomPhysical (toomChildRoleLayout a site)
    (flatNonleafReturnedRaw (toomChildRoleLayout a site) p (flatReadbackReturnProduct (toomChildRoleLayout a site) p))
    (routeToomLoans (toomChildRoleLayout a site) saved) j)

private theorem rrRawLoanSeparate (b : ToomRoleLayout 2) (j : Fin 3) (v : Fin (toomRoleLoanCount 2)) :
    b (.inl j) ≠ b (.inr v) := by
  intro E
  have H := b.injective E
  cases H

private theorem rrWordOrigin (h : WordHead) (E : h.past=[]) : h=⟨[],h.rest⟩ := by
  cases h
  simp_all

/-- All nine signed entries, exact division, physical loan reclaim and
actual saved-parent return, starting with the terminal child count on
one mounted bank. The result remains on its original allotted lane.
The root sentinel and production of the authenticated child products
are deliberately outside this suffix. -/
theorem mountedToomFlatReadbackReturn {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2)) (saved : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (p : ToomPhysicalPorts 2) (w width eraseCap : Nat) (s : FlatBaseBitBank)
    (I : FlatReadbackReturnInput (toomChildRoleLayout a site) p w width eraseCap s)
    (S : ContinuationBitView (toomContinuationCodec 2) s.stack (toomRoleImage a site saved older))
    (D : ContinuationBitView toomDepthBitCodec s.depth (()::marks))
    (Rewound : ∀ j, (saved j).past=[]) :
    ∃ parent, FlatReadbackReturnReceipt bank marks a site saved older p w width eraseCap s parent := by
  let b := toomChildRoleLayout a site
  let z := toomRoleImage a site saved older
  let W := toomAccumulatorWidth 3 w width
  let acc := List.replicate W false
  let ruler := (p (flatDividerRuler b)).rest
  let product := flatReadbackReturnProduct b p
  have IP : p (flatSweepAccumulator b)=⟨[],acc⟩ := I.zero
  have RW : p (flatDividerRuler b)=⟨[],ruler⟩ := rrWordOrigin _ I.ports.rulerOrigin
  have A : WordBitView (s.bank (flatSweepAccumulator b)) ⟨[],acc⟩ := IP ▸ I.words _
  have V : FlatSweepView s b p acc := by
    refine ⟨I.layout,A,?_,?_⟩
    · intro j; rw [(flatSweepMantleWords b p).2]; exact I.words _
    · intro j; rw [(flatSweepMantleWords b p).1]; exact I.words _
  have U : FlatDividerAuxView s b p :=
    ⟨I.words _,I.ports.scratchBlank ▸ I.words _,I.ports.outputBlank ▸ I.words _⟩
  have Z : signedWordValue acc=toomMaskedSum 3 w (flatSweepValue b p) (toomPrefixMask 3 0) := by
    rw [show toomMaskedSum 3 w (flatSweepValue b p) (toomPrefixMask 3 0) =
      toomMaskedSum 3 w (flatSweepValue b p) (fun _ _ => false) by simp [toomPrefixMask,toomMaskedSum]]
    exact mountedToomZeroAccumulator _ _ _ _
  have Len : acc.length=W := List.length_replicate
  have F : flatDividerOriginalValue b p < 2^ruler.length := by
    rw [show ruler.length=(p (b (.inl 0))).rest.length+(p (b (.inl 1))).rest.length from I.ports.rulerLength,pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id (p (b (.inl 0))).rest).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id (p (b (.inl 1))).rest) (Nat.two_pow_pos _))
  obtain ⟨ready,bit,tail,J⟩ := mountedToomFlatThroughDividerFirst bank (()::marks) b p z w width 0 9
    (by decide) s acc I.sweep V Len Z U I.ports I.products I.leftWidth I.rightWidth
  obtain ⟨norm,NB,NR,NV,NK⟩ := mountedToomFlatFinishNormalization J ruler RW I.ports.outputBlank F
  have L : (bit::tail).length=W := J.width.trans Len
  have K := flatReclaimViewFromNormalize J NV NK (fun j _ _ _ => I.words j)
  obtain ⟨done,C⟩ := mountedToomFlatNonleafReclaim bank (()::marks) b p z ruler product eraseCap norm.board K I.erase
  have SN : ContinuationBitView (toomContinuationCodec 2) norm.board.stack z := by
    rw [NK.stack]
    change ContinuationBitView (toomContinuationCodec 2) ready.stack z
    rwa [J.keep.stack]
  have DN : ContinuationBitView toomDepthBitCodec norm.board.depth (()::marks) := by
    rw [NK.depth]
    change ContinuationBitView toomDepthBitCodec ready.depth (()::marks)
    rwa [J.keep.depth]
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatNonleafPop a site saved older C SN DN Rewound
  have Entry : ChargedSegment flatReadbackReturnTick (.terminal flatInterpolationEndCount s)
      (.admission (.interpolate (.choose 0 s))) [] 3 := ⟨3,by omega,rfl⟩
  have BitJ := rrLift flatDividerAdmissionTick flatReadbackReturnTick rrAdmissionDone .admission rrNormalizeEnter
    (fun q H => by cases q <;> first | rfl | contradiction) (fun _ => rfl) J.bitRun rfl
  have Bn := rrLift flatNormalizeTick flatReadbackReturnTick rrNormalizeDone .normalize rrReclaimEnter
    rrNormalizeIdle (fun _ => rfl) NB (by simp [rrNormalizeDone,NV.ready])
  have Bc := rrLift flatReclaimTick flatReadbackReturnTick rrReclaimDone .reclaim rrDepthEnter
    (fun q H => by cases q <;> first | rfl | contradiction) (fun _ => rfl) C.bitRun rfl
  obtain ⟨n,N,BR⟩ := (((Entry.join BitJ).join Bn).join Bc).join (rrPopLift a site saved older P)
  have RefEntry : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatInterpolationTerminalRef bank (()::marks) b p z)
    (flatSweepChooseRef bank (()::marks) b p z 0 acc) [] 3 :=
    ⟨3,by omega,flatReadbackReturnReferenceIngress bank (()::marks) b p z acc IP⟩
  obtain ⟨r,H,RR⟩ := (((RefEntry.join J.refRun).join NR).join C.refRun).join P.reference
  have Raw (j : Fin 3) (NE : j≠2) : parent.bank (a (toomRolePoint site j))=s.bank (b (.inl j)) := by
    let u := b (.inl j)
    have J₁ : u≠flatSweepAccumulator b := rrRawLoanSeparate b j _
    have J₂ : u≠flatDividerScratch b := rrRawLoanSeparate b j _
    have J₃ : u≠flatDividerRuler b := rrRawLoanSeparate b j _
    have J₄ : u≠flatDividerOutput b := fun H => NE (Sum.inl.inj (b.injective H))
    have L₀ : (flatDividerFirstMove ready).layout=b := J.before.layout
    have H := NK.other u (by rw [L₀]; exact J₁) (by rw [L₀]; exact J₂)
      (by rw [L₀]; exact J₃) (by rw [L₀]; exact J₄)
    have R₀ := P.rawSame j
    rw [C.layout] at R₀
    exact R₀.trans ((C.raw j).trans (H.trans
      ((J.unchanged u J₁ J₂).trans (J.keep.other u J₁
        (fun v => rrRawLoanSeparate b j _) (fun v => rrRawLoanSeparate b j _)))))
  refine ⟨parent,⟨⟨n,?_,BR⟩,⟨r,?_,RR⟩,P.layout,P.older,P.depth,Raw,P.rawWords,P.restored⟩⟩
  · rw [L,Len] at N
    change n ≤ flatReadbackReturnPhysicalBudget a site saved W ruler.length eraseCap
    unfold flatReadbackReturnPhysicalBudget
    omega
  · rw [L,Len] at H
    change r ≤ flatReadbackReturnReferenceBudget a site saved W ruler.length eraseCap
    unfold flatReadbackReturnReferenceBudget
    omega

end PrimeFieldTapeLedger.ReducedAddTape
