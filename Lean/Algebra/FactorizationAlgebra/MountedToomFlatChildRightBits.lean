import FactorizationAlgebra.MountedToomFlatChildLeftBits
import FactorizationAlgebra.MountedToomFlatRightSecondBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def childRightFirstLimb : Fin 2 := ⟨0,by decide⟩
private def childRightSecondLimb : Fin 2 := flatSecondLimbIndex (by decide)
private def childRightFirstSite : Fin (toomPointCount 2+1) := ⟨0,by decide⟩
private def childRightLastSite : Fin (toomPointCount 2+1) := ⟨toomPointCount 2,by decide⟩

private def childRightPixels (w : Nat) : Nat := toomPointCount 2*(4*toomPointWidth w 2+6)
private def childRightRefSites (w : Nat) : Nat := toomPointCount 2*(2*toomPointWidth w 2+4)

def flatFreshChildRightPhysicalBudget (w x : Nat) : Nat :=
  (3*w+4)+childRightPixels w+1+(3*w+4)+(3*w+5)+childRightPixels w+1+(3*w+4)+(2*x+3)

def flatFreshChildRightReferenceBudget (w x : Nat) : Nat :=
  (2*w+4+childRightRefSites w)+(4*w+7+childRightRefSites w)+(2*w+x+6)

/-- The three physical barriers within the actual right arithmetic of
the same active arity-two child. No additional operands or work bank. -/
structure FlatFreshChildRightTrace where
  start : FlatOperandBitState 2
  firstWindow : FlatOperandBitState 2
  firstDone : FlatOperandBitState 2
  firstErase : FlatLimbEraseBitState 2
  firstClean : FlatLimbEraseBitState 2
  secondWindow : FlatOperandBitState 2
  secondDone : FlatOperandBitState 2
  secondErase : FlatLimbEraseBitState 2
  secondClean : FlatLimbEraseBitState 2
  ready : FlatOperandBitState 2

def flatFreshChildRightReadyRef {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (ext : WordHead) : ToomFlatState B 2 :=
  flatRightSecondReadyRef h.layout h.stack marks (flatFreshChildLeftHold h ruler ext) blankToomCallRails
    (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2)) ⟨[],xs⟩ ruler ys

structure FlatFreshChildRightReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (ext : WordHead) (input : FlatOperandBitState 2)
    (t : FlatFreshChildRightTrace) : Prop where
  enter : flatRightFirstEnter ⟨.rightCopy,input⟩ = some t.start
  sameBank : t.start.bank = input.bank
  firstCopy : execute flatRightCopyTick (3*ruler.length+4) t.start = (t.firstWindow,[])
  firstSites : ChargedSegment flatRightSitesTick
    (⟨.site childRightFirstSite,t.firstWindow⟩ : FlatLaterSites 2 childRightFirstLimb)
    ⟨.site childRightLastSite,t.firstDone⟩ [] (childRightPixels ruler.length)
  firstGate : execute flatRightFirstFenceTick 1
    (.sites (⟨.site childRightLastSite,t.firstDone⟩ : FlatLaterSites 2 childRightFirstLimb)) =
      (.eraseGather t.firstErase,[])
  firstSample : WordBitView (t.firstErase.bank (flatRightOperandRole t.firstErase.layout 2))
    ⟨[],paddedWindow ruler.length ys⟩
  firstClean : execute flatLimbEraseBitTick (3*ruler.length+4) t.firstErase = (t.firstClean,[])
  nextWindow : flatLimbWindowEnter t.firstClean =
    some ⟨.limb,t.firstClean.layout,t.firstClean.bank,t.firstClean.stack,t.firstClean.depth⟩
  blank : WordBitView (t.firstClean.bank (flatRightOperandRole t.firstClean.layout 2)) ⟨[],[]⟩
  secondCopy : execute flatRightCopyTick (3*ruler.length+5)
    ⟨.limb,t.firstClean.layout,t.firstClean.bank,t.firstClean.stack,t.firstClean.depth⟩ = (t.secondWindow,[])
  secondSites : ChargedSegment flatRightSitesTick
    (⟨.site childRightFirstSite,t.secondWindow⟩ : FlatLaterSites 2 childRightSecondLimb)
    ⟨.site childRightLastSite,t.secondDone⟩ [] (childRightPixels ruler.length)
  secondSample : WordBitView (t.secondDone.bank (flatRightOperandRole t.secondDone.layout 2))
    ⟨[],toomLimbWord ruler.length ys 1⟩
  secondGate : execute flatRightFirstFenceTick 1
    (.sites (⟨.site childRightLastSite,t.secondDone⟩ : FlatLaterSites 2 childRightSecondLimb)) =
      (.eraseGather t.secondErase,[])
  secondClean : execute flatLimbEraseBitTick (3*ruler.length+4) t.secondErase = (t.secondClean,[])
  restore : execute (flatRightRestoreTick childRightSecondLimb) (2*ys.length+3)
    ⟨.limb,⟨t.secondDone.phase,t.secondClean.layout,t.secondClean.bank,t.secondClean.stack,t.secondClean.depth⟩⟩ =
      (⟨.ready,t.ready⟩,[])
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatFreshChildRightEntryRef h marks xs ruler ext)
    (flatFreshChildRightReadyRef h marks xs ys ruler ext) [] (flatFreshChildRightReferenceBudget ruler.length ys.length)
  layout : t.ready.layout = input.layout
  stack : t.ready.stack = input.stack
  depth : t.ready.depth = input.depth
  other : ∀ x, (∀ v, x ≠ flatRightOperandRole input.layout v) →
    (∀ i, x ≠ flatFanRole input.layout (.right i)) → x ≠ flatOperandDelayRole input.layout →
    t.ready.bank x = input.bank x
  leftPoints : ∀ i, t.ready.bank (flatFanRole t.ready.layout (.left i)) =
    input.bank (flatFanRole input.layout (.left i))
  leftSource : t.ready.bank (flatOperandRole t.ready.layout 0) = input.bank (flatOperandRole input.layout 0)
  rightSource : WordBitView (t.ready.bank (flatRightOperandRole t.ready.layout 0)) ⟨[],ys⟩
  widthView : WordBitView (t.ready.bank (flatRightOperandRole t.ready.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (t.ready.bank (flatRightOperandRole t.ready.layout 2)) ⟨[],[]⟩
  delay : WordBitView (t.ready.bank (flatOperandDelayRole t.ready.layout)) ⟨[],[]⟩
  rightPoints : ∀ i, WordBitView (t.ready.bank (flatFanRole t.ready.layout (.right i)))
    (flatLaterPointBank ruler.length 2 ys 1 (toomPointCount 2) i)

private theorem childRightRawAwayLeft (a : ToomRoleLayout 2) :
    (∀ v, a (.inl 1) ≠ flatOperandRole a v) ∧ (∀ i, a (.inl 1) ≠ flatFanRole a (.left i)) ∧
      a (.inl 1) ≠ flatOperandDelayRole a := by
  refine ⟨?_,?_,?_⟩
  · intro v H
    have X := a.injective H
    fin_cases v
    · exact (by decide : (1:Fin 3) ≠ 0) (Sum.inl.inj X)
    · cases X
    · cases X
  · intro _ H
    have X := a.injective H
    cases X
  · intro H
    have X := a.injective H
    cases X

private theorem childRightLeftRawAway (a : ToomRoleLayout 2) :
    (∀ v, flatOperandRole a 0 ≠ flatRightOperandRole a v) ∧
    (∀ i, flatOperandRole a 0 ≠ flatFanRole a (.right i)) ∧
    flatOperandRole a 0 ≠ flatOperandDelayRole a := by
  refine ⟨?_,?_,(flatOperandDelayAwayWindow a 0).symm⟩
  · intro v H
    fin_cases v
    · have X := a.injective H
      exact (by decide : (0:Fin 3) ≠ 1) (Sum.inl.inj X)
    · have X := a.injective H
      cases X
    · have X := a.injective H
      cases X
  · intro _ H
    have X := a.injective H
    cases X

/-- Continue the exact earlier mounted child's completed-left receipt.
Right input and every physically occupied zero point are inherited
from the actual issued board, through untouched physical pairs. Both
right limbs, all six signed sites and the right rewind run before the
original .ready. No containment dispatch or child outcome is supplied. -/
theorem mountedToomFlatFreshChildRightBits {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (ext : WordHead)
    (issued : FlatLaterOperandIssue 2 ⟨0,by decide⟩ (flatOperandFirstPoint (by decide)))
    (left : FlatFreshChildLeftTrace)
    (Left : FlatFreshChildLeftReceipt h marks xs ruler ext issued left)
    (L : issued.board.layout=h.layout) (RawRef : h.right = ⟨[],ys⟩)
    (Raw : WordBitView (issued.board.bank (issued.board.layout (.inl 1))) ⟨[],ys⟩)
    (Zeros : ∀ i, WordBitView (issued.board.bank (flatFanRole issued.board.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth ruler.length 2) false⟩)
    (Fits : ys.length ≤ 2*ruler.length) :
    ∃ t, FlatFreshChildRightReceipt h marks xs ys ruler ext left.rightCopy t := by
  let hk : 0 < (2 : Nat) := by decide
  let input := left.rightCopy
  let entry : FlatLeftExitBits 2 := ⟨.rightCopy,input⟩
  let hold := flatFreshChildLeftHold h ruler ext
  let p := flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2)
  have FL : input.layout = h.layout := Left.layout.trans L
  have P₀ : WordBitView (input.bank (flatRightOperandRole input.layout 0)) ⟨[],ys⟩ := by
    have H := childRightRawAwayLeft issued.board.layout
    change WordBitView (input.bank (input.layout (.inl 1))) _
    rw [Left.layout,Left.other _ H.1 H.2.1 H.2.2]
    exact Raw
  have P₁ (i : Fin (toomPointCount 2)) : WordBitView (input.bank (flatFanRole input.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth ruler.length 2) false⟩ := by
    rw [Left.layout,Left.other _ (flatRightPointAwayWindow issued.board.layout i)
      (fun a => (flatRightPointNeLeft issued.board.layout a i).symm) (flatRightPointAwayDelay issued.board.layout i)]
    exact Zeros i
  have R₀ : hold.rightSource = ⟨[],ys⟩ := RawRef
  have R₁ (i : Fin (toomPointCount 2)) :
      hold.rightZeros i = ⟨[],List.replicate (toomPointWidth ruler.length 2) false⟩ :=
    (flatFanPreparedWidths ruler i).2.1
  obtain ⟨w₁,s₁,e₁,A₁,B₁,C₁,J₁,L₁,S₁,D₁,_,_,V₁,X₁,Y₁,Z₁,Delay₁,G₁,I₁,K₁⟩ :=
    mountedToomFlatRightFirstBitsWithFrame hk entry rfl ruler ys h.stack marks hold blankToomCallRails p ⟨[],xs⟩
      R₀ R₁ P₀ Left.rulerView Left.scratch Left.delay P₁
  obtain ⟨c₁,w₂,s₂,A₂,I₂,Blank,B₂,C₂,J₂,K₂,V₂,X₂,Y₂,Z₂,D₂⟩ :=
    mountedToomFlatRightSecondSites e₁ G₁ ruler ys h.stack marks hold blankToomCallRails p ⟨[],xs⟩ X₁ Y₁ Z₁ Delay₁ V₁
  obtain ⟨e₂,c₂,out,A₃,B₃,C₃,J₃,K₃,Oₓ,Oᵧ,Oₛ⟩ :=
    mountedToomFlatRightSecondFinish s₂ ruler ys h.stack marks hold blankToomCallRails p ⟨[],xs⟩ Fits X₂ Y₂ Z₂
  let t : FlatFreshChildRightTrace := ⟨{input with phase := .copy},w₁,s₁,e₁,c₁,w₂,s₂,e₂,c₂,out⟩
  have EL : e₁.layout=h.layout := L₁.trans FL
  have SL : s₂.layout=input.layout := K₂.layout.trans L₁
  rw [FL] at J₁
  rw [EL] at J₂
  rw [SL,FL] at J₃
  have Ref : ChargedSegment (toomFlatTick hk) (flatFreshChildRightEntryRef h marks xs ruler ext)
      (flatFreshChildRightReadyRef h marks xs ys ruler ext) [] (flatFreshChildRightReferenceBudget ruler.length ys.length) :=
    (J₁.join J₂).join J₃
  have Lout : out.layout=input.layout := K₃.layout.trans SL
  have Preserve (x : ToomGlobalRole 2) (N : ∀ v, x ≠ flatRightOperandRole input.layout v)
      (Q : ∀ i, x ≠ flatFanRole input.layout (.right i)) (D : x ≠ flatOperandDelayRole input.layout) :
      out.bank x = input.bank x :=
    (K₃.other x (by rw [SL]; exact N 0) (by rw [SL]; exact N 2)).trans
      ((K₂.other x (by rw [L₁]; exact N) (by rw [L₁]; exact Q) (by rw [L₁]; exact D)).trans (K₁ x N Q D))
  have OutLeft (i : Fin (toomPointCount 2)) :
      out.bank (flatFanRole out.layout (.left i))=input.bank (flatFanRole input.layout (.left i)) := by
    rw [Lout]
    have H := flatLeftBankAwayRight input.layout i
    exact Preserve _ H.1 H.2.1 H.2.2
  have OutX : out.bank (flatOperandRole out.layout 0)=input.bank (flatOperandRole input.layout 0) := by
    rw [Lout]
    have H := childRightLeftRawAway input.layout
    exact Preserve _ H.1 H.2.1 H.2.2
  have OutP (i : Fin (toomPointCount 2)) : WordBitView (out.bank (flatFanRole out.layout (.right i)))
      (flatLaterPointBank ruler.length 2 ys 1 (toomPointCount 2) i) := by
    have N0 : flatFanRole s₂.layout (.right i) ≠ flatRightOperandRole s₂.layout 0 := by
      intro E
      have N := s₂.layout.injective E
      cases N
    rw [K₃.layout,K₃.other _ N0 (flatRightPointAwayWindow s₂.layout i 2)]
    exact V₂ i
  have OutD : WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ := by
    have N0 : flatOperandDelayRole s₂.layout ≠ flatRightOperandRole s₂.layout 0 := by
      intro E
      have N := s₂.layout.injective E
      cases N
    rw [K₃.layout,K₃.other _ N0 (flatOperandDelayAwayWindow s₂.layout 2)]
    exact D₂
  exact ⟨t,⟨I₁,rfl,A₁,B₁,C₁,Z₁,A₂,I₂,Blank,B₂,C₂,Z₂,A₃,B₃,C₃,Ref,Lout,
    K₃.stack.trans (K₂.stack.trans S₁),K₃.depth.trans (K₂.depth.trans D₁),Preserve,OutLeft,OutX,
    Oₓ,Oᵧ,Oₛ,OutD,OutP⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
