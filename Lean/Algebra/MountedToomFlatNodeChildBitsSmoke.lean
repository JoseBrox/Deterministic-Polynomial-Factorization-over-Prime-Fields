import FactorizationAlgebra.MountedToomFlatNodeChildBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNodeChildFixture

private theorem hk : 0 < (3 : Nat) := by decide
private theorem H : 1 < (3 : Nat) := by decide
private def j : Fin 3 := ⟨0,hk⟩
private def i : Fin (toomPointCount 3) := flatOperandFirstPoint hk
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl 0) (.inl 1)).trans
    ((Equiv.swap (.inr (flatFanLoan (.left i))) (toomRolePark 0)).trans
      (Equiv.swap (.inr (flatOperandScratchSlot 3)) (toomRolePark 1)))
private def xs : List Bool := canonicalBits 20 3 ++ canonicalBits 20 5 ++ canonicalBits 19 1
private def ys : List Bool := canonicalBits 20 2 ++ canonicalBits 20 7 ++ canonicalBits 19 2
private def ruler : List Bool := List.replicate 20 false
private def extent : WordHead := ⟨[],List.replicate (xs.length+ys.length) false⟩
private def h : ToomCutoffHold Unit 3 :=
  ⟨((),toomRoleBlankLoans 3),⟨[],ys⟩,⟨[],[]⟩,layout,[]⟩
private def start : FlatCutoffBitState 3 (toomRecursiveCutoff 3) :=
  flatCutoffBitStart layout (fun x => wordBitMount (flatCutoffWords h ⟨[],xs⟩ x))
    (continuationBitMount (toomContinuationCodec 3) []) (continuationBitMount toomDepthBitCodec [])

private theorem XL : xs.length=59 := by simp [xs,canonicalBits_length]
private theorem YL : ys.length=59 := by simp [ys,canonicalBits_length]
private theorem Pad : xs.length<3*ruler.length ∧ ys.length<3*ruler.length := by rw [XL,YL]; decide
private theorem unchangedRightPoint (a : ToomRoleLayout 3) (u v : Fin (toomPointCount 3)) :
    flatFanRole a (.right u) ≠ flatFanRole a (.left v) := Ne.symm (flatRightPointNeLeft a v u)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
/-- Actual 59-bit arity-three nonidentity node, both mounted operand
evaluations, chooser zero, and actual physical 38-bit child gate.
The original two inputs enter only once. The result lane is still
blank; the child has been routed, not multiplied. -/
theorem actual_arity3_width59_first_child :
    ∃ (m : Nat) (cut : FlatCutoffBitState 3 (toomRecursiveCutoff 3))
      (s : FlatLaterOperandIssue 3 j i) (first out : FlatOperandBitState 3) (child : FlatRoutedChildTrace 3),
      execute (flatCutoffBitTick true) m start=(cut,[]) ∧ cut.phase=.issued false ∧
      (∃ (left mid : FlatRawLeftBitState 3) (tailIn tail : FlatRawTailBitState 3) (b : Nat)
        (fan fanOut : FlatFanBitState 3) (windowIn windowOut : FlatOperandBitState 3),
        flatRawLeftEnter hk cut=some left ∧ left.bank=cut.bank ∧
        execute flatRawLeftBitTick 60 left=(mid,[]) ∧ flatRawTailEnter mid=some tailIn ∧
        tailIn.bank=mid.bank ∧ execute (flatRawTailBitTick true) b tailIn=(tail,[]) ∧
        flatFanEnter tail=some fan ∧ fan.bank=tail.bank ∧
        execute flatFanIngressBitTick (flatFanIngressBitBudget 3 20) ⟨.run,fan⟩=(⟨.layer,fanOut⟩,[]) ∧
        flatOperandEnter ⟨.layer,fanOut⟩=some windowIn ∧ windowIn.bank=fanOut.bank ∧
        execute flatOperandBitTick 65 windowIn=(windowOut,[]) ∧
        execute flatLaterOperandIssueTick 1 ⟨false,.ready,windowOut⟩=(s,[])) ∧
      ChargedSegment flatLaterSitesTick (⟨.pass i s.phase,s.board⟩ : FlatLaterSites 3 j)
        ⟨.site (flatNextLeftEnd 3),first⟩ [] 789 ∧
      FlatNodeFirstChildReceipt hk H h [] ruler xs ys extent j first out child ∧
      out.layout=layout ∧ out.stack=start.stack ∧ out.depth=start.depth ∧
      child.out.phase=.issued false ∧ toomBaseSixFromCutoff child.out=none ∧
      WordBitView (child.out.bank (child.out.layout (.inl 0))) ⟨[],canonicalBits 38 3⟩ ∧
      WordBitView (child.out.bank (child.out.layout (.inl 1))) ⟨[],canonicalBits 38 2⟩ ∧
      WordBitView (child.out.bank (child.out.layout (.inl 2))) ⟨[],[]⟩ := by
  let hold := flatFreshChildLeftHold h ruler extent
  obtain ⟨_C, m,cut,_m,CR,Cp,Keep,W,Z,D⟩ :=
    mountedToomFlatCutoffBits hk h [] xs start.bank start.stack start.depth
      (fun _ => wordBitMount_view _) (continuationBitMount_view _ _) (continuationBitMount_view _ _)
  have Cp' : cut.phase=.issued false := by
    rw [Cp,XL]
    rfl
  obtain ⟨w,left,mid,tailIn,tail,b,fan,fanOut,windowIn,windowOut,s,lo,hi,
    LE,LB,LR,TE,TB,_TCap,TR,FE,FB,FR,WE,WB,WR,Issue,Active,_SE,_SV,SL,SZ,SD,_Prod,Raw,X,Y,View,Zero,Aux,_Ref⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h [] xs ys cut Cp' Keep.layout rfl rfl W Z D
  have E : w=20 := by rw [XL] at lo hi; omega
  subst w
  have SL' : s.board.layout=h.layout := SL.trans Keep.layout
  obtain ⟨first,F,RF,V,K⟩ := mountedToomFlatNodeFirstSites hk h [] ruler xs extent s Active SL' View X Y
  have Raw0 : WordBitView (first.bank (flatRightOperandRole first.layout 0)) ⟨[],ys⟩ := by
    rw [K.layout,K.other _ (fun u E => by cases s.board.layout.injective E) (by
      intro E;cases s.board.layout.injective E) (flatRightOperandSourceAway s.board.layout 2)]
    exact Raw
  have Zero0 (u : Fin (toomPointCount 3)) :
      WordBitView (first.bank (flatFanRole first.layout (.right u))) ⟨[],List.replicate 38 false⟩ := by
    rw [K.layout,K.other _ (unchangedRightPoint s.board.layout u)
      (flatRightPointAwayDelay s.board.layout u) (flatRightPointAwayWindow s.board.layout u 2)]
    exact Zero u
  obtain ⟨out,Q⟩ := mountedToomFlatBilateralOperandLoop hk H hold blankToomCallRails [] [] ruler xs ys
    (Nat.le_of_lt Pad.1) (Nat.le_of_lt Pad.2) j first V rfl
    (fun u => (flatFanPreparedWidths ruler u).2.1) Raw0 Zero0
  have FL : first.layout=layout := K.layout.trans SL'
  obtain ⟨child,C⟩ := mountedToomFlatNodeFirstChild h [] ruler xs ys extent j s.board first out Aux K Q rfl rfl
  let p := flatNodeReadyPorts out.layout h ruler xs ys extent
  let b₀ := toomChildRoleLayout out.layout i
  let hc := flatRoutedChildHold h.bank.1 out.layout i p []
  have Child : child.out.phase=.issued false := C.phase
  have FL : out.layout=layout := Q.layout.trans FL
  have NoBase : toomBaseSixFromCutoff child.out=none := by
    simp only [toomBaseSixFromCutoff,Child]
  have Sel := flatNodeReadySelected hk h ruler xs ys extent out.layout
  have Left :
      routeToomRaw b₀ p 0=⟨[],canonicalBits 38 3⟩ := by
    exact Sel.1
  have Right :
      routeToomRaw b₀ p 1=⟨[],canonicalBits 38 2⟩ := Sel.2.1
  have V (v : Fin 3) : WordBitView (child.out.bank (b₀ (.inl v)))
      (flatCutoffWords hc ⟨[],flatRoutedChildSource out.layout i p⟩ (b₀ (.inl v))) :=
    C.call.words _
  have BLayout : hc.layout=b₀ := rfl
  have Word0 : WordBitView (child.out.bank (child.out.layout (.inl 0))) ⟨[],canonicalBits 38 3⟩ := by
    rw [C.call.layout]
    have Q0 := V 0
    have E : flatRoutedChildSource out.layout i p=canonicalBits 38 3 := congrArg WordHead.rest Left
    have P0 : flatCutoffWords hc ⟨[],flatRoutedChildSource out.layout i p⟩ (b₀ (.inl 0)) =
        ⟨[],flatRoutedChildSource out.layout i p⟩ := by
      unfold flatCutoffWords routeToomPhysical
      rw [BLayout,Equiv.symm_apply_apply]
      rfl
    rw [P0,E] at Q0
    exact Q0
  have Word1 : WordBitView (child.out.bank (child.out.layout (.inl 1))) ⟨[],canonicalBits 38 2⟩ := by
    rw [C.call.layout]
    have Q1 := V 1
    have E : flatCutoffWords hc ⟨[],flatRoutedChildSource out.layout i p⟩ (b₀ (.inl 1))=
        routeToomRaw b₀ p 1 := by
      unfold flatCutoffWords routeToomPhysical
      rw [BLayout,Equiv.symm_apply_apply]
      rfl
    rw [E,Right] at Q1
    exact Q1
  have Word2 : WordBitView (child.out.bank (child.out.layout (.inl 2))) ⟨[],[]⟩ := by
    rw [C.call.layout]
    have Q2 := V 2
    have E : flatCutoffWords hc ⟨[],flatRoutedChildSource out.layout i p⟩ (b₀ (.inl 2))=
        routeToomRaw b₀ p 2 := by
      unfold flatCutoffWords routeToomPhysical
      rw [BLayout,Equiv.symm_apply_apply]
      rfl
    have Blank : routeToomRaw b₀ p 2=⟨[],[]⟩ := Sel.2.2
    rw [E,Blank] at Q2
    exact Q2
  exact ⟨m,cut,s,first,out,child,CR,Cp',
    ⟨left,mid,tailIn,tail,b,fan,fanOut,windowIn,windowOut,LE,LB,by simpa only [XL] using LR,
      TE,TB,TR,FE,FB,FR,WE,WB,WR,Issue⟩,
    F,C,FL,Q.stack.trans (K.stack.trans (SZ.trans Keep.stack)),Q.depth.trans (K.depth.trans (SD.trans Keep.depth)),
    Child,NoBase,Word0,Word1,Word2⟩

theorem first_chooser_local_bound :
    flatNodeOperandsPhysicalBudget 3 20 59 59 0+3=4925 ∧
    toomRecursiveCutoff 3<toomPointWidth 20 3 := by decide

end ToomFlatNodeChildFixture
