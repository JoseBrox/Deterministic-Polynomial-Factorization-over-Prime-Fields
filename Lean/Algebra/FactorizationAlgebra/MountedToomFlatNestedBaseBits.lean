import FactorizationAlgebra.MountedToomFlatChildRightBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def nestedId : ToomRoleLayout 2 := Equiv.refl _
private def nestedSite : Fin (toomPointCount 2) := flatOperandFirstPoint (by decide)
private def nestedPoints (xs ruler : List Bool) : ToomPoints 2 :=
  flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2)

def flatFreshChildNestedHold {B : Type} (h : ToomCutoffHold B 2) (xs ruler : List Bool)
    (extent : WordHead) : ToomRightHold B 2 :=
  let f := flatFreshChildLeftHold h ruler extent
  ⟨f.workspace,⟨[],xs⟩,nestedPoints xs ruler,f.products,f.finish⟩

def flatFreshChildNestedBank {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (extent : WordHead) : ToomPhysicalPorts 2 :=
  flatFirstChildPhysical a (flatFreshChildNestedHold h xs ruler extent)
    ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ (nestedPoints ys ruler) blankToomCallRails

private def NestedQuiet (x : ToomGlobalRole 2) : Prop :=
  (∀ v, x ≠ flatOperandRole nestedId v) ∧
  (∀ v, x ≠ flatRightOperandRole nestedId v) ∧
  (∀ i, x ≠ flatFanRole nestedId (.left i)) ∧
  (∀ i, x ≠ flatFanRole nestedId (.right i)) ∧ x ≠ flatOperandDelayRole nestedId

private instance (x : ToomGlobalRole 2) : Decidable (NestedQuiet x) := by
  unfold NestedQuiet
  infer_instance

private def NestedUntouched (j : Fin (toomRoleLoanCount 2)) : Prop :=
  (∀ v, (Sum.inr j : ToomGlobalRole 2) ≠ flatRawWidthSelect nestedId v) ∧
  flatFanRoleDecode (.inr j) = none

private instance (j : Fin (toomRoleLoanCount 2)) : Decidable (NestedUntouched j) := by
  unfold NestedUntouched
  infer_instance

private theorem nestedRightRole (a : ToomRoleLayout 2) (v : Fin 3) :
    flatRightOperandRole a v = a (flatRightOperandRole nestedId v) := by
  fin_cases v <;> rfl

private theorem nestedWidthRole (a : ToomRoleLayout 2) (v : Fin 4) :
    flatRawWidthSelect a v = a (flatRawWidthSelect nestedId v) := by
  fin_cases v <;> rfl

/-- The ready bank for the contained call is constructed from the
actual saved preparation and the two completed operand passes.
The nine side slots are checked along with the points and raw rails. -/
theorem mountedToomFlatFreshChildNestedBank {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (extent : WordHead)
    (issued : FlatLaterOperandIssue 2 ⟨0,by decide⟩ (flatOperandFirstPoint (by decide)))
    (left : FlatFreshChildLeftTrace) (right : FlatFreshChildRightTrace)
    (A : FlatFreshChildPrepFrameAux issued.board h marks ruler extent)
    (L : FlatFreshChildLeftReceipt h marks xs ruler extent issued left)
    (R : FlatFreshChildRightReceipt h marks xs ys ruler extent left.rightCopy right) :
    ∀ x, WordBitView (right.ready.bank x) (flatFreshChildNestedBank right.ready.layout h xs ys ruler extent x) := by
  let s := issued.board
  let a := s.layout
  let out := right.ready
  have OL : out.layout=a := R.layout.trans L.layout
  have Keep (x : ToomGlobalRole 2) (N : NestedQuiet x) :
      out.bank (out.layout x) = s.bank (a x) := by
    have H₀ (v : Fin 3) : a x ≠ flatOperandRole a v := fun E => N.1 v (a.injective E)
    have H₁ (v : Fin 3) : a x ≠ flatRightOperandRole a v := by
      rw [nestedRightRole]
      exact fun E => N.2.1 v (a.injective E)
    have P₀ (i : Fin (toomPointCount 2)) : a x ≠ flatFanRole a (.left i) :=
      fun E => N.2.2.1 i (a.injective E)
    have P₁ (i : Fin (toomPointCount 2)) : a x ≠ flatFanRole a (.right i) :=
      fun E => N.2.2.2.1 i (a.injective E)
    have D : a x ≠ flatOperandDelayRole a := fun E => N.2.2.2.2 (a.injective E)
    have RP := R.other (a x) (by rw [L.layout]; exact H₁)
      (by rw [L.layout]; exact P₁) (by rw [L.layout]; exact D)
    rw [OL,RP,L.other _ H₀ P₀ D]
  have B (j : Fin (toomRoleLoanCount 2)) (N : NestedQuiet (.inr j)) (U : NestedUntouched j) :
      WordBitView (out.bank (out.layout (.inr j))) ⟨[],[]⟩ := by
    rw [Keep _ N]
    exact A.blankLoan j (fun v => by rw [nestedWidthRole]; exact fun E => U.1 v (a.injective E)) U.2
      (fun v E => N.1 v (a.injective E))
  have T (t : ToomRawTarget 2) (N : NestedQuiet (.inr (flatFanLoan t))) :
      WordBitView (out.bank (flatFanRole out.layout t)) ((flatFanPreparedState ruler).ports t) := by
    change WordBitView (out.bank (out.layout (.inr (flatFanLoan t)))) _
    rw [Keep _ N]
    exact A.target t (fun v E => N.1 v (a.injective E))
  have X₀ : WordBitView (out.bank (out.layout (.inl 0))) ⟨[],xs⟩ := by
    change WordBitView (out.bank (flatOperandRole out.layout 0)) _
    rw [R.leftSource]
    exact L.leftSource
  have X₁ : WordBitView (out.bank (out.layout (.inl 1))) ⟨[],ys⟩ := R.rightSource
  have X₂ : WordBitView (out.bank (out.layout (.inl 2))) h.product := by
    rw [Keep _ (by decide)]
    exact A.output
  have Y (i : Fin (toomPointCount 2)) : WordBitView (out.bank (flatFanRole out.layout (.left i)))
      (nestedPoints xs ruler i) := by
    rw [R.leftPoints]
    exact L.points i
  have Z (i : Fin (toomPointCount 2)) : WordBitView (out.bank (flatFanRole out.layout (.right i)))
      (nestedPoints ys ruler i) := R.rightPoints i
  have Ext : WordBitView (out.bank (flatRawExtentRole out.layout)) extent := by
    change WordBitView (out.bank (out.layout (.inr (flatRawExtentSlot 2)))) _
    rw [Keep _ (by decide)]
    exact A.extentView
  suffices H : ∀ c : ToomGlobalRole 2, WordBitView (out.bank (out.layout c))
      (flatRightReadyLogical (flatFreshChildNestedHold h xs ruler extent)
        ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ (nestedPoints ys ruler) blankToomCallRails c) by
    intro x
    change WordBitView (out.bank x) (flatFreshChildNestedBank out.layout h xs ys ruler extent x)
    simpa only [flatFreshChildNestedBank,flatFirstChildPhysical,Equiv.apply_symm_apply] using H (out.layout.symm x)
  intro c
  cases c with
  | inl v =>
    fin_cases v <;> first | exact X₀ | exact X₁ | exact X₂
  | inr v =>
    fin_cases v
    · exact Y ⟨0,by decide⟩
    · exact Y ⟨1,by decide⟩
    · exact Y ⟨2,by decide⟩
    · exact Z ⟨0,by decide⟩
    · exact Z ⟨1,by decide⟩
    · exact Z ⟨2,by decide⟩
    · exact B ⟨6,by decide⟩ (by decide) (by decide)
    · exact B ⟨7,by decide⟩ (by decide) (by decide)
    · exact B ⟨8,by decide⟩ (by decide) (by decide)
    · exact T (.delay ⟨0,by decide⟩) (by decide)
    · exact T (.delay ⟨1,by decide⟩) (by decide)
    · exact T (.delay ⟨2,by decide⟩) (by decide)
    · exact R.widthView
    · exact R.scratch
    · exact R.delay
    · exact T .accumulator (by decide)
    · exact Ext
    · exact B ⟨17,by decide⟩ (by decide) (by decide)
    · exact B ⟨18,by decide⟩ (by decide) (by decide)
    · exact B ⟨19,by decide⟩ (by decide) (by decide)
    · exact B ⟨20,by decide⟩ (by decide) (by decide)

private theorem nestedPast {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (extent : WordHead) (X : extent.past=[]) (Y : h.product.past=[]) :
    ∀ x, (flatFreshChildNestedBank a h xs ys ruler extent x).past=[] := by
  intro x
  unfold flatFreshChildNestedBank flatFirstChildPhysical
  cases a.symm x with
  | inl v => fin_cases v <;> first | rfl | exact Y
  | inr v => fin_cases v <;> first | rfl | exact X

private theorem nestedWordFramePrefixAppend {Tag : Type} (words : Nat → List Bool) (n : Nat)
    (old suffix : List (WordFrameCell Tag)) :
    wordFramePrefix words n (old++suffix) = wordFramePrefix words n old ++ suffix := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordFramePrefix,ih,List.append_assoc,List.cons_append]

theorem flatFreshChildNestedStackSuffix (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (old : ToomRoleStack 2) :
    toomRoleImage a nestedSite p old = toomRoleImage a nestedSite p [] ++ old := by
  unfold toomRoleImage wordFrameImage
  exact nestedWordFramePrefixAppend _ _ [_] old

structure FlatFreshChildNestedBaseTrace where
  saved : WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2)
  depth : Unit → ContinuationBitTape
  cutoffTicks : Nat
  out : FlatCutoffBitState 2 (toomRecursiveCutoff 2)

def flatFreshChildNestedBasePhysicalBudget (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (q : Nat) : Nat :=
  2*flatFirstChildFrameRefTicks (by decide) a p + 7 + (4*q+5)

def flatFreshChildNestedCutoff {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (extent : WordHead) : ToomCutoffHold B 2 :=
  flatFirstChildCutoffHold (by decide) a (flatFreshChildNestedBank a h xs ys ruler extent) h.stack h.bank.1

structure FlatFreshChildNestedBaseReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (extent : WordHead) (input : FlatOperandBitState 2)
    (t : FlatFreshChildNestedBaseTrace) : Prop where
  gates : let b := toomChildRoleLayout input.layout nestedSite
    execute (flatFirstChildGateTick nestedSite) 4 ⟨.rightReady,input.layout,input.bank,input.stack,input.depth⟩ =
      (⟨.frame,b,input.bank,input.stack,input.depth⟩,[])
  save : let b := toomChildRoleLayout input.layout nestedSite
    let p := flatFreshChildNestedBank input.layout h xs ys ruler extent
    let f := flatFirstChildFrame (by decide) input.layout p h.stack
    let n := flatFirstChildFrameRefTicks (by decide) input.layout p
    execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect b))
      (wordFrameBitReceipt n f) ⟨.main f.phase,input.bank,input.stack⟩ = (t.saved,[])
  saved : t.saved.phase = .main .pushed
  issue : let b := toomChildRoleLayout input.layout nestedSite
    execute (flatFirstChildGateTick nestedSite) 2 ⟨.saved,b,t.saved.bank,t.saved.stack,input.depth⟩ =
      (⟨.request,b,t.saved.bank,t.saved.stack,input.depth⟩,[])
  depthPush : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 1 ⟨.write (),input.depth⟩ =
    (⟨.written,t.depth⟩,[])
  selectedSame : ∀ j : Fin 3, let b := toomChildRoleLayout input.layout nestedSite
    t.saved.bank (b (.inl j)) = input.bank (b (.inl j))
  cutoffRun : let b := toomChildRoleLayout input.layout nestedSite
    execute (flatCutoffBitTick true) t.cutoffTicks (flatCutoffBitStart b t.saved.bank t.saved.stack t.depth) = (t.out,[])
  cutoffCap : t.cutoffTicks ≤ 4*toomPointWidth ruler.length 2+5
  base : t.out.phase = .issued true
  layout : t.out.layout = toomChildRoleLayout input.layout nestedSite
  leftSlot : t.out.layout (.inl 0) = flatFanRole input.layout (.left nestedSite)
  rightSlot : t.out.layout (.inl 1) = flatFanRole input.layout (.right nestedSite)
  sameStack : t.out.stack = t.saved.stack
  sameDepth : t.out.depth = t.depth
  stack : let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
    ContinuationBitView (toomContinuationCodec 2) t.out.stack hh.stack
  older : let p := flatFreshChildNestedBank input.layout h xs ys ruler extent
    let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
    hh.stack = toomRoleImage input.layout nestedSite p [] ++ h.stack
  depth : ContinuationBitView toomDepthBitCodec t.out.depth (()::marks)
  inputWords : let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
    ∀ x, WordBitView (t.out.bank x) (flatCutoffWords hh (nestedPoints xs ruler nestedSite) x)
  selectedRight : (flatFreshChildNestedCutoff input.layout h xs ys ruler extent).right = nestedPoints ys ruler nestedSite
  blankProduct : (flatFreshChildNestedCutoff input.layout h xs ys ruler extent).product = ⟨[],[]⟩
  reference : let p := flatFreshChildNestedBank input.layout h xs ys ruler extent
    let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatFreshChildRightReadyRef h marks xs ys ruler extent)
      ⟨flatCutoffHeir (by decide) hh (nestedPoints xs ruler nestedSite) true,()::marks⟩ []
      (flatFirstChildFrameRefTicks (by decide) input.layout p+7+(2*toomPointWidth ruler.length 2+3))

/-- The genuine contained child issues the base branch on the same
released roles at any verified cutoff-covered width. Its parent frame
is added over the prior parent's already saved frame. Stops before the
first base arithmetic tick, with no supplied product or return. -/
theorem mountedToomFlatNestedBaseBits {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (extent : WordHead)
    (issued : FlatLaterOperandIssue 2 ⟨0,by decide⟩ (flatOperandFirstPoint (by decide)))
    (left : FlatFreshChildLeftTrace) (right : FlatFreshChildRightTrace)
    (A : FlatFreshChildPrepFrameAux issued.board h marks ruler extent)
    (L : FlatFreshChildLeftReceipt h marks xs ruler extent issued left)
    (R : FlatFreshChildRightReceipt h marks xs ys ruler extent left.rightCopy right)
    (Lay : issued.board.layout=h.layout) (X : extent.past=[]) (Y : h.product.past=[])
    (Q : toomPointWidth ruler.length 2 ≤ toomRecursiveCutoff 2) :
    ∃ t, FlatFreshChildNestedBaseReceipt h marks xs ys ruler extent right.ready t := by
  let hk : 0 < (2 : Nat) := by decide
  let s := right.ready
  let hold := flatFreshChildNestedHold h xs ruler extent
  let p := flatFreshChildNestedBank s.layout h xs ys ruler extent
  let i := nestedSite
  let b := toomChildRoleLayout s.layout i
  let q := toomPointWidth ruler.length 2
  let word := nestedPoints xs ruler i
  let hh := flatFreshChildNestedCutoff s.layout h xs ys ruler extent
  have W := mountedToomFlatFreshChildNestedBank h marks xs ys ruler extent issued left right A L R
  have S : ContinuationBitView (toomContinuationCodec 2) s.stack h.stack := by
    rw [R.stack,L.stack]
    exact A.stack
  have U : ContinuationBitView toomDepthBitCodec s.depth marks := by
    rw [R.depth,L.depth]
    exact A.depth
  have Width : word.rest.length=q := canonicalBits_length _ _
  have Word : (⟨[],word.rest⟩ : WordHead)=word := rfl
  obtain ⟨saved,depth,m,out,G,Push,Ph,Issue,DepthPush,Raw,Stack,Cap,Run,CP,Views,Stack',Depth',Sel0,Sel1,
    RR,PR,Ref⟩ := mountedToomFlatFirstChildBits hk s h.stack marks hold blankToomCallRails ⟨[],ys⟩
      ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ (nestedPoints ys ruler) W S U (nestedPast s.layout h xs ys ruler extent X Y)
  have True : decide (word.rest.length ≤ toomRecursiveCutoff 2) = true := by rw [Width]; exact decide_eq_true Q
  change m ≤ 4*min word.rest.length (toomRecursiveCutoff 2)+5 at Cap
  rw [Width,Nat.min_eq_left Q] at Cap
  change out.phase = .issued (decide (word.rest.length ≤ toomRecursiveCutoff 2)) at CP
  rw [True] at CP
  change ChargedSegment (toomFlatTick hk)
    (flatRightOperandRef s.layout h.stack marks hold blankToomCallRails
      (.ready (nestedPoints ys ruler) ⟨⟨[],ys⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩))
    ⟨flatCutoffHeir hk hh word (decide (word.rest.length ≤ toomRecursiveCutoff 2)),()::marks⟩
    [] (flatFirstChildFrameRefTicks hk s.layout p+7+(2*min word.rest.length (toomRecursiveCutoff 2)+3)) at Ref
  rw [True,Width,Nat.min_eq_left Q] at Ref
  have OS := flatCutoffBitPreserved true m (flatCutoffBitStart (T := toomRecursiveCutoff 2) b saved.bank saved.stack depth)
  rw [show execute (flatCutoffBitTick true) m (flatCutoffBitStart b saved.bank saved.stack depth)=(out,[]) from Run] at OS
  have IN : (flatRightOperandRef s.layout h.stack marks hold blankToomCallRails
      (.ready (nestedPoints ys ruler) ⟨⟨[],ys⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)) =
      flatFreshChildRightReadyRef h marks xs ys ruler extent := by
    rw [show s.layout=h.layout from R.layout.trans (L.layout.trans Lay)]
    rfl
  rw [IN] at Ref
  have Old : hh.stack=toomRoleImage s.layout i p [] ++ h.stack :=
    flatFreshChildNestedStackSuffix s.layout p h.stack
  refine ⟨⟨saved,depth,m,out⟩,⟨G,Push,Ph,Issue,DepthPush,Raw,Run,Cap,CP,OS.layout,?_,?_,
    OS.stack,OS.depth,Stack',Old,Depth',Views,RR,PR,Ref⟩⟩
  · rw [OS.layout]; exact Sel0
  · rw [OS.layout]; exact Sel1

/-- The measured source, selected sibling operand and blank result
remain on the actual three raw bit-pair heads at base issue. -/
theorem flatFreshChildNestedBasePorts {B : Type} {h : ToomCutoffHold B 2} {marks : List Unit}
    {xs ys ruler : List Bool} {extent : WordHead} {input : FlatOperandBitState 2} {t : FlatFreshChildNestedBaseTrace}
    (T : FlatFreshChildNestedBaseReceipt h marks xs ys ruler extent input t) :
    WordBitView (t.out.bank (t.out.layout (.inl 0))) (nestedPoints xs ruler nestedSite) ∧
    WordBitView (t.out.bank (t.out.layout (.inl 1))) (nestedPoints ys ruler nestedSite) ∧
    WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ := by
  let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
  let w := nestedPoints xs ruler nestedSite
  have E (j : Fin 3) : t.out.layout (.inl j)=hh.layout (.inl j) := by rw [T.layout]; rfl
  have H (j : Fin 3) : WordBitView (t.out.bank (t.out.layout (.inl j)))
      (flatCutoffWords hh w (hh.layout (.inl j))) := by
    rw [E]
    exact T.inputWords _
  have E₀ : flatCutoffWords hh w (hh.layout (.inl 0))=w := by
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have E₁ : flatCutoffWords hh w (hh.layout (.inl 1))=hh.right := by
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have E₂ : flatCutoffWords hh w (hh.layout (.inl 2))=hh.product := by
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have H₀ := H 0
  have H₁ := H 1
  have H₂ := H 2
  rw [E₀] at H₀
  rw [E₁,T.selectedRight] at H₁
  rw [E₂,T.blankProduct] at H₂
  exact ⟨H₀,H₁,H₂⟩

end PrimeFieldTapeLedger.ReducedAddTape
