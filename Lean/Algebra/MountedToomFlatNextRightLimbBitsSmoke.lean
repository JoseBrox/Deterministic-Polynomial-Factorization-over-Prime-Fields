import FactorizationAlgebra.MountedToomFlatNextRightLimbBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNextRightLimbFixture

private theorem hk : 0 < (3 : Nat) := by decide
private def j₀ : Fin 3 := 0
private def j₁ : Fin 3 := 1
private def j₂ : Fin 3 := 2
private theorem H₀ : j₀.val+1<3 := by decide
private theorem H₁ : j₁.val+1<3 := by decide
private def ruler : List Bool := List.replicate 13 false
private def low : List Bool := false::true::List.replicate 11 false
private def mid : List Bool := true::List.replicate 12 false
private def high : List Bool := false::true::List.replicate 10 false
private def src : List Bool := low++mid++high
private def leftBits : List Bool :=
  (true::List.replicate 12 false)++(false::true::List.replicate 11 false)++(true::true::List.replicate 10 false)
private def left : WordHead := ⟨[],leftBits⟩
private def leftPoints (i : Fin (toomPointCount 3)) : WordHead :=
  ⟨[],canonicalBits 31 ((![1,6,17,34,57] : Fin 5 → Nat) i)⟩
private def answer (i : Fin (toomPointCount 3)) : Nat := (![2,5,12,23,38] : Fin 5 → Nat) i
private def zero : WordHead := ⟨[],List.replicate 31 false⟩
private def blank : WordHead := ⟨[],[]⟩
private def z : ToomRoleStack 3 := [.data false]
private def marked : List Unit := [()]
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (.inr (flatOperandScratchSlot 3)) (toomRolePark 1))
private def finish : ToomFrameFinish 3 :=
  ⟨fun i => (flatFanPreparedState (k:=3) ruler).ports (.delay i),
    (flatFanPreparedState (k:=3) ruler).ports .accumulator,⟨[],List.replicate 76 false⟩,blank,blank⟩
private def hold : ToomLeftHold Unit 3 := ⟨(),⟨[],src⟩,fun _ => zero,fun _ => blank,finish⟩
private def rightHold : ToomRightHold Unit 3 := ⟨(),left,leftPoints,hold.products,finish⟩

private def nominal (x : ToomGlobalRole 3) : WordHead :=
  if x=.inl 0 then left else if x=.inl 1 then ⟨[],src⟩
  else if x=.inr (flatRawLimbSlot 3) then ⟨[],ruler⟩
  else if x=.inr (flatRawExtentSlot 3) then finish.ruler
  else match flatFanRoleDecode x with
    | some (.left i) => leftPoints i
    | some (.right _) => zero
    | some (.delay i) => finish.delays i
    | some .accumulator => finish.accumulator
    | none => blank

private def bank (x : ToomGlobalRole 3) := wordBitMount (nominal (layout.symm x))
private def start : FlatOperandBitState 3 :=
  ⟨.copy,layout,bank,continuationBitMount (toomContinuationCodec 3) z,continuationBitMount toomDepthBitCodec marked⟩

private theorem nominalLeft (i : Fin (toomPointCount 3)) :
    nominal (.inr (flatFanLoan (.left i)))=leftPoints i := by
  fin_cases i <;> rfl

private theorem nominalRight (i : Fin (toomPointCount 3)) :
    nominal (.inr (flatFanLoan (.right i)))=zero := by
  fin_cases i <;> rfl

private theorem initialLeftPoint (i : Fin (toomPointCount 3)) :
    WordBitView (start.bank (flatFanRole start.layout (.left i))) (leftPoints i) := by
  change WordBitView (wordBitMount (nominal (layout.symm (layout (.inr (flatFanLoan (.left i))))))) _
  rw [Equiv.symm_apply_apply,nominalLeft]
  exact wordBitMount_view _

private theorem initialRightPoint (i : Fin (toomPointCount 3)) :
    WordBitView (start.bank (flatFanRole start.layout (.right i))) ⟨[],List.replicate 31 false⟩ := by
  change WordBitView (wordBitMount (nominal (layout.symm (layout (.inr (flatFanLoan (.right i))))))) _
  rw [Equiv.symm_apply_apply,nominalRight]
  exact wordBitMount_view _

private theorem leftPointNotRight (a : ToomRoleLayout 3) (i j : Fin (toomPointCount 3)) :
    flatFanRole a (.left i) ≠ flatFanRole a (.right j) := flatRightPointNeLeft a i j

private theorem rawAway (a : ToomRoleLayout 3) :
    ∀ v, a (.inl 0)≠flatRightOperandRole a v := by
  intro v E
  fin_cases v <;> (have H := a.injective E; cases H)

private theorem leftAround (a : ToomRoleLayout 3) (i : Fin (toomPointCount 3)) :
    ∀ v, flatFanRole a (.left i)≠flatRightOperandRole a v := by
  intro v
  fin_cases v
  · intro E
    have H := a.injective E
    cases H
  · exact flatFirstLimbPointAwayWindow a i 1
  · exact flatFirstLimbPointAwayWindow a i 2

private theorem rawAround (a : ToomRoleLayout 3) (i : Fin (toomPointCount 3)) :
    a (.inl 0)≠flatFanRole a (.right i) := by
  intro E
  have H := a.injective E
  cases H

private theorem rawAwayDelay (a : ToomRoleLayout 3) : a (.inl 0)≠flatOperandDelayRole a := by
  intro E
  have H := a.injective E
  cases H

private theorem leftDelay (a : ToomRoleLayout 3) (i : Fin (toomPointCount 3)) :
    flatFanRole a (.left i)≠flatOperandDelayRole a := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val=22 at H
  have L := i.isLt
  change i.val<5 at L
  omega

private theorem firstPoints (i : Fin (toomPointCount 3)) :
    flatLaterPointBank ruler.length 3 src j₀.val (toomPointCount 3) i =
      ⟨[],canonicalBits 31 (represented id (paddedWindow ruler.length src))⟩ := by
  rw [flatLaterPointBank,ite_eq_left i.isLt]
  change (⟨[],canonicalBits 31 (flatOperandPrefix ruler.length 3 src 1 i.val)⟩ : WordHead)=_
  rw [flatRightFirstPrefixOne ruler.length 3 src hk]

private theorem firstEraseRef :
    flatRightFirstEraseRef hk layout z marked hold blankToomCallRails leftPoints left ruler src =
      flatNextRightEraseRef layout z marked rightHold blankToomCallRails ruler src j₀ := by
  have E : flatFirstLimbPointWord (k:=3) (toomPointCount 3) 31
       (canonicalBits 31 (represented id (paddedWindow ruler.length src))) =
       flatLaterPointBank ruler.length 3 src j₀.val (toomPointCount 3) := by
    funext j
    rw [firstPoints,flatFirstLimbPointWord,ite_eq_left j.isLt]
  unfold flatRightFirstEraseRef flatNextRightEraseRef
  change flatRightOperandRef layout z marked rightHold blankToomCallRails
      (.erase j₀ ⟨.gather,[],low⟩ (flatFirstLimbPointWord (toomPointCount 3) 31
        (canonicalBits 31 (represented id (paddedWindow ruler.length src))))
        (flatNextLeftPorts ruler src 1) ⟨[],[]⟩) = _
  rw [E]
  rfl

set_option maxHeartbeats 1300000 in
/-- Authentic arity-three right copy entry with already mounted left
rails. After that single input mount, all right windows and sites run
on the same bank. The final partial limb reads twelve real bits and
pads only the scratch; none of the completed left words move. -/
theorem sameBankArity3RightLastLimb38 :
    ∃ (copied afterFirst : FlatOperandBitState 3) (e : FlatLimbEraseBitState 3)
      (afterSecond out : FlatOperandBitState 3),
      execute flatRightCopyTick 43 start=(copied,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site 0,copied⟩ : FlatLaterSites 3 j₀)
        ⟨.site (flatNextLeftEnd 3),afterFirst⟩ [] 650 ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site (flatNextLeftEnd 3),afterFirst⟩ : FlatLaterSites 3 j₀))=(.eraseGather e,[]) ∧
      FlatNextRightFromEraseReceipt hk rightHold blankToomCallRails z marked ruler src j₀ H₀ e afterSecond ∧
      ChargedSegment flatNextRightLimbTick (.terminal j₁ ⟨.site (flatNextLeftEnd 3),afterSecond⟩)
        (.sites j₂ ⟨.site (flatNextLeftEnd 3),out⟩) [] 740 ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightCopyEntryRef hk layout z marked hold blankToomCallRails leftPoints left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
        (flatRightOperandRef layout z marked rightHold blankToomCallRails
          (flatLaterPrefixSite 13 src j₂ (flatNextLeftEnd 3) (flatNextLeftPorts ruler src 3))) [] 1139 ∧
      WordBitView (afterSecond.bank (flatRightOperandRole afterSecond.layout 0)) ⟨(low++mid).reverse,high⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 0)) ⟨src.reverse,[]⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],high++[false]⟩ ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.right i))) ⟨[],canonicalBits 31 (answer i)⟩) ∧
      (∀ i, out.bank (flatFanRole layout (.left i))=start.bank (flatFanRole layout (.left i))) ∧
      out.bank (layout (.inl 0))=start.bank (layout (.inl 0)) ∧ out.layout=layout ∧
      out.stack=start.stack ∧ out.depth=start.depth := by
  obtain ⟨copied,b,e,WC,SC,Gate,Ref,EL,ES,ED,RawL,PointsL,PointsR,X,Y,C,D,Phase,_⟩ :=
    mountedToomFlatRightFirstBits hk ⟨.rightCopy,start⟩ rfl ruler src z marked hold blankToomCallRails leftPoints left
      rfl (fun _ => rfl) (by exact wordBitMount_view _) (by exact wordBitMount_view _)
      (by exact wordBitMount_view _) (by exact wordBitMount_view _) initialRightPoint
  have V : FlatNextRightLimbView (flatNextRightEraseBoard e) ruler src j₀ :=
    ⟨fun i => (firstPoints i).symm ▸ PointsR i,D,C,X,Y⟩
  obtain ⟨midBoard,M⟩ := mountedToomFlatNextRightFromErase hk rightHold blankToomCallRails z marked ruler src j₀ H₀ e Phase V
  obtain ⟨out,Bits,Ref₂,V₂,K₂⟩ :=
    mountedToomFlatNextRightLimb hk rightHold blankToomCallRails z marked ruler src j₁ H₁ midBoard M.view
  have ML : midBoard.layout=layout := M.keep.layout.trans EL
  have OL : out.layout=layout := K₂.layout.trans ML
  change e.layout=layout at EL
  have Re := M.refRun
  rw [EL,← firstEraseRef] at Re
  rw [ML] at Ref₂
  have Full := (Ref.join Re).join Ref₂
  have Value (i : Fin (toomPointCount 3)) :
      WordBitView (out.bank (flatFanRole out.layout (.right i))) ⟨[],canonicalBits 31 (answer i)⟩ := by
    have E : flatLaterPointBank ruler.length 3 src j₂.val (toomPointCount 3) i=⟨[],canonicalBits 31 (answer i)⟩ := by
      fin_cases i <;> rfl
    have W := V₂.points i
    change WordBitView (out.bank (flatFanRole out.layout (.right i))) (flatLaterPointBank ruler.length 3 src j₂.val (toomPointCount 3) i) at W
    rw [E] at W
    exact W
  have KeepPoints (i : Fin (toomPointCount 3)) :
      out.bank (flatFanRole layout (.left i))=start.bank (flatFanRole layout (.left i)) := by
    have A := K₂.other (flatFanRole layout (.left i)) (by rw [ML]; exact leftAround layout i)
      (by rw [ML]; exact leftDelay layout i) (by rw [ML]; exact leftPointNotRight layout i)
    have E := M.keep.other (flatFanRole layout (.left i)) (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact leftAround layout i)
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact leftDelay layout i) (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact leftPointNotRight layout i)
    have F := PointsL i
    rw [EL] at F
    exact A.trans (E.trans F)
  have KeepRaw : out.bank (layout (.inl 0))=start.bank (layout (.inl 0)) := by
    have A := K₂.other (layout (.inl 0)) (by rw [ML]; exact rawAway layout)
      (by rw [ML]; exact rawAwayDelay layout) (by rw [ML]; exact rawAround layout)
    have E := M.keep.other (layout (.inl 0))
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact rawAway layout)
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact rawAwayDelay layout)
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact rawAround layout)
    rw [EL] at RawL
    exact A.trans (E.trans RawL)
  exact ⟨copied,b,e,midBoard,out,WC,SC,Gate,M,Bits,Full,M.view.source,V₂.source,V₂.sample,Value,
    KeepPoints,KeepRaw,OL,K₂.stack.trans (M.keep.stack.trans ES),K₂.depth.trans (M.keep.depth.trans ED)⟩

end ToomFlatNextRightLimbFixture
