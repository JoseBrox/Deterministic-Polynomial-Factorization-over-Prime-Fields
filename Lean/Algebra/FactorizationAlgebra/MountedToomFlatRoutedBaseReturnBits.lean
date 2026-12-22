import FactorizationAlgebra.MountedToomFlatRoutedChildBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def mixedReference {B : Type} {k : Nat} (h : ToomCutoffHold B k) (marks : List Unit)
    (xs : List Bool) (live : SchoolbookProductState) : ToomFlatState B k :=
  let enter := (mountedToomRoleBase B k).enter (flatCutoffPorts h ⟨[],xs⟩) h.layout h.stack
  ⟨.base {enter with live:=live},marks⟩

private def routedBaseReadyRef {B : Type} {k : Nat} (h : ToomCutoffHold B k) (marks : List Unit)
    (xs ys : List Bool) : ToomFlatState B k :=
  mixedReference h marks xs
    (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩)

private def mixedRefDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private theorem mixedRefIdle (s : SchoolbookProductState) (H : mixedRefDone s=true) :
    schoolbookProductTick s=(s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem mixedRefAdvance {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k) (marks : List Unit)
    (xs : List Bool) (s : SchoolbookProductState) (N : mixedRefDone s=false) :
    toomFlatTick hk (mixedReference h marks xs s) =
      let q := schoolbookProductTick s
      (mixedReference h marks xs q.1,q.2) := by
  cases s <;> first | rfl | contradiction

private theorem mixedReferencePrefix {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k) (marks : List Unit)
    (xs : List Bool) (n : Nat) (s stop : SchoolbookProductState)
    (E : execute schoolbookProductTick n s=(stop,[])) :
    ChargedSegment (toomFlatTick hk)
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
      rw [show m+1=Nat.succ m by omega,execute.eq_2,mixedRefAdvance hk h marks xs s D]
      change ((execute (toomFlatTick hk) m
        (mixedReference h marks xs (schoolbookProductTick s).1)).1,
        (schoolbookProductTick s).2++(execute (toomFlatTick hk) m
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

theorem flatRoutedBaseArithmeticRef {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k) (marks : List Unit)
    (xs ys : List Bool) (Loan : h.bank.2=toomRoleBlankLoans k)
    (R : h.right=⟨[],ys⟩) (O : h.product=⟨[],[]⟩) :
    ChargedSegment (toomFlatTick hk)
      ⟨flatCutoffHeir hk h ⟨[],xs⟩ true,marks⟩ (routedBaseReadyRef h marks xs ys)
      [] (schoolbookBaseBudget xs.length ys.length) := by
  let src := schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩
  let stop := SchoolbookProductState.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩
  obtain ⟨n,N,E⟩ := mountedSchoolbookBase xs ys
  have L := mixedReferencePrefix hk h marks xs n src stop E
  have Start : mixedReference h marks xs src = ⟨flatCutoffHeir hk h ⟨[],xs⟩ true,marks⟩ := by
    unfold mixedReference flatCutoffHeir flatCutoffPorts
    rw [ite_eq_left rfl]
    simp only [mountedToomRoleBase]
    rw [Loan,R,O]
    rfl
  rw [Start] at L
  obtain ⟨m,M,F⟩ := L
  exact ⟨m,by omega,F⟩

private theorem routedBaseNonparkAway {k : Nat} (a : ToomRoleLayout k)
    (j : Fin (toomRoleLoanCount k)) (H : j.val<toomStackSlots k+toomPointCount k+6) :
    ∀ q, a (.inr j)≠toomBaseSixRole a q := by
  intro q E
  have K := toomBaseSixDecodeRole a q
  rw [← E,Equiv.symm_apply_apply] at K
  have N : ¬ toomStackSlots k+toomPointCount k+6 ≤ j.val := by omega
  simp only [toomBaseSixDecode,dite_eq_right N] at K
  contradiction

/-- Turn the exact issued cutoff and actual clean execution for any
scheduled child into caller-pop admission. The three touched work
loans come from the physical sweep, and every other loan is still
blank from this child's actual pushed frame. -/
theorem flatRoutedBaseSavedParentView {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {s : ToomBaseSixParentBoard k} {t : FlatRoutedChildTrace k}
    (P : FlatRoutedChildReceipt hk bank marks a i p z s t)
    (ys : List Bool) (done : ToomBaseSixState k) :
    let start : ToomBaseSixState k := ⟨.seed .left,t.out.layout,t.out.bank,t.out.stack,t.out.depth⟩
    let xs := flatRoutedChildSource a i p
    ToomBaseSixReceipt start done xs ys →
    ToomBaseSixSavedParentView a i p z marks done (flatMixedParentRaw xs ys) := by
  intro start xs C
  let b := toomChildRoleLayout a i
  have L₀ : start.layout=b := P.layout
  have L : done.layout=b := C.keep.layout.trans L₀
  refine ⟨C.phase,L,?_,?_,?_,?_⟩
  · intro j
    let n := toomStackSlots k+toomPointCount k+6
    change WordBitView (done.bank (b (.inr j))) _
    by_cases J : j.val<n
    · rw [C.keep.other (b (.inr j)) (by rw [L₀]; exact routedBaseNonparkAway b j J)]
      have V := P.words (b (.inr j))
      simp only [b,flatCutoffWords,routeToomPhysical,flatRoutedChildHold,Equiv.symm_apply_apply,Sum.elim_inr,toomRoleBlankLoans] at V
      exact V
    · let q : Fin 3 := ⟨j.val-n,by have := j.isLt; unfold toomRoleLoanCount at this; dsimp only [n] at J ⊢; omega⟩
      have E : toomRolePark q = (Sum.inr j : ToomGlobalRole k) := by
        apply congrArg Sum.inr
        apply Fin.ext
        change toomStackSlots k+toomPointCount k+(6+(j.val-n))=j.val
        dsimp only [n] at J ⊢
        omega
      have V := C.clean q
      simp only [toomBaseSixCell,toomBaseSixRole,Fin.addCases_right,L,E] at V
      exact V
  · rw [C.keep.stack]; exact P.stack
  · rw [C.keep.depth]; exact P.depthView
  · intro q
    change WordBitView (done.bank (b (.inl q))) _
    rw [← L]
    fin_cases q <;> first | exact C.left | exact C.right | exact C.product

/-- Any genuine scheduled base child, not just site zero. Its
physical issued triple feeds the checked six-pair multiplier and
the real arity-specific frame return, without preparing a new
board. One reference segment covers actual cutoff-to-parent-choose
through original arithmetic and original same-frame restoration. -/
theorem mountedToomFlatRoutedBaseReturn {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {s : ToomBaseSixParentBoard k} {t : FlatRoutedChildTrace k}
    (P : FlatRoutedChildReceipt hk bank marks a i p z s t)
    (R : ∀ x, (p x).past=[])
    (Fit : (flatRoutedChildSource a i p).length≤toomRecursiveCutoff k)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    let h := flatRoutedChildHold bank a i p z
    let xs := flatRoutedChildSource a i p
    let ys := h.right.rest
    let start : ToomBaseSixState k := ⟨.seed .left,t.out.layout,t.out.bank,t.out.stack,t.out.depth⟩
    ∃ done d f parent, toomBaseSixFromCutoff t.out=some start ∧ ToomBaseSixReceipt start done xs ys ∧
      ToomBaseSixSavedParentReceipt a i p z marks done (flatMixedParentRaw xs ys) d f parent ∧
      ChargedSegment (toomFlatTick hk)
        ⟨flatCutoffHeir hk h ⟨[],xs⟩ true,()::marks⟩
        (toomBaseSixParentNextRef bank marks a i p z (flatMixedParentRaw xs ys))
        [] (schoolbookBaseBudget xs.length ys.length+(toomBaseSixPopFrameRefTicks a i p+4)) := by
  intro h xs ys start
  have Loan : h.bank.2=toomRoleBlankLoans k := rfl
  have A : t.out.phase=.issued true := by
    have H := P.cutoffPhase
    rw [decide_eq_true Fit] at H
    exact H
  have X : h.right=⟨[],ys⟩ := by
    have D : h.right.past=[] := R (toomChildRoleLayout a i (.inl 1))
    have U (w : WordHead) (E : w.past=[]) : w=⟨[],w.rest⟩ := by
      rcases w with ⟨past,rest⟩
      change past=[] at E
      subst past
      rfl
    exact U _ D
  obtain ⟨done,Enter,C⟩ := mountedToomFlatBaseSixCutoff h t.out xs ys A P.layout P.words Loan X Blank
  have V := flatRoutedBaseSavedParentView P ys done C
  obtain ⟨d,f,parent,Q⟩ := mountedToomFlatBaseSixSavedParentPop a i p z marks done (flatMixedParentRaw xs ys) V R
  have Base := flatRoutedBaseArithmeticRef hk h (()::marks) xs ys Loan X Blank
  have Later := flatBaseSixParentPopRef hk bank marks a i p z xs ys R
  have Same : routedBaseReadyRef h (()::marks) xs ys=
      toomBaseSixChildReadyRef bank marks a i p z xs ys := by
    unfold routedBaseReadyRef mixedReference toomBaseSixChildReadyRef flatCutoffPorts
    rw [show (flatRoutedChildHold bank a i p z).right=⟨[],ys⟩ from X,
      show (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩ from Blank]
    rfl
  rw [Same] at Base
  exact ⟨done,d,f,parent,Enter,C,Q,Base.join Later⟩

end PrimeFieldTapeLedger.ReducedAddTape
