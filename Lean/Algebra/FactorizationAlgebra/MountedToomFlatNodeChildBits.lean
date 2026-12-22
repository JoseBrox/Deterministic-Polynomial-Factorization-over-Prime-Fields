import FactorizationAlgebra.MountedToomFlatOperandLoopBits
import FactorizationAlgebra.MountedToomFlatBasePrefixBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal right-ready point and work ports after the real bilateral
controller. The reference bank is a view, not a physical copy. -/
def flatNodeReadyPorts {B : Type} {k : Nat} (a : ToomRoleLayout k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead) : ToomPhysicalPorts k :=
  let hold := flatFreshChildLeftHold h ruler extent
  flatLastRightChildPorts a (flatNodeRightHold hold ruler xs) blankToomCallRails ruler ys

private def nodeCommon (k : Nat) (i : Fin 9) : Fin (toomRoleLoanCount k) :=
  Fin.natAdd (toomStackSlots k+toomPointCount k) i

private structure NodeQuiet {k : Nat} (a : ToomRoleLayout k) (x : ToomGlobalRole k) : Prop where
  left : ∀ i, x≠flatOperandRole a i
  right : ∀ i, x≠flatRightOperandRole a i
  stageDelay : x≠flatOperandDelayRole a
  lp : ∀ i, x≠flatFanRole a (.left i)
  rp : ∀ i, x≠flatFanRole a (.right i)

private theorem nodeQuietProduct {k : Nat} (a : ToomRoleLayout k) :
    NodeQuiet a (a (.inl 2)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> (intro E; cases a.injective E)
  · intro i
    fin_cases i <;> (intro E; cases a.injective E)
  · intro E; cases a.injective E
  · intro i E; cases a.injective E
  · intro i E; cases a.injective E

private theorem nodeQuietLoan {k : Nat} (a : ToomRoleLayout k) (r : Fin (toomRoleLoanCount k))
    (L : toomPointCount k+toomPointCount k≤r.val)
    (W0 : r.val≠toomStackSlots k+toomPointCount k+0)
    (W1 : r.val≠toomStackSlots k+toomPointCount k+1)
    (W2 : r.val≠toomStackSlots k+toomPointCount k+2) :
    NodeQuiet a (a (.inr r)) := by
  have B : ∀ i : Fin 3, a (.inr r)≠flatOperandRole a i := by
    intro i
    fin_cases i
    · intro E; cases a.injective E
    · intro E; exact W0 (congrArg Fin.val (Sum.inr.inj (a.injective E)))
    · intro E; exact W1 (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · intro E; cases a.injective E
    · exact B 1
    · exact B 2
  · intro E; exact W2 (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · intro i E
    have D := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change r.val=i.val at D
    have := i.isLt
    omega
  · intro i E
    have D := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change r.val=toomPointCount k+i.val at D
    have := i.isLt
    omega

private theorem nodeQuietFrom {k : Nat} {a b : ToomRoleLayout k} (H : a=b) (x : ToomGlobalRole k) :
    NodeQuiet a x → NodeQuiet b x := by rw [H]; exact id

private theorem nodeNoFan {k : Nat} (r : Fin (toomRoleLoanCount k))
    (L : toomPointCount k+toomPointCount k≤r.val)
    (D : r.val<toomStackSlots k ∨ toomStackSlots k+toomPointCount k≤r.val)
    (C : r.val ≠ toomStackSlots k+toomPointCount k+3) :
    flatFanRoleDecode (.inr r)=none := by
  have A : ¬ r.val<toomPointCount k := by omega
  have B : ¬ r.val<toomPointCount k+toomPointCount k := by omega
  have DN : ¬ (toomStackSlots k≤r.val ∧ r.val<toomStackSlots k+toomPointCount k) := by omega
  simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right DN,ite_eq_right C]

private theorem nodeLoanAwayWidth {k : Nat} (a : ToomRoleLayout k) (r : Fin (toomRoleLoanCount k))
    (L : r.val≠toomStackSlots k+toomPointCount k+0)
    (E : r.val≠toomStackSlots k+toomPointCount k+4) :
    ∀ i, a (.inr r)≠flatRawWidthSelect a i := by
  intro i
  fin_cases i
  · intro H;cases a.injective H
  · intro H;cases a.injective H
  · intro H;exact L (congrArg Fin.val (Sum.inr.inj (a.injective H)))
  · intro H;exact E (congrArg Fin.val (Sum.inr.inj (a.injective H)))

private theorem nodeColdDelay {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    NodeQuiet a (flatFanRole a (.delay i)) := by
  apply nodeQuietLoan
  · change toomPointCount k+toomPointCount k≤toomStackSlots k+i.val
    unfold toomStackSlots
    omega
  all_goals
    change toomStackSlots k+i.val ≠ _
    have := i.isLt
    omega

private theorem nodeColdCommon {k : Nat} (a : ToomRoleLayout k) (i : Fin 9) (H : (3 : Nat) ≤ i.val) :
    NodeQuiet a (a (.inr (nodeCommon k i))) := by
  apply nodeQuietLoan
  · change toomPointCount k+toomPointCount k≤toomStackSlots k+toomPointCount k+i.val
    unfold toomStackSlots
    omega
  all_goals
    change toomStackSlots k+toomPointCount k+i.val ≠ _
    omega

/-- Recover every physical word at the real bilateral endpoint.
The original prepared frame supplies only the preserved lanes.
The newly evaluated left/right rails come exclusively from the
actual operand run. Dissection uses finite banks, not their size. -/
theorem mountedToomFlatNodeReadyOwnership {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    (h : ToomCutoffHold B k) (marks : List Unit) (ruler xs ys : List Bool) (extent : WordHead)
    (j : Fin k) (seed s t : FlatOperandBitState k)
    (A : FlatFreshChildPrepFrameAux seed h marks ruler extent)
    (K : FlatLaterSitesPreserved seed s)
    (R : FlatNodeOperandsReceipt hk H (flatFreshChildLeftHold h ruler extent) blankToomCallRails
      h.stack marks ruler xs ys j s t)
    (Out : h.product.past=[]) (Ext : extent.past=[]) :
    FlatBasePrefixOwned t.layout (flatNodeReadyPorts t.layout h ruler xs ys extent) h.stack marks
      ⟨t.layout,t.bank,t.stack,t.depth⟩ := by
  let a := t.layout
  have L : a=seed.layout := R.layout.trans K.layout
  have Keep (x : ToomGlobalRole k) (Q : NodeQuiet a x) : t.bank x=seed.bank x := by
    have Qs := nodeQuietFrom R.layout _ Q
    have Qe := nodeQuietFrom L _ Q
    exact (R.other x Qs.left Qs.right Qs.stageDelay Qs.lp Qs.rp).trans (K.other x Qe.lp Qe.stageDelay (Qe.left 2))
  have Blank (r : Fin (toomRoleLoanCount k)) (Q : NodeQuiet a (a (.inr r)))
      (W0 : r.val≠toomStackSlots k+toomPointCount k+0) (W4 : r.val≠toomStackSlots k+toomPointCount k+4)
      (N : flatFanRoleDecode (.inr r)=none) :
      WordBitView (t.bank (a (.inr r))) ⟨[],[]⟩ := by
    rw [Keep _ Q,L]
    exact A.blankLoan r (nodeLoanAwayWidth _ r W0 W4) N (by simpa only [L] using Q.left)
  have Target (u : ToomRawTarget k) (Q : NodeQuiet a (flatFanRole a u)) :
      WordBitView (t.bank (flatFanRole a u)) ((flatFanPreparedState ruler).ports u) := by
    rw [Keep _ Q,L]
    simpa only [L] using A.target u (by simpa only [L] using Q.left)
  have OutWord : WordBitView (t.bank (a (.inl 2))) h.product := by
    rw [Keep _ (nodeQuietProduct a),L]
    exact A.output
  have ExtWord : WordBitView (t.bank (a (.inr (nodeCommon k 4)))) extent := by
    rw [Keep _ (nodeColdCommon a 4 (by decide)),L]
    exact A.extentView
  have CommonBlank (v : Fin 9) (V : (5 : Nat) ≤ v.val) :
      WordBitView (t.bank (a (.inr (nodeCommon k v)))) ⟨[],[]⟩ := by
    have Q : (3 : Nat) ≤ v.val := by omega
    apply Blank _ (nodeColdCommon a v Q)
    · change toomStackSlots k+toomPointCount k+v.val≠_; omega
    · change toomStackSlots k+toomPointCount k+v.val≠_; omega
    · apply nodeNoFan
      · change toomPointCount k+toomPointCount k≤toomStackSlots k+toomPointCount k+v.val
        unfold toomStackSlots
        omega
      · right
        change toomStackSlots k+toomPointCount k≤toomStackSlots k+toomPointCount k+v.val
        omega
      · change toomStackSlots k+toomPointCount k+v.val≠_; omega
  have PointBlank (i : Fin (toomPointCount k)) :
      let u := Fin.castAdd 9 (Fin.castAdd (toomPointCount k) (Fin.natAdd (toomPointCount k+toomPointCount k) i))
      WordBitView (t.bank (a (.inr u))) ⟨[],[]⟩ := by
    intro u
    have U : u.val=toomPointCount k+toomPointCount k+i.val := rfl
    have E := i.isLt
    have O : u.val≠toomStackSlots k+toomPointCount k+0 := by rw [U,toomStackSlots];omega
    have I : u.val≠toomStackSlots k+toomPointCount k+1 := by rw [U,toomStackSlots];omega
    have J : u.val≠toomStackSlots k+toomPointCount k+2 := by rw [U,toomStackSlots];omega
    apply Blank u (nodeQuietLoan a u (by rw [U];omega) O I J) O
    · rw [U,toomStackSlots];omega
    · apply nodeNoFan u (by rw [U];omega)
      · left; rw [U,toomStackSlots];omega
      · rw [U,toomStackSlots];omega
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  let groups : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler ys,hold.products⟩
  let pending : ToomPendingReadback k := ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let p := toomRoleFrameHeads groups pending blankToomCallRails
  have Decode := toomRoleDecodeFrame groups pending blankToomCallRails
  have Left (i : Fin (toomPointCount k)) :
      p (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k)
          (Fin.castAdd (toomPointCount k) (Fin.castAdd (toomPointCount k) i))))) =
      flatNodeLeftPoints k ruler xs i :=
    congrArg (fun q : ToomChildSlots k => q.left i) Decode.1
  have Right (i : Fin (toomPointCount k)) :
      p (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k)
          (Fin.castAdd (toomPointCount k) (Fin.natAdd (toomPointCount k) i))))) =
      flatLastRightPoints k ruler ys i :=
    congrArg (fun q : ToomChildSlots k => q.right i) Decode.1
  have Product (i : Fin (toomPointCount k)) :
      p (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k)
          (Fin.natAdd (toomPointCount k+toomPointCount k) i)))) = ⟨[],[]⟩ :=
    congrArg (fun q : ToomChildSlots k => q.product i) Decode.1
  have Delay (i : Fin (toomPointCount k)) :
      p (.inr (flatFanLoan (.delay i))) = (flatFanPreparedState ruler).ports (.delay i) :=
    congrArg (fun q : ToomPendingReadback k => q.finish.delays i) Decode.2.1
  let common : Fin 9 → WordHead := fun i =>
    match i.val with
    | 0 => ⟨[],ruler⟩
    | 1 | 2 => ⟨[],[]⟩
    | 3 => (flatFanPreparedState (k:=k) ruler).ports .accumulator
    | 4 => extent
    | _ => ⟨[],[]⟩
  have Common (i : Fin 9) : p (.inr (nodeCommon k i)) = common i := by
    let original : Fin 9 → WordHead := fun j =>
      match j.val with
      | 0 => pending.rails.ruler
      | 1 => pending.rails.scratch
      | 2 => pending.rails.delay
      | 3 => pending.finish.accumulator
      | 4 => pending.finish.ruler
      | 5 => pending.finish.scratch
      | 6 => blankToomCallRails.left
      | 7 => blankToomCallRails.right
      | _ => blankToomCallRails.product
    change Fin.append (Fin.append (toomChildStackSlots groups) pending.finish.delays) original
      (Fin.natAdd (toomStackSlots k+toomPointCount k) i) = _
    rw [Fin.append_right]
    fin_cases i <;> rfl
  have All (r : ToomGlobalRole k) : WordBitView (t.bank (a r)) (p r) ∧ (p r).past=[] := by
    cases r with
    | inl v =>
      fin_cases v
      · exact ⟨R.leftSource,rfl⟩
      · exact ⟨R.rightSource,rfl⟩
      · exact ⟨OutWord,Out⟩
    | inr v =>
      refine Fin.addCases (fun q => ?_) (fun i => ?_) v
      · refine Fin.addCases (fun q => ?_) (fun i => ?_) q
        · refine Fin.addCases (fun q => ?_) (fun i => ?_) q
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) q
            · erw [Left i]
              exact ⟨R.leftPoints i,by simp [flatNodeLeftPoints,flatLaterPointBank]⟩
            · erw [Right i]
              exact ⟨R.rightPoints i,by simp [flatLastRightPoints,flatLaterPointBank]⟩
          · erw [Product i]
            exact ⟨PointBlank i,rfl⟩
        · erw [Delay i]
          exact ⟨Target (.delay i) (nodeColdDelay a i),rfl⟩
      · have E : p (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) i))=common i := Common i
        erw [E]
        fin_cases i
        · exact ⟨R.rulerView,rfl⟩
        · exact ⟨R.scratch,rfl⟩
        · exact ⟨R.delay,rfl⟩
        · exact ⟨Target .accumulator (nodeColdCommon a 3 (by decide)),rfl⟩
        · exact ⟨ExtWord,Ext⟩
        · exact ⟨CommonBlank 5 (by decide),rfl⟩
        · exact ⟨CommonBlank 6 (by decide),rfl⟩
        · exact ⟨CommonBlank 7 (by decide),rfl⟩
        · exact ⟨CommonBlank 8 (by decide),rfl⟩
  have A' (x : ToomGlobalRole k) : WordBitView (t.bank x) (flatNodeReadyPorts a h ruler xs ys extent x) ∧
      (flatNodeReadyPorts a h ruler xs ys extent x).past=[] := by
    change WordBitView (t.bank x) (p (a.symm x)) ∧ (p (a.symm x)).past=[]
    simpa only [Equiv.apply_symm_apply] using All (a.symm x)
  exact ⟨rfl,fun x => (A' x).1,fun x => (A' x).2,
    by rw [R.stack,K.stack];exact A.stack,by rw [R.depth,K.depth];exact A.depth⟩


inductive FlatNodeChooseBits (k : Nat) (hk : 0<k) where
  | operands (s : FlatNodeOperandsBits k hk)
  | gates (s : FlatFirstChildGateBits k)

private def nodeChooserDone {k : Nat} {hk : 0<k} : FlatNodeOperandsBits k hk → Bool
  | .right (.restore _ ⟨.ready,_⟩) => true
  | _ => false

private def nodeChooserExit {k : Nat} {hk : 0<k} : FlatNodeOperandsBits k hk → FlatNodeChooseBits k hk
  | .right (.restore _ ⟨.ready,b⟩) => .gates ⟨.rightReady,b.layout,b.bank,b.stack,b.depth⟩
  | s => .operands s

/-- Only the reached right-ready phase enables this handoff. One
physical stationary retag and the two genuine scheduler gates are
charged; the latter read or move none of the physical pairs. -/
def flatNodeChooseTick {k : Nat} {hk : 0<k} (H : 1<k) :
    FlatNodeChooseBits k hk → FlatNodeChooseBits k hk × List Bool
  | .operands s => if nodeChooserDone s then (nodeChooserExit s,[])
    else let v := flatNodeOperandsTick H s; (.operands v.1,v.2)
  | .gates q => match q.phase with
    | .rightReady | .childrenChoose =>
      let v := flatFirstChildGateTick (flatOperandFirstPoint hk) q
      (.gates v.1,v.2)
    | _ => (.gates q,[])

private theorem nodeChooserIdle {k : Nat} {hk : 0<k} (H : 1<k) (s : FlatNodeOperandsBits k hk)
    (D : nodeChooserDone s=true) : flatNodeOperandsTick H s=(s,[]) := by
  cases s with
  | left | copy | first => contradiction
  | right s =>
    cases s with
    | run | lastErase => contradiction
    | restore j s =>
      rcases s with ⟨p,_⟩
      cases p <;> first | rfl | contradiction

theorem flatNodeChooserPhysical {k : Nat} {hk : 0<k} (H : 1<k) (t : FlatOperandBitState k) :
    execute (flatNodeChooseTick (hk:=hk) H) 3 (.operands (.right (.restore (flatNodeLastLimb hk) ⟨.ready,t⟩))) =
      (.gates ⟨.roleChoose,t.layout,t.bank,t.stack,t.depth⟩,[]) := rfl

theorem flatNodeChooserReference {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k)
    (marks : List Unit) (ruler xs ys : List Bool) (extent : WordHead) (a : ToomRoleLayout k) :
    let hold := flatFreshChildLeftHold h ruler extent
    ChargedSegment (toomFlatTick hk)
      (flatLastRightReadyRef a h.stack marks (flatNodeRightHold hold ruler xs) blankToomCallRails ruler ys)
      (flatRoutedChildChooseRef h.bank.1 marks a (flatOperandFirstPoint hk)
        (flatNodeReadyPorts a h ruler xs ys extent) h.stack) [] 2 :=
  ⟨2,Nat.le_refl _,rfl⟩

theorem flatNodeReadySelected {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead) (a : ToomRoleLayout k) :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout a i
    let p := flatNodeReadyPorts a h ruler xs ys extent
    routeToomRaw b p 0=flatNodeLeftPoints k ruler xs i ∧
    routeToomRaw b p 1=flatLastRightPoints k ruler ys i ∧
    routeToomRaw b p 2=⟨[],[]⟩ := by
  intro i b p
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  have E := flatFirstChildActualSelection hk a hold ⟨[],ys⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩
    (flatLastRightPoints k ruler ys) blankToomCallRails
  exact ⟨E.2.2.1,E.2.2.2.1,E.2.2.2.2⟩

theorem flatNodeReadySelectedWidths {B : Type} {k : Nat} (hk : 0<k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead) (a : ToomRoleLayout k) :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout a i
    let p := flatNodeReadyPorts a h ruler xs ys extent
    (routeToomRaw b p 0).rest.length=toomPointWidth ruler.length k ∧
    (routeToomRaw b p 1).rest.length=toomPointWidth ruler.length k := by
  intro i b p
  obtain ⟨X,Y,_⟩ := flatNodeReadySelected hk h ruler xs ys extent a
  change routeToomRaw b p 0 = _ at X
  change routeToomRaw b p 1 = _ at Y
  rw [X,Y]
  simp [flatNodeLeftPoints,flatLastRightPoints,flatLaterPointBank,canonicalBits_length]

structure FlatNodeFirstChildReceipt {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (ruler xs ys : List Bool) (extent : WordHead)
    (j : Fin k) (start ready : FlatOperandBitState k) (child : FlatRoutedChildTrace k) : Prop where
  chooser : ChargedSegment (flatNodeChooseTick (hk:=hk) H)
    (.operands (.left (flatNodeLeftRoute (.sites j ⟨.site (flatNextLeftEnd k),start⟩))))
    (.gates ⟨.roleChoose,ready.layout,ready.bank,ready.stack,ready.depth⟩) []
    (flatNodeOperandsPhysicalBudget k ruler.length xs.length ys.length j.val+3)
  owned : FlatBasePrefixOwned ready.layout (flatNodeReadyPorts ready.layout h ruler xs ys extent)
    h.stack marks ⟨ready.layout,ready.bank,ready.stack,ready.depth⟩
  call : FlatRoutedChildReceipt hk h.bank.1 marks ready.layout (flatOperandFirstPoint hk)
    (flatNodeReadyPorts ready.layout h ruler xs ys extent) h.stack
    ⟨ready.layout,ready.bank,ready.stack,ready.depth⟩ child
  phase : child.out.phase = .issued (decide (toomPointWidth ruler.length k≤toomRecursiveCutoff k))
  physicalBound : let i := flatOperandFirstPoint hk
    let p := flatNodeReadyPorts ready.layout h ruler xs ys extent
    let f := flatRoutedChildFrame ready.layout i p h.stack
    3+2+wordFrameBitReceipt (flatRoutedChildFrameTicks ready.layout i p) f+2+1+child.cutoffTicks ≤
      3+flatRoutedChildPhysicalBudget ready.layout i p
  reference :
    let hold := flatFreshChildLeftHold h ruler extent
    let i := flatOperandFirstPoint hk
    let p := flatNodeReadyPorts ready.layout h ruler xs ys extent
    let hh := flatRoutedChildHold h.bank.1 ready.layout i p h.stack
    let x := flatRoutedChildSource ready.layout i p
    ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef start.layout h.stack marks hold blankToomCallRails
        (flatLaterPrefixSite ruler.length xs j (flatNextLeftEnd k) (flatNextLeftPorts ruler xs (j.val+1))))
      ⟨flatCutoffHeir hk hh ⟨[],x⟩ (decide (toomPointWidth ruler.length k≤toomRecursiveCutoff k)),()::marks⟩
      [] (flatNodeOperandsReferenceBudget k ruler.length xs.length ys.length j.val+2+
        flatRoutedChildReferenceBudget ready.layout i p)

set_option maxHeartbeats 500000 in
/-- On the very bank used by the bilateral evaluator, expose the
original chooser zero and execute the real tagged caller save,
unary depth write, and first child's cutoff. Does not execute any
child arithmetic. -/
theorem mountedToomFlatNodeFirstChild {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    (h : ToomCutoffHold B k) (marks : List Unit) (ruler xs ys : List Bool) (extent : WordHead)
    (j : Fin k) (seed s t : FlatOperandBitState k)
    (A : FlatFreshChildPrepFrameAux seed h marks ruler extent)
    (K : FlatLaterSitesPreserved seed s)
    (R : FlatNodeOperandsReceipt hk H (flatFreshChildLeftHold h ruler extent) blankToomCallRails
      h.stack marks ruler xs ys j s t)
    (Out : h.product.past=[]) (Ext : extent.past=[]) :
    ∃ c, FlatNodeFirstChildReceipt hk H h marks ruler xs ys extent j s t c := by
  let p := flatNodeReadyPorts t.layout h ruler xs ys extent
  let i := flatOperandFirstPoint hk
  let b : ToomBaseSixParentBoard k := ⟨t.layout,t.bank,t.stack,t.depth⟩
  have Owned := mountedToomFlatNodeReadyOwnership h marks ruler xs ys extent j seed s t A K R Out Ext
  obtain ⟨c,C⟩ := mountedToomFlatRoutedChild hk h.bank.1 marks t.layout i p h.stack b
    Owned.layout Owned.words Owned.stack Owned.depth Owned.rewound
  obtain ⟨n,N,V⟩ := R.bitRun
  have M := toomChargedRoute (flatNodeOperandsTick H) (flatNodeChooseTick H) nodeChooserDone
    FlatNodeChooseBits.operands nodeChooserExit (nodeChooserIdle H)
    (by intro a D; simp only [flatNodeChooseTick,D,ite_false,Bool.false_eq_true])
    (by intro a D; simp only [flatNodeChooseTick,D,ite_true]) V rfl
  have Gate : ChargedSegment (flatNodeChooseTick (hk:=hk) H)
      (.gates ⟨.rightReady,t.layout,t.bank,t.stack,t.depth⟩)
      (.gates ⟨.roleChoose,t.layout,t.bank,t.stack,t.depth⟩) [] 2 := ⟨2,Nat.le_refl _,rfl⟩
  obtain ⟨m,M,E⟩ := M.join Gate
  have Ref := R.refRun
  rw [← R.layout] at Ref
  have CRef := C.reference
  have Width := (flatNodeReadySelectedWidths hk h ruler xs ys extent t.layout).1
  change (flatRoutedChildSource t.layout i p).length = toomPointWidth ruler.length k at Width
  rw [Width] at CRef
  have Bound := C.physicalBound
  refine ⟨c,⟨⟨m,by omega,E⟩,Owned,C,by rw [C.cutoffPhase,Width],?_,?_⟩⟩
  · change 3+2+wordFrameBitReceipt (flatRoutedChildFrameTicks t.layout i p)
      (flatRoutedChildFrame t.layout i p h.stack)+2+1+c.cutoffTicks≤3+flatRoutedChildPhysicalBudget t.layout i p
    omega
  · rw [← R.layout]
    exact (Ref.join (flatNodeChooserReference hk h marks ruler xs ys extent t.layout)).join CRef

end PrimeFieldTapeLedger.ReducedAddTape
