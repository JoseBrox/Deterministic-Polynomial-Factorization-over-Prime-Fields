import FactorizationAlgebra.MountedToomFlatRightSecondBits
import FactorizationAlgebra.MountedToomFrameBits

namespace PrimeFieldTapeLedger.ReducedAddTape

def flatRightReadyLogical {B : Type} {k : Nat} (h : ToomRightHold B k)
    (right ruler scratch delay : WordHead) (points : ToomPoints k) (park : ToomCallRails) :
    ToomPhysicalPorts k :=
  toomRoleFrameHeads ⟨h.leftOperands,points,h.products⟩
    ⟨⟨h.leftSource,right,ruler,scratch,delay⟩,h.finish⟩ park

def flatFirstChildPhysical {B : Type} {k : Nat} (a : ToomRoleLayout k) (h : ToomRightHold B k)
    (right ruler scratch delay : WordHead) (points : ToomPoints k) (park : ToomCallRails) :
    ToomPhysicalPorts k := fun x => flatRightReadyLogical h right ruler scratch delay points park (a.symm x)

def flatFirstChildFrame {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) : ToomRoleFrame k :=
  let i := flatOperandFirstPoint hk
  let b := toomChildRoleLayout a i
  wordFramePushInput ⟨compactToomRoleLayout a,i⟩ (routeToomLoans b p) z

def flatFirstChildFrameRefTicks {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) : Nat :=
  let b := toomChildRoleLayout a (flatOperandFirstPoint hk)
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount k)+3*toomRoleLoanCount k+2

def flatFirstChildCutoffHold {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (workspace : B) : ToomCutoffHold B k :=
  let b := toomChildRoleLayout a (flatOperandFirstPoint hk)
  let r := routeToomRaw b p
  ⟨(workspace,toomRoleBlankLoans k),r 1,r 2,b,toomRoleImage a (flatOperandFirstPoint hk) p z⟩

private def childRoleRef {B : Type} {k : Nat} (marks : List Unit)
    (s : ToomRoleArithmeticState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k) : ToomFlatState B k :=
  ⟨.toom (.layer (.sites s)),marks⟩

private def childPushed {k : Nat} (s : ToomRoleFrame k) : Bool :=
  match s.phase with | .pushed => true | _ => false

private theorem childPushedIdle {k : Nat} (s : ToomRoleFrame k) (H : childPushed s = true) :
    wordFrameTick s = (s,[]) := by
  rcases s with ⟨ph,_,_⟩
  cases ph <;> first | rfl | contradiction

private theorem childFrameWordPorts {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount k) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

theorem flatFirstChildFrameRefRun {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (R : ∀ j, (p j).past=[]) :
    execute wordFrameTick (flatFirstChildFrameRefTicks hk a p) (flatFirstChildFrame hk a p z) =
      (⟨.pushed,toomRoleBlankLoans k,toomRoleImage a (flatOperandFirstPoint hk) p z⟩,[]) := by
  let i := flatOperandFirstPoint hk
  let b := toomChildRoleLayout a i
  have P := mountedWordFramePush (toomRoleLoanCount k) (toomFrameBitWords b p) (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag k) z
  rw [childFrameWordPorts b p R] at P
  exact P

/-- Direct run of the original flat controller. It performs the
right-ready gate, enters real site scheduling, issues actual site
zero, saves the frame, reifies the child packet, then starts its
width probe with one real unary depth push. No child is simulated. -/
theorem flatRightReadyFirstChildRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (right ruler scratch delay : WordHead) (points : ToomPoints k)
    (R : ∀ j, (flatFirstChildPhysical a hold right ruler scratch delay points park j).past=[])
    (X : (points (flatOperandFirstPoint hk)).past = [])
    (Y : ((hold.leftOperands (flatOperandFirstPoint hk))).past = []) :
    let p := flatFirstChildPhysical a hold right ruler scratch delay points park
    let i := flatOperandFirstPoint hk
    let hh := flatFirstChildCutoffHold hk a p z hold.workspace
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (.ready points ⟨right,ruler⟩ scratch delay))
      (flatCutoffRef hh (()::marks) (flatCutoffStart (hold.leftOperands i).rest))
      [] (flatFirstChildFrameRefTicks hk a p+7) := by
  intro p i hh
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let f := flatFirstChildFrame hk a p z
  let stop : ToomRoleFrame k := ⟨.pushed,toomRoleBlankLoans k,toomRoleImage a i p z⟩
  let start := flatRightOperandRef a z marks hold park (.ready points ⟨right,ruler⟩ scratch delay)
  let save := fun s => childRoleRef marks (.saving hold.workspace (.push b raw s []))
  let arrive := fun (s : ToomRoleFrame k) => childRoleRef (B := B) marks
    (.saving hold.workspace (toomGlobalRoleTick (.push b raw s [])).1)
  have Gate : execute (toomFlatTick hk) 4 start = (save f,[]) := by
    have I : i.val < toomPointCount k := i.isLt
    -- First actual right-ready, role-own, choose, then call transitions.
    let g₁ : ToomFlatState B k := ⟨.toom (.layer (.live
      (.children (.choose ⟨0,by omega⟩ hold.workspace ⟨hold.leftOperands,points,hold.products⟩)
        ⟨⟨hold.leftSource,right,ruler,scratch,delay⟩,hold.finish⟩) park a z)),marks⟩
    let g₂ := childRoleRef (B := B) marks (.choose ⟨0,by omega⟩ hold.workspace a p z)
    let g₃ := childRoleRef (B := B) marks (.saving hold.workspace (.ready a p z none [.call i]))
    have A : toomFlatTick hk start = (g₁,[]) := rfl
    have C : toomFlatTick hk g₁ = (g₂,[]) := rfl
    have D : toomFlatTick hk g₂ = (g₃,[]) := by
      cases k with
      | zero => omega
      | succ k => rfl
    have F : toomFlatTick hk g₃ = (save f,[]) := rfl
    simp only [execute.eq_2,execute.eq_1,A,C,D,F,List.nil_append]
  have F : ChargedSegment (toomFlatTick hk) start (save f) [] 4 := ⟨4,Nat.le_refl _,Gate⟩
  have Push : ChargedSegment (toomFlatTick hk) (save f) (arrive stop) [] (flatFirstChildFrameRefTicks hk a p+1) :=
    toomChargedRoute wordFrameTick (toomFlatTick hk) childPushed save arrive childPushedIdle
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
      (flatFirstChildFrameRefRun hk a p z R) rfl
  have Raw0 : raw 0 = hold.leftOperands i := by
    rw [show raw 0 = p (a (toomRolePoint i 0)) from routeToomActualSite _ _ _ _]
    simp only [p,flatFirstChildPhysical,Equiv.symm_apply_apply]
    exact (toomRoleFrameSite ⟨hold.leftOperands,points,hold.products⟩
      ⟨⟨hold.leftSource,right,ruler,scratch,delay⟩,hold.finish⟩ park i).1
  have Input : raw 0 = ⟨[],(hold.leftOperands i).rest⟩ := by
    rw [Raw0]
    cases E : hold.leftOperands i
    rw [E] at Y
    cases Y
    rfl
  have StartChild : execute (toomFlatTick hk) 2 (arrive stop) =
      (flatCutoffRef hh (()::marks) (flatCutoffStart (hold.leftOperands i).rest),[]) := by
    have J : execute (toomFlatTick hk) 2 (arrive stop) =
        (flatCutoffRef hh (()::marks) ⟨.probe ⟨0,by omega⟩,raw 0⟩,[]) := by
      have Ready : (toomGlobalRoleTick (.push b raw stop [])).1 =
          .ready b (routeToomPhysical b raw (toomRoleBlankLoans k)) stop.stack none [] := by
        simp only [toomGlobalRoleTick]
        split
        · change ToomRoleMachine.ready b _ stop.stack none [] = _
          simp [stop]
        · rename_i h; exact False.elim (h rfl)
      unfold arrive
      rw [Ready]
      have C : toomFlatTick hk
          (childRoleRef marks (.saving hold.workspace (.ready b
            (routeToomPhysical b raw (toomRoleBlankLoans k)) stop.stack none []))) =
          (childRoleRef marks (.active (.inl (⟨(hold.workspace,routeToomLoans b (routeToomPhysical b raw (toomRoleBlankLoans k))),
            (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 0,
            (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 1,
            (routeToomRaw b (routeToomPhysical b raw (toomRoleBlankLoans k))) 2⟩,b,stop.stack))),[]) := rfl
      rw [routeToomRawPhysical,routeToomLoansPhysical] at C
      simp only [execute.eq_2,execute.eq_1,C,List.nil_append]
      rfl
    rw [J,Input]
    rfl
  have Q : ChargedSegment (toomFlatTick hk) (arrive stop)
      (flatCutoffRef hh (()::marks) (flatCutoffStart (hold.leftOperands i).rest)) [] 2 :=
    ⟨2,Nat.le_refl _,StartChild⟩
  obtain ⟨n,C,E⟩ := (F.join Push).join Q
  exact ⟨n,by omega,E⟩


inductive FlatFirstChildGate where
  | rightReady | childrenChoose | roleChoose | callSite | frame
  | saved | packet | request

structure FlatFirstChildGateBits (k : Nat) where
  phase : FlatFirstChildGate
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

/-- Only the actual finite role selection changes the carried
permutation. The four ingress gates and two return-from-save gates
do not modify either data or occupied tracks. -/
def flatFirstChildGateTick {k : Nat} (i : Fin (toomPointCount k)) (s : FlatFirstChildGateBits k) :
    FlatFirstChildGateBits k × List Bool :=
  (match s.phase with
   | .rightReady => {s with phase := .childrenChoose}
   | .childrenChoose => {s with phase := .roleChoose}
   | .roleChoose => {s with phase := .callSite}
   | .callSite => {s with phase := .frame,layout := toomChildRoleLayout s.layout i}
   | .saved => {s with phase := .packet}
   | .packet => {s with phase := .request}
   | .frame | .request => s,[])

theorem flatFirstChildActualSelection {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (hold : ToomRightHold B k) (right ruler scratch delay : WordHead) (points : ToomPoints k)
    (park : ToomCallRails) :
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout a i
    let p := flatFirstChildPhysical a hold right ruler scratch delay points park
    b (.inl 0) = flatFanRole a (.left i) ∧
    b (.inl 1) = flatFanRole a (.right i) ∧
    routeToomRaw b p 0 = hold.leftOperands i ∧ routeToomRaw b p 1 = points i ∧
    routeToomRaw b p 2 = hold.products i := by
  intro i b p
  have C (r : Fin 3) : b (.inl r) = a (toomRolePoint i r) := by
    simp [b,toomChildRoleLayout,toomRoleSelected]
  have F (r : Fin 3) : routeToomRaw b p r =
      flatRightReadyLogical hold right ruler scratch delay points park (toomRolePoint i r) := by
    rw [routeToomRaw,C]
    simp only [p,flatFirstChildPhysical,Equiv.symm_apply_apply]
  have E := toomRoleFrameSite ⟨hold.leftOperands,points,hold.products⟩
    ⟨⟨hold.leftSource,right,ruler,scratch,delay⟩,hold.finish⟩ park i
  have L0 : toomRolePoint i 0 = .inr (flatFanLoan (.left i)) := by
    apply congrArg Sum.inr
    apply Fin.ext
    change i.val+0*toomPointCount k=i.val
    simp
  have L1 : toomRolePoint i 1 = .inr (flatFanLoan (.right i)) := by
    apply congrArg Sum.inr
    apply Fin.ext
    change i.val+1*toomPointCount k=toomPointCount k+i.val
    simp [Nat.add_comm]
  exact ⟨(C 0).trans (congrArg a L0),(C 1).trans (congrArg a L1),(F 0).trans E.1,(F 1).trans E.2.1,(F 2).trans E.2.2⟩

theorem flatFirstChildCutoffWord {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (workspace : B) (source : WordHead) (r : Fin 3) :
    let b := toomChildRoleLayout a (flatOperandFirstPoint hk)
    flatCutoffWords (flatFirstChildCutoffHold hk a p z workspace) source (b (.inl r)) =
      if r=0 then source else routeToomRaw b p r := by
  intro b
  simp only [flatCutoffWords,flatFirstChildCutoffHold,b,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
  fin_cases r <;> rfl

private theorem childCutoffWordsFromFrame {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (workspace : B)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape)
    (Cl : ∀ j, WordBitView (bank (toomChildRoleLayout a (flatOperandFirstPoint hk) (.inr j))) ⟨[],[]⟩)
    (Rw : ∀ j : Fin 3, WordBitView (bank (toomChildRoleLayout a (flatOperandFirstPoint hk) (.inl j)))
      (routeToomRaw (toomChildRoleLayout a (flatOperandFirstPoint hk)) p j)) :
    ∀ x, WordBitView (bank x)
      (flatCutoffWords (flatFirstChildCutoffHold hk a p z workspace)
        (routeToomRaw (toomChildRoleLayout a (flatOperandFirstPoint hk)) p 0) x) := by
  let b := toomChildRoleLayout a (flatOperandFirstPoint hk)
  intro x
  have E : x=b (b.symm x) := (b.apply_symm_apply x).symm
  rw [E]
  cases h : b.symm x with
  | inl j =>
    simp only [flatCutoffWords,flatFirstChildCutoffHold,routeToomPhysical,b,Equiv.symm_apply_apply,Sum.elim_inl]
    fin_cases j <;> first | exact Rw 0 | exact Rw 1 | exact Rw 2
  | inr j =>
    simpa only [flatCutoffWords,flatFirstChildCutoffHold,routeToomPhysical,b,Equiv.symm_apply_apply,
      Sum.elim_inr,toomRoleBlankLoans] using Cl j

/-- Right-ready operands, physical save and one depth push, then the
actual child base/nonleaf cutoff on its inherited selected word. No
child outcome or separate operand mount is provided. -/
theorem mountedToomFlatFirstChildBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomRightHold B k) (park : ToomCallRails) (right ruler scratch delay : WordHead)
    (points : ToomPoints k)
    (W : ∀ x, WordBitView (s.bank x) (flatFirstChildPhysical s.layout hold right ruler scratch delay points park x))
    (S : ContinuationBitView (toomContinuationCodec k) s.stack z)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks)
    (R : ∀ x, (flatFirstChildPhysical s.layout hold right ruler scratch delay points park x).past=[]) :
    let p := flatFirstChildPhysical s.layout hold right ruler scratch delay points park
    let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout s.layout i
    let f := flatFirstChildFrame hk s.layout p z
    let n := flatFirstChildFrameRefTicks hk s.layout p
    let hh := flatFirstChildCutoffHold hk s.layout p z hold.workspace
    let xs := (hold.leftOperands i).rest
    let base := decide (xs.length ≤ toomRecursiveCutoff k)
    ∃ (saved : WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k) (toomRoleLoanCount k))
      (depth : Unit → ContinuationBitTape) (m : Nat) (out : FlatCutoffBitState k (toomRecursiveCutoff k)),
      execute (flatFirstChildGateTick i) 4 ⟨.rightReady,s.layout,s.bank,s.stack,s.depth⟩ =
        (⟨.frame,b,s.bank,s.stack,s.depth⟩,[]) ∧
      execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect b))
        (wordFrameBitReceipt n f) ⟨.main f.phase,s.bank,s.stack⟩ = (saved,[]) ∧
      saved.phase = .main .pushed ∧
      execute (flatFirstChildGateTick i) 2 ⟨.saved,b,saved.bank,saved.stack,s.depth⟩ =
        (⟨.request,b,saved.bank,saved.stack,s.depth⟩,[]) ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 1 ⟨.write (),s.depth⟩ =
        (⟨.written,depth⟩,[]) ∧
      (∀ j : Fin 3, saved.bank (b (.inl j)) = s.bank (b (.inl j))) ∧
      ContinuationBitView (toomContinuationCodec k) saved.stack hh.stack ∧
      m ≤ 4*min xs.length (toomRecursiveCutoff k)+5 ∧
      execute (flatCutoffBitTick true) m (flatCutoffBitStart b saved.bank saved.stack depth) = (out,[]) ∧
      out.phase = .issued base ∧
      (∀ x, WordBitView (out.bank x) (flatCutoffWords hh ⟨[],xs⟩ x)) ∧
      ContinuationBitView (toomContinuationCodec k) out.stack hh.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth (()::marks) ∧
      b (.inl 0) = flatFanRole s.layout (.left i) ∧ b (.inl 1) = flatFanRole s.layout (.right i) ∧
      hh.right = points i ∧ hh.product = hold.products i ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightOperandRef s.layout z marks hold park (.ready points ⟨right,ruler⟩ scratch delay))
        ⟨flatCutoffHeir hk hh ⟨[],xs⟩ base,()::marks⟩
        [] (n+7+(2*min xs.length (toomRecursiveCutoff k)+3)) := by
  intro p i b f n hh xs base
  obtain ⟨Sel0,Sel1,Raw0,Raw1,Raw2⟩ := flatFirstChildActualSelection hk s.layout hold right ruler scratch delay points park
  have L : (hold.leftOperands i).past=[] := by
    have H := R (b (.inl 0))
    change (routeToomRaw b p 0).past=[] at H
    rw [Raw0] at H
    exact H
  have Rt : (points i).past=[] := by
    have H := R (b (.inl 1))
    change (routeToomRaw b p 1).past=[] at H
    rw [Raw1] at H
    exact H
  have Src : routeToomRaw b p 0 = ⟨[],xs⟩ := by
    rw [Raw0]; unfold xs; cases E : hold.leftOperands i; simp only [E] at L; cases L; rfl
  obtain ⟨saved,Push,Ph,Cl,Stack,Raw⟩ := mountedToomFrameBitsPush s.layout i p z s.bank s.stack W S R
  let packet : ToomFlatPacket B k := (flatCutoffPorts hh ⟨[],xs⟩,b,hh.stack)
  obtain ⟨depth,MD,MV⟩ := toomFlatIssuedDepthBits hk packet marks s.depth U
  have Words := childCutoffWordsFromFrame hk s.layout p z hold.workspace saved.bank Cl (fun j => by
    rw [Raw j]; exact W (b (.inl j)))
  rw [Src] at Words
  obtain ⟨Cut, m,out,MC,Run,CP,_,Views,Stack',Depth'⟩ :=
    mountedToomFlatCutoffBits hk hh (()::marks) xs saved.bank saved.stack depth Words Stack MV
  have Ref := flatRightReadyFirstChildRef hk s.layout z marks hold park right ruler scratch delay points R Rt L
  have RR : hh.right = points i := Raw1
  have PR : hh.product = hold.products i := Raw2
  exact ⟨saved,depth,m,out,rfl,Push,Ph,rfl,MD,Raw,Stack,MC,Run,CP,Views,Stack',Depth',Sel0,Sel1,RR,PR,
    Ref.join Cut⟩


private def childRightView {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k :=
  {s with layout := flatRightViewLayout s.layout}

theorem flatRightCopyPairPreserved {k : Nat} (s : FlatOperandBitState k) (t : Nat)
    (x : ToomGlobalRole k) (N : ∀ i, x ≠ flatRightOperandRole s.layout i) :
    (execute flatRightCopyTick t s).1.bank x = s.bank x := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    let u := (flatRightCopyTick s).1
    have H := (flatOperandPreserved (childRightView s) 1).other x (fun i => by
      change x ≠ flatOperandRole (flatRightViewLayout s.layout) i
      rw [flatRightViewSource]
      exact N i)
    exact (ih u N).trans H

private theorem rightSitesPairOne {k : Nat} {j : Fin k} (s : FlatLaterSites k j)
    (x : ToomGlobalRole k) (P : ∀ i, x ≠ flatFanRole s.board.layout (.right i))
    (D : x ≠ flatOperandDelayRole s.board.layout) (Y : x ≠ flatRightOperandRole s.board.layout 2) :
    (flatRightSitesTick s).1.board.bank x = s.board.bank x := by
  rcases s with ⟨ph,b⟩
  cases ph with
  | site i =>
    change (flatLaterSitesTick (⟨.site i,childRightView b⟩ : FlatLaterSites k j)).1.board.bank x = _
    simp only [flatLaterSitesTick]
    split
    · split
      · cases b with
        | mk p _ _ _ _ => cases p <;> rfl
      · rfl
    · rfl
  | pass i q =>
    let a := flatRightViewLayout b.layout
    let r := flatOperandSignedRoles a i
    have A : x ≠ r.accumulator := by
      change x ≠ flatFanRole a (.left i)
      rw [show flatFanRole a (.left i) = flatFanRole b.layout (.right i) from flatRightViewPoint _ i]
      exact P i
    have B : x ≠ r.delay := by
      change x ≠ flatOperandDelayRole a
      rw [show flatOperandDelayRole a = flatOperandDelayRole b.layout from flatRightViewDelay _]
      exact D
    have C : x ≠ r.sample := by
      change x ≠ flatOperandRole a 2
      rw [show flatOperandRole a 2 = flatRightOperandRole b.layout 2 from flatRightViewSource _ 2]
      exact Y
    change (flatLaterSitesTick (⟨.pass i q,childRightView b⟩ : FlatLaterSites k j)).1.board.bank x = _
    simp only [flatLaterSitesTick,flatLaterOperandPassTick,Bool.false_eq_true,ite_false]
    split
    · rfl
    · change (if x=r.accumulator then _ else if x=r.delay then _ else if x=r.sample then _ else b.bank x) = _
      rw [ite_eq_right A,ite_eq_right B,ite_eq_right C]

theorem flatRightSitesPairPreserved {k : Nat} {j : Fin k} (s : FlatLaterSites k j) (t : Nat)
    (x : ToomGlobalRole k) (P : ∀ i, x ≠ flatFanRole s.board.layout (.right i))
    (D : x ≠ flatOperandDelayRole s.board.layout) (Y : x ≠ flatRightOperandRole s.board.layout 2) :
    (execute flatRightSitesTick t s).1.board.bank x = s.board.bank x := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    let u := (flatRightSitesTick s).1
    exact (ih u P D Y).trans (rightSitesPairOne s x P D Y)

end PrimeFieldTapeLedger.ReducedAddTape
