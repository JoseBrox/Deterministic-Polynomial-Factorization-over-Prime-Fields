import FactorizationAlgebra.MountedToomRoleBase
import FactorizationAlgebra.MountedToomStackLayer

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- View the actual parent frame under its finite physical layout. -/
def toomGlobalMountedFrame {k : Nat} (a : ToomRoleLayout k) (p : ToomChildSlots k)
    (h : ToomPendingReadback k) (parking : ToomCallRails) : ToomPhysicalPorts k :=
  fun i => toomRoleFrameHeads p h parking (a.symm i)

private def toomPutPointHead {k : Nat} (zs : ToomPoints k)
    (i : Fin (toomPointCount k)) (record : WordHead) : ToomPoints k :=
  fun j => if j=i then record else zs j

private theorem toomRoleContinuingSlots {k : Nat} (xs ys zs : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) (record : List Bool) :
    { (toomChildSlotsOfWords xs ys zs) with
      product := toomPutPointHead (toomChildSlotsOfWords xs ys zs).product i ⟨[],record⟩ } =
      toomChildSlotsOfWords xs ys (toomPut zs i record) := by
  have E : toomPutPointHead (toomChildSlotsOfWords xs ys zs).product i ⟨[],record⟩ =
      fun j => (⟨[],toomPut zs i record j⟩ : WordHead) := by
    funext j
    by_cases H : j=i <;> simp [toomPutPointHead,toomChildSlotsOfWords,toomPut,H]
  simp only [toomChildSlotsOfWords] at E ⊢
  rw [E]

private theorem globalProductIndex {k : Nat} (i : Fin (toomPointCount k)) :
    toomRolePoint i 2 =
      .inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k) (Fin.natAdd (toomPointCount k+toomPointCount k) i))) := by
  apply congrArg Sum.inr
  apply Fin.ext
  change i.val+2*toomPointCount k=toomPointCount k+toomPointCount k+i.val
  omega

private theorem flattenUnflatten {k : Nat} (p : Fin (toomStackSlots k) → WordHead) :
    toomChildStackSlots (toomChildUnstackSlots p) = p := by
  let n := toomPointCount k
  funext i
  refine Fin.addCases (m := n+n) (n := n) (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := n) (n := n) (fun j => ?_) (fun j => ?_) j
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
      rfl
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
      rfl
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_right]
    rfl

private theorem roleFramePutLocal {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (i : Fin (toomPointCount k)) (r : WordHead) (j : ToomGlobalRole k) :
    (if j=toomRolePoint i 2 then r else toomRoleFrameHeads slots h parking j) =
      toomRoleFrameHeads {slots with product := toomPutPointHead slots.product i r} h parking j := by
  let n := toomPointCount k
  let m := toomStackSlots k
  let dstSlots : ToomChildSlots k := {slots with product := toomPutPointHead slots.product i r}
  let src := toomRoleFrameHeads slots h parking
  let dst := toomRoleFrameHeads dstSlots h parking
  let g : Fin m → WordHead := toomChildStackSlots slots
  let g' : Fin m → WordHead := toomChildStackSlots dstSlots
  let P : Fin m := Fin.natAdd (n+n) i
  let Z : Fin (toomRoleLoanCount k) := Fin.castAdd 9 (Fin.castAdd n P)
  have HI : toomRolePoint i 2 = .inr Z := globalProductIndex i
  have E (j : Fin m) : (if j=P then r else g j) = g' j := by
    refine Fin.addCases (m := n+n) (n := n) (fun t => ?_) (fun t => ?_) j
    · have N : Fin.castAdd n t ≠ P := by
        intro H
        have J := congrArg Fin.val H
        change t.val=n+n+i.val at J
        have F : t.val < n+n := t.isLt
        omega
      have H : g (Fin.castAdd n t) = g' (Fin.castAdd n t) := by
        dsimp only [g,g',dstSlots,n]
        rw [toomChildStackSlots,Fin.append_left,toomChildStackSlots,Fin.append_left]
      exact (ite_eq_right N).trans H
    · have N : Fin.natAdd (n+n) t = P ↔ t=i :=
        ⟨fun H => Fin.natAdd_injective n (n+n) H,congrArg (Fin.natAdd (n+n))⟩
      have L : g (Fin.natAdd (n+n) t) = slots.product t := by
        dsimp only [g,n]
        rw [toomChildStackSlots,Fin.append_right]
      have R : g' (Fin.natAdd (n+n) t) = toomPutPointHead slots.product i r t := by
        dsimp only [g',dstSlots,n]
        rw [toomChildStackSlots,Fin.append_right]
      by_cases W : t=i
      · have K : r = g' (Fin.natAdd (n+n) t) := by rw [R]; simp only [toomPutPointHead,ite_eq_left W]
        exact (ite_eq_left (N.mpr W)).trans K
      · have K : g (Fin.natAdd (n+n) t) = g' (Fin.natAdd (n+n) t) := by
          rw [L,R]; simp only [toomPutPointHead,ite_eq_right W]
        exact (ite_eq_right (fun H => W (N.mp H))).trans K
  have HS : toomRolePointBank src = slots ∧ toomRolePending src = h ∧ toomRoleParking src = parking :=
    toomRoleDecodeFrame slots h parking
  have HD : toomRolePointBank dst = dstSlots ∧ toomRolePending dst = h ∧ toomRoleParking dst = parking :=
    toomRoleDecodeFrame dstSlots h parking
  have srcPts : (fun t : Fin m => src (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) = g := by
    have H := congrArg toomChildStackSlots HS.1
    unfold toomRolePointBank at H
    rw [flattenUnflatten] at H
    exact H
  have dstPts : (fun t : Fin m => dst (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) = g' := by
    have H := congrArg toomChildStackSlots HD.1
    unfold toomRolePointBank at H
    rw [flattenUnflatten] at H
    exact H
  have SameSide : toomRolePending src = toomRolePending dst := HS.2.1.trans HD.2.1.symm
  have SamePark : toomRoleParking src = toomRoleParking dst := HS.2.2.trans HD.2.2.symm
  change (if j=toomRolePoint i 2 then r else src j) = dst j
  cases j with
  | inl t =>
    rw [HI]
    have N : (Sum.inl t : ToomGlobalRole k) ≠ .inr Z := by intro H; cases H
    rw [ite_eq_right N]
    fin_cases t
    · have H := congrArg (fun a : ToomPendingReadback k => a.rails.leftSource) SameSide
      exact H
    · have H := congrArg (fun a : ToomPendingReadback k => a.rails.rightSource) SameSide
      exact H
    · have H := congrArg (fun a : ToomPendingReadback k => a.finish.output) SameSide
      exact H
  | inr j =>
    rw [HI]
    have K (s : Fin (toomRoleLoanCount k)) : (Sum.inr s : ToomGlobalRole k) = Sum.inr Z ↔ s=Z :=
      ⟨Sum.inr.inj,congrArg Sum.inr⟩
    simp only [K]
    refine Fin.addCases (m := m+n) (n := 9) (fun u => ?_) (fun u => ?_) j
    · refine Fin.addCases (m := m) (n := n) (fun t => ?_) (fun t => ?_) u
      · have N : Fin.castAdd 9 (Fin.castAdd n t) = Z ↔ t=P :=
          ⟨fun H => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ H),
            congrArg (fun s => Fin.castAdd 9 (Fin.castAdd n s))⟩
        have A := congrFun srcPts t
        have B := congrFun dstPts t
        have H := E t
        by_cases W : t=P
        · have Q : r = g' t := (ite_eq_left W).symm.trans H
          exact (ite_eq_left (N.mpr W)).trans (Q.trans B.symm)
        · have Q : g t = g' t := (ite_eq_right W).symm.trans H
          exact (ite_eq_right (fun J => W (N.mp J))).trans (A.trans (Q.trans B.symm))
      · have N : Fin.castAdd 9 (Fin.natAdd m t) ≠ Z := by
          intro H
          have J := congrArg Fin.val H
          change m+t.val = P.val at J
          have F := P.isLt
          change P.val < m at F
          omega
        have H := congrArg (fun x : ToomPendingReadback k => x.finish.delays t) SameSide
        exact (ite_eq_right N).trans H
    · have N : Fin.natAdd (m+n) u ≠ Z := by
        intro H
        have J := congrArg Fin.val H
        change m+n+u.val=P.val at J
        have F := P.isLt
        change P.val < m at F
        omega
      have E' : (if Fin.natAdd (m+n) u = Z then r else src (.inr (Fin.natAdd (m+n) u))) =
        src (.inr (Fin.natAdd (m+n) u)) := ite_eq_right N
      refine E'.trans ?_
      fin_cases u
      · have H := congrArg (fun a : ToomPendingReadback k => a.rails.ruler) SameSide
        exact H
      · have H := congrArg (fun a : ToomPendingReadback k => a.rails.scratch) SameSide
        exact H
      · have H := congrArg (fun a : ToomPendingReadback k => a.rails.delay) SameSide
        exact H
      · have H := congrArg (fun a : ToomPendingReadback k => a.finish.accumulator) SameSide
        exact H
      · have H := congrArg (fun a : ToomPendingReadback k => a.finish.ruler) SameSide
        exact H
      · have H := congrArg (fun a : ToomPendingReadback k => a.finish.scratch) SameSide
        exact H
      · have H := congrArg ToomCallRails.left SamePark
        exact H
      · have H := congrArg ToomCallRails.right SamePark
        exact H
      · have H := congrArg ToomCallRails.product SamePark
        exact H

theorem toomRoleUpdateProduct {k : Nat} (a : ToomRoleLayout k) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (h : ToomPendingReadback k) (parking : ToomCallRails) (i : Fin (toomPointCount k)) (record : List Bool) :
    (fun j => if j=a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead)
      else toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys zs) h parking j) =
        toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys (toomPut zs i record)) h parking := by
  funext j
  have E : j = a (toomRolePoint i 2) ↔ a.symm j=toomRolePoint i 2 := by
    constructor
    · intro H; simp [H]
    · intro H; rw [← H,a.apply_symm_apply]
  simp only [E,toomGlobalMountedFrame]
  rw [roleFramePutLocal,toomRoleContinuingSlots]

/-- Every site receives the same bank and same old cursor; the
program reads no external call directives. The actual preceding
products are left mounted, and all later products remain blank. -/
theorem mountedToomGlobalSitesPrefix {B S : Type} {k : Nat}
    (P : ToomGlobalChild B S k) (bank : B) (a : ToomRoleLayout k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (older : ToomRoleStack k)
    (xs ys : Fin (toomPointCount k) → List Bool) {q D C : Nat}
    (X : ∀ i, (xs i).length=q) (Y : ∀ i, (ys i).length=q) (wide : 2*q ≤ D)
    (rewound : ∀ i, (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys (fun _ => [])) h parking i).past=[])
    (fit : ∀ i, (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys (fun _ => [])) h parking i).rest.length ≤ D)
    (M : ToomGlobalChildBound P bank q C) (t : Nat) (ht : t ≤ toomPointCount k) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, i.val<t → represented id (zs i) = represented id (xs i)*represented id (ys i) ∧ (zs i).length ≤ 2*q) ∧
      (∀ i, t ≤ i.val → zs i = []) ∧
      (∀ i, (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys zs) h parking i).past=[]) ∧
      (∀ i, (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys zs) h parking i).rest.length ≤ D) ∧
      ChargedSegment (toomRoleArithmeticTick P)
        (.choose ⟨0,by omega⟩ bank a (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys (fun _ => [])) h parking) older)
        (.choose ⟨t,by omega⟩ bank a (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys zs) h parking) older)
        [] (t*toomRoleArithmeticSiteBudget k D C) := by
  induction t with
  | zero => exact ⟨fun _ => [],fun i h => by omega,fun _ _ => rfl,rewound,fit,⟨0,Nat.zero_le _,rfl⟩⟩
  | succ t ih =>
    obtain ⟨zs,good,empty,R,F,A⟩ := ih (by omega)
    let i : Fin (toomPointCount k) := ⟨t,by omega⟩
    let p := toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys zs) h parking
    have H := toomRoleFrameSite (toomChildSlotsOfWords xs ys zs) h parking i
    have HX : p (a (toomRolePoint i 0)) = ⟨[],xs i⟩ := by
      simpa only [p,toomGlobalMountedFrame,Equiv.symm_apply_apply,toomChildSlotsOfWords] using H.1
    have HY : p (a (toomRolePoint i 1)) = ⟨[],ys i⟩ := by
      simpa only [p,toomGlobalMountedFrame,Equiv.symm_apply_apply,toomChildSlotsOfWords] using H.2.1
    have HZ : p (a (toomRolePoint i 2)) = ⟨[],[]⟩ := by
      have Z : zs i = [] := empty i (Nat.le_refl t)
      simpa only [p,toomGlobalMountedFrame,Equiv.symm_apply_apply,toomChildSlotsOfWords,Z] using H.2.2
    obtain ⟨record,V,L,B⟩ := mountedToomRoleArithmeticSite P bank a i p older (xs i) (ys i) (X i) (Y i)
      HX HY HZ R F M
    let out := toomPut zs i record
    have Update : (fun j => if j=a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j) =
        toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys out) h parking :=
      toomRoleUpdateProduct a xs ys zs h parking i record
    change ChargedSegment (toomRoleArithmeticTick P) _ (.choose (nextStackSite i) bank a
      (fun j => if j=a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j) older) [] _ at B
    rw [Update] at B
    have G (j : Fin (toomPointCount k)) (H : j.val<t+1) :
        represented id (out j) = represented id (xs j)*represented id (ys j) ∧ (out j).length ≤ 2*q := by
      by_cases W : j=i
      · subst j
        simpa [out,toomPut] using And.intro V L
      · have N : j.val ≠ t := fun e => W (Fin.ext e)
        simpa [out,toomPut,W] using good j (by omega)
    have E (j : Fin (toomPointCount k)) (H : t+1 ≤ j.val) : out j=[] := by
      have W : j ≠ i := fun e => by subst j; change t+1≤t at H; omega
      simpa [out,toomPut,W] using empty j (by omega)
    have R' (j : ToomGlobalRole k) :
        (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys out) h parking j).past=[] := by
      rw [← Update]
      change (if j=a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j).past=[]
      by_cases W : j=a (toomRolePoint i 2)
      · rw [ite_eq_left W]
      · rw [ite_eq_right W]; exact R j
    have F' (j : ToomGlobalRole k) :
        (toomGlobalMountedFrame a (toomChildSlotsOfWords xs ys out) h parking j).rest.length ≤ D := by
      rw [← Update]
      change (if j=a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j).rest.length ≤ D
      by_cases W : j=a (toomRolePoint i 2)
      · rw [ite_eq_left W]; exact L.trans wide
      · rw [ite_eq_right W]; exact F j
    obtain ⟨cost,Gc,Trace⟩ := A.join B
    exact ⟨out,G,E,R',F',cost,by rw [Nat.succ_mul]; omega,Trace⟩


inductive ToomGlobalLayerState (B S : Type) (k : Nat) where
  | live (s : MountedToomLayerState B Unit k) (parking : ToomCallRails)
      (layout : ToomRoleLayout k) (stack : ToomRoleStack k)
  | sites (s : ToomRoleArithmeticState B S k)

private def globalInertChild (B : Type) : ReusableMountedProduct B Unit :=
  ⟨fun _ => (),fun a => (a,[]),fun _ => none⟩

private def globalSitesDone {B S : Type} {k : Nat} (s : ToomRoleArithmeticState B S k) : Bool :=
  (leaveToomRoleArithmetic s).isSome

private theorem globalSitesIdle {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (s : ToomRoleArithmeticState B S k) (H : globalSitesDone s = true) :
    toomRoleArithmeticTick P s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def resumeGlobalSites {B S : Type} {k : Nat} (s : ToomRoleArithmeticState B S k) :
    ToomGlobalLayerState B S k :=
  match leaveToomRoleArithmetic s with
  | some (r,parking,a,stack) => .live r parking a stack
  | none => .sites s

private def globalOrdinary {B S : Type} {k : Nat} (s : MountedToomLayerState B Unit k)
    (parking : ToomCallRails) (a : ToomRoleLayout k) (stack : ToomRoleStack k) :
    ToomGlobalLayerState B S k × List Bool :=
  let v := mountedToomLayerTick (globalInertChild B) s
  (.live v.1 parking a stack,v.2)

/-- The only arithmetic controller available between preparation
and interpolation is the real global-site scheduler. No supplied
directive stream and no stationary parent copies appear in this
wrapper. -/
def toomGlobalLayerTick {B S : Type} {k : Nat} (P : ToomGlobalChild B S k) :
    ToomGlobalLayerState B S k → ToomGlobalLayerState B S k × List Bool
  | .live s parking a stack =>
    match beginToomRoleArithmetic a s parking stack with
    | some child => (.sites child,[])
    | none => globalOrdinary s parking a stack
  | .sites s =>
    if globalSitesDone s then (resumeGlobalSites s,[])
    else let v := toomRoleArithmeticTick P s; (.sites v.1,v.2)

private def globalOperandDone {k : Nat} : ToomOperandState k → Bool
  | .ready _ _ _ _ => true
  | _ => false

private theorem globalOperandIdle {k : Nat} (s : ToomOperandState k) (h : globalOperandDone s = true) :
    toomOperandTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem globalReadbackLift {B S : Type} {k : Nat}
    (P : ToomGlobalChild B S k) (u : Nat) (s : ToomReadbackState k) (p : ToomRetainedReadback B k)
    (parking : ToomCallRails) (a : ToomRoleLayout k) (older : ToomRoleStack k) :
    execute (toomGlobalLayerTick P) u (.live (.readback s p) parking a older) =
      let v := execute toomReadbackTick u s
      (.live (.readback v.1 p) parking a older,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih =>
    simp only [execute.eq_2,toomGlobalLayerTick,beginToomRoleArithmetic,globalOrdinary,mountedToomLayerTick,ih]

def toomGlobalHeldTail (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) : ToomPendingReadback k :=
  let L := toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)
  ⟨⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
    ⟨fun i => ⟨[],delays i⟩,⟨[],List.replicate L false⟩,⟨[],outRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩

def toomGlobalPreparedSiteWords (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) : ToomPhysicalPorts k :=
  toomRoleFrameHeads (toomChildSlotsOfWords (fun i => toomNodeWord w k i.val xs)
    (fun i => toomNodeWord w k i.val ys) (fun _ => []))
      (toomGlobalHeldTail w k xs ys limbRuler outRuler delays) blankToomCallRails

private def exactGlobalReference (a b : List Bool) : List Bool :=
  canonicalBits (a.length+b.length) (represented id a * represented id b)

private theorem exactGlobalReferenceValue (a b : List Bool) :
    represented id (exactGlobalReference a b) = represented id a * represented id b := by
  have P : represented id a * represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold exactGlobalReference canonicalBits
  rw [represented_map]
  exact (encode_read _ _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

def mountedToomGlobalLayerInput {B S : Type} (bank : B) (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) (a : ToomRoleLayout k) (older : ToomRoleStack k) :
    ToomGlobalLayerState B S k :=
  .live (mountedToomLayerInput bank w k xs ys limbRuler outRuler delays) blankToomCallRails a older

def mountedToomGlobalLayerBudget (w k D C leftWidth rightWidth outWidth : Nat) : Nat :=
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*toomPointWidth w k)
  2*k*toomOperandLimbBudget w k+leftWidth+rightWidth+n*toomRoleArithmeticSiteBudget k D C+
      n*n*(2*L+4)+4*L+2*outWidth+21

/-- All arithmetic phases now drive the global ownership controller
at each real site. Both operand producers and the actual divider
are included. The only supplied arithmetic is the reusable child
on the one physical bank and stack. Prepared width tapes and a
bound D on the actual prepared word lengths are explicit. -/
theorem mountedToomGlobalLayer {B S : Type} {k : Nat}
    (P : ToomGlobalChild B S k) (bank : B) (w : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) (a : ToomRoleLayout k) (older : ToomRoleStack k)
    {D C : Nat} (hk : 0 < k) (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (hr : limbRuler.length = w) (ho : outRuler.length = xs.length+ys.length)
    (dh : ∀ j, (delays j).length = w*j.val) (wide : 2*toomPointWidth w k ≤ D)
    (mounted : ∀ j, (toomGlobalPreparedSiteWords w k xs ys limbRuler outRuler delays j).past=[] ∧
      (toomGlobalPreparedSiteWords w k xs ys limbRuler outRuler delays j).rest.length ≤ D)
    (M : ToomGlobalChildBound P bank (toomPointWidth w k) C) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, represented id (zs i) =
        represented id (toomNodeWord w k i.val xs)*represented id (toomNodeWord w k i.val ys) ∧
        (zs i).length ≤ 2*toomPointWidth w k) ∧
      ChargedSegment (toomGlobalLayerTick P)
        (mountedToomGlobalLayerInput bank w k xs ys limbRuler outRuler delays a older)
        (.live (.readback
          (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩
            ⟨[],canonicalBits (xs.length+ys.length) (represented id xs * represented id ys)⟩)
            (preparedToomSampleBank zs delays))
          ⟨bank,⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
            fun i => ⟨[],toomNodeWord w k i.val xs⟩,fun i => ⟨[],toomNodeWord w k i.val ys⟩⟩)
          blankToomCallRails a older)
        [] (mountedToomGlobalLayerBudget w k D C xs.length ys.length outRuler.length) := by
  let q := toomPointWidth w k
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*q)
  let xv (i : Fin n) := toomNodeWord w k i.val xs
  let yv (i : Fin n) := toomNodeWord w k i.val ys
  let xt : ToomPoints k := fun i => ⟨[],xv i⟩
  let yt : ToomPoints k := fun i => ⟨[],yv i⟩
  let hold := toomGlobalHeldTail w k xs ys limbRuler outRuler delays
  let zero : ToomPoints k := fun _ => ⟨[],canonicalBits q 0⟩
  let blank : ToomPoints k := fun _ => ⟨[],[]⟩
  let lhs : ToomLeftHold B k := ⟨bank,⟨[],ys⟩,zero,blank,hold.finish⟩
  let rhs : ToomRightHold B k := ⟨bank,⟨[],xs⟩,xt,blank,hold.finish⟩
  let hread : ToomRetainedReadback B k := ⟨bank,hold.rails,xt,yt⟩
  let shell (s : MountedToomLayerState B Unit k) : ToomGlobalLayerState B S k :=
    .live s blankToomCallRails a older
  let cstart := toomChildrenInput (S := Unit) bank (toomChildSlotsOfWords xv yv (fun _ => []))
  obtain ⟨tx,hxCost,X⟩ := mountedToomOperand w k xs limbRuler hk hr
  have A : ChargedSegment (toomGlobalLayerTick P)
      (mountedToomGlobalLayerInput bank w k xs ys limbRuler outRuler delays a older)
      (shell (.right (toomOperandInput w k ys limbRuler) rhs)) [] (tx+1) := by
    let stay (s : ToomOperandState k) := shell (.left s lhs)
    have H := toomChargedRoute toomOperandTick (toomGlobalLayerTick P) globalOperandDone stay
      (fun s => (toomGlobalLayerTick P (stay s)).1) globalOperandIdle
      (fun s h => by cases s <;> first | rfl | contradiction)
      (fun s h => by cases s <;> first | rfl | contradiction) X rfl
    exact H
  obtain ⟨ty,hyCost,Y⟩ := mountedToomOperand w k ys limbRuler hk hr
  have B' : ChargedSegment (toomGlobalLayerTick P) (shell (.right (toomOperandInput w k ys limbRuler) rhs))
      (shell (.children cstart hold)) [] (ty+1) := by
    let stay (s : ToomOperandState k) := shell (.right s rhs)
    have H := toomChargedRoute toomOperandTick (toomGlobalLayerTick P) globalOperandDone stay
      (fun s => (toomGlobalLayerTick P (stay s)).1) globalOperandIdle
      (fun s h => by cases s <;> first | rfl | contradiction)
      (fun s h => by cases s <;> first | rfl | contradiction) Y rfl
    exact H
  have Qx (i : Fin n) : (xv i).length = q := canonicalBits_length _ _
  have Qy (i : Fin n) : (yv i).length = q := canonicalBits_length _ _
  obtain ⟨zs,good,_,_,_,u,hu,U⟩ := mountedToomGlobalSitesPrefix P bank a hold blankToomCallRails older xv yv Qx Qy wide
    (fun i => (mounted (a.symm i)).1) (fun i => (mounted (a.symm i)).2) M n (Nat.le_refl _)
  let p₀ := toomGlobalMountedFrame a (toomChildSlotsOfWords xv yv (fun _ => [])) hold blankToomCallRails
  let p₁ := toomGlobalMountedFrame a (toomChildSlotsOfWords xv yv zs) hold blankToomCallRails
  let site₀ : ToomRoleArithmeticState B S k := .choose ⟨0,by omega⟩ bank a p₀ older
  let site₁ : ToomRoleArithmeticState B S k := .choose ⟨n,by omega⟩ bank a p₁ older
  let endSites : ToomRoleArithmeticState B S k := .ready bank a p₁ older
  have Start : ChargedSegment (toomGlobalLayerTick P) (shell (.children cstart hold)) (.sites site₀) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have End : ChargedSegment (toomRoleArithmeticTick P) site₁ endSites [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    have H : ¬ n < toomPointCount k := Nat.lt_irrefl n
    simp only [site₁,endSites,execute.eq_2,toomRoleArithmeticTick,dite_eq_right H,execute.eq_1,List.nil_append]
  let readback := mountedToomReadbackInput w k zs delays outRuler
  have G : leaveToomRoleArithmetic endSites =
      some (.children (.ready bank (toomChildSlotsOfWords xv yv zs)) hold,blankToomCallRails,a,older) := by
    have F : (fun r => p₁ (a r)) = toomRoleFrameHeads (toomChildSlotsOfWords xv yv zs) hold blankToomCallRails := by
      funext r
      simp only [p₁,toomGlobalMountedFrame,Equiv.symm_apply_apply]
    have K := toomRoleDecodeFrame (toomChildSlotsOfWords xv yv zs) hold blankToomCallRails
    simp only [endSites,leaveToomRoleArithmetic,F,K.1,K.2.1,K.2.2]
  have Prefix : ChargedSegment (toomRoleArithmeticTick P) site₀ site₁ [] u := ⟨u,Nat.le_refl _,U⟩
  obtain ⟨v,hv,V⟩ := Prefix.join End
  have C' := toomChargedRoute (toomRoleArithmeticTick P) (toomGlobalLayerTick P) globalSitesDone
    (.sites) resumeGlobalSites (globalSitesIdle P)
    (fun s h => by simp [toomGlobalLayerTick,h])
    (fun s h => by simp [toomGlobalLayerTick,h])
    (by simpa only [List.nil_append] using V) (by unfold globalSitesDone; rw [G]; rfl)
  have Finish : resumeGlobalSites endSites =
      shell (.children (.ready bank (toomChildSlotsOfWords xv yv zs)) hold) := by
    simp only [resumeGlobalSites,G,shell]
  rw [Finish] at C'
  have D' : ChargedSegment (toomGlobalLayerTick P)
      (shell (.children (.ready bank (toomChildSlotsOfWords xv yv zs)) hold))
      (shell (.readback readback hread)) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have ZL (i : Fin n) : (zs i).length ≤ 2*(w+toomSlack k) := (good i i.isLt).2
  have ZV (i : Fin n) :
      represented id (zs i) = (toomSamples exactGlobalReference w k xs ys)[i.val]?.getD 0 := by
    have I : i.val < 2*k-1 := i.isLt
    simp only [toomSamples,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some,
      exactGlobalReferenceValue,← show xv i = toomNodeWord w k i.val xs from rfl,
      ← show yv i = toomNodeWord w k i.val ys from rfl]
    exact (good i i.isLt).1
  obtain ⟨td,hd,E⟩ := mountedToomReadback exactGlobalReference w k xs ys zs delays outRuler
    hk hx hy ho ZL ZV dh (fun a b _ _ => exactGlobalReferenceValue a b)
  have Ref : toomUnsignedLayer exactGlobalReference w k xs ys = exactGlobalReference xs ys := by
    have F := toomUnsignedLayerExact exactGlobalReference w k xs ys hk hx hy
      (fun a b _ _ => exactGlobalReferenceValue a b)
    exact sameBits (F.1.trans (canonicalBits_length _ _).symm) (F.2.trans (exactGlobalReferenceValue _ _).symm)
  rw [Ref] at E
  have Read : ChargedSegment (toomGlobalLayerTick P) (shell (.readback readback hread))
      (shell (.readback (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩ ⟨[],exactGlobalReference xs ys⟩)
        (preparedToomSampleBank zs delays)) hread)) [] td := by
    refine ⟨td,Nat.le_refl _,?_⟩
    change execute (toomGlobalLayerTick P) td (.live (.readback readback hread) _ _ _) = _
    rw [globalReadbackLift,E]
  obtain ⟨cost,g,K⟩ := (((((A.join B').join Start).join C').join D').join Read)
  refine ⟨zs,fun i => good i i.isLt,cost,?_,K⟩
  change td ≤ n*n*(2*L+4)+4*L+2*outRuler.length+11 at hd
  change cost ≤ 2*k*toomOperandLimbBudget w k+xs.length+ys.length+n*toomRoleArithmeticSiteBudget k D C+
    n*n*(2*L+4)+4*L+2*outRuler.length+21
  have Cap : 2*k*toomOperandLimbBudget w k = k*toomOperandLimbBudget w k+k*toomOperandLimbBudget w k := by ring
  rw [Cap]
  omega


def toomGlobalPreparedCap (w k : Nat) : Nat :=
  let q := toomPointWidth w k
  let L := toomAccumulatorWidth (toomPointCount k) w (2*q)
  2*q+(k*w+k*w)+L+w

/-- A closed footprint bound for the actual prepared global frame.
This is arity-fixed and linear in the limb width, rather than a
premise about the sizes of abstract buffers. -/
theorem toomGlobalPreparedSiteCap (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool)
    (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w) (hr : limbRuler.length=w)
    (ho : outRuler.length=xs.length+ys.length) (dh : ∀ i, (delays i).length=w*i.val)
    (j : ToomGlobalRole k) :
    (toomGlobalPreparedSiteWords w k xs ys limbRuler outRuler delays j).past=[] ∧
    (toomGlobalPreparedSiteWords w k xs ys limbRuler outRuler delays j).rest.length ≤ toomGlobalPreparedCap w k := by
  let n := toomPointCount k
  let m := toomStackSlots k
  let q := toomPointWidth w k
  let L := toomAccumulatorWidth n w (2*q)
  let D := toomGlobalPreparedCap w k
  let h := toomGlobalHeldTail w k xs ys limbRuler outRuler delays
  let slots : ToomChildSlots k := toomChildSlotsOfWords (fun i => toomNodeWord w k i.val xs) (fun i => toomNodeWord w k i.val ys) (fun _ => [])
  let p := toomGlobalPreparedSiteWords w k xs ys limbRuler outRuler delays
  let W (a : WordHead) := a.past=[] ∧ a.rest.length ≤ D
  change W (p j)
  have DC : D=2*q+(k*w+k*w)+L+w := rfl
  have K : toomRolePointBank p = slots ∧ toomRolePending p = h ∧ toomRoleParking p = blankToomCallRails :=
    toomRoleDecodeFrame slots h blankToomCallRails
  have WP : (fun t : Fin m => p (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) = toomChildStackSlots slots := by
    have H := congrArg toomChildStackSlots K.1
    unfold toomRolePointBank at H
    rw [flattenUnflatten] at H
    exact H
  have X : W ⟨[],xs⟩ := ⟨rfl,by change xs.length ≤ D; omega⟩
  have Y : W ⟨[],ys⟩ := ⟨rfl,by change ys.length ≤ D; omega⟩
  have R : W ⟨[],limbRuler⟩ := ⟨rfl,by change limbRuler.length ≤ D; omega⟩
  have O : W ⟨[],outRuler⟩ := ⟨rfl,by change outRuler.length ≤ D; omega⟩
  have Z : W ⟨[],[]⟩ := ⟨rfl,Nat.zero_le _⟩
  have Acc : W ⟨[],List.replicate L false⟩ := ⟨rfl,by
    change (List.replicate L false).length ≤ D
    rw [List.length_replicate]
    omega⟩
  have Delay (t : Fin n) : W ⟨[],delays t⟩ := ⟨rfl,by
    change (delays t).length ≤ D
    have H : t.val ≤ n-1 := by have := t.isLt; omega
    have F := Nat.mul_le_mul_left w H
    rw [dh t]
    have G : w*(n-1)≤L := by unfold L toomAccumulatorWidth; omega
    omega⟩
  cases j with
  | inl t =>
    fin_cases t
    · change W (toomRolePending p).rails.leftSource
      rw [K.2.1]; exact X
    · change W (toomRolePending p).rails.rightSource
      rw [K.2.1]; exact Y
    · change W (toomRolePending p).finish.output
      rw [K.2.1]; exact Z
  | inr j =>
    refine Fin.addCases (m := m+n) (n := 9) (fun u => ?_) (fun u => ?_) j
    · refine Fin.addCases (m := m) (n := n) (fun t => ?_) (fun t => ?_) u
      · change W ((fun t : Fin m => p (.inr (Fin.castAdd 9 (Fin.castAdd n t)))) t)
        rw [WP]
        refine Fin.addCases (m := n+n) (n := n) (fun v => ?_) (fun v => ?_) t
        · refine Fin.addCases (m := n) (n := n) (fun v => ?_) (fun v => ?_) v
          · dsimp only [n]
            rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
            refine ⟨rfl,?_⟩
            change (toomNodeWord w k v.val xs).length ≤ D
            rw [show (toomNodeWord w k v.val xs).length=q from canonicalBits_length _ _]
            omega
          · dsimp only [n]
            rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
            refine ⟨rfl,?_⟩
            change (toomNodeWord w k v.val ys).length ≤ D
            rw [show (toomNodeWord w k v.val ys).length=q from canonicalBits_length _ _]
            omega
        · dsimp only [n]
          rw [toomChildStackSlots,Fin.append_right]
          exact Z
      · change W ((toomRolePending p).finish.delays t)
        rw [K.2.1]
        exact Delay t
    · fin_cases u
      · change W (toomRolePending p).rails.ruler
        rw [K.2.1]; exact R
      · change W (toomRolePending p).rails.scratch
        rw [K.2.1]; exact Z
      · change W (toomRolePending p).rails.delay
        rw [K.2.1]; exact Z
      · change W (toomRolePending p).finish.accumulator
        rw [K.2.1]; exact Acc
      · change W (toomRolePending p).finish.ruler
        rw [K.2.1]; exact O
      · change W (toomRolePending p).finish.scratch
        rw [K.2.1]; exact Z
      · change W (toomRoleParking p).left
        rw [K.2.2]; exact Z
      · change W (toomRoleParking p).right
        rw [K.2.2]; exact Z
      · change W (toomRoleParking p).product
        rw [K.2.2]; exact Z

end PrimeFieldTapeLedger.ReducedAddTape
