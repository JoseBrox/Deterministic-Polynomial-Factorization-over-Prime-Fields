import FactorizationAlgebra.MountedToomChildren
import FactorizationAlgebra.MountedToomReadback

namespace PrimeFieldTapeLedger.ReducedAddTape

structure ToomFrameFinish (k : Nat) where
  delays : ToomPoints k
  accumulator : WordHead
  ruler : WordHead
  scratch : WordHead
  output : WordHead

structure ToomLeftHold (B : Type) (k : Nat) where
  workspace : B
  rightSource : WordHead
  rightZeros : ToomPoints k
  products : ToomPoints k
  finish : ToomFrameFinish k

structure ToomRightHold (B : Type) (k : Nat) where
  workspace : B
  leftSource : WordHead
  leftOperands : ToomPoints k
  products : ToomPoints k
  finish : ToomFrameFinish k

structure ToomOperandReturns where
  leftSource : WordHead
  rightSource : WordHead
  ruler : WordHead
  scratch : WordHead
  delay : WordHead

structure ToomPendingReadback (k : Nat) where
  rails : ToomOperandReturns
  finish : ToomFrameFinish k

structure ToomRetainedReadback (B : Type) (k : Nat) where
  workspace : B
  rails : ToomOperandReturns
  leftOperands : ToomPoints k
  rightOperands : ToomPoints k

inductive MountedToomLayerState (B S : Type) (k : Nat) where
  | left (s : ToomOperandState k) (hold : ToomLeftHold B k)
  | right (s : ToomOperandState k) (hold : ToomRightHold B k)
  | children (s : ToomChildrenState B S k) (hold : ToomPendingReadback k)
  | readback (s : ToomReadbackState k) (hold : ToomRetainedReadback B k)

private def operandFinished {k : Nat} : ToomOperandState k → Bool
  | .ready _ _ _ _ => true
  | _ => false

private theorem operandIdle {k : Nat} (s : ToomOperandState k) (h : operandFinished s = true) :
    toomOperandTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def childrenFinished {B S : Type} {k : Nat} : ToomChildrenState B S k → Bool
  | .ready _ _ => true
  | _ => false

private theorem childrenIdle {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (s : ToomChildrenState B S k) (h : childrenFinished s = true) :
    toomChildrenTick P s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def leftToRight {B S : Type} {k : Nat} (p : ToomLeftHold B k) (s : ToomOperandState k) :
    MountedToomLayerState B S k :=
  match s with
  | .ready bank ports scratch delay =>
    .right (.limb ⟨0,by omega⟩ p.rightZeros ⟨p.rightSource,ports.ruler⟩ scratch delay)
      ⟨p.workspace,ports.source,bank,p.products,p.finish⟩
  | _ => .left s p

private def rightToChildren {B S : Type} {k : Nat} (p : ToomRightHold B k) (s : ToomOperandState k) :
    MountedToomLayerState B S k :=
  match s with
  | .ready bank ports scratch delay =>
    .children (toomChildrenInput p.workspace ⟨p.leftOperands,bank,p.products⟩)
      ⟨⟨p.leftSource,ports.source,ports.ruler,scratch,delay⟩,p.finish⟩
  | _ => .right s p

private def childrenToReadback {B S : Type} {k : Nat} (p : ToomPendingReadback k)
    (s : ToomChildrenState B S k) : MountedToomLayerState B S k :=
  match s with
  | .ready workspace slots =>
    .readback
      (.interpolate (.choose ⟨0,by omega⟩ ⟨slots.product,p.finish.delays⟩ p.finish.accumulator)
        p.finish.ruler p.finish.scratch p.finish.output)
      ⟨workspace,p.rails,slots.left,slots.right⟩
  | _ => .children s p

/-- All four phases route the returned physical heads directly. The
temporarily active child kernel is supplied, not implemented here;
the relative order, ownership, and counts of child invocations are
proved by the mounted child scheduler. -/
def mountedToomLayerTick {B S : Type} {k : Nat} (P : ReusableMountedProduct B S) :
    MountedToomLayerState B S k → MountedToomLayerState B S k × List Bool
  | .left s p =>
    if operandFinished s then (leftToRight p s,[])
    else let v := toomOperandTick s; (.left v.1 p,v.2)
  | .right s p =>
    if operandFinished s then (rightToChildren p s,[])
    else let v := toomOperandTick s; (.right v.1 p,v.2)
  | .children s p =>
    if childrenFinished s then (childrenToReadback p s,[])
    else let v := toomChildrenTick P s; (.children v.1 p,v.2)
  | .readback s p =>
    let v := toomReadbackTick s
    (.readback v.1 p,v.2)

private theorem readbackLift {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (u : Nat) (s : ToomReadbackState k) (p : ToomRetainedReadback B k) :
    execute (mountedToomLayerTick P) u (.readback s p) =
      let v := execute toomReadbackTick u s
      (.readback v.1 p,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih => simp only [execute.eq_2,mountedToomLayerTick,ih]

private def blankToomPoints (k : Nat) : ToomPoints k := fun _ => ⟨[],[]⟩

private def zeroToomPoints (w k : Nat) : ToomPoints k :=
  fun _ => ⟨[],canonicalBits (toomPointWidth w k) 0⟩

private theorem operandInitialShape (w k : Nat) (raw ruler : List Bool) :
    toomOperandInput w k raw ruler =
      .limb ⟨0,by omega⟩ (zeroToomPoints w k) ⟨⟨[],raw⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
  rfl

private def preparedToomFrameFinish (w k : Nat) (delays : Fin (toomPointCount k) → List Bool)
    (outRuler : List Bool) : ToomFrameFinish k :=
  let L := toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)
  ⟨fun i => ⟨[],delays i⟩,⟨[],List.replicate L false⟩,⟨[],outRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩

/-- Starting mounted frame, not an initialization algorithm: both
sets of zero point buffers, the child product ports, both rulers, the
interpolation accumulator and the blank work heads are supplied. -/
def mountedToomLayerInput {B S : Type} (bank : B) (w k : Nat)
    (xs ys limbRuler outRuler : List Bool) (delays : Fin (toomPointCount k) → List Bool) :
    MountedToomLayerState B S k :=
  .left (toomOperandInput w k xs limbRuler)
    ⟨bank,⟨[],ys⟩,zeroToomPoints w k,blankToomPoints k,preparedToomFrameFinish w k delays outRuler⟩

def mountedToomLayerBudget (w k childCost leftWidth rightWidth outWidth : Nat) : Nat :=
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*toomPointWidth w k)
  2*k*toomOperandLimbBudget w k+leftWidth+rightWidth+n*(childCost+2)+
    n*n*(2*L+4)+4*L+2*outWidth+19

/-- Pure comparison word used only by the proof of the post-child phase.
It is not a transition of the mounted controller. -/
private def toomReferenceWord (a b : List Bool) : List Bool :=
  canonicalBits (a.length+b.length) (represented id a * represented id b)

private theorem toomReferenceExact (a b : List Bool) :
    represented id (toomReferenceWord a b) = represented id a * represented id b := by
  have P : represented id a * represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold toomReferenceWord canonicalBits
  rw [represented_map]
  exact (encode_read _ _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- One complete mounted Toom frame, conditional only on the already
prepared tapes and the explicitly supplied exact reusable child
contract. Both raw operands are restored. Returned point and sample
banks remain mounted; reclamation of those tapes by a parent recursive
frame is not covered here. -/
theorem mountedToomLayer {B S : Type} (P : ReusableMountedProduct B S)
    (bank : B) (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) {C : Nat}
    (hk : 0 < k) (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (hr : limbRuler.length = w) (ho : outRuler.length = xs.length+ys.length)
    (dh : ∀ j, (delays j).length = w*j.val)
    (M : ReusableMountedProductBound P bank (toomPointWidth w k) (toomPointWidth w k) C) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, represented id (zs i) =
        represented id (toomNodeWord w k i.val xs)*represented id (toomNodeWord w k i.val ys) ∧
        (zs i).length ≤ 2*toomPointWidth w k) ∧
      ChargedSegment (mountedToomLayerTick P)
        (mountedToomLayerInput bank w k xs ys limbRuler outRuler delays)
        (.readback
          (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩
            ⟨[],canonicalBits (xs.length+ys.length) (represented id xs * represented id ys)⟩)
            (preparedToomSampleBank zs delays))
          ⟨bank,⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
            fun i => ⟨[],toomNodeWord w k i.val xs⟩,fun i => ⟨[],toomNodeWord w k i.val ys⟩⟩)
        [] (mountedToomLayerBudget w k C xs.length ys.length outRuler.length) := by
  let q := toomPointWidth w k
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*q)
  let xv (i : Fin n) := toomNodeWord w k i.val xs
  let yv (i : Fin n) := toomNodeWord w k i.val ys
  let xt : ToomPoints k := fun i => ⟨[],xv i⟩
  let yt : ToomPoints k := fun i => ⟨[],yv i⟩
  let finish := preparedToomFrameFinish w k delays outRuler
  let lhs : ToomLeftHold B k := ⟨bank,⟨[],ys⟩,zeroToomPoints w k,blankToomPoints k,finish⟩
  let rhs : ToomRightHold B k := ⟨bank,⟨[],xs⟩,xt,blankToomPoints k,finish⟩
  let rails : ToomOperandReturns := ⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩
  let hchild : ToomPendingReadback k := ⟨rails,finish⟩
  let hread : ToomRetainedReadback B k := ⟨bank,rails,xt,yt⟩
  let cs := toomChildSlotsOfWords xv yv (fun _ => [])
  obtain ⟨tx,hxCost,X⟩ := mountedToomOperand w k xs limbRuler hk hr
  have A : ChargedSegment (mountedToomLayerTick P)
      (mountedToomLayerInput bank w k xs ys limbRuler outRuler delays)
      (.right (toomOperandInput w k ys limbRuler) rhs) [] (tx+1) := by
    have H := toomChargedRoute toomOperandTick (mountedToomLayerTick P) operandFinished
      (fun s => .left s lhs) (leftToRight lhs) operandIdle
      (fun s h => by simp [mountedToomLayerTick,h])
      (fun s h => by simp [mountedToomLayerTick,h]) X rfl
    simpa [leftToRight,mountedToomLayerInput,lhs,rhs,xt,xv,operandInitialShape] using H
  obtain ⟨ty,hyCost,Y⟩ := mountedToomOperand w k ys limbRuler hk hr
  have B' : ChargedSegment (mountedToomLayerTick P)
      (.right (toomOperandInput w k ys limbRuler) rhs)
      (.children (toomChildrenInput bank cs) hchild) [] (ty+1) := by
    have H := toomChargedRoute toomOperandTick (mountedToomLayerTick P) operandFinished
      (fun s => .right s rhs) (rightToChildren rhs) operandIdle
      (fun s h => by simp [mountedToomLayerTick,h])
      (fun s h => by simp [mountedToomLayerTick,h]) Y rfl
    exact H
  have Qx (i : Fin n) : (xv i).length = q := canonicalBits_length _ _
  have Qy (i : Fin n) : (yv i).length = q := canonicalBits_length _ _
  obtain ⟨zs,good,tc,hcCost,D⟩ := mountedToomChildren P bank xv yv Qx Qy M
  have C' : ChargedSegment (mountedToomLayerTick P)
      (.children (toomChildrenInput bank cs) hchild)
      (.readback (mountedToomReadbackInput w k zs delays outRuler) hread) [] (tc+1) := by
    have H := toomChargedRoute (toomChildrenTick P) (mountedToomLayerTick P) childrenFinished
      (fun s => .children s hchild) (childrenToReadback hchild) (childrenIdle P)
      (fun s h => by simp [mountedToomLayerTick,h])
      (fun s h => by simp [mountedToomLayerTick,h]) D rfl
    simpa [childrenToReadback,hchild,cs,toomChildSlotsOfWords,preparedToomFrameFinish,finish,
      hread,xt,yt,mountedToomReadbackInput,mountedToomInterpolationInput,
      preparedToomSampleBank,toomPointCount,toomPointWidth] using H
  have ZL (i : Fin n) : (zs i).length ≤ 2*(w+toomSlack k) := (good i).2
  have ZV (i : Fin n) :
      represented id (zs i) = (toomSamples toomReferenceWord w k xs ys)[i.val]?.getD 0 := by
    have I : i.val < 2*k-1 := i.isLt
    simp only [toomSamples,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some,
      toomReferenceExact,← show xv i = toomNodeWord w k i.val xs from rfl,
      ← show yv i = toomNodeWord w k i.val ys from rfl]
    exact (good i).1
  obtain ⟨td,hdCost,E⟩ := mountedToomReadback toomReferenceWord w k xs ys zs delays outRuler
    hk hx hy ho ZL ZV dh (fun a b _ _ => toomReferenceExact a b)
  have Ref : toomUnsignedLayer toomReferenceWord w k xs ys = toomReferenceWord xs ys := by
    have F := toomUnsignedLayerExact toomReferenceWord w k xs ys hk hx hy
      (fun a b _ _ => toomReferenceExact a b)
    exact sameBits (F.1.trans (canonicalBits_length _ _).symm) (F.2.trans (toomReferenceExact _ _).symm)
  rw [Ref] at E
  have D' : ChargedSegment (mountedToomLayerTick P)
      (.readback (mountedToomReadbackInput w k zs delays outRuler) hread)
      (.readback (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩ ⟨[],toomReferenceWord xs ys⟩)
        (preparedToomSampleBank zs delays)) hread) [] td := by
    refine ⟨td,Nat.le_refl _,?_⟩
    rw [readbackLift,E]
  obtain ⟨cost,hCost,K⟩ := ((A.join B').join C').join D'
  refine ⟨zs,good,cost,?_,K⟩
  change td ≤ n*n*(2*L+4)+4*L+2*outRuler.length+11 at hdCost
  change tc ≤ n*(C+2)+1 at hcCost
  change cost ≤ 2*k*toomOperandLimbBudget w k+xs.length+ys.length+n*(C+2)+
    n*n*(2*L+4)+4*L+2*outRuler.length+19
  have Cap : 2*k*toomOperandLimbBudget w k = k*toomOperandLimbBudget w k+k*toomOperandLimbBudget w k := by ring
  rw [Cap]
  omega

end PrimeFieldTapeLedger.ReducedAddTape
