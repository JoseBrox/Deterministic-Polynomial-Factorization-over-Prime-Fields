import FactorizationAlgebra.MountedToomFullStackCall

namespace PrimeFieldTapeLedger.ReducedAddTape

private abbrev LayerStack (k : Nat) := List (WordFrameCell (ToomStackTag k))
private abbrev LayerChildBank (B : Type) (k : Nat) := ToomDescentBank (B × ToomTailPorts k) k

/-- The wrapper overrides only the original layer's child dispatch. It
runs the existing operand production and readback phases, preserving
the live parking heads and older stack cursor across ordinary ticks. -/
inductive ToomStackLayerState (B S : Type) (k : Nat) where
  | live (s : MountedToomLayerState B Unit k) (parking : ToomCallRails) (stack : LayerStack k)
  | call (s : ToomFullStackCallState B S k)

/-- No path through the proved scheduler uses this inert child; the
wrapper intercepts every valid site before the old dispatch. The
ordinary layer still handles the stationary terminal site and the
other phases. -/
private def inertLayerChild (B : Type) : ReusableMountedProduct B Unit :=
  ⟨fun _ => (),fun s => (s,[]),fun _ => none⟩

private def layerCallReturned {B S : Type} {k : Nat} (s : ToomFullStackCallState B S k) : Bool :=
  match s with
  | .returned _ _ _ => true
  | _ => false

private def layerCallResume {B S : Type} {k : Nat} (s : ToomFullStackCallState B S k) : ToomStackLayerState B S k :=
  match s with
  | .returned p parking stack => .live p parking stack
  | _ => .call s

private theorem layerCallReturnedIdle {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (LayerChildBank B k) S)
    (s : ToomFullStackCallState B S k) (h : layerCallReturned s = true) :
    toomFullStackCallTick P s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def layerOrdinaryTick {B S : Type} {k : Nat}
    (s : MountedToomLayerState B Unit k) (parking : ToomCallRails) (stack : LayerStack k) :
    ToomStackLayerState B S k × List Bool :=
  let v := mountedToomLayerTick (inertLayerChild B) s
  (.live v.1 parking stack,v.2)

def toomStackLayerTick {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (LayerChildBank B k) S) :
    ToomStackLayerState B S k → ToomStackLayerState B S k × List Bool
  | .live s@(.children (.choose count _ _) _) parking stack =>
    if count.val < toomPointCount k then (.call (.begin s parking stack),[])
    else layerOrdinaryTick s parking stack
  | .live s parking stack => layerOrdinaryTick s parking stack
  | .call c =>
    if layerCallReturned c then (layerCallResume c,[])
    else let v := toomFullStackCallTick P c; (.call v.1,v.2)

def mountedToomStackLayerInput {B S : Type} (bank : B) (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) (older : LayerStack k) : ToomStackLayerState B S k :=
  .live (mountedToomLayerInput bank w k xs ys limbRuler outRuler delays) blankToomCallRails older

/-- Each prefix performs actual full frame push, calls the child once
on the same cleared frame heads, and pops the frame to resume the
actual mounted parent. No host reset or branch switching occurs. -/
theorem mountedToomStackLayerPrefix {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (LayerChildBank B k) S)
    (bank : B) (hold : ToomPendingReadback k) (older : LayerStack k)
    (xs ys : Fin (toomPointCount k) → List Bool) {q F C : Nat}
    (X : ∀ i, (xs i).length = q) (Y : ∀ i, (ys i).length = q)
    (rewound : ∀ i, (toomTailPorts hold i).past = []) (side : ∀ i, (toomTailPorts hold i).rest.length ≤ F)
    (M : ReusableMountedProductBound P ((bank,toomTailBlank k),toomBankBlank k) q q C)
    (t : Nat) (ht : t ≤ toomPointCount k) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, i.val < t → represented id (zs i) = represented id (xs i)*represented id (ys i) ∧
        (zs i).length ≤ 2*q) ∧
      (∀ i, t ≤ i.val → zs i = []) ∧
      ChargedSegment (toomStackLayerTick P)
        (.live (.children (toomChildrenInput bank (toomChildSlotsOfWords xs ys (fun _ => []))) hold)
          blankToomCallRails older)
        (.live (.children (.choose ⟨t,by omega⟩ bank (toomChildSlotsOfWords xs ys zs)) hold)
          blankToomCallRails older)
        [] (t*(mountedToomFullStackCallBudget k q F C+2)) := by
  induction t with
  | zero =>
    exact ⟨fun _ => [],fun i h => by omega,fun _ _ => rfl,⟨0,Nat.zero_le _,rfl⟩⟩
  | succ t ih =>
    obtain ⟨zs,good,empty,R⟩ := ih (by omega)
    let i : Fin (toomPointCount k) := ⟨t,by omega⟩
    let count : ToomStackTag k := ⟨t,by omega⟩
    let actual : MountedToomLayerState B Unit k :=
      .children (.choose count bank (toomChildSlotsOfWords xs ys zs)) hold
    have Z (j : Fin (toomPointCount k)) : (zs j).length ≤ 2*q := by
      by_cases H : j.val<t
      · exact (good j H).2
      · simp [empty j (Nat.le_of_not_gt H)]
    obtain ⟨record,HV,HL,u,hu,U⟩ :=
      mountedToomFullStackCall P bank i xs ys zs hold older X Y Z (empty i (Nat.le_refl _)) rewound side M
    have A : ChargedSegment (toomStackLayerTick P) (.live actual blankToomCallRails older)
      (.call (.begin actual blankToomCallRails older)) [] 1 := by
      exact ⟨1,Nat.le_refl _,by simp [execute,actual,count,toomStackLayerTick,show t < toomPointCount k by omega]⟩
    have B' := toomChargedRoute (toomFullStackCallTick P) (toomStackLayerTick P) layerCallReturned
      (.call) layerCallResume (layerCallReturnedIdle P)
      (fun s h => by simp [toomStackLayerTick,h]) (fun s h => by simp [toomStackLayerTick,h]) U rfl
    let out := toomPut zs i record
    have G (j : Fin (toomPointCount k)) (hj : j.val < t+1) :
        represented id (out j) = represented id (xs j)*represented id (ys j) ∧ (out j).length ≤ 2*q := by
      by_cases W : j=i
      · subst j
        simpa [out,toomPut] using And.intro HV HL
      · have Pj : j.val ≠ t := fun e => W (Fin.ext e)
        simpa [out,toomPut,W] using good j (by omega)
    have H (j : Fin (toomPointCount k)) (hj : t+1 ≤ j.val) : out j = [] := by
      have W : j ≠ i := fun e => by
        subst j
        change t+1 ≤ t at hj
        omega
      simpa [out,toomPut,W] using empty j (by omega)
    have B'' : ChargedSegment (toomStackLayerTick P) (.call (.begin actual blankToomCallRails older))
      (.live (.children (.choose ⟨t+1,by omega⟩ bank (toomChildSlotsOfWords xs ys out)) hold)
        blankToomCallRails older) [] (u+1) := B'
    obtain ⟨cost,HC,ZC⟩ := (R.join A).join B''
    exact ⟨out,G,H,⟨cost,by rw [Nat.succ_mul]; omega,ZC⟩⟩

private def operandReached {k : Nat} : ToomOperandState k → Bool
  | .ready _ _ _ _ => true
  | _ => false

private theorem operandReachedIdle {k : Nat} (s : ToomOperandState k) (h : operandReached s = true) :
    toomOperandTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def layerHeldTail (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) : ToomPendingReadback k :=
  let L := toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)
  ⟨⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
    ⟨fun i => ⟨[],delays i⟩,⟨[],List.replicate L false⟩,⟨[],outRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩

def toomStackSideWidth (w k : Nat) : Nat :=
  toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k) + (k*w+k*w)

private theorem heldTailRewound (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) (i : Fin (toomTailSlotCount k)) :
    (toomTailPorts (layerHeldTail w k xs ys limbRuler outRuler delays) i).past = [] := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [toomTailPorts,Fin.append_left]
    rfl
  · rw [toomTailPorts,Fin.append_right]
    fin_cases j <;> rfl

private theorem heldTailFits (w k : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool)
    (hk : 0 < k) (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (hr : limbRuler.length = w) (ho : outRuler.length = xs.length+ys.length)
    (dh : ∀ i, (delays i).length = w*i.val) (i : Fin (toomTailSlotCount k)) :
    (toomTailPorts (layerHeldTail w k xs ys limbRuler outRuler delays) i).rest.length ≤ toomStackSideWidth w k := by
  let L := toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)
  let F := toomStackSideWidth w k
  have E : F = L+(k*w+k*w) := rfl
  have X : xs.length ≤ F := by omega
  have Y : ys.length ≤ F := by omega
  have R : limbRuler.length ≤ F := by
    have H := Nat.mul_le_mul_right w (show 1 ≤ k by omega)
    simp only [Nat.one_mul] at H
    omega
  have O : outRuler.length ≤ F := by omega
  have A : (List.replicate L false).length ≤ F := by simp only [List.length_replicate]; omega
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [toomTailPorts,Fin.append_left]
    change (delays j).length ≤ F
    have J : j.val ≤ k+k := by
      have := j.isLt
      unfold toomPointCount at this
      omega
    have M := Nat.mul_le_mul_left w J
    have D : w*(k+k) = k*w+k*w := by ring
    rw [D] at M
    rw [dh j]
    omega
  · rw [toomTailPorts,Fin.append_right]
    fin_cases j <;> first | exact X | exact Y | exact R | exact O | exact A | exact Nat.zero_le _

private def stackReference (a b : List Bool) : List Bool :=
  canonicalBits (a.length+b.length) (represented id a * represented id b)

private theorem stackReferenceExact (a b : List Bool) :
    represented id (stackReference a b) = represented id a * represented id b := by
  have P : represented id a * represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold stackReference canonicalBits
  rw [represented_map]
  exact (encode_read _ _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem layerReadbackLift {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (LayerChildBank B k) S)
    (u : Nat) (s : ToomReadbackState k) (p : ToomRetainedReadback B k)
    (parking : ToomCallRails) (older : LayerStack k) :
    execute (toomStackLayerTick P) u (.live (.readback s p) parking older) =
      let v := execute toomReadbackTick u s
      (.live (.readback v.1 p) parking older,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih => simp only [execute.eq_2,toomStackLayerTick,layerOrdinaryTick,mountedToomLayerTick,ih]

def mountedToomStackLayerBudget (w k childCost leftWidth rightWidth outWidth : Nat) : Nat :=
  let n := toomPointCount k
  let q := toomPointWidth w k
  let L := toomAccumulatorWidth n w (2*q)
  2*k*toomOperandLimbBudget w k+leftWidth+rightWidth+
    n*(mountedToomFullStackCallBudget k q (toomStackSideWidth w k) childCost+2)+
    n*n*(2*L+4)+4*L+2*outWidth+19

/-- Complete fixed-arity mounted Toom layer with physical full-frame
suspension and restoration for every child, not a held parent work
bank per site. It runs both actual operand producers and the actual
interpolation/normalization, preserving the original stack. The
initial rulers/delay/zero tapes are prepared, and the reusable child
contract is supplied; neither preparation nor recursive closure is
claimed here. -/
theorem mountedToomStackLayer {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (LayerChildBank B k) S)
    (bank : B) (w : Nat) (xs ys limbRuler outRuler : List Bool)
    (delays : Fin (toomPointCount k) → List Bool) (older : LayerStack k) {C : Nat}
    (hk : 0 < k) (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (hr : limbRuler.length = w) (ho : outRuler.length = xs.length+ys.length)
    (dh : ∀ j, (delays j).length = w*j.val)
    (M : ReusableMountedProductBound P ((bank,toomTailBlank k),toomBankBlank k)
      (toomPointWidth w k) (toomPointWidth w k) C) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, represented id (zs i) =
        represented id (toomNodeWord w k i.val xs)*represented id (toomNodeWord w k i.val ys) ∧
        (zs i).length ≤ 2*toomPointWidth w k) ∧
      ChargedSegment (toomStackLayerTick P)
        (mountedToomStackLayerInput bank w k xs ys limbRuler outRuler delays older)
        (.live (.readback
          (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩
            ⟨[],canonicalBits (xs.length+ys.length) (represented id xs * represented id ys)⟩)
            (preparedToomSampleBank zs delays))
          ⟨bank,⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],limbRuler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
            fun i => ⟨[],toomNodeWord w k i.val xs⟩,fun i => ⟨[],toomNodeWord w k i.val ys⟩⟩)
          blankToomCallRails older)
        [] (mountedToomStackLayerBudget w k C xs.length ys.length outRuler.length) := by
  let q := toomPointWidth w k
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*q)
  let xv (i : Fin n) := toomNodeWord w k i.val xs
  let yv (i : Fin n) := toomNodeWord w k i.val ys
  let xt : ToomPoints k := fun i => ⟨[],xv i⟩
  let yt : ToomPoints k := fun i => ⟨[],yv i⟩
  let hold := layerHeldTail w k xs ys limbRuler outRuler delays
  let zero : ToomPoints k := fun _ => ⟨[],canonicalBits q 0⟩
  let blank : ToomPoints k := fun _ => ⟨[],[]⟩
  let lhs : ToomLeftHold B k := ⟨bank,⟨[],ys⟩,zero,blank,hold.finish⟩
  let rhs : ToomRightHold B k := ⟨bank,⟨[],xs⟩,xt,blank,hold.finish⟩
  let hread : ToomRetainedReadback B k := ⟨bank,hold.rails,xt,yt⟩
  let shell (s : MountedToomLayerState B Unit k) : ToomStackLayerState B S k :=
    .live s blankToomCallRails older
  let cstart := toomChildrenInput (S := Unit) bank (toomChildSlotsOfWords xv yv (fun _ => []))
  obtain ⟨tx,hxCost,X⟩ := mountedToomOperand w k xs limbRuler hk hr
  have A : ChargedSegment (toomStackLayerTick P)
      (mountedToomStackLayerInput bank w k xs ys limbRuler outRuler delays older)
      (shell (.right (toomOperandInput w k ys limbRuler) rhs)) [] (tx+1) := by
    let stay (s : ToomOperandState k) := shell (.left s lhs)
    have H := toomChargedRoute toomOperandTick (toomStackLayerTick P) operandReached stay
      (fun s => (toomStackLayerTick P (stay s)).1) operandReachedIdle
      (fun s h => by cases s <;> first | rfl | contradiction)
      (fun s h => by cases s <;> first | rfl | contradiction) X rfl
    exact H
  obtain ⟨ty,hyCost,Y⟩ := mountedToomOperand w k ys limbRuler hk hr
  have B' : ChargedSegment (toomStackLayerTick P) (shell (.right (toomOperandInput w k ys limbRuler) rhs))
      (shell (.children cstart hold)) [] (ty+1) := by
    let stay (s : ToomOperandState k) := shell (.right s rhs)
    have H := toomChargedRoute toomOperandTick (toomStackLayerTick P) operandReached stay
      (fun s => (toomStackLayerTick P (stay s)).1) operandReachedIdle
      (fun s h => by cases s <;> first | rfl | contradiction)
      (fun s h => by cases s <;> first | rfl | contradiction) Y rfl
    exact H
  have Qx (i : Fin n) : (xv i).length = q := canonicalBits_length _ _
  have Qy (i : Fin n) : (yv i).length = q := canonicalBits_length _ _
  obtain ⟨zs,good,_,u,hu,U⟩ := mountedToomStackLayerPrefix P bank hold older xv yv Qx Qy
    (heldTailRewound w k xs ys limbRuler outRuler delays)
    (heldTailFits w k xs ys limbRuler outRuler delays hk hx hy hr ho dh) M n (Nat.le_refl _)
  let terminal : ToomChildrenState B Unit k := .choose ⟨n,by omega⟩ bank (toomChildSlotsOfWords xv yv zs)
  let readback := mountedToomReadbackInput w k zs delays outRuler
  have C' : ChargedSegment (toomStackLayerTick P) (shell (.children terminal hold))
      (shell (.readback readback hread)) [] 2 := by
    let ready : ToomChildrenState B Unit k := .ready bank (toomChildSlotsOfWords xv yv zs)
    let middle := shell (.children ready hold)
    have N : ¬ n < toomPointCount k := Nat.lt_irrefl n
    have First : toomStackLayerTick P (shell (.children terminal hold)) = (middle,[]) := by
      simp only [shell,terminal,toomStackLayerTick,ite_eq_right N,layerOrdinaryTick,mountedToomLayerTick]
      change (ToomStackLayerState.live (S := S) (.children (toomChildrenTick (inertLayerChild B) terminal).1 hold)
        blankToomCallRails older,(toomChildrenTick (inertLayerChild B) terminal).2) = _
      simp only [terminal,toomChildrenTick,dite_eq_right N]
      rfl
    have Second : toomStackLayerTick P middle = (shell (.readback readback hread),[]) := rfl
    exact ⟨2,Nat.le_refl _,by simp only [execute.eq_2,First,Second,execute.eq_1,List.nil_append]⟩
  have ZL (i : Fin n) : (zs i).length ≤ 2*(w+toomSlack k) := (good i i.isLt).2
  have ZV (i : Fin n) :
      represented id (zs i) = (toomSamples stackReference w k xs ys)[i.val]?.getD 0 := by
    have I : i.val < 2*k-1 := i.isLt
    simp only [toomSamples,List.getElem?_map,List.getElem?_range I,Option.map_some,Option.getD_some,
      stackReferenceExact,← show xv i = toomNodeWord w k i.val xs from rfl,
      ← show yv i = toomNodeWord w k i.val ys from rfl]
    exact (good i i.isLt).1
  obtain ⟨td,hd,E⟩ := mountedToomReadback stackReference w k xs ys zs delays outRuler
    hk hx hy ho ZL ZV dh (fun a b _ _ => stackReferenceExact a b)
  have Ref : toomUnsignedLayer stackReference w k xs ys = stackReference xs ys := by
    have F := toomUnsignedLayerExact stackReference w k xs ys hk hx hy
      (fun a b _ _ => stackReferenceExact a b)
    exact sameBits (F.1.trans (canonicalBits_length _ _).symm) (F.2.trans (stackReferenceExact _ _).symm)
  rw [Ref] at E
  have D' : ChargedSegment (toomStackLayerTick P) (shell (.readback readback hread))
      (shell (.readback (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩ ⟨[],stackReference xs ys⟩)
        (preparedToomSampleBank zs delays)) hread)) [] td := by
    refine ⟨td,Nat.le_refl _,?_⟩
    change execute (toomStackLayerTick P) td (.live (.readback readback hread) _ _) = _
    rw [layerReadbackLift,E]
  have Prefix : ChargedSegment (toomStackLayerTick P) (shell (.children cstart hold))
      (shell (.children terminal hold)) [] u := ⟨u,Nat.le_refl _,U⟩
  obtain ⟨cost,g,K⟩ := ((((A.join B').join Prefix).join C').join D')
  refine ⟨zs,fun i => good i i.isLt,cost,?_,K⟩
  change td ≤ n*n*(2*L+4)+4*L+2*outRuler.length+11 at hd
  change cost ≤ 2*k*toomOperandLimbBudget w k+xs.length+ys.length+
    n*(mountedToomFullStackCallBudget k q (toomStackSideWidth w k) C+2)+
    n*n*(2*L+4)+4*L+2*outRuler.length+19
  have Cap : 2*k*toomOperandLimbBudget w k = k*toomOperandLimbBudget w k+k*toomOperandLimbBudget w k := by ring
  rw [Cap]
  omega

end PrimeFieldTapeLedger.ReducedAddTape
