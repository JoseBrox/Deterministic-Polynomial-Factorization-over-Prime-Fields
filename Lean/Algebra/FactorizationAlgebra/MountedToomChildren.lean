import FactorizationAlgebra.MountedToomOperand
import PrimeFieldFactorization.MountedReciprocalReducer

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Fixed physical head banks for the child stage. Each site has two
evaluated input tapes and one initially blank product tape. -/
structure ToomChildSlots (k : Nat) where
  left : ToomPoints k
  right : ToomPoints k
  product : ToomPoints k

structure ToomInactiveChildSlots (k : Nat) (i : Fin (toomPointCount k)) where
  left : {j : Fin (toomPointCount k) // j ≠ i} → WordHead
  right : {j : Fin (toomPointCount k) // j ≠ i} → WordHead
  product : {j : Fin (toomPointCount k) // j ≠ i} → WordHead

private def detachToomChild {k : Nat} (s : ToomChildSlots k) (i : Fin (toomPointCount k)) :
    ToomInactiveChildSlots k i :=
  ⟨fun j => s.left j.val,fun j => s.right j.val,fun j => s.product j.val⟩

private def attachToomChild {B : Type} {k : Nat} {i : Fin (toomPointCount k)}
    (s : ToomInactiveChildSlots k i) (p : ReusableProductPorts B) : ToomChildSlots k :=
  ⟨fun j => if h : j=i then p.left else s.left ⟨j,h⟩,
    fun j => if h : j=i then p.right else s.right ⟨j,h⟩,
    fun j => if h : j=i then p.product else s.product ⟨j,h⟩⟩

def toomChildSlotsOfWords {k : Nat} (leftWords rightWords productWords : Fin (toomPointCount k) → List Bool) :
    ToomChildSlots k :=
  ⟨fun i => ⟨[],leftWords i⟩,fun i => ⟨[],rightWords i⟩,fun i => ⟨[],productWords i⟩⟩

private def toomPutProduct {k : Nat} (all : Fin (toomPointCount k) → List Bool)
    (i : Fin (toomPointCount k)) (record : List Bool) : Fin (toomPointCount k) → List Bool :=
  fun j => if j=i then record else all j

private theorem toomReturnedSlots {B : Type} (bank : B) {k : Nat}
    (xs ys zs : Fin (toomPointCount k) → List Bool) (i : Fin (toomPointCount k)) (record : List Bool) :
    attachToomChild (detachToomChild (toomChildSlotsOfWords xs ys zs) i)
      ⟨bank,⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩ =
      toomChildSlotsOfWords xs ys (toomPutProduct zs i record) := by
  have E (ws : Fin (toomPointCount k) → List Bool) (v : List Bool) :
      (fun j => if j=i then (⟨[],v⟩ : WordHead) else ⟨[],ws j⟩) =
        (fun j => (⟨[],toomPutProduct ws i v j⟩ : WordHead)) := by
    funext j
    by_cases H : j=i <;> simp [toomPutProduct,H]
  have Stay (ws : Fin (toomPointCount k) → List Bool) : toomPutProduct ws i (ws i) = ws := by
    funext j
    by_cases H : j=i <;> simp [toomPutProduct,H]
  simp only [attachToomChild,detachToomChild,toomChildSlotsOfWords,dite_eq_ite,E,Stay]

inductive ToomChildrenState (B S : Type) (k : Nat) where
  | choose (count : Fin (toomPointCount k+1)) (bank : B) (slots : ToomChildSlots k)
  | running (i : Fin (toomPointCount k)) (s : S) (inactive : ToomInactiveChildSlots k i)
  | ready (bank : B) (slots : ToomChildSlots k)

private def nextToomChild {k : Nat} (i : Fin (toomPointCount k)) : Fin (toomPointCount k+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

def toomChildrenInput {B S : Type} {k : Nat} (bank : B) (slots : ToomChildSlots k) :
    ToomChildrenState B S k :=
  .choose ⟨0,by omega⟩ bank slots

private def beginToomChild {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (i : Fin (toomPointCount k)) (bank : B) (slots : ToomChildSlots k) : ToomChildrenState B S k :=
  .running i (P.enter ⟨bank,slots.left i,slots.right i,slots.product i⟩) (detachToomChild slots i)

private def endToomChild {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (i : Fin (toomPointCount k)) (inactive : ToomInactiveChildSlots k i) (s : S) :
    ToomChildrenState B S k :=
  match P.leave s with
  | some p => .choose (nextToomChild i) p.bank (attachToomChild inactive p)
  | none => .running i s inactive

/-- One child workspace, one active call. Each product comes from that
call's actual product head and is returned to its original site port.
Routing uses only fixed-arity finite control; the child contract pays
its own transitions, restores both input heads and its workspace. -/
def toomChildrenTick {B S : Type} {k : Nat} (P : ReusableMountedProduct B S) :
    ToomChildrenState B S k → ToomChildrenState B S k × List Bool
  | .choose count bank slots =>
    if h : count.val < toomPointCount k then (beginToomChild P ⟨count.val,h⟩ bank slots,[])
    else (.ready bank slots,[])
  | .running i s inactive =>
    if (P.leave s).isSome then (endToomChild P i inactive s,[])
    else let v := P.tick s; (.running i v.1 inactive,v.2)
  | s@(.ready _ _) => (s,[])

private theorem childEntryReceipt {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (i : Fin (toomPointCount k)) (bank : B) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (blank : zs i = []) (u : Nat) (record : List Bool) {q C : Nat}
    (H : ReusableMountedProductBound P bank q q C)
    (E : P.leave (execute P.tick u (P.enter ⟨bank,⟨[],xs i⟩,⟨[],ys i⟩,⟨[],[]⟩⟩)).1 =
      some ⟨bank,⟨[],xs i⟩,⟨[],ys i⟩,⟨[],record⟩⟩)
    (Z : (execute P.tick u (P.enter ⟨bank,⟨[],xs i⟩,⟨[],ys i⟩,⟨[],[]⟩⟩)).2 = []) :
    ChargedSegment (toomChildrenTick P)
      (.choose ⟨i.val,by have := i.isLt; omega⟩ bank (toomChildSlotsOfWords xs ys zs))
      (.choose (nextToomChild i) bank (toomChildSlotsOfWords xs ys (toomPutProduct zs i record))) [] (u+2) := by
  let slots := toomChildSlotsOfWords xs ys zs
  let a := P.enter ⟨bank,⟨[],xs i⟩,⟨[],ys i⟩,⟨[],[]⟩⟩
  let middle := beginToomChild P i bank slots
  have F : ChargedSegment (toomChildrenTick P)
      (.choose ⟨i.val,by have := i.isLt; omega⟩ bank slots) middle [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomChildrenTick,i.isLt,middle]⟩
  change P.leave (execute P.tick u a).1 = _ at E
  change (execute P.tick u a).2 = _ at Z
  have G : execute P.tick u a = ((execute P.tick u a).1,[]) := Prod.ext rfl Z
  have J := toomChargedRoute P.tick (toomChildrenTick P) (fun s => (P.leave s).isSome)
    (fun s => .running i s (detachToomChild slots i)) (endToomChild P i (detachToomChild slots i))
    H.idle (fun s h => by simp [toomChildrenTick,h]) (fun s h => by simp [toomChildrenTick,h])
    G (by rw [E]; rfl)
  have J' : ChargedSegment (toomChildrenTick P) middle
      (.choose (nextToomChild i) bank (toomChildSlotsOfWords xs ys (toomPutProduct zs i record))) [] (u+1) := by
    have Return : endToomChild P i (detachToomChild slots i) (execute P.tick u a).1 =
        .choose (nextToomChild i) bank (toomChildSlotsOfWords xs ys (toomPutProduct zs i record)) := by
      unfold endToomChild
      rw [E]
      simp only [slots,toomReturnedSlots]
    rw [Return] at J
    simpa [middle,beginToomChild,slots,a,toomChildSlotsOfWords,blank] using J
  obtain ⟨t,ht,T⟩ := F.join J'
  exact ⟨t,by omega,T⟩

/-- A real chronological prefix of child calls, with earlier exact
products preserved and each later product port still genuinely blank. -/
theorem mountedToomChildrenPrefix {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (bank : B) (xs ys : Fin (toomPointCount k) → List Bool) {q C : Nat}
    (XL : ∀ i, (xs i).length = q) (YL : ∀ i, (ys i).length = q)
    (M : ReusableMountedProductBound P bank q q C) (t : Nat) (ht : t ≤ toomPointCount k) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, i.val < t → represented id (zs i) = represented id (xs i)*represented id (ys i) ∧
        (zs i).length ≤ 2*q) ∧
      (∀ i, t ≤ i.val → zs i = []) ∧
      ChargedSegment (toomChildrenTick P) (toomChildrenInput bank (toomChildSlotsOfWords xs ys (fun _ => [])))
        (.choose ⟨t,by omega⟩ bank (toomChildSlotsOfWords xs ys zs)) [] (t*(C+2)) := by
  induction t with
  | zero =>
    exact ⟨fun _ => [],fun i h => by omega,fun _ _ => rfl,⟨0,Nat.zero_le _,rfl⟩⟩
  | succ t ih =>
    obtain ⟨zs,good,empty,R⟩ := ih (by omega)
    let i : Fin (toomPointCount k) := ⟨t,by omega⟩
    obtain ⟨u,hu,record,E,Z,V,L⟩ := M.run (xs i) (ys i) (XL i) (YL i)
    have A := childEntryReceipt P i bank xs ys zs (empty i (Nat.le_refl _)) u record M E Z
    let out := toomPutProduct zs i record
    have G (j : Fin (toomPointCount k)) (hj : j.val < t+1) :
        represented id (out j) = represented id (xs j)*represented id (ys j) ∧ (out j).length ≤ 2*q := by
      by_cases W : j=i
      · subst j
        simpa [out,toomPutProduct,Nat.two_mul] using And.intro V L
      · have Pj : j.val ≠ t := fun e => W (Fin.ext e)
        simpa [out,toomPutProduct,W] using good j (by omega)
    have H (j : Fin (toomPointCount k)) (hj : t+1 ≤ j.val) : out j = [] := by
      have W : j ≠ i := fun e => by
        subst j
        change t+1 ≤ t at hj
        omega
      simpa [out,toomPutProduct,W] using empty j (by omega)
    obtain ⟨cost,HC,ZC⟩ := R.join A
    exact ⟨out,G,H,⟨cost,by rw [Nat.succ_mul]; omega,ZC⟩⟩

/-- Full sequential child execution: exactly one supplied reusable
kernel is invoked at each site, in order, never one kernel per slot.
The physical product ports left by those calls are all returned. -/
theorem mountedToomChildren {B S : Type} {k : Nat} (P : ReusableMountedProduct B S)
    (bank : B) (xs ys : Fin (toomPointCount k) → List Bool) {q C : Nat}
    (XL : ∀ i, (xs i).length = q) (YL : ∀ i, (ys i).length = q)
    (M : ReusableMountedProductBound P bank q q C) :
    ∃ zs : Fin (toomPointCount k) → List Bool,
      (∀ i, represented id (zs i) = represented id (xs i)*represented id (ys i) ∧
        (zs i).length ≤ 2*q) ∧
      ChargedSegment (toomChildrenTick P) (toomChildrenInput bank (toomChildSlotsOfWords xs ys (fun _ => [])))
        (.ready bank (toomChildSlotsOfWords xs ys zs)) [] (toomPointCount k*(C+2)+1) := by
  obtain ⟨zs,G,_,R⟩ := mountedToomChildrenPrefix P bank xs ys XL YL M (toomPointCount k) (Nat.le_refl _)
  have A : ChargedSegment (toomChildrenTick P)
      (.choose ⟨toomPointCount k,by omega⟩ bank (toomChildSlotsOfWords xs ys zs))
      (.ready bank (toomChildSlotsOfWords xs ys zs)) [] 1 :=
    ⟨1,Nat.le_refl _,by simp [execute,toomChildrenTick]⟩
  exact ⟨zs,fun i => G i i.isLt,R.join A⟩

end PrimeFieldTapeLedger.ReducedAddTape
