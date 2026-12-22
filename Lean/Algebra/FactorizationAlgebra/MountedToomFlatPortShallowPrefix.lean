import FactorizationAlgebra.MountedToomFlatNestedSiblingBits
import FactorizationAlgebra.MountedToomFlatResumePorts

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The issued nonleaf is adopted into its actual raw-left reader on
the same physical tapes, with a single charged change of control. -/
inductive FlatPortShallowIngress (k : Nat) where
  | dispatch (s : FlatResumeDispatch k)
  | rawLeft (s : FlatRawLeftBitState k)

private def flatPortShallowEnter {k : Nat} (hk : 0<k) :
    FlatResumeDispatch k → Option (FlatRawLeftBitState k)
  | .cutoff s => flatRawLeftEnter hk s
  | _ => none

def flatPortShallowIngressTick {k : Nat} (hk : 0<k) :
    FlatPortShallowIngress k → FlatPortShallowIngress k × List Bool
  | .dispatch s =>
    match flatPortShallowEnter hk s with
    | some l => (.rawLeft l,[])
    | none =>
      let t := flatResumePortTick s
      (.dispatch t.1,t.2)
  | .rawLeft l =>
    let t := flatRawLeftBitTick l
    (.rawLeft t.1,t.2)

private def flatPortShallowAdopt {k : Nat} (hk : 0<k) (s : FlatResumeDispatch k) : FlatPortShallowIngress k :=
  match flatPortShallowEnter hk s with | some l => .rawLeft l | none => .dispatch s

private theorem flatPortShallowEnterIdle {k : Nat} (hk : 0<k) (s : FlatResumeDispatch k)
    (H : (flatPortShallowEnter hk s).isSome=true) : flatResumePortTick s=(s,[]) := by
  rw [flatResumePortTick_eq]
  cases s with
  | cutoff t =>
    rcases t with ⟨p,a,b,z,d⟩
    cases p <;> try contradiction
    case issued v => cases v <;> first | contradiction | rfl
  | _ => contradiction

theorem flatPortShallowAdoptRun {k : Nat} (hk : 0<k) {s t : FlatResumeDispatch k}
    {l : FlatRawLeftBitState k} {n : Nat}
    (Pre : ChargedSegment flatResumePortTick s t [] n) (At : flatPortShallowEnter hk t=some l) :
    ChargedSegment (flatPortShallowIngressTick hk) (.dispatch s) (.rawLeft l) [] (n+1) := by
  obtain ⟨m,M,E⟩ := Pre
  have P := toomChargedRoute flatResumePortTick (flatPortShallowIngressTick hk)
    (fun s => (flatPortShallowEnter hk s).isSome) FlatPortShallowIngress.dispatch (flatPortShallowAdopt hk)
    (flatPortShallowEnterIdle hk)
    (by intro s N; cases K : flatPortShallowEnter hk s with
        | none => rw [flatPortShallowIngressTick,K]
        | some l => rw [K] at N; contradiction)
    (by intro s N; cases K : flatPortShallowEnter hk s with
        | none => rw [K] at N; contradiction
        | some l => simp only [flatPortShallowIngressTick,flatPortShallowAdopt,K])
    E (by rw [At];rfl)
  obtain ⟨q,Q,V⟩ := P
  rw [flatPortShallowAdopt,At] at V
  exact ⟨q,by omega,V⟩

private theorem flatPortShallowScanRun {k : Nat} (hk : 0<k) (n : Nat) (s : FlatRawLeftBitState k) :
    execute (flatPortShallowIngressTick hk) n (.rawLeft s) =
      let u := execute flatRawLeftBitTick n s
      (.rawLeft u.1,u.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,flatPortShallowIngressTick]
    simp only [ih,execute.eq_2]

/-- Observable width aperture and the original blank result pair at
a live site, stated on its three unchanged physical roles. -/
def flatPortShallowReady {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (width : Nat) : Prop :=
  (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
  (p (flatBasePrefixSlot a i 1)).rest.length=width ∧
  p (flatBasePrefixSlot a i 2)=⟨[],[]⟩

def flatPortShallowIngressBudget {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : Nat :=
  (2+(flatRoutedChildPhysicalBudget a i p+3))+1+((flatRoutedChildSource a i p).length+1)

structure FlatPortShallowStep {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k)) (w : Nat)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (s : ToomBaseSixParentBoard k) (t : FlatRoutedChildTrace k)
    (e : Unit → ContinuationBitTape) (g : ToomBaseSixPopFrame k) (out : ToomBaseSixParentBoard k) : Prop where
  port : ChargedSegment flatResumePortTick (.resume (.readTag d f)) (.cutoff t.out) []
    (2+(flatRoutedChildPhysicalBudget a i p+3))
  child : FlatRoutedShallowReturn hk H bank marks a i p z w s t out
  ingress :
    ∃ (l r : FlatRawLeftBitState k),
      flatRawLeftEnter hk t.out=some l ∧
      l.bank=t.out.bank ∧ l.stack=t.out.stack ∧ l.depth=t.out.depth ∧
      execute flatRawLeftBitTick ((flatRoutedChildSource a i p).length+1) l=(r,[]) ∧
      ChargedSegment (flatPortShallowIngressTick hk) (.dispatch (.resume (.readTag d f))) (.rawLeft r) []
        (flatPortShallowIngressBudget a p i)
  next : execute toomBaseSixResumeTick 2 (.readTag e g)=(.choose (nextStackSite i) out,[])

private theorem flatPortShallowSiteRaw {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (r : Fin 3) :
    routeToomRaw (toomChildRoleLayout a i) p r=p (flatBasePrefixSlot a i r) := by
  change p (toomChildRoleLayout a i (.inl r)) = _
  simp [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]

set_option maxHeartbeats 1300000 in
/-- The port-executed issued state is the very input to the genuine
shallow nonleaf computation. There is one chooser and one launch,
and the saved parent is actually resumed through its new tag. -/
theorem mountedToomFlatPortShallowStep {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k)) (w width : Nat)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k) (s : ToomBaseSixParentBoard k)
    (Tag : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatRoutedChildCount i) s,[]))
    (Own : FlatBasePrefixOwned a p z marks s)
    (Ready : flatPortShallowReady a p i width)
    (Wide : toomRecursiveCutoff k<width) (Lower : width≤k*w) (Upper : k*w<width+k)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k) :
    ∃ t e g out, FlatPortShallowStep hk H bank marks a z p i w d f s t e g out := by
  obtain ⟨t,C,R⟩ := mountedToomFlatResumeDispatchLive hk bank marks a i p z s d f Tag Own
  obtain ⟨n,M,E⟩ := R
  have Port : ChargedSegment flatResumePortTick (.resume (.readTag d f)) (.cutoff t.out) []
      (2+(flatRoutedChildPhysicalBudget a i p+3)) :=
    ⟨n,M,(flatResumePortExecute_eq n _).trans E⟩
  have X : (flatRoutedChildSource a i p).length=width := by
    unfold flatRoutedChildSource
    rw [flatPortShallowSiteRaw,Ready.1]
  have Y : (routeToomRaw (toomChildRoleLayout a i) p 1).rest.length=width := by
    rw [flatPortShallowSiteRaw,Ready.2.1]
  have Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩ := by
    change routeToomRaw (toomChildRoleLayout a i) p 2=_
    rw [flatPortShallowSiteRaw]
    exact Ready.2.2
  obtain ⟨out,Q⟩ := mountedToomFlatRoutedShallowReturnFromIssued hk H bank marks a i p z s t C Own w
    (Y.trans X.symm) (X ▸ Wide) (X ▸ Lower) (X ▸ Upper) Below Blank
  obtain ⟨e,g,Next⟩ := Q.next
  refine ⟨t,e,g,out,⟨Port,Q,?_,Next⟩⟩
  obtain ⟨prep,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,N,_⟩ := Q.stages
  have At : flatPortShallowEnter hk (.cutoff t.out)=some prep.leftIn := N.prepare.enter
  have Adopt := flatPortShallowAdoptRun hk Port At
  have Left : prep.leftIn.stack=t.out.stack ∧ prep.leftIn.depth=t.out.depth := by
    have V := N.prepare.enter
    rw [flatRawLeftEnter,Q.nonleaf] at V
    have K := Option.some.inj V
    rw [← K]
    exact ⟨rfl,rfl⟩
  let L := (flatRoutedChildSource a i p).length+1
  have S : ChargedSegment (flatPortShallowIngressTick hk) (.rawLeft prep.leftIn) (.rawLeft prep.leftOut) [] L :=
    ⟨L,Nat.le_refl _,by rw [flatPortShallowScanRun,N.prepare.scan]⟩
  exact ⟨prep.leftIn,prep.leftOut,N.prepare.enter,N.prepare.same,Left.1,Left.2,N.prepare.scan,Adopt.join S⟩

/-- Successive paid port ingresses and authenticated same-bank child
returns. Their early physical charges add; the remaining real child
stages retain their own separate receipts. -/
inductive FlatPortShallowTrace {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (w lo : Nat) (p : ToomPhysicalPorts k) (d : Unit → ContinuationBitTape)
    (f : ToomBaseSixPopFrame k) (s : ToomBaseSixParentBoard k) :
    Nat → ToomPhysicalPorts k → (Unit → ContinuationBitTape) → ToomBaseSixPopFrame k →
    ToomBaseSixParentBoard k → Nat → Prop
  | start : FlatPortShallowTrace hk H bank marks a z w lo p d f s 0 p d f s 0
  | more {m : Nat} {q : ToomPhysicalPorts k} {e : Unit → ContinuationBitTape} {g : ToomBaseSixPopFrame k}
      {u : ToomBaseSixParentBoard k} {B : Nat}
      (T : FlatPortShallowTrace hk H bank marks a z w lo p d f s m q e g u B)
      (Live : lo+m<toomPointCount k)
      {t : FlatRoutedChildTrace k} {v : Unit → ContinuationBitTape} {j : ToomBaseSixPopFrame k}
      {out : ToomBaseSixParentBoard k}
      (Q : FlatPortShallowStep hk H bank marks a z q ⟨lo+m,Live⟩ w e g u t v j out) :
      FlatPortShallowTrace hk H bank marks a z w lo p d f s (m+1)
        (flatBasePrefixUpdate a q ⟨lo+m,Live⟩) v j out
        (B+flatPortShallowIngressBudget a q ⟨lo+m,Live⟩)

structure FlatPortShallowPrefixResult {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (w lo m : Nat) (Len : lo+m≤toomPointCount k)
    (p q : ToomPhysicalPorts k) (d e : Unit → ContinuationBitTape) (f g : ToomBaseSixPopFrame k)
    (s out : ToomBaseSixParentBoard k) (C : Nat) : Prop where
  trace : FlatPortShallowTrace hk H bank marks a z w lo p d f s m q e g out C
  owner : FlatBasePrefixOwned a q z marks out
  tag : execute toomBaseSixResumeTick 2 (.readTag e g)=(.choose (flatBasePrefixCount k (lo+m) Len) out,[])
  stable : ∀ x, (∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m →
    x≠flatBasePrefixSlot a j 2) → q x=p x
  products : ∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m →
    q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j

set_option maxHeartbeats 1300000 in
/-- Iterate over a bounded interval of real shallow nonleaf siblings,
on the same bank and tags, without a new setup of the parent. -/
theorem mountedToomFlatPortShallowPrefix {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (w width lo m : Nat) (Len : lo+m≤toomPointCount k)
    (p : ToomPhysicalPorts k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k) (s : ToomBaseSixParentBoard k)
    (Tag : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBasePrefixCount k lo (by omega)) s,[]))
    (Own : FlatBasePrefixOwned a p z marks s)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m → flatPortShallowReady a p i width)
    (Wide : toomRecursiveCutoff k<width) (Lower : width≤k*w) (Upper : k*w<width+k)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k) :
    ∃ (q : ToomPhysicalPorts k) (e : Unit → ContinuationBitTape) (g : ToomBaseSixPopFrame k)
      (out : ToomBaseSixParentBoard k) (C : Nat),
      FlatPortShallowPrefixResult hk H bank marks a z w lo m Len p q d e f g s out C := by
  induction m with
  | zero =>
    exact ⟨p,d,f,s,0,⟨.start,Own,Tag,fun _ _ => rfl,fun _ L R => by omega⟩⟩
  | succ m ih =>
    obtain ⟨q,e,g,u,C,F⟩ := ih (by omega) Tag (fun j L J => Ready j L (by omega))
    let i : Fin (toomPointCount k) := ⟨lo+m,by omega⟩
    have I : i.val=lo+m := rfl
    have Same (r : Fin 3) : q (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) := by
      apply F.stable
      intro j L J
      exact flatBasePrefixSlotApart a i j r 2 (.inl (fun E => by
        have K := congrArg Fin.val E
        omega))
    have FR := Ready i (by omega) (by omega)
    have A : flatPortShallowReady a q i width := by
      unfold flatPortShallowReady
      rw [Same 0,Same 1,Same 2]
      exact FR
    have T : execute toomBaseSixResumeTick 2 (.readTag e g)=(.choose (flatRoutedChildCount i) u,[]) := F.tag
    obtain ⟨t,v,j,out,V⟩ := mountedToomFlatPortShallowStep hk H bank marks a z q i w width e g u
      T F.owner A Wide Lower Upper Below
    let r := flatBasePrefixUpdate a q i
    have EqualProd : flatBasePrefixProduct a q i=flatBasePrefixProduct a p i := by
      unfold flatBasePrefixProduct
      rw [Same 0,Same 1]
    have Stable (x : ToomGlobalRole k) (U : ∀ j : Fin (toomPointCount k), lo ≤ j.val →
        j.val < lo+(m+1) → x≠flatBasePrefixSlot a j 2) : r x=p x := by
      have N : x≠flatBasePrefixSlot a i 2 := U i (by omega) (by omega)
      dsimp only [r]
      rw [flatBasePrefixUpdate,ite_eq_right N]
      exact F.stable x (fun j L J => U j L (by omega))
    have Products (j : Fin (toomPointCount k)) (A : lo≤j.val) (E : j.val<lo+(m+1)) :
        r (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j := by
      by_cases W : j=i
      · subst j
        dsimp only [r]
        rw [flatBasePrefixUpdate,ite_eq_left rfl,EqualProd]
      · dsimp only [r]
        rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i 2 2 (.inl W))]
        have U : j.val≠i.val := fun H => W (Fin.ext H)
        exact F.products j A (by omega)
    have Q := V.next
    have E : nextStackSite i=flatBasePrefixCount k (lo+(m+1)) Len := Fin.ext (by
      change (lo+m)+1=lo+(m+1); omega)
    rw [E] at Q
    exact ⟨r,v,j,out,_,⟨.more F.trace i.isLt V,V.child.outer,Q,Stable,Products⟩⟩

/-- At the sentinel, the existing port dispatcher actually enters
interpolation in five ticks on the same board. No extra child is issued. -/
theorem FlatPortShallowPrefixResult.terminal {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k} {w lo m : Nat}
    {Len : lo+m≤toomPointCount k} {p q : ToomPhysicalPorts k} {d e : Unit → ContinuationBitTape}
    {f g : ToomBaseSixPopFrame k} {s out : ToomBaseSixParentBoard k} {C : Nat}
    (R : FlatPortShallowPrefixResult hk H bank marks a z w lo m Len p q d e f g s out C)
    (End : lo+m=toomPointCount k) :
    execute flatResumePortTick 5 (.resume (.readTag e g))=(.readback ⟨.interpolate,out⟩,[]) ∧
    FlatBaseReadbackReceipt hk bank marks a q z out := by
  have E : flatBasePrefixCount k (lo+m) Len=flatBaseReadbackEnd k := Fin.ext End
  have Tag := R.tag
  rw [E] at Tag
  exact ⟨(flatResumePortExecute_eq 5 _).trans (flatResumeDispatchTerminal e g out Tag),
    mountedToomFlatBaseReadback hk bank marks a q z out R.owner⟩

end PrimeFieldTapeLedger.ReducedAddTape
