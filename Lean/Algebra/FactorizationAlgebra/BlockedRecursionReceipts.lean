module
public import FactorizationAlgebra.BlockedPrimaryRecursion

@[expose] public section
namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion ArrayLeverrier ThresholdBlocks ThresholdPowers

variable {p : ℕ} [Fact p.Prime] {Context : Type*}

/-- Original order is retained; the orientation is the actual branch taken
to request the smaller square and the H×G crossed rectangle. Dimensions,
not copied cells or compactly generated entries, are recorded. -/
structure RectangleIssue where
  left : ℕ
  right : ℕ
  swapped : Bool
  deriving DecidableEq

def rectangleSpec (g h : ℕ) : RectangleIssue := ⟨g,h,decide (g < h)⟩

def RectangleIssue.diagonal (r : RectangleIssue) : ℕ :=
  if r.swapped then r.left else r.right

def RectangleIssue.transverse (r : RectangleIssue) : ℕ :=
  if r.swapped then r.right else r.left

noncomputable def receiptedDegreeUpdate (D : Bi p) (old g h : (F p)[X]) :
    ((F p)[X] × (F p)[X]) × RectangleIssue :=
  if g.natDegree < h.natDegree then
    ((updateDegrees D old h g).swap, ⟨g.natDegree,h.natDegree,true⟩)
  else
    (updateDegrees D old g h, ⟨g.natDegree,h.natDegree,false⟩)

theorem receiptedDegreeUpdate_exact (D : Bi p) (old g h : (F p)[X]) :
    receiptedDegreeUpdate D old g h =
      (orderedDegreeUpdate D old g h,rectangleSpec g.natDegree h.natDegree) := by
  by_cases hs : g.natDegree < h.natDegree <;>
    simp [receiptedDegreeUpdate,orderedDegreeUpdate,rectangleSpec,hs]

theorem rectangleSpec_dims (g h : ℕ) :
    (rectangleSpec g h).diagonal = min g h ∧ (rectangleSpec g h).transverse = max g h := by
  by_cases hs : g < h
  · simp [rectangleSpec,RectangleIssue.diagonal,RectangleIssue.transverse,hs,
      min_eq_left hs.le,max_eq_right hs.le]
  · have hh := Nat.le_of_not_gt hs
    simp [rectangleSpec,RectangleIssue.diagonal,RectangleIssue.transverse,hs,
      min_eq_right hh,max_eq_left hh]

noncomputable def receiptedRegularUpdate (D : Bi p) (old g h : (F p)[X]) (a : F p) :
    ((F p)[X] × (F p)[X]) × (RectangleIssue × RectangleIssue) :=
  let l := X-C a
  let outer := receiptedDegreeUpdate D old (l*g) h
  let inner := receiptedDegreeUpdate D outer.1.1 g l
  ((inner.1.1,outer.1.2),(outer.2,inner.2))

theorem receiptedRegularUpdate_exact (D : Bi p) (old g h : (F p)[X]) (a : F p) :
    receiptedRegularUpdate D old g h a =
      (regularDegreeUpdate D old g h a,
        (rectangleSpec ((X-C a)*g).natDegree h.natDegree,rectangleSpec g.natDegree 1)) := by
  simp only [receiptedRegularUpdate,receiptedDegreeUpdate_exact,regularDegreeUpdate,natDegree_X_sub_C]

structure ThresholdIssue where
  quotientWidth : ℕ
  blockSide : ℕ
  operations : IssueCounts
  deriving DecidableEq

def thresholdSpec (m : ℕ) : ThresholdIssue :=
  let b := thresholdSide m
  ⟨m,b,⟨b-1,cols m b,cols (thresholdDegree m+1) b-1⟩⟩

/-- This calls the actual production threshold once; the receipt uses the
returned counters, not a second invocation or an estimated tariff. -/
noncomputable def thresholdWithReceipt (mul : (b : ℕ) → ProductExec (F p) b)
    (h c : (F p)[X]) : (F p)[X] × ThresholdIssue :=
  let T := blockedThreshold mul h c
  (T.1,⟨h.natDegree,thresholdSide h.natDegree,T.2⟩)

theorem thresholdWithReceipt_exact (mul : (b : ℕ) → ProductExec (F p) b)
    (ok : ∀ b, ProductCorrect (mul b)) {h c : (F p)[X]} (hm : h.Monic)
    (hp : 0 < h.natDegree) (hc : c.degree < h.degree) :
    thresholdWithReceipt mul h c = (retainedThreshold h c,thresholdSpec h.natDegree) := by
  simp only [thresholdWithReceipt,blockedThreshold_exact mul ok hm hp hc,blockedThreshold_counts,thresholdSpec]

/-- Every node records its actual control branch; singleton output is
distinguished from a scalar branch, which emits one selected root AND recurses. -/
inductive RecursionReceipt (A : Type*) where
  | empty
  | singleton (root : A)
  | threshold (t : ThresholdIssue) (r : RectangleIssue) (g h : ℕ)
      (left right : RecursionReceipt A)
  | regular (root : A) (outer inner : RectangleIssue) (g h : ℕ)
      (left right : RecursionReceipt A)

def RecursionReceipt.emitted {A : Type*} : RecursionReceipt A → List A
  | .empty => []
  | .singleton a => [a]
  | .threshold _ _ _ _ l r => l.emitted ++ r.emitted
  | .regular a _ _ _ _ l r => a :: (l.emitted ++ r.emitted)

def RecursionReceipt.valid {A : Type*} : RecursionReceipt A → ℕ → Prop
  | .empty,m => m = 0
  | .singleton _,m => m = 1
  | .threshold t r g h l k,m => m = g+h ∧ 0 < g ∧ 0 < h ∧
    t = thresholdSpec m ∧ r = rectangleSpec g h ∧ l.valid g ∧ k.valid h
  | .regular _ u v g h l k,m => m = 1+g+h ∧ 0 < g ∧ g = h ∧
    u = rectangleSpec (1+g) h ∧ v = rectangleSpec g 1 ∧ l.valid g ∧ k.valid h

theorem RecursionReceipt.emitted_length {A : Type*} (r : RecursionReceipt A) (m : ℕ)
    (V : r.valid m) : r.emitted.length = m := by
  induction r generalizing m with
  | empty => exact V.symm
  | singleton a => exact V.symm
  | threshold t u g h l k il ik =>
    obtain ⟨hm,_,_,_,_,vl,vk⟩ := V
    simp [RecursionReceipt.emitted,il g vl,ik h vk,hm]
  | regular a u v g h l k il ik =>
    obtain ⟨hm,_,_,_,_,vl,vk⟩ := V
    simp only [RecursionReceipt.emitted,List.length_cons,List.length_append,il g vl,ik h vk,hm]
    omega

/-- Logical crossed areas only. No claim is made that the reference
full-tensor trace generated exactly these cells or paid this unit cost. -/
def RecursionReceipt.crossArea {A : Type*} : RecursionReceipt A → ℕ
  | .empty | .singleton _ => 0
  | .threshold _ r _ _ l k => r.left*r.right + l.crossArea + k.crossArea
  | .regular _ u v _ _ l k => u.left*u.right + v.left*v.right + l.crossArea + k.crossArea

theorem RecursionReceipt.crossArea_identity {A : Type*} (r : RecursionReceipt A) (m : ℕ)
    (V : r.valid m) : 2*r.crossArea + m = m*m := by
  induction r generalizing m with
  | empty => have hm : m = 0 := V; simp [RecursionReceipt.crossArea,hm]
  | singleton a => have hm : m = 1 := V; simp [RecursionReceipt.crossArea,hm]
  | threshold t u g h l k il ik =>
    obtain ⟨hm,_,_,_,hr,vl,vk⟩ := V
    have Iv := il g vl
    have Ik := ik h vk
    rw [RecursionReceipt.crossArea, hr, hm]
    change 2*(g*h+l.crossArea+k.crossArea)+(g+h) = (g+h)*(g+h)
    nlinarith
  | regular a u v g h l k il ik =>
    obtain ⟨hm,_,_,hu,hv,vl,vk⟩ := V
    have Iv := il g vl
    have Ik := ik h vk
    rw [RecursionReceipt.crossArea,hu,hv,hm]
    change 2*((1+g)*h+g*1+l.crossArea+k.crossArea)+(1+g+h) = (1+g+h)*(1+g+h)
    nlinarith

def RecursionReceipt.binaryUpdates {A : Type*} : RecursionReceipt A → ℕ
  | .empty | .singleton _ => 0
  | .threshold _ _ _ _ l k => 1 + l.binaryUpdates + k.binaryUpdates
  | .regular _ _ _ _ _ l k => 2 + l.binaryUpdates + k.binaryUpdates

theorem RecursionReceipt.binaryUpdates_exact {A : Type*} (r : RecursionReceipt A) (m : ℕ)
    (V : r.valid m) : r.binaryUpdates = m-1 := by
  induction r generalizing m with
  | empty => have hm : m = 0 := V; simp [RecursionReceipt.binaryUpdates,hm]
  | singleton a => have hm : m = 1 := V; simp [RecursionReceipt.binaryUpdates,hm]
  | threshold t u g h l k il ik =>
    obtain ⟨hm,hg,hh,_,_,vl,vk⟩ := V
    rw [RecursionReceipt.binaryUpdates,il g vl,ik h vk]
    omega
  | regular a u v g h l k il ik =>
    obtain ⟨hm,hg,he,_,_,vl,vk⟩ := V
    rw [RecursionReceipt.binaryUpdates,il g vl,ik h vk]
    omega

/-- One computation produces both the ordered list and the event tree. A
regular node's two degree updates are executed where its two records arise.
No mathematical proof below executes this routine again at runtime. -/
noncomputable def receiptedRootsFrom (mul : (b : ℕ) → ProductExec (F p) b)
    (proper : (F p)[X] → (F p)[X]) (D : Bi p) :
    ℕ → (F p)[X] → (F p)[X] → List (F p) × RecursionReceipt (F p)
  | 0,_,_ => ([],.empty)
  | fuel+1,h,c =>
    if h.natDegree = 0 then ([],.empty)
    else if h.natDegree = 1 then
      let a := -(h.coeff 0)
      ([a],.singleton a)
    else if c.natDegree = 0 then
      let a := oneRoot proper h.natDegree h
      let e := rowPolynomial D h a
      let g := regularLeft h e
      let k := regularRight h e a
      let child := receiptedRegularUpdate D c g k a
      let l := receiptedRootsFrom mul proper D fuel g child.1.1
      let r := receiptedRootsFrom mul proper D fuel k child.1.2
      (a :: (l.1 ++ r.1),.regular a child.2.1 child.2.2 g.natDegree k.natDegree l.2 r.2)
    else
      let t := thresholdWithReceipt mul h c
      let g := cut h t.1
      let k := h /ₘ g
      let child := receiptedDegreeUpdate D c g k
      let l := receiptedRootsFrom mul proper D fuel g child.1.1
      let r := receiptedRootsFrom mul proper D fuel k child.1.2
      (l.1 ++ r.1,.threshold t.2 child.2 g.natDegree k.natDegree l.2 r.2)

theorem receiptedRootsFrom_exact
    (mul : (b : ℕ) → ProductExec (F p) b) (ok : ∀ b, ProductCorrect (mul b))
    {S : PrimaryData p} {root : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) {B : ℕ} (hcap : B < p)
    (proper : (F p)[X] → (F p)[X]) (H : ProperDivisorSpecBelow root proper B)
    (fuel : ℕ) (h c : (F p)[X]) (hd : h ∣ root) (G : SplitDomain h)
    (hB : h.natDegree ≤ B) (hf : h.natDegree ≤ fuel)
    (hc : c = degreeRep h (degreePolynomial D h)) :
    let out := receiptedRootsFrom mul proper D fuel h c
    out.1 = balancedRoots proper (degreePolynomial D) (rowPolynomial D) fuel h ∧
      out.2.valid h.natDegree ∧ out.2.emitted = out.1 := by
  have R := rowFactsBelow_of_digit A hcap
  induction fuel generalizing h c with
  | zero =>
    have hz : h.natDegree = 0 := by omega
    simp [receiptedRootsFrom,balancedRoots,RecursionReceipt.valid,RecursionReceipt.emitted,hz]
  | succ fuel ih =>
    by_cases hz : h.natDegree = 0
    · simp [receiptedRootsFrom,balancedRoots,RecursionReceipt.valid,RecursionReceipt.emitted,hz]
    by_cases hl : h.natDegree = 1
    · simp [receiptedRootsFrom,balancedRoots,RecursionReceipt.valid,RecursionReceipt.emitted,hl]
    have hm : 1 < h.natDegree := by omega
    by_cases hs : (degreeRep h (degreePolynomial D h)).natDegree = 0
    · have hcs : c.natDegree = 0 := hc ▸ hs
      let a := oneRoot proper h.natDegree h
      let e := rowPolynomial D h a
      let g := regularLeft h e
      let k := regularRight h e a
      have ha : h.IsRoot a := oneRoot_correct_below _ H _ _ hd G (by omega) hB le_rfl
      obtain ⟨ho,hdiag,hcnt⟩ := R.regular h hd G hm hB hs a ha
      have P := regular_packet G ho ha hdiag hcnt
      have hdg : g ∣ h := cut_dvd _ _
      have hdk : k ∣ h := ⟨(X-C a)*g,by rw [mul_comm,P.product]⟩
      have gl : g.natDegree < h.natDegree := by rw [P.leftHalf]; omega
      have kl : k.natDegree < h.natDegree := by rw [P.rightHalf]; omega
      have gm : 0 < g.natDegree := by obtain ⟨i,hi⟩ := ho; rw [P.leftHalf]; omega
      have sum : h.natDegree = 1 + g.natDegree + k.natDegree := by
        rw [← P.product, ((monic_X_sub_C a).mul P.leftDomain.monic).natDegree_mul
          P.rightDomain.monic, (monic_X_sub_C a).natDegree_mul P.leftDomain.monic,natDegree_X_sub_C]
      have rect : ((X-C a)*g).natDegree = 1+g.natDegree := by
        rw [(monic_X_sub_C a).natDegree_mul P.leftDomain.monic,natDegree_X_sub_C]
      have Il := ih g _ (hdg.trans hd) P.leftDomain (gl.le.trans hB) (by omega) rfl
      have Ir := ih k _ (hdk.trans hd) P.rightDomain (kl.le.trans hB) (by omega) rfl
      have HR : regularDegreeUpdate D c g k a =
          (degreeRep g (degreePolynomial D g),degreeRep k (degreePolynomial D k)) :=
        regularDegreeUpdate_exact A hd G P hm ho c hc
      simp only [receiptedRootsFrom,ite_eq_right hz,ite_eq_right hl,ite_eq_left hcs,
        balancedRoots,ite_eq_left hs,receiptedRegularUpdate_exact]
      rw [HR,rect]
      refine ⟨?_,⟨sum,gm,P.leftHalf.trans P.rightHalf.symm,rfl,rfl,Il.2.1,Ir.2.1⟩,?_⟩
      · rw [Il.1,Ir.1]
      · exact congrArg (List.cons a) (congrArg₂ List.append Il.2.2 Ir.2.2)
    · have hcs : c.natDegree ≠ 0 := hc ▸ hs
      have hn : c.degree < h.degree := by
        rw [hc,degreeRep]
        exact degree_modByMonic_lt _ G.monic
      have ht : thresholdWithReceipt mul h c =
          (thresholdPolynomial h (degreePolynomial D h),thresholdSpec h.natDegree) := by
        rw [thresholdWithReceipt_exact mul ok G.monic (by omega) hn,
          retainedThreshold_exact D h c hc]
      let g := cut h (thresholdPolynomial h (degreePolynomial D h))
      let k := h /ₘ g
      have P := threshold_proper G (R.mixed h hd G hm hB (Nat.pos_of_ne_zero hs))
      have hdg : g ∣ h := cut_dvd _ _
      have hdk : k ∣ h := ⟨g,by rw [mul_comm,P.factorization]⟩
      have sum : h.natDegree = g.natDegree+k.natDegree := by
        rw [← P.factorization,P.leftMonic.natDegree_mul P.rightMonic]
      have gl : g.natDegree < h.natDegree := P.leftStrict
      have kl : k.natDegree < h.natDegree := P.rightStrict
      have Il := ih g _ (hdg.trans hd) (G.of_dvd P.leftMonic hdg) (gl.le.trans hB) (by omega) rfl
      have Ir := ih k _ (hdk.trans hd) (G.of_dvd P.rightMonic hdk) (kl.le.trans hB) (by omega) rfl
      simp only [receiptedRootsFrom,ite_eq_right hz,ite_eq_right hl,ite_eq_right hcs,ht,
        balancedRoots,ite_eq_right hs,receiptedDegreeUpdate_exact,
        orderedDegreeUpdate_exact A hd G P c hc]
      refine ⟨?_,⟨sum,P.leftPositive,P.rightPositive,rfl,rfl,Il.2.1,Ir.2.1⟩,?_⟩
      · rw [Il.1,Ir.1]
      · exact congrArg₂ List.append Il.2.2 Ir.2.2

noncomputable def RootedBackend.blockedWithReceipt (W : RootedBackend p Context)
    (mul : (b : ℕ) → ProductExec (F p) b) (c : Context) (h : (F p)[X]) :
    List (F p) × RecursionReceipt (F p) :=
  if h.natDegree = 0 then ([],.empty)
  else if h.natDegree = 1 then
    let a := -(h.coeff 0)
    ([a],.singleton a)
  else
    let P := W.init c h
    receiptedRootsFrom mul (W.proper c h) P.repr h.natDegree h
      (degreeRep h (degreePolynomial P.repr h))

theorem blockedWithReceipt_exact (W : RootedBackend p Context)
    (mul : (b : ℕ) → ProductExec (F p) b) (ok : ∀ b, ProductCorrect (mul b))
    (c : Context) (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hp : h.natDegree < p) :
    let out := W.blockedWithReceipt mul c h
    some out.1 = (W.blockedPort mul ok).run c h ∧
      out.2.valid h.natDegree ∧ out.2.emitted = out.1 := by
  rw [blockedPort_run_eq W mul ok c h G hr ho hp]
  change some (W.blockedWithReceipt mul c h).1 = some (rootedRetainedRoots W c h) ∧ _
  rw [rootedRetainedRoots_eq W c h G hr ho hp]
  by_cases hz : h.natDegree = 0
  · simp [RootedBackend.blockedWithReceipt,rootedRoots,hz,RecursionReceipt.valid,RecursionReceipt.emitted]
  by_cases hl : h.natDegree = 1
  · simp [RootedBackend.blockedWithReceipt,rootedRoots,hl,RecursionReceipt.valid,RecursionReceipt.emitted]
  have hm : 1 < h.natDegree := by omega
  rw [RootedBackend.blockedWithReceipt,ite_eq_right hz,ite_eq_right hl,rootedRoots_nontrivial W c h hm]
  have E := receiptedRootsFrom_exact mul ok (W.authentic c h G hr ho hm hp) hp
    (W.proper c h) (W.proper_exact c h G hr ho hm hp) h.natDegree h _ dvd_rfl G le_rfl le_rfl rfl
  exact ⟨congrArg some E.1,E.2⟩

theorem thresholdSpec_width (m : ℕ) :
    (thresholdSpec m).quotientWidth = m ∧ 0 < (thresholdSpec m).blockSide ∧
      thresholdDegree m+1 ≤ (thresholdSpec m).blockSide * (thresholdSpec m).blockSide :=
  ⟨rfl,thresholdSide_pos m,Nat.succ_le_of_lt (Nat.lt_succ_sqrt (thresholdDegree m))⟩

/-- The existing API can project the ordered roots from the receipted
execution. Call blockedWithReceipt itself when the receipt is required. -/
noncomputable def RootedBackend.receiptedBlockedPort (W : RootedBackend p Context)
    (mul : (b : ℕ) → ProductExec (F p) b) (ok : ∀ b, ProductCorrect (mul b)) :
    NativeBerlekampCaller.BalancedSplitPort p Context where
  ready := W.ready
  run c h := some (W.blockedWithReceipt mul c h).1
  on_reached c h hr ho hn hp hm hs hsep := by
    let out := W.blockedWithReceipt mul c h
    obtain ⟨xs,Hxs,Hn,Hr⟩ := (W.blockedPort mul ok).on_reached c h hr ho hn hp hm hs hsep
    have H := (blockedWithReceipt_exact W mul ok c h ⟨hm,hs,hsep⟩ hr ho hp).1
    have He : out.1 = xs := Option.some.inj (H.trans Hxs)
    exact ⟨out.1,rfl,He ▸ Hn,fun a => He ▸ Hr a⟩

end PrimeFieldFactorization.NativePrimaryTournament
