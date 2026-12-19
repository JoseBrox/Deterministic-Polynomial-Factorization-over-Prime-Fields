module
public import FactorizationAlgebra.FixedPrimaryCrossTrace
@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

noncomputable def retainedThreshold (h c : (F p)[X]) : (F p)[X] :=
  let Q : (F p)[X] := ∏ j ∈ Finset.range ((h.natDegree-1)/2+1), (X-C (j : F p))
  (Q.comp c) %ₘ h

theorem retainedThreshold_exact (D : Bi p) (h c : (F p)[X])
    (hc : c = degreeRep h (degreePolynomial D h)) :
    retainedThreshold h c = thresholdPolynomial h (degreePolynomial D h) := by
  rw [hc]
  rfl

/-- Smaller child is supplied as H to the diagonal/cross trace instruction.
The returned pair remains in the caller's original left/right order. -/
noncomputable def orderedDegreeUpdate (D : Bi p) (old g h : (F p)[X]) :
    (F p)[X] × (F p)[X] :=
  if g.natDegree < h.natDegree then (updateDegrees D old h g).swap
  else updateDegrees D old g h

theorem orderedDegreeUpdate_exact {S : PrimaryData p} {root f g h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (df : f ∣ root) (Ff : SplitDomain f)
    (P : ProperSplit f g h) (old : (F p)[X])
    (hc : old = degreeRep f (degreePolynomial D f)) :
    orderedDegreeUpdate D old g h =
      (degreeRep g (degreePolynomial D g), degreeRep h (degreePolynomial D h)) := by
  have hn : old %ₘ f = (degreePolynomial D f) %ₘ f := by
    change old %ₘ f = degreeRep f (degreePolynomial D f)
    rw [← hc]
    apply (modByMonic_eq_self_iff Ff.monic).mpr
    rw [hc,degreeRep]
    exact degree_modByMonic_lt _ Ff.monic
  unfold orderedDegreeUpdate
  split
  · have P' : ProperSplit f h g :=
      ⟨(mul_comm h g).trans P.factorization,P.rightMonic,P.leftMonic,
        P.rightPositive,P.leftPositive,P.rightStrict,P.leftStrict⟩
    rw [updateDegrees_exact A df Ff P' old hn]
    rfl
  · exact updateDegrees_exact A df Ff P old hn

private theorem positiveProductSplit {f g h : (F p)[X]}
    (e : g*h = f) (gm : g.Monic) (hm : h.Monic)
    (gp : 0 < g.natDegree) (hp : 0 < h.natDegree) : ProperSplit f g h := by
  have hd := gm.natDegree_mul hm
  rw [e] at hd
  exact ⟨e,gm,hm,gp,hp,by omega,by omega⟩

/-- A regular branch actually uses two binary refinements, not a fresh
degree callback: (linear singleton × left, right), then (left, singleton).
The second returned coordinate of that second update is not used. -/
noncomputable def regularDegreeUpdate (D : Bi p) (old g h : (F p)[X]) (a : F p) :
    (F p)[X] × (F p)[X] :=
  let l := X-C a
  let outer := orderedDegreeUpdate D old (l*g) h
  let inner := orderedDegreeUpdate D outer.1 g l
  (inner.1,outer.2)

theorem regularDegreeUpdate_exact {S : PrimaryData p} {root f g h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (df : f ∣ root) (Ff : SplitDomain f)
    {a : F p} (P : RegularPacket f g h a) (hm : 1 < f.natDegree)
    (ho : Odd f.natDegree) (old : (F p)[X])
    (hc : old = degreeRep f (degreePolynomial D f)) :
    regularDegreeUpdate D old g h a =
      (degreeRep g (degreePolynomial D g), degreeRep h (degreePolynomial D h)) := by
  let l : (F p)[X] := X-C a
  have hl : l.Monic := monic_X_sub_C a
  have lp : 0 < l.natDegree := by simp [l]
  obtain ⟨k,hk⟩ := ho
  have gp : 0 < g.natDegree := by rw [P.leftHalf]; omega
  have hp : 0 < h.natDegree := by rw [P.rightHalf]; omega
  have gl : (l*g).Monic := hl.mul P.leftDomain.monic
  have glp : 0 < (l*g).natDegree := by rw [hl.natDegree_mul P.leftDomain.monic]; omega
  have out := positiveProductSplit P.product gl P.rightDomain.monic glp hp
  have ind : ProperSplit (l*g) g l := positiveProductSplit (mul_comm g l)
    P.leftDomain.monic hl gp lp
  have dl : l*g ∣ f := ⟨h, P.product.symm⟩
  have Sd := Ff.of_dvd gl dl
  change ((orderedDegreeUpdate D (orderedDegreeUpdate D old (l*g) h).1 g l).1,
    (orderedDegreeUpdate D old (l*g) h).2) = _
  rw [orderedDegreeUpdate_exact A df Ff out old hc]
  rw [orderedDegreeUpdate_exact A (dl.trans df) Sd ind _ rfl]

/-- Only the normalized threshold cut changes. Root choices, children,
and cross-trace updates remain in the one shared traversal. -/
structure RetainedThresholdPort (p : ℕ) [Fact p.Prime] where
  run : (F p)[X] → (F p)[X] → (F p)[X]
  correct : ∀ h c : (F p)[X], h.Monic → 0 < h.natDegree → c.degree < h.degree →
    run h c = retainedThreshold h c

noncomputable def referenceThresholdPort (p : ℕ) [Fact p.Prime] : RetainedThresholdPort p :=
  ⟨retainedThreshold, fun _ _ _ _ _ => rfl⟩

/-- Same source choices and output order as balancedRoots, but the current
normalized row-degree polynomial is carried through both branch shapes. -/
noncomputable def retainedRootsUsing (T : RetainedThresholdPort p) (proper : (F p)[X] → (F p)[X]) (D : Bi p) :
    ℕ → (F p)[X] → (F p)[X] → List (F p)
  | 0,_,_ => []
  | fuel+1,h,c =>
    if h.natDegree = 0 then []
    else if h.natDegree = 1 then [-(h.coeff 0)]
    else if c.natDegree = 0 then
      let a := oneRoot proper h.natDegree h
      let e := rowPolynomial D h a
      let g := regularLeft h e
      let k := regularRight h e a
      let child := regularDegreeUpdate D c g k a
      a :: (retainedRootsUsing T proper D fuel g child.1 ++
        retainedRootsUsing T proper D fuel k child.2)
    else
      let g := cut h (T.run h c)
      let k := h /ₘ g
      let child := orderedDegreeUpdate D c g k
      retainedRootsUsing T proper D fuel g child.1 ++ retainedRootsUsing T proper D fuel k child.2

theorem retainedRootsUsing_eq (T : RetainedThresholdPort p) {S : PrimaryData p} {root : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) {B : ℕ} (hcap : B < p)
    (proper : (F p)[X] → (F p)[X]) (H : ProperDivisorSpecBelow root proper B)
    (fuel : ℕ) (h c : (F p)[X]) (hd : h ∣ root) (G : SplitDomain h) (hB : h.natDegree ≤ B)
    (hc : c = degreeRep h (degreePolynomial D h)) :
    retainedRootsUsing T proper D fuel h c =
      balancedRoots proper (degreePolynomial D) (rowPolynomial D) fuel h := by
  have R := rowFactsBelow_of_digit A hcap
  induction fuel generalizing h c with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : h.natDegree = 0
    · simp [retainedRootsUsing,balancedRoots,hz]
    by_cases hl : h.natDegree = 1
    · simp [retainedRootsUsing,balancedRoots,hl]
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
      have bg : g.natDegree ≤ B := by rw [P.leftHalf]; omega
      have bk : k.natDegree ≤ B := by rw [P.rightHalf]; omega
      rw [retainedRootsUsing,ite_eq_right hz,ite_eq_right hl,ite_eq_left hcs,balancedRoots,ite_eq_right hz,ite_eq_right hl,ite_eq_left hs]
      change a :: (retainedRootsUsing T proper D fuel g (regularDegreeUpdate D c g k a).1 ++
        retainedRootsUsing T proper D fuel k (regularDegreeUpdate D c g k a).2) = _
      rw [regularDegreeUpdate_exact A hd G P hm ho c hc]
      rw [ih g _ (hdg.trans hd) P.leftDomain bg rfl, ih k _ (hdk.trans hd) P.rightDomain bk rfl]
    · have hcs : c.natDegree ≠ 0 := hc ▸ hs
      let g := cut h (thresholdPolynomial h (degreePolynomial D h))
      let k := h /ₘ g
      have P := threshold_proper G (R.mixed h hd G hm hB (Nat.pos_of_ne_zero hs))
      have hdg : g ∣ h := cut_dvd _ _
      have hdk : k ∣ h := ⟨g,by rw [mul_comm,P.factorization]⟩
      have hnormal : c.degree < h.degree := by
        rw [hc,degreeRep]
        exact degree_modByMonic_lt _ G.monic
      have hT := (T.correct h c G.monic (by omega) hnormal).trans
        (retainedThreshold_exact D h c hc)
      rw [retainedRootsUsing,ite_eq_right hz,ite_eq_right hl,ite_eq_right hcs,hT,
        balancedRoots,ite_eq_right hz,ite_eq_right hl,ite_eq_right hs]
      change retainedRootsUsing T proper D fuel g (orderedDegreeUpdate D c g k).1 ++
        retainedRootsUsing T proper D fuel k (orderedDegreeUpdate D c g k).2 = _
      rw [orderedDegreeUpdate_exact A hd G P c hc]
      exact congrArg₂ List.append
        (ih g _ (hdg.trans hd) (G.of_dvd P.leftMonic hdg) (P.leftStrict.le.trans hB) rfl)
        (ih k _ (hdk.trans hd) (G.of_dvd P.rightMonic hdk) (P.rightStrict.le.trans hB) rfl)

variable {Context : Type*}

noncomputable def rootedRetainedRootsUsing (T : RetainedThresholdPort p)
    (W : RootedBackend p Context) (c : Context) (h : (F p)[X]) : List (F p) :=
  if h.natDegree = 0 then []
  else if h.natDegree = 1 then [-(h.coeff 0)]
  else
    let P := W.init c h
    retainedRootsUsing T (W.proper c h) P.repr h.natDegree h
      (degreeRep h (degreePolynomial P.repr h))

theorem rootedRetainedRootsUsing_eq (T : RetainedThresholdPort p)
    (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hp : h.natDegree < p) :
    rootedRetainedRootsUsing T W c h = rootedRoots W c h := by
  by_cases hz : h.natDegree = 0
  · simp [rootedRetainedRootsUsing,rootedRoots,hz]
  by_cases hl : h.natDegree = 1
  · simp [rootedRetainedRootsUsing,rootedRoots,hl]
  have hm : 1 < h.natDegree := by omega
  rw [rootedRetainedRootsUsing, ite_eq_right hz, ite_eq_right hl, rootedRoots_nontrivial W c h hm]
  exact retainedRootsUsing_eq T (W.authentic c h G hr ho hm hp) hp
    (W.proper c h) (W.proper_exact c h G hr ho hm hp) _ _ _ dvd_rfl G le_rfl rfl

noncomputable def RootedBackend.retainedPortUsing (W : RootedBackend p Context)
    (T : RetainedThresholdPort p) : NativeBerlekampCaller.BalancedSplitPort p Context where
  ready := W.ready
  run c h := some (rootedRetainedRootsUsing T W c h)
  on_reached c h hr ho hn hp hm hs hsep := by
    let G : SplitDomain h := ⟨hm,hs,hsep⟩
    let xs := rootedRetainedRootsUsing T W c h
    have E : xs = rootedRoots W c h := rootedRetainedRootsUsing_eq T W c h G hr ho hp
    have H := rootedRoots_exact W c h G hr ho hn hp
    rw [← E] at H
    exact ⟨xs,rfl,H.2.2.1,H.2.2.2.1⟩

/-- Compatibility spelling: use the same traversal with the reference threshold. -/
noncomputable def retainedRootsFrom (proper : (F p)[X] → (F p)[X]) (D : Bi p) :
    ℕ → (F p)[X] → (F p)[X] → List (F p) :=
  retainedRootsUsing (referenceThresholdPort p) proper D

theorem retainedRootsFrom_eq {S : PrimaryData p} {root : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) {B : ℕ} (hcap : B < p)
    (proper : (F p)[X] → (F p)[X]) (H : ProperDivisorSpecBelow root proper B)
    (fuel : ℕ) (h c : (F p)[X]) (hd : h ∣ root) (G : SplitDomain h) (hB : h.natDegree ≤ B)
    (hc : c = degreeRep h (degreePolynomial D h)) :
    retainedRootsFrom proper D fuel h c =
      balancedRoots proper (degreePolynomial D) (rowPolynomial D) fuel h :=
  retainedRootsUsing_eq (referenceThresholdPort p) A hcap proper H fuel h c hd G hB hc

noncomputable def rootedRetainedRoots (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) : List (F p) :=
  rootedRetainedRootsUsing (referenceThresholdPort p) W c h

theorem rootedRetainedRoots_eq (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hp : h.natDegree < p) :
    rootedRetainedRoots W c h = rootedRoots W c h :=
  rootedRetainedRootsUsing_eq (referenceThresholdPort p) W c h G hr ho hp

noncomputable def RootedBackend.retainedPort (W : RootedBackend p Context) :
    NativeBerlekampCaller.BalancedSplitPort p Context :=
  W.retainedPortUsing (referenceThresholdPort p)

theorem retainedPort_run_eq (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hp : h.natDegree < p) :
    W.retainedPort.run c h = (rootedBalancedPort W).run c h := by
  change some (rootedRetainedRoots W c h) = some (rootedRoots W c h)
  rw [rootedRetainedRoots_eq W c h G hr ho hp]

end PrimeFieldFactorization.NativePrimaryTournament
