module
public import FactorizationAlgebra.RetainedPrimaryRecursion

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion NativeBerlekampCaller
variable {p : ℕ} [Fact p.Prime] {Context : Type*}

/-- The geometric callback is required only on a genuine regular descendant.
The same initial digit determines this scope and the native alternative. -/
def ScalarProperBelow (root : (F p)[X]) (D : Bi p)
    (pick : (F p)[X] → (F p)[X]) (B : ℕ) : Prop :=
  ∀ h, h ∣ root → SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    (degreeRep h (degreePolynomial D h)).natDegree = 0 → Odd h.natDegree →
    (pick h).Monic ∧ pick h ∣ h ∧ 0 < (pick h).natDegree ∧
      (pick h).natDegree < h.natDegree

/-- Apply the threshold on the current divisor, not on the original degree
polynomial. This guard also runs inside the existing smaller-child loop. -/
noncomputable def guardedDescendant (T : RetainedThresholdPort p)
    (D : Bi p) (pick : (F p)[X] → (F p)[X]) (h : (F p)[X]) : (F p)[X] :=
  let c := degreeRep h (degreePolynomial D h)
  if c.natDegree = 0 then pick h else cut h (T.run h c)

theorem scalarDescendant_odd {S : PrimaryData p} {root h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (G : SplitDomain h) (hd : h ∣ root)
    (hp : h.natDegree < p) (hn : 0 < h.natDegree)
    (hc : (degreeRep h (degreePolynomial D h)).natDegree = 0) : Odd h.natDegree := by
  have hs : 0 < h.roots.toFinset.card := by rwa [G.root_card]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hs
  have ha' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  exact (tournament_regular h _ _ G (nativeTournament_of_digit A G hd hn) hp hn hc a ha').1

theorem guardedDescendant_mixed (T : RetainedThresholdPort p)
    {S : PrimaryData p} {root h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (G : SplitDomain h) (hd : h ∣ root)
    (hp : h.natDegree < p) (hn : 0 < h.natDegree)
    (hc : 0 < (degreeRep h (degreePolynomial D h)).natDegree)
    (pick : (F p)[X] → (F p)[X]) :
    guardedDescendant T D pick h = cut h (thresholdPolynomial h (degreePolynomial D h)) ∧
    ProperSplit h (guardedDescendant T D pick h) (h /ₘ guardedDescendant T D pick h) := by
  have hc' : (degreeRep h (degreePolynomial D h)).degree < h.degree := by
    exact degree_modByMonic_lt _ G.monic
  have he := (T.correct h _ G.monic hn hc').trans (retainedThreshold_exact D h _ rfl)
  have he' : guardedDescendant T D pick h = cut h (thresholdPolynomial h (degreePolynomial D h)) := by
    simp [guardedDescendant, Nat.ne_of_gt hc, he]
  exact ⟨he', he' ▸ threshold_proper G
    (tournament_mixed h _ _ G (nativeTournament_of_digit A G hd hn) hp hn hc)⟩

theorem guardedDescendant_even (T : RetainedThresholdPort p)
    {S : PrimaryData p} {root h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (G : SplitDomain h) (hd : h ∣ root)
    (hp : h.natDegree < p) (hn : 0 < h.natDegree) (hev : Even h.natDegree)
    (pick : (F p)[X] → (F p)[X]) :
    guardedDescendant T D pick h = cut h (thresholdPolynomial h (degreePolynomial D h)) ∧
    ProperSplit h (guardedDescendant T D pick h) (h /ₘ guardedDescendant T D pick h) := by
  apply guardedDescendant_mixed T A G hd hp hn _ pick
  by_contra! hz
  obtain ⟨i, hi⟩ := hev
  obtain ⟨j, hj⟩ := scalarDescendant_odd A G hd hp hn (Nat.eq_zero_of_le_zero hz)
  omega

theorem guardedDescendant_spec (T : RetainedThresholdPort p) {S : PrimaryData p}
    {root : (F p)[X]} {D : Bi p} (A : AuthenticDigit S root D) {B : ℕ}
    (hcap : B < p) (pick : (F p)[X] → (F p)[X]) (P : ScalarProperBelow root D pick B) :
    ProperDivisorSpecBelow root (guardedDescendant T D pick) B := by
  intro h hd G hn hb
  by_cases hc : (degreeRep h (degreePolynomial D h)).natDegree = 0
  · have ho := scalarDescendant_odd A G hd (hb.trans_lt hcap) (by omega) hc
    simpa [guardedDescendant, hc] using P h hd G hn hb hc ho
  · obtain ⟨_, H⟩ := guardedDescendant_mixed T A G hd (hb.trans_lt hcap)
      (by omega) (Nat.pos_of_ne_zero hc) pick
    exact ⟨H.leftMonic, ⟨_, H.factorization.symm⟩, H.leftPositive, H.leftStrict⟩

/-- A rooted backend may now supply only the regular geometry. The initial
digit is still authenticated on the actual root input. -/
structure ScalarRootedBackend (p : ℕ) [Fact p.Prime] (Context : Type*) where
  ready : Context → ℕ → Prop
  init : (c : Context) → (h : (F p)[X]) → InitialDigit h
  proper : Context → (F p)[X] → (F p)[X] → (F p)[X]
  authentic : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    AuthenticDigit (init c h).primary h (init c h).repr
  proper_exact : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    ScalarProperBelow h (init c h).repr (proper c h) h.natDegree

noncomputable def ScalarRootedBackend.rootsUsing (W : ScalarRootedBackend p Context)
    (T : RetainedThresholdPort p) (c : Context) (h : (F p)[X]) : List (F p) :=
  if h.natDegree = 0 then []
  else if h.natDegree = 1 then [-(h.coeff 0)]
  else
    let P := W.init c h
    retainedRootsUsing T (guardedDescendant T P.repr (W.proper c h)) P.repr h.natDegree h
      (degreeRep h (degreePolynomial P.repr h))

theorem ScalarRootedBackend.rootsUsing_exact (W : ScalarRootedBackend p Context)
    (T : RetainedThresholdPort p) (c : Context) (h : (F p)[X]) (G : SplitDomain h)
    (hr : W.ready c h.natDegree) (ho : Odd p) (hn : 1 < h.natDegree)
    (hp : h.natDegree < p) :
    let xs := W.rootsUsing T c h
    rootProduct xs = h ∧ (xs : Multiset (F p)) = h.roots ∧
      xs.Nodup ∧ (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree := by
  let P := W.init c h
  let pg := guardedDescendant T P.repr (W.proper c h)
  have A := W.authentic c h G hr ho hn hp
  have H := guardedDescendant_spec T A hp _ (W.proper_exact c h G hr ho hn hp)
  have zero : h.natDegree ≠ 0 := by omega
  have one : h.natDegree ≠ 1 := by omega
  have E : W.rootsUsing T c h =
      balancedRoots pg (degreePolynomial P.repr) (rowPolynomial P.repr) h.natDegree h := by
    unfold rootsUsing
    rw [ite_eq_right zero, ite_eq_right one]
    exact retainedRootsUsing_eq T A hp pg H _ h _ dvd_rfl G le_rfl rfl
  dsimp only
  rw [E]
  exact balancedRoots_exact_below _ _ _ H (rowFactsBelow_of_digit A hp) h dvd_rfl G le_rfl

noncomputable def ScalarRootedBackend.portUsing (W : ScalarRootedBackend p Context)
    (T : RetainedThresholdPort p) : BalancedSplitPort p Context where
  ready := W.ready
  run c h := some (W.rootsUsing T c h)
  on_reached c h hr ho hn hp hm hs hsep := by
    let xs := W.rootsUsing T c h
    have H := W.rootsUsing_exact T c h ⟨hm,hs,hsep⟩ hr ho hn hp
    exact ⟨xs,rfl,H.2.2.1,H.2.2.2.1⟩

end PrimeFieldFactorization.NativePrimaryTournament
