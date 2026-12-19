module
public import FactorizationAlgebra.NativePrimaryTournament

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament

open Polynomial BalancedRootRecursion NativeBerlekampCaller
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {Context : Type*}

/-- The initial digit packet is addressed by this particular outer root
polynomial, not merely by its degree or by the reusable primary context. -/
structure InitialDigit (h : (F p)[X]) where
  primary : PrimaryData p
  repr : Bi p

/-- Only the initial native digit producer and named proper-divisor backend
are supplied. There is no tournament, row degree or complete-root callback. -/
structure RootedBackend (p : ℕ) [Fact p.Prime] (Context : Type*) where
  ready : Context → ℕ → Prop
  init : (c : Context) → (h : (F p)[X]) → InitialDigit h
  proper : Context → (F p)[X] → (F p)[X] → (F p)[X]
  authentic : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    AuthenticDigit (init c h).primary h (init c h).repr
  proper_exact : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    ProperDivisorSpecBelow h (proper c h) h.natDegree

/-- Row and degree proof for exactly the descendant universe. In particular,
the original digit is not required to orient unrelated polynomials. -/
theorem rowFactsBelow_of_digit {S : PrimaryData p} {h : (F p)[X]} {D : Bi p}
    (H : AuthenticDigit S h D) {B : ℕ} (hcap : B < p) :
    RowFactsBelow h (degreePolynomial D) (rowPolynomial D) B := by
  constructor
  · intro g hdiv G hmany hB hnc
    exact tournament_mixed g _ _ G (nativeTournament_of_digit H G hdiv (by omega))
      (hB.trans_lt hcap) (by omega) hnc
  · intro g hdiv G hmany hB hscalar a ha
    exact tournament_regular g _ _ G (nativeTournament_of_digit H G hdiv (by omega))
      (hB.trans_lt hcap) (by omega) hscalar a ha

/-- On a nontrivial call acquisition occurs once, relative to h. The same
packet is captured by the row and degree closures. Neither the recursive
controller nor the smaller-child search invokes init on a descendant. -/
noncomputable def rootedRoots (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) : List (F p) :=
  if h.natDegree = 0 then []
  else if h.natDegree = 1 then [-(h.coeff 0)]
  else
    let P := W.init c h
    balancedRoots (W.proper c h) (degreePolynomial P.repr) (rowPolynomial P.repr)
      h.natDegree h

theorem rootedRoots_nontrivial (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (hn : 1 < h.natDegree) :
    rootedRoots W c h =
      let P := W.init c h
      balancedRoots (W.proper c h) (degreePolynomial P.repr) (rowPolynomial P.repr)
        h.natDegree h := by
  have h0 : h.natDegree ≠ 0 := by omega
  have h1 : h.natDegree ≠ 1 := by omega
  simp [rootedRoots,h0,h1]

theorem rootedRoots_exact (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hn : 1 < h.natDegree) (hp : h.natDegree < p) :
    let xs := rootedRoots W c h
    rootProduct xs = h ∧ (xs : Multiset (F p)) = h.roots ∧
      xs.Nodup ∧ (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree := by
  rw [rootedRoots_nontrivial W c h hn]
  exact balancedRoots_exact_below _ _ _ (W.proper_exact c h G hr ho hn hp)
    (rowFactsBelow_of_digit (W.authentic c h G hr ho hn hp) hp) h dvd_rfl G le_rfl

/-- The actual callback passed to P11/P17. One reusable c legitimately
serves multiple unrelated calls; each run supplies its own h to init. -/
noncomputable def rootedBalancedPort (W : RootedBackend p Context) : BalancedSplitPort p Context where
  ready := W.ready
  run c h := some (rootedRoots W c h)
  on_reached c h hr ho hn hp hm hs hsep := by
    let xs := rootedRoots W c h
    have H := rootedRoots_exact W c h ⟨hm,hs,hsep⟩ hr ho hn hp
    exact ⟨xs,rfl,H.2.2.1,H.2.2.2.1⟩

theorem rootedBalancedPort_exact (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hn : 1 < h.natDegree) (hp : h.natDegree < p) :
    ∃ xs, (rootedBalancedPort W).run c h = some xs ∧ rootProduct xs = h ∧
      (xs : Multiset (F p)) = h.roots ∧ xs.Nodup ∧
      (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree := by
  exact ⟨rootedRoots W c h,rfl,rootedRoots_exact W c h G hr ho hn hp⟩

theorem rootedRoots_const (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (hn : h.natDegree = 0) : rootedRoots W c h = [] := by simp [rootedRoots,hn]

theorem rootedRoots_linear (W : RootedBackend p Context) (c : Context)
    (h : (F p)[X]) (hn : h.natDegree = 1) :
    rootedRoots W c h = [-(h.coeff 0)] := by simp [rootedRoots,hn]


section TwoInputs
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev B7 := F 7

private def rootedPrimary7 : PrimaryData 7 where
  u := -1
  k := 0
  t := 3
  odd_t := ⟨1,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

/-- Distinct parent packets, using the same scalar setup. The harmless
representative term h(T) is zero ONLY on the correctly selected input. -/
private noncomputable def init7 (h : B7[X]) : InitialDigit h :=
  ⟨rootedPrimary7,(C (C (4:B7)))*(unitMask 7-(delta 7)^3)+C h⟩

private theorem init7_eval (h : B7[X]) (x y : B7) :
    atPair (init7 h).repr x y =
      4*((if x=y then 0 else 1)-(x-y)^3)+h.eval x := by
  let f := (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))
  change f ((C (C (4:B7)))*(unitMask 7-(delta 7)^3)+C h) = _
  rw [map_add,map_mul,map_sub,map_pow]
  have h4 : f (C (C (4:B7))) = 4 := by simp [f]
  have h0 : f (C h) = h.eval x := by simp [f]
  rw [h4,h0]
  change 4*(atPair (unitMask 7) x y-(atPair (delta 7) x y)^3)+h.eval x = _
  rw [atPair_mask,atPair_delta]

private theorem init7_auth (h : B7[X]) : AuthenticDigit (init7 h).primary h (init7 h).repr := by
  constructor
  · intro x hx
    rw [init7_eval,hx]
    simp
  · intro x hx y _ hne
    have H : ∀ a b : B7, a ≠ b → ∃ i : Fin 2,
        (-1:B7)^i.val = (a-b)^3 ∧ 4*(1-(a-b)^3) = if i.val < 1 then 0 else 1 := by decide
    obtain ⟨i,hi,hb⟩ := H x y hne
    refine ⟨i.val,i.isLt,hi,?_⟩
    rw [init7_eval,ite_eq_right hne,hx,add_zero]
    exact hb

private noncomputable def find7 (h : B7[X]) : Option B7 :=
  firstCertifiedTest (fun a => h.IsRoot a) ((List.range 7).map (fun i : ℕ => (i:B7)))

private noncomputable def proper7 (h : B7[X]) : B7[X] :=
  match find7 h with
  | none => 1
  | some a => X-C a

private theorem proper7_ok (h : B7[X]) (D : SplitDomain h) (hn : 1 < h.natDegree) :
    (proper7 h).Monic ∧ proper7 h ∣ h ∧ 0 < (proper7 h).natDegree ∧
      (proper7 h).natDegree < h.natDegree := by
  have H : 0 < h.roots.toFinset.card := by rw [D.root_card]; omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp H
  have har := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  have he : a ∈ (List.range 7).map (fun i : ℕ => (i:B7)) :=
    List.mem_map.mpr ⟨a.val,List.mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
  obtain ⟨b,hb⟩ := firstCertifiedTest_complete (fun a => h.IsRoot a) _ ⟨a,he,har⟩
  have hbr := (firstCertifiedTest_sound (fun a => h.IsRoot a) _ hb).2
  have H' : find7 h = some b := hb
  rw [proper7,H']
  exact ⟨monic_X_sub_C b,dvd_iff_isRoot.mpr hbr,by simp,by simpa using hn⟩

private noncomputable def backend7 : RootedBackend 7 Unit where
  ready := fun _ _ => True
  init := fun _ => init7
  proper := fun _ _ => proper7
  authentic := fun _ h _ _ _ _ _ => init7_auth h
  proper_exact := fun _ _ _ _ _ _ _ g _ G hn _ => proper7_ok g G hn

private noncomputable def two (a b : B7) : B7[X] := (X-C a)*(X-C b)

private theorem two_domain (a b : B7) (hne : a ≠ b) : SplitDomain (two a b) := by
  refine ⟨(monic_X_sub_C a).mul (monic_X_sub_C b),
    (Splits.X_sub_C a).mul (Splits.X_sub_C b),?_⟩
  apply separable_X_sub_C.mul separable_X_sub_C
  apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
  intro h
  exact hne (sub_eq_zero.mp (by simpa [IsRoot.def] using (dvd_iff_isRoot.mp h)))

private theorem two_degree (a b : B7) : (two a b).natDegree = 2 := by
  rw [two,(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b),natDegree_X_sub_C,natDegree_X_sub_C]

private theorem two_roots (a b : B7) : (two a b).roots = {a}+{b} := by
  rw [two,roots_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)).ne_zero,
    roots_X_sub_C,roots_X_sub_C]

private theorem two_run (a b : B7) (hne : a ≠ b) :
    ∃ xs, (rootedBalancedPort backend7).run () (two a b) = some xs ∧
      (xs : Multiset B7) = {a}+{b} := by
  obtain ⟨xs,he,_,hs,_,_,_⟩ := rootedBalancedPort_exact backend7 () (two a b)
    (two_domain a b hne) trivial (by exact ⟨3,rfl⟩)
    (by rw [two_degree]; decide) (by rw [two_degree]; decide)
  exact ⟨xs,he,hs.trans (two_roots a b)⟩

-- The same Unit context legitimately serves two distinct h of the same
-- degree; each callback returns precisely its own original roots.
example :
    (∃ xs, (rootedBalancedPort backend7).run () (two 0 1) = some xs ∧
      (xs : Multiset B7) = {0}+{1}) ∧
    (∃ xs, (rootedBalancedPort backend7).run () (two 2 3) = some xs ∧
      (xs : Multiset B7) = {2}+{3}) :=
  ⟨two_run 0 1 (by decide),two_run 2 3 (by decide)⟩

-- An alien packet of the same degree fails even the authentic diagonal
-- check at root 2. Context reuse alone cannot authorize digit reuse.
example : ¬ AuthenticDigit (init7 (two 0 1)).primary (two 2 3) (init7 (two 0 1)).repr := by
  intro H
  have hr : (two 2 3).IsRoot 2 := by simp [two,IsRoot.def]
  have he := H.diagonal 2 hr
  rw [init7_eval] at he
  simp [two] at he
  exact (by decide : ¬((2:B7)=0 ∨ (2:B7)-1=0)) he

end TwoInputs


end PrimeFieldFactorization.NativePrimaryTournament
