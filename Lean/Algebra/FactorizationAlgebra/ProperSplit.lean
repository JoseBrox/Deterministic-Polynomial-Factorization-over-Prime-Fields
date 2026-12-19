module

public import FactorizationAlgebra.SplitTests

@[expose] public section

namespace PrimeFieldFactorization

/-- Scan only the supplied tests, inspecting a computed acceptance predicate. -/
def firstCertifiedTest {A : Type u} (good : A → Prop) [DecidablePred good] :
    List A → Option A
  | [] => none
  | c :: cs => if good c then some c else firstCertifiedTest good cs

theorem firstCertifiedTest_sound {A : Type u} (good : A → Prop) [DecidablePred good]
    (tests : List A) {c : A} (h : firstCertifiedTest good tests = some c) :
    c ∈ tests ∧ good c := by
  induction tests with
  | nil => simp [firstCertifiedTest] at h
  | cons a rest ih =>
    by_cases ha : good a
    · have heq : a = c := by simpa [firstCertifiedTest, ha] using h
      subst c
      exact ⟨List.mem_cons_self, ha⟩
    · obtain ⟨hm, hc⟩ := ih (by simpa [firstCertifiedTest, ha] using h)
      exact ⟨List.mem_cons_of_mem _ hm, hc⟩

theorem firstCertifiedTest_complete {A : Type u} (good : A → Prop) [DecidablePred good]
    (tests : List A) (hit : ∃ c ∈ tests, good c) :
    ∃ c, firstCertifiedTest good tests = some c := by
  induction tests with
  | nil => simp at hit
  | cons a rest ih =>
    by_cases ha : good a
    · exact ⟨a, by simp [firstCertifiedTest, ha]⟩
    · have hrest : ∃ c ∈ rest, good c := by
        obtain ⟨c, hm, hc⟩ := hit
        rcases List.mem_cons.mp hm with heq | hm'
        · subst c
          exact (ha hc).elim
        · exact ⟨c, hm', hc⟩
      obtain ⟨c, h⟩ := ih hrest
      exact ⟨c, by simpa [firstCertifiedTest, ha] using h⟩

/-- Abstract two-positive-degree bridge, independent of polynomial representations. -/
theorem twoProperDegrees_of_hit_miss {X : Type u} {R : Type v} [Zero R] [Mul R]
    (dEval qEval hEval : X → R) (nd nq nh : Nat)
    (degreeFactorization : nh = nd + nq)
    (evalFactorization : ∀ x, hEval x = dEval x * qEval x)
    (zeroProduct : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (dRootPositive : ∀ x, dEval x = 0 → 0 < nd)
    (qRootPositive : ∀ x, qEval x = 0 → 0 < nq)
    (a b : X) (hhit : dEval a = 0) (hmiss : dEval b ≠ 0) (hb : hEval b = 0) :
    0 < nd ∧ 0 < nq ∧ nd < nh ∧ nq < nh := by
  have hdpos := dRootPositive a hhit
  have hz : dEval b * qEval b = 0 := (evalFactorization b).symm.trans hb
  have hqpos := qRootPositive b ((zeroProduct _ _ hz).resolve_left hmiss)
  refine ⟨hdpos, hqpos, ?_, ?_⟩
  · rw [degreeFactorization]
    exact Nat.lt_add_of_pos_right hqpos
  · rw [degreeFactorization]
    exact Nat.lt_add_of_pos_left hdpos

/-- Instrumented version: the second component is the exact number of calls
to the supplied predicate, not a gate-complexity claim about the predicate. -/
def firstCertifiedTestCounted {A : Type u} (good : A → Prop) [DecidablePred good] :
    List A → Option A × Nat
  | [] => (none, 0)
  | c :: cs =>
    if good c then (some c, 1)
    else let r := firstCertifiedTestCounted good cs
         (r.1, r.2 + 1)

theorem firstCertifiedTestCounted_choice {A : Type u} (good : A → Prop) [DecidablePred good]
    (tests : List A) : (firstCertifiedTestCounted good tests).1 = firstCertifiedTest good tests := by
  induction tests with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : good a <;> simp [firstCertifiedTestCounted, firstCertifiedTest, ha, ih]

theorem firstCertifiedTestCounted_le_length {A : Type u} (good : A → Prop) [DecidablePred good]
    (tests : List A) : (firstCertifiedTestCounted good tests).2 ≤ tests.length := by
  induction tests with
  | nil => simp [firstCertifiedTestCounted]
  | cons a rest ih =>
    by_cases ha : good a
    · simp [firstCertifiedTestCounted, ha]
    · simpa [firstCertifiedTestCounted, ha] using Nat.succ_le_succ ih

example : firstCertifiedTestCounted (fun x : Nat => 0 < x ∧ x < 3) [0,3,2,1] = (some 2,3) := by
  decide

example : firstCertifiedTest (fun x : Nat => 0 < x ∧ x < 3) [0,3,2,1] = some 2 := by decide
example : firstCertifiedTest (fun x : Nat => 0 < x ∧ x < 3) [0,3,4] = none := by decide

end PrimeFieldFactorization

open Polynomial

namespace PrimeFieldFactorization

/-- The progress certificate returned to the recursive factorization caller. -/
structure ProperSplit {K : Type u} [Field K] (h d q : K[X]) : Prop where
  factorization : d * q = h
  leftMonic : d.Monic
  rightMonic : q.Monic
  leftPositive : 0 < d.natDegree
  rightPositive : 0 < q.natDegree
  leftStrict : d.natDegree < h.natDegree
  rightStrict : q.natDegree < h.natDegree

private theorem positiveNatDegree_of_eval_zero {K : Type u} [Field K]
    {p : K[X]} (hm : p.Monic) {a : K} (ha : p.eval a = 0) : 0 < p.natDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have hc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hz : p.coeff 0 = 0 := by
    calc
      p.coeff 0 = (C (p.coeff 0)).eval a := by simp
      _ = p.eval a := congrArg (fun r : K[X] => r.eval a) hc.symm
      _ = 0 := ha
  exact hm.ne_zero (by simpa only [hz, C_0] using hc)

/-- Pure P14 bridge, assuming the product identity and hit/miss contract proved by P11. -/
theorem properSplit_of_hit_miss {K : Type u} [Field K]
    {h d q : K[X]} (hm : h.Monic) (hd : d.Monic) (hprod : d * q = h)
    {a b : K} (hhit : d.eval a = 0) (hmiss : d.eval b ≠ 0)
    (hb : h.eval b = 0) : ProperSplit h d q := by
  have hq : q.Monic := hd.of_mul_monic_left (hprod.symm ▸ hm)
  have hdeg : h.natDegree = d.natDegree + q.natDegree := by
    rw [← hprod, hd.natDegree_mul hq]
  have heval (x : K) : h.eval x = d.eval x * q.eval x := by
    rw [← hprod, eval_mul]
  obtain ⟨hdpos, hqpos, hdlt, hqlt⟩ :=
    twoProperDegrees_of_hit_miss d.eval q.eval h.eval _ _ _ hdeg heval
      (fun _ _ hz => mul_eq_zero.mp hz)
      (fun _ hz => positiveNatDegree_of_eval_zero hd hz)
      (fun _ hz => positiveNatDegree_of_eval_zero hq hz)
      a b hhit hmiss hb
  exact ⟨hprod, hd, hq, hdpos, hqpos, hdlt, hqlt⟩

/-- A successful degree check alone suffices for the actual recursive factor pair.
No roots are needed by this checker. -/
theorem properSplit_of_degree_test {K : Type u} [Field K]
    {h d q : K[X]} (hm : h.Monic) (hd : d.Monic) (hprod : d * q = h)
    (hpos : 0 < d.natDegree) (hlt : d.natDegree < h.natDegree) :
    ProperSplit h d q := by
  have hq : q.Monic := hd.of_mul_monic_left (hprod.symm ▸ hm)
  have hdeg : h.natDegree = d.natDegree + q.natDegree := by
    rw [← hprod, hd.natDegree_mul hq]
  have hqpos : 0 < q.natDegree := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hdeg, hz, Nat.add_zero] at hlt
    exact (Nat.lt_irrefl _) hlt
  refine ⟨hprod, hd, hq, hpos, hqpos, hlt, ?_⟩
  rw [hdeg]
  exact Nat.lt_add_of_pos_left hpos

/-- Only one supplied value with a certified hit and miss is needed. The first
successful *computed* degree check may legitimately choose a different value. -/
theorem select_proper_split_of_supplied_hit_miss {K : Type u} [Field K]
    (h : K[X]) (hm : h.Monic) (tests : List K) (D Q : K → K[X])
    (hd : ∀ c ∈ tests, (D c).Monic)
    (hprod : ∀ c ∈ tests, D c * Q c = h)
    (hfound : ∃ c ∈ tests, ∃ a b : K, (D c).eval a = 0 ∧ (D c).eval b ≠ 0 ∧ h.eval b = 0) :
    ∃ c ∈ tests,
      firstCertifiedTest (fun c => 0 < (D c).natDegree ∧ (D c).natDegree < h.natDegree)
        tests = some c ∧ ProperSplit h (D c) (Q c) := by
  let good (c : K) : Prop := 0 < (D c).natDegree ∧ (D c).natDegree < h.natDegree
  let : DecidablePred good := fun c =>
    inferInstanceAs (Decidable (0 < (D c).natDegree ∧ (D c).natDegree < h.natDegree))
  have hex : ∃ c ∈ tests, good c := by
    obtain ⟨c, hc, a, b, hhit, hmiss, hb⟩ := hfound
    have hh := properSplit_of_hit_miss hm (hd c hc) (hprod c hc) hhit hmiss hb
    exact ⟨c, hc, hh.leftPositive, hh.leftStrict⟩
  obtain ⟨c, hc⟩ := firstCertifiedTest_complete good tests hex
  obtain ⟨hmem, hgood⟩ := firstCertifiedTest_sound good tests hc
  exact ⟨c, hmem, hc,
    properSplit_of_degree_test hm (hd c hmem) (hprod c hmem) hgood.1 hgood.2⟩

/-- Connect the P11 zero-test interface to a scalar-value test supplied by its caller. -/
theorem root_test_scalar_label_iff {K : Type u} [Field K]
    {d test : K[X]} {x c value : K}
    (p11 : d.eval x = 0 ↔ test.eval x = 0)
    (htest : test.eval x = value - c) :
    d.eval x = 0 ↔ value = c := by
  rw [p11, htest, sub_eq_zero]

/-- P14 caller: the list of supplied values is scanned by a decidable degree test
on the computed D, not by enumerating the roots. The proof of success uses the
P11 root semantics as an interface. The Q input is its computed quotient. -/
theorem select_proper_split {K : Type u} [Field K]
    (h : K[X]) (hm : h.Monic) (tests : List K) (label : K → K)
    (D Q : K → K[X])
    (hd : ∀ c ∈ tests, (D c).Monic)
    (hprod : ∀ c ∈ tests, D c * Q c = h)
    (hsem : ∀ c ∈ tests, ∀ {x : K}, h.eval x = 0 → ((D c).eval x = 0 ↔ label x = c))
    (hcover : ∀ {x : K}, h.eval x = 0 → label x ∈ tests)
    (hnonconstant : ∃ a b : K, h.eval a = 0 ∧ h.eval b = 0 ∧ label a ≠ label b) :
    ∃ c ∈ tests,
      firstCertifiedTest (fun c => 0 < (D c).natDegree ∧ (D c).natDegree < h.natDegree)
        tests = some c ∧ ProperSplit h (D c) (Q c) := by
  apply select_proper_split_of_supplied_hit_miss h hm tests D Q hd hprod
  obtain ⟨a, b, ha, hb, hab⟩ := hnonconstant
  have hc : label a ∈ tests := hcover ha
  have hhit : (D (label a)).eval a = 0 := (hsem (label a) hc ha).2 rfl
  have hmiss : (D (label a)).eval b ≠ 0 := fun hz => hab ((hsem (label a) hc hb).1 hz).symm
  exact ⟨label a, hc, a, b, hhit, hmiss, hb⟩

end PrimeFieldFactorization

namespace PrimeFieldFactorization

open Polynomial

/-- A nonconstant residue label, with its scalar labels already covered by
the supplied list, yields a proper split by actual normalized gcds and
monic division. The existence of such a label is a caller obligation. -/
theorem select_proper_split_from_polynomial_label {K : Type*} [Field K] [DecidableEq K]
    (h label : K[X]) (hm : h.Monic) (hsep : h.Separable) (tests : List K)
    (hcover : ∀ {x : K}, h.eval x = 0 → label.eval x ∈ tests)
    (hnonconstant : ∃ a b : K, h.eval a = 0 ∧ h.eval b = 0 ∧ label.eval a ≠ label.eval b) :
    let D (c : K) := normalize (EuclideanDomain.gcd h (label - C c))
    let Q (c : K) := h /ₘ D c
    ∃ c ∈ tests,
      firstCertifiedTest (fun c => 0 < (D c).natDegree ∧ (D c).natDegree < h.natDegree)
        tests = some c ∧ ProperSplit h (D c) (Q c) := by
  let D (c : K) := normalize (EuclideanDomain.gcd h (label - C c))
  let Q (c : K) := h /ₘ D c
  apply select_proper_split h hm tests (fun x => label.eval x) D Q
  · intro c _
    exact (split_test_monic_gcd h (label - C c) hm hsep).1
  · intro c _
    exact (split_test_monic_gcd h (label - C c) hm hsep).2.2.1
  · intro c _ x hx
    apply root_test_scalar_label_iff
    · exact (split_test_monic_gcd h (label - C c) hm hsep).2.2.2.2.1 x hx
    · simp
  · exact hcover
  · exact hnonconstant

end PrimeFieldFactorization
