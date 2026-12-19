module
public import FactorizationAlgebra.NativeBerlekampCaller
public import FactorizationAlgebra.FullOutputCore

@[expose] public section

namespace PrimeFieldFactorization.BalancedRootRecursion
open Polynomial
open scoped BigOperators
open NativeBerlekampCaller

variable {K : Type*} [Field K] [DecidableEq K]

/-- At each recursive source call, roots are still distinct and split. -/
structure SplitDomain (h : K[X]) : Prop where
  monic : h.Monic
  splits : h.Splits
  separable : h.Separable

omit [DecidableEq K] in
theorem SplitDomain.of_dvd {h d : K[X]} (D : SplitDomain h) (hm : d.Monic)
    (hd : d ∣ h) : SplitDomain d :=
  ⟨hm,D.splits.of_dvd D.monic.ne_zero hd,D.separable.of_dvd hd⟩

/-- Only one proper divisor is returned; the quotient is actually computed. -/
def ProperDivisorSpec (pick : K[X] → K[X]) (B : ℕ) : Prop :=
  ∀ h, SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    (pick h).Monic ∧ pick h ∣ h ∧ 0 < (pick h).natDegree ∧
      (pick h).natDegree < h.natDegree

/-- Only legal divisors of the current original root problem are reached. -/
def ProperDivisorSpecBelow (parent : K[X]) (pick : K[X] → K[X]) (B : ℕ) : Prop :=
  ∀ h, h ∣ parent → SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    (pick h).Monic ∧ pick h ∣ h ∧ 0 < (pick h).natDegree ∧
      (pick h).natDegree < h.natDegree

omit [DecidableEq K] in
theorem ProperDivisorSpec.below {pick : K[X] → K[X]} {B : ℕ}
    (H : ProperDivisorSpec pick B) (parent : K[X]) : ProperDivisorSpecBelow parent pick B :=
  fun h _ => H h

omit [DecidableEq K] in
theorem exactQuotient_product {h d : K[X]} (hm : d.Monic) (hd : d ∣ h) :
    d * (h /ₘ d) = h := by
  have H := (modByMonic_eq_zero_iff_dvd hm).mpr hd
  rw [modByMonic_eq_sub_mul_div, sub_eq_zero] at H
  exact H.symm

omit [DecidableEq K] in
theorem splitFromProperDivisor {h g : K[X]} (D : SplitDomain h) (hm : g.Monic)
    (hd : g ∣ h) (hpos : 0 < g.natDegree) (hlt : g.natDegree < h.natDegree) :
    ProperSplit h g (h /ₘ g) :=
  properSplit_of_degree_test D.monic hm (exactQuotient_product hm hd) hpos hlt

/-- Deterministic tie: first choose the named left factor. Replacing the tie
with a coefficient-list order does not affect correctness or degree bounds. -/
noncomputable def smallerFactor (h d : K[X]) : K[X] :=
  let q := h /ₘ d
  if d.natDegree ≤ q.natDegree then d else q

omit [DecidableEq K] in
theorem smallerFactor_spec {h d q : K[X]} (D : SplitDomain h) (hs : ProperSplit h d q)
    (hq : q = h /ₘ d) :
    let a := smallerFactor h d
    SplitDomain a ∧ a ∣ h ∧ 0 < a.natDegree ∧ a.natDegree ≤ h.natDegree/2 := by
  have hd : d ∣ h := ⟨q,hs.factorization.symm⟩
  have hqd : q ∣ h := ⟨d,by rw [mul_comm,hs.factorization]⟩
  have hdeg : h.natDegree = d.natDegree+q.natDegree := by
    rw [← hs.factorization,hs.leftMonic.natDegree_mul hs.rightMonic]
  by_cases H : d.natDegree ≤ q.natDegree
  · have hs' : smallerFactor h d = d := by simp [smallerFactor,← hq,H]
    simpa only [hs'] using And.intro (D.of_dvd hs.leftMonic hd)
      (And.intro hd (And.intro hs.leftPositive (show d.natDegree ≤ h.natDegree/2 by omega)))
  · have hs' : smallerFactor h d = q := by simp [smallerFactor,← hq,H]
    simpa only [hs'] using And.intro (D.of_dvd hs.rightMonic hqd)
      (And.intro hqd (And.intro hs.rightPositive (show q.natDegree ≤ h.natDegree/2 by omega)))

/-- The source one-root controller follows only a smaller child; it never
recursively factors the discarded complement. Fuel is a finite degree bound. -/
noncomputable def oneRoot (pick : K[X] → K[X]) : ℕ → K[X] → K
  | 0,_ => 0
  | fuel+1,h =>
      if h.natDegree ≤ 1 then -(h.coeff 0)
      else oneRoot pick fuel (smallerFactor h (pick h))

omit [DecidableEq K] in
theorem monic_linear_own_root {h : K[X]} (hm : h.Monic) (hd : h.natDegree = 1) :
    h.IsRoot (-(h.coeff 0)) := by
  change h.eval (-(h.coeff 0)) = 0
  calc
    _ = ((X : K[X])+C (h.coeff 0)).eval (-(h.coeff 0)) :=
      congrArg (Polynomial.eval (-(h.coeff 0))) (hm.eq_X_add_C hd)
    _ = _ := by simp

theorem oneRoot_correct_below (pick : K[X] → K[X]) {B : ℕ} {parent : K[X]}
    (H : ProperDivisorSpecBelow parent pick B)
    (fuel : ℕ) (h : K[X]) (hparent : h ∣ parent) (D : SplitDomain h) (hpos : 0 < h.natDegree)
    (hB : h.natDegree ≤ B) (hf : h.natDegree ≤ fuel) :
    h.IsRoot (oneRoot pick fuel h) := by
  induction fuel generalizing h with
  | zero => omega
  | succ fuel ih =>
    by_cases hlin : h.natDegree ≤ 1
    · simpa only [oneRoot,hlin,ite_true] using
        monic_linear_own_root D.monic (by omega)
    · have hmany : 1 < h.natDegree := by omega
      obtain ⟨hm,hd,hpos',hlt⟩ := H h hparent D hmany hB
      have hh := smallerFactor_spec D (splitFromProperDivisor D hm hd hpos' hlt) rfl
      obtain ⟨Da,had,hap,hhalf⟩ := hh
      have hless : (smallerFactor h (pick h)).natDegree < h.natDegree := by omega
      have ha := ih _ (had.trans hparent) Da hap (hless.le.trans hB) (by omega)
      rw [oneRoot,ite_eq_right hlin]
      exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans had)

theorem oneRoot_correct (pick : K[X] → K[X]) {B : ℕ} (H : ProperDivisorSpec pick B)
    (fuel : ℕ) (h : K[X]) (D : SplitDomain h) (hpos : 0 < h.natDegree)
    (hB : h.natDegree ≤ B) (hf : h.natDegree ≤ fuel) :
    h.IsRoot (oneRoot pick fuel h) :=
  oneRoot_correct_below pick (H.below h) fuel h dvd_rfl D hpos hB hf

noncomputable def cut (h r : K[X]) : K[X] := normalize (EuclideanDomain.gcd h r)

theorem cut_dvd (h r : K[X]) : cut h r ∣ h :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)

theorem cut_domain {h : K[X]} (D : SplitDomain h) (r : K[X]) :
    SplitDomain (cut h r) := by
  apply D.of_dvd _ (cut_dvd h r)
  apply monic_normalize
  intro hz
  exact D.monic.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1

theorem cut_root {h r : K[X]} {a : K} :
    (cut h r).IsRoot a ↔ h.IsRoot a ∧ r.IsRoot a := by
  rw [← dvd_iff_isRoot,cut,dvd_normalize_iff,dvd_iff_isRoot,isRoot_gcd_iff_isRoot_left_right]

theorem cut_degree {h r : K[X]} (D : SplitDomain h) :
    (cut h r).natDegree = (h.roots.toFinset.filter (fun a => r.IsRoot a)).card := by
  have E := cut_domain D r
  have he : (cut h r).roots.toFinset = h.roots.toFinset.filter (fun a => r.IsRoot a) := by
    ext x
    simp only [Finset.mem_filter,Multiset.mem_toFinset,mem_roots D.monic.ne_zero,
      mem_roots E.monic.ne_zero,cut_root]
  rw [← he,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots E.separable),
    E.splits.natDegree_eq_card_roots]

theorem threshold_proper {h r : K[X]} (D : SplitDomain h)
    (mixed : ∃ a b, h.IsRoot a ∧ h.IsRoot b ∧ r.IsRoot a ∧ ¬r.IsRoot b) :
    ProperSplit h (cut h r) (h /ₘ cut h r) := by
  obtain ⟨a,b,ha,hb,hra,hrb⟩ := mixed
  have e := cut_domain D r
  exact properSplit_of_hit_miss D.monic e.monic (exactQuotient_product e.monic (cut_dvd _ _))
    (cut_root.mpr ⟨ha,hra⟩) (fun hd => hrb (cut_root.mp hd).2) hb

noncomputable def regularLeft (h row : K[X]) : K[X] := cut h (row-1)

noncomputable def regularRight (h row : K[X]) (a : K) : K[X] :=
  h /ₘ ((X-C a)*regularLeft h row)

structure RegularPacket (h d q : K[X]) (a : K) : Prop where
  product : (X-C a)*d*q = h
  leftDomain : SplitDomain d
  rightDomain : SplitDomain q
  leftHalf : d.natDegree = (h.natDegree-1)/2
  rightHalf : q.natDegree = (h.natDegree-1)/2

/-- Literal regular-vertex row recovery: G1 is the normalized gcd with E−1;
G2 divides the original by the product of G1 and the diagonal root. The
given half-support law is on the actual input root set, never on a padded one. -/
theorem regular_packet {h row : K[X]} {a : K} (D : SplitDomain h)
    (hodd : Odd h.natDegree) (ha : h.IsRoot a) (hdiag : row.eval a = 0)
    (hc : (h.roots.toFinset.filter (fun r => row.eval r = 1)).card =
      (h.natDegree-1)/2) :
    RegularPacket h (regularLeft h row) (regularRight h row a) a := by
  let d := regularLeft h row
  let l := X-C a
  let q := regularRight h row a
  have Dd : SplitDomain d := cut_domain D _
  have hl : l.Monic := monic_X_sub_C a
  have hdiv : l*d ∣ h := by
    have hc' : IsCoprime l d := by
      apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
      intro hx
      have hh := (cut_root.mp (dvd_iff_isRoot.mp hx)).2
      simp [IsRoot.def,eval_sub,hdiag] at hh
    exact hc'.mul_dvd (dvd_iff_isRoot.mpr ha) (cut_dvd _ _)
  have he : l*d*q = h := exactQuotient_product (hl.mul Dd.monic) hdiv
  have hqm : q.Monic := (hl.mul Dd.monic).of_mul_monic_left (he.symm ▸ D.monic)
  have Dq := D.of_dvd hqm (by exact ⟨l*d,by rw [mul_comm,he]⟩)
  have hddeg : d.natDegree = (h.natDegree-1)/2 := by
    change (cut h (row-1)).natDegree = _
    rw [cut_degree D]
    simpa [IsRoot.def,eval_sub,sub_eq_zero] using hc
  have hdeg : h.natDegree = 1+d.natDegree+q.natDegree := by
    rw [← he,(hl.mul Dd.monic).natDegree_mul hqm,hl.natDegree_mul Dd.monic,
      natDegree_X_sub_C]
  obtain ⟨k,hk⟩ := hodd
  have hqdeg : q.natDegree = (h.natDegree-1)/2 := by omega
  exact ⟨he,Dd,Dq,hddeg,hqdeg⟩

noncomputable def degreeRep (h c : K[X]) : K[X] := c %ₘ h

noncomputable def thresholdPolynomial (h c : K[X]) : K[X] :=
  let Q : K[X] := ∏ j ∈ Finset.range ((h.natDegree-1)/2+1), (X-C (j : K))
  (Q.comp (degreeRep h c)) %ₘ h

/-- Proof interface for the actual row-degree and row polynomial producers.
Neither field carries a root, a factor, or the result of the gcd. -/
structure RowFacts (degreePolynomial : K[X] → K[X]) (row : K[X] → K → K[X])
    (B : ℕ) : Prop where
  mixed : ∀ h, SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    0 < (degreeRep h (degreePolynomial h)).natDegree →
    ∃ a b, h.IsRoot a ∧ h.IsRoot b ∧ (thresholdPolynomial h (degreePolynomial h)).IsRoot a ∧
      ¬(thresholdPolynomial h (degreePolynomial h)).IsRoot b
  regular : ∀ h, SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    (degreeRep h (degreePolynomial h)).natDegree = 0 →
    ∀ a, h.IsRoot a →
      Odd h.natDegree ∧ (row h a).eval a = 0 ∧
      (h.roots.toFinset.filter (fun r => (row h a).eval r = 1)).card = (h.natDegree-1)/2

/-- Row facts are needed only for descendants of the current original
root polynomial. The original source label remains fixed throughout. -/
structure RowFactsBelow (parent : K[X]) (degreePolynomial : K[X] → K[X])
    (row : K[X] → K → K[X]) (B : ℕ) : Prop where
  mixed : ∀ h, h ∣ parent → SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    0 < (degreeRep h (degreePolynomial h)).natDegree →
    ∃ a b, h.IsRoot a ∧ h.IsRoot b ∧ (thresholdPolynomial h (degreePolynomial h)).IsRoot a ∧
      ¬(thresholdPolynomial h (degreePolynomial h)).IsRoot b
  regular : ∀ h, h ∣ parent → SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    (degreeRep h (degreePolynomial h)).natDegree = 0 →
    ∀ a, h.IsRoot a →
      Odd h.natDegree ∧ (row h a).eval a = 0 ∧
      (h.roots.toFinset.filter (fun r => (row h a).eval r = 1)).card = (h.natDegree-1)/2

theorem RowFacts.below {c : K[X] → K[X]} {row : K[X] → K → K[X]} {B : ℕ}
    (R : RowFacts c row B) (parent : K[X]) : RowFactsBelow parent c row B :=
  ⟨fun h _ => R.mixed h,fun h _ => R.regular h⟩

/-- Actual source-shaped control: no expensive proper split at a nonscalar
node; a scalar node gets only one root via the smaller-child search. -/
noncomputable def balancedRoots (proper : K[X] → K[X]) (degreePolynomial : K[X] → K[X])
    (row : K[X] → K → K[X]) : ℕ → K[X] → List K
  | 0,_ => []
  | fuel+1,h =>
      if h.natDegree = 0 then []
      else if h.natDegree = 1 then [-(h.coeff 0)]
      else
        let c := degreePolynomial h
        if (degreeRep h c).natDegree = 0 then
          let a := oneRoot proper h.natDegree h
          let e := row h a
          let G₁ := regularLeft h e
          let G₂ := regularRight h e a
          a :: (balancedRoots proper degreePolynomial row fuel G₁ ++
            balancedRoots proper degreePolynomial row fuel G₂)
        else
          let G₁ := cut h (thresholdPolynomial h c)
          let G₂ := h /ₘ G₁
          balancedRoots proper degreePolynomial row fuel G₁ ++
            balancedRoots proper degreePolynomial row fuel G₂

noncomputable def rootProduct (xs : List K) : K[X] := (xs.map (fun a => X-C a)).prod

omit [DecidableEq K] in
theorem rootProduct_append (xs ys : List K) :
    rootProduct (xs++ys) = rootProduct xs * rootProduct ys := by
  simp [rootProduct,List.prod_append]

omit [DecidableEq K] in
theorem rootProduct_roots (xs : List K) : (rootProduct xs).roots = (xs : Multiset K) :=
  roots_multiset_prod_X_sub_C (xs : Multiset K)

theorem balancedRoots_product_below
    (proper : K[X] → K[X]) (degreePolynomial : K[X] → K[X]) (row : K[X] → K → K[X])
    {B : ℕ} {parent : K[X]} (H : ProperDivisorSpecBelow parent proper B)
    (R : RowFactsBelow parent degreePolynomial row B)
    (fuel : ℕ) (h : K[X]) (hparent : h ∣ parent) (D : SplitDomain h)
    (hB : h.natDegree ≤ B) (hf : h.natDegree ≤ fuel) :
    rootProduct (balancedRoots proper degreePolynomial row fuel h) = h := by
  induction fuel generalizing h with
  | zero =>
    have hz : h.natDegree = 0 := by omega
    simp [balancedRoots,rootProduct,D.monic.natDegree_eq_zero.mp hz]
  | succ fuel ih =>
    by_cases hz : h.natDegree = 0
    · simp [balancedRoots,rootProduct,D.monic.natDegree_eq_zero.mp hz]
    by_cases ho : h.natDegree = 1
    · simpa [balancedRoots,hz,ho,rootProduct,C_neg,sub_neg_eq_add] using
        (D.monic.eq_X_add_C ho).symm
    have hmany : 1 < h.natDegree := by omega
    by_cases hs : (degreeRep h (degreePolynomial h)).natDegree = 0
    · let a := oneRoot proper h.natDegree h
      let e := row h a
      let G₁ := regularLeft h e
      let G₂ := regularRight h e a
      have ha : h.IsRoot a := oneRoot_correct_below _ H _ _ hparent D (by omega) hB le_rfl
      obtain ⟨hodd,hdiag,hc⟩ := R.regular h hparent D hmany hB hs a ha
      have P := regular_packet D hodd ha hdiag hc
      have hlt₁ : G₁.natDegree < h.natDegree := by
        change (regularLeft h e).natDegree < _
        rw [P.leftHalf]
        omega
      have hlt₂ : G₂.natDegree < h.natDegree := by
        change (regularRight h e a).natDegree < _
        rw [P.rightHalf]
        omega
      have hd₁ : G₁ ∣ h := cut_dvd _ _
      have hd₂ : G₂ ∣ h := ⟨(X-C a)*G₁,by rw [mul_comm,P.product]⟩
      have p1 := ih G₁ (hd₁.trans hparent) P.leftDomain (hlt₁.le.trans hB) (by omega)
      have p2 := ih G₂ (hd₂.trans hparent) P.rightDomain (hlt₂.le.trans hB) (by omega)
      rw [balancedRoots,ite_eq_right hz,ite_eq_right ho,ite_eq_left hs]
      change (X-C a)*rootProduct
        (balancedRoots proper degreePolynomial row fuel G₁ ++
          balancedRoots proper degreePolynomial row fuel G₂) = _
      rw [rootProduct_append,p1,p2,← mul_assoc]
      exact P.product
    · let G₁ := cut h (thresholdPolynomial h (degreePolynomial h))
      let G₂ := h /ₘ G₁
      have P := threshold_proper D (R.mixed h hparent D hmany hB (Nat.pos_of_ne_zero hs))
      have D₁ := cut_domain D (thresholdPolynomial h (degreePolynomial h))
      have hd₂ : G₂ ∣ h := ⟨G₁,by rw [mul_comm,P.factorization]⟩
      have D₂ := D.of_dvd P.rightMonic hd₂
      have hlt₁ : G₁.natDegree < h.natDegree := P.leftStrict
      have hlt₂ : G₂.natDegree < h.natDegree := P.rightStrict
      have hd₁ : G₁ ∣ h := cut_dvd _ _
      have p1 := ih G₁ (hd₁.trans hparent) D₁ (hlt₁.le.trans hB) (by omega)
      have p2 := ih G₂ (hd₂.trans hparent) D₂ (hlt₂.le.trans hB) (by omega)
      rw [balancedRoots,ite_eq_right hz,ite_eq_right ho,ite_eq_right hs]
      change rootProduct
        (balancedRoots proper degreePolynomial row fuel G₁ ++
          balancedRoots proper degreePolynomial row fuel G₂) = _
      rw [rootProduct_append,p1,p2]
      exact P.factorization

theorem balancedRoots_product
    (proper : K[X] → K[X]) (degreePolynomial : K[X] → K[X]) (row : K[X] → K → K[X])
    {B : ℕ} (H : ProperDivisorSpec proper B) (R : RowFacts degreePolynomial row B)
    (fuel : ℕ) (h : K[X]) (D : SplitDomain h)
    (hB : h.natDegree ≤ B) (hf : h.natDegree ≤ fuel) :
    rootProduct (balancedRoots proper degreePolynomial row fuel h) = h :=
  balancedRoots_product_below proper degreePolynomial row (H.below h) (R.below h)
    fuel h dvd_rfl D hB hf

/-- The output is the actual multiset, and squarefreeness implies there are
no duplicates. No geometric premise can substitute one arbitrary root. -/
theorem balancedRoots_exact_below
    (proper : K[X] → K[X]) (degreePolynomial : K[X] → K[X]) (row : K[X] → K → K[X])
    {B : ℕ} {parent : K[X]} (H : ProperDivisorSpecBelow parent proper B)
    (R : RowFactsBelow parent degreePolynomial row B)
    (h : K[X]) (hparent : h ∣ parent) (D : SplitDomain h) (hB : h.natDegree ≤ B) :
    let xs := balancedRoots proper degreePolynomial row h.natDegree h
    rootProduct xs = h ∧ (xs : Multiset K) = h.roots ∧
      xs.Nodup ∧ (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree := by
  let xs := balancedRoots proper degreePolynomial row h.natDegree h
  have hp : rootProduct xs = h := balancedRoots_product_below _ _ _ H R _ h hparent D hB le_rfl
  have he : (xs : Multiset K) = h.roots := (rootProduct_roots xs).symm.trans (congrArg roots hp)
  refine ⟨hp,he,Multiset.coe_nodup.mp (he ▸ Polynomial.nodup_roots D.separable),?_,?_⟩
  · intro a
    change a ∈ (xs : Multiset K) ↔ _
    rw [he,mem_roots D.monic.ne_zero]
  · exact (congrArg Multiset.card he).trans D.splits.natDegree_eq_card_roots.symm

theorem balancedRoots_exact
    (proper : K[X] → K[X]) (degreePolynomial : K[X] → K[X]) (row : K[X] → K → K[X])
    {B : ℕ} (H : ProperDivisorSpec proper B) (R : RowFacts degreePolynomial row B)
    (h : K[X]) (D : SplitDomain h) (hB : h.natDegree ≤ B) :
    let xs := balancedRoots proper degreePolynomial row h.natDegree h
    rootProduct xs = h ∧ (xs : Multiset K) = h.roots ∧
      xs.Nodup ∧ (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree :=
  balancedRoots_exact_below proper degreePolynomial row (H.below h) (R.below h)
    h dvd_rfl D hB

section PrimeField
variable {p : ℕ} [Fact p.Prime] {Context : Type*}


/-- Local arithmetic interface to one common authentic tournament.
It does not assume threshold success or a balanced gcd. -/
structure NativeTournament {p : ℕ} [Fact p.Prime] (h c : (ZMod p)[X])
    (row : ZMod p → (ZMod p)[X]) : Prop where
  diagonal : ∀ a, h.IsRoot a → (row a).eval a = 0
  opposite : ∀ a, h.IsRoot a → ∀ b, h.IsRoot b → a ≠ b →
    ((row b).eval a = 1 ↔ (row a).eval b ≠ 1)
  rowDegree : ∀ a, h.IsRoot a →
    (degreeRep h c).eval a =
      ((h.roots.toFinset.filter (fun b => (row a).eval b = 1)).card : ZMod p)

theorem tournament_degree_sum {p : ℕ} [Fact p.Prime] (h c : (ZMod p)[X])
    (row : ZMod p → (ZMod p)[X]) (D : SplitDomain h) (T : NativeTournament h c row) :
    let S := h.roots.toFinset
    let d := fun a => (S.filter (fun b => (row a).eval b = 1)).card
    2*(∑ a ∈ S, d a) = S.card*(S.card-1) := by
  let S := h.roots.toFinset
  let d := fun a => (S.filter (fun b => (row a).eval b = 1)).card
  let E := fun a b => if (row a).eval b = 1 then (1:ℕ) else 0
  have hd (a : ZMod p) : d a = ∑ b ∈ S, E a b := by
    unfold d E
    rw [← Finset.sum_filter]
    simp
  have hroot {a : ZMod p} (ha : a ∈ S) : h.IsRoot a :=
    (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  have he (a) (ha : a ∈ S) (b) (hb : b ∈ S) :
      E a b + E b a = if a = b then 0 else 1 := by
    by_cases hab : a=b
    · subst b
      simp [E,T.diagonal a (hroot ha)]
    · by_cases hv : (row a).eval b = 1
      · have hv' : (row b).eval a ≠ 1 := fun hh =>
          (T.opposite a (hroot ha) b (hroot hb) hab).mp hh hv
        simp [E,hab,hv,hv']
      · have hv' := (T.opposite a (hroot ha) b (hroot hb) hab).mpr hv
        simp [E,hab,hv,hv']
  have inner (a : ZMod p) (ha : a ∈ S) :
      (∑ b ∈ S, (E a b + E b a)) = S.card-1 := by
    calc
      _ = ∑ b ∈ S, if a = b then 0 else 1 := Finset.sum_congr rfl (he a ha)
      _ = ∑ b ∈ S, if a ≠ b then 1 else 0 := Finset.sum_congr rfl
        (fun b _ => by by_cases H : a=b <;> simp [H])
      _ = ∑ b ∈ S.erase a, (1:ℕ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp [ne_comm,and_comm]
      _ = _ := by simp [Finset.card_erase_of_mem ha]
  change 2*(∑ a ∈ S, d a) = _
  calc
    _ = (∑ a ∈ S, ∑ b ∈ S, E a b) + (∑ a ∈ S, ∑ b ∈ S, E b a) := by
      simp_rw [hd]
      rw [Finset.sum_comm (f := fun a b => E b a),two_mul]
    _ = ∑ a ∈ S, ∑ b ∈ S, (E a b + E b a) := by simp only [Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_congr rfl inner]; simp [S]


theorem SplitDomain.root_card {h : K[X]} (D : SplitDomain h) :
    h.roots.toFinset.card = h.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots D.separable),
    D.splits.natDegree_eq_card_roots]

theorem tournament_regular {p : ℕ} [Fact p.Prime] (h c : (ZMod p)[X])
    (row : ZMod p → (ZMod p)[X]) (D : SplitDomain h) (T : NativeTournament h c row)
    (hp : h.natDegree < p) (hpos : 0 < h.natDegree)
    (hscalar : (degreeRep h c).natDegree = 0)
    (a : ZMod p) (ha : h.IsRoot a) :
    Odd h.natDegree ∧ (row a).eval a = 0 ∧
      (h.roots.toFinset.filter (fun r => (row a).eval r = 1)).card = (h.natDegree-1)/2 := by
  let S := h.roots.toFinset
  let d := fun a => (S.filter (fun b => (row a).eval b = 1)).card
  have haS : a ∈ S := Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ha)
  have bd (b : ZMod p) : d b < p := (Finset.card_filter_le _ _).trans_lt
    (D.root_card.symm ▸ hp)
  have hd (b : ZMod p) (hb : b ∈ S) : d b = d a := by
    have H := T.rowDegree b ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp hb))
    have F := T.rowDegree a ha
    rw [eq_C_of_natDegree_eq_zero hscalar,eval_C] at H F
    have W := congrArg ZMod.val (H.symm.trans F)
    change ((d b : ZMod p)).val = ((d a : ZMod p)).val at W
    simpa only [ZMod.val_natCast_of_lt (bd b),ZMod.val_natCast_of_lt (bd a)] using W
  have hsum : (∑ b ∈ S, d b) = S.card*d a := by rw [Finset.sum_congr rfl hd]; simp
  have E : 2*(∑ b ∈ S, d b) = S.card*(S.card-1) := tournament_degree_sum h c row D T
  rw [hsum] at E
  have E' : S.card*(2*d a) = S.card*(S.card-1) := by simpa [Nat.mul_left_comm] using E
  have hk := Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨a,haS⟩) E'
  have hg : S.card = h.natDegree := D.root_card
  have htarget : d a = (h.natDegree-1)/2 := by omega
  exact ⟨⟨d a,by omega⟩,T.diagonal a ha,htarget⟩


theorem integer_degree_mix {α : Type*} (S : Finset α) (d : α → ℕ)
    (hpos : 0 < S.card) (H : 2*(∑ a ∈ S, d a) = S.card*(S.card-1))
    (hne : ∃ a ∈ S, ∃ b ∈ S, d a ≠ d b) :
    (∃ x ∈ S, d x ≤ (S.card-1)/2) ∧ (∃ y ∈ S, (S.card-1)/2 < d y) := by
  let n := S.card
  let a := (n-1)/2
  have E : 2*(∑ x ∈ S, d x) = n*(n-1) := H
  constructor
  · by_contra! hno
    have Hb : n*(a+1) ≤ ∑ x ∈ S, d x := by
      simpa [n] using (Finset.sum_le_sum (s := S) (f := fun _ => a+1)
        (g := d) (fun x hx => hno x hx))
    have L : n*(2*(a+1)) ≤ n*(n-1) := by
      calc
        _ = 2*(n*(a+1)) := by ring
        _ ≤ 2*(∑ x ∈ S, d x) := Nat.mul_le_mul_left 2 Hb
        _ = _ := E
    have W := Nat.le_of_mul_le_mul_left L (show 0<n from hpos)
    change 2*((n-1)/2+1) ≤ n-1 at W
    omega
  · by_contra! hno
    have Hb : (∑ x ∈ S, d x) ≤ n*a := by
      simpa [n] using (Finset.sum_le_sum (s := S) (g := fun _ => a)
        (f := d) hno)
    have L : n*(n-1) ≤ n*(2*a) := by
      calc
        _ = 2*(∑ x ∈ S,d x) := E.symm
        _ ≤ 2*(n*a) := Nat.mul_le_mul_left 2 Hb
        _ = _ := by ring
    have W := Nat.le_of_mul_le_mul_left L (show 0<n from hpos)
    have eq : n-1 = 2*a := by
      change n-1 ≤ 2*((n-1)/2) at W
      change n-1 = 2*((n-1)/2)
      omega
    obtain ⟨x,hx,y,hy,hxy⟩ := hne
    have diff : ∃ z ∈ S, d z < a := by
      by_cases hx' : d x < a
      · exact ⟨x,hx,hx'⟩
      · have hy' := hno y hy
        have hx'' := hno x hx
        exact ⟨y,hy,by omega⟩
    have Slt : (∑ z ∈ S, d z) < n*a := by
      simpa [n] using (Finset.sum_lt_sum (s := S) (f := d) (g := fun _ => a) hno diff)
    have L' : n*(n-1) < n*(2*a) := by
      calc
        _ = 2*(∑ z ∈ S,d z) := E.symm
        _ < 2*(n*a) := Nat.mul_lt_mul_of_pos_left Slt (by decide)
        _ = _ := by ring
    exact (Nat.lt_irrefl _) (by simpa only [eq] using L')

theorem threshold_root_iff {p : ℕ} [Fact p.Prime] {h c : (ZMod p)[X]}
    {a : ZMod p} (ha : h.IsRoot a) (n : ℕ) (hn : n < p) (hcap : h.natDegree < p)
    (hval : (degreeRep h c).eval a = (n : ZMod p)) :
    (thresholdPolynomial h c).IsRoot a ↔ n ≤ (h.natDegree-1)/2 := by
  unfold thresholdPolynomial
  rw [IsRoot.def,modByMonic_eq_sub_mul_div,eval_sub,eval_mul,ha,zero_mul,sub_zero,
    eval_comp,eval_prod,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range,eval_sub,eval_X,eval_C,hval,sub_eq_zero]
  constructor
  · rintro ⟨j,hj,hje⟩
    have hjp : j < p := by omega
    have E := congrArg ZMod.val hje
    rw [ZMod.val_natCast_of_lt hn,ZMod.val_natCast_of_lt hjp] at E
    omega
  · intro hn'
    exact ⟨n,by omega,rfl⟩

theorem tournament_mixed {p : ℕ} [Fact p.Prime] (h c : (ZMod p)[X])
    (row : ZMod p → (ZMod p)[X]) (D : SplitDomain h) (T : NativeTournament h c row)
    (hp : h.natDegree < p) (hpos : 0 < h.natDegree)
    (hns : 0 < (degreeRep h c).natDegree) :
    ∃ a b, h.IsRoot a ∧ h.IsRoot b ∧ (thresholdPolynomial h c).IsRoot a ∧
      ¬(thresholdPolynomial h c).IsRoot b := by
  let S := h.roots.toFinset
  let d := fun a => (S.filter (fun b => (row a).eval b = 1)).card
  have hc : S.card = h.natDegree := D.root_card
  have hS : 0 < S.card := hc.symm ▸ hpos
  have hs {x : ZMod p} (hx : x ∈ S) : h.IsRoot x :=
    (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  have bd (b : ZMod p) : d b < p := (Finset.card_filter_le _ _).trans_lt (hc.symm ▸ hp)
  have hdiff : ∃ a ∈ S, ∃ b ∈ S, d a ≠ d b := by
    by_contra! hno
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hS
    have E : degreeRep h c = C (d a : ZMod p) := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
      · intro x hx
        rw [T.rowDegree x (hs hx), eval_C]
        change (d x : ZMod p) = (d a : ZMod p)
        rw [hno x hx a ha]
      · rw [natDegree_C,Nat.max_zero,hc]
        apply natDegree_modByMonic_lt _ D.monic
        intro he
        simp [he] at hpos
    simp [E] at hns
  have H := tournament_degree_sum h c row D T
  obtain ⟨⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩ := integer_degree_mix S d hS H hdiff
  rw [hc] at hl hr
  exact ⟨a,b,hs ha,hs hb,
    (threshold_root_iff (hs ha) _ (bd a) hp (T.rowDegree a (hs ha))).mpr hl,
    fun hh => (not_le_of_gt hr)
      ((threshold_root_iff (hs hb) _ (bd b) hp (T.rowDegree b (hs hb))).mp hh)⟩

/-- Readiness means access to the actual proper-divisor routine and native
row-polynomial arithmetic at all reached degrees. No complete root list is
a field of this structure. The bound is the initial root problem's degree. -/
structure GeometricInputs (p : ℕ) [Fact p.Prime] (Context : Type*) where
  ready : Context → ℕ → Prop
  proper : Context → (ZMod p)[X] → (ZMod p)[X]
  degreePolynomial : Context → (ZMod p)[X] → (ZMod p)[X]
  row : Context → (ZMod p)[X] → ZMod p → (ZMod p)[X]
  proper_exact : ∀ c B, ready c B → Odd p → B < p → ProperDivisorSpec (proper c) B
  tournament : ∀ c B, ready c B → Odd p → B < p → ∀ h,
    SplitDomain h → 1 < h.natDegree → h.natDegree ≤ B →
    NativeTournament h (degreePolynomial c h) (row c h)

theorem GeometricInputs.row_facts (G : GeometricInputs p Context) (c : Context) {B : ℕ}
    (hr : G.ready c B) (ho : Odd p) (hp : B < p) :
    RowFacts (G.degreePolynomial c) (G.row c) B := by
  constructor
  · intro h D hmany hb hns
    exact tournament_mixed h _ _ D (G.tournament c B hr ho hp h D hmany hb)
      (hb.trans_lt hp) (by omega) hns
  · intro h D hmany hb hsc a ha
    exact tournament_regular h _ _ D (G.tournament c B hr ho hp h D hmany hb)
      (hb.trans_lt hp) (by omega) hsc a ha

/-- Synthesize precisely the complete native callback consumed by P11/P17.
No whole split-root factoring endpoint has been assumed. -/
noncomputable def balancedPort (G : GeometricInputs p Context) : BalancedSplitPort p Context where
  ready := G.ready
  run c F := some (balancedRoots (G.proper c) (G.degreePolynomial c) (G.row c) F.natDegree F)
  on_reached c F hr ho _ hp hm he hs := by
    let xs := balancedRoots (G.proper c) (G.degreePolynomial c) (G.row c) F.natDegree F
    have H := balancedRoots_exact _ _ _ (G.proper_exact c _ hr ho hp)
      (G.row_facts c hr ho hp) F ⟨hm,he,hs⟩ le_rfl
    exact ⟨xs,rfl,H.2.2.1,H.2.2.2.1⟩

theorem balancedPort_exact_product (G : GeometricInputs p Context) (c : Context)
    (F : (ZMod p)[X]) (D : SplitDomain F) (hr : G.ready c F.natDegree)
    (ho : Odd p) (hp : F.natDegree < p) :
    ∃ xs, (balancedPort G).run c F = some xs ∧ rootProduct xs = F ∧
      (xs : Multiset (ZMod p)) = F.roots ∧ xs.Nodup ∧ ∀ a, a ∈ xs ↔ F.IsRoot a := by
  let xs := balancedRoots (G.proper c) (G.degreePolynomial c) (G.row c) F.natDegree F
  have H := balancedRoots_exact _ _ _ (G.proper_exact c _ hr ho hp)
    (G.row_facts c hr ho hp) F D le_rfl
  exact ⟨xs,rfl,H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩

end PrimeField

section RegularControl
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private noncomputable def H : F[X] := rootProduct ([0,1,2] : List F)
private noncomputable def E : F[X] := C 2*X-X^2

private theorem Hdomain : SplitDomain H := by
  have hm : H.Monic := by
    change ((X-C (0:F))*((X-C 1)*((X-C 2)*1))).Monic
    exact (monic_X_sub_C _).mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).mul monic_one))
  have hs : H.Splits := by
    change ((X-C (0:F))*((X-C 1)*((X-C 2)*1))).Splits
    exact (Splits.X_sub_C _).mul ((Splits.X_sub_C _).mul ((Splits.X_sub_C _).mul Splits.one))
  refine ⟨hm,hs,?_⟩
  apply (nodup_roots_iff_of_splits hm.ne_zero hs).mp
  rw [H, rootProduct_roots]
  exact Multiset.coe_nodup.mpr (by decide)

private theorem Hlength : H.natDegree = 3 := by
  rw [Hdomain.splits.natDegree_eq_card_roots,H,rootProduct_roots]
  rfl

private theorem Eeval (x : F) : E.eval x = 2*x-x^2 := by simp [E]

-- Real regular row at diagonal 0: among the actual three roots, only 1
-- has edge value 1. This gives both degree-one children and exact product.
example : RegularPacket H (regularLeft H E) (regularRight H E 0) 0 ∧
    (regularLeft H E).natDegree = 1 ∧ (regularRight H E 0).natDegree = 1 := by
  have ha : H.IsRoot 0 := (mem_roots Hdomain.monic.ne_zero).mp (by
    rw [H,rootProduct_roots]
    exact Multiset.mem_coe.mpr (by decide))
  have kind : (H.roots.toFinset.filter (fun x => E.eval x = 1)).card =
      (H.natDegree-1)/2 := by
    rw [Hlength,H,rootProduct_roots]
    simp only [Eeval]
    decide +kernel
  have P := regular_packet Hdomain (by rw [Hlength]; exact ⟨1,rfl⟩) ha
    (by rw [Eeval]; decide) kind
  exact ⟨P,by rw [P.leftHalf,Hlength],by rw [P.rightHalf,Hlength]⟩

end RegularControl


end PrimeFieldFactorization.BalancedRootRecursion
