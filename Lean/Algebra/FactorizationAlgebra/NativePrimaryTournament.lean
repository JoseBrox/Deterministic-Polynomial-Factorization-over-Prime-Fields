module
public import FactorizationAlgebra.BalancedRootRecursion
public import FactorizationAlgebra.PoolingCoeffTrace
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament

open Polynomial BalancedRootRecursion
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

abbrev F (p : ℕ) := ZMod p
abbrev Bi (p : ℕ) := (F p)[X][X]

/-- First assign T, leaving an ordinary polynomial in U, then evaluate U. -/
noncomputable def atT (P : Bi p) (x : F p) : (F p)[X] :=
  P.map (Polynomial.evalRingHom x)

noncomputable def atPair (P : Bi p) (x y : F p) : F p :=
  (atT P x).eval y

noncomputable def delta (p : ℕ) : Bi p :=
  C (X : (F p)[X]) - X

noncomputable def unitMask (p : ℕ) : Bi p := (delta p)^(p-1)

/-- The primary scalar is one fixed generator shared across every ordered
root pair and every descendant. k=s−1 is the highest bit's index. -/
structure PrimaryData (p : ℕ) [Fact p.Prime] where
  u : F p
  k : ℕ
  t : ℕ
  odd_t : Odd t
  order_u : orderOf u = 2*(2^k)
  ambient : p-1 = (2*(2^k))*t

def PrimaryData.half (S : PrimaryData p) : ℕ := 2^S.k

theorem PrimaryData.half_pos (S : PrimaryData p) : 0 < S.half := by
  unfold half
  positivity

theorem PrimaryData.half_pow (S : PrimaryData p) : S.u^S.half = -1 := by
  have E : S.u^(2*S.half) = 1 := by
    rw [show 2*S.half = orderOf S.u from S.order_u.symm,pow_orderOf_eq_one]
  have H : S.u^S.half*S.u^S.half = 1 := by
    rw [← pow_add, ← two_mul]
    exact E
  have hno : S.u^S.half ≠ 1 := by
    intro he
    have H₁ : S.half ∈ Set.Iio (orderOf S.u) := by
      change S.half < orderOf S.u
      rw [show orderOf S.u = 2*S.half from S.order_u]
      have := S.half_pos
      omega
    have H₀ : (0 : ℕ) ∈ Set.Iio (orderOf S.u) := by
      exact lt_trans S.half_pos H₁
    exact (Nat.ne_of_gt S.half_pos)
      (pow_injOn_Iio_orderOf H₁ H₀ (he.trans (pow_zero _).symm))
  have hs : (S.u^S.half-1)*(S.u^S.half+1) = 0 := by
    calc
      _ = S.u^S.half*S.u^S.half - 1 := by ring
      _ = _ := by rw [H,sub_self]
  rcases mul_eq_zero.mp hs with X | X
  · exact (hno (sub_eq_zero.mp X)).elim
  · exact (eq_neg_of_add_eq_zero_left X)

def flipIndex (H i : ℕ) := if i < H then i+H else i-H

theorem flipIndex_bounds {H i : ℕ} (hi : i < 2*H) :
    flipIndex H i < 2*H ∧ (flipIndex H i < H ↔ ¬ i < H) := by
  unfold flipIndex
  split <;> omega

theorem PrimaryData.flip_pow (S : PrimaryData p) {i : ℕ} :
    S.u^(flipIndex S.half i) = -(S.u^i) := by
  unfold flipIndex
  by_cases hi : i < S.half
  · rw [ite_eq_left hi,pow_add,S.half_pow,mul_neg_one]
  · rw [ite_eq_right hi]
    have H : S.u^(i-S.half)*S.u^S.half = S.u^i := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_not_gt hi)]
    rw [S.half_pow,mul_neg_one] at H
    exact (neg_eq_iff_eq_neg.mp H)

/-- The highest digit is supplied as a represented polynomial on the original
split quotient. Its authenticity statement is about the actual common scalar
exponent, not about any desired tournament orientation. -/
structure AuthenticDigit (S : PrimaryData p) (h : (F p)[X]) (D : Bi p) : Prop where
  diagonal : ∀ x, h.IsRoot x → atPair D x x = 0
  offDiagonal : ∀ x, h.IsRoot x → ∀ y, h.IsRoot y → x ≠ y →
    ∃ i < 2*S.half, S.u^i = (x-y)^S.t ∧ atPair D x y = if i < S.half then 0 else 1

noncomputable def edgeTensor (D : Bi p) : Bi p := unitMask p - D

theorem atPair_delta (x y : F p) : atPair (delta p) x y = x-y := by
  simp [atPair,atT,delta]

theorem atPair_mask (x y : F p) :
    atPair (unitMask p) x y = if x=y then 0 else 1 := by
  unfold unitMask
  rw [show atPair ((delta p)^(p-1)) x y = (atPair (delta p) x y)^(p-1) by
    simp [atPair,atT,Polynomial.map_pow], atPair_delta]
  by_cases E : x=y
  · subst y
    simp [Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt]
  · rw [ite_eq_right E]
    exact ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr E)

theorem atPair_edge (D : Bi p) (x y : F p) :
    atPair (edgeTensor D) x y = atPair (unitMask p) x y - atPair D x y := by
  simp [edgeTensor,atPair,atT]

theorem primary_edge_diagonal {S : PrimaryData p} {h : (F p)[X]} {D : Bi p}
    (H : AuthenticDigit S h D) {x : F p} (hx : h.IsRoot x) :
    atPair (edgeTensor D) x x = 0 := by
  rw [atPair_edge,atPair_mask,H.diagonal x hx]
  simp

/-- Derive the binary and opposite-edge laws from actual principal exponents
and the odd cofactor; no tournament orientation hypothesis is used. -/
theorem primary_edge_opposite {S : PrimaryData p} {h : (F p)[X]} {D : Bi p}
    (H : AuthenticDigit S h D) {x y : F p} (hx : h.IsRoot x) (hy : h.IsRoot y) (hne : x ≠ y) :
    (atPair (edgeTensor D) x y = 0 ∨ atPair (edgeTensor D) x y = 1) ∧
    atPair (edgeTensor D) x y + atPair (edgeTensor D) y x = 1 := by
  obtain ⟨i,hi,hu,hd⟩ := H.offDiagonal x hx y hy hne
  obtain ⟨j,hj,hv,he⟩ := H.offDiagonal y hy x hx hne.symm
  have hor : (y-x)^S.t = -((x-y)^S.t) := by
    rw [show y-x = -(x-y) by ring, S.odd_t.neg_pow]
  have hjf : j = flipIndex S.half i := by
    apply pow_injOn_Iio_orderOf (x := S.u)
    · change j < orderOf S.u
      rw [show orderOf S.u = 2*S.half from S.order_u]
      exact hj
    · change flipIndex S.half i < orderOf S.u
      rw [show orderOf S.u = 2*S.half from S.order_u]
      exact (flipIndex_bounds hi).1
    · change S.u^j = S.u^(flipIndex S.half i)
      rw [hv,hor,S.flip_pow,hu]
  rw [hjf] at he
  rw [atPair_edge,atPair_edge D y x,atPair_mask,atPair_mask,ite_eq_right hne,ite_eq_right hne.symm,hd,he]
  have E := (flipIndex_bounds hi).2
  by_cases hi' : i < S.half
  · have H' : ¬ flipIndex S.half i < S.half := fun hb => E.mp hb hi'
    simp [hi',H']
  · have H' : flipIndex S.half i < S.half := E.mpr hi'
    simp [hi',H']

theorem root_of_divisor {g h : (F p)[X]} (hg : g ∣ h) {x : F p} (hx : g.IsRoot x) :
    h.IsRoot x := by
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hg)

theorem eval_remainder_at_root {g : (F p)[X]} (f : (F p)[X]) {x : F p} (hx : g.IsRoot x) :
    (f %ₘ g).eval x = f.eval x := by
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hx,zero_mul,sub_zero]

/-- Row uses the SAME represented primary digit table, then restricts the
specialized polynomial to the current child. No ordering of roots occurs. -/
noncomputable def rowPolynomial (D : Bi p) (g : (F p)[X]) (x : F p) : (F p)[X] :=
  atT (edgeTensor D) x %ₘ g

theorem row_eval {g : (F p)[X]} (D : Bi p) (x y : F p) (hy : g.IsRoot y) :
    (rowPolynomial D g x).eval y = atPair (edgeTensor D) x y :=
  eval_remainder_at_root _ hy

/-- Compute the U^j trace from the child's coefficients via the checked
native coefficient/derivative formula, not by providing its roots. -/
noncomputable def powerTrace (g : (F p)[X]) (j : ℕ) : F p :=
  ((((X : (F p)[X])^j)*g.derivative) %ₘ g).coeff (g.natDegree-1)

theorem powerTrace_spec {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (j : ℕ) :
    powerTrace g j = ∑ y ∈ g.roots.toFinset, y^j := by
  let R := g.roots.toFinset
  have he : g = poolingNodal R := by
    unfold poolingNodal
    rw [← Finset.prod_map_val]
    change g = (R.val.map fun a => X-C a).prod
    dsimp only [R]
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots G.separable)]
    exact G.splits.eq_prod_roots_of_monic G.monic
  have hR : R.Nonempty := Finset.card_pos.mp (G.root_card.symm ▸ hp)
  have E := pooling_coeff_trace_split R hR ((X : (F p)[X])^j)
  change powerTrace g j = ∑ y ∈ R, y^j
  simpa only [powerTrace,he,eval_pow,eval_X] using E

noncomputable def traceDegree (P : Bi p) (g : (F p)[X]) : (F p)[X] :=
  ∑ j ∈ P.support, C (powerTrace g j) * P.coeff j

noncomputable def degreePolynomial (D : Bi p) (g : (F p)[X]) : (F p)[X] :=
  traceDegree (edgeTensor D) g

theorem atPair_sum (P : Bi p) (x y : F p) :
    atPair P x y = ∑ j ∈ P.support, (P.coeff j).eval x * y^j := by
  simp only [atPair,atT,eval_map,eval₂_eq_sum,Polynomial.sum_def]
  rfl

theorem traceDegree_eval {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (P : Bi p) (x : F p) :
    (traceDegree P g).eval x = ∑ y ∈ g.roots.toFinset, atPair P x y := by
  simp only [traceDegree,eval_finsetSum,eval_mul,eval_C,powerTrace_spec G hp,atPair_sum]
  simp_rw [mul_comm (∑ y ∈ g.roots.toFinset, y ^ _) _,Finset.mul_sum]
  exact Finset.sum_comm

/-- Genuine producer for the existing NativeTournament endpoint on any
nonempty monic split square-free descendant. Input h's root set is never
recomputed or provided; the proof uses g∣h only to pull up labels. -/
theorem nativeTournament_of_digit {S : PrimaryData p} {h : (F p)[X]} {D : Bi p}
    (H : AuthenticDigit S h D) {g : (F p)[X]} (G : SplitDomain g)
    (hdiv : g ∣ h) (hp : 0 < g.natDegree) :
    NativeTournament g (degreePolynomial D g) (rowPolynomial D g) := by
  constructor
  · intro x hx
    rw [row_eval D x x hx]
    exact primary_edge_diagonal H (root_of_divisor hdiv hx)
  · intro x hx y hy hne
    rw [row_eval D y x hx,row_eval D x y hy]
    obtain ⟨hb,hs⟩ := primary_edge_opposite H (root_of_divisor hdiv hx)
      (root_of_divisor hdiv hy) hne
    rcases hb with E | E
    · rw [E,zero_add] at hs
      simp [E,hs]
    · rw [E] at hs
      have hz : atPair (edgeTensor D) y x = 0 := by
        linear_combination hs
      simp [E,hz]
  · intro x hx
    change ((degreePolynomial D g)%ₘ g).eval x = _
    rw [eval_remainder_at_root _ hx,degreePolynomial,traceDegree_eval G hp]
    have hR (y : F p) (hRmem : y ∈ g.roots.toFinset) : g.IsRoot y :=
      (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hRmem)
    have hbin (y : F p) (hy : y ∈ g.roots.toFinset) :
        atPair (edgeTensor D) x y = if (rowPolynomial D g x).eval y = 1 then 1 else 0 := by
      rw [row_eval D x y (hR y hy)]
      by_cases E : x=y
      · subst y
        rw [primary_edge_diagonal H (root_of_divisor hdiv hx)]
        simp
      · rcases (primary_edge_opposite H (root_of_divisor hdiv hx)
          (root_of_divisor hdiv (hR y hy)) E).1 with L | L <;> simp [L]
    rw [Finset.sum_congr rfl hbin,← Finset.sum_filter]
    simp

/-- The row's values on a descendant are literally the parent row's
restrictions, while the degree uses only that child's trace. -/
theorem row_restriction {h g : (F p)[X]} (D : Bi p) (hdiv : g ∣ h)
    (x y : F p) (hy : g.IsRoot y) :
    (rowPolynomial D g x).eval y = (rowPolynomial D h x).eval y := by
  rw [row_eval D x y hy,row_eval D x y (root_of_divisor hdiv hy)]

section F7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F7 := F 7

private def primary7 : PrimaryData 7 where
  u := -1
  k := 0
  t := 3
  odd_t := ⟨1,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

private noncomputable def digit7 : Bi 7 :=
  (C (C (4 : F7)))*((unitMask 7)-(delta 7)^3)

private theorem digit7_eval (x y : F7) :
    atPair digit7 x y = 4*((if x=y then 0 else 1)-(x-y)^3) := by
  let f := (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))
  change f ((C (C (4:F7)))*(unitMask 7-(delta 7)^3)) = _
  rw [map_mul,map_sub,map_pow]
  have h4 : f (C (C (4:F7))) = 4 := by simp [f]
  rw [h4]
  change 4*(atPair (unitMask 7) x y-(atPair (delta 7) x y)^3) = _
  rw [atPair_mask,atPair_delta]

private theorem authentic7 (h : F7[X]) : AuthenticDigit primary7 h digit7 := by
  constructor
  · intro x _
    rw [digit7_eval]
    simp
  · intro x _ y _ hne
    have H : ∀ a b : F7, a ≠ b → ∃ i : Fin 2,
        (-1:F7)^i.val = (a-b)^3 ∧ 4*(1-(a-b)^3) = if i.val < 1 then 0 else 1 := by decide
    obtain ⟨i,hi,hb⟩ := H x y hne
    refine ⟨i.val,i.isLt,hi,?_⟩
    rw [digit7_eval,ite_eq_right hne]
    exact hb

private noncomputable def parent7 : F7[X] := rootProduct ([0,1,3] : List F7)
private noncomputable def child7 : F7[X] := rootProduct ([0,1] : List F7)

private theorem parent7_domain : SplitDomain parent7 := by
  have hm : parent7.Monic := by
    change ((X-C (0:F7))*((X-C 1)*((X-C 3)*1))).Monic
    exact (monic_X_sub_C _).mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).mul monic_one))
  have hs : parent7.Splits := by
    change ((X-C (0:F7))*((X-C 1)*((X-C 3)*1))).Splits
    exact (Splits.X_sub_C _).mul ((Splits.X_sub_C _).mul ((Splits.X_sub_C _).mul Splits.one))
  refine ⟨hm,hs,(nodup_roots_iff_of_splits hm.ne_zero hs).mp ?_⟩
  rw [parent7,rootProduct_roots]
  exact Multiset.coe_nodup.mpr (by decide)

private theorem child7_dvd : child7 ∣ parent7 := by
  refine ⟨X-C 3,?_⟩
  simp [child7,parent7,rootProduct,mul_assoc]

private theorem child7_domain : SplitDomain child7 := by
  apply parent7_domain.of_dvd _ child7_dvd
  change ((X-C (0:F7))*((X-C 1)*1)).Monic
  exact (monic_X_sub_C _).mul ((monic_X_sub_C _).mul monic_one)

private theorem parent7_pos : 0 < parent7.natDegree := by
  rw [parent7_domain.splits.natDegree_eq_card_roots,parent7,rootProduct_roots]
  decide

private theorem child7_pos : 0 < child7.natDegree := by
  rw [child7_domain.splits.natDegree_eq_card_roots,child7,rootProduct_roots]
  decide

private theorem edge7_eval (x y : F7) :
    atPair (edgeTensor digit7) x y =
      (if x=y then 0 else 1) - 4*((if x=y then 0 else 1)-(x-y)^3) := by
  rw [atPair_edge,atPair_mask,digit7_eval]

-- Retain the same authenticated digit polynomial across both domains.
example : NativeTournament parent7 (degreePolynomial digit7 parent7) (rowPolynomial digit7 parent7)
    ∧ NativeTournament child7 (degreePolynomial digit7 child7) (rowPolynomial digit7 child7) :=
  ⟨nativeTournament_of_digit (authentic7 parent7) parent7_domain dvd_rfl parent7_pos,
    nativeTournament_of_digit (authentic7 parent7) child7_domain child7_dvd child7_pos⟩

-- The row at 0 loses its only out-neighbour 3 on the child [0,1].
-- A stale parent-degree polynomial would therefore be wrong.
example : (degreePolynomial digit7 parent7).eval 0 = 1 ∧
    (degreePolynomial digit7 child7).eval 0 = 0 := by
  constructor
  · rw [degreePolynomial, traceDegree_eval parent7_domain parent7_pos,parent7,rootProduct_roots]
    simp_rw [edge7_eval]
    decide +kernel
  · rw [degreePolynomial, traceDegree_eval child7_domain child7_pos,child7,rootProduct_roots]
    simp_rw [edge7_eval]
    decide +kernel

end F7


end PrimeFieldFactorization.NativePrimaryTournament
