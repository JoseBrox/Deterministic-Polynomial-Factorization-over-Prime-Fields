module
public import FactorizationAlgebra.SplitStraightLine
public import FactorizationAlgebra.ProperSplit
public import FactorizationAlgebra.GcdRecovery
public import FactorizationAlgebra.FrobeniusScalars
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

section
variable {K : Type*} [Field K] {b : ℕ}

noncomputable def berlekampMoment (v : Fin b → Fin b → K) (t : K) (i : Fin b) : K :=
  ∑ j : Fin b, t ^ j.val * v j i

/-- Coordinate rows of any spanning supplied family are distinct. There is
no hypothesis that its columns were native component idempotents. -/
theorem berlekamp_rows_separate_of_surjective (v : Fin b → Fin b → K)
    (hspan : Function.Surjective (fun c : Fin b → K => fun i : Fin b => ∑ j, c j * v j i)) :
    ∀ x y, x ≠ y → ∃ j, v j x ≠ v j y := by
  classical
  intro x y hxy
  by_contra! h
  obtain ⟨c,hc⟩ := hspan (fun i => if i = x then 1 else 0)
  have he : (∑ j, c j * v j x) = ∑ j, c j * v j y :=
    Finset.sum_congr rfl fun j _ => by rw [h j]
  have hx := congrFun hc x
  have hy := congrFun hc y
  dsimp only at hx hy
  rw [hx, hy] at he
  simp [Ne.symm hxy] at he

noncomputable def berlekampDifference (v : Fin b → Fin b → K) (xy : Fin b × Fin b) : K[X] :=
  ∑ j : Fin b, monomial j.val (v j xy.1 - v j xy.2)

theorem berlekamp_difference_eval (v : Fin b → Fin b → K) (xy : Fin b × Fin b) (t : K) :
    (berlekampDifference v xy).eval t = berlekampMoment v t xy.1 - berlekampMoment v t xy.2 := by
  unfold berlekampDifference berlekampMoment
  rw [eval_finsetSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_monomial, sub_mul]
  rw [mul_comm (v j xy.1), mul_comm (v j xy.2)]

theorem berlekamp_difference_coeff (v : Fin b → Fin b → K) (xy : Fin b × Fin b) (j : Fin b) :
    (berlekampDifference v xy).coeff j.val = v j xy.1 - v j xy.2 := by
  classical
  rw [berlekampDifference, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro j' _ hn
    simp [coeff_monomial, show j'.val ≠ j.val from fun he => hn (Fin.ext he)]
  · simp

theorem berlekamp_difference_degree (v : Fin b → Fin b → K) (xy : Fin b × Fin b) :
    (berlekampDifference v xy).natDegree ≤ b-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by omega)

/-- The actual public search interval has a separating candidate. Use
ordered bad pairs, a slightly larger count than the manuscript, still
strictly below b³ when b is positive. -/
theorem berlekamp_separating_parameter {p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (hp : b^3 < p) (v : Fin b → Fin b → ZMod p)
    (hrows : ∀ x y, x ≠ y → ∃ j, v j x ≠ v j y) :
    ∃ t : ℕ, t ≤ b^3 ∧ Function.Injective (berlekampMoment v (t : ZMod p)) := by
  classical
  let pairs : Finset (Fin b × Fin b) := Finset.univ.filter (fun xy => xy.1 ≠ xy.2)
  let bad (xy : Fin b × Fin b) := (berlekampDifference v xy).roots.toFinset
  let union := pairs.biUnion bad
  let grid : Finset (ZMod p) := (Finset.range (b^3+1)).image (fun t : ℕ => (t : ZMod p))
  have hg : grid.card = b^3+1 := by
    dsimp only [grid]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha d hd he
    have hab := (ZMod.natCast_eq_natCast_iff a d p).mp he
    exact hab.eq_of_lt_of_lt (by have := Finset.mem_range.mp ha; omega)
      (by have := Finset.mem_range.mp hd; omega)
  have hbCard (xy : Fin b × Fin b) : (bad xy).card ≤ b-1 := by
    refine (Multiset.toFinset_card_le _).trans ?_
    exact (card_roots' _).trans (berlekamp_difference_degree v xy)
  have hpc : pairs.card ≤ b*b := by
    simpa [pairs, Fintype.card_prod] using
      Finset.card_filter_le (Finset.univ : Finset (Fin b × Fin b)) (fun xy => xy.1 ≠ xy.2)
  have hu : union.card ≤ b*b*(b-1) := by
    have he := (Finset.card_biUnion_le : union.card ≤ ∑ xy ∈ pairs, (bad xy).card)
    refine he.trans ((Finset.sum_le_sum (fun xy _ => hbCard xy)).trans ?_)
    rw [Finset.sum_const_nat (fun _ _ => rfl)]
    exact Nat.mul_le_mul_right _ hpc
  have hmul : b*b*(b-1) ≤ b^3 := by
    exact (Nat.mul_le_mul_left (b*b) (by omega : b-1 ≤ b)).trans (by simp [pow_succ])
  obtain ⟨c,hcg,hcu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show union.card < grid.card by rw [hg]; omega)
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hcg
  refine ⟨t, by have := Finset.mem_range.mp ht; omega, ?_⟩
  intro x y hxy
  by_contra hn
  obtain ⟨j,hj⟩ := hrows x y hn
  have hnz : berlekampDifference v (x,y) ≠ 0 := by
    intro he
    have hh := berlekamp_difference_coeff v (x,y) j
    rw [he, coeff_zero] at hh
    exact hj (sub_eq_zero.mp hh.symm)
  exact hcu (Finset.mem_biUnion.mpr ⟨(x,y), by simp [pairs,hn],
    Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr (by
      rw [IsRoot.def, berlekamp_difference_eval, hxy, sub_self]))⟩)

/-- Exact acceptance criterion for diagonal multiplication in component
coordinates; the represented basis-change/charpoly algorithm is separate. -/
theorem berlekamp_charpoly_criterion (v : Fin b → K) :
    (Matrix.diagonal v).charpoly.Splits ∧
      ((Matrix.diagonal v).charpoly.Separable ↔ Function.Injective v) := by
  classical
  rw [Matrix.charpoly_diagonal]
  exact ⟨Splits.prod (fun _ _ => Splits.X_sub_C _), separable_prod_X_sub_C_iff⟩


/-- Only the characteristic polynomial of the represented multiplication on
the fixed algebra may be used. This law consumes a checked conjugacy, not
a procedure for producing a fixed-algebra basis. -/
theorem berlekamp_matrix_acceptance [DecidableEq K]
    (M : Matrix (Fin b) (Fin b) K) (P : (Matrix (Fin b) (Fin b) K)ˣ)
    (w : Fin b → K) (hM : M = (P : Matrix _ _ K) * Matrix.diagonal w * (P : Matrix _ _ K)⁻¹) :
    M.charpoly.Splits ∧
      (normalize (EuclideanDomain.gcd M.charpoly M.charpoly.derivative) = 1 ↔
        Function.Injective w) := by
  rw [hM, Matrix.charpoly_units_conj]
  refine ⟨(berlekamp_charpoly_criterion w).1, ?_⟩
  rw [normalize_eq_one, EuclideanDomain.gcd_isUnit_iff, ← separable_def]
  exact (berlekamp_charpoly_criterion w).2

/-- Explicit bounded enumeration (on the semantic Mathlib polynomial carrier)
given a routine computing the actual
represented multiplication matrix. It uses no proof-side coordinates. -/
noncomputable def berlekampFirstSplitParameter {p : ℕ} [Fact p.Prime]
    (b : ℕ) (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p)) : Option ℕ :=
  firstCertifiedTest
    (fun t => normalize (EuclideanDomain.gcd (M t).charpoly (M t).charpoly.derivative) = 1)
    (List.range (b^3+1))

theorem berlekampFirstSplitParameter_correct {p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (hp : b^3 < p) (v : Fin b → Fin b → ZMod p)
    (hspan : Function.Surjective (fun c : Fin b → ZMod p => fun i : Fin b => ∑ j, c j * v j i))
    (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p))
    (P : (Matrix (Fin b) (Fin b) (ZMod p))ˣ)
    (hM : ∀ t, t ≤ b^3 → M t =
      (P : Matrix _ _ (ZMod p)) * Matrix.diagonal (berlekampMoment v (t : ZMod p)) *
        (P : Matrix _ _ (ZMod p))⁻¹) :
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable ∧
        Function.Injective (berlekampMoment v (t : ZMod p)) := by
  let good := fun t => normalize (EuclideanDomain.gcd (M t).charpoly (M t).charpoly.derivative) = 1
  obtain ⟨u,hu,hinj⟩ := berlekamp_separating_parameter hb hp v
    (berlekamp_rows_separate_of_surjective v hspan)
  have he : ∃ t ∈ List.range (b^3+1), good t :=
    ⟨u, List.mem_range.mpr (by omega), (berlekamp_matrix_acceptance _ _ _ (hM u hu)).2.mpr hinj⟩
  obtain ⟨t,ht⟩ := firstCertifiedTest_complete good _ he
  obtain ⟨htm,htg⟩ := firstCertifiedTest_sound good _ ht
  have htbound : t ≤ b^3 := by have := List.mem_range.mp htm; omega
  have hs := berlekamp_matrix_acceptance _ _ _ (hM t htbound)
  exact ⟨t,ht,htbound,hs.1, (separable_def _).mpr
    (EuclideanDomain.gcd_isUnit_iff.mp (normalize_eq_one.mp htg)), hs.2.mp htg⟩


/-- Checked transition from a represented multiplication table. B is the
proof-side map from the chosen fixed-algebra basis to its component
coordinates; the multiplication table respects this map. The two inverse
identities replace a black-box conjugacy assertion. They need not be
computed by enumeration of the unknown components. -/
theorem berlekampFirstSplitParameter_of_table {p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (hp : b^3 < p) (v : Fin b → Fin b → ZMod p)
    (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p))
    (B Q : Matrix (Fin b) (Fin b) (ZMod p))
    (hB : ∀ i j, B i j = v j i)
    (hBQ : B * Q = 1) (hQB : Q * B = 1)
    (htable : ∀ t, t ≤ b^3 → B * M t = Matrix.diagonal (berlekampMoment v (t : ZMod p)) * B) :
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable ∧
        Function.Injective (berlekampMoment v (t : ZMod p)) := by
  let P : (Matrix (Fin b) (Fin b) (ZMod p))ˣ := ⟨Q,B,hQB,hBQ⟩
  have hspan : Function.Surjective (fun c : Fin b → ZMod p =>
      fun i : Fin b => ∑ j, c j * v j i) := by
    intro w
    refine ⟨Q.mulVec w, ?_⟩
    have hh := (Matrix.mulVec_mulVec w B Q).trans
      (by rw [hBQ, Matrix.one_mulVec])
    funext i
    have hi := congrFun hh i
    simpa [Matrix.mulVec_apply, Matrix.row, dotProduct, hB, mul_comm] using hi
  apply berlekampFirstSplitParameter_correct hb hp v hspan M P
  intro t ht
  change M t = Q * Matrix.diagonal (berlekampMoment v (t : ZMod p)) * Q⁻¹
  rw [Matrix.inv_eq_right_inv hQB]
  calc
    M t = Q * (B * M t) := by rw [← mul_assoc, hQB, one_mul]
    _ = _ := by rw [htable t ht, mul_assoc]

/-- A root label of the accepted split polynomial recovers exactly the old
component represented by that label, even if it is nonlinear over K.
The hidden factors occur in the correctness certificate only. -/
theorem berlekamp_recover_component [DecidableEq K]
    (h label : K[X]) (factors : Fin b → K[X]) (value : Fin b → K)
    (hp : h = ∏ j, factors j) (hm : ∀ j, (factors j).Monic)
    (hi : ∀ j, Irreducible (factors j))
    (hv : ∀ j, factors j ∣ label - C (value j))
    (hinj : Function.Injective value) (i : Fin b) :
    normalize (EuclideanDomain.gcd h (label - C (value i))) = factors i := by
  let a := label - C (value i)
  let d := normalize (EuclideanDomain.gcd h a)
  have hd0 : EuclideanDomain.gcd h a ≠ 0 := by
    intro hz
    have hh := (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    rw [hp] at hh
    exact (Finset.prod_ne_zero_iff.mpr (fun j _ => (hm j).ne_zero)) hh
  have hdm : d.Monic := monic_normalize hd0
  have hdr : d ∣ h := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hda : d ∣ a := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hid : factors i ∣ d := dvd_normalize_iff.mpr
    (EuclideanDomain.dvd_gcd (by rw [hp]; exact Finset.dvd_prod_of_mem _ (by simp)) (hv i))
  have hco : IsCoprime d (∏ j ∈ Finset.univ.erase i, factors j) := by
    apply IsCoprime.prod_right
    intro j hj
    apply IsCoprime.symm
    rw [(hi j).coprime_iff_not_dvd]
    intro hjd
    have he := (DeterministicPolynomialFactorization.dvd_sub_C_iff_of_value
      (hi j).not_isUnit (hv j)).mp (hjd.trans hda)
    exact (Finset.ne_of_mem_erase hj) (hinj he)
  have hprod := Finset.mul_prod_erase Finset.univ factors (Finset.mem_univ i)
  have hop : d ∣ factors i := hco.dvd_of_dvd_mul_right (hprod.trans hp.symm ▸ hdr)
  exact eq_of_monic_of_associated hdm (hm i) (associated_of_dvd_dvd hop hid)


/-- The selected split polynomial lives over the base field; its root values
are exactly the component coordinates. An arbitrary extension root of the
original input is not a valid input to this recovery interface. -/
theorem berlekamp_split_root_recovers_unique_component [DecidableEq K]
    (h label : K[X]) (factors : Fin b → K[X]) (w : Fin b → K)
    (M : Matrix (Fin b) (Fin b) K) (P : (Matrix (Fin b) (Fin b) K)ˣ)
    (hM : M = (P : Matrix _ _ K) * Matrix.diagonal w * (P : Matrix _ _ K)⁻¹)
    (hp : h = ∏ j, factors j) (hm : ∀ j, (factors j).Monic)
    (hi : ∀ j, Irreducible (factors j))
    (hval : ∀ j, AdjoinRoot.mk (factors j) label = AdjoinRoot.of (factors j) (w j))
    (hguard : normalize (EuclideanDomain.gcd M.charpoly M.charpoly.derivative) = 1)
    (α : K) :
    M.charpoly.IsRoot α ↔
      ∃! j, w j = α ∧ normalize (EuclideanDomain.gcd h (label - C α)) = factors j := by
  classical
  have hw := (berlekamp_matrix_acceptance M P w hM).2.mp hguard
  have hv : ∀ j, factors j ∣ label - C (w j) := by
    intro j
    apply AdjoinRoot.mk_eq_mk.mp
    simpa only [AdjoinRoot.mk_C] using hval j
  have he : M.charpoly = ∏ j, (X - C (w j)) := by
    rw [hM, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  have hr : M.charpoly.IsRoot α ↔ ∃ j, w j = α := by
    rw [IsRoot.def, he, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact exists_congr fun j => eq_comm
  constructor
  · intro hroot
    obtain ⟨j,hj⟩ := hr.mp hroot
    refine ⟨j, ⟨hj, ?_⟩, ?_⟩
    · rw [← hj]
      exact berlekamp_recover_component h label factors w hp hm hi hv hw j
    · intro k hk
      exact hw (hk.1.trans hj.symm)
  · rintro ⟨j,hj,_⟩
    exact hr.mpr ⟨j,hj.1⟩

end

section Control

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Both guard outcomes on the actual first two tests: the supplied basis
columns are 1 and an idempotent with coordinates 0,1. -/
example :
    berlekampFirstSplitParameter 2
      (fun t => Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ZMod 11) else 1 + (t : ZMod 11))) =
        some 1 := by
  let w (t : ℕ) (i : Fin 2) := if i = 0 then (1 : ZMod 11) else 1 + (t : ZMod 11)
  let M (t : ℕ) := Matrix.diagonal (w t)
  let good (t : ℕ) := normalize (EuclideanDomain.gcd (M t).charpoly (M t).charpoly.derivative) = 1
  have guard (t : ℕ) : good t ↔ Function.Injective (w t) :=
    (berlekamp_matrix_acceptance (M t) 1 (w t) (by simp [M])).2
  have h0 : ¬good 0 := by
    intro ht
    have hh := (guard 0).mp ht
    have h01 : (0 : Fin 2) = 1 := hh (by decide)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have h1 : good 1 := by
    apply (guard 1).mpr
    intro a b hab
    have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    obtain (rfl | rfl) := hcases a <;> obtain (rfl | rfl) := hcases b
    · rfl
    · exact False.elim ((by decide : w 1 0 ≠ w 1 1) hab)
    · exact False.elim ((by decide : w 1 1 ≠ w 1 0) hab)
    · rfl
  change firstCertifiedTest good (List.range 9) = some 1
  change firstCertifiedTest good [0,1,2,3,4,5,6,7,8] = some 1
  simp [firstCertifiedTest,h0,h1]

end Control

end PrimeFieldFactorization
