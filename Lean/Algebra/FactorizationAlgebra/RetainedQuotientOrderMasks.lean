module

public import FactorizationAlgebra.RetainedValuationPackets

/-! Determine the first nonzero weighted Hasse probe pointwise in the
literal original mark quotient. The controller does not enumerate
either the original marks or the working field. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [Fintype K] {q w : ℕ}

/-- On each original root, finite-field powering maps nonzero to 1
and zero to 0. This test is performed as a quotient operation.
The field size is numerical metadata (e.g. p^e), not an iteration
over a Fintype enumeration. -/
def quotientOrderZero (F : K[X]) (cardK : ℕ) (a : MarkAlgebra F) : MarkAlgebra F :=
  1 - a ^ (cardK - 1)

theorem quotientOrderZero_eval (F : K[X]) (cardK : ℕ) (hcard : cardK = Fintype.card K) (a : MarkAlgebra F)
    (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (quotientOrderZero F cardK a) =
      if markSpecialization F t ht a = 0 then 1 else 0 := by
  classical
  rw [quotientOrderZero,map_sub,map_one,map_pow,hcard]
  by_cases h : markSpecialization F t ht a = 0
  · rw [ite_eq_left h,h,zero_pow (by have := Fintype.one_lt_card (α := K); omega),sub_zero]
  · rw [ite_eq_right h,FiniteField.pow_card_sub_one_eq_one _ h,sub_self]

omit [Fintype K] in
theorem quotientOrderHasse_eval (F : K[X]) (row : DenseMaskRow K w)
    (k : ℕ) (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (AdjoinRoot.mk F (hasseDeriv k (denseCertificatePolynomial row))) =
      denseMarkedHasse row t k := by
  rw [mark_specialization_mk,denseMarkedHasse_exact,taylor_coeff]

variable [NeZero q]

/-- At each weight the row is literal Y-index n % q and every
represented column provides one Hasse probe at n / q. -/
def quotientOrderWeightZero (F : K[X]) (cardK : ℕ) (A : Fin q → Fin q → DenseMaskRow K w)
    (n : ℕ) : MarkAlgebra F :=
  ∏ j : Fin q, quotientOrderZero F cardK (AdjoinRoot.mk F
    (hasseDeriv (n/q) (denseCertificatePolynomial (A ⟨n % q,Nat.mod_lt _ (NeZero.pos q)⟩ j))))

omit [Fintype K] in
def quotientOrderHit (A : Fin q → Fin q → DenseMaskRow K w) (t : K) (n : ℕ) : Prop :=
  ∃ j : Fin q, denseMarkedHasse (A ⟨n % q,Nat.mod_lt _ (NeZero.pos q)⟩ j) t (n/q) ≠ 0

theorem quotientOrderWeightZero_eval (F : K[X]) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (A : Fin q → Fin q → DenseMaskRow K w)
    (t : K) (ht : F.IsRoot t) (n : ℕ) :
    markSpecialization F t ht (quotientOrderWeightZero F cardK A n) =
      if quotientOrderHit A t n then 0 else 1 := by
  classical
  unfold quotientOrderWeightZero
  rw [map_prod]
  simp_rw [quotientOrderZero_eval F cardK hcard,quotientOrderHasse_eval]
  by_cases H : quotientOrderHit A t n
  · rw [ite_eq_left H]
    obtain ⟨j,hj⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  · rw [ite_eq_right H]
    exact Finset.prod_eq_one (fun j _ => ite_eq_left (by by_contra hn; exact H ⟨j,hn⟩))

omit [Fintype K] [NeZero q] in
/-- The state holds the indicator that no weight has yet hit and
the attained first-weight residue buckets. A later hit cannot
overwrite a previously recorded bucket. -/
def quotientOrderFold (F : K[X]) (zero : ℕ → MarkAlgebra F) :
    ℕ → MarkAlgebra F × (Fin q → MarkAlgebra F)
  | 0 => (1,fun _ => 0)
  | n+1 =>
      let S := quotientOrderFold F zero n
      let fresh := S.1 * (1-zero n)
      (S.1 * zero n,fun j => S.2 j + if n%q = j.val then fresh else 0)

omit [Fintype K] [NeZero q] in
private theorem quotientOrderFold_eval (F : K[X]) (zero : ℕ → MarkAlgebra F)
    (t : K) (ht : F.IsRoot t) (hit : ℕ → Prop)
    (hz : ∀ n, markSpecialization F t ht (zero n) = if hit n then 0 else 1)
    (n : ℕ) :
    markSpecialization F t ht (quotientOrderFold (q := q) F zero n).1 =
      (if ∃ m < n, hit m then 0 else 1) ∧
    ∀ j : Fin q, markSpecialization F t ht ((quotientOrderFold F zero n).2 j) =
      if ∃ m < n, hit m ∧ (∀ r < m, ¬hit r) ∧ m%q = j.val then 1 else 0 := by
  classical
  induction n with
  | zero => simp [quotientOrderFold]
  | succ n ih =>
    simp only [quotientOrderFold,map_mul,map_add,map_sub,map_one,apply_ite,map_zero,ih.1,ih.2,hz]
    by_cases H : ∃ m < n, hit m
    · obtain ⟨m,hm,hh⟩ := H
      have H' : ∃ m < n+1, hit m := ⟨m,by omega,hh⟩
      have hprev : ∃ m < n, hit m := ⟨m,hm,hh⟩
      simp only [ite_eq_left hprev,ite_eq_left H',zero_mul]
      refine ⟨by simp,fun j => ?_⟩
      have he :
          (∃ i < n, hit i ∧ (∀ r < i, ¬hit r) ∧ i%q = j.val) ↔
          (∃ i < n+1, hit i ∧ (∀ r < i, ¬hit r) ∧ i%q = j.val) := by
        constructor
        · rintro ⟨i,hi,h⟩
          exact ⟨i,by omega,h⟩
        · rintro ⟨i,hi,hh',hmin,hj⟩
          have his : i < n := by by_contra! h; exact hmin m (by omega) hh
          exact ⟨i,his,hh',hmin,hj⟩
      simp only [he,ite_self,add_zero]
      split <;> simp_all only [ite_eq_left]
    · have hnone (j : Fin q) : ¬∃ m < n, hit m ∧ (∀ r < m, ¬hit r) ∧ m%q = j.val :=
        fun ⟨m,hm,h,_,_⟩ => H ⟨m,hm,h⟩
      simp only [ite_eq_right H,ite_eq_right (hnone _),one_mul,zero_add]
      by_cases hn : hit n
      · have H' : ∃ m < n+1, hit m := ⟨n,by omega,hn⟩
        simp only [ite_eq_left hn,ite_eq_left H',sub_zero]
        refine ⟨by simp,fun j => ?_⟩
        have he : (∃ i < n+1, hit i ∧ (∀ r < i, ¬hit r) ∧ i%q = j.val) ↔
            n%q = j.val := by
          refine ⟨?_,fun hj => ⟨n,by omega,hn,fun m hm hh => H ⟨m,hm,hh⟩,hj⟩⟩
          rintro ⟨i,hi,hh,_,hj⟩
          have his : i = n := by
            by_contra h
            exact H ⟨i,by omega,hh⟩
          simpa only [his] using hj
        by_cases Hq : n%q = j.val
        · simp only [ite_eq_left (he.mpr Hq),ite_eq_left Hq]
        · simp only [ite_eq_right (Hq ∘ he.mp),ite_eq_right Hq]
      · have hn' : ¬∃ m < n+1, hit m := by
          rintro ⟨m,hm,hh⟩
          by_cases h : m < n
          · exact H ⟨m,h,hh⟩
          · have e : m = n := by omega
            exact hn (e ▸ hh)
        simp only [ite_eq_right hn,ite_eq_right hn',sub_self]
        refine ⟨by simp,fun j => ?_⟩
        have hh : ¬∃ m < n+1, hit m ∧ (∀ r < m, ¬hit r) ∧ m%q = j.val :=
          fun ⟨m,hm,h,_,_⟩ => hn' ⟨m,hm,h⟩
        rw [ite_eq_right hh,ite_self]

variable [DecidableEq K]

/-- Add the no-hit fallback to the order-zero bucket, exactly as
`denseMarkedOrder` does when the represented ideal has no hit. -/
def quotientOrderMask (F : K[X]) (cardK : ℕ) (A : Fin q → Fin q → DenseMaskRow K w)
    (j : Fin q) : MarkAlgebra F :=
  let S := quotientOrderFold F (quotientOrderWeightZero F cardK A) (q*w)
  S.2 j + if j.val = 0 then S.1 else 0

theorem quotientOrderMask_exact (F : K[X]) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (A : Fin q → Fin q → DenseMaskRow K w)
    (t : K) (ht : F.IsRoot t) (j : Fin q) :
    markSpecialization F t ht (quotientOrderMask F cardK A j) =
      if denseMarkedOrder A t % q = j.val then 1 else 0 := by
  classical
  let c := denseMarkedWeightCandidates A t
  have hc (n : ℕ) : n ∈ c ↔ n < q*w ∧ quotientOrderHit A t n := by
    exact Finset.mem_filter.trans (and_congr_left' Finset.mem_range)
  have H := quotientOrderFold_eval (q := q) F (quotientOrderWeightZero F cardK A) t ht (quotientOrderHit A t)
    (quotientOrderWeightZero_eval F cardK hcard A t ht) (q*w)
  simp only [quotientOrderMask,map_add,apply_ite,map_zero,H.1,H.2]
  by_cases hn : c.Nonempty
  · let m := c.min' hn
    have hm := Finset.min'_mem c hn
    change m ∈ c at hm
    have hlo (n : ℕ) (hn : n ∈ c) : m ≤ n := Finset.min'_le c n hn
    have hu : denseMarkedOrder A t = m := by
      unfold denseMarkedOrder
      change (c.inf (fun n => (n : WithTop ℕ))).untopD 0 = m
      have hi : c.inf (fun n => (n : WithTop ℕ)) = (m : WithTop ℕ) :=
        le_antisymm (Finset.inf_le hm) (Finset.le_inf fun n hn => by exact_mod_cast hlo n hn)
      rw [hi]
      rfl
    have hfirst : ∀ r < m, ¬quotientOrderHit A t r := by
      intro r hr hh
      have L := hlo r ((hc r).mpr ⟨hr.trans ((hc m).mp hm).1,hh⟩)
      omega
    obtain ⟨hmn,hmh⟩ := (hc m).mp hm
    have H' : ∃ n < q*w, quotientOrderHit A t n := ⟨m,hmn,hmh⟩
    have he :
        (∃ i < q*w, quotientOrderHit A t i ∧
          (∀ r < i, ¬quotientOrderHit A t r) ∧ i%q = j.val) ↔ m%q = j.val := by
      refine ⟨?_,fun hj => ⟨m,hmn,hmh,hfirst,hj⟩⟩
      rintro ⟨i,hi,hih,hl,hj⟩
      have L := hlo i ((hc i).mpr ⟨hi,hih⟩)
      have e : i = m := by
        by_contra h
        exact hl m (by omega) hmh
      exact e ▸ hj
    rw [hu]
    simp [he,H']
  · have hno : ¬∃ m < q*w, quotientOrderHit A t m :=
      fun ⟨m,hm,hh⟩ => hn ⟨m,(hc m).mpr ⟨hm,hh⟩⟩
    have hfirst :
        ¬∃ m < q*w, quotientOrderHit A t m ∧
          (∀ r < m, ¬quotientOrderHit A t r) ∧ m%q = j.val :=
      fun ⟨m,hm,hh,_,_⟩ => hno ⟨m,hm,hh⟩
    have hu : denseMarkedOrder A t = 0 := by
      unfold denseMarkedOrder
      change (c.inf (fun n => (n : WithTop ℕ))).untopD 0 = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.inf_empty]
      rfl
    rw [ite_eq_right hno,ite_eq_right hfirst,hu,Nat.zero_mod,zero_add]
    by_cases hj : j.val = 0 <;> simp [hj,eq_comm]

end
end PrimeFieldFactorization.RiemannRoch
