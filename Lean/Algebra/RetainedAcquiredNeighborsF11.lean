module

public import FactorizationAlgebra.RetainedAcquiredNeighbors
public import RetainedVaryingCellF11

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors

namespace PrimeFieldFactorization.AcquiredNeighborsF11

open VaryingCellF11

local instance acquiredPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "G₀" => VaryingCellF11.F

private theorem root_iff (t : k) : (G₀).IsRoot t ↔ t^5 = 1 := by
  unfold VaryingCellF11.F
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem domain : SplitDomain G₀ := by
  have H : ((X : k[X])^11-X).Splits := Polynomial.splits_X_pow_char_sub_X k 11
  have hn : (X^11 - X : k[X]) ≠ 0 :=
    ((monic_X_pow 11).sub_of_left (by simp : (X : k[X]).degree < (X^11 : k[X]).degree)).ne_zero
  have hs : (G₀).Splits := H.of_dvd hn ⟨X*(X^5+1),by unfold VaryingCellF11.F; ring⟩
  have hsep : (G₀).Separable := by
    simpa only [VaryingCellF11.F,C_1] using separable_X_pow_sub_C (n := 5) (1:k)
      (by decide) one_ne_zero
  exact ⟨F_monic,hs,hsep⟩

def primary : PrimaryData 11 where
  u := -1
  k := 0
  t := 5
  odd_t := ⟨2,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

noncomputable def digit : Bi 11 := binaryPrimaryDigit primary G₀

theorem authentic : AuthenticDigit primary G₀ digit :=
  binaryPrimaryDigit_authentic primary G₀ (by decide)

private theorem edge_iff (t u : k) (ht : (G₀).IsRoot t) (hu : (G₀).IsRoot u) :
    atPair (edgeTensor digit) t u = 1 ↔ u = 3*t ∨ u = 9*t := by
  have ht5 := (root_iff t).mp ht
  have hu5 := (root_iff u).mp hu
  by_cases htu : t=u
  · subst u
    rw [primary_edge_diagonal authentic ht]
    exact (by decide : ∀ t : k, t^5=1 →
      ((0:k)=1 ↔ t=3*t ∨ t=9*t)) t ht5
  · obtain ⟨i,hi,huD,hD⟩ := authentic.offDiagonal t ht u hu htu
    change i < 2 at hi
    rw [atPair_edge,atPair_mask,ite_eq_right htu,hD]
    change (1 - (if i < 1 then 0 else 1) : k) = 1 ↔ _
    change (-1 : k)^i = (t-u)^5 at huD
    exact (by decide : ∀ (t u : k) (i : Fin 2), t^5=1 → u^5=1 → t≠u →
      (-1:k)^i.val=(t-u)^5 → ((1 - (if i.val<1 then 0 else 1) : k)=1 ↔ u=3*t ∨ u=9*t))
      t u ⟨i,hi⟩ ht5 hu5 htu huD

theorem actual_neighbors (t : k) (ht : (G₀).IsRoot t) :
    neighbors digit G₀ t = {3*t,9*t} := by
  have h5 := (root_iff t).mp ht
  have hh := (by decide : ∀ t:k, t^5=1 → (3*t)^5=1 ∧ (9*t)^5=1) t h5
  ext u
  rw [neighbors,Finset.mem_filter,Multiset.mem_toFinset,mem_roots F_monic.ne_zero,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro ⟨hu,he⟩
    exact (edge_iff t u ht hu).mp he
  · intro hu
    have hu' : (G₀).IsRoot u := by
      rcases hu with hp | hp
      · rw [hp]; exact (root_iff _).mpr hh.1
      · rw [hp]; exact (root_iff _).mpr hh.2
    exact ⟨hu',(edge_iff t u ht hu').mpr hu⟩

private theorem moment_at (t : k) (ht : (G₀).IsRoot t) (j : ℕ) :
    (moment digit G₀ j).eval t = (3*t)^j + (9*t)^j := by
  have hne := (by decide : ∀ t:k, t^5=1 → 3*t≠9*t) t ((root_iff t).mp ht)
  rw [moment_eval authentic domain dvd_rfl (by rw [F_degree]; decide) t ht,
    actual_neighbors t ht,Finset.sum_pair hne]

private theorem reduce_eq (A B : k[X]) (hB : B.natDegree < (G₀).natDegree)
    (he : ∀ t:k, (G₀).IsRoot t → A.eval t=B.eval t) :
    A %ₘ G₀ = B := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (G₀).roots.toFinset
  · intro x hx
    have hr := (mem_roots F_monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    rw [eval_remainder_at_root _ hr,he x hr]
  · rw [domain.root_card,max_lt_iff]
    exact ⟨natDegree_modByMonic_lt _ F_monic (by
      intro e
      have hh := F_degree
      rw [e,natDegree_one] at hh
      omega),hB⟩

/-- All three actual trace words are found from the binary digit.
Only their verification evaluates at the five original marked values. -/
theorem actual_moments :
    moment digit G₀ 0 %ₘ G₀ = 2 ∧ moment digit G₀ 1 %ₘ G₀ = X ∧
      moment digit G₀ 2 %ₘ G₀ = C (2:k)*X^2 := by
  refine ⟨reduce_eq _ _ (by rw [F_degree]; simp) ?_,
    reduce_eq _ _ (by rw [F_degree]; simp) ?_,reduce_eq _ _ ?_ ?_⟩
  · intro t ht
    rw [moment_at t ht, pow_zero,pow_zero]
    simp
    decide
  · intro t ht
    rw [moment_at t ht, pow_one,pow_one,eval_X]
    exact (by decide : ∀ t:k, 3*t+9*t=t) t
  · rw [F_degree,natDegree_C_mul (by decide : (2:k) ≠ 0),natDegree_X_pow]
    decide
  · intro t ht
    rw [moment_at t ht,eval_mul,eval_C,eval_pow,eval_X]
    exact (by decide : ∀ t:k, (3*t)^2+(9*t)^2=2*t^2) t

theorem actual_regular :
    (degreeRep G₀ (degreePolynomial digit G₀)).natDegree = 0 := by
  unfold degreeRep degreePolynomial
  have he : traceDegree (edgeTensor digit) G₀ %ₘ G₀ = 2 := by
    simpa only [moment,pow_zero,mul_one] using actual_moments.1
  rw [he]
  simp

/-- The arithmetic formation of both lower representatives, as
returned by modByMonic, equals the independent genuine F11 cell. -/
theorem actual_lower_words :
    lower0 digit G₀ = C (5:k)*X^2 ∧ lower1 digit G₀ = -X := by
  have he₁ (t:k) (ht : (G₀).IsRoot t) : (moment digit G₀ 1).eval t=t := by
    have h := congrArg (eval t) actual_moments.2.1
    rwa [eval_remainder_at_root _ ht,eval_X] at h
  have he₂ (t:k) (ht : (G₀).IsRoot t) : (moment digit G₀ 2).eval t=2*t^2 := by
    have h := congrArg (eval t) actual_moments.2.2
    rwa [eval_remainder_at_root _ ht,eval_mul,eval_C,eval_pow,eval_X] at h
  constructor
  · apply reduce_eq
    · rw [F_degree,natDegree_C_mul (by decide : (5:k) ≠ 0),natDegree_X_pow]
      decide
    · intro t ht
      simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X,he₁ t ht,he₂ t ht]
      have h26 : (2:k)*6=1 := by decide
      have hinv : (2:k)⁻¹=6 := by
        calc
          _ = (2:k)⁻¹*((2:k)*6) := by rw [h26,mul_one]
          _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (by decide : (2:k)≠0),one_mul]
      rw [hinv]
      exact (by decide : ∀ t:k, 6*(t^2-2*t^2)=5*t^2) t

  · apply reduce_eq
    · rw [F_degree,natDegree_neg,natDegree_X]; decide
    · intro t ht
      rw [eval_neg,eval_neg,eval_X,he₁ t ht]

noncomputable def compactRows : Fin 2 → Fin 5 → k :=
  fun i j => acquiredRows digit G₀ i ⟨j.val, by rw [F_degree]; exact j.isLt⟩

theorem compactRows_exact : compactRows = parent := by
  funext i j
  fin_cases i
  · change (lower0 digit G₀).coeff j.val = row 2 5 j
    rw [actual_lower_words.1,coeff_C_mul,coeff_X_pow,row]
    split <;> simp
  · change (lower1 digit G₀).coeff j.val = row 1 (-1) j
    rw [actual_lower_words.2,coeff_neg,coeff_X,row]
    split <;> simp

/-- The new entry actually feeds coefficient words into the existing
bounded quotient arithmetic. The previous fixture only supplied them. -/
theorem acquired_runtime_square :
    (ops baseRuntime compactRows).eq ((ops baseRuntime compactRows).mul Uword Uword)
      (![row 2 (-5),row 1 1] : Fin 2 → Fin 5 → k) = true := by
  rw [compactRows_exact]
  exact actual_runtime_square

theorem actual_acquired_child_projection :
    (model baseModelF11 Nat.zero_lt_one child₃).read (projectWords baseRuntime child₃ Uword) =
      childMap (modulus baseModelF11 compactRows) C₃
        (by rw [compactRows_exact]; exact dvd_of_mul_right_eq _ actual_modulus_and_cuts.2.2.2.product)
        ((model baseModelF11 (by decide : 0 < 2) compactRows).read Uword) := by
  exact projectWords_exact baseModelF11 _ _ (by decide) compactRows Uword child₃ _

theorem actual_regular_fibre (t : k) (ht : (G₀).IsRoot t) :
    (acquiredCell digit G₀ domain.monic (by rw [F_degree]; decide)).map (markSpecialization G₀ t ht) =
      (X-C (3*t))*(X-C (9*t)) := by
  have hval := valency_two_of_scalar_degree authentic domain dvd_rfl F_degree
    (by rw [F_degree]; decide) actual_regular t ht
  have h := acquiredCell_specializes authentic domain dvd_rfl (by rw [F_degree]; decide)
    (by decide) t ht hval
  have hne := (by decide : ∀ t:k, t^5=1 → 3*t≠9*t) t ((root_iff t).mp ht)
  rwa [actual_neighbors t ht,Finset.prod_pair hne] at h

#check actual_moments
#check actual_regular
#check actual_lower_words
#check compactRows_exact
#check acquired_runtime_square
#check actual_acquired_child_projection
#check actual_regular_fibre

end PrimeFieldFactorization.AcquiredNeighborsF11
