module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Fewer equations than coordinates cannot isolate their common
origin over an algebraically closed extension. This is an existence
lemma, not a point-finding algorithm. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.OriginCommonZero

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

noncomputable section

/-- The first j coordinate variables in the original order. -/
def coordinatePrefix (k : Type*) [Field k] (n j : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (X '' {i : Fin n | i.val < j})

theorem prefix_prime (j : ℕ) : (coordinatePrefix k n j).IsPrime :=
  MvPolynomial.span_X_image_isPrime _

theorem prefix_mono {a b : ℕ} (h : a ≤ b) : coordinatePrefix k n a ≤ coordinatePrefix k n b := by
  apply Ideal.span_mono
  rintro p ⟨i,hi,rfl⟩
  exact ⟨i,lt_of_lt_of_le hi h,rfl⟩

/-- Evaluation at the j-th coordinate vector distinguishes successive
prime ideals, without any computation with the dimensions of quotients. -/
theorem prefix_lt {j : ℕ} (hj : j < n) : coordinatePrefix k n j < coordinatePrefix k n (j+1) := by
  classical
  let i : Fin n := ⟨j,hj⟩
  let x (b : Fin n) : k := if b=i then 1 else 0
  have H : coordinatePrefix k n j ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro p ⟨b,hb,rfl⟩
    change eval x (X b) = 0
    change b.val < j at hb
    have hb' : b ≠ i := fun h => (Nat.lt_irrefl j) (by simpa only [h] using hb)
    simp [x,hb']
  refine lt_of_le_of_ne (prefix_mono (Nat.le_succ j)) (fun h => ?_)
  have ha : X i ∈ coordinatePrefix k n (j+1) := Ideal.subset_span ⟨i,Nat.lt_succ_self j,rfl⟩
  have ha' : X i ∈ coordinatePrefix k n j := h.symm ▸ ha
  have he := H ha'
  change eval x (X i) = 0 at he
  simp [x] at he

theorem prefix_height_le (j : ℕ) (hj : j ≤ n) : (j : ℕ∞) ≤ (coordinatePrefix k n j).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    let : (coordinatePrefix k n j).IsPrime := prefix_prime j
    let : (coordinatePrefix k n (j+1)).IsPrime := prefix_prime (j+1)
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (prefix_lt (k := k) (n := n) (by omega : j<n))
    calc
      ((j+1 : ℕ) : ℕ∞) = (j : ℕ∞)+1 := by exact Nat.cast_add j 1
      _ ≤ (coordinatePrefix k n j).height+1 := add_le_add (ih (by omega)) le_rfl
      _ ≤ (coordinatePrefix k n (j+1)).height := h

/-- The prime vanishing ideal of the origin contains the full prime
chain. The coefficient extension is arbitrary here. -/
theorem origin_height_ge :
    (n : ℕ∞) ≤ (vanishingIdeal k ({0} : Set (Fin n → K))).height := by
  apply (prefix_height_le (k := k) n le_rfl).trans
  apply Ideal.height_mono
  apply Ideal.span_le.mpr
  rintro p ⟨i,_,rfl⟩
  exact (mem_vanishingIdeal_singleton_iff (0 : Fin n → K) (X i)).mpr (by simp)

variable [IsAlgClosed K]

set_option maxHeartbeats 800000 in
/-- If m < n and the origin is a common zero, there is a strictly
different common zero over the algebraically closed coefficient
extension. Repeated polynomials and zero polynomials are allowed. -/
theorem exists_nonzero_aeval_zero {m : ℕ} (hmn : m < n)
    (f : Fin m → MvPolynomial (Fin n) k)
    (h0 : ∀ i, aeval (0 : Fin n → K) (f i) = 0) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, aeval x (f i) = 0 := by
  classical
  by_contra hNo
  let s := Finset.univ.image f
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (s : Set _)
  let P : Ideal (MvPolynomial (Fin n) k) := vanishingIdeal k ({0} : Set (Fin n → K))
  have hs : (s : Set (MvPolynomial (Fin n) k)) = Set.range f := by
    ext p
    simp [s]
  have hZ : zeroLocus K I = ({0} : Set (Fin n → K)) := by
    rw [show I = Ideal.span (Set.range f) from congrArg Ideal.span hs,zeroLocus_span]
    ext x
    constructor
    · intro hx
      have he : x = 0 := by
        by_contra hne
        exact hNo ⟨x,hne,fun i => hx (f i) ⟨i,rfl⟩⟩
      exact Set.mem_singleton_iff.mpr he
    · intro hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      rintro p ⟨i,rfl⟩
      exact h0 i
  have hrad : I.radical = P := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),hZ]
  let : P.IsPrime := show (vanishingIdeal k ({0} : Set (Fin n → K))).IsPrime from inferInstance
  have hMin : P ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,hrad,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hBound : P.height ≤ (s.card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hMin
  have hCard : s.card ≤ m := Finset.card_image_le.trans (by simp)
  have H : (n : ℕ∞) ≤ (m : ℕ∞) := origin_height_ge.trans (hBound.trans (by exact_mod_cast hCard))
  exact (not_le_of_gt hmn) (by exact_mod_cast H)

end
end PrimeFieldFactorization.RiemannRoch.OriginCommonZero
