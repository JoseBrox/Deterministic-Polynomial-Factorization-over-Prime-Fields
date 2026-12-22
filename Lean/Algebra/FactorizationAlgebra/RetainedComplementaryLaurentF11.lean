module

public import FactorizationAlgebra.RetainedComplementaryLaurent

/-! A genuinely quintic control: on the explicit split F11 cover,
transport the complementary monomial Y³ by two deck steps with
the common denominator 5Y⁴(X⁵−1). This checks the noncubic phase
and height, without asserting a reached norm solve. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.ComplementaryLaurentF11
open RiemannRoch
noncomputable section

local instance complementaryLaurentF11Prime : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "k" => ZMod 11
local notation "J" => Fin (4+1)
def F : k[X] := X^5-1

theorem hm : F.Monic := (monic_X_pow 5).sub_of_left (by simp)

theorem hd : F.natDegree = (4+1)*1 := by
  unfold F
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

private theorem hFroot : F.IsRoot (1 : k) := by
  simp [Polynomial.IsRoot,F]

private theorem hdroot : F.derivative.eval 1 ≠ 0 := by
  have H : F.derivative.eval 1 = (5 : k) := by norm_num [F,derivative_pow]
  rw [H]
  decide

private theorem hp : (4+1).Prime := by decide
theorem h5 : (((4+1 : ℕ) : k)) ≠ 0 := by decide

theorem hz : IsPrimitiveRoot (3 : k) (4+1) :=
  have : Fact (Nat.Prime (4+1)) := ⟨hp⟩
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

private theorem hI : Irreducible (coverKummerPolynomial F (4+1)) :=
  cover_kummer_irreducible F hp 1 hFroot hdroot

local instance complementaryLaurentF11Irred : Fact (Irreducible (coverKummerPolynomial F (4+1))) := ⟨hI⟩

def D : SplitKummerInfinityData F (4+1) 1 :=
  normalizedKummerInfinityData F (4+1) 1 hm hd h5 3 hz

local notation "L" => CoverFunctionField F (4+1)
local notation "σ" => coverKummerGenerator F (4+1) D.zeta D.zeta_pow_eq_one
local notation "Y" => coverBranchCoordinate (F := F) (q := (4+1))
private def v : ShiftColumn k (4+1) := Pi.single (3 : J) 1

private theorem hv : v ≠ 0 := by
  intro H
  have hh := congrFun H (3 : J)
  simp [v] at hh

private theorem hrepr : (Y : L)^3 = coverNumerator F (4+1) v := by
  classical
  unfold coverNumerator
  rw [Finset.sum_eq_single (3 : J)]
  · simp [v,coverBranchCoordinate,coverPolynomial]
  · intro j _ hj
    rw [v,Pi.single_eq_of_ne hj]
    simp [coverPolynomial]
  · simp

private theorem hμ : infinityHeight 1 v = 3 := by
  obtain ⟨i,hi,he⟩ := infinityHeight_attained 1 v ⟨3,by simp [v]⟩
  have H : i = 3 := by
    by_contra hn
    exact hi (by simp [v,hn])
  subst i
  rw [← he]
  simp [infinityWeight,v]

private theorem hlead : infinityLeading 1 v = X^3 := by
  classical
  unfold infinityLeading
  rw [Finset.sum_eq_single (3 : J)]
  · rw [hμ]
    simp [infinityWeight,v,monomial_one_right_eq_X_pow]
  · intro i _ hi
    rw [show v i = 0 by simp [v,hi]]
    simp
  · simp

set_option maxHeartbeats 850000 in
/-- At the original sheet 0 the true leading coefficient is 5, not
the unpermuted coefficient. This starts from a genuine F11 cover
and its Y³ column, but is not claimed to be a solver-returned row. -/
theorem complementaryLaurentF11_twoDeckControl :
    let z := (σ^(2 : ℕ)) (Y^3) / complementaryNormDen (F := F) (n := 4) F
    normInfinityHeight D (fun _ => -2) z = -4 ∧
      normInfinityLead D (fun _ => -2) z (0 : J) = 5 := by
  have hy : (Y : L)^3 ≠ 0 := pow_ne_zero _ (coverBranchCoordinate_ne_zero hm)
  have hdeg : (F.natDegree : ℤ) = ((4+1 : ℕ) : ℤ)*1 := by rw [hd]; decide
  obtain ⟨H,h⟩ := complementaryNormLaurent_exact D h5 (2 : J) v hv _ hy hrepr F hm 1 hdeg
  rw [hμ] at H
  refine ⟨H,?_⟩
  have H₀ := h (0 : J)
  rw [hlead,eval_pow,eval_X] at H₀
  refine H₀.trans ?_
  rw [D.sheet_eq,D.sheet_eq]
  have hζ : D.zeta = (3 : k) := rfl
  have h₃ : (3 : k)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide : (3 : k)*4=1)
  have h₅ : (5 : k)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide : (5 : k)*9=1)
  rw [hζ,h₃]
  change ((4 : k)^3)^3 / (5*((4 : k)^0)^4) = 5
  rw [pow_zero,one_pow,mul_one,div_eq_mul_inv,h₅]
  decide

end
end PrimeFieldFactorization.ComplementaryLaurentF11
