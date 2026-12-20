module

public import FactorizationAlgebra.RetainedNormN4

/-! Literal cyclic coefficient multiplication and the q-th power used
in the N4 caller. The split unit is only a verifier witness; the
operations use only the public norm target and deck action. The dense
construction is semantic, not the public fast matrix tariff. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial LinearMap
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Cyclic

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
variable (σ : L ≃ₐ[k] L) (g : k)

/-- The literal left multiplication by V in the coefficient basis
1,V,…,Vⁿ. Its first row is the wrap V^(n+1)=g. -/
def n4CoeffShift (v : Fin (n+1) → L) : Fin (n+1) → L :=
  Fin.cases (algebraMap k L g * σ (v (Fin.last n))) (fun j => σ (v j.castSucc))

/-- Multiply two coefficient vectors by expanding the left one and
applying the j-th verified cyclic shift to the right one. -/
def n4CoeffMul (u v : Fin (n+1) → L) : Fin (n+1) → L :=
  ∑ j : Fin (n+1), u j • (n4CoeffShift σ g)^[j.val] v

/-- Positive power; the parameter m means exponent m+1. -/
def n4CoeffPositivePower (u : Fin (n+1) → L) : ℕ → (Fin (n+1) → L)
  | 0 => u
  | m+1 => n4CoeffMul σ g u (n4CoeffPositivePower u m)

private def n4SplitActionLinear (a : L) : (Fin (n+1) → L) →ₗ[L] Module.End k L :=
  Fintype.linearCombination L (fun j : Fin (n+1) => n4Twist σ a j.val • (σ^j.val).toLinearMap)

private theorem n4SplitActionLinear_eq (a : L) (v : Fin (n+1) → L) :
    n4SplitActionLinear σ a v = n4SplitAct σ a v := by
  simp only [n4SplitActionLinear,Fintype.linearCombination_apply,smul_smul,n4SplitAct]

private theorem n4DeckAction_power (a : L) (j : ℕ) (x : L) :
    (((a • σ.toLinearMap : Module.End k L)^j) x) = n4Twist σ a j * (σ^j) x := by
  induction j with
  | zero => simp [n4Twist]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,n4Twist_succ,pow_succ',AlgEquiv.mul_apply]
    change a * σ (n4Twist σ a j * (σ^j) x) = _
    rw [map_mul,mul_assoc]

variable [FiniteDimensional k L] [IsGalois k L]

private theorem n4CyclicTwist_at_order (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) :
    n4Twist σ a (n+1) = algebraMap k L (Algebra.norm k a) := by
  classical
  have hi : Function.Injective (fun j : Fin (n+1) => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa [ho] using i.isLt
    · simpa [ho] using j.isLt
  have hbij : Function.Bijective (fun j : Fin (n+1) => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]⟩
  let e := Equiv.ofBijective _ hbij
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i ∈ Finset.range (n+1), (σ^i) a) = _
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- The concrete wrap and every nonwrap coefficient give exactly
left composition by aσ in the split action. The equality at the
wrap uses the proved product-of-conjugates norm. -/
theorem n4CoeffShift_action (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) (ha : Algebra.norm k a = g)
    (v : Fin (n+1) → L) :
    n4SplitAct σ a (n4CoeffShift σ g v) =
      (a • σ.toLinearMap : Module.End k L) * n4SplitAct σ a v := by
  ext x
  rw [mul_apply_eq_comp,n4SplitAct_apply,n4SplitAct_apply]
  let orig (j : Fin (n+1)) := (v j * n4Twist σ a j.val) * (σ^j.val) x
  let next (j : Fin (n+1)) := (n4CoeffShift σ g v j * n4Twist σ a j.val) * (σ^j.val) x
  have hplain (j : Fin n) : next j.succ = a * σ (orig j.castSucc) := by
    change (σ (v j.castSucc) * n4Twist σ a (j.val+1)) * (σ^(j.val+1)) x =
      a * σ ((v j.castSucc * n4Twist σ a j.val) * (σ^j.val) x)
    rw [n4Twist_succ,pow_succ',AlgEquiv.mul_apply,map_mul,map_mul]
    ring
  have hd : σ^(n+1) = 1 := by simpa only [ho] using pow_orderOf_eq_one σ
  have hg : a * σ (n4Twist σ a n) = algebraMap k L g := by
    rw [← n4Twist_succ,n4CyclicTwist_at_order σ ho hc,ha]
  have hzero : n4Twist σ a 0 = 1 := by simp [n4Twist]
  have hlast : next 0 = a * σ (orig (Fin.last n)) := by
    change (algebraMap k L g * σ (v (Fin.last n)) * n4Twist σ a 0) * (σ^0) x =
      a * σ ((v (Fin.last n) * n4Twist σ a n) * (σ^n) x)
    rw [hzero,mul_one,pow_zero,AlgEquiv.one_apply,map_mul,map_mul,
      ← AlgEquiv.mul_apply,← pow_succ',hd,AlgEquiv.one_apply,← hg]
    ring
  change (∑ j, next j) = a * σ (∑ j, orig j)
  rw [Fin.sum_univ_succ next,map_sum,Finset.mul_sum,
    Fin.sum_univ_castSucc (fun j => a * σ (orig j))]
  simp only [hplain,hlast]
  abel

theorem n4CoeffShift_iterate_action (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) (ha : Algebra.norm k a = g)
    (v : Fin (n+1) → L) (j : ℕ) :
    n4SplitAct σ a ((n4CoeffShift σ g)^[j] v) =
      (a • σ.toLinearMap : Module.End k L)^j * n4SplitAct σ a v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',n4CoeffShift_action σ g ho hc a ha,ih,pow_succ',mul_assoc]

/-- Authentication of coefficient multiplication itself, not just
a certificate supplied for the final power. -/
theorem n4CoeffMul_action (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) (ha : Algebra.norm k a = g)
    (u v : Fin (n+1) → L) :
    n4SplitAct σ a (n4CoeffMul σ g u v) =
      n4SplitAct σ a u * n4SplitAct σ a v := by
  rw [← n4SplitActionLinear_eq,n4CoeffMul,map_sum]
  simp only [map_smul,n4SplitActionLinear_eq,n4CoeffShift_iterate_action σ g ho hc a ha]
  ext x
  change _ = n4SplitAct σ a u (n4SplitAct σ a v x)
  rw [n4SplitAct_apply σ a u]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_apply_eq_comp,
    n4DeckAction_power,mul_assoc]

theorem n4CoeffPositivePower_action (ho : orderOf σ = n+1)
    (hc : Nat.card (L ≃ₐ[k] L) = n+1) (a : L) (ha : Algebra.norm k a = g)
    (u : Fin (n+1) → L) (m : ℕ) :
    n4SplitAct σ a (n4CoeffPositivePower σ g u m) = (n4SplitAct σ a u)^(m+1) := by
  induction m with
  | zero => simp [n4CoeffPositivePower]
  | succ m ih =>
    rw [n4CoeffPositivePower,n4CoeffMul_action σ g ho hc a ha,ih]
    exact (pow_succ' _ (m+1)).symm

end Cyclic

section ChosenColumn

open FactorizationAlgebra.CyclicCoverMarks
open scoped Matrix

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n infdeg : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) infdeg)

local notation "L∞" => CoverFunctionField F (n+1)
local notation "B∞" => RatFunc K
local notation "deck" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J]
variable (d : I → ℕ) (C : R → I → K[X]) (Q : R → J → K)
variable (frame : (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K)

/-- Apply the supplied original cyclic coefficient columns to the
actual bounded multipliers, by the base polynomial embedding. -/
def n4ChosenBaseCoefficients (cols : I → Fin (n+1) → L∞) (t : I → K[X]) : Fin (n+1) → L∞ :=
  fun j => ∑ i, coverPolynomial F (n+1) (t i) * cols i j

/-- Use one bounded solve, then the explicit cyclic power on its
actual read-back t, and finally the unchanged N4 wrap extraction. -/
def solveBoundedNormN4Power (normTarget : B∞) (cols : I → Fin (n+1) → L∞) : Option L∞ˣ :=
  solveBoundedNormN4 D d C Q frame normTarget
    (fun t => n4CoeffPositivePower deck normTarget (n4ChosenBaseCoefficients cols t) n)

/-- The only globalization input is the leading characteristic
polynomial agreement for the reconstructed unpowered b in a
proof-side split model. The cyclic-power equality is proved, not
supplied, and the same computed unit has the exact target norm. -/
theorem solveBoundedNormN4Power_of_returned (normTarget : B∞) (hf : F.Monic)
    (cols : I → Fin (n+1) → L∞) (t : I → K[X]) (y : J → K[X])
    (hrow : solveBoundedNormRelation d F C Q (normLeadingEntries frame) normLeadingTarget = some (t,y))
    (hglobal : ∃ a : L∞ˣ, Algebra.norm B∞ (a : L∞) = normTarget ∧
      (n4SplitAct deck (a : L∞) (n4ChosenBaseCoefficients cols t)).charpoly =
        ((frame (fun i => (t i).coeff (d i))).charpoly).map coverConstant) :
    ∃ h : L∞ˣ, solveBoundedNormN4Power D d C Q frame normTarget cols = some h ∧
      (h : L∞) = n4WrapRead deck normTarget
        (n4CoeffPositivePower deck normTarget (n4ChosenBaseCoefficients cols t) n) ∧
      Algebra.norm B∞ (h : L∞) = normTarget := by
  obtain ⟨a,ha,hchar⟩ := hglobal
  let reconstruct := fun t => n4CoeffPositivePower deck normTarget (n4ChosenBaseCoefficients cols t) n
  let b := n4SplitAct deck (a : L∞) (n4ChosenBaseCoefficients cols t)
  exact solveBoundedNormN4_of_returned D d C Q frame normTarget hf reconstruct t y hrow b hchar
    ⟨a,ha,n4CoeffPositivePower_action deck normTarget (n4Cover_order D) (n4Cover_card D)
      (a : L∞) ha (n4ChosenBaseCoefficients cols t) n⟩

end ChosenColumn

end
end PrimeFieldFactorization.RiemannRoch
