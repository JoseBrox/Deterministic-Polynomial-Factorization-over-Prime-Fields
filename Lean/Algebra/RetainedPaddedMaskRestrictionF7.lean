module

public import FactorizationAlgebra.RetainedPaddedMaskRestriction
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
open PrimeFieldFactorization FirstMarkPositiveF7 RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch.PaddedMaskRestriction

namespace PrimeFieldFactorization.PaddedMaskRestrictionF7

noncomputable section

local instance paddedMaskPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "φ" => (algebraMap k k)
local notation "H" => FirstMarkPositiveF7.F
local notation "A" => MarkAlgebra H

def h : k[X] := X * (X-1)
local notation "F₀" => (h.map φ)

def pad : k[X] := C (4 : k) * h
def origZero : k[X] := 1-X-C (2 : k)*pad
def acceptMasks : Fin 3 → A :=
  fun i => AdjoinRoot.mk H ((![pad,origZero,1-pad-origZero] : Fin 3 → k[X]) i)

def refuseMasks : Fin 3 → A :=
  fun i => AdjoinRoot.mk H ((![pad,1-pad,0] : Fin 3 → k[X]) i)

def reader : PrimeFieldScalarReader (K := k) 7 := ⟨id,by simp⟩

private theorem chart : F₀ = h := by simp
theorem hmonic : h.Monic := by
  unfold h
  exact monic_X.mul (by simpa only [C_1] using monic_X_sub_C (1 : k))
private theorem hsplit₀ : h.Splits := by
  unfold h
  exact Splits.X.mul (by simpa only [C_1] using Splits.X_sub_C (1 : k))
private theorem hsep₀ : h.Separable := by
  let ts : Fin 2 → k := ![0,1]
  have he : h = ∏ j, (X-C (ts j)) := by rw [Fin.prod_univ_two]; simp [h,ts]
  rw [he]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr
    (by decide : ∀ i j : Fin 2, ts i = ts j → i = j)
private theorem hdegree : h.natDegree = 2 := by
  unfold h
  rw [show (X-1 : k[X]) = X-C (1 : k) by simp]
  rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X,natDegree_X_sub_C]
private theorem hnone : h ≠ 1 := fun e => by
  have hh := hdegree
  rw [e,natDegree_one] at hh
  omega
private theorem divides : F₀ ∣ H := by
  rw [chart]
  exact ⟨X+1,by unfold FirstMarkPositiveF7.F h; ring⟩

/-- This is a genuine call of the existing larger-chart arithmetic
reference, with the unit correction and a supplied valuation mask.
It is not a trace of a public controller creating a padded divisor. -/
theorem actual_larger_return (M : Fin 3 → A) :
    callBranchS2 H 3 (2 : k) 1 M 1 1 = some (.inr M) := by
  have gd : branchDenomGcd H (1 : k[X][X]) = 1 := by
    have hc : (1 : k[X][X]).coeff 0 = 1 := by simp
    rw [branchDenomGcd, hc]
    exact normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr (EuclideanDomain.gcd_dvd_right _ _))
  have b : branchWeightedRegularOrSplit H 3 1 1 = some (.regular 1 1) := by
    unfold branchWeightedRegularOrSplit
    cases branchRowWeight 3 (1 : k[X][X]) <;> simp [branchRegularOrSplit,gd]
  have hn : branchS2Normalized H 1 1 1 = 1 := by simp [branchS2Normalized,branchS2NormalizedAtCard]
  have hp (i : Fin 3) : branchS2PhaseMask H 3 (2 : k) 1 i = if i = 0 then 1 else 0 := by
    have Hk : (1-(1-(2 : k)^i.val)^6 : k) = if i = 0 then 1 else 0 := by
      fin_cases i <;> decide
    unfold branchS2PhaseMask branchS2PhaseMaskAtCard
    rw [ZMod.card 7]
    let ofH := AdjoinRoot.of H
    change 1 - (1 - ofH ((2 : k)^i.val)) ^ (7-1) = _
    rw [← map_one ofH,← map_sub,← map_pow,← map_sub,Hk]
    split <;> simp
  rw [callBranchS2, b, Option.map_some]
  change some (Sum.inr (ramificationLabelTest M (branchS2PhaseMask H 3 (2 : k)
    (branchS2Normalized H 1 1 1)))) = _
  rw [hn]
  congr 2
  funext j
  unfold ramificationLabelTest
  simp only [hp]
  have s (a : Fin 3) :
      (∑ i : Fin 3, if a + i = j then M a * (if i = 0 then 1 else 0) else 0) =
        if a = j then M a else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [s,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem pad_vanishes : F₀ ∣ pad := by
  rw [chart,pad,mul_comm]
  exact dvd_mul_right _ _

private theorem restrict_pad : restrict 7 h hm (AdjoinRoot.mk H pad) = 0 := by
  rw [restrict_mk 7 h hm divides,AdjoinRoot.mk_eq_zero]
  exact pad_vanishes

private theorem restrict_zero : restrict 7 h hm (AdjoinRoot.mk H origZero) =
    AdjoinRoot.mk F₀ (1-X) := by
  rw [restrict_mk 7 h hm divides,origZero,map_sub,map_mul,(show AdjoinRoot.mk F₀ pad = 0 from AdjoinRoot.mk_eq_zero.mpr pad_vanishes),
    mul_zero,sub_zero]

private theorem attempt0 :
    preparedMaskGcd F₀ (hmonic.map φ) (restrict 7 h hm (acceptMasks 0)) = 1 := by
  change preparedMaskGcd F₀ (hmonic.map φ) (restrict 7 h hm (AdjoinRoot.mk H pad)) = 1
  rw [restrict_pad,preparedMaskGcd,map_zero,sub_zero]
  exact normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr (EuclideanDomain.gcd_dvd_right _ _))

private theorem attempt1 :
    preparedMaskGcd F₀ (hmonic.map φ) (restrict 7 h hm (acceptMasks 1)) = X := by
  change preparedMaskGcd F₀ (hmonic.map φ) (restrict 7 h hm (AdjoinRoot.mk H origZero)) = X
  have hmdeg : (1-X : k[X]).natDegree < (F₀).natDegree := by
    rw [chart,hdegree]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by simp)
  have he : (1-X : k[X]) %ₘ F₀ = 1-X :=
    (modByMonic_eq_self_iff (hmonic.map φ)).mpr (degree_lt_degree hmdeg)
  rw [restrict_zero,preparedMaskGcd,AdjoinRoot.modByMonicHom_mk,he]
  rw [show (1-(1-X) : k[X]) = X by ring]
  let g := normalize (EuclideanDomain.gcd F₀ (X : k[X]))
  have hdiv : X ∣ F₀ := by rw [chart,h]; exact dvd_mul_right _ _
  have hx : X ∣ g := dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hdiv (dvd_refl _))
  have hg : g ∣ X := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hgm : g.Monic := monic_normalize
    (fun hz => hmonic.ne_zero (by have hh := (EuclideanDomain.gcd_eq_zero_iff.mp hz).1; rwa [chart] at hh))
  exact eq_of_monic_of_dvd_of_natDegree_le monic_X hgm hx (natDegree_le_of_dvd hg X_ne_zero)

private theorem read_eq (g : k[X]) : readPrimeFieldPolynomial 7 reader g = g := by
  have he := readPrimeFieldPolynomial_map 7 reader g
  simpa using he

/-- The padding indicator is mask 0. The adapter skips it and consumes
the actual original-mixed mask 1 of the returned list. -/
theorem actual_original_split :
    finish 7 h hmonic hm reader (callBranchS2 H 3 (2 : k) 1 acceptMasks 1 1) =
      some (1,X,X-1) := by
  rw [actual_larger_return,finish]
  have hpos : 0 < (X : k[X]).natDegree ∧ (X : k[X]).natDegree < (F₀).natDegree := by
    rw [chart,hdegree,natDegree_X]
    decide
  have sel : selectPreparedMaskGcd F₀ (hmonic.map φ) (fun j => restrict 7 h hm (acceptMasks j)) =
      some (1,X) := by
    simp only [selectPreparedMaskGcd,List.finRange_succ,List.finRange_zero,List.map_nil,List.map_cons,
      List.findSome?_cons]
    have e : (0 : Fin 2).succ = (1 : Fin 3) := by decide
    simp only [e,attempt0, natDegree_one, Nat.not_lt_zero, false_and, ite_false, attempt1, ite_eq_left hpos]
  rw [sel,Option.map_some]
  change some (1,readPrimeFieldPolynomial 7 reader X, readPrimeFieldPolynomial 7 reader (F₀ /ₘ X)) = _
  rw [read_eq,read_eq,chart,h,mul_divByMonic_cancel_left _ monic_X]

private theorem restrict_refuse (j : Fin 3) :
    restrict 7 h hm (refuseMasks j) = if j = 1 then 1 else 0 := by
  fin_cases j
  · exact restrict_pad
  · change restrict 7 h hm (AdjoinRoot.mk H (1-pad)) = 1
    rw [restrict_mk 7 h hm divides,map_sub,map_one,(show AdjoinRoot.mk F₀ pad = 0 from AdjoinRoot.mk_eq_zero.mpr pad_vanishes),sub_zero]
  · change restrict 7 h hm (AdjoinRoot.mk H 0) = 0
    rw [restrict_mk 7 h hm divides,map_zero]

/-- Every larger-chart value on an original root is equal to the one
constant for that index. Thus the literal native selector refuses. -/
theorem actual_padding_refused :
    finish 7 h hmonic hm reader (callBranchS2 H 3 (2 : k) 1 refuseMasks 1 1) = none := by
  rw [actual_larger_return]
  have hp (j : Fin 3) (t : k) (ht : (F₀).IsRoot t) (hT : (H).IsRoot t) :
      markSpecialization H t hT (refuseMasks j) = if j = 1 then 1 else 0 := by
    rw [← restrict_evaluation 7 h hm divides (refuseMasks j) t ht, restrict_refuse]
    split <;> simp
  have hn : ¬ (finish 7 h hmonic hm reader (some (.inr refuseMasks))).isSome := by
    intro ht
    obtain ⟨j,t,u,htr,hur,htH,huH,h1,h0⟩ :=
      (finish_isSome_iff 7 h hmonic hsplit₀ hsep₀ hnone hm divides reader refuseMasks
        (fun j t ht hT => by rw [hp j t ht hT]; split <;> simp)).mp ht
    rw [hp j _ (nativeRoot_in_originalChart 7 h t htr) htH] at h1
    rw [hp j _ (nativeRoot_in_originalChart 7 h u hur) huH] at h0
    exact one_ne_zero (h1.symm.trans h0)
  cases E : finish 7 h hmonic hm reader (some (.inr refuseMasks)) with
  | none => rfl
  | some _ => exact (hn (by rw [E]; rfl)).elim

/-- Despite the rejection above, the very same mask list passes the
larger-chart selector at index zero: padding 6 hits, original 0 misses. -/
theorem actual_larger_false_positive :
    ∃ g, selectPreparedMaskGcd H hm refuseMasks = some (0,g) ∧ ProperSplit H g (H /ₘ g) := by
  have h6 : (H).IsRoot (6 : k) := by
    change (H).eval 6 = 0
    simp [FirstMarkPositiveF7.F]
    decide
  have hh1 : markSpecialization H 6 h6 (refuseMasks 0) = 1 := by
    change markSpecialization H 6 h6 (AdjoinRoot.mk H pad) = 1
    rw [mark_specialization_mk]
    simp [pad,h]
    decide
  have hh0 : markSpecialization H 0 ht (refuseMasks 0) = 0 := by
    change markSpecialization H 0 ht (AdjoinRoot.mk H pad) = 0
    rw [mark_specialization_mk]
    simp [pad,h]
  have hd := preparedMaskGcd_mixed_degree hm (refuseMasks 0) (6 : k) 0 h6 ht hh1 hh0
  let g := preparedMaskGcd H hm (refuseMasks 0)
  have he : selectPreparedMaskGcd H hm refuseMasks = some (0,g) := by
    simp only [selectPreparedMaskGcd,List.finRange_succ,List.map_cons,List.finRange_zero,List.map_nil,
      List.findSome?_cons,ite_eq_left hd]
    rfl
  exact ⟨g,he,selectPreparedMaskGcd_proper hm _ _ _ he⟩

#check actual_larger_return
#check actual_original_split
#check actual_padding_refused
#check actual_larger_false_positive

end
end PrimeFieldFactorization.PaddedMaskRestrictionF7
