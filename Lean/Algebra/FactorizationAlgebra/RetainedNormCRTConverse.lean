module

public import FactorizationAlgebra.RetainedNormRankOneCoefficients

/-! Converse to the finite N2 relation. The literal forbidden evaluations
at the actual prime/mark table suffice for the exact bounded coordinates
of the solver's coupled congruence, not just for pointwise cancellation. -/

@[expose] public section

open scoped Polynomial BigOperators Function LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]

/-- At one residue field, the literal N2 columns span exactly the
kernel of the forbidden ζ-powers. In this direction the coordinates
are the actual coefficients of the quotients by the monic g_s. -/
theorem n2KernelCols_complete {q : ℕ} (ζ : K) (hp : IsPrimitiveRoot ζ q)
    (w : Fin q → Fin q → K)
    (hvan : ∀ s j : Fin q, j.val < s.val → ∑ b : Fin q, ζ^(j.val*b.val) * w s b = 0) :
    ∃ (l : N2KernelIndex q → K), ∀ s b : Fin q,
      w s b = ∑ i : N2KernelIndex q, n2KernelCols ζ (s,b) i * l i := by
  classical
  let A (s : Fin q) := ∑ b : Fin q, C (w s b) * X^b.val
  let g (s : Fin q) := n2RootFactor ζ s.val
  have hc (s b : Fin q) : (A s).coeff b.val = w s b := by
    unfold A
    rw [finsetSum_coeff,Finset.sum_eq_single b]
    · simp [coeff_C_mul,coeff_X_pow]
    · intro i _ hi
      have hh : i.val ≠ b.val := fun h => hi (Fin.ext h)
      simp [coeff_C_mul,coeff_X_pow,Ne.symm hh]
    · simp
  have hA (s : Fin q) : (A s).natDegree < q := by
    refine Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by have := s.isLt; omega : q-1 < q)
    intro k hk
    unfold A
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro b _
    have hb : b.val ≠ k := by have := b.isLt; omega
    simp [coeff_C_mul,coeff_X_pow,Ne.symm hb]
  have hg (s : Fin q) : (g s).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hgd (s : Fin q) : (g s).natDegree = s.val := by
    unfold g n2RootFactor
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (ζ^i))]
    calc
      _ = ∑ i ∈ Finset.range s.val, (1 : ℕ) :=
        Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C (ζ^i))
      _ = _ := by simp
  have hdvd (s : Fin q) : g s ∣ A s := by
    unfold g n2RootFactor
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      have hi' : i < s.val := Finset.mem_range.mp hi
      have hj' : j < s.val := Finset.mem_range.mp hj
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun hh => hij (hp.pow_inj (hi'.trans s.isLt) (hj'.trans s.isLt) hh))))
    · intro i hi
      have hi' : i < s.val := Finset.mem_range.mp hi
      let j : Fin q := ⟨i,hi'.trans s.isLt⟩
      apply dvd_iff_isRoot.mpr
      change (A s).eval (ζ^i) = 0
      unfold A
      rw [eval_finsetSum]
      simp only [eval_mul,eval_C,eval_pow,eval_X,← pow_mul]
      simpa only [j,mul_comm (w _ _)] using hvan s j hi'
  choose H hH using hdvd
  have hHdeg (s : Fin q) : (H s).natDegree < q-s.val := by
    by_cases h : H s = 0
    · simp [h,Nat.sub_pos_of_lt s.isLt]
    have hh := hA s
    rw [hH s,natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr (hg s).ne_zero) (leadingCoeff_ne_zero.mpr h)),hgd s] at hh
    omega
  let l (i : N2KernelIndex q) := (H i.1).coeff i.2.val
  refine ⟨l,fun s b => ?_⟩
  rw [← hc s b,hH s,Fintype.sum_sigma]
  have hpoly : g s * H s =
      ∑ i : Fin (q-s.val), C ((H s).coeff i.val) * (g s * X^i.val) := by
    conv_lhs => rw [(H s).as_sum_range_C_mul_X_pow' (hHdeg s),← Fin.sum_univ_eq_sum_range]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpoly,finsetSum_coeff,Finset.sum_eq_single s]
  · simp [n2KernelCols,l,g,mul_comm]
  · intro j _ hj
    simp [n2KernelCols,Ne.symm hj]
  · simp

theorem normCRT_assemble_eval [DecidableEq K] {Marks : Type} [Fintype Marks] [DecidableEq Marks]
    (F : K[X]) (tp : Marks → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hinj : Function.Injective tp) (r : Marks → K) (j : Marks) :
    (branchCRTJoin F (fun j => X-C (tp j)) (fun j => C (r j))).eval (tp j) = r j := by
  have H := branchCRTJoin_mk F (fun j => X-C (tp j)) (fun j => C (r j)) hprod
    (pairwise_coprime_X_sub_C hinj) j
  have HE := (dvd_iff_isRoot).mp (AdjoinRoot.mk_eq_mk.mp H)
  unfold IsRoot at HE
  rw [eval_sub,eval_C,sub_eq_zero] at HE
  exact HE

/-- Wrap-residue vanishing at every actual simple marked root
provides the exact quotient CRT coordinates, with the original
degree bound < N, for the literal finite coupled congruence. -/
theorem n2CRT_coupled_complete {q : ℕ} (ζ : K) (hp : IsPrimitiveRoot ζ q)
    {Marks I : Type} [Fintype Marks] [DecidableEq Marks] [Fintype I]
    (F : K[X]) (hm : F.Monic) (tp : Marks → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hinj : Function.Injective tp) (Cframe : (Fin q × Fin q) → I → K[X]) (u : I → K[X])
    (hvan : ∀ (t : Marks) (s j : Fin q), j.val < s.val →
      ∑ b : Fin q, ζ^(j.val*b.val) * (n2FramedWeights Cframe u s b).eval (tp t) = 0) :
    ∃ (y : N2KernelIndex q → K[X]),
      (∀ i k, F.natDegree ≤ k → (y i).coeff k = 0) ∧
      ∀ sb, F ∣ boundedNormResidual Cframe (n2KernelCols ζ) u y sb := by
  classical
  choose v hv using (fun t : Marks =>
    n2KernelCols_complete ζ hp (fun s b => (n2FramedWeights Cframe u s b).eval (tp t)) (hvan t))
  let y (i : N2KernelIndex q) :=
    branchCRTJoin F (fun t => X-C (tp t)) (fun t => C (v t i))
  refine ⟨y,?_,?_⟩
  · intro i k hk
    apply coeff_eq_zero_of_degree_lt
    apply (branchCRTJoin_degree F _ _ hm).trans_le
    exact degree_le_natDegree.trans (by exact_mod_cast hk)
  · rintro ⟨s,b⟩
    rw (occs := .pos [1]) [hprod]
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
    intro t
    apply dvd_iff_isRoot.mpr
    change (boundedNormResidual Cframe (n2KernelCols ζ) u y (s,b)).eval (tp t) = 0
    have H (i : N2KernelIndex q) : (y i).eval (tp t) = v t i :=
      normCRT_assemble_eval F tp hprod hinj (fun j => v j i) t
    unfold boundedNormResidual
    rw [eval_sub,sub_eq_zero]
    simpa only [n2FramedWeights,eval_finsetSum,eval_mul,eval_C,H] using hv t s b

end
end PrimeFieldFactorization.RiemannRoch
