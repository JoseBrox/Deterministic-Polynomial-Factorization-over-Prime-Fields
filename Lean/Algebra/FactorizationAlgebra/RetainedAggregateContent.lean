module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Exact coefficient-ideal readback for the terminal simultaneous
sum. The local argument is the polynomial content formula in a
DVR. The computation can use a resultant with no resolved roots;
the splitting into its individual linear evaluations is proof-only. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

/-- All coefficients, including zeros, generate the same ideal as
the nonzero coefficients. Indexing by all naturals simplifies map. -/
def terminalCoeffIdeal {R : Type*} [CommRing R] (p : R[X]) : Ideal R :=
  Ideal.span (Set.range p.coeff)

variable {R S : Type*} [CommRing R] [CommRing S]

theorem terminalCoeffIdeal_map (f : R →+* S) (p : R[X]) :
    terminalCoeffIdeal (p.map f) = (terminalCoeffIdeal p).map f := by
  rw [terminalCoeffIdeal,terminalCoeffIdeal,Ideal.map_span]
  congr 1
  ext a
  simp [Polynomial.coeff_map]

private theorem terminalCoeffIdeal_principal [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] (p : R[X]) :
    terminalCoeffIdeal p = Ideal.span {p.content} := by
  let I := terminalCoeffIdeal p
  apply le_antisymm
  · rw [terminalCoeffIdeal,Ideal.span_le]
    rintro a ⟨i,rfl⟩
    exact Ideal.mem_span_singleton.mpr (content_dvd_coeff i)
  · change Ideal.span {p.content} ≤ I
    rw [← I.span_singleton_generator, Ideal.span_singleton_le_span_singleton]
    apply Finset.dvd_gcd_iff.mpr
    intro i _
    apply Ideal.mem_span_singleton.mp
    rw [I.span_singleton_generator]
    exact Ideal.subset_span (s := Set.range p.coeff) (Set.mem_range_self i)

private theorem terminalCoeffIdeal_mul_PID [IsDomain R] [IsPrincipalIdealRing R]
    (p r : R[X]) :
    terminalCoeffIdeal (p*r) = terminalCoeffIdeal p * terminalCoeffIdeal r := by
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  rw [terminalCoeffIdeal_principal,terminalCoeffIdeal_principal p,
    terminalCoeffIdeal_principal r,Ideal.span_singleton_mul_span_singleton]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Polynomial.associated_content_mul p r)

/-- Gauss's content formula over a Dedekind domain, with no global
principal-ideal assumption on the cover's affine ring. -/
theorem terminalCoeffIdeal_mul [IsDedekindDomain R] (p r : R[X]) :
    terminalCoeffIdeal (p*r) = terminalCoeffIdeal p * terminalCoeffIdeal r := by
  classical
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  by_cases h0 : P = ⊥
  · subst P
    let : IsPrincipalIdealRing R := ⟨fun I => by
      by_cases hI : I = ⊥
      · rw [hI]; infer_instance
      · have ht : I = ⊤ := by
          by_contra ht
          exact hI (hP.eq_of_le ht bot_le).symm
        rw [ht]
        infer_instance⟩
    rw [terminalCoeffIdeal_mul_PID]
  · let Q := Localization.AtPrime P
    let : IsDiscreteValuationRing Q :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 Q
    let m : R →+* Q := algebraMap R Q
    change (terminalCoeffIdeal (p*r)).map m =
      (terminalCoeffIdeal p * terminalCoeffIdeal r).map m
    rw [Ideal.map_mul, ← terminalCoeffIdeal_map, ← terminalCoeffIdeal_map,
      ← terminalCoeffIdeal_map,Polynomial.map_mul,terminalCoeffIdeal_mul_PID]

theorem terminalCoeffIdeal_prod [IsDedekindDomain R]
    {ι : Type*} (s : Finset ι) (p : ι → R[X]) :
    terminalCoeffIdeal (∏ i ∈ s, p i) = ∏ i ∈ s, terminalCoeffIdeal (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0,by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,terminalCoeffIdeal_mul,ih]

/-- At one component the coefficient ideal is literally its two
generator ideal, including cases with a zero generator. -/
theorem terminalCoeffIdeal_linear (a b : R) :
    terminalCoeffIdeal (C a + C b * X) = Ideal.span ({a,b} : Set R) := by
  apply le_antisymm
  · rw [terminalCoeffIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    rcases i with _ | _ | i
    · simpa using Ideal.subset_span (s := ({a,b} : Set R)) (by simp : a ∈ ({a,b} : Set R))
    · simpa [coeff_C_mul] using Ideal.subset_span (s := ({a,b} : Set R)) (by simp : b ∈ ({a,b} : Set R))
    · simp
  · rw [Ideal.span_le]
    intro t ht
    rcases ht with rfl | rfl
    · apply Ideal.subset_span
      exact ⟨0,by simp⟩
    · apply Ideal.subset_span
      exact ⟨1,by simp⟩

/-- Literal coefficient ideal of the resultant in the mark variable.
The represented polynomials are f and g. The root product and the
equations at its marks are used only in the proof. -/
theorem terminalResultant_coeffIdeal [IsDedekindDomain R]
    {ι : Type*} [Fintype ι] (f g : R[X][X]) (x a b : ι → R) (k : ℕ)
    (hf : f = ∏ i : ι, (X - C (C (x i))))
    (hg : g.natDegree ≤ k)
    (he : ∀ i : ι, g.eval (C (x i)) = C (a i) + C (b i) * X) :
    terminalCoeffIdeal (f.resultant g f.natDegree k) =
      ∏ i : ι, Ideal.span ({a i, b i} : Set R) := by
  rw [hf, Polynomial.resultant_prod_left _ _ _ _ (by simp) hg]
  simp_rw [natDegree_X_sub_C,Polynomial.resultant_X_sub_C_left _ _ _ hg, he]
  rw [terminalCoeffIdeal_prod]
  simp_rw [terminalCoeffIdeal_linear]

end
end PrimeFieldFactorization.RiemannRoch
