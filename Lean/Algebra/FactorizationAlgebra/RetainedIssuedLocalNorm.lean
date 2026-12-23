module

public import FactorizationAlgebra.RetainedReachedScalarAuth
public import FactorizationAlgebra.RetainedResidueRoot

/-! The exact ramified-root obstruction of an issued target under a literal
coefficient transition. A true degree-q step removes it; a plateau preserves it.
This is not a local-global norm theorem. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedLocalNorm
noncomputable section

/-- If q divides A−1, then q(A−1) divides A^q−1. -/
theorem step_dvd {A q : ℕ} (hA : 1 ≤ A) (hq : q ∣ A-1) :
    q*(A-1) ∣ A^q-1 := by
  have hc : (q : ℤ) ∣ (A : ℤ)-1 := by
    exact_mod_cast hq
  have h := mul_dvd_mul (dvd_geom_sum₂_self (n := q) hc) (dvd_refl ((A : ℤ)-1))
  simp only [one_pow,mul_one] at h
  have hG := geom_sum_mul (A : ℤ) (n := q)
  rw [hG] at h
  have hA' : 1 ≤ A^q := Nat.one_le_pow q A hA
  exact_mod_cast h

/-- All nonzero scalars from the smaller finite field are qth powers after
a cardinality-q-power step, provided the old field carries μ_q. -/
theorem mapped_power {L K : Type} [Field L] [Field K] [Fintype L] [Fintype K]
    {q : ℕ} (hq : 0 < q) (e : L →+* K) (ζ : L) (hζ : IsPrimitiveRoot ζ q)
    (hCard : Fintype.card K = Fintype.card L ^ q) (a : L) (ha : a ≠ 0) :
    ∃ z : K, z^q = e a := by
  have hd : q ∣ Fintype.card L-1 := hζ.dvd_of_pow_eq_one _
    (FiniteField.pow_card_sub_one_eq_one ζ (hζ.ne_zero hq.ne'))
  have hstep : q * (Fintype.card L-1) ∣ Fintype.card K-1 := by
    rw [hCard]
    exact step_dvd (by exact Nat.succ_le_of_lt Fintype.card_pos) hd
  obtain ⟨b,hb⟩ := hstep
  have he : Fintype.card K-1 = q*((Fintype.card L-1)*b) := by
    rw [hb,mul_assoc]
  apply (RetainedResidueRoot.power_gate hq ⟨_,he⟩ (e a) ((map_ne_zero e).mpr ha)).mp
  rw [he,Nat.mul_div_cancel_left _ hq,pow_mul,← map_pow,
    FiniteField.pow_card_sub_one_eq_one a ha,map_one,one_pow]

section Window
open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryCoefficientHandoff (Window depth)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local instance localDecEq : DecidableEq K := Classical.decEq _

theorem scalar_step_power (he : depth p Q (ell+1) = depth p Q ell+1)
    (a : Old T) (ha : a ≠ 0) : ∃ z : K, z^Q = scalar T a := by
  let : Finite (Old T) := Nat.finite_of_card_ne_zero (by
    change Nat.card (Window p Q ell T.omega) ≠ 0
    rw [PrimaryBinomialField.card_at T.prime]
    exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne')
  let : Finite K := Nat.finite_of_card_ne_zero (by
    change Nat.card (Window p Q (ell+1) T.omega) ≠ 0
    rw [PrimaryBinomialField.card_at T.prime]
    exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne')
  let : Fintype (Old T) := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  have hCard : Fintype.card K = Fintype.card (Old T) ^ Q := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card (Window p Q (ell+1) T.omega) = Nat.card (Window p Q ell T.omega) ^ Q
    rw [PrimaryBinomialField.card_at T.prime,PrimaryBinomialField.card_at T.prime,he,pow_succ (n+1),pow_mul]
  exact mapped_power T.prime.pos (scalar T) _ (T.primitive.map_of_injective
    (algebraMap K₀ (Old T)).injective) hCard a ha

theorem scalar_plateau_surjective (he : depth p Q (ell+1)=depth p Q ell) :
    Function.Surjective (scalar T) := by
  intro z
  let c : K = Old T := congrArg (fun v => PrimaryBinomialField.At Q v T.omega) he
  refine ⟨cast c z,?_⟩
  change PrimaryCoefficientHandoff.adjacent T.prime.one_lt T.omega (cast c z) = z
  rw [PrimaryCoefficientHandoff.adjacent_plateau T.prime.one_lt T.omega he]
  simp

variable {v m : ℕ}

theorem exact_old_scalar (target : DenseMaskRow K v) (P : (Old T)[X])
    (hP : denseCertificatePolynomial target = P.map (scalar T)) (s : Old T) :
    denseMarkedHasse target (scalar T s) 0 = scalar T (P.eval s) := by
  rw [denseMarkedHasse_exact,taylor_coeff_zero,hP,eval_map_apply]

theorem root_table_step (port : RetainedScalarRootPort K Q)
    (he : depth p Q (ell+1) = depth p Q ell+1)
    (target : DenseMaskRow K v) (P : (Old T)[X])
    (hP : denseCertificatePolynomial target = P.map (scalar T))
    (t : Old T) (tp : Fin m → Old T)
    (hn : ∀ i, roundedBranchScalar target (scalar T t) (scalar T (tp i)) ≠ 0) :
    ∃ xs, runRoundedBranchRootTable port target (scalar T t) (fun i => scalar T (tp i)) = some xs := by
  apply (roundedBranchRootTable_exists_iff port target (scalar T t) _ hn).mpr
  intro i hi
  rw [exact_old_scalar T target P hP]
  apply scalar_step_power T he
  intro hz
  have H := hn i
  rw [roundedBranchScalar,ite_eq_right hi,exact_old_scalar T target P hP,hz,map_zero] at H
  exact H rfl

theorem root_table_plateau_none_iff (port : RetainedScalarRootPort K Q)
    (he : depth p Q (ell+1) = depth p Q ell)
    (target : DenseMaskRow K v) (P : (Old T)[X])
    (hP : denseCertificatePolynomial target = P.map (scalar T))
    (t : Old T) (tp : Fin m → Old T)
    (hn : ∀ i, roundedBranchScalar target (scalar T t) (scalar T (tp i)) ≠ 0) :
    runRoundedBranchRootTable port target (scalar T t) (fun i => scalar T (tp i)) = none ↔
      ∃ i, tp i ≠ t ∧ ¬ ∃ x : Old T, x^Q = P.eval (tp i) := by
  rw [roundedBranchRootTable_none_iff port target (scalar T t) (fun i => scalar T (tp i)) hn]
  have hEq (i : Fin m) : (∃ z : K, z^Q = denseMarkedHasse target (scalar T (tp i)) 0) ↔
      ∃ x : Old T, x^Q = P.eval (tp i) := by
    rw [exact_old_scalar T target P hP]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨a,rfl⟩ := scalar_plateau_surjective T he z
      exact ⟨a,(scalar T).injective ((map_pow (scalar T) a Q).trans hz)⟩
    · rintro ⟨x,hx⟩
      exact ⟨scalar T x,by rw [← map_pow,hx]⟩
  simp only [ne_eq,Function.Injective.eq_iff (scalar T).injective,hEq]

section Issued

open FinishedFieldHandoff (Finished)
variable {u s : ℕ}

/-- The exact fields of the issued/root port interface suffice at a strict
window extension. In particular no global function norm is needed for the
root table of the mapped normalized target. -/
theorem issued_root_table_step (port : RetainedScalarRootPort K Q)
    (b : Finished (Old T) Q u s) (j : (Old T)[X])
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hTarget : denseCertificatePolynomial target =
      (C ((denseCertificatePolynomial b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
        j * (X-C b.selected)^b.r).map (scalar T))
    (tp₀ : Fin m → K₀) (selected : K) (hSelected : selected = scalar T b.selected)
    (hn : ∀ i, roundedBranchScalar target selected (algebraMap K₀ (Next T) (tp₀ i)) ≠ 0)
    (he : depth p Q (ell+1) = depth p Q ell+1) :
    ∃ xs, runRoundedBranchRootTable port target selected
      (fun i => algebraMap K₀ (Next T) (tp₀ i)) = some xs := by
  subst selected
  obtain ⟨xs,hxs⟩ := root_table_step T port he target _ hTarget b.selected
    (fun j => algebraMap K₀ (Old T) (tp₀ j))
    (fun i => by simpa only [PrimaryReachedOwner.scalar_base] using hn i)
  exact ⟨xs,by simpa only [PrimaryReachedOwner.scalar_base] using hxs⟩

end Issued
end Window
end
end PrimeFieldFactorization.RiemannRoch.IssuedLocalNorm
