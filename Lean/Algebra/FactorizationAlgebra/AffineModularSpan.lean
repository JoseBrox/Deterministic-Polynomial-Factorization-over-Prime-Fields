module

public import FactorizationAlgebra.AffinePrimeProductStage
public import FactorizationAlgebra.HermiteMeetProducer

/-! A finite-field realization of polynomial module membership modulo a
scalar. A common monic scalar c lies in the correct ideal times every
ambient row. We solve with multipliers of degree below deg c and include
bounded slack columns c·X^k explicitly; no polynomial basis, normal form,
or unverified executable sparse remainder is used. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K]

private theorem denseCertificatePolynomial_natDegree {w : ℕ} (a : Fin w → K) :
    (denseCertificatePolynomial a).natDegree ≤ w-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [denseCertificatePolynomial_coeff]
  have h : ¬ k < w := by omega
  simp [denseCertificateRead,h]

private theorem denseCertificatePolynomial_of_degree {w : ℕ} (p : K[X])
    (h : p.natDegree < w ∨ p = 0) :
    denseCertificatePolynomial (fun a : Fin w => p.coeff a.val) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [denseCertificatePolynomial_coeff]
  by_cases hk : k < w
  · simp [denseCertificateRead,hk]
  · have E : p.coeff k = 0 := by
      rcases h with h | rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · exact coeff_zero _
    simp [denseCertificateRead,hk,E]

/-- Every solution of a polynomial column equation can be found with
multipliers reduced mod c and bounded rowwise scalar slack. This is the
finite quotient construction; sparse remainder is used only in the proof. -/
theorem affineModularSpan_bounded {q m n w d : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K)
    (c : K[X]) (hc : c.Monic) (hd : c.natDegree = d)
    (u : Fin m → K[X])
    (hu : denseCertificateMatrix G *ᵥ u = fun i => denseCertificatePolynomial (N i)) :
    ∃ (a : Fin m → Fin d → K) (b : Fin q → Fin (d+w+n+1) → K),
      ∀ i, ∑ j : Fin m, denseCertificatePolynomial (G i j) * denseCertificatePolynomial (a j) +
        c * denseCertificatePolynomial (b i) = denseCertificatePolynomial (N i) := by
  let R := fun j => u j %ₘ c
  let W := fun i : Fin q => denseCertificatePolynomial (N i) -
    ∑ j : Fin m, denseCertificatePolynomial (G i j) * R j
  let b₀ := fun i : Fin q => ∑ j : Fin m, denseCertificatePolynomial (G i j) * (u j /ₘ c)
  have hW (i) : W i = c * b₀ i := by
    have H := congrFun hu i
    change (∑ j : Fin m, denseCertificatePolynomial (G i j) * u j) =
      denseCertificatePolynomial (N i) at H
    unfold W b₀
    rw [← H, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub]
    change denseCertificatePolynomial (G i j) * (u j - u j %ₘ c) = _
    have E := modByMonic_add_div (u j) c
    nth_rw 1 [← E]
    ring
  have hR (j) : (R j).natDegree < d ∨ R j = 0 := by
    by_cases h : c = 1
    · exact Or.inr (by simp [R,h])
    · exact Or.inl (hd ▸ natDegree_modByMonic_lt (u j) hc h)
  have hnR (j) : (R j).natDegree ≤ d := by
    rcases hR j with h | h
    · omega
    · simp [h]
  have hb₀ (i) : (b₀ i).natDegree < d+w+n+1 := by
    by_cases h : b₀ i = 0
    · simp [h]
    · have hlim : (W i).natDegree ≤ n+w+d := by
        unfold W
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · have H := denseCertificatePolynomial_natDegree (N i)
          omega
        · apply natDegree_sum_le_of_forall_le
          intro j _
          have Gd := denseCertificatePolynomial_natDegree (G i j)
          exact natDegree_mul_le.trans (by have := hnR j; omega)
      rw [hW, natDegree_mul hc.ne_zero h] at hlim
      omega
  refine ⟨fun j k => (R j).coeff k.val, fun i k => (b₀ i).coeff k.val, ?_⟩
  intro i
  simp_rw [denseCertificatePolynomial_of_degree _ (hR _),
    denseCertificatePolynomial_of_degree _ (Or.inl (hb₀ _))]
  rw [← hW]
  unfold W
  ring

variable [DecidableEq K]

/-- Testing a nonzero coordinate in a kernel is precisely a projected
Gaussian solve. It does not confuse nonzero auxiliary slack with a solution. -/
def affineModularKernelHit {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (j : Fin n) : Bool :=
  if h : 0 < n then
    match buildFirstPassKernel M h with
    | none => false
    | some out =>
        (List.finRange (n-out.pivots)).any (fun i => decide (out.nativeColumn i j ≠ 0))
  else false

private theorem affineModular_native_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hn : 0 < n) (out : FirstPassKernel K n) (ok : buildFirstPassKernel A hn = some out)
    (j : Fin (n-out.pivots)) : A.mulVec (out.nativeColumn j) = 0 := by
  have hz : A.mulVec (0 : Fin n → K) = 0 := by simp
  obtain ⟨c,_,hu⟩ := (buildFirstPassKernel_native_exact A hn out ok 0).mp hz
  have hci : c = 0 := (hu 0 (by simp)).symm
  let d₀ : Fin (n-out.pivots) → K := Pi.single j 1
  have he : out.nativeColumn j = ∑ i, d₀ i • out.nativeColumn i := by
    simp [d₀, Pi.single_apply, Finset.sum_ite_eq']
  apply (buildFirstPassKernel_native_exact A hn out ok _).mpr
  refine ⟨d₀, he, ?_⟩
  intro d hd
  have hh : (0 : Fin n → K) = ∑ i, (d - d₀) i • out.nativeColumn i := by
    rw [show (∑ i, (d - d₀) i • out.nativeColumn i) =
      (∑ i, d i • out.nativeColumn i) - (∑ i, d₀ i • out.nativeColumn i) by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib], ← he, ← hd, sub_self]
  have hzero := hu (d - d₀) hh
  rw [hci] at hzero
  exact sub_eq_zero.mp hzero

theorem affineModularKernelHit_exact {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    affineModularKernelHit M j = true ↔ ∃ z, M.mulVec z = 0 ∧ z j ≠ 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  obtain ⟨out,hout⟩ := buildFirstPassKernel_total M hn
  unfold affineModularKernelHit
  rw [dite_eq_left hn, hout, List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨out.nativeColumn i, affineModular_native_mem M hn out hout i, of_decide_eq_true hi⟩
  · rintro ⟨z,hz,hj⟩
    obtain ⟨c,hc,_⟩ := (buildFirstPassKernel_native_exact M hn out hout z).mp hz
    have H : ∃ i, out.nativeColumn i j ≠ 0 := by
      by_contra! h
      apply hj
      rw [hc,Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp [Pi.smul_apply,h i]
    obtain ⟨i,hi⟩ := H
    exact ⟨i,List.mem_finRange i,decide_eq_true hi⟩

omit [DecidableEq K] in
private theorem coeff_mul_denseCertificatePolynomial {r : ℕ} (p : K[X]) (a : Fin r → K) (k : ℕ) :
    (p * denseCertificatePolynomial a).coeff k =
      ∑ e : Fin r, if e.val ≤ k then p.coeff (k-e.val) * a e else 0 := by
  unfold denseCertificatePolynomial
  rw [Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [← C_mul_X_pow_eq_monomial, ← mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs
  · exact mul_comm _ _
  · simp

/-- Bounded field coordinates for reduced multipliers, scalar slack,
and the single homogenizing variable. -/
abbrev AffineModularVars (m q d t : ℕ) :=
  (Fin m × Fin d) ⊕ ((Fin q × Fin t) ⊕ Fin 1)

def affineModularVarIndex (m q d t : ℕ) :
    AffineModularVars m q d t ≃ Fin (m*d+(q*t+1)) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv
    (Equiv.refl (Fin 1))).trans finSumFinEquiv)).trans finSumFinEquiv

/-- One coefficient of X^s times a bounded dense polynomial. -/
def affineModularShift {w : ℕ} (a : Fin w → K) (s k : ℕ) : K :=
  if s ≤ k then denseCertificateRead a (k-s) else 0

def affineModularEntry {q m n w d t s : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K)
    (c : Fin s → K) (i : Fin q) (k : ℕ) : AffineModularVars m q d t → K
  | .inl (j,e) => affineModularShift (G i j) e.val k
  | .inr (.inl (i',e)) => if i=i' then affineModularShift c e.val k else 0
  | .inr (.inr _) => -denseCertificateRead (N i) k

omit [DecidableEq K] in
private theorem affineModularEntry_coeff {q m n w d t s : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K)
    (c : Fin s → K) (x : AffineModularVars m q d t → K) (i : Fin q) (k : ℕ) :
    (∑ j, affineModularEntry G N c i k j * x j) =
      ((∑ j : Fin m, denseCertificatePolynomial (G i j) *
        denseCertificatePolynomial (fun e : Fin d => x (.inl (j,e)))) +
        denseCertificatePolynomial c * denseCertificatePolynomial (fun e : Fin t => x (.inr (.inl (i,e)))) -
        C (x (.inr (.inr 0))) * denseCertificatePolynomial (N i)).coeff k := by
  have H : (∑ j : Fin q, ∑ e : Fin t, if i=j then
        affineModularShift c e.val k * x (.inr (.inl (j,e))) else 0) =
      ∑ e : Fin t, affineModularShift c e.val k * x (.inr (.inl (i,e))) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul, denseCertificatePolynomial_coeff]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, affineModularEntry,
    coeff_mul_denseCertificatePolynomial, ite_mul,zero_mul,Fin.sum_univ_one]
  rw [H]
  simp only [affineModularShift, ite_mul, zero_mul, denseCertificatePolynomial_coeff]
  ring

omit [DecidableEq K] in
private theorem affineModularEntry_zero_above {q m n w d t s : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K)
    (i : Fin q) (k : ℕ) (hk : w+d+n+(s+t)+1 ≤ k)
    (j : AffineModularVars m q d t) : affineModularEntry G N c i k j = 0 := by
  rcases j with ⟨j,e⟩ | (⟨j,e⟩ | j)
  · have H : ¬ k-e.val < w := by have := e.isLt; omega
    simp [affineModularEntry,affineModularShift,denseCertificateRead,H]
  · have H : ¬ k-e.val < s := by have := e.isLt; omega
    simp [affineModularEntry,affineModularShift,denseCertificateRead,H]
  · have H : ¬ k<n := by omega
    simp [affineModularEntry,denseCertificateRead,H]

/-- Row and column enumeration keeps the distinguished target coordinate
separate from all polynomial and scalar slack coordinates. -/
def affineModularRowIndex (q R C : ℕ) :
    (Fin q × Fin R) ⊕ Fin C ≃ Fin (C+q*R) :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin C))).trans finSumFinEquiv).trans finAddFlip

def affineModularColIndex (q R m d t : ℕ) :
    AffineModularVars m q d t ⊕ Fin (q*R) ≃ Fin ((m*d+(q*t+1))+q*R) :=
  (Equiv.sumCongr (affineModularVarIndex m q d t) (Equiv.refl _)).trans finSumFinEquiv

/-- Square zero padding, as in the other checked kernel caller. -/
def affineModularMatrix {q m n w d t s R : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K) :
    Matrix (Fin ((m*d+(q*t+1))+q*R)) (Fin ((m*d+(q*t+1))+q*R)) K :=
  fun i j =>
    match (affineModularRowIndex q R (m*d+(q*t+1))).symm i,
        (affineModularColIndex q R m d t).symm j with
    | .inl (i,k), .inl a => affineModularEntry G N c i k.val a
    | _,_ => 0

/-- Runtime uses only field entries, coefficient shifts, and already
kernel-checked Gaussian elimination. The scalar c is represented densely. -/
def affineModularSpanCheck {q m n w s : ℕ} (d : ℕ)
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K) : Bool :=
  let t := d+w+n+1
  let R := w+d+n+(s+t)+1
  affineModularKernelHit (affineModularMatrix (d := d) (t := t) (R := R) G N c)
    (affineModularColIndex q R m d t (.inl (.inr (.inr 0))))

omit [DecidableEq K] in
private theorem affineModularMatrix_kernel {q m n w d t s R : ℕ}
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K)
    (z : Fin ((m*d+(q*t+1))+q*R) → K) :
    (affineModularMatrix G N c).mulVec z = 0 ↔
      ∀ i (k : Fin R), ∑ j : AffineModularVars m q d t,
        affineModularEntry G N c i k.val j * z (affineModularColIndex q R m d t (.inl j)) = 0 := by
  let A := affineModularMatrix (d := d) (t := t) (R := R) G N c
  let r := affineModularRowIndex q R (m*d+(q*t+1))
  let p := affineModularColIndex q R m d t
  have E (i : (Fin q × Fin R) ⊕ Fin (m*d+(q*t+1))) :
      A.mulVec z (r i) = match i with
        | .inl (i,k) => ∑ j : AffineModularVars m q d t, affineModularEntry G N c i k.val j * z (p (.inl j))
        | .inr _ => 0 := by
    unfold Matrix.mulVec dotProduct
    rw [← p.sum_comp,Fintype.sum_sum_type]
    cases i <;> simp [A,r,p,affineModularMatrix]
  constructor
  · intro h i k
    exact (E (.inl (i,k))).symm.trans (congrFun h _)
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := r.surjective j
    rw [E]
    rcases i with ⟨i,k⟩ | i
    · exact h i k
    · rfl

/-- Actual Gaussian output is equivalent to the bounded lifted quotient
equations, not just to existence of some nonzero slack column. -/
theorem affineModularSpanCheck_equations {q m n w s : ℕ} (d : ℕ)
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K) :
    affineModularSpanCheck d G N c = true ↔
      ∃ (a : Fin m → Fin d → K) (b : Fin q → Fin (d+w+n+1) → K),
        ∀ i, ∑ j : Fin m, denseCertificatePolynomial (G i j) * denseCertificatePolynomial (a j) +
          denseCertificatePolynomial c * denseCertificatePolynomial (b i) =
            denseCertificatePolynomial (N i) := by
  let t := d+w+n+1
  let R := w+d+n+(s+t)+1
  let p := affineModularColIndex q R m d t
  let j₀ := p (.inl (.inr (.inr 0)))
  let M := affineModularMatrix (d := d) (t := t) (R := R) G N c
  change affineModularKernelHit M j₀ = true ↔ _
  rw [affineModularKernelHit_exact]
  constructor
  · rintro ⟨z,hz,hz₀⟩
    let y := (z j₀)⁻¹ • z
    have hy : M.mulVec y = 0 := by
      change M.mulVec ((z j₀)⁻¹ • z) = 0
      rw [Matrix.mulVec_smul,hz,smul_zero]
    have hy₀ : y j₀ = 1 := inv_mul_cancel₀ hz₀
    let x := fun j : AffineModularVars m q d t => y (p (.inl j))
    refine ⟨fun j e => x (.inl (j,e)), fun i e => x (.inr (.inl (i,e))), fun i => ?_⟩
    apply sub_eq_zero.mp
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    have E := affineModularEntry_coeff G N c x i k
    change x (.inr (.inr 0)) = 1 at hy₀
    rw [hy₀, map_one, one_mul] at E
    rw [← E, coeff_zero]
    by_cases hk : k < R
    · exact (affineModularMatrix_kernel G N c y).mp hy i ⟨k,hk⟩
    · apply Finset.sum_eq_zero
      intro a _
      rw [affineModularEntry_zero_above G N c i k (Nat.le_of_not_gt hk),zero_mul]
  · rintro ⟨a,b,h⟩
    let x : AffineModularVars m q d t → K
      | .inl (j,e) => a j e
      | .inr (.inl (i,e)) => b i e
      | .inr (.inr _) => 1
    let y : Fin ((m*d+(q*t+1))+q*R) → K := fun k =>
      match p.symm k with
      | .inl j => x j
      | .inr _ => 0
    have H (j : AffineModularVars m q d t) : y (p (.inl j)) = x j := by simp [y]
    refine ⟨y,(affineModularMatrix_kernel G N c y).mpr (fun i k => ?_), ?_⟩
    · change ∑ j, affineModularEntry G N c i k.val j * y (p (.inl j)) = 0
      simp_rw [H]
      rw [affineModularEntry_coeff]
      change ((∑ j, denseCertificatePolynomial (G i j) * denseCertificatePolynomial (a j)) +
        denseCertificatePolynomial c * denseCertificatePolynomial (b i) -
          C 1 * denseCertificatePolynomial (N i)).coeff k.val = 0
      rw [map_one,one_mul,h,sub_self,coeff_zero]
    · change y (p (.inl _)) ≠ 0
      rw [H]
      exact one_ne_zero

/-- If the generated module contains the whole scalar multiple of the
ambient module, quotient membership is exactly original membership.
No witness matrices for a proposed square basis are inputs. -/
theorem affineModularSpanCheck_exact {q m n w s : ℕ} (d : ℕ)
    (G : Fin q → Fin m → Fin w → K) (N : Fin q → Fin n → K) (c : Fin s → K)
    (hc : (denseCertificatePolynomial c).Monic) (hd : (denseCertificatePolynomial c).natDegree = d)
    (hcspan : ∀ b : Fin q → K[X], ∃ v, denseCertificateMatrix G *ᵥ v =
      (fun i => denseCertificatePolynomial c * b i)) :
    affineModularSpanCheck d G N c = true ↔
      ∃ u, denseCertificateMatrix G *ᵥ u = fun i => denseCertificatePolynomial (N i) := by
  rw [affineModularSpanCheck_equations]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨v,hv⟩ := hcspan (fun i => denseCertificatePolynomial (b i))
    refine ⟨(fun j => denseCertificatePolynomial (a j)) + v, ?_⟩
    rw [Matrix.mulVec_add,hv]
    funext i
    exact h i
  · rintro ⟨u,hu⟩
    exact affineModularSpan_bounded G N _ hc hd u hu

section Actual

variable {F : K[X]} {q m n u v s : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Direct finite-order gate for an ambient numerator, using no chosen
polynomial ideal basis. Every actual Y-multiple of every supplied ideal
generator is constructed as a dense column. -/
def affineModularCorrectedCheck (d : ℕ) (f : Fin v → K)
    (g : Fin m → Fin q → Fin u → K) (N : Fin q → Fin n → K) (c : Fin s → K) : Bool :=
  affineModularSpanCheck d (fun i (j : Fin (m*q)) =>
    denseAffineFoldPresentation (w := u+v) f g i (finProdFinEquiv.symm j)) N c

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

theorem affineModularCorrectedCheck_exact (D : P →₀ ℤ) (d : ℕ)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin m → Fin q → Fin u → K)
    (hg : denseAffinePacketSpan ζ hz hq hF g = correctedAffineIdeal D)
    (N : Fin q → Fin n → K) (c : Fin s → K)
    (hc : denseCertificatePolynomial c = affineBaseDenominator (correctedAffineExponent D))
    (hd : (denseCertificatePolynomial c).natDegree = d) :
    affineModularCorrectedCheck d f g N c = true ↔
      affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N) ∈ correctedAffineIdeal D := by
  let G₀ := denseAffineFoldPresentation (w := u+v) f g
  let e : Fin m × Fin q ≃ Fin (m*q) := finProdFinEquiv
  let G := fun i j => G₀ i (e.symm j)
  let b := affineMonomialBasis ζ hz hq hF
  have Eflat (x : Fin (m*q) → K[X]) :
      denseCertificateMatrix G *ᵥ x = denseCertificateMatrix G₀ *ᵥ (x ∘ e) := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp]
    simp [G,denseCertificateMatrix]
  have E (a : B) : a ∈ correctedAffineIdeal D ↔
      ∃ x, denseCertificateMatrix G *ᵥ x = b.equivFun a := by
    have H₀ : a ∈ correctedAffineIdeal D ↔
        ∃ x, denseCertificateMatrix G₀ *ᵥ x = b.equivFun a := by
      have hEq : denseCertificateMatrix G₀ = affinePresentationMatrix F q (fun j => denseAffineRawPolynomial (g j)) :=
        denseAffineFoldPresentation_eq ζ hz hq hF f hf le_rfl g
      rw [hEq]
      exact affinePresentationMatrix_membership ζ hz hq hF _ _ hg a
    rw [H₀]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x ∘ e.symm, ?_⟩
      rw [Eflat]
      simpa [Function.comp_def] using hx
    · rintro ⟨x,hx⟩
      exact ⟨x ∘ e,(Eflat x).symm.trans hx⟩
  have H (x : Fin q → K[X]) : ∃ u, denseCertificateMatrix G *ᵥ u =
      fun i => denseCertificatePolynomial c * x i := by
    let a := b.equivFun.symm x
    have H₀ : denseCertificatePolynomial c • a ∈ correctedAffineIdeal D := by
      rw [Algebra.smul_def,hc]
      exact effectiveAffineIdeal_scalar_mul_mem (correctedAffineExponent D) a
    obtain ⟨u,hu⟩ := (E _).mp H₀
    refine ⟨u,hu.trans ?_⟩
    rw [LinearEquiv.map_smul,b.equivFun.apply_symm_apply]
    rfl
  change affineModularSpanCheck d G N c = true ↔ _
  rw [affineModularSpanCheck_exact _ _ _ _ (hc ▸ affineBaseDenominator_monic _) hd H, E]
  have En : b.equivFun (affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N)) =
      fun i => denseCertificatePolynomial (N i) := by
    funext i
    change b.repr (affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N)) i = _
    rw [denseAffineRawPolynomial_value,b.repr_sum_self]
  rw [En]

noncomputable def affineModularFraction (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) (D : P →₀ ℤ) (N : Fin q → Fin n → K) : L :=
  algebraMap B L (affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N)) /
    affineClearingValue D

/-- The gate checks the signed finite orders of the exact selected
numerator over the exact existing denominator, including the zero case.
The infinity solver and cost budget are separate. -/
theorem affineModularCorrectedCheck_finiteOrders (D : P →₀ ℤ) (d : ℕ)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin m → Fin q → Fin u → K)
    (hg : denseAffinePacketSpan ζ hz hq hF g = correctedAffineIdeal D)
    (N : Fin q → Fin n → K) (c : Fin s → K)
    (hc : denseCertificatePolynomial c = affineBaseDenominator (correctedAffineExponent D))
    (hd : (denseCertificatePolynomial c).natDegree = d) :
    let a := affineModularFraction ζ hz hq hF D N
    affineModularCorrectedCheck d f g N c = true ↔
      a = 0 ∨ ∀ p, D p ≤ coverAffinePrincipalCoeff F q a p := by
  dsimp only
  rw [affineModularCorrectedCheck_exact ζ hz hq hF D d f hf g hg N c hc hd,
    correctedAffineIdeal_fraction_iff]
  let a := affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N)
  constructor
  · intro h
    exact ⟨a,h,rfl⟩
  · rintro ⟨b,hb,h⟩
    change algebraMap B L a / affineClearingValue D = algebraMap B L b / affineClearingValue D at h
    have he := (div_left_inj₀ (affineClearingValue_ne_zero D)).mp h
    change a ∈ correctedAffineIdeal D
    rw [IsIntegralClosure.algebraMap_injective B K[X] L he]
    exact hb

/-- Consume the literal dense multiplication stage, but do not require
a proposed square basis, even for this new corrected prime-power
product. Here e already accounts for the multiplicities accumulated
before multiplying by the last authentic prime. -/
theorem affineModularPrimeProductCheck_exact {r : ℕ} (D : P →₀ ℤ) (e : P →₀ ℕ) (p : P)
    (he : e + Finsupp.single p 1 = correctedAffineExponent D) (d : ℕ)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (a : Fin q → Fin q → Fin r → K) (g : Fin m → Fin q → Fin u → K)
    (ha : denseAffinePacketSpan ζ hz hq hF a = effectiveAffineIdeal e)
    (hg : denseAffinePacketSpan ζ hz hq hF g = p.asIdeal)
    (N : Fin q → Fin n → K) (c : Fin s → K)
    (hc : denseCertificatePolynomial c = affineBaseDenominator (correctedAffineExponent D))
    (hd : (denseCertificatePolynomial c).natDegree = d) :
    affineModularCorrectedCheck d f (denseAffinePrimeStageGenerators (w := r+(u+v)) f a g) N c = true ↔
      affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial N) ∈ correctedAffineIdeal D := by
  apply affineModularCorrectedCheck_exact ζ hz hq hF D d f hf _ _ N c hc hd
  rw [denseAffinePrimeStageGenerators_span ζ hz hq hF f hf le_rfl, ha, hg, correctedAffineIdeal,
    ← he, effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_single_exponent,pow_one]

end Actual

end PrimeFieldFactorization.RiemannRoch
