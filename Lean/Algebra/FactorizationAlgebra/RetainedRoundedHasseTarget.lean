module

public import FactorizationAlgebra.RetainedValuationPackets

/-! Read the selected-branch normalization at the marked order
directly from the finite orbit coefficient vector. No quotient by
the marked linear polynomial is computed or stored. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K]
local notation "φ" => denseCertificatePolynomial

/-- Literal coefficient read from the reference polynomial to
its dense row, with the original degree and no normalization. -/
def roundedHasseDense (p : K[X]) : DenseMaskRow K (p.natDegree+1) :=
  denseMaskFreeze fun i => p.coeff i.val

theorem roundedHasseDense_exact (p : K[X]) : φ (roundedHasseDense p) = p := by
  ext i
  rw [denseCertificatePolynomial_coeff]
  by_cases hi : i < p.natDegree+1
  · simp [roundedHasseDense,denseCertificateRead,hi]
  · have H : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [denseCertificateRead,hi,H]

/-- At the original mark, read the first Hasse coefficient of F and
the indicated Hasse coefficient of the already acquired orbit row.
Refuse on a zero central coefficient; otherwise scale each stored
coefficient of the same orbit row. -/
def readRoundedHasseTarget [DecidableEq K] {u v : ℕ}
    (f : DenseMaskRow K u) (g : DenseMaskRow K v) (t : K) (r : ℕ) :
    Option (DenseMaskRow K v) :=
  let a := denseMarkedHasse f t 1
  let b := denseMarkedHasse g t r
  if b = 0 then none
  else some (denseMaskFreeze fun j => (a^r/b) * g j)

theorem roundedHasseTarget_scale_exact {v : ℕ} (g : DenseMaskRow K v) (a : K) :
    φ (denseMaskFreeze fun j => a*g j) = C a * φ g := by
  ext n
  rw [denseCertificatePolynomial_coeff,coeff_C_mul,denseCertificatePolynomial_coeff]
  by_cases hn : n < v
  · simp [denseCertificateRead,hn]
  · simp [denseCertificateRead,hn]

/-- The r-th Hasse coefficient of an unpadded orbit row is the
original marked unit times its normalization scalar. All smaller
coefficients vanish, including when r is the actual zero remainder. -/
theorem roundedHasseTarget_central {v : ℕ} (g : DenseMaskRow K v)
    (t k : K) (j : K[X]) (r : ℕ)
    (hg : φ g = C k * j * (X-C t)^r) :
    denseMarkedHasse g t r = k*j.eval t ∧
      ∀ s < r, denseMarkedHasse g t s = 0 := by
  have H (s : ℕ) :
      denseMarkedHasse g t s = ((C k * j.taylor t) * X^r).coeff s := by
    rw [denseMarkedHasse_exact,hg,taylor_mul,taylor_mul,taylor_C,taylor_pow,taylor_X_sub_C]
  refine ⟨?_,?_⟩
  · rw [H,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_C_mul,taylor_coeff_zero]
  · intro s hs
    rw [H,coeff_mul_X_pow',ite_eq_right (not_le_of_gt hs)]

theorem roundedHasseTarget_derivative {u : ℕ} (f : DenseMaskRow K u)
    (F : K[X]) (hf : φ f = F) (t : K) :
    denseMarkedHasse f t 1 = F.derivative.eval t := by
  rw [denseMarkedHasse_exact,hf,taylor_coeff_one]

/-- A nonzero marked unit makes the guarded coefficient read succeed.
The arbitrary scalar k relating the row to the divisor word cancels
exactly; the marked polynomial is never divided out. -/
theorem readRoundedHasseTarget_exact [DecidableEq K] {u v : ℕ}
    (f : DenseMaskRow K u) (g : DenseMaskRow K v) (F : K[X]) (hf : φ f = F)
    (t k : K) (j : K[X]) (r : ℕ) (hg : φ g = C k*j*(X-C t)^r)
    (hk : k ≠ 0) (hj : j.eval t ≠ 0) :
    denseMarkedHasse g t r = k*j.eval t ∧ denseMarkedHasse g t r ≠ 0 ∧
      ∃ s : DenseMaskRow K v, readRoundedHasseTarget f g t r = some s ∧
        φ s = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r := by
  have h := (roundedHasseTarget_central g t k j r hg).1
  have hb : denseMarkedHasse g t r ≠ 0 := h ▸ mul_ne_zero hk hj
  let a := F.derivative.eval t ^ r/(k*j.eval t)
  let s := denseMaskFreeze fun n => a*g n
  refine ⟨h,hb,s,?_,?_⟩
  · unfold readRoundedHasseTarget
    rw [ite_eq_right hb,roundedHasseTarget_derivative f F hf t,h]
  · change φ (denseMaskFreeze fun n => a*g n) = _
    rw [roundedHasseTarget_scale_exact,hg]
    have H : a*k = F.derivative.eval t^r/j.eval t := by
      dsimp only [a]
      field_simp [hk,hj]
    calc
      _ = C (a*k)*j*(X-C t)^r := by rw [map_mul]; ring
      _ = _ := by rw [H]

end PrimeFieldFactorization.RiemannRoch
