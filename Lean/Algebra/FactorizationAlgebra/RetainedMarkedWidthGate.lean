module

public import FactorizationAlgebra.RetainedDenseBranchCRT
public import FactorizationAlgebra.RetainedNormCRTConverse
public import FactorizationAlgebra.RetainedMarkedPostFirstNative

/-! Reject pooling unlike width profiles by an authenticated split of the
original mark polynomial. Widths are compared as naturals, before any
field encoding. The uniform reply carries the common exact profile. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
namespace MarkedWidthGate

variable {K : Type} [Field K] [DecidableEq K]
variable {Marks I : Type} [Fintype Marks] [DecidableEq Marks]
variable [Fintype I] {v : ℕ}

def sameProfile (width : Marks → I → ℕ) (start j : Marks) : Prop :=
  ∀ i, width j i = width start i

instance (width : Marks → I → ℕ) (start j : Marks) :
    Decidable (sameProfile width start j) :=
  inferInstanceAs (Decidable (∀ i, width j i = width start i))

def indicator (width : Marks → I → ℕ) (start j : Marks) : K :=
  if sameProfile width start j then 0 else 1

def denseIndicator (f : DenseMaskRow K v) (tp : Marks → K)
    (width : Marks → I → ℕ) (start : Marks) : Option (DenseMaskRow K v) :=
  (denseBranchCRTAssemble f tp
    (fun j (_ : Unit) (_ : Unit) => some (indicator width start j))).map
      (fun a => a () ())

noncomputable section

inductive Reply (K I : Type) [Semiring K] where
  | uniform (width : I → ℕ)
  | split (indicator left right : K[X])

def run (f : DenseMaskRow K v) (tp : Marks → K) (width : Marks → I → ℕ)
    (start : Marks) : Option (Reply K I) :=
  if ∀ j, sameProfile width start j then some (.uniform (width start))
  else
    (denseIndicator f tp width start).bind fun a =>
      let w := denseCertificatePolynomial a
      match markedGuard (denseCertificatePolynomial f) w with
      | .mixed left right => some (.split w left right)
      | _ => none

theorem denseIndicator_exact {F : K[X]} (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (hv : 1 < v) (hm : F.Monic)
    (hs : F.Separable) (tp : Marks → K) (hprod : F = ∏ j, (X - C (tp j)))
    (width : Marks → I → ℕ) (start : Marks) :
    ∃ a : DenseMaskRow K v, denseIndicator f tp width start = some a ∧
      ∀ j, (denseCertificatePolynomial a).eval (tp j) = indicator width start j := by
  obtain ⟨a, ha, he⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod
    (fun j (_ : Unit) (_ : Unit) => some (indicator width start j))
    (fun j (_ : Unit) (_ : Unit) => indicator width start j) (fun _ _ _ => rfl)
  have hinj : Function.Injective tp :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  refine ⟨a () (), by simp [denseIndicator, ha], fun j => ?_⟩
  rw [he () ()]
  exact normCRT_assemble_eval F tp hprod hinj (indicator width start) j

def Exact (F : K[X]) (tp : Marks → K) (width : Marks → I → ℕ)
    (start : Marks) : Reply K I → Prop
  | .uniform common => common = width start ∧ ∀ j, width j = common
  | .split a g c => MarkedOriginalSplit F a g c ∧
      (∀ j, g.eval (tp j) = 0 ↔ width j = width start) ∧
      (∀ j, c.eval (tp j) = 0 ↔ width j ≠ width start)

theorem run_exact {F : K[X]} (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (hv : 1 < v) (hm : F.Monic)
    (hsp : F.Splits) (hs : F.Separable) (tp : Marks → K)
    (hprod : F = ∏ j, (X - C (tp j))) (width : Marks → I → ℕ) (start : Marks) :
    ∃ out, run f tp width start = some out ∧ Exact F tp width start out := by
  by_cases hu : ∀ j, sameProfile width start j
  · exact ⟨.uniform (width start), by simp [run, hu], rfl,
      fun j => funext (hu j)⟩
  · obtain ⟨a, ha, he⟩ := denseIndicator_exact f hf hv hm hs tp hprod width start
    let w := denseCertificatePolynomial a
    have hz : w.eval (tp start) = 0 := by
      change (denseCertificatePolynomial a).eval (tp start) = 0
      rw [he]
      simp [indicator, sameProfile]
    have hn : ∃ j, ¬ sameProfile width start j := not_forall.mp hu
    obtain ⟨j, hj⟩ := hn
    have h1 : w.eval (tp j) = 1 := by
      change (denseCertificatePolynomial a).eval (tp j) = 1
      rw [he, indicator, ite_eq_right hj]
    have hr (m : Marks) : F.eval (tp m) = 0 :=
      (dvd_iff_isRoot.mp
        (hprod.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ m)))
    have E := markedGuard_exact (a := w) hm hsp hs
    have hlabel (m : Marks) : w.eval (tp m) = 0 ↔ width m = width start := by
      change (denseCertificatePolynomial a).eval (tp m) = 0 ↔ _
      rw [he, indicator]
      by_cases h : sameProfile width start m
      · simp [h, funext h]
      · have hh : width m ≠ width start := fun e => h (congrFun e)
        simp [h, hh]
    cases hg : markedGuard F w with
    | zero =>
      rw [hg] at E
      exact False.elim (one_ne_zero (h1.symm.trans (E (tp j) (hr j))))
    | unit inverse =>
      rw [hg] at E
      exact False.elim ((E (tp start) (hr start)).1 hz)
    | mixed left right =>
      rw [hg] at E
      refine ⟨.split w left right, ?_, E, ?_, ?_⟩
      · simp [run, hu, ha, hf, w, hg]
      · intro m
        exact (E.2.2.2.1 (tp m) (hr m)).trans (hlabel m)
      · intro m
        exact (E.2.2.2.2.1 (tp m) (hr m)).trans (not_congr (hlabel m))

end
end MarkedWidthGate
end PrimeFieldFactorization.RiemannRoch
