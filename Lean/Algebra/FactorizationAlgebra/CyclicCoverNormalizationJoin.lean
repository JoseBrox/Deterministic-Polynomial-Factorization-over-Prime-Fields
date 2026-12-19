module

public import FactorizationAlgebra.CyclicCoverNormalization
public import FactorizationAlgebra.RamificationValuation
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks

open Polynomial
open FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization

variable {K : Type*} [Field K]

theorem normalize_cyclic_reply_rows (F : K[X]) (q : ℕ) (hq : q ≠ 0) (t : K)
    (hp : (0 : K) ^ q = F.eval t) (ht : F.eval t = 0)
    (hs : F.derivative.eval t ≠ 0) (A B : Fin q → K[X])
    (D : ℕ) (hD : ∀ j, (A j).natDegree < D ∧ (B j).natDegree < D)
    (a b : ℕ × Fin q) (ha : a.1 < D) (hb : b.1 < D)
    (hAz : ∀ k < D, ∀ j : Fin q, q*k+j.val < q*a.1+a.2.val →
      (Polynomial.taylor t (A j)).coeff k = 0)
    (hBz : ∀ k < D, ∀ j : Fin q, q*k+j.val < q*b.1+b.2.val →
      (Polynomial.taylor t (B j)).coeff k = 0)
    (hAn : (Polynomial.taylor t (A a.2)).coeff a.1 ≠ 0)
    (hBn : (Polynomial.taylor t (B b.2)).coeff b.1 ≠ 0) :
    let f := (evalPoint F q t 0 hp).toRingHom
    let R := MarkLocal f
    let l := algebraMap (Chart F q) R
    let y := l (yCoord F q)
    ∀ [IsDomain R], y ≠ 0 →
      let e := algebraMap R (FractionRing R)
      ∃ (N : Chart F q) (M : markDenominators f),
        localResidue f (IsLocalization.mk' R N M) ≠ 0 ∧ e (IsLocalization.mk' R N M) =
          (e (l (AdjoinRoot.mk _ (cyclicReplyPolynomial A))) /
            e (l (AdjoinRoot.mk _ (cyclicReplyPolynomial B)))) /
              e y ^ (((q*a.1+a.2.val : ℕ) : ℤ) - ((q*b.1+b.2.val : ℕ) : ℤ)) := by
  dsimp only
  intro inst hy
  let R := MarkLocal (evalPoint F q t 0 hp).toRingHom
  let e := algebraMap R (FractionRing R)
  have he := IsFractionRing.injective R (FractionRing R)
  obtain ⟨u, hAu, hu⟩ :=
    ramification_actual_chart_unit F q hq t hp ht hs A D (fun j => (hD j).1) a ha hAz hAn hy
  obtain ⟨v, hBv, hv⟩ :=
    ramification_actual_chart_unit F q hq t hp ht hs B D (fun j => (hD j).2) b hb hBz hBn hy
  have heY : e (algebraMap (Chart F q) _ (yCoord F q)) ≠ 0 :=
    fun h => hy (he (h.trans e.map_zero.symm))
  obtain ⟨N,M,hN,hEq,_⟩ :=
    finite_order_fraction_normalization _ e heY he hu hv hAu hBv
  exact ⟨N,M,by rw [localResidue_fraction]; exact div_ne_zero hN M.2, hEq⟩

end FactorizationAlgebra.CyclicCoverMarks

