module

public import FactorizationAlgebra.RetainedIssuedPowerSplit
public import FactorizationAlgebra.RetainedFirstAlternateF7SecondN4
public import RetainedSealedOrbitReadF7

/-! A bounded failure control on the F7 cubic chart, and an independent
no-failure result on the actual owner-zero sealed word. The failure
target is supplied, not issued by an initialized owner run. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization
namespace PrimeFieldFactorization.RiemannRoch.IssuedPowerSplitF7
open IssuedPowerSplit FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open FinishedFieldHandoff (Finished)

local instance powerSplitSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "φ" => denseCertificatePolynomial

def cover : DenseMaskRow k 4 := fun i => (#v[0,6,0,1] : Vector k 4)[i.val]
def failure : DenseMaskRow k 4 := fun i => (#v[0,6,6,5] : Vector k 4)[i.val]
def reader : PrimeFieldScalarReader (K := k) 7 := ⟨id,by intro x; simp⟩

private theorem cover_exact : φ cover = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [cover,F,← C_mul_X_pow_eq_monomial,show (6:k) = -1 by decide]
  ring

theorem control_geometry :
    φ failure = C 5 * X * (X-C 5)^2 ∧
      (φ failure).eval 0 = 0 ∧ (φ cover).eval 5 = (1:k)^3 ∧
      (φ failure).eval 1 = 3 ∧ (φ failure).eval (-1) = 2 := by
  have hf : φ failure = C 5 * X * (X-C 5)^2 := by
    have hexp : (X-C (5:k))^2 = X^2 + C 4 * X + C 4 := by
      have hh : (-2:k)*5 = 4 := by decide
      have hj : (5:k)^2 = 4 := by decide
      calc
        _ = X^2 + C ((-2:k)*5) * X + C ((5:k)^2) := by
          simp only [map_mul,map_pow,map_ofNat,map_neg]
          ring
        _ = _ := by rw [hh,hj]
    have hprod : C (5:k) * X * (X^2 + C 4 * X + C 4) =
        C 5 * X^3 + C 6 * X^2 + C 6 * X := by
      have hm54 : C (5:k) * C 4 = C 6 := by
        rw [← map_mul,show (5:k)*4 = 6 by decide]
      calc
        C (5:k) * X * (X^2 + C 4 * X + C 4) =
          C 5 * X^3 + (C 5 * C 4) * X^2 + (C 5 * C 4) * X := by ring
        _ = C 5 * X^3 + C 6 * X^2 + C 6 * X := by simp only [hm54]
    rw [hexp,hprod]
    unfold denseCertificatePolynomial
    rw [Fin.sum_univ_four]
    simp [failure,← C_mul_X_pow_eq_monomial]
    ring
  refine ⟨hf,?_,?_,?_,?_⟩
  · rw [hf]
    simp
  · rw [cover_exact]
    simp only [F,eval_sub,eval_X,eval_pow]
    decide +kernel
  · rw [hf]
    simp only [eval_sub,eval_X,eval_pow,eval_mul,eval_C]
    decide +kernel
  · rw [hf]
    simp only [eval_sub,eval_X,eval_pow,eval_mul,eval_C]
    decide +kernel

/-- Bounded quotient arithmetic computes the literal residual
X²+2X from the supplied ramified target. -/
theorem literal_residual :
    Vector.ofFn (residual cover 3 7 3 failure) = (#v[0,2,1] : Vector k 3) := by
  decide +kernel

/-- One actual working gcd and quotient, read in native order. -/
theorem literal_split :
    (native reader cover 7 3 failure).map (fun r => (Vector.ofFn r.1,Vector.ofFn r.2)) =
      some ((#v[0,1,0,0] : Vector k 4),(#v[6,0,1,0] : Vector k 4)) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
/-- The actual previous seal and its exact handoff are retained.
The guard does not split this emitted F7 word. This is the identity
field control of the previous fixture, not a scheduled field run. -/
theorem emitted_no_failure :
    ∃ (w : (Fin 3 × Fin 3) → ℕ)
      (data : MountedFirstShared.Received k 2 4 F w (MountedOwnerSeal.shift 2 1))
      (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w),
      MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
      ∃ out target, FinishedFieldHandoff.advance (RingHom.id k) (by decide : 1 < 3) cell.2 =
        some (out,0,target) ∧ native reader cover 7 3 target = none := by
  obtain ⟨_,_,w,data,cell,_,hSeal,_,_,_,out,target,hRun,_,_,_,hTarget,_⟩ :=
    SealedOrbitReadF7.first_actual_orbit_read
  refine ⟨w,data,cell,hSeal,out,target,hRun,?_⟩
  have he : algebraMap k k = RingHom.id k := Subsingleton.elim _ _
  have hMap : F.map (algebraMap k k) = F := by rw [he,map_id]
  have hAll (x : k) (hx : (F.map (algebraMap k k)).IsRoot x) : Pass 3 target x := by
    rw [hMap,IsRoot.def,F_prod,eval_prod] at hx
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx
    have hi' : x = tp i := by simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hi
    rw [hi',Pass,hTarget,alternateNextNormPolynomial_marks]
    right
    fin_cases i <;> first | exact ⟨1,by decide +kernel⟩ | exact ⟨6,by decide +kernel⟩
  have HH := (native_exact reader cover F (cover_exact.trans hMap.symm) hm hsplit hsep
    (by rw [hd]; decide) (by decide : 0 < 3) (by decide : 3 ∣ Fintype.card k-1) target
    ⟨0,hMap.symm ▸ ht,hAll _ (hMap.symm ▸ ht)⟩).1.mpr hAll
  exact HH

end PrimeFieldFactorization.RiemannRoch.IssuedPowerSplitF7
