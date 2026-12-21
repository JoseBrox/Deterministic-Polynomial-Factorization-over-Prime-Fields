module

import FactorizationAlgebra.RetainedFirstMarkInterleave
import Mathlib.Algebra.Field.ZMod

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch

namespace FirstMarkInterleaveF7Smoke

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev k := ZMod 7
private abbrev J := Fin (2+1)
private def tp : Fin 3 → k := ![1,0,2]
private noncomputable def F : k[X] := X * (X-C 1) * (X-C 2)
private theorem hprod : F = ∏ j, (X-C (tp j)) := by
  rw [Fin.prod_univ_three]
  change X*(X-C 1)*(X-C 2) = (X-C (1:k))*(X-C 0)*(X-C 2)
  simp only [map_zero,sub_zero]
  ring
private theorem hsep : F.Separable := by
  rw [hprod]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr (by decide : Function.Injective tp)
private theorem ht : F.IsRoot (1 : k) := by change F.eval 1 = 0; simp [F]
private theorem hder : F.derivative.eval 1 = (6 : k) := by
  rw [show (6:k) = -1 by decide]
  norm_num [F,derivative_mul]
private theorem hp : (2+1).Prime := by decide
private theorem hz : IsPrimitiveRoot (2:k) (2+1) :=
  have : Fact (Nat.Prime (2+1)) := ⟨hp⟩
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
private theorem hirr : Irreducible (coverKummerPolynomial F (2+1)) :=
  cover_kummer_irreducible F hp 1 ht (by rw [hder]; decide)
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hirr⟩

private def rootPortFn (x : k) : Option k := if x = 1 then some 1 else if x = 6 then some 6 else none
private def port : RetainedScalarRootPort k (2+1) := ⟨rootPortFn,by decide,by decide⟩
private def roots : Vector k 3 := #v[1,1,6]
private theorem hr : runFirstMarkRootTable port (F.derivative.eval 1) 1 tp = some roots := by
  apply (firstMarkRootTable_exact _ _ _ _ _).mpr
  rw [hder]
  intro i
  fin_cases i <;> decide

private abbrev s : J := 2
private abbrev Off := {i : Fin 3 // tp i ≠ (1:k)}
private noncomputable def z (a : k) (b r : J) : k[X] :=
  if r = s then if b.val = 0 then C 3 else if b.val = 1 then X-C 1 else C a else 0
private noncomputable def H (a : k) : k[X] := firstMarkInterleave 1 (F.derivative.eval 1) s (fun b => z a b s)
private noncomputable def D : k[X] := firstMarkOffFactor tp 1 roots 2 s
private def θ (i : Off × Fin s.val) : k := firstMarkOffPoint tp 1 roots 2 s i

private theorem H_eq (a : k) : H a = X^7 + C ((6:k)*a)*X^5 + C 4*X^3 := by
  unfold H firstMarkInterleave
  have hInv : (6:k)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hder,hInv,Fin.sum_univ_three]
  have h₀ : firstMarkInterleaveNumerator (1:k) s (0:J) (z a 0 s) = (X-C 1)*C 3 := by
    simp [firstMarkInterleaveNumerator,z,s]
  have h₁ : firstMarkInterleaveNumerator (1:k) s (1:J) (z a 1 s) = (X-C 1)*(X-C 1) := by
    simp [firstMarkInterleaveNumerator,z,s]
  have h₂ : firstMarkInterleaveNumerator (1:k) s (2:J) (z a 2 s) = (X-C 1)*C a := by
    simp [firstMarkInterleaveNumerator,z,s]
  rw [h₀,h₁,h₂]
  have hc : (6:k)*6 = 1 := by decide
  have hd : (6:k)*3 = 4 := by decide
  simp only [mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_mul]
  calc
    _ = C ((6:k)*6)*X^7 + C ((6:k)*a)*X^5 + C ((6:k)*3)*X^3 := by
      simp only [map_mul]
      change C 6 * X^3 * C 3 + X * (C 6 * X^3 * (C 6 * X^3)) +
        X^2 * (C 6 * X^3 * C a) = C 6 * C 6 * X^7 + C 6 * C a * X^5 + C 6 * C 3 * X^3
      ring
    _ = _ := by simp only [hc,hd,map_one,one_mul]

example : H 5 = X^7 + C 2*X^5 + C 4*X^3 := by
  rw [H_eq,show (6:k)*5 = 2 by decide]

private theorem hhit : ∀ i : Off × Fin s.val, (H 5).eval (θ i) = 0 := by
  rintro ⟨⟨i,hi⟩,j⟩
  rw [H_eq,show (6:k)*5 = 2 by decide]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
  fin_cases i
  · exact (hi rfl).elim
  · fin_cases j
    · have h : θ (⟨⟨1,by decide⟩,hi⟩,⟨0,by decide⟩) = 1 := by
        change (1:k) * 2^0 = 1
        decide
      rw [h]
      decide
    · have h : θ (⟨⟨1,by decide⟩,hi⟩,⟨1,by decide⟩) = 2 := by
        change (1:k) * 2^1 = 2
        decide
      rw [h]
      decide
  · fin_cases j
    · have h : θ (⟨⟨2,by decide⟩,hi⟩,⟨0,by decide⟩) = 6 := by
        change (6:k) * 2^0 = 6
        decide
      rw [h]
      decide
    · have h : θ (⟨⟨2,by decide⟩,hi⟩,⟨1,by decide⟩) = 5 := by
        change (6:k) * 2^1 = 5
        decide
      rw [h]
      decide

private def i₀ : Off × Fin s.val := (⟨1,by decide⟩,⟨0,by decide⟩)
private theorem hmiss : (H 6).eval (θ i₀) ≠ 0 := by
  rw [H_eq,show (6:k)*6 = 1 by decide]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
  change (1:k)^7 + 1*1^5 + 4*1^3 ≠ 0
  decide

private theorem cert (a : k) : (∀ i : Off × Fin s.val, (H a).eval (θ i) = 0) ↔ D ∣ H a :=
  firstMarkInterleave_dvd_iff θ
    (firstMarkOffPoint_injective tp 1 roots 2 hsep ht hz port hprod hr s)
    (firstMarkOffPoint_ne_zero tp 1 roots 2 hsep ht hz port hprod hr s) 1 _ s _

example : D ∣ H 5 ∧ ¬ D ∣ H 6 := ⟨(cert 5).mp hhit,fun h => hmiss ((cert 6).mpr h i₀)⟩

private def actualWraps (a : k) : Prop := ∀ i : Off × Fin s.val,
  let src := firstMarkSourceOfReturnedTable hsep 1 ht port tp hprod roots hr i.1.val
  letI : Fact (Irreducible (branchLocalEquation F (2+1) (tp i.1.val))) :=
    ⟨branchLocal_irreducible F hp _ hsep src.isRoot⟩
  ∃ A : PowerSeries k,
    branchNorm_weightColumn F (2+1) (tp i.1.val) 2 hz.pow_eq_one (branchSourceScale hp hsep src)
      (firstMarkInterleaveRawSection 1 (z a)) s ⟨i.2.val,i.2.isLt.trans s.isLt⟩ /
        branchRatFuncMap (tp i.1.val) (coverRadicand F) = infinityPS A

private theorem wrapCert (a : k) : actualWraps a ↔ D ∣ H a :=
  firstMarkInterleave_off_wrap_iff tp 1 roots 2 hsep ht hz port hprod hr hp s (z a)

-- Real local wraps, not just roots of an artificial comparison
-- polynomial. Changing the last raw coefficient 5→6 fails.
example : actualWraps 5 ∧ ¬ actualWraps 6 := by
  exact ⟨(wrapCert 5).mpr ((cert 5).mp hhit),fun h => hmiss ((cert 6).mpr ((wrapCert 6).mp h) i₀)⟩

end FirstMarkInterleaveF7Smoke
