module

public import FactorizationAlgebra.RetainedFirstNativePhase
public import FactorizationAlgebra.RetainedScheduledField

/-! The exact F5 source X³−X on the e=2 first window. Its prescribed
coefficient field has 25 elements. Values are kernel proofs about the
same bounded pair words, not an interpreter run of field acquisition,
mounting the leading rows, or solving the old N4 system. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FirstNativePhaseF5

open FirstNativePhase
open FactorizationAlgebra.CyclicCoverMarks
open LevelPairWindow (windowDegree depth)

local instance nativePhaseFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance nativePhaseThree : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev k := ZMod 5
abbrev E := ScheduledField.At 5 3 2
local notation "ι" => algebraMap k E
local notation "φ" => denseCertificatePolynomial

theorem exact_order : orderOf (5 : ZMod 3) = 2 := by
  exact orderOf_eq_prime (by decide) (by decide)

theorem exact_exponent : exponent 5 3 = 3 := by decide +kernel

theorem exact_window : windowDegree 5 3 2 = 2 := by
  unfold windowDegree
  rw [show ((5 : ℕ) : ZMod 3) = (5 : ZMod 3) from rfl,exact_order]
  decide

theorem exact_rank : Module.finrank k E = 2 := by
  rw [ScheduledField.finrank_at (q := 3) (by decide) (by decide),exact_window]

noncomputable local instance nativePhaseFintype : Fintype E := Fintype.ofFinite E
noncomputable local instance nativePhaseDecEq : DecidableEq E := Classical.decEq E

theorem exact_card : Fintype.card E = 25 := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (GaloisField 5 (windowDegree 5 3 2)) = 25
  rw [exact_window]
  exact GaloisField.card 5 (n := 2) (by decide)

theorem deck_exists : ∃ ζ : E, IsPrimitiveRoot ζ 3 := by
  have H : 3 ∣ Fintype.card Eˣ := by rw [Fintype.card_units,exact_card]; decide
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card 3 H
  exact ⟨(a : E),IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans ha)⟩

noncomputable def G : k[X] := X^3-X
noncomputable def F : E[X] := G.map ι
noncomputable def f : DenseMaskRow E 4 := ![0,-1,0,1]

theorem f_exact : φ f = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [f,F,G,← C_mul_X_pow_eq_monomial]
  ring

theorem hmonic : F.Monic := by
  unfold F G
  exact ((monic_X_pow 3).sub_of_left (by simp)).map ι

theorem hdeg : 1 < F.natDegree := by
  rw [F,natDegree_map,G,natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  decide

theorem root_zero : F.IsRoot (0 : E) := by
  change F.eval 0 = 0
  simp [F,G]

theorem root_one : F.IsRoot (1 : E) := by
  change F.eval 1 = 0
  simp [F,G]

theorem native_away : firstMarkBranchResidue F (1 : E) 0 = 3 := by
  have H : firstMarkBranchResidue F (ι (1:k)) (ι (0:k)) =
      ι (if (0:k) = 1 then 1 else G.derivative.eval 1 * (0-1)) :=
    native_residue ι (show G.map ι = F from rfl) 1 0
  have hD : G.derivative.eval 1 = (2:k) := by norm_num [G,derivative_pow]
  rw [hD,ite_eq_right (by decide : (0:k) ≠ 1)] at H
  have h : (2:k)*(0-1) = 3 := by decide
  simpa only [h,map_one,map_zero,map_ofNat] using H

noncomputable def read (u : E) (hu : F.IsRoot u) (ζ : E) : E × E :=
  let O := fibre f f_exact hmonic hdeg (1:E) u root_one hu
  let a := mount (n := 2) f 5 25 F.natDegree (F.map (AdjoinRoot.of F)).natDegree 1 ζ
  (O.eval a.scalar, O.eval a.rho)

theorem paired_values (ζ : E) : read 1 root_one ζ = (1,1) ∧ read 0 root_zero ζ = (3,2) := by
  obtain ⟨h₁,h₂⟩ := mount_values (n := 2) f f_exact hmonic hdeg (1:E) 1 root_one root_one
    25 exact_card.symm 5 1 ζ
  obtain ⟨h₃,h₄⟩ := mount_values (n := 2) f f_exact hmonic hdeg (1:E) 0 root_one root_zero
    25 exact_card.symm 5 1 ζ
  have hp : (3 : E)^3 = 2 := by
    have H := congrArg ι (show (3:k)^3 = 2 by decide)
    simpa only [map_pow,map_ofNat] using H
  have hdiag : firstMarkBranchResidue F (1:E) 1 = 1 := by
    rw [firstMarkBranchResidue,ite_eq_left rfl]
  have hpow : (3:E)^exponent 5 (2+1) = 2 := by
    change (3:E)^exponent 5 3 = 2
    rw [exact_exponent,hp]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simpa only [read,hdiag] using h₁
  · simpa only [read,hdiag,one_pow] using h₂
  · simpa only [read,native_away] using h₃
  · simpa only [read,native_away,hpow] using h₄

theorem actual_deck_and_values :
    ∃ ζ : E, IsPrimitiveRoot ζ 3 ∧ read 1 root_one ζ = (1,1) ∧ read 0 root_zero ζ = (3,2) := by
  obtain ⟨ζ,hζ⟩ := deck_exists
  exact ⟨ζ,hζ,paired_values ζ⟩

end PrimeFieldFactorization.RiemannRoch.FirstNativePhaseF5
