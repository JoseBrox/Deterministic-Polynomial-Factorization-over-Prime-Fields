module

public import FactorizationAlgebra.RetainedQuotientBranchResidues
public import RetainedDenseReducedGradesF7

/-! Native control uses the genuine F7 cover and a separate controlled
column with denominator X(X-1)^2: nonzero acceptance at 0, refusal
at 1, accepted negative-offset zero at -1. Separately the kernel proof
connects the same compiled construction to the actual issued second
grade columns, without interpreting a second solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientBranchResiduesF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseReducedSeedF7 (monicRows)
open QuotientBranchResidues

local instance quotientResidueSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

def controlColumn : DenseMarkedBranchColumn k 3 :=
  ⟨1,4,fun _ => ![1],![0,1,5,1]⟩

def control : Packet (DenseMaskRow k 3) :=
  fromColumn fRows 3 7 controlColumn 1 2 2 1

/-- This interprets precisely the small new monic-vector slot, not the
large surrounding dense ideal or first-owner solver. -/
theorem control_words : List.ofFn control.ok = [1,3,3] ∧
    List.ofFn control.value = [6,0,1] := by
  decide +kernel

theorem source_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem source_monic : F.Monic := D.monic
theorem source_degree : F.natDegree = 3 := D.degree_eq

/-- Genuine original mark probes of the actual fixed-width words. -/
theorem control_at_zero :
    denseMarkedHasse control.ok 0 0 = 1 ∧ denseMarkedHasse control.value 0 0 = 6 := by
  decide +kernel

theorem control_at_one :
    denseMarkedHasse control.ok 1 0 = 0 := by
  decide +kernel

theorem control_at_minus_one :
    denseMarkedHasse control.ok (-1) 0 = 1 ∧ denseMarkedHasse control.value (-1) 0 = 0 := by
  decide +kernel

local instance quotientResidueIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance quotientResidueFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance quotientResidueGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1300000 in
/-- The issued second grade builder's physical rows are reused
literally by the new slot. Old scalar slots are proof-side only. -/
theorem actual_second_columns :
    ∃ (rows : J → J → DenseReducedGrades.Entry k 3),
      DenseReducedGrades.build (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 = some (rows,2) ∧
      ∀ sb i (t : k) (ht : F.IsRoot t),
        specialize (ops fRows F.natDegree)
          (model fRows source_exact source_monic (by rw [source_degree]; decide) t ht)
          (frozenSlot fRows F.natDegree 7 rows 0 0 2 sb i) =
          denseBranchColumnResidue (rows i sb.2).1 t 0 2 1
            (denseMarkedHasse fRows t 1) sb.1 sb.2 := by
  obtain ⟨_,_,_,rows,hrows,_,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  refine ⟨rows,hrows,?_⟩
  intro sb i t ht
  have hc : 7 = Fintype.card k := (ZMod.card 7).symm
  have h := frozenSlot_exact fRows source_exact source_monic (by rw [source_degree]; decide)
    hsep 7 hc rows 0 0 2 sb i t ht
  simpa only [roundedBranchWeight,Nat.cast_zero,ite_self] using h

end PrimeFieldFactorization.RiemannRoch.QuotientBranchResiduesF7
