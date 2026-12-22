module

public import FactorizationAlgebra.RetainedDenseGradeStream
public import RetainedDenseComplementaryPacketF7
meta import FactorizationAlgebra.RetainedDenseGradeStream
meta import RetainedDenseComplementaryPacketF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The exact original F7 [1,6,1] marks and bank now reach all 81 of
the same Hasse slots after only two genuine product stages. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseGradeStreamF7
open FirstMarkPositiveF7 FirstAlternateF7
open FactorizationAlgebra.CyclicCoverMarks
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows wtRoot)
open DenseGradeStream

local notation "J" => Fin (2+1)

local instance gradeStreamF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance gradeStreamF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩

theorem same_issued_table :
    ∃ cols, buildTableCounted (n := 2) (by decide) fRows gRows (2 : k) left weights 2 tp (fun _ => 0) =
      some (denseRootFreeBranchResidues fRows tp (fun _ => 0) 2 cols,2) ∧
      ∀ j (sb : J × J) i,
        let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
          ⟨branchLocal_irreducible F hp (tp j) hsep (wtRoot j)⟩
        denseRootFreeBranchResidues fRows tp (fun _ => 0) 2 cols j sb i =
          some ((branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
            1 (fun b => denseMarkedBranchValue (F := F) (cols i b)) sb.1 sb.2).coeff 0) := by
  obtain ⟨_,_,_,cols,hcols,H⟩ := DenseComplementaryPacketF7.issued_finite_table
  refine ⟨cols,?_,H⟩
  rw [buildTableCounted_exact,DenseComplementaryPacket.buildTable,hcols]
  rfl

/-- Count and Hasse observations from one and the same executed call. -/
def observed : Option (ℕ × List (Option ℕ)) := do
  let (table,stages) ← buildTableCounted (n := 2) (by decide) fRows gRows (2 : k) left weights 2 tp (fun _ => 0)
  let slots := (List.ofFn fun j : J =>
    (List.ofFn fun b : J =>
      (List.ofFn fun sb : J =>
        List.ofFn fun i : J => (table j (sb,b) i).map ZMod.val).flatten).flatten).flatten
  pure (stages,slots)

#eval show IO Unit from do
  let some (stages,slots) := observed | throw (IO.userError "missing single-pass F7 packet")
  let some (_,_,_,previous) := DenseComplementaryPacketF7.smoke |
    throw (IO.userError "missing prior F7 packet")
  let referenceStages := ((List.ofFn (DenseComplementaryPacket.grade (n := 2))).sum)
  if stages ≠ 2 || referenceStages ≠ 3 || slots.length ≠ 81 || !slots.all Option.isSome || slots ≠ previous then
    throw (IO.userError ("single-pass F7 packet or stage count differed: " ++ reprStr (stages,slots)))
  IO.println (repr (stages,referenceStages,slots.length,slots == previous,slots.take 9))

end PrimeFieldFactorization.RiemannRoch.DenseGradeStreamF7
