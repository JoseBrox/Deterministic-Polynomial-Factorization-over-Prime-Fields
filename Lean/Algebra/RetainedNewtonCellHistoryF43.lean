module

public import FactorizationAlgebra.RetainedNewtonCellHistory
public import RetainedNewtonCellAllLevelsFixtures

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.NewtonCellAllLevels
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory

namespace PrimeFieldFactorization.NewtonCellHistoryF43

open NewtonNeighborsF43 NewtonCellCountF43

local instance cellHistoryPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

noncomputable def edge : Bi 43 :=
  reduceTensor g (edgeTensor digit)

/-- Genuine first atom and own unprocessed transpose/self-product tasks. -/
noncomputable def old : State 43 := ⟨[edge],[edge],wave 0⟩

noncomputable def expectedParts : List (Packet 43) := [packet digit g 0,packet digit g 1,packet digit g 2]

noncomputable def new : State 43 := appendChildren old [] [] expectedParts

theorem actual_insert : insert digit g old [] [] = some new :=
  insert_eq digit g old [] [] expectedParts rfl NewtonCellAllLevelsF43.actual_relative

theorem actual_live :
    new.atoms = [indicator digit g 0,indicator digit g 1,indicator digit g 2] := rfl

theorem actual_history : new.history = [edge,indicator digit g 0,indicator digit g 1] := rfl

theorem actual_queue : new.pending = wave 0 ++ wave 1 ++ wave 2 := by
  change wave 0 ++ (wave 1 ++ (wave 2 ++ [])) = _
  simp [List.append_assoc]

theorem actual_count : new.pending.length = 12 := by
  rw [actual_queue,List.length_append,List.length_append,wave_length,wave_length,wave_length]

theorem actual_coverage (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    coveredCount new.atoms t u = coveredCount old.atoms t u :=
  preserve_coverage authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    NewtonCellAllLevelsF43.actual_relative old [] [] rfl t u ht hu

theorem actual_omitted (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (indicator digit g 2) t u = atPair edge t u -
      (atPair (indicator digit g 0) t u + atPair (indicator digit g 1) t u) := by
  have H := omitted_readback authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    NewtonCellAllLevelsF43.actual_relative (last := indicator digit g 2) rfl t u ht hu
  simpa [expectedParts,charts,edge,packet] using H

#check actual_insert
#check actual_history
#check actual_count
#check actual_omitted

end PrimeFieldFactorization.NewtonCellHistoryF43
