import FactorizationAlgebra.ConductorClassActionTrace
import Mathlib.Tactic.NormNum.Prime

namespace ConductorClassActionTraceKernelFixture

open PrimeFieldFactorization ConductorClassActionTrace ConductorClassProjector
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
private abbrev K := ZMod 19
private abbrev G := Multiplicative (ZMod 18)

private def label (j : Fin 18) : K := (j.val : K)
private def eqv : Fin 18 ≃ G where
  toFun j := Multiplicative.ofAdd (j.val : ZMod 18)
  invFun x := ⟨x.toAdd.val,ZMod.val_lt _⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv x := by
    change Multiplicative.ofAdd ((x.toAdd.val : Nat) : ZMod 18) = x
    rw [ZMod.natCast_zmod_val]
    rfl

private def mul18 : ProductTable 18 :=
  fun a b => some (eqv.symm (eqv a*eqv b))

private def T : TableModel mul18 0 G := ⟨eqv,by decide,fun _ _ => rfl⟩

private theorem label_injective : Function.Injective label := by
  intro x y he
  have hx : x.val < 19 := by have := x.isLt; omega
  have hy : y.val < 19 := by have := y.isLt; omega
  change (x.val : K) = (y.val : K) at he
  have hh := congrArg (fun z : K => z.val) he
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hh
  exact Fin.ext hh

/-- Explicit expected dense rows for the synthetic split quotient.
They are an independent comparator, not supplied to the trace. -/
private def f : Word K 17 := ![0,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18]

private def actionRows : Vector (Vector K 18) 18 := #v[
  #v[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[1,10,15,11,14,2,9,14,3,17,11,13,13,12,4,7,16,1],
  #v[2,3,18,3,11,15,18,4,7,15,6,14,7,7,0,14,8,3],
  #v[3,7,13,13,14,4,12,0,4,15,2,0,16,4,11,1,12,6],
  #v[4,10,17,0,6,1,2,5,0,15,18,15,10,12,14,11,7,10],
  #v[5,6,9,10,2,4,15,2,14,15,3,4,0,16,11,17,10,15],
  #v[6,16,3,10,11,10,15,12,8,15,12,10,0,7,5,17,0,2],
  #v[7,8,12,8,5,17,15,4,17,13,6,17,0,18,14,15,13,9],
  #v[8,5,9,18,9,3,9,8,9,13,9,1,9,14,9,2,9,17],
  #v[9,6,6,6,13,15,3,2,1,11,12,15,18,16,4,13,5,7],
  #v[10,12,15,6,7,6,3,8,10,11,6,6,18,3,13,13,18,17],
  #v[11,0,9,4,16,17,3,15,4,9,15,17,18,10,7,11,8,9],
  #v[12,2,1,11,12,12,16,16,18,7,0,7,8,4,4,3,11,2],
  #v[13,16,5,3,4,13,6,9,14,5,16,9,2,13,7,10,6,15],
  #v[14,10,0,10,7,3,0,11,11,3,12,2,11,14,18,2,10,10],
  #v[15,15,3,16,4,7,9,0,15,3,7,18,5,17,14,12,2,6],
  #v[16,4,18,3,18,3,18,3,18,3,18,3,18,3,18,3,18,3],
  #v[17,2,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18,1]]

private def expected (j : Fin 18) : Word K 17 :=
  (actionRows.get j).get

/-- The runtime generator input contains this single literal word. -/
private def seed : Fin 1 → Generator 18 K 17 :=
  fun _ => ⟨1, Vector.get (#v[1,10,15,11,14,2,9,14,3,17,11,13,13,12,4,7,16,1]:Vector K 18)⟩

private def ss : List (Step 18 1) :=
  (List.finRange 17).map fun j =>
    ⟨⟨j.val,by have := j.isLt; omega⟩,0,⟨j.val+1,by have := j.isLt; omega⟩⟩

private theorem roots_ok : rootFlag (RingHom.id K) f (List.finRange 18) label = true := by
  decide +kernel

private theorem lab : Labels (RingHom.id K) f (List.finRange 18) label :=
  ⟨List.mem_finRange,List.nodup_finRange _,by simp,label_injective,roots_ok⟩

private theorem accepted : (build (RingHom.id K) f mul18 0 label seed ss).isSome = true := by
  decide +kernel

private def expectedOnly : Fin 18 → Generator 18 K 17 :=
  fun j => ⟨j,expected j⟩

private theorem expected_points :
    generatorFlag (RingHom.id K) mul18 label expectedOnly = true := by
  decide +kernel

/-- One supplied generator gives all 18 actual dense permutation rows:
the returned words are the newly composed words, not supplied rows. -/
theorem one_generator_all_rows :
    build (RingHom.id K) f mul18 0 label seed ss = some expected := by
  let A := (build (RingHom.id K) f mul18 0 label seed ss).get accepted
  have ha : build (RingHom.id K) f mul18 0 label seed ss = some A :=
    Option.eq_some_of_isSome accepted
  have he : A = expected :=
    table_unique T (RingHom.id K) f label lab A expected
      (build_sound T (RingHom.id K) f label seed ss A ha)
      (fun j => generator_represents T (RingHom.id K) label expectedOnly expected_points j)
  exact he ▸ ha

private def badWord : Fin 1 → Generator 18 K 17 :=
  fun _ => ⟨1,literalJ⟩

theorem bad_generator_rejected :
    (build (RingHom.id K) f mul18 0 label badWord ss).isNone = true := by
  decide +kernel

private def wrongProduct : List (Step 18 1) := ⟨0,0,2⟩ :: ss.drop 1
private def absentParent : List (Step 18 1) := ⟨1,0,2⟩ :: ss.drop 1
private def duplicateTarget : List (Step 18 1) := ⟨0,0,1⟩ :: ⟨0,0,1⟩ :: ss.drop 2

theorem wrong_product_rejected :
    (build (RingHom.id K) f mul18 0 label seed wrongProduct).isNone = true := by
  decide +kernel

theorem unpaid_parent_rejected :
    (build (RingHom.id K) f mul18 0 label seed absentParent).isNone = true := by
  decide +kernel

theorem paid_target_rejected :
    (build (RingHom.id K) f mul18 0 label seed duplicateTarget).isNone = true := by
  decide +kernel

theorem missing_rows_rejected :
    (build (RingHom.id K) f mul18 0 label seed (ss.drop 1)).isNone = true := by
  decide +kernel

/-- Translation by the class indexed by 2 belongs to the output, not
the generator input. Its two regular nine-cycles are literal. -/
theorem two_composed_cycles :
    ((List.range 9).map fun j => (eqv.symm ((eqv 2)^j)).val) = [0,2,4,6,8,10,12,14,16] ∧
    ((List.range 9).map fun j => (eqv.symm (eqv 1*(eqv 2)^j)).val) = [1,3,5,7,9,11,13,15,17] := by
  decide +kernel

#check one_generator_all_rows
#check bad_generator_rejected
#check wrong_product_rejected
#check unpaid_parent_rejected
#check paid_target_rejected
#check missing_rows_rejected
#check two_composed_cycles
end ConductorClassActionTraceKernelFixture
