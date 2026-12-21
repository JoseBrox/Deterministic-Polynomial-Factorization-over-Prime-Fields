import FactorizationAlgebra.ConductorActualCompositum
import FactorizationAlgebra.ConductorLocalizedRatio

open PrimeFieldFactorization Polynomial
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch ConductorFixedAssembly ConductorSplitSite
  ConductorAffineRadicand ConductorLocalizedRatio ConductorActualCompositum
open scoped NumberField

namespace ConductorActualCompositumReplay

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 139) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem ha : 3 < 59 := by decide
private def homogeneous : Fixed := [((-3,-1),1)]
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private def siteH : Site 139 (wT 59) (wN 59) :=
  orientedSite (by decide : rootFlag 59 139 46 = true)
private def siteA : Site 7 (wT 59) (wN 59) :=
  orientedSite (by decide : rootFlag 59 7 3 = true)

private theorem homogeneous_off : OffSupports (wT 59) (wN 59) homogeneous 139 := by
  intro x hx
  simp only [homogeneous,List.mem_singleton] at hx
  subst x
  decide

private theorem affine_off : OffSupports (wT 59) (wN 59) affine 7 := by
  intro x hx
  simp only [affine,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl | rfl <;> decide

private def reducedCleared {q : Nat} (s : Site q (wT 59) (wN 59)) (xs : Fixed) : ZMod q :=
  evalFixed q (wT 59) s.left xs * (evalFixed q (wT 59) s.right xs)^2

-- The closed fixture uses an independent exact residue calculation to
-- specialize the tower to both of the literal words replayed below.
private theorem noncube_at {q : Nat} [Fact q.Prime]
    (s : Site q (wT 59) (wN 59)) (xs : Fixed) (hs : OffSupports (wT 59) (wN 59) xs q)
    (k : Nat) (hk : 3*k = q-1) (h0 : reducedCleared s xs ≠ 0)
    (h1 : reducedCleared s xs ^ k ≠ 1) : ∀ b : RawCM 59, globalBeta ha xs ≠ b ^ 3 := by
  intro b hb
  obtain ⟨θ,_,hθ⟩ := integral_cleared_radical ha s xs hs 3 (by decide)
    (RingHom.id (RawCM 59)) b hb.symm
  change θ ^ 3 = numerator ha xs * denominator ha xs ^ 2 at hθ
  have he := congrArg (reduceCMAt ha s) hθ
  simp only [map_mul,map_pow,numerator_reduce,denominator_reduce] at he
  change reduceCMAt ha s θ ^ 3 = reducedCleared s xs at he
  have hθ0 : reduceCMAt ha s θ ≠ 0 := by
    intro hz
    exact h0 (by simpa [hz] using he.symm)
  apply h1
  rw [← he, ← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hθ0]

private abbrev bH := globalBeta ha homogeneous
private abbrev bA := globalBeta ha affine

private theorem hom_irred : Irreducible (radicalPolynomial bH 3) :=
  ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha (by decide) (by decide) bH
    (noncube_at siteH homogeneous homogeneous_off 46 (by decide) (by decide) (by decide))

private theorem aff_irred : Irreducible (radicalPolynomial bA 3) :=
  ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha (by decide) (by decide) bA
    (noncube_at siteA affine affine_off 2 (by decide) (by decide) (by decide))

local instance : Fact (Irreducible (radicalPolynomial bH 3)) := ⟨hom_irred⟩
local instance : Fact (Irreducible (radicalPolynomial bA 3)) := ⟨aff_irred⟩

-- Kernel checks of the relative r,r,r² degrees on the actual literal words.
example : ∃ τ : Large 59 3, TowerReceipt bH τ ∧ TowerReceipt bA τ := by
  obtain ⟨τ,hτ,_,hgen⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 (by decide)
  refine ⟨τ,?_,?_⟩ <;>
    exact ⟨hτ, cyclotomic_degree (by decide) (by decide) hτ hgen, radical_degree _ (by decide) τ,
      ambient_degree_over_base _ (by decide) (by decide) hτ hgen, cyclotomic_galois (by decide) τ,
      radical_galois _ (by decide) hτ, ambient_galois _ (by decide) hτ, compositum _ τ⟩

-- Native checks that these exact words are produced by the actual controller;
-- no runtime reduction of the above field theorems is asserted.
set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 2 := chooseRoot 59 17 | throw (IO.userError "inaccurate input root")
  let some (f,[(w,1)]) := admissibleBeta 59 17 2 3
    | throw (IO.userError "missing actual affine base")
  let some (st,es) := basisPackets 59 3 | throw (IO.userError "missing actual class basis")
  unless st.basis.length == 1 && es.map Entry.generator == [(-3,-1)] && w == (-2,1) do
    throw (IO.userError "wrong authenticated rows")
  let d : ConductorScan.Data := ⟨3,17,59,[79]⟩
  let dp := protectedData 59 139 (actualWords w es) d
  let some v := nextVector es.length (initial 3 es.length)
    | throw (IO.userError "missing reached homogeneous direction")
  let xs := packet es v
  let some s := calibrate 59 dp es 139 | throw (IO.userError "protected calibration failed")
  let some sol := solvePrepared 59 3 es s f w | throw (IO.userError "protected solve failed")
  let seen := s.rows.map Selected.prime
  unless v == [1] && xs == homogeneous && seen == [139] &&
      sol.coordinates == [1] && sol.fixed == affine do
    throw (IO.userError "wrong actual selected packets")
  IO.println (xs,seen,sol.fixed)

end
end ConductorActualCompositumReplay
