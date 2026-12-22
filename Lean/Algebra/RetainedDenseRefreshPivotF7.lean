module

public import FactorizationAlgebra.RetainedDenseRefreshPivot
public import RetainedDenseRefreshKernelF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseRefreshPivot
meta import Mathlib.Algebra.Field.ZMod

/-! A small executable F7 controlled matrix with four original
coordinates, distinct from the issued N4 fixture. The genuine symbolic
issued check retains the same nonmonic target, marked return, wrap and
actual native-generator bank; it does not interpret the large solve. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshPivotF7
open DenseRefreshPivot
open DenseRefreshMatrix (Vars Eqns)

local notation "k" => ZMod 7
local instance refreshPivotF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩

def smallModulus : Fin 2 → k := ![0,1]
abbrev smallDegree := denseMaskDegree smallModulus

/-- Only one equation restricts the x-coordinate of the constant row.
The other row and the original multiplier variables are untouched. -/
def smallMatrix : Matrix (Eqns 1 smallDegree) (Vars 1 smallDegree) k :=
  fun i j => match j with
    | .inl (b,_) => if i.2.1 = 1 ∧ b = 0 then 1 else 0
    | .inr _ => 0

def smallShift (i : Fin 2) : ℕ := i.val

def observed : Option (ℕ × ℕ × List ℕ × List (List (List ℕ))) := do
  let native ← DenseRefreshKernel.solve smallMatrix
  let bank : DenseRefreshKernel.Output k 1 2 := ⟨smallModulus,native⟩
  let .done out _ := run bank smallShift | none
  let physical := List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 2 =>
    List.ofFn fun e => (rows out i j e).val
  pure (native.pivots,out.loaded,List.ofFn (pivotDegree out),physical)

#eval show IO Unit from do
  let H := observed
  if H ≠ some (1,6,[1,0],[[[0,1,0],[0,0,0]],[[0,0,0],[1,0,0]]]) then
    throw (IO.userError ("wrong small native/pivot bank: " ++ reprStr H))
  IO.println (repr H)

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open DenseRefreshModF7 (encode)

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance refreshPivotF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance refreshPivotF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance refreshPivotF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance refreshPivotF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Same exact issued F7 second return, same native generators and one
actual ordered pivot reduction. This is a symbolic kernel fixture for
its pre-padding ideal, not a numerical execution of the issued frame. -/
theorem issued_full_pivot :
    ∃ (frame : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some frame ∧
      frame.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords frame = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      let a := (encode o.numerator).num
      let br := (encode o.denominator).num
      ∃ bank, DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k) a br frame.rows = some bank ∧
        ∃ (out : DensePivotRun.State k Q (width bank weights)) (credit : ℕ),
          run bank weights = .done out credit ∧ out.loaded = count bank ∧
          (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn out j) j) ∧
          let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divD o.unit)))
          Submodule.span k[X] (Set.range fun i : J => dec (rows out i)) = E.restrictScalars k[X] ∧
          ∃ c : Module.Basis J k[X] ↥(affineIdealModule E), ∀ j, (c j).val = dec (rows out j) := by
  obtain ⟨frame,input,row,o,hframe,hroot,hinput,horun,bank,hbank,hspan⟩ :=
    DenseRefreshKernelF7.issued_pre_padding_span
  obtain ⟨out,credit,hout,hl,_,hp,hs,hb⟩ :=
    ordered_exact D hsep h3 bank weights _ (effectiveAffineIdeal_ne_bot _) hspan
  exact ⟨frame,input,row,o,hframe,hroot,hinput,horun,bank,hbank,out,credit,hout,hl,hp,hs,hb⟩

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshPivotF7
