module

public import FactorizationAlgebra.RetainedDenseOrbitRestart
public import RetainedDenseRefreshFinalF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseOrbitRestart
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The compact controlled F7 columns have the coefficients of the
verified marked basis. The numerical probe runs orbit acquisition on
these columns, not the preceding marked reducer. The true issued
[1,1,6] case keeps its original physical bank in a kernel replay. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitRestartProbeF7
open DenseOrbitRestart FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open DenseRefreshModF7 (encode)

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance orbitRestartF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance orbitRestartF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance orbitRestartF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance orbitRestartF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance orbitRestartF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

def controlSeed : DensePivotRun.State k Q 3 :=
  DenseOrbitPrefix.seed fun i j e =>
    if i ≠ j then 0
    else if i = 0 then (![0,6,1] : Fin 3 → k) e
    else if i = 1 then (![6,1,0] : Fin 3 → k) e
    else (![1,0,0] : Fin 3 → k) e

def observedOrbit : Option (List ℕ) := do
  let next ← prepare fRows (2 : k) 1 1 (-1) controlSeed
  pure (List.ofFn fun e => (next.g e).val)

def observedGrade : List ℕ × List ℕ :=
  let p : Ready k Q 3 4 := ⟨1,-1,controlSeed,![0,1,5,1]⟩
  let grade := seedGrade (by decide : 1 < Q) fRows (2 : k) 1 p
  (List.ofFn fun e => (grade[0].1.den e).val,List.ofFn fun i : J => grade[i.val].2)

#eval show IO Unit from do
  let g := [0,1,5,1]
  let den := [0,0,4,6,0,1,3]
  let expected := List.ofFn (fun e : Fin 21 => g[e.val]?.getD 0)
  if observedOrbit != some expected then
    throw (IO.userError ("wrong compact controlled orbit: " ++ reprStr observedOrbit))
  if observedGrade != (den ++ [0],[1,1,1]) then
    throw (IO.userError ("wrong compact controlled grade: " ++ reprStr observedGrade))
  IO.println (repr (g,den,[1,1,1]))

end PrimeFieldFactorization.RiemannRoch.DenseOrbitRestartProbeF7
