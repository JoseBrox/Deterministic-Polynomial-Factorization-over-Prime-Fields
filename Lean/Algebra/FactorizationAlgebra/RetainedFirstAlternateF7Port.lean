module

public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! A different complete cube-root port for the same positive first
F7 cover. It leaves the original fixture and its root table unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternatePortPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternatePortIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternatePortFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternatePortGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def root (c : k) : Option k := if c = 1 then some 1 else if c = 6 then some 6 else none

def alternatePort : RetainedScalarRootPort k (2+1) := ⟨root,by decide,by decide⟩

theorem alternateRootTable :
    runFirstMarkRootTable alternatePort (F.derivative.eval 0) 0 tp = some #v[1,6,1] := by
  apply (firstMarkRootTable_exact _ _ _ _ _).mpr
  rw [hder]
  intro j
  fin_cases j <;> decide

def alternateSource (j : Fin 3) : MarkedBranchSource F (2+1) (firstMarkN4Target (F := F) (0 : k)) (tp j) :=
  firstMarkSourceOfReturnedTable hsep 0 ht alternatePort tp F_prod #v[1,6,1] alternateRootTable j

theorem alternateSource_description (j : Fin 3) :
    (alternateSource j).w = if tp j = 0 then 1 else 0 := rfl

theorem alternateSource_root (j : Fin 3) :
    (alternateSource j).residueRoot = (#v[1,6,1] : Vector k 3)[j.val] := rfl

local notation "J" => Fin (2+1)
local notation "G" => firstMarkN4Target (F := F) (0 : k)
def alternateWidth (i : J × J) := firstMarkInfinityWidth (n := 2) 1 i.1 i.2
def alternateCols (i : J × J) := firstMarkInfinityReducedValue (n := 2) D 0 i.1 i.2

def alternatePack : J × J → J → Lf := normCommonPackedCols Prod.fst alternateCols

def alternateLeading := (normBoundaryChange (fun _ : J => (1 : k))).comp
  (normGaugeFiniteLeadingFrame D E G Prod.fst alternateCols alternateWidth)

def alternateFinite := branchSourceCRTFrame tp alternateSource hp hsep D.zeta D.zeta_pow_eq_one alternatePack

set_option maxHeartbeats 850000 in
theorem alternatePort_firstIssued :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3) (A : V),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      out.roots = #v[1,6,1] ∧
      solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
        (normLeadingEntries alternateLeading) normLeadingTarget = some (out.u,out.y) ∧
      (out.unit : Lf) =
        n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients alternatePack out.u) 2) ∧
      Algebra.norm Kb (out.unit : Lf) = G ∧
      divD out.unit = E - (A - deckD A) ∧ 0 ≤ A ∧
      splitCoverDivisorDegree A ≤ 6 ∧ ∀ j : J, A (.inr j) = 0 := by
  obtain ⟨out,hroot,A,hRun,hSolve,hN4,hNorm,hWrap,hA,hPos,hDeg,hInf⟩ :=
    runFirstMarkRootedN4_exact D hsep 0 ht alternatePort tp F_prod hp
      (by decide : 1 ≤ 1) E₀ a a_N0 a_norm (by decide : Odd (2+1)) h3 hsplit
  have H := Option.some.inj (hroot.symm.trans alternateRootTable)
  refine ⟨out,A,hRun,H,?_,hWrap,hNorm,hA,hPos,?_,hInf⟩
  · have hh (rs : Vector k 3)
        (hr : runFirstMarkRootTable alternatePort (F.derivative.eval 0) 0 tp = some rs)
        (he : rs = #v[1,6,1]) :
        firstMarkSourceOfReturnedTable hsep 0 ht alternatePort tp F_prod rs hr = alternateSource := by
      subst rs
      rfl
    rw [hh out.roots hroot H] at hSolve
    exact hSolve
  · rw [hd] at hDeg
    exact hDeg

end
end PrimeFieldFactorization.FirstAlternateF7
