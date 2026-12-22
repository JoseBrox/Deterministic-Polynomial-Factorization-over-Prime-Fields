module

public import FactorizationAlgebra.RetainedMarkedWidthDispatch
public import FactorizationAlgebra.RetainedFirstAlternateF7SecondN4

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1500000 in
/-- Uniform test input repeats the genuinely reached alternate row,
not a claim that every mark in the original run has that row.
The dispatcher reaches the existing shared solver with its fields. -/
theorem alternate_width_route_reaches_marked :
    ∃ (r : PostFirstNormRows (n := 2) D hsep tp alternateRoundedSigned)
      (fr : PostFirstMarkedFrames (n := 2) D hsep tp hp
        (fun _ => alternateRoundedSigned)),
      r.target = algebraMap k[X] Kb alternateNextNormPolynomial ∧
      fr.row = (fun _ => r) ∧ fr.width = r.width ∧
      MarkedWidthDispatch.run D hsep h3 tp hp (fun _ => r)
        (roundedHasseDense F) (roundedHasseDense_exact F) (by rw [hd]; decide) hsplit
        alternateMarkedRoot alternateMarkedRoot =
        some (.marked (runMarkedPostFirstStep D hsep h3 tp hp
          (fun _ => alternateRoundedSigned) fr alternateMarkedRoot)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,_,_,_,hTarget,_⟩ := alternateFirstIssued_actualSecondN4
  have H : MarkedWidthDispatch.gate D hsep tp (fun _ => r) (roundedHasseDense F)
      alternateMarkedRoot = some (.uniform r.width) := by
    simp [MarkedWidthDispatch.gate, MarkedWidthGate.run, MarkedWidthGate.sameProfile]
  obtain ⟨fr,hr,hw,_,hRun⟩ := MarkedWidthDispatch.run_uniform D hsep h3 tp hp (fun _ => r)
    (roundedHasseDense F) (roundedHasseDense_exact F) (by rw [hd]; decide)
    hsplit alternateMarkedRoot alternateMarkedRoot r.width H
  exact ⟨r,fr,hTarget,hr,hw,hRun⟩

end
end PrimeFieldFactorization.FirstAlternateF7
