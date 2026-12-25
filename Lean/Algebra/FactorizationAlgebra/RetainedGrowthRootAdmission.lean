import FactorizationAlgebra.RetainedOrbitPrefixTransport
import FactorizationAlgebra.RetainedPrimaryReachedFrame

import FactorizationAlgebra.RetainedIssuedLocalNorm

open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace GrowthRootAdmission

open PrimaryReachedOwner (Tower Old Next scalar run scalar_base)
open PrimaryCoefficientHandoff (depth)
open FinishedFieldHandoff (Finished)

noncomputable section

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell u s m : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq (Old T) := Classical.decEq _

/-- At strict growth, the existing root port accepts the actual reached
target at its old labels provided the literal branch scalars are nonzero.
No old target, separately issued packet or old cofactor is supplied. -/
theorem rootTable_of_run (port : RetainedScalarRootPort K Q)
    (he : depth p Q (ell+1) = depth p Q ell+1)
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    (tp : Fin m → K₀)
    (hn : ∀ i, roundedBranchScalar target out.ready.selected (algebraMap K₀ K (tp i)) ≠ 0) :
    ∃ xs, runRoundedBranchRootTable port target out.ready.selected
      (fun i => algebraMap K₀ K (tp i)) = some xs := by
  obtain ⟨_,target₀,_,_,htarget⟩ :=
    FinishedFieldHandoff.advanceTarget_from_actual_capture
      (scalar T) T.prime.one_lt b (out,b.r,target) hRaw
  have hP := (congrArg denseCertificatePolynomial htarget).trans
    (FinishedFieldHandoff.word_polynomial (scalar T) target₀)
  have ht := (PrimaryReachedFrame.handoff_readback T b out target hRaw).1
  let old := fun i => algebraMap K₀ (Old T) (tp i)
  have hOld (i : Fin m) : scalar T (old i) = algebraMap K₀ K (tp i) :=
    scalar_base T (tp i)
  have hN (i : Fin m) : roundedBranchScalar target (scalar T b.selected) (scalar T (old i)) ≠ 0 := by
    rw [← ht,hOld]
    exact hn i
  obtain ⟨xs,hxs⟩ := IssuedLocalNorm.root_table_step T port he target
    (denseCertificatePolynomial target₀) hP b.selected old hN
  rw [← ht,show (fun i => scalar T (old i)) = (fun i => algebraMap K₀ K (tp i)) from funext hOld] at hxs
  exact ⟨xs,hxs⟩

end
end GrowthRootAdmission
end PrimeFieldFactorization.RiemannRoch
