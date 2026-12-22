module

public import FactorizationAlgebra.RetainedDenseOrbitAllGrades

/-! Inspect the actual mounted denominator of the one-pass captured
grade bank. No comparison with the old restart's numerator rows or
with a second grade computation enters this theorem. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGrades

variable {K : Type} [Field K] [DecidableEq K] {n s u v : ℕ}
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

omit [DecidableEq K] in
theorem mountRows_den (den : Fin v → K) (table : Captured K (n+1))
    (rows : Ix → Ix → DenseReducedGrades.Entry K (n+1)) (h : mountRows den table = some rows) :
    ∀ i b, (rows i b).1.dWidth = v ∧ φ (rows i b).1.den = φ den := by
  unfold mountRows at h
  split at h
  · cases h
    exact fun _ _ => ⟨rfl,rfl⟩
  · contradiction

/-- All the recorded grades use the shared q F g of the *same*
terminal scalar word of this run. -/
theorem build_den (hn : 1 < n+1) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K) (inf : ℤ)
    (seed : DensePivotRun.State K (n+1) u)
    (o : Output K (n+1) u (DenseOrbitRestart.orbitWidth u s d n))
    (hout : build hn f ζ d t inf seed = some o) :
    ∀ i b, φ (o.rows i b).1.den = C (((n+1 : ℕ) : K)) * (φ f * φ o.ready.g) := by
  unfold build at hout
  cases hcap : capture hn f ζ d (-inf) (DenseRefreshPivot.rows seed) (n*d) n (Nat.le_refl n) with
  | halted h => simp only [hcap] at hout; contradiction
  | done b credit table stages =>
    simp only [hcap] at hout
    let g := DenseOrbitRestart.scalarWord b
    let den := DenseComplementaryPacket.commonDen f g (n+1)
    let filled := table.set (Fin.last n) (some (rawEntries hn f ζ d (-inf) (Fin.last n) seed))
    change (mountRows den filled).map (fun r => ⟨⟨t,inf,seed,g⟩,r,stages⟩) = some o at hout
    obtain ⟨rows,hRows,he⟩ := Option.map_eq_some_iff.mp hout
    subst o
    intro i j
    rw [(mountRows_den den filled rows hRows i j).2,DenseComplementaryPacket.commonDen_exact]

theorem restart_den (hn : 1 < n+1) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K (n+1) u) (o)
    (hout : restart hn f ζ d t pre = some o) :
    ∀ i b, φ (o.rows i b).1.den = C (((n+1 : ℕ) : K)) * (φ f * φ o.ready.g) := by
  unfold restart at hout
  obtain ⟨⟨seed,credit,inf⟩,_,hr⟩ := Option.bind_eq_some_iff.mp hout
  exact build_den hn f ζ d t inf seed o hr

theorem restartTarget_den (hn : 1 < n+1) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K (n+1) u) (o r target)
    (hout : restartTarget hn f ζ d t pre = some (o,r,target)) :
    ∀ i b, φ (o.rows i b).1.den = C (((n+1 : ℕ) : K)) * (φ f * φ o.ready.g) := by
  unfold restartTarget at hout
  obtain ⟨out,hRestart,hRest⟩ := Option.bind_eq_some_iff.mp hout
  obtain ⟨⟨r',target'⟩,_,he⟩ := Option.bind_eq_some_iff.mp hRest
  have hh : out = o := congrArg Prod.fst (Option.some.inj he)
  subst o
  exact restart_den hn f ζ d t pre out hRestart

end PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGrades
