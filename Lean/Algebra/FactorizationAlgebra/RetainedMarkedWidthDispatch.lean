module

public import FactorizationAlgebra.RetainedMarkedOuterFrame

/-! Dispatch the original marked solver through the actual width gate.
A width split is separate from the rank and homogenizer split tags;
the mixed branch never enters the shared marked normalizer. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace MarkedWidthDispatch

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (tp : Marks → K) (hp : (n+1).Prime)
variable {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
variable (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))

def entries (f : DenseMaskRow K v) :=
  MarkedOuterFrame.assemble f (fun j : ↑F.roots.toFinset => j.val)
    (fun j => postFirstN4FiniteFrame D hs tp hp (row j))
    (fun j => normLeadingEntries (postFirstN4LeadingFrame D hs tp (row j)))
    (F.natDegree + 1)

def gate (f : DenseMaskRow K v) (start : ↑F.roots.toFinset) :=
  MarkedWidthGate.run f (fun j : ↑F.roots.toFinset => j.val) (fun j => (row j).width) start

set_option maxHeartbeats 1500000 in
theorem certifyFacts (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hv : 1 < v) (hsp : F.Splits) (start : ↑F.roots.toFinset)
    (common : Fin (n+1) × Fin (n+1) → ℕ)
    (hg : gate D hs tp row f start = some (.uniform common))
    (entry : MarkedOuterFrame.Entries K (Fin (n+1) × Fin (n+1))
      (Fin (n+1) × Fin (n+1)) (NormLeadingRow n))
    (he : entries D hs tp hp row f = some entry) :
    (∀ i, (row i).width = common) ∧
    (∀ i r j, (entry.finite r j).map (evalRingHom i.val) = postFirstN4FiniteFrame D hs tp hp (row i) r j) ∧
    (∀ i s j, (entry.leading s j).eval i.val =
      normLeadingEntries (postFirstN4LeadingFrame D hs tp (row i)) s j) := by
  obtain ⟨fr, hrow, hwidth, hent⟩ :=
    MarkedOuterFrame.prepare_uniform_exact D hs tp hp row f hf hv hsp start common hg
  have E : entry = ⟨fr.finite, fr.leading⟩ := Option.some.inj (he.symm.trans hent)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← hrow, ← hwidth]
    exact fr.exactWidth j
  · rw [E, ← hrow]
    exact fr.exactFinite
  · rw [E, ← hrow]
    exact fr.exactLeading

/-- Each computational field is literal; the theorem supplies only proofs. -/
def certify (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hv : 1 < v) (hsp : F.Splits) (start : ↑F.roots.toFinset)
    (common : Fin (n+1) × Fin (n+1) → ℕ)
    (hg : gate D hs tp row f start = some (.uniform common))
    (entry : MarkedOuterFrame.Entries K (Fin (n+1) × Fin (n+1))
      (Fin (n+1) × Fin (n+1)) (NormLeadingRow n))
    (he : entries D hs tp hp row f = some entry) :
    PostFirstMarkedFrames D hs tp hp U :=
  let H := certifyFacts D hs tp hp row f hf hv hsp start common hg entry he
  ⟨common, row, entry.finite, entry.leading, H.1, H.2.1, H.2.2⟩

inductive Reply (K V H : Type) [Semiring K] where
  | widthSplit (word left right : K[X])
  | marked (out : Option (PostFirstMarkedReply K V H))

abbrev Outcome (K : Type) [Field K] (F : K[X]) (n : ℕ) :=
  Reply K (SplitCoverDivisor F (n+1)) (CoverFunctionField F (n+1))ˣ

set_option maxHeartbeats 1500000 in
def run (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hv : 1 < v) (hsp : F.Splits) (start selected : ↑F.roots.toFinset) :
    Option (Outcome K F n) :=
  (gate D hs tp row f start).pbind fun out hg =>
    match out with
    | .split a g c => some (.widthSplit a g c)
    | .uniform common =>
      (entries D hs tp hp row f).pbind fun data he =>
        some (.marked (runMarkedPostFirstStep D hs hq tp hp U
          (certify D hs tp hp row f hf hv hsp start common hg data he) selected))

set_option maxHeartbeats 1500000 in
theorem run_mixed (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hv : 1 < v) (hsp : F.Splits) (start selected : ↑F.roots.toFinset) {a g c : K[X]}
    (hg : gate D hs tp row f start = some (.split a g c)) :
    run D hs hq tp hp row f hf hv hsp start selected = some (.widthSplit a g c) ∧
    MarkedOriginalSplit F a g c ∧
    (∀ i, g.eval i.val = 0 ↔ (row i).width = (row start).width) ∧
    (∀ i, c.eval i.val = 0 ↔ (row i).width ≠ (row start).width) := by
  have hpF : F = ∏ j : ↑F.roots.toFinset, (X - C j.val) := by
    rw [Finset.prod_coe_sort F.roots.toFinset (fun t => X - C t)]
    change F = (F.roots.toFinset.val.map (fun t => X - C t)).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs)]
    exact hsp.eq_prod_roots_of_monic D.monic
  obtain ⟨o, ho, H⟩ := MarkedWidthGate.run_exact f hf hv D.monic hsp hs
    (fun j : ↑F.roots.toFinset => j.val) hpF (fun j => (row j).width) start
  have hx : o = .split a g c := Option.some.inj (ho.symm.trans hg)
  rw [hx] at H
  exact ⟨by simp [run, hg], H⟩

set_option maxHeartbeats 1500000 in
theorem run_uniform (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hv : 1 < v) (hsp : F.Splits) (start selected : ↑F.roots.toFinset)
    (common : Fin (n+1) × Fin (n+1) → ℕ)
    (hg : gate D hs tp row f start = some (.uniform common)) :
    ∃ fr : PostFirstMarkedFrames D hs tp hp U, fr.row = row ∧ fr.width = common ∧
      entries D hs tp hp row f = some ⟨fr.finite, fr.leading⟩ ∧
      run D hs hq tp hp row f hf hv hsp start selected =
        some (.marked (runMarkedPostFirstStep D hs hq tp hp U fr selected)) := by
  obtain ⟨fr, _, _, he⟩ :=
    MarkedOuterFrame.prepare_uniform_exact D hs tp hp row f hf hv hsp start common hg
  let e : MarkedOuterFrame.Entries K (Fin (n+1) × Fin (n+1))
      (Fin (n+1) × Fin (n+1)) (NormLeadingRow n) := ⟨fr.finite, fr.leading⟩
  have he' : entries D hs tp hp row f = some e := he
  let fr' := certify D hs tp hp row f hf hv hsp start common hg e he'
  refine ⟨fr', rfl, rfl, he', ?_⟩
  simp [run, hg, he', fr']

end
end MarkedWidthDispatch
end PrimeFieldFactorization.RiemannRoch
