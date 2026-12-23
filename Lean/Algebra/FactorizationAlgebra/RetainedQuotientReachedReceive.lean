module

public import FactorizationAlgebra.RetainedQuotientObservedLeading
public import FactorizationAlgebra.RetainedMountedReachedN4

/-! The exact quotient finite and observed leading words enter one
normalized selection. Its original packed field word is retained,
wrapped, and consumed by the existing captured pre-bank producer. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientReachedReceive

open DenseN4Central (capturedColumn capturedWidth runCapturedPre refreshWidth)
open DenseN4Wrap (Word Fraction)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s u v w m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

abbrev Receipt (F : K[X]) (s : ℕ) (out : DenseOrbitAllGrades.Output K Q u v) (shift : J → ℕ) :=
  (src : Word (N2KernelIndex Q) (capturedWidth out) F × Fraction K Q) ×
    (k : DenseRefreshKernel.Output K n (refreshWidth n s v src.2.den.width)) ×
      DensePivotRun.State K Q (DenseRefreshPivot.width k shift) × ℕ

noncomputable def selected (F : K[X]) (ζ : K)
    (out : DenseOrbitAllGrades.Output K Q u v) (input : QuotientObservedLeading.Input K n s) :
    Option (Word (N2KernelIndex Q) (capturedWidth out) F) :=
  DenseN4Wrap.selectedObservedWord (F := F) (capturedWidth out)
    (fun sb i => φ (input.finite sb i)) (n2KernelCols ζ) input.leading

/-- Only the already captured bank and the same selected physical
word enter the affine wrap and the finite reduction. -/
noncomputable def receive (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ : K) (target : DenseMaskRow K v) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (input : QuotientObservedLeading.Input K n s) :
    Option (Receipt F s out shift) := do
  let x ← selected F ζ out input
  let raw := DenseN4Wrap.fromWord (F := F) (capturedWidth out) f ζ target Prod.fst (capturedColumn out) x
  let pre ← runCapturedPre hn f ζ out raw shift
  return ⟨(x,raw),pre⟩

/-- No runtime list of root labels. The quotient root word is
supplied and checked by the existing quotient mount, and refusal
stops before selection and reduction. -/
noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (cardK : ℕ)
    (ζ : K) (d : ℕ) (α : J → K) (out : DenseOrbitAllGrades.Output K Q u v)
    (r : ℕ) (target : DenseMaskRow K v) (rho : DenseMaskRow K w) (shift : J → ℕ) :
    Option (Receipt F s out shift) := do
  let input ← QuotientObservedLeading.mount f cardK target out.ready.selected r ζ rho
    d (-out.ready.inf) α out.rows
  receive F hn f ζ target out shift input

theorem run_of_refusal (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (cardK : ℕ)
    (ζ : K) (d : ℕ) (α : J → K) (out : DenseOrbitAllGrades.Output K Q u v)
    (r : ℕ) (target : DenseMaskRow K v) (rho : DenseMaskRow K w) (shift : J → ℕ)
    (h : QuotientObservedLeading.mount f cardK target out.ready.selected r ζ rho
      d (-out.ready.inf) α out.rows = none) :
    run F hn f cardK ζ d α out r target rho shift = none := by
  rw [run,h]
  rfl

theorem receive_same_word (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ : K) (target : DenseMaskRow K v) (out : DenseOrbitAllGrades.Output K Q u v)
    (shift : J → ℕ) (old : DenseReducedN4Leading.Input K Q m s) :
    receive F hn f ζ target out shift
      ⟨out.rows,old.finite.finite,normLeadingEntries old.leading⟩ =
        MountedReachedN4.receive (F := F) hn f ζ target out shift old := by
  unfold receive MountedReachedN4.receive DenseN4Central.runCapturedWithN4 DenseN4Wrap.run
    selected DenseN4Wrap.selectedWord
  simp only [Option.map_eq_bind,bind,pure,Option.bind_assoc,Function.comp_apply,Option.bind_some]

section Compare

variable [Fintype K]

set_option maxHeartbeats 650000 in
/-- Proof-only comparison with an old observed frame. The old root
table only certifies the exact phases chosen by the supplied quotient
word; the quotient call does not construct or consume that table. -/
theorem mounted_same_phase (f : DenseMaskRow K s) (hf : φ f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (hdw : F.natDegree ≤ s) (hsp : F.Splits)
    (hs : F.Separable) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (ζ : K) (d : ℕ) (α : J → K) (out : DenseOrbitAllGrades.Output K Q u v)
    (r : ℕ) (target : DenseMaskRow K v) (rho : DenseMaskRow K F.natDegree)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (hroot : ∀ j, F.IsRoot (tp j))
    (old : DenseReducedN4Leading.Input K Q m s)
    (hOld : MountedReachedFrame.mountReached port f ζ d α tp out r target = some old)
    (hPhase : ∀ j, (QuotientBranchResidues.model f hf hm hd (tp j) (hroot j)).eval rho =
      old.finite.roots[j.val])
    (hρ : QuotientBranchFrame.checkRoot (q := Q) f cardK target out.ready.selected rho = true) :
    QuotientObservedLeading.mount f cardK target out.ready.selected r ζ rho
      d (-out.ready.inf) α out.rows =
        some ⟨out.rows,old.finite.finite,normLeadingEntries old.leading⟩ := by
  let oldRaw := DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages
  have H : oldRaw.bind (DenseReducedN4Leading.mount f target d (-out.ready.inf) α) = some old := hOld
  cases hR : oldRaw with
  | none => rw [hR,Option.bind_none] at H; cases H
  | some fin =>
    rw [hR,Option.bind_some] at H
    have Hlead : (DenseReducedN4Leading.prepare f target d (-out.ready.inf) α fin.rows).map
        (fun b => DenseReducedN4Leading.Input.mk fin b) = some old := H
    cases hL : DenseReducedN4Leading.prepare f target d (-out.ready.inf) α fin.rows with
    | none => rw [hL,Option.map_none] at Hlead; cases Hlead
    | some b =>
      rw [hL,Option.map_some] at Hlead
      have hEq : old = DenseReducedN4Leading.Input.mk fin b := (Option.some.inj Hlead).symm
      have Hf := hR
      change DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages =
        some fin at Hf
      unfold DenseReducedN4Frame.fromPackets at Hf
      cases hxs : runRoundedBranchRootTable port target out.ready.selected tp with
      | none => rw [hxs,Option.bind_none] at Hf; cases Hf
      | some roots =>
        rw [hxs,Option.bind_some] at Hf
        let read := roundedBranchReweighted roots (DenseReducedN4Frame.frozenTable f tp
          (fun j => roundedBranchWeight out.ready.selected (tp j) r) ζ out.rows)
        change (denseBranchCRTAssemble f tp read).map
          (fun mat => DenseReducedN4Frame.Output.mk roots mat out.rows out.stages) = some fin at Hf
        cases hMat : denseBranchCRTAssemble f tp read with
        | none => rw [hMat,Option.map_none] at Hf; cases Hf
        | some mat =>
          rw [hMat,Option.map_some] at Hf
          have hFin : fin = DenseReducedN4Frame.Output.mk roots mat out.rows out.stages :=
            (Option.some.inj Hf).symm
          have hPhase' (j : Fin m) :
              (QuotientBranchResidues.model f hf hm hd (tp j) (hroot j)).eval rho = roots[j.val] := by
            simpa only [hEq,hFin] using hPhase j
          have hMat' : denseBranchCRTAssemble f tp
              (roundedBranchReweighted roots
                (denseRootFreeBranchResidues f tp
                  (fun j => roundedBranchWeight out.ready.selected (tp j) r) ζ
                  (fun i b => (out.rows i b).1))) = some mat := by
            simpa only [read,DenseReducedN4Frame.frozenTable_exact] using hMat
          have hNew := QuotientBranchFrame.mount_eq_reference f hf hm hd hsp hs hdw cardK hcard
            target out.rows out.ready.selected r ζ rho tp hprod roots hroot hPhase' hρ mat hMat'
          have hLead : DenseReducedN4Leading.mount f target d (-out.ready.inf) α
              (DenseReducedN4Frame.Output.mk roots mat out.rows out.stages) = some old := by
            rw [← hFin]; exact H
          obtain ⟨hMount,_⟩ := QuotientObservedLeading.mount_same_input f cardK target
            out.ready.selected r ζ rho d (-out.ready.inf) α
            (DenseReducedN4Frame.Output.mk roots mat out.rows out.stages) old hNew hLead
          simpa only [hEq,hFin] using hMount

set_option maxHeartbeats 850000 in
theorem run_matches (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (hdw : F.natDegree ≤ s) (hsp : F.Splits)
    (hs : F.Separable) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (ζ : K) (d : ℕ) (α : J → K) (out : DenseOrbitAllGrades.Output K Q u v)
    (r : ℕ) (target : DenseMaskRow K v) (rho : DenseMaskRow K F.natDegree) (shift : J → ℕ)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (hroot : ∀ j, F.IsRoot (tp j))
    (old : DenseReducedN4Leading.Input K Q m s)
    (hOld : MountedReachedFrame.mountReached port f ζ d α tp out r target = some old)
    (hPhase : ∀ j, (QuotientBranchResidues.model f hf hm hd (tp j) (hroot j)).eval rho =
      old.finite.roots[j.val])
    (hρ : QuotientBranchFrame.checkRoot (q := Q) f cardK target out.ready.selected rho = true) :
    run F hn f cardK ζ d α out r target rho shift =
      MountedReachedN4.receive (F := F) hn f ζ target out shift old := by
  have hMount := mounted_same_phase f hf hm hd hdw hsp hs cardK hcard ζ d α out r target rho
    port tp hprod hroot old hOld hPhase hρ
  unfold run
  rw [hMount]
  simpa only [bind,Option.bind_some] using receive_same_word F hn f ζ target out shift old

end Compare
end PrimeFieldFactorization.RiemannRoch.QuotientReachedReceive
