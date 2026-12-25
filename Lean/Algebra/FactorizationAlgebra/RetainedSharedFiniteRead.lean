import FactorizationAlgebra.RetainedMarkedSeedMembership

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseReducedN4Frame

variable {K : Type} [Field K] [DecidableEq K] {n s z m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

/-- Literal equality of decoded denominator words suffices even
when their finite storage widths differ. -/
private theorem firstHasse_transport (a : DenseMaskRow K s) (b : DenseMaskRow K v)
    (t : K) (m₀ : ℕ) (h : φ a = φ b) (ha : denseBranchFirstHasse a t = some m₀) :
    denseBranchFirstHasse b t = some m₀ := by
  have E (k : ℕ) : denseMarkedHasse a t k = denseMarkedHasse b t k := by
    rw [denseMarkedHasse_exact,denseMarkedHasse_exact,h]
  obtain ⟨h0,_,hLower⟩ := (denseBranchFirstHasse_some a t m₀).mp ha
  have hn : denseMarkedHasse b t m₀ ≠ 0 := (E m₀) ▸ h0
  have hv : m₀ < v := by
    by_contra! h'
    exact hn (denseBranchHasse_outside b t h')
  exact (denseBranchFirstHasse_some b t m₀).mpr ⟨hn,hv,fun k hk => (E k) ▸ hLower k hk⟩

structure SharedMark (K : Type) where
  index : ℕ
  lead : K
  derivative : K

/-- The order, denominator coefficient and cover derivative are
computed once at each original mark. -/
def sharedMark (f : DenseMaskRow K s) (den : DenseMaskRow K v) (t : K) : Option (SharedMark K) :=
  (denseBranchFirstHasse den t).map fun i =>
    ⟨i,denseMarkedHasse den t i,denseMarkedHasse f t 1⟩

def sharedMarks (f : DenseMaskRow K s) (den : DenseMaskRow K v) (tp : Fin m → K) :
    Option (Vector (SharedMark K) m) :=
  let slots := Vector.ofFn fun j => sharedMark f den (tp j)
  if h : ∀ j : Fin m, (slots[j.val]).isSome then
    some (Vector.ofFn fun j => slots[j.val].get (h j))
  else none

private theorem sharedMarks_ready (f : DenseMaskRow K s) (den : DenseMaskRow K v)
    (tp : Fin m → K) (h : ∀ j, ∃ i, denseBranchFirstHasse den (tp j) = some i) :
    ∃ ms, sharedMarks f den tp = some ms ∧
      ∀ j : Fin m, ∃ i, denseBranchFirstHasse den (tp j) = some i ∧
        ms[j.val] = ⟨i,denseMarkedHasse den (tp j) i,denseMarkedHasse f (tp j) 1⟩ := by
  let slots := Vector.ofFn fun j => sharedMark f den (tp j)
  have hall (j : Fin m) : (slots[j.val]).isSome := by
    obtain ⟨i,hi⟩ := h j
    simp [slots,sharedMark,hi]
  let ms := Vector.ofFn fun j : Fin m => slots[j.val].get (hall j)
  refine ⟨ms,by unfold sharedMarks; rw [dite_eq_left hall],?_⟩
  intro j
  obtain ⟨i,hi⟩ := h j
  have hs : slots[j.val] = some ⟨i,denseMarkedHasse den (tp j) i,denseMarkedHasse f (tp j) 1⟩ := by
    simp [slots,sharedMark,hi]
  exact ⟨i,hi,by simp [ms,Option.get_of_eq_some _ hs]⟩

/-- On an admitted column, read the single requested numerator
coefficient. The old lower probes are not re-executed. -/
def sharedColumnValue (p : DenseMarkedBranchColumn K Q) (t : K) (w : ℤ)
    (ζ : K) (mark : SharedMark K) (s b : J) : K :=
  let a := denseBranchRowExponent w s b
  let k := (mark.index : ℤ) - a.2
  if k < 0 then 0
  else ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ)) * mark.derivative^a.2 *
    denseMarkedHasse (p.num a.1) t k.toNat / mark.lead

private theorem sharedColumnValue_eq (p : DenseMarkedBranchColumn K Q) (t : K) (w : ℤ)
    (ζ deriv : K) (s b : J) (i : ℕ) (hi : denseBranchFirstHasse p.den t = some i)
    (hValid : (denseBranchColumnResidue p t w ζ 1 deriv s b).isSome) :
    denseBranchColumnResidue p t w ζ 1 deriv s b =
      some (sharedColumnValue p t w ζ ⟨i,denseMarkedHasse p.den t i,deriv⟩ s b) := by
  unfold denseBranchColumnResidue denseBranchResidue at hValid ⊢
  unfold sharedColumnValue
  dsimp only at hValid ⊢
  rw [hi] at hValid ⊢
  let a := denseBranchRowExponent w s b
  let k := (i : ℤ)-a.2
  let v₀ := ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ)) * (1 : K)^b.val * deriv^a.2 *
    denseMarkedHasse (p.num a.1) t k.toNat / denseMarkedHasse p.den t i
  let v := ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ)) * deriv^a.2 *
    denseMarkedHasse (p.num a.1) t k.toNat / denseMarkedHasse p.den t i
  change (if k < 0 then some 0 else
    if denseBranchBelowZero (p.num a.1) t k.toNat then some v₀ else none).isSome at hValid
  change (if k < 0 then some 0 else
    if denseBranchBelowZero (p.num a.1) t k.toNat then some v₀ else none) =
      some (if k < 0 then 0 else v)
  by_cases hk : k < 0
  · rw [ite_eq_left hk,ite_eq_left hk]
  · have H : denseBranchBelowZero (p.num a.1) t k.toNat = true := by
      by_contra! H
      simp only [ite_eq_right hk,ite_eq_right H,Option.isSome_none,Bool.false_eq_true] at hValid
    rw [ite_eq_right hk,ite_eq_right hk,ite_eq_left H]
    simp [v₀,v]

/-- Same numerical interpolation without an Option-tag pass over
the complete slot table. -/
def interpolateShared (f : DenseMaskRow K s) (tp : Fin m → K)
    (read : Fin m → Ix → Ix → K) : Ix → Ix → DenseMaskRow K s :=
  let weights := Vector.ofFn fun j : Fin m => denseBranchCRTWeight f (tp j)
  fun sb ij => denseMaskFreeze fun k =>
    ∑ j : Fin m, read j sb ij * weights[j.val] k

/-- This entry is for an authenticated finite frame. The root and
per-mark initial denominator scans remain guarded. Once admitted,
no individual lower probes or slot-presence guard are computed. -/
def fromPacketsShared (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (target : DenseMaskRow K z) (t : K) (tp : Fin m → K)
    (r : ℕ) (ζ : K) (rows : J → J → DenseReducedGrades.Entry K Q)
    (stages : ℕ) : Option (Output K Q m s) :=
  (runRoundedBranchRootTable port target t tp).bind fun xs =>
    (sharedMarks f (rows 0 0).1.den tp).map fun marks =>
      let table := Vector.ofFn fun j : Fin m => Vector.ofFn fun b : J =>
        Vector.ofFn fun a : J => Vector.ofFn fun i : J =>
          sharedColumnValue (rows i b).1 (tp j) (roundedBranchWeight t (tp j) r) ζ marks[j.val] a b
      let read : Fin m → Ix → Ix → K := fun j sb ij =>
        if ij.1 = sb.2 then xs[j.val]^sb.2.val*table[j.val][sb.2.val][sb.1.val][ij.2.val] else 0
      ⟨xs,interpolateShared f tp read,rows,stages⟩

/-- The guarded original result is a proof premise, not a second
runtime mount. With the common denominator authenticated, the
alternative reproduces the exact finite rows and all kept fields. -/
theorem fromPacketsShared_eq_of_success (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (target : DenseMaskRow K z) (t : K) (tp : Fin m → K)
    (r : ℕ) (ζ : K) (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hDen : ∀ i b, φ (rows i b).1.den = φ (rows 0 0).1.den)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs)
    (out : Output K Q m s) (hOld : fromPackets port f target t tp r ζ rows stages = some out) :
    fromPacketsShared port f target t tp r ζ rows stages = some out := by
  let wt := fun j => roundedBranchWeight t (tp j) r
  let tab := frozenTable f tp wt ζ rows
  let read := roundedBranchReweighted xs tab
  have H : (denseBranchCRTAssemble f tp read).map (fun M => (⟨xs,M,rows,stages⟩ : Output K Q m s)) =
      some out := by
    simpa only [fromPackets,hx,Option.bind_some] using hOld
  obtain ⟨M,hM,ho⟩ := Option.map_eq_some_iff.mp H
  have hPresent (j : Fin m) (sb ij : Ix) : (read j sb ij).isSome := by
    cases h : read j sb ij with
    | some c => rfl
    | none =>
      exact False.elim ((by rw [hM]; simp : denseBranchCRTAssemble f tp read ≠ none)
        ((denseBranchCRTAssemble_none_iff f tp read).mpr ⟨j,sb,ij,h⟩))
  have hRaw (j : Fin m) (a b i : J) :
      (denseBranchColumnResidue (rows i b).1 (tp j) (wt j) ζ 1
        (denseMarkedHasse f (tp j) 1) a b).isSome := by
    have H := hPresent j (a,b) (b,i)
    simpa [read,tab,roundedBranchReweighted,frozenTable_exact,denseRootFreeBranchResidues,
      denseBranchSourceResidues] using H
  have hScan (j : Fin m) : ∃ ℓ, denseBranchFirstHasse (rows 0 0).1.den (tp j) = some ℓ := by
    have h := hRaw j 0 0 0
    cases he : denseBranchFirstHasse (rows 0 0).1.den (tp j) with
    | none => simp [denseBranchColumnResidue,denseBranchResidue,he] at h
    | some ℓ => exact ⟨ℓ,rfl⟩
  obtain ⟨ms,hMarks,hMs⟩ := sharedMarks_ready f (rows 0 0).1.den tp hScan
  let direct : Fin m → Ix → Ix → K := fun j sb ij =>
    if ij.1 = sb.2 then xs[j.val]^sb.2.val*
      sharedColumnValue (rows ij.2 sb.2).1 (tp j) (wt j) ζ ms[j.val] sb.1 sb.2
    else 0
  have hEq : read = fun j sb ij => some (direct j sb ij) := by
    funext j sb ij
    by_cases h : ij.1 = sb.2
    · obtain ⟨ℓ,hℓ,hm⟩ := hMs j
      have hScan' := firstHasse_transport _ _ (tp j) ℓ (hDen ij.2 sb.2).symm hℓ
      have hLead : denseMarkedHasse (rows 0 0).1.den (tp j) ℓ =
          denseMarkedHasse (rows ij.2 sb.2).1.den (tp j) ℓ := by
        rw [denseMarkedHasse_exact,denseMarkedHasse_exact,hDen ij.2 sb.2]
      simp only [read,tab,direct,roundedBranchReweighted,ite_eq_left h,DenseReducedN4Frame.frozenTable_exact]
      change (denseBranchColumnResidue (rows ij.2 sb.2).1 (tp j) (wt j) ζ 1
        (denseMarkedHasse f (tp j) 1) sb.1 sb.2).map _ = _
      rw [sharedColumnValue_eq _ _ _ _ _ _ _ _ hScan' (hRaw j sb.1 sb.2 ij.2),hm,hLead]
      rfl
    · simp [read,roundedBranchReweighted,h,direct]
  have hInterp : denseBranchCRTAssemble f tp read = some (interpolateShared f tp direct) := by
    rw [hEq]
    simp [denseBranchCRTAssemble,interpolateShared]
  have hMatrix : interpolateShared f tp direct = M := Option.some.inj (hInterp.symm.trans hM)
  unfold fromPacketsShared
  rw [hx,Option.bind_some,hMarks]
  simp only [Option.map_some,Vector.getElem_ofFn]
  change some (⟨xs,interpolateShared f tp direct,rows,stages⟩ : Output K Q m s) = some out
  rw [hMatrix,ho]

end DenseReducedN4Frame
end PrimeFieldFactorization.RiemannRoch

open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseReducedN4Frame

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial
local notation "B" => CoverAffineIntegral F Q
local notation "L" => CoverFunctionField F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

/-- On the authentic marked branch, the old finite acceptance is
proved from the same literal build and admitted roots. The proof
is not an additional finite mount in the new executable. -/
theorem fromPacketsShared_of_marked_build (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (t : K) (ht : F.IsRoot t)
    (inf : ℤ) (seed : DensePivotRun.State K Q u)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s d n))
    (hBuild : DenseOrbitAllGrades.build hn f D.zeta d t inf seed = some out) (r : ℕ)
    (hSeed : ∀ i, DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows seed i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r)
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s d n))
    (hRead : readRoundedHasseTarget f out.ready.g t r = some target)
    {m : ℕ} (tp : Fin m → K) (hRoot : ∀ j, F.IsRoot (tp j))
    (hOff : ∀ j, tp j ≠ t → (φ target).eval (tp j) ≠ 0)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs) :
    ∃ frame, fromPacketsShared port f target t tp r D.zeta out.rows out.stages = some frame ∧
      fromPackets port f target t tp r D.zeta out.rows out.stages = some frame := by
  obtain ⟨frame,hFrame⟩ := DenseOrbitSlot.finiteFrame_of_marked_build D hs hq port hn f hf t ht inf
    seed out hBuild r hSeed target hRead tp hRoot hOff xs hx
  have hDen (i b : J) : φ (out.rows i b).1.den = φ (out.rows 0 0).1.den :=
    (DenseOrbitSlot.built_denominator_literal hn f D.zeta d t inf seed out hBuild i b).trans
      (DenseOrbitSlot.built_denominator_literal hn f D.zeta d t inf seed out hBuild 0 0).symm
  exact ⟨frame,fromPacketsShared_eq_of_success port f target t tp r D.zeta out.rows out.stages
    hDen xs hx frame hFrame,hFrame⟩

end
end DenseReducedN4Frame
end PrimeFieldFactorization.RiemannRoch
