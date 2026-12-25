import FactorizationAlgebra.RetainedAllSheetLeading
import FactorizationAlgebra.RetainedSharedFiniteRead

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseReducedN4Leading

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s z m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

/-- The denominator has already been measured. Each numerator row
contributes one cached weighted degree and coefficient, reused by the
height, zero test and all index-zero sheet values. -/
def readAllSheetsWithDenom (d : ℕ) (α : J → K) (p : DenseMarkedBranchColumn K Q)
    (m w : ℤ) (degree : ℕ) (lead : K) : Option (J → K) :=
  if lead = 0 then none
  else
    let num := Vector.ofFn fun i : J =>
      let row := p.num i
      let n := denseMaskDegree row
      (n + i.val*d, denseCertificateRead row n)
    let ent : J → ℕ × K := fun i => num[i.val]
    let H := (Finset.univ.filter fun i : J => (ent i).2 ≠ 0).sup (fun i => (ent i).1)
    let k := (H : ℤ) - degree - m - w
    if (∀ i, (ent i).2 = 0) ∨ k < 0 then some fun _ => 0
    else if k = 0 then
      let inv := lead⁻¹
      some fun j => (∑ i : J, if (ent i).1 = H then (ent i).2 * (α j)^i.val else 0) * inv
    else none

/-- Cache reuse preserves the full result, with no restriction on
degree, denominator lead or the supplied sheet list. -/
theorem readAllSheetsWithDenom_eq_uncached (d : ℕ) (α : J → K) (p : DenseMarkedBranchColumn K Q)
    (m w : ℤ) (degree : ℕ) (lead : K) :
    readAllSheetsWithDenom d α p m w degree lead =
      let k := (denseNormJetHeight d p : ℤ) - degree - m - w
      if lead = 0 then none
      else if (∀ i, denseNormLead (p.num i) = 0) ∨ k < 0 then some fun _ => 0
      else if k = 0 then some fun j => jetZero d p (α j) / lead
      else none := by
  simp only [readAllSheetsWithDenom, Vector.getElem_ofFn, denseNormJetWeight,
    denseNormLead, denseNormJetHeight, jetZero, div_eq_mul_inv]
  rfl

private theorem readAllSheetsWithDenom_eq (f : DenseMaskRow K s)
    (d : ℕ) (α : J → K) (p : DenseMarkedBranchColumn K Q)
    (m w : ℤ) (degree : ℕ) (lead : K)
    (hd : degree = denseMaskDegree p.den) (hl : lead = denseNormLead p.den) :
    readAllSheetsWithDenom d α p m w degree lead = readAllSheets f d α p m w := by
  rw [readAllSheetsWithDenom_eq_uncached]
  subst degree
  subst lead
  rfl

/-- Freeze one shared denominator measurement before the column
loop. The separate target gauge is still the target's own lead. -/
def prepareColumnsSharedDen (target : DenseMaskRow K z) (d : ℕ)
    (pole : ℤ) (α : J → K) (rows : J → J → DenseReducedGrades.Entry K Q) :
    Option (Ix → Matrix J J K) :=
  let den := (rows 0 0).1.den
  let degree := denseMaskDegree den
  let lead := denseCertificateRead den degree
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    let e := rows i b
    readAllSheetsWithDenom d α e.1 (-((e.2 : ℕ) : ℤ)) (-(b.val : ℤ)*pole) degree lead
  let cols : Ix → Option (J → K) := fun i => tab[i.1.val][i.2.val]
  if ∀ i, (cols i).isSome then
    some (normalizeColumns target (fun i j => (cols i).map (fun c => c j)))
  else none

theorem prepareColumnsSharedDen_eq (f : DenseMaskRow K s)
    (target : DenseMaskRow K z) (d : ℕ) (pole : ℤ) (α : J → K)
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hDen : ∀ i b, φ (rows i b).1.den = φ (rows 0 0).1.den) :
    prepareColumnsSharedDen target d pole α rows =
      prepareColumnsAllSheets f target d pole α rows := by
  let den := (rows 0 0).1.den
  have E (i b : J) : readAllSheetsWithDenom d α (rows i b).1
      (-(((rows i b).2 : ℕ) : ℤ)) (-(b.val : ℤ)*pole)
      (denseMaskDegree den) (denseCertificateRead den (denseMaskDegree den)) =
        readAllSheets f d α (rows i b).1 (-(((rows i b).2 : ℕ) : ℤ)) (-(b.val : ℤ)*pole) := by
    apply readAllSheetsWithDenom_eq
    · change denseMaskDegree (rows 0 0).1.den = _
      rw [denseMaskDegree_exact,denseMaskDegree_exact,hDen i b]
    · change denseNormLead (rows 0 0).1.den = _
      rw [denseNormLead_exact,denseNormLead_exact,hDen i b]
  dsimp only [den] at E
  simp only [prepareColumnsSharedDen,prepareColumnsAllSheets,Vector.getElem_ofFn,E]

def mountSharedDen (target : DenseMaskRow K z) (d : ℕ) (pole : ℤ) (α : J → K)
    (out : DenseReducedN4Frame.Output K Q m s) : Option (Input K Q m s) :=
  (prepareColumnsSharedDen target d pole α out.rows).map fun M =>
    ⟨out,Fintype.linearCombination K M⟩

theorem mountSharedDen_eq (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (f : DenseMaskRow K s) (hf : φ f = F)
    (target : DenseMaskRow K z) (pole : ℤ) (out : DenseReducedN4Frame.Output K Q m s)
    (hDen : ∀ i b, φ (out.rows i b).1.den = φ (out.rows 0 0).1.den) :
    mountSharedDen target d pole D.alpha out = mount f target d pole D.alpha out := by
  calc
    _ = mountAllSheets f target d pole D.alpha out := by
      unfold mountSharedDen mountAllSheets
      rw [prepareColumnsSharedDen_eq f target d pole D.alpha out.rows hDen]
    _ = _ := mountAllSheets_eq D hq f hf target pole out

end DenseReducedN4Leading

namespace MountedReachedFrame

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- Root admission remains first. The finite interpolation and the
leading read both reuse their own shared denominator measurements. -/
def mountReachedShared (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v) :
    Option (DenseReducedN4Leading.Input K Q m s) :=
  (DenseReducedN4Frame.fromPacketsShared port f target out.ready.selected tp r ζ out.rows out.stages).bind
    (DenseReducedN4Leading.mountSharedDen target d (-out.ready.inf) α)

/-- On the authentic accepted finite packet, the combined shortcut
preserves the original reached mount, even when leading refuses. -/
theorem mountReachedShared_eq_of_finite (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (hf : φ f = F) (ζ : K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v)
    (hDen : ∀ i b, φ (out.rows i b).1.den = φ (out.rows 0 0).1.den)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target out.ready.selected tp = some xs)
    (frame : DenseReducedN4Frame.Output K Q m s)
    (hFinite : DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages =
      some frame) :
    mountReachedShared port f ζ d D.alpha tp out r target =
      mountReached port f ζ d D.alpha tp out r target := by
  have h := hFinite
  unfold DenseReducedN4Frame.fromPackets at h
  rw [hx,Option.bind_some] at h
  obtain ⟨M,_,he⟩ := Option.map_eq_some_iff.mp h
  have hRows : frame.rows = out.rows :=
    (congrArg (fun x : DenseReducedN4Frame.Output K Q m s => x.rows) he).symm
  have H := DenseReducedN4Frame.fromPacketsShared_eq_of_success port f target out.ready.selected
    tp r ζ out.rows out.stages hDen xs hx frame hFinite
  unfold mountReachedShared mountReached
  rw [H,hFinite,Option.bind_some]
  exact DenseReducedN4Leading.mountSharedDen_eq D hq f hf target (-out.ready.inf) frame
    (fun i b => by rw [hRows]; exact hDen i b)

noncomputable section

open IsDedekindDomain
local notation "B" => CoverAffineIntegral F Q
local notation "L" => CoverFunctionField F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

/-- On the actual marked build, prove the combined shortcut using
the same Hasse normalization and admitted roots. This is a proof
of the returned Option, not a second finite or leading mount. -/
theorem mountReachedShared_eq_of_marked_build (D : SplitKummerInfinityData F Q d)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (t : K) (ht : F.IsRoot t)
    (inf : ℤ) (seed : DensePivotRun.State K Q u)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s d n))
    (hBuild : DenseOrbitAllGrades.build hn f D.zeta d t inf seed = some out) (r : ℕ)
    (hSel : out.ready.selected = t)
    (hSeed : ∀ i, DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows seed i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r)
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s d n))
    (hRead : readRoundedHasseTarget f out.ready.g t r = some target)
    (tp : Fin m → K) (hRoot : ∀ j, F.IsRoot (tp j))
    (hOff : ∀ j, tp j ≠ t → (φ target).eval (tp j) ≠ 0)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs) :
    mountReachedShared port f D.zeta d D.alpha tp out r target =
      mountReached port f D.zeta d D.alpha tp out r target := by
  obtain ⟨frame,_,hFinite⟩ := DenseReducedN4Frame.fromPacketsShared_of_marked_build D hs hq
    port hn f hf t ht inf seed out hBuild r hSeed target hRead tp hRoot hOff xs hx
  have hDen (i b : J) : φ (out.rows i b).1.den = φ (out.rows 0 0).1.den :=
    (DenseOrbitSlot.built_denominator_literal hn f D.zeta d t inf seed out hBuild i b).trans
      (DenseOrbitSlot.built_denominator_literal hn f D.zeta d t inf seed out hBuild 0 0).symm
  exact mountReachedShared_eq_of_finite D hq port f hf D.zeta tp out r target hDen xs
    (by rwa [hSel]) frame (by rwa [hSel])

end

end MountedReachedFrame
end PrimeFieldFactorization.RiemannRoch
