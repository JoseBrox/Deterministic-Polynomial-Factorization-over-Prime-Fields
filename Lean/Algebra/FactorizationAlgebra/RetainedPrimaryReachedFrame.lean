module

public import FactorizationAlgebra.RetainedPrimaryReachedOwner
public import FactorizationAlgebra.RetainedMountedReachedFrame
public import FactorizationAlgebra.RetainedReachedWindowNorm

/-! Mount the exact returned owner tuple of the literal field handoff.
The actual norm of its nonmonic target and the mapped orbit suffice for
the reached norm promise. No prior geometric history is reconstructed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedFrame
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar run NextGeometry orbit_word_nonzero)
open FinishedFieldHandoff (Finished mapWord)
open PrimaryCoefficientHandoff (Window depth)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "K" => Next T
local notation "Kb" => RatFunc K
local notation "φ" => denseCertificatePolynomial

local instance primaryFrameOldDecEq : DecidableEq (Old T) := Classical.decEq _
local instance primaryFrameNextDecEq : DecidableEq K := Classical.decEq _
local instance primaryFrameNextFintype : Fintype K :=
  let : Finite K := Nat.finite_of_card_ne_zero (by
    change Nat.card (Window p Q (ell+1) T.omega) ≠ 0
    rw [PrimaryBinomialField.card_at T.prime]
    exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne')
  Fintype.ofFinite K

variable {u s m : ℕ}

/-- The original grade/target call is bound once to the unchanged
finite-and-leading mount, before any subsequent solver invocation. -/
def runMount (port : RetainedScalarRootPort K Q)
    (α : J → K) (tp : Fin m → K) (b : Finished (Old T) Q u s) :=
  (run T b).bind fun (out,r,target) =>
    MountedReachedFrame.mountReached port (mapWord (scalar T) b.cover)
      (scalar T b.zeta) b.d α tp out r target

theorem runMount_of_handoff_none (port : RetainedScalarRootPort K Q)
    (α : J → K) (tp : Fin m → K) (b : Finished (Old T) Q u s)
    (h : run T b = none) : runMount T port α tp b = none := by simp [runMount,h]

theorem runMount_of_root_none (port : RetainedScalarRootPort K Q)
    (α : J → K) (tp : Fin m → K) (b : Finished (Old T) Q u s) (out r target)
    (h : run T b = some (out,r,target))
    (hNone : runRoundedBranchRootTable port target out.ready.selected tp = none) :
    runMount T port α tp b = none := by
  rw [runMount,h,Option.bind_some]
  exact MountedReachedFrame.mountReached_root_reject port (mapWord (scalar T) b.cover)
    (scalar T b.zeta) b.d α tp out r target hNone

/-- The selected coordinate, infinity coefficient and the common
denominator all read back from the single exact handoff. No mounted
frame or second grade traversal is a premise. -/
theorem handoff_readback (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (h : run T b = some (out,b.r,target)) :
    out.ready.selected = scalar T b.selected ∧ out.ready.inf = b.inf ∧
      ∀ i j, φ (out.rows i j).1.den =
        C ((Q : ℕ) : K) * (φ (mapWord (scalar T) b.cover) * φ out.ready.g) := by
  change FinishedFieldHandoff.advance (scalar T) T.prime.one_lt b = some (out,b.r,target) at h
  unfold FinishedFieldHandoff.advance at h
  obtain ⟨o,hBuild,H⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp H
  have heq : o = out := congrArg Prod.fst he
  subst o
  have hDen := DenseOrbitAllGrades.build_den _ _ _ _ _ _ _ _ hBuild
  have hFields : out.ready.selected = scalar T b.selected ∧ out.ready.inf = b.inf := by
    unfold DenseOrbitAllGrades.build at hBuild
    split at hBuild
    · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp hBuild
      subst out
      exact ⟨rfl,rfl⟩
    · contradiction
  exact ⟨hFields.1,hFields.2,hDen⟩

variable {F : (Next T)[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
local notation "G" target => algebraMap (Next T)[X] (RatFunc (Next T)) (φ target)

/-- The normalized target is the actual scalar multiple of the
unchanged orbit polynomial as written by the reached Hasse read. -/
theorem issued_target_factor (b : Finished (Old T) Q u s) (j : (Old T)[X])
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T)) :
    φ target =
      C (scalar T ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected)) *
        (j * (X-C b.selected)^b.r).map (scalar T) := by
  rw [hTarget, mul_assoc (C _), Polynomial.map_mul, Polynomial.map_C]

/-- The issued orbit identity and same literal target norm give the
N0 promise directly, without rebuilding a previous `postNormLift`. -/
theorem issued_promise (b : Finished (Old T) Q u s) (W : V) (j : (Old T)[X])
    (hGeom : NextGeometry T D hs hq b W j)
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T))
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = G target) :
    ∃ (E₀ : V) (v : Lˣ), W = coverPrincipalFinsupp D v +
      (E₀-coverPrincipalFinsuppDeck D E₀) ∧ Algebra.norm Kb (v : L) = G target := by
  let P := (j * (X-C b.selected)^b.r).map (scalar T)
  let c := scalar T ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected)
  let raw := Units.mk0 (coverPolynomial F Q P)
    (basePolynomial_map_ne_zero (orbit_word_nonzero T b j hGeom.offmark))
  have hC : φ target = C c * P := issued_target_factor T b j target hTarget
  have ha' : Algebra.norm Kb (a : L) = algebraMap K[X] Kb (C c * P) := by
    rwa [← hC]
  have hb : (raw : L) = algebraMap Kb L (algebraMap K[X] Kb P) := rfl
  rw [hC]
  exact reachedNormPromise_of_scaled_norm D W P c raw hb hGeom.orbit a ha'

include D hs in
/-- The same global norm witness supplies roots at all off-mark
places from the authenticated regular and nonzero scalars. No
separate local-unit or successful-root reply is required. -/
theorem rootTable_of_norm (port : RetainedScalarRootPort K Q) {v : ℕ}
    (target : DenseMaskRow K v) (t : K) (tp : Fin m → K) (r : ℕ)
    (hMarks : ∀ i, F.IsRoot (tp i))
    (hAuth : RoundedBranchScalarsAuth F (G target) target t tp r)
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = G target) :
    ∃ xs, runRoundedBranchRootTable port target t tp = some xs := by
  apply (roundedBranchRootTable_exists_iff port target t tp hAuth.nonzero).mpr
  intro i hi
  let z := tp i
  have hz : F.IsRoot z := hMarks i
  have hReg := hAuth.regular i
  have hRes := hAuth.residue i
  rw [roundedBranchWeight,ite_eq_right hi] at hReg hRes
  simp only [branchNormUnitPart,zpow_zero,div_one,roundedBranchScalar,ite_eq_right hi] at hReg hRes
  have hNZ := hAuth.nonzero i
  rw [roundedBranchScalar,ite_eq_right hi] at hNZ
  have hnum : (G target).num.eval z ≠ 0 := by
    intro hzero
    change (G target).num.eval z / (G target).denom.eval z = _ at hRes
    rw [hzero,zero_div] at hRes
    exact hNZ hRes.symm
  obtain ⟨_,localUnit,_,hPower⟩ := FinishedFieldHandoff.regular_norm_witness_unit D hs T.prime z hz
    (a : L) a.ne_zero (G target) ha hReg hnum
  exact ⟨_,hPower.trans hRes⟩

set_option maxHeartbeats 1500000 in
/-- Mount the single tuple returned by the previously sealed owner
handoff. The usual finite and normalized leading frame is proved for
that same tuple and true norm, not an independently built target. -/
theorem from_return_cols (port : RetainedScalarRootPort K Q) (b : Finished (Old T) Q u s)
    (hd : b.d = d) (hf : φ (mapWord (scalar T) b.cover) = F) (hv : 1 < s)
    (hζ : scalar T b.zeta = D.zeta) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (W : V) (j : (Old T)[X]) (hGeom : NextGeometry T D hs hq b W j)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRun : run T b = some (out,b.r,target))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T))
    (hAuth : RoundedBranchScalarsAuth F (G target) target (scalar T b.selected) tp b.r)
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = G target) :
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
      runMount T port D.alpha tp b = some input ∧
      runRoundedBranchRootTable port target (scalar T b.selected) tp = some input.finite.roots ∧
      row.target = (G target) ∧ input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp T.prime row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row ∧
      (∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
        denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1) := by
  subst d
  obtain ⟨hSel,hInf,_⟩ := handoff_readback T b out target hRun
  have hPromise := issued_promise T D hs hq b W j hGeom target hTarget a ha
  obtain ⟨xs,hXs⟩ := rootTable_of_norm T D hs port target (scalar T b.selected) tp b.r
    (cubicBranch_originalRoot tp hprod) hAuth a ha
  obtain ⟨input,row,hMounted,hRoots,hG,hRows',hStages,_,hWidths,hFinite,hLead,hCols⟩ :=
    MountedReachedFrame.mountReached_of_promise_cols D hs hq port (mapWord (scalar T) b.cover) hf hv
      (scalar T b.selected) tp hprod T.prime T.odd W out hSel
      (fun i => (hGeom.sheets i).trans hInf.symm) hRows b.r target hAuth hPromise xs hXs
  refine ⟨input,row,?_,hRoots,hG,hRows',hStages,hWidths,hFinite,hLead,hCols⟩
  rw [runMount,hRun,Option.bind_some]
  change MountedReachedFrame.mountReached port (mapWord (scalar T) b.cover)
    (scalar T b.zeta) b.d D.alpha tp out b.r target = some input
  rw [hζ]
  exact hMounted

theorem from_return (port : RetainedScalarRootPort K Q) (b : Finished (Old T) Q u s)
    (hd : b.d = d) (hf : φ (mapWord (scalar T) b.cover) = F) (hv : 1 < s)
    (hζ : scalar T b.zeta = D.zeta) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (W : V) (j : (Old T)[X]) (hGeom : NextGeometry T D hs hq b W j)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRun : run T b = some (out,b.r,target))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (hTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T))
    (hAuth : RoundedBranchScalarsAuth F (G target) target (scalar T b.selected) tp b.r)
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = G target) :
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
      runMount T port D.alpha tp b = some input ∧
      runRoundedBranchRootTable port target (scalar T b.selected) tp = some input.finite.roots ∧
      row.target = (G target) ∧ input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp T.prime row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row := by
  obtain ⟨input,row,hMounted,hRoots,hG,hRows',hStages,hWidths,hFinite,hLead,_⟩ :=
    from_return_cols T D hs hq port b hd hf hv hζ tp hprod W j hGeom out target
      hRun hRows hTarget hAuth a ha
  exact ⟨input,row,hMounted,hRoots,hG,hRows',hStages,hWidths,hFinite,hLead⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedFrame
