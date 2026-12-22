module

public import FactorizationAlgebra.RetainedMountedReachedFrame
public import FactorizationAlgebra.RetainedDenseAllGradesRefresh

/-! A later reached frame hands its original grade bank and exact
selected word to the dense N4 wrap and finite refresh. There is one
restart, one frame mount, and one bounded selection. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedReachedN4

open DenseN4Central (capturedColumn capturedWidth runCapturedWithN4)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s u m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

/-- Use only the CRT and leading slots of the literal mounted frame.
The columns and widths are from the captured grade bank. -/
noncomputable def receive (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (target : DenseMaskRow K v)
    (out : DenseOrbitAllGrades.Output K Q u v) (shift : J → ℕ)
    (input : DenseReducedN4Leading.Input K Q m s) :=
  runCapturedWithN4 (F := F) hn f ζ target out shift
    (fun sb i => φ (input.finite.finite sb i)) (n2KernelCols ζ) input.leading

/-- The output retains the original reached tuple and admitted frame.
Refusal stops before the bounded solver. The same returned width and
word are used by the wrap and the finite reduction. -/
noncomputable def run (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K)
    (t : K) (tp : Fin m → K) (pre : DensePivotRun.State K Q u) (shift : J → ℕ) := do
  let (out,r,target) ← DenseOrbitAllGrades.restartTarget hn f ζ d t pre
  let input ← MountedReachedFrame.mountReached port f ζ d α tp out r target
  let next ← receive (F := F) hn f ζ target out shift input
  pure (Sigma.mk out (r,target,input,next))

theorem run_root_reject (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K)
    (t : K) (tp : Fin m → K) (pre : DensePivotRun.State K Q u) (shift : J → ℕ)
    (out r target) (hOut : DenseOrbitAllGrades.restartTarget hn f ζ d t pre = some (out,r,target))
    (hNone : runRoundedBranchRootTable port target out.ready.selected tp = none) :
    run (F := F) port hn f ζ d α t tp pre shift = none := by
  rw [run,hOut]
  change (MountedReachedFrame.mountReached port f ζ d α tp out r target).bind _ = none
  rw [MountedReachedFrame.mountReached_root_reject port f ζ d α tp out r target hNone]
  rfl

noncomputable section

variable {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "lift" => postNormLift D hq (splitInfinity_primitive D) hs
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)

/-- The reference unit is for the same widths, frame, target and actual
cyclic columns. In particular neither an independent unit nor an
assumption about equality of different numerical packets enters. -/
theorem mountedUnit_eq (tp : Fin m → K) (hp : (n+1).Prime) (W : V)
    (row : PostFirstNormRows D hs tp W)
    (out : DenseOrbitAllGrades.Output K Q u v) (target : DenseMaskRow K v)
    (input : DenseReducedN4Leading.Input K Q m s)
    (htarget : row.target = algebraMap A Kb (φ target))
    (hwidth : ∀ i : Ix, row.width i = capturedWidth out i)
    (hfinite : ∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row)
    (hcols : ∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
      denseMarkedBranchValue (F := F) (capturedColumn out i)) :
    solveBoundedNormN4Power D (capturedWidth out)
      (fun sb i => φ (input.finite.finite sb i)) (n2KernelCols D.zeta) input.leading
      (algebraMap A Kb (φ target)) (normCommonPackedCols Prod.fst
        (fun i => denseMarkedBranchValue (F := F) (capturedColumn out i))) =
      runPostFirstNormUnit D hs tp hp row := by
  rw [← htarget,← funext hwidth,funext (fun sb => funext (hfinite sb)),hlead,← funext hcols]
  rfl

set_option maxHeartbeats 2600000 in
/-- The actual bounded word obtained with this frame wraps to the
reference unit selected on that precise chart. The same word's dense
fraction is consumed by the finite kernel; the returned bank is
ordered and spans the exact pre-padding ideal for that unit. -/
theorem receive_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsplit : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (t : F.roots.toFinset) (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (out : DenseOrbitAllGrades.Output K Q u v) (hg : φ out.ready.g ≠ 0)
    (hgDiv : postNormPrefix D W Q = divisor
      (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg)))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (hDen : ∀ i b : J, φ (out.rows i b).1.den = C (((Q : ℕ) : K)) * (F * φ out.ready.g))
    (target : DenseMaskRow K v) (shift : J → ℕ)
    (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W)
    (hRowsEq : input.finite.rows = out.rows) (hTarget : row.target = algebraMap A Kb (φ target))
    (hWidth : ∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2)
    (hFinite : ∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hLead : input.leading = postFirstN4LeadingFrame D hs tp row)
    (hCols : ∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
      denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1) :
    ∃ x raw k bank spare, ∃ (W' : V) (h : Lˣ),
      receive (F := F) hn f D.zeta target out shift input =
        some ⟨(x,raw),k,bank,spare⟩ ∧
      DenseReducedN4Leading.solve F D.zeta input =
        some (boundedNormT (capturedWidth out) F x,boundedNormY (capturedWidth out) F x) ∧
      runPostFirstNormStep D hs hq tp hp t row = some (W',h) ∧
      Algebra.norm Kb (h : L) = algebraMap A Kb (φ target) ∧
      (∃ E' : V, (∀ j : J, E' (.inr j) = 0) ∧ W-divisor h = lam E') ∧
      W = lam W' + divisor h ∧ PostFirstUniform W' ∧
      read raw.den ≠ 0 ∧ read raw.num = (h : L) * read raw.den ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  have hw (i : Ix) : row.width i = capturedWidth out i := by
    rw [hWidth i,hRowsEq,capturedWidth]
  obtain ⟨W',h,hOld,hStep,_,_,hNorm,⟨E',_,_,hE',had'⟩,hsigned,huniform,_,_⟩ :=
    runPostFirstNormStep_exact D hs hq tp hp ho hsplit hprod hinj t row
  let common := C (((Q : ℕ) : K)) * (F * φ out.ready.g)
  have hc : common ≠ 0 := mul_ne_zero ((_root_.map_ne_zero C).mpr hq) (mul_ne_zero D.monic.ne_zero hg)
  let crt : Ix → Ix → A := fun sb i => φ (input.finite.finite sb i)
  let twist := n2KernelCols (q := Q) D.zeta
  have hIssued := (mountedUnit_eq D hs tp hp W row out target input hTarget hw
    hFinite hLead hCols).trans hOld
  obtain ⟨x,raw,hX,hWrap,hb,he⟩ := DenseN4Wrap.run_exact D hs hq
    (capturedWidth out) crt twist input.leading f hf target Prod.fst (capturedColumn out)
    common hc (fun i => hDen i.2 i.1) h hIssued
  have hs' := DenseN4Wrap.selectedWord_projection (F := F) (capturedWidth out) crt twist input.leading
  rw [hX,Option.map_some] at hs'
  have hSolve : DenseReducedN4Leading.solve F D.zeta input =
      some (boundedNormT (capturedWidth out) F x,boundedNormY (capturedWidth out) F x) := by
    unfold DenseReducedN4Leading.solve
    simp_rw [hRowsEq]
    exact hs'.symm
  obtain ⟨k,hk,hSpan⟩ := DenseN4Central.runRefresh_exact_of_den D hs hq hn f hf out.ready.g hg t
    (effectiveAffineIdeal (roundedOrbitExponents W)) W rfl hW hsplit hgDiv
    out.rows hDen hRows raw h hb he
  obtain ⟨bank,spare,hRun,_,_,hPiv,hBank,_,_⟩ := DenseRefreshPivot.ordered_exact D hs hq k shift _
    (effectiveAffineIdeal_ne_bot _) hSpan
  have had'' : W-divisor h = lam E' := by
    rw [had']
    exact sub_sub_cancel _ _
  refine ⟨x,raw,k,bank,spare,W',h,?_,hSolve,hStep,hNorm.trans hTarget,⟨E',hE',had''⟩,
    hsigned,huniform,hb,he,hPiv,hBank⟩
  rw [receive,runCapturedWithN4,show DenseN4Wrap.run (F := F) (capturedWidth out)
    (fun sb i => φ (input.finite.finite sb i)) (n2KernelCols D.zeta) input.leading f D.zeta target Prod.fst
      (capturedColumn out) = some (x,raw) from hWrap,Option.bind_some,DenseN4Central.runCapturedPre,
    hk,Option.bind_some,hRun,Option.map_some]

variable [Fintype K]

set_option maxHeartbeats 2600000 in
/-- Authenticate the single later pass from its observed restart and
reached geometry. A genuine norm witness on the emitted nonmonic
target gives success; the actual selected unit is named by the
existing norm-step theorem, not supplied by the caller. -/
theorem run_exact (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (t : F.roots.toFinset) (ht : F.IsRoot t.val)
    (U E : V) (old : Lˣ) (hE : ∀ j : J, E (.inr j) = 0)
    (had : U-divisor old = lam E)
    (pre : DensePivotRun.State K Q u) (out r target)
    (hOut : DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre = some (out,r,target))
    (hSel : out.ready.selected = t.val)
    (hInf : ∀ j : J, lift t.val ht U old (.inr j) = out.ready.inf)
    (hRows : DenseReducedGrades.Semantics D hs (lift t.val ht U old) out.rows)
    (hEff : ∀ p : P, 0 ≤ lift t.val ht U old (.inl p))
    (hg : φ out.ready.g ≠ 0)
    (hgDiv : postNormPrefix D (lift t.val ht U old) Q = divisor
      (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg)))
    (hr : r = (nextNormRoundingMultiplicity (postNormOrbitMaximum D (U-divisor old))).toNat)
    (hTarget : algebraMap A Kb (φ target) =
      nextNormTargetFromReached D hs hq t.val ht (lift t.val ht U old))
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = algebraMap A Kb (φ target))
    (shift : J → ℕ) :
    let W := lift t.val ht U old
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
    ∃ x raw k bank spare, ∃ (W' : V) (h : Lˣ),
      run (F := F) port hn f D.zeta d D.alpha t.val tp pre shift =
        some ⟨out,r,target,input,⟨(x,raw),k,bank,spare⟩⟩ ∧
      runRoundedBranchRootTable port target t.val tp = some input.finite.roots ∧
      (∀ j, (row.source j).w = roundedBranchWeight t.val (tp j) r ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ i : Ix, row.width i = capturedWidth out i ∧
        normCRT_reducedCols D W hs row.basis i = denseMarkedBranchValue (F := F) (capturedColumn out i)) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row ∧
      DenseReducedN4Leading.solve F D.zeta input =
        some (boundedNormT (capturedWidth out) F x,boundedNormY (capturedWidth out) F x) ∧
      runPostFirstNormStep D hs hq tp hp t row = some (W',h) ∧
      Algebra.norm Kb (h : L) = algebraMap A Kb (φ target) ∧
      (∃ E' : V, (∀ j : J, E' (.inr j) = 0) ∧ W-divisor h = lam E') ∧
      W = lam W' + divisor h ∧ PostFirstUniform W' ∧
      read raw.den ≠ 0 ∧ read raw.num = (h : L) * read raw.den ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  dsimp only
  obtain ⟨input,row,hMounted,hRoots,hG,hSame,hStages,hSrc,hWidth,hFinite,hLead,hCols⟩ :=
    MountedReachedFrame.mountReached_of_norm_cols D hs hq port f hf hv t.val ht tp hprod hp ho hsp
      U E old hE had out hSel hInf hRows r hr target hTarget a ha
  have hDen (i b : J) : φ (out.rows i b).1.den = C (((Q : ℕ) : K)) * (F * φ out.ready.g) := by
    rw [DenseOrbitAllGrades.restartTarget_den hn f D.zeta d t.val pre out r target hOut i b,hf]
  obtain ⟨x,raw,k,bank,spare,W',h,hRecv,hSolve,hStep,hNorm,had',hsigned,huniform,hb,he,hPiv,hSpan⟩ :=
    receive_exact D hs hq hn f hf tp hp ho hsp hprod hinj t _ hEff out hg hgDiv hRows hDen
      target shift input row hSame hG hWidth hFinite hLead hCols
  have hw (i : Ix) : row.width i = capturedWidth out i := by rw [hWidth i,hSame,capturedWidth]
  refine ⟨input,row,x,raw,k,bank,spare,W',h,?_,hRoots,hSrc,hSame,hStages,fun i => ⟨hw i,hCols i⟩,
    hFinite,hLead,hSolve,hStep,hNorm,had',hsigned,huniform,hb,he,hPiv,hSpan⟩
  rw [run,hOut]
  change (MountedReachedFrame.mountReached port f D.zeta d D.alpha tp out r target).bind _ = _
  rw [hMounted,Option.bind_some,hRecv]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedReachedN4
