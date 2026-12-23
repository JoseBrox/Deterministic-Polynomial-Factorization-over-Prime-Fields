module

public import FactorizationAlgebra.RetainedDenseOrbitAllGrades
public import FactorizationAlgebra.RetainedReachedRootRefusal

/-! Mount the exact reached all-grade frame on its original coordinates.
A real norm witness for the emitted nonmonic target is sufficient;
neither admission nor refusal is silently interpreted as a factor. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedReachedFrame

variable {K : Type} [Field K] [DecidableEq K] {n s u m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

def mountReached (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v) :
    Option (DenseReducedN4Leading.Input K Q m s) := do
  let frame ← DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages
  DenseReducedN4Leading.mount f target d (-out.ready.inf) α frame

/-- Neither the grade traversal nor root admission is repeated in the
finite/infinity handoff. The single successful tuple is used unchanged. -/
def runMountedReachedFrame (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K)
    (t : K) (tp : Fin m → K) (pre : DensePivotRun.State K Q u) :
    Option (DenseReducedN4Leading.Input K Q m s) := do
  let (out,r,target) ← DenseOrbitAllGrades.restartTarget hn f ζ d t pre
  mountReached port f ζ d α tp out r target

theorem mountReached_root_reject (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v)
    (hNone : runRoundedBranchRootTable port target out.ready.selected tp = none) :
    mountReached port f ζ d α tp out r target = none := by
  unfold mountReached
  rw [DenseReducedN4Frame.fromPackets_root_reject port f target out.ready.selected tp r ζ out.rows out.stages hNone]
  rfl

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "lift" => postNormLift D hq (splitInfinity_primitive D) hs
local notation "next" => nextNormTargetFromReached D hs hq
local notation "dec" => DenseRefreshMod.read D hs hq
local instance mountedReachedDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L

/-- Original selected branch uses residue one and the physical padding;
every untouched branch uses its actual dense scalar and zero twist. -/
theorem scalarAuth (t : K) (ht : F.IsRoot t) (tp : Fin m → K) (hmarks : ∀ i, F.IsRoot (tp i))
    (U E : V) (h : Lˣ) (hE : ∀ j : J, E (.inr j) = 0) (had : U-divisor h = lam E)
    (r : ℕ) (hr : r = (nextNormRoundingMultiplicity (postNormOrbitMaximum D (U-divisor h))).toNat)
    (target : DenseMaskRow K v)
    (hTarget : algebraMap A Kb (φ target) = next t ht (lift t ht U h)) :
    RoundedBranchScalarsAuth F (next t ht (lift t ht U h)) target t tp r := by
  let G := next t ht (lift t ht U h)
  let Z := postNormOrbitMaximum D (U-divisor h)
  have hG : G = nextNormTarget D t U h := nextNormTargetFromReached_eq D hs hq t ht U h E hE had
  have hr' : (r : ℤ) = nextNormRoundingMultiplicity Z := by
    rw [hr,Int.toNat_of_nonneg (nextNormRoundingMultiplicity_range (by omega : 0 < Q) Z).1]
  have H (i : Fin m) :
      let P := branchNormUnitPart F G (roundedBranchWeight t (tp i) r)
      P.denom.eval (tp i) ≠ 0 ∧ P.num.eval (tp i) / P.denom.eval (tp i) =
        roundedBranchScalar target t (tp i) ∧ roundedBranchScalar target t (tp i) ≠ 0 := by
    dsimp only
    by_cases hi : tp i = t
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_left hi,ite_eq_left hi,hi,hr',hG]
      have h := nextNormTarget_at_selected D hs t ht U h E had
      exact ⟨h.1,h.2,one_ne_zero⟩
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_right hi,ite_eq_right hi]
      simp only [branchNormUnitPart,zpow_zero,div_one]
      exact nextReachedOffmark_dense D hs hq t (tp i) ht (hmarks i) hi U E h hE had target hTarget
  exact ⟨fun i => (H i).1,fun i => (H i).2.1,fun i => (H i).2.2⟩

include hq in
set_option maxHeartbeats 1500000 in
/-- Mount the exact reached tuple once its same norm promise, scalar
authentication and admitted root table are available. No prior
history or second grade traversal is needed here. -/
theorem mountReached_of_promise_cols (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : K) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (W : V)
    (out : DenseOrbitAllGrades.Output K Q u v) (hSel : out.ready.selected = t)
    (hInf : ∀ j : J, W (.inr j) = out.ready.inf)
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (r : ℕ) (target : DenseMaskRow K v)
    (hAuth : RoundedBranchScalarsAuth F (algebraMap A Kb (φ target)) target t tp r)
    (hPromise : ∃ (E₀ : V) (a : Lˣ), W = divisor a + (E₀ - deck E₀) ∧
      Algebra.norm Kb (a : L) = algebraMap A Kb (φ target))
    (xs : Vector K m) (hXs : runRoundedBranchRootTable port target t tp = some xs) :
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
      mountReached port f D.zeta d D.alpha tp out r target = some input ∧
      runRoundedBranchRootTable port target t tp = some input.finite.roots ∧
      row.target = algebraMap A Kb (φ target) ∧
      input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ j, (row.source j).w = roundedBranchWeight t (tp j) r ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row ∧
      (∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
        denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1) := by
  obtain ⟨frame,row,hFrame,hRoots,hEqRows,hStages,hG,hSrc,hCol,hFinite,_⟩ :=
    DenseReducedN4Frame.fromPackets_exact D hs hq W out.rows hRows port f hf hv target t tp r out.stages
      hprod hp ho (algebraMap A Kb (φ target)) hAuth hPromise xs hXs
  have hWidth' (i : Ix) : row.width i = (out.rows i.2 i.1).2 := (hCol i).2.trans (by rw [hEqRows])
  have hValue (i : Ix) : normCRT_reducedCols D W hs row.basis i =
      denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1 := (hCol i).1.trans (by rw [hEqRows])
  have hInf' (j : J) : W (.inr j) = -(-out.ready.inf) := by simpa only [neg_neg] using hInf j
  have hRowTarget : row.target = algebraMap A Kb (φ target) := hG
  have hLead := DenseReducedN4Leading.prepare_exact D hs hq f hf target W (-out.ready.inf) hInf'
    out.rows hRows tp row hRowTarget hValue hWidth'
  let input : DenseReducedN4Leading.Input K Q m s := ⟨frame,postFirstN4LeadingFrame D hs tp row⟩
  refine ⟨input,row,?_,hXs.trans (congrArg some hRoots.symm),hRowTarget,hEqRows,hStages,?_,
    fun i => (hCol i).2,hFinite,rfl,hValue⟩
  · simp [mountReached,hSel,hFrame,DenseReducedN4Leading.mount,hEqRows,hLead,input]
  · intro j
    rw [show input.finite.roots = xs from hRoots]
    exact hSrc j

variable [Fintype K]

set_option maxHeartbeats 1500000 in
/-- If the generated next target really is a norm, mount the actual
admission, finite rows and normalized leading rows into one reference
PostFirstNormRows. No independent adjusted divisor is supplied. -/
theorem mountReached_of_norm_cols (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : K) (ht : F.IsRoot t) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (U E : V) (h : Lˣ) (hE : ∀ j : J, E (.inr j) = 0) (had : U-divisor h = lam E)
    (out : DenseOrbitAllGrades.Output K Q u v) (hSel : out.ready.selected = t)
    (hInf : ∀ j : J, lift t ht U h (.inr j) = out.ready.inf)
    (hRows : DenseReducedGrades.Semantics D hs (lift t ht U h) out.rows)
    (r : ℕ) (hr : r = (nextNormRoundingMultiplicity (postNormOrbitMaximum D (U-divisor h))).toNat)
    (target : DenseMaskRow K v)
    (hTarget : algebraMap A Kb (φ target) = next t ht (lift t ht U h))
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = algebraMap A Kb (φ target)) :
    let W := lift t ht U h
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
      mountReached port f D.zeta d D.alpha tp out r target = some input ∧
      runRoundedBranchRootTable port target t tp = some input.finite.roots ∧
      row.target = algebraMap A Kb (φ target) ∧
      input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ j, (row.source j).w = roundedBranchWeight t (tp j) r ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row ∧
      (∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
        denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1) := by
  dsimp only
  let W := lift t ht U h
  let G := next t ht W
  have hmarks (j : Fin m) : F.IsRoot (tp j) := cubicBranch_originalRoot tp hprod j
  have haG : Algebra.norm Kb (a : L) = G := ha.trans hTarget
  have hNot : runRoundedBranchRootTable port target t tp ≠ none :=
    fun hNone => nextReachedRootTable_none_noNorm D hs hq hsp t ht U E h hE had target hTarget port tp
      hmarks hNone ⟨a,haG⟩
  obtain ⟨xs,hXs⟩ := Option.ne_none_iff_exists'.mp hNot
  have hAuth := scalarAuth D hs hq t ht tp hmarks U E h hE had r hr target hTarget
  have hPromise := nextReachedNormPromise_of_norm D hs hq hsp t ht U h E hE had a haG
  dsimp only at hPromise
  rw [← hTarget] at hAuth hPromise
  exact mountReached_of_promise_cols D hs hq port f hf hv t tp hprod hp ho W out hSel hInf hRows
    r target hAuth hPromise xs hXs

/-- Compatibility projection of the mounted row, omitting exact column values. -/
theorem mountReached_of_norm (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : K) (ht : F.IsRoot t) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (U E : V) (h : Lˣ) (hE : ∀ j : J, E (.inr j) = 0) (had : U-divisor h = lam E)
    (out : DenseOrbitAllGrades.Output K Q u v) (hSel : out.ready.selected = t)
    (hInf : ∀ j : J, lift t ht U h (.inr j) = out.ready.inf)
    (hRows : DenseReducedGrades.Semantics D hs (lift t ht U h) out.rows)
    (r : ℕ) (hr : r = (nextNormRoundingMultiplicity (postNormOrbitMaximum D (U-divisor h))).toNat)
    (target : DenseMaskRow K v)
    (hTarget : algebraMap A Kb (φ target) = next t ht (lift t ht U h))
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = algebraMap A Kb (φ target)) :
    let W := lift t ht U h
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp W),
      mountReached port f D.zeta d D.alpha tp out r target = some input ∧
      runRoundedBranchRootTable port target t tp = some input.finite.roots ∧
      row.target = algebraMap A Kb (φ target) ∧
      input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ j, (row.source j).w = roundedBranchWeight t (tp j) r ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row := by
  obtain ⟨input,row,hMount,hRoot,hTarget',hEq,hStages,hSrc,hW,hF,hL,_⟩ :=
    mountReached_of_norm_cols D hs hq port f hf hv t ht tp hprod hp ho hsp
      U E h hE had out hSel hInf hRows r hr target hTarget a ha
  exact ⟨input,row,hMount,hRoot,hTarget',hEq,hStages,hSrc,hW,hF,hL⟩

set_option maxHeartbeats 1600000 in
/-- On the one actual generated grades, padding and target, the norm
witness is for that exact word. The old issued bank acquires no other
grade set or target, and the proof builds its single reference row. -/
theorem runMountedReachedFrame_of_norm (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {U : V} (old : PostFirstNormRows D hs tp U)
    (t : F.roots.toFinset) (oldInput : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp old t oldInput = some o)
    (hwidth : ∀ i : Ix, old.width i = (oldInput.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : Ix, φ (oldInput.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp old sb i)
    (hlead : oldInput.leading = postFirstN4LeadingFrame D hs tp old)
    (pre : DensePivotRun.State K Q u) (cr : ℕ) (inf : ℤ)
    (bank : DensePivotRun.State K Q (DenseRefreshFinal.width (DenseRefreshMarked.width u s)
      (fun i : J => i.val*d)))
    (hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf))
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows bank i)) =
      (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars A)
    (hInf : ∀ j : J, o.next (.inr j) = inf)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn bank i) i)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor o.unit)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre)
    (out r target) (hReached : DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre = some (out,r,target))
    (a : Lˣ) (ha : Algebra.norm Kb (a : L) = algebraMap A Kb (φ target)) :
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp o.next),
      runMountedReachedFrame port hn f D.zeta d D.alpha t.val tp pre = some input ∧
      runRoundedBranchRootTable port target t.val tp = some input.finite.roots ∧
      row.target = algebraMap A Kb (φ target) ∧
      input.finite.rows = out.rows ∧ input.finite.stages = out.stages ∧
      (∀ j, (row.source j).w = roundedBranchWeight t.val (tp j) r ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row := by
  obtain ⟨actual,hActual,_,hReady,hSel,hInf',_,_,hRows,_⟩ :=
    DenseOrbitAllGrades.issued_restart D hs hq hn f hf hsp tp old t oldInput o hout pre cr inf bank hFinish hspan hInf hpiv
  obtain ⟨p,r',tg,hTarget',_,_,_,_,_,hR,_,hTarget⟩ :=
    DenseOrbitTarget.issued_target D hs hq f hf tp hp ho hsp hprod hinj old t oldInput o hout
      hwidth hfinite hlead pre cr inf bank hFinish hspan hInf hCol
  have H := (DenseOrbitAllGrades.restartTarget_exact hn f D.zeta d t.val pre actual p r' tg hActual hReady hTarget').1
  have he := Option.some.inj (hReached.symm.trans H)
  obtain ⟨ho',hr'⟩ := Prod.mk.inj he
  obtain ⟨hr'',htg'⟩ := Prod.mk.inj hr'
  have hRactual := hr''.trans hR
  subst actual
  subst r'
  subst tg
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  obtain ⟨E,hE,had⟩ := DenseOrbitTarget.issued_adapted D hs hq tp hp ho hsp hprod hinj old t oldInput o hout
    hwidth hfinite hlead
  obtain ⟨_,_,_,_,_,hNext⟩ := DenseN4Refresh.run_parts D hs hq tp old t oldInput o hout
  have hI (j : J) : o.next (.inr j) = out.ready.inf := (hInf j).trans hInf'.symm
  rw [hNext] at hI hRows hTarget ⊢
  obtain ⟨input,row,hMount,hRoots,hG,hEq,hStages,hSrc,hWidths,hFinite,hLead⟩ :=
    mountReached_of_norm D hs hq port f hf hv t.val ht tp hprod hp ho hsp U E o.unit hE had
      out hSel hI hRows r hRactual target hTarget a ha
  exact ⟨input,row,by simp [runMountedReachedFrame,hReached,hMount],hRoots,hG,hEq,hStages,hSrc,hWidths,hFinite,hLead⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedReachedFrame
