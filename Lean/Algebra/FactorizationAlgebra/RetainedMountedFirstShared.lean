module

public import FactorizationAlgebra.RetainedMountedOwnerTraverse
public import FactorizationAlgebra.RetainedMountedFirstSolve

/-! The shared first ramified stage uses the original first mounted
frames, whose Laurent weights need not be uniform across sheets.
One shared selection feeds the original per-mark finite refresh. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstShared

open MountedOwnerNormalize (Size readWord)
open MountedOwnerTraverse (traverse traverse_exact)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s m a : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

abbrev Received (K : Type) [Field K] [DecidableEq K] (n s : ℕ) (F : K[X])
    (w : (Fin (n+1) × Fin (n+1)) → ℕ) (shift : Fin (n+1) → ℕ) :=
  MountedOwnerWrap.Received K n s 2 F w shift

inductive Reply (K : Type) [Field K] [DecidableEq K] (n s a : ℕ)
    (F : K[X]) (shift : Fin (n+1) → ℕ)
  | widthSplit (word left right : K[X])
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)
  | continued (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
      (data : Fin a → Received K n s F w shift)

/-- Consume only the packed shared word, the literal ramified
target, and the original first columns. The pre-bank uses the
first linear orbit generator, not the later uniform capture. -/
noncomputable def receiveSelected (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (input : DenseReducedN4Leading.Input K Q m s) (shift : Sh → ℕ)
    (w : Ix → ℕ) (v : Fin (Size n w F) → K[X]) : Option (Received K n s F w shift) :=
  let word := readWord w F v t
  let p := DenseN4Wrap.fromWord (F := F) w f ζ (firstMarkNormTargetRow f t)
    Prod.fst (MountedFirstSolve.column input) word
  (MountedFirstSolve.runPre hn f ζ t input p shift).map (fun tail => ⟨word,p,tail⟩)

noncomputable def dispatch (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (shift : Sh → ℕ)
    (reply : MountedOwnerNormalize.Reply K n F) : Option (Reply K n s a F shift) :=
  match reply with
  | .widthSplit p g c => some (.widthSplit p g c)
  | .normalized w _ step =>
    match step with
    | .rank r j p g c checks => some (.rank r.val j.val p g c checks)
    | .homogenizer j p g c checks => some (.homogenizer j p g c checks)
    | .empty checks => some (.empty checks)
    | .selected j v checks =>
      (traverse fun i => receiveSelected F hn f ζ (owner i) (inputs i) shift w v).map
        (.continued w j checks)

/-- Inputs have already passed their individual first admissions.
No root admission or bounded selector is rerun inside the traversal. -/
noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (shift : Sh → ℕ) : Option (Reply K n s a F shift) :=
  (MountedOwnerNormalize.run F f ζ owner inputs start).bind (dispatch F hn f ζ owner inputs shift)

theorem dispatch_selected_exact (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (shift : Sh → ℕ)
    (w : Ix → ℕ) (entries : MarkedOuterFrame.Entries K Ix Ix SIdx) (free checks : ℕ)
    (v : Fin (Size n w F) → K[X]) (data : Fin a → Received K n s F w shift)
    (h : ∀ i, receiveSelected F hn f ζ (owner i) (inputs i) shift w v = some (data i)) :
    dispatch F hn f ζ owner inputs shift (.normalized w entries (.selected free v checks)) =
      some (.continued w free checks data) :=
  congrArg (Option.map (Reply.continued (shift := shift) w free checks)) ((traverse_exact _ data).mpr h)

/-- The literal first mounted rows assign the same widths at all
owners although their values and sheet coefficients vary. -/
theorem first_width_gate (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (hRows : ∀ i, (inputs i).finite.rows = MountedFirstFrame.rows hn f d ζ (owner i)) :
    MarkedWidthGate.run f owner (MountedOwnerNormalize.profile inputs) start =
      some (.uniform (fun j => firstMarkInfinityWidth d j.1 j.2)) := by
  have H (j : Fin a) (i : Ix) :
      MountedOwnerNormalize.profile inputs j i = firstMarkInfinityWidth d i.1 i.2 := by
    unfold MountedOwnerNormalize.profile
    rw [hRows,MountedFirstFrame.rows_exact]
  simp [MarkedWidthGate.run,MarkedWidthGate.sameProfile,H]
  exact funext (H start)

noncomputable section

variable {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "root" => firstMarkReferenceRoot D
local notation "init" => firstMarkReferenceDividend D hs
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)
local notation "val" => denseMarkedBranchValue (F := F)
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one

structure Authentic (hn : 1 < n+1) (f : DenseMaskRow K s) (t : F.roots.toFinset)
    (input : DenseReducedN4Leading.Input K (n+1) m s)
    (row : PostFirstNormRows D hs tp (firstMarkReferenceDividend D hs t)) : Prop where
  roots : runFirstMarkRootTable port (F.derivative.eval t.val) t.val tp = some input.finite.roots
  target : row.target = firstMarkN4Target (F := F) t.val
  rows : input.finite.rows = MountedFirstFrame.rows hn f d D.zeta t.val
  source : ∀ j, (row.source j).w = firstMarkBranchWeight t.val (tp j) ∧
    (row.source j).residueRoot = input.finite.roots[j.val]
  cols : ∀ i : Fin (n+1) × Fin (n+1), normCRT_reducedCols D (firstMarkReferenceDividend D hs t) hs row.basis i =
    firstMarkInfinityReducedValue D t.val i.1 i.2
  width : ∀ i : Fin (n+1) × Fin (n+1), row.width i = firstMarkInfinityWidth d i.1 i.2
  finite : ∀ sb i : Fin (n+1) × Fin (n+1), φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i
  leading : input.leading = postFirstN4LeadingFrame D hs tp row

include hq hprod in
set_option maxHeartbeats 1300000 in
/-- Get the proof row from the actual mounted first input and its
original N0, without a new runtime solve or a different root table. -/
theorem mounted_auth (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : F.roots.toFinset) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (promise : FirstMarkNormPromise D hs t) (input : DenseReducedN4Leading.Input K Q m s)
    (h : MountedFirstFrame.runMountedFirstFrame port hn f D.zeta d D.alpha t.val tp = some input) :
    ∃ row : PostFirstNormRows D hs tp (init t), Authentic D hs port tp hp hn f t input row := by
  obtain ⟨E₀,b,hN0,hG⟩ := promise
  obtain ⟨actual,row,hActual,hRoots,hTarget,hRows,hSource,hCols,hWidth,hFinite,hLead⟩ :=
    MountedFirstFrame.runMountedFirstFrame_exact D hs hq port hn f hf hv t.val (root t) tp hprod hp
      ho hsp hd E₀ b hN0 hG
  have H := Option.some.inj (hActual.symm.trans h)
  subst actual
  exact ⟨row,hRoots,hTarget,hRows,hSource,hCols,hWidth,hFinite,hLead⟩

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem source_fields {G H : Kb} (e : G = H) {t : K}
    (p : MarkedBranchSource F Q G t) (q : MarkedBranchSource F Q H t)
    (hw : p.w = q.w) (hr : p.residueRoot = q.residueRoot) :
    (e ▸ p) = q := by
  cases e
  cases p
  cases q
  cases hw
  cases hr
  rfl

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem source_frame_eq {G H : Kb} (e : G = H)
    (p : ∀ j, MarkedBranchSource F Q G (tp j)) (q : ∀ j, MarkedBranchSource F Q H (tp j))
    (hw : ∀ j, (p j).w = (q j).w) (hr : ∀ j, (p j).residueRoot = (q j).residueRoot)
    (pack : Ix → Sh → L) :
    branchSourceCRTFrame tp p hp hs D.zeta D.zeta_pow_eq_one pack =
      branchSourceCRTFrame tp q hp hs D.zeta D.zeta_pow_eq_one pack := by
  cases e
  have H : p = q := funext fun j => source_fields rfl (p j) (q j) (hw j) (hr j)
  rw [H]

/-- The issued original first unit and its exact signed and finite
geometry are certificates for the literal first shared word. -/
def OwnerExact (f : DenseMaskRow K s) (t : F.roots.toFinset)
    (input : DenseReducedN4Leading.Input K Q m s) (shift : Sh → ℕ) (w : Ix → ℕ)
    (v : Fin (Size n w F) → K[X]) (data : Received K n s F w shift) : Prop :=
  let word := data.1
  let raw := data.2.1
  let bank := data.2.2.2.1
  word = readWord w F v t.val ∧
  raw = DenseN4Wrap.fromWord (F := F) w f D.zeta (firstMarkNormTargetRow f t.val)
    Prod.fst (MountedFirstSolve.column input) word ∧
  ∃ (old : FirstMarkRootedN4Result K L n m) (W E : V),
    runFirstMarkPostNorm D hs hq port tp hprod hp t = some (old,W) ∧
    old.roots = input.finite.roots ∧ old.u = boundedNormT w F word ∧ old.y = boundedNormY w F word ∧
    Algebra.norm Kb (old.unit : L) = firstMarkN4Target (F := F) t.val ∧
    (∀ j : Sh, E (.inr j) = 0) ∧ init t-divisor old.unit = lam E ∧
    init t = lam W + divisor old.unit ∧ PostFirstUniform W ∧
    read raw.den ≠ 0 ∧ read raw.num = (old.unit : L)*read raw.den ∧
    (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
    Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (init t-divisor old.unit)))).restrictScalars A

set_option maxHeartbeats 2300000 in
/-- Read the first ramified wrap from the same shared polynomial
vector. The old first N4 run appears only as a proof of the exact
unit. The actual first pre-bank runs directly on the shared wrap. -/
theorem receive_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (t : F.roots.toFinset) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (promise : FirstMarkNormPromise D hs t) (input : DenseReducedN4Leading.Input K Q m s)
    (row : PostFirstNormRows D hs tp (init t)) (auth : Authentic D hs port tp hp hn f t input row)
    (shift : Sh → ℕ) (w : Ix → ℕ) (v : Fin (Size n w F) → K[X])
    (hSelected : postFirstBoundedSelected D hs tp hp row =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F v t.val)) :
    ∃ data, receiveSelected F hn f D.zeta t.val input shift w v = some data ∧
      OwnerExact D hs hq port tp hprod hp f t input shift w v data := by
  obtain ⟨E₀,b,hN0,hG⟩ := promise
  obtain ⟨old,hOldRoots,E,hOld,hSel,_,hNorm,hWrap,hAdapt,_,_,hE⟩ :=
    runFirstMarkRootedN4_exact D hs t.val (root t) port tp hprod hp hd E₀ b hN0 hG ho hq hsp
  let source := firstMarkSourceOfReturnedTable hs t.val (root t) port tp hprod old.roots hOldRoots
  let cols (i : Ix) := firstMarkInfinityReducedValue D t.val i.1 i.2
  let δ (i : Ix) := firstMarkInfinityWidth d i.1 i.2
  let x := readWord w F v t.val
  let target := firstMarkNormTargetRow f t.val
  let raw := DenseN4Wrap.fromWord (F := F) w f D.zeta target Prod.fst (MountedFirstSolve.column input) x
  have hRoots : input.finite.roots = old.roots := Option.some.inj (auth.roots.symm.trans hOldRoots)
  have hc : normCRT_reducedCols D (init t) hs row.basis = cols := funext auth.cols
  have hw : row.width = δ := funext auth.width
  have hCf : postFirstN4FiniteFrame D hs tp hp row = branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one
      (normCommonPackedCols Prod.fst cols) := by
    unfold postFirstN4FiniteFrame postFirstN4Pack
    rw [hc]
    apply source_frame_eq D hs tp hp auth.target row.source source
    · exact fun j => (auth.source j).1
    · intro j
      exact (auth.source j).2.trans (by rw [hRoots]; rfl)
  have hLead : postFirstN4LeadingFrame D hs tp row = (normBoundaryChange (fun _ : Sh => 1)).comp
      (normGaugeFiniteLeadingFrame D (init t) (firstMarkN4Target (F := F) t.val) Prod.fst cols δ) := by
    rw [postFirstN4LeadingFrame,auth.target,hc,hw]
  have hOldSel : postFirstBoundedSelected D hs tp hp row = some (old.u,old.y) := by
    unfold postFirstBoundedSelected
    rw [hw,hCf,hLead]
    exact hSel
  have hpair : old.u = boundedNormT w F x ∧ old.y = boundedNormY w F x :=
    Prod.mk.inj (Option.some.inj (hOldSel.symm.trans hSelected))
  have hVal (i : Ix) : val (MountedFirstSolve.column input i) = cols i := by
    unfold MountedFirstSolve.column
    rw [auth.rows,MountedFirstFrame.rows_exact]
    exact DenseN4Wrap.firstFraction_read D hs hq hn f hf t.val i.1 i.2
  let Δ := (X-C t.val)*F
  have hnΔ : Δ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) D.monic.ne_zero
  have hDen (i : Ix) : φ (MountedFirstSolve.column input i).den = Δ := by
    unfold MountedFirstSolve.column
    rw [auth.rows,MountedFirstFrame.rows_exact]
    change φ (DenseN4Wrap.firstCentralDen f t.val) = Δ
    rw [DenseN4Wrap.firstCentralDen_exact,hf]
  have hC := DenseN4Wrap.chosen_read w Prod.fst (MountedFirstSolve.column input) Δ hnΔ hDen x
  have hRaw := DenseN4Wrap.wrap_scaled D hs hq f hf target _ _ Δ hnΔ hC
  have hTarget : algebraMap A Kb (φ target) = firstMarkN4Target (F := F) t.val := firstMarkN4Target_dense t.val f hf
  dsimp only at hRaw
  rw [hTarget,funext hVal,← hpair.1] at hRaw
  have hValue : read raw.num / read raw.den = (old.unit : L) := hRaw.trans hWrap.symm
  have hb : read raw.den ≠ 0 := fun hz => old.unit.ne_zero (by rw [hz,div_zero] at hValue; exact hValue.symm)
  have he : read raw.num = (old.unit : L)*read raw.den := (div_eq_iff hb).mp hValue
  obtain ⟨k,bank,spare,hPre,_,hpiv,hSpan,_,_⟩ :=
    MountedFirstSolve.runPre_exact D hs hq hn f hf t hsp hd input auth.rows raw old.unit hb he shift
  obtain ⟨same,W,_,hStep,hSame,_,_,_,hSigned,hUniform,_,_⟩ :=
    runFirstMarkPostNorm_exact D hs hq port tp hprod hp t hd ho hsp ⟨E₀,b,hN0,hG⟩
  have hEq : same = old := Option.some.inj (hSame.symm.trans hOld)
  subst same
  let data : Received K n s F w shift := ⟨x,raw,k,bank,spare⟩
  have had : init t-divisor old.unit = lam E := by
    change init t-divisor old.unit = E-deck E
    rw [hAdapt]
    exact sub_sub_cancel _ _
  refine ⟨data,?_,rfl,rfl,old,W,E,hStep,hRoots.symm,hpair.1,hpair.2,hNorm,hE,had,hSigned,hUniform,hb,he,hpiv,hSpan⟩
  exact congrArg (Option.map (fun tail => (⟨x,raw,tail⟩ : Received K n s F w shift))) hPre

/-- The first analytic widths do not vary with the owner, so the
actual shared width gate cannot split this admitted frame vector.
Rank and homogenizer split replies remain distinct. -/
def Observed (f : DenseMaskRow K s)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (e : ↑F.roots.toFinset ≃ Fin a) (shift : Sh → ℕ) (result : Option (Reply K n s a F shift)) : Prop :=
  let w (i : Ix) := firstMarkInfinityWidth d i.1 i.2
  ∃ (entries : MarkedOuterFrame.Entries K Ix Ix SIdx) (reply : MarkedBoundedReply K (Size n w F)),
    MountedOwnerNormalize.run F f D.zeta owner inputs start = some (.normalized w entries reply) ∧
    match reply with
    | .rank r j p g c checks =>
      result = some (.rank r.val j.val p g c checks) ∧ MarkedOriginalSplit F p g c
    | .homogenizer j p g c checks =>
      result = some (.homogenizer j p g c checks) ∧ MarkedOriginalSplit F p g c
    | .empty _ => False
    | .selected j v checks =>
      ∃ data, result = some (.continued w j checks data) ∧
        ∀ i, OwnerExact D hs hq port tp hprod hp f (e.symm i) (inputs i) shift w v (data i)

set_option maxHeartbeats 2600000 in
/-- Each already admitted original ramified owner contributes the
genuine first row and exact original width. A single shared solve
either splits early or feeds a single traversal of first receivers.
No later uniform infinity assumption is made. -/
theorem run_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (e : ↑F.roots.toFinset ≃ Fin a) (he : ∀ i : ↑F.roots.toFinset, owner (e i) = i.val)
    (shift : Sh → ℕ) (promise : ∀ t : ↑F.roots.toFinset, FirstMarkNormPromise D hs t)
    (hMounted : ∀ i, MountedFirstFrame.runMountedFirstFrame port hn f D.zeta d D.alpha (owner i) tp =
      some (inputs i)) :
    Observed D hs hq port tp hprod hp f owner inputs start e shift
      (run F hn f D.zeta owner inputs start shift) := by
  let w (i : Ix) := firstMarkInfinityWidth d i.1 i.2
  have observed (t : ↑F.roots.toFinset) :
      ∃ row : PostFirstNormRows D hs tp (init t), Authentic D hs port tp hp hn f t (inputs (e t)) row := by
    refine mounted_auth D hs hq port tp hprod hp hn f hf hv t ho hsp hd (promise t) (inputs (e t)) ?_
    rw [← he t]
    exact hMounted (e t)
  classical
  choose row auth using observed
  have hRows (i : Fin a) : (inputs i).finite.rows = MountedFirstFrame.rows hn f d D.zeta (owner i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [he j]
    exact (auth j).rows
  have hGate := first_width_gate hn f d D.zeta owner inputs start hRows
  have hw (t : ↑F.roots.toFinset) (j : Ix) :
      (row t).width j = MountedOwnerNormalize.profile inputs (e t) j := by
    unfold MountedOwnerNormalize.profile
    rw [(auth t).rows,MountedFirstFrame.rows_exact]
    exact (auth t).width j
  obtain ⟨shared,hRun,hExact⟩ := MountedOwnerNormalize.mountedOwnerNormalize_exact D hs tp hp row
    f hf hv htr hsp owner e he inputs start hw (fun i => (auth i).finite) (fun i => (auth i).leading)
  have hc := hRun
  rw [MountedOwnerNormalize.run,hGate] at hc
  change ((MountedOwnerNormalize.assemble f owner inputs).bind fun entries =>
    some (.normalized w entries (runMarkedBoundedNormalize w F entries.finite
      (fun r j => C (n2KernelCols D.zeta r j)) entries.leading (fun j => C (normLeadingTarget j))))) =
      some shared at hc
  obtain ⟨entries,_,hEnd⟩ := Option.bind_eq_some_iff.mp hc
  let step := runMarkedBoundedNormalize w F entries.finite
    (fun r j => C (n2KernelCols D.zeta r j)) entries.leading (fun j => C (normLeadingTarget j))
  have hs' : shared = .normalized w entries step := (Option.some.inj hEnd).symm
  rw [hs'] at hRun hExact
  have hRoute : run F hn f D.zeta owner inputs start shift =
      dispatch F hn f D.zeta owner inputs shift (.normalized w entries step) := by
    unfold run
    rw [hRun,Option.bind_some]
  refine ⟨entries,step,hRun,?_⟩
  cases hstep : step with
  | rank r j p g c checks =>
    rw [hstep] at hRoute hExact
    exact ⟨hRoute,hExact.2.2⟩
  | homogenizer j p g c checks =>
    rw [hstep] at hRoute hExact
    exact ⟨hRoute,hExact.2.2⟩
  | empty checks =>
    rw [hstep] at hExact
    let i := e.symm start
    have Hnone := hExact.2.2 i
    have hinj := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
    obtain ⟨_,h,_,_,⟨u,y,hsel,_⟩,_,_,_,_,_,_,_⟩ :=
      runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj i (row i)
    change postFirstBoundedSelected D hs tp hp (row i) = some (u,y) at hsel
    exact Option.some_ne_none _ (hsel.symm.trans Hnone)
  | selected j v checks =>
    rw [hstep] at hRoute hExact
    have each (i : Fin a) : ∃ data, receiveSelected F hn f D.zeta (owner i) (inputs i) shift w v = some data ∧
        OwnerExact D hs hq port tp hprod hp f (e.symm i) (inputs i) shift w v data := by
      have hLabel : owner i = (e.symm i).val := by simpa only [Equiv.apply_symm_apply] using he (e.symm i)
      let t := e.symm i
      have ha : Authentic D hs port tp hp hn f t (inputs i) (row t) := by
        simpa only [t,Equiv.apply_symm_apply] using auth (e.symm i)
      obtain ⟨data,hReceived,hAuth⟩ := receive_exact D hs hq port tp hprod hp hn f hf t ho hsp hd
        (promise t) (inputs i) (row t) ha shift w v (hExact.2.2 t)
      exact ⟨data,by rw [hLabel]; exact hReceived,hAuth⟩
    choose data hData hAuth using each
    exact ⟨data,hRoute.trans (dispatch_selected_exact F hn f D.zeta owner inputs shift w entries j checks v
      data hData),hAuth⟩


end

end PrimeFieldFactorization.RiemannRoch.MountedFirstShared
