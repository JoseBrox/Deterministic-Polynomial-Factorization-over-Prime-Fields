module

public import FactorizationAlgebra.RetainedMountedOwnerWrap

/-! A single shared mounted-owner normalization. Its selected word
is traversed in the original owner order; all early tags bypass
the captured-bank continuation. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverse

/-- Left-to-right traversal of the finite owner vector, preserving
its dependent slot types. A failing slot stops the suffix. -/
def traverse : {a : ℕ} → {V : Fin a → Type} → (∀ i, Option (V i)) → Option (∀ i, V i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | _+1, _, f => do
    let x ← f 0
    let xs ← traverse (fun i => f i.succ)
    pure (Fin.cases x xs)

/-- An absent entry at the first owner never
starts a suffix traversal. -/
theorem traverse_first_none {a : ℕ} {V : Fin (a+1) → Type}
    (f : ∀ i, Option (V i)) (hn : f 0 = none) : traverse f = none := by
  simp [traverse,hn]

theorem traverse_exact {a : ℕ} {V : Fin a → Type} (f : ∀ i, Option (V i)) (q : ∀ i, V i) :
    traverse f = some q ↔ ∀ i, f i = some (q i) := by
  induction a with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      unfold traverse
      congr 1
      funext i
      exact Fin.elim0 i
  | succ a ih =>
    constructor
    · intro e
      unfold traverse at e
      obtain ⟨x,hx,hxs⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨xs,hs,eq⟩ := Option.bind_eq_some_iff.mp hxs
      have hq : Fin.cases x xs = q := Option.some.inj eq
      subst q
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cases_zero] using hx
      · simpa only [Fin.cases_succ] using (ih (fun j => f j.succ) xs).mp hs j
    · intro h
      rw [traverse]
      have hxs := (ih (fun j => f j.succ) (fun j => q j.succ)).mpr (fun j => h j.succ)
      simp only [h 0,hxs]
      change some (fun i => Fin.cases (q 0) (fun j => q j.succ) i) = some q
      apply congrArg some
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]
      · simp only [Fin.cases_succ]

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s m a : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

structure Captured (K : Type) (q : ℕ) where
  u : ℕ
  v : ℕ
  out : DenseOrbitAllGrades.Output K q u v
  target : DenseMaskRow K v

inductive Reply (K : Type) [Field K] [DecidableEq K] (n s a : ℕ)
    (F : K[X]) (source : Fin a → Captured K (n+1)) (shift : Fin (n+1) → ℕ)
  | widthSplit (word left right : K[X])
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)
  | continued (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
      (data : ∀ i : Fin a, MountedOwnerWrap.Received K n s (source i).v F w shift)

/-- Do not assemble, normalize or acquire any new root here. Only
the shared selected branch traverses the actual captured owners. -/
noncomputable def dispatch (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (source : Fin a → Captured K Q) (shift : Sh → ℕ)
    (reply : MountedOwnerNormalize.Reply K n F) : Option (Reply K n s a F source shift) :=
  match reply with
  | .widthSplit p g c => some (.widthSplit p g c)
  | .normalized w _ step =>
    match step with
    | .rank r j p g c checks => some (.rank r.val j.val p g c checks)
    | .homogenizer j p g c checks => some (.homogenizer j p g c checks)
    | .empty checks => some (.empty checks)
    | .selected j v checks =>
      (traverse fun i =>
        MountedOwnerWrap.receiveSelected F hn f ζ (owner i) (source i).target (source i).out shift w v).map
        (.continued w j checks)

/-- There is one shared normalize call, before any visit to the
continuation vector, even when every owner is subsequently visited. -/
noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (source : Fin a → Captured K Q) (shift : Sh → ℕ) : Option (Reply K n s a F source shift) :=
  (MountedOwnerNormalize.run F f ζ owner inputs start).bind (dispatch F hn f ζ owner source shift)

theorem dispatch_selected_exact (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (source : Fin a → Captured K Q) (shift : Sh → ℕ)
    (w : Ix → ℕ) (entries : MarkedOuterFrame.Entries K Ix Ix SIdx) (free checks : ℕ)
    (v : Fin (MountedOwnerNormalize.Size n w F) → K[X])
    (data : ∀ i : Fin a, MountedOwnerWrap.Received K n s (source i).v F w shift)
    (h : ∀ i, MountedOwnerWrap.receiveSelected F hn f ζ (owner i)
      (source i).target (source i).out shift w v = some (data i)) :
    dispatch F hn f ζ owner source shift (.normalized w entries (.selected free v checks)) =
      some (.continued w free checks data) := by
  exact congrArg (Option.map (Reply.continued (source := source) (shift := shift) w free checks))
    ((traverse_exact _ data).mpr h)

noncomputable section

open DenseN4Central (capturedColumn runCapturedPre)
open MountedOwnerNormalize (Size readWord)
variable {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (tp : Fin m → K) (hp : (n+1).Prime)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)

/-- Proof-only certificates of an already captured owner. No earlier
solve, root query or replacement finite bank is produced by these. -/
structure Authentic (W : SplitCoverDivisor F (n+1)) (row : PostFirstNormRows D hs tp W)
    (source : Captured K (n+1)) : Prop where
  effective : ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)), 0 ≤ W (.inl p)
  g_ne : φ source.out.ready.g ≠ 0
  g_div : postNormPrefix D W (n+1) = coverPrincipalFinsupp D
    (Units.mk0 (coverPolynomial F (n+1) (φ source.out.ready.g)) (basePolynomial_map_ne_zero g_ne))
  target : row.target = algebraMap K[X] (RatFunc K) (φ source.target)
  finite : DenseReducedGrades.Semantics D hs W source.out.rows
  cols : ∀ i : Fin (n+1) × Fin (n+1), normCRT_reducedCols D W hs row.basis i =
    denseMarkedBranchValue (F := F) (capturedColumn source.out i)
  den : ∀ i b : Fin (n+1), φ (source.out.rows i b).1.den =
    C (((n+1 : ℕ) : K)) * (F * φ source.out.ready.g)

/-- The bank and the unit belong to the same original owner and
the same evaluated word. The ideal is still before marked padding. -/
def OwnerExact (f : DenseMaskRow K s) (t : F.roots.toFinset)
    {W : V} (row : PostFirstNormRows D hs tp W) (source : Captured K Q)
    (shift : Sh → ℕ) (w : Ix → ℕ) (v : Fin (Size n w F) → K[X])
    (data : MountedOwnerWrap.Received K n s source.v F w shift) : Prop :=
  let word := data.1
  let raw := data.2.1
  let bank := data.2.2.2.1
  word = readWord w F v t.val ∧
  raw = DenseN4Wrap.fromWord (F := F) w f D.zeta source.target Prod.fst (capturedColumn source.out) word ∧
  ∃ (W' : V) (h : Lˣ),
    runPostFirstNormStep D hs hq tp hp t row = some (W',h) ∧
    Algebra.norm Kb (h : L) = algebraMap A Kb (φ source.target) ∧
    (∃ E' : V, (∀ j : Sh, E' (.inr j) = 0) ∧ W-divisor h = lam E') ∧
    W = lam W' + divisor h ∧ PostFirstUniform W' ∧
    read raw.den ≠ 0 ∧ read raw.num = (h : L)*read raw.den ∧
    (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
    Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A

set_option maxHeartbeats 1500000 in
/-- The selected word from the actual shared result goes straight
to the existing wrap, finite kernel, and ordered reduction. -/
theorem receive_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (ho : Odd Q) (hsp : F.Splits) (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (t : F.roots.toFinset) {W : V} (row : PostFirstNormRows D hs tp W) (source : Captured K Q)
    (auth : Authentic D hs tp W row source)
    (shift : Sh → ℕ) (w : Ix → ℕ) (v : Fin (Size n w F) → K[X])
    (hSelected : postFirstBoundedSelected D hs tp hp row =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F v t.val)) :
    ∃ data, MountedOwnerWrap.receiveSelected F hn f D.zeta t.val source.target source.out shift w v = some data ∧
      OwnerExact D hs hq tp hp f t row source shift w v data := by
  let x := readWord w F v t.val
  let r := DenseN4Wrap.fromWord (F := F) w f D.zeta source.target Prod.fst (capturedColumn source.out) x
  obtain ⟨W',h,_,hStep,hNorm,hA,hSigned,hUniform,hb,he⟩ :=
    MountedOwnerWrap.selectedWrap_exact D hs hq f hf tp hp ho hsp hprod hinj t W row
      source.out auth.g_ne source.target auth.target auth.cols auth.den w v hSelected
  obtain ⟨k,hk,hSpan⟩ := DenseN4Central.runRefresh_exact_of_den D hs hq hn f hf source.out.ready.g auth.g_ne t
    (effectiveAffineIdeal (roundedOrbitExponents W)) W rfl auth.effective hsp auth.g_div
    source.out.rows auth.den auth.finite r h hb he
  obtain ⟨bank,spare,hr,_,_,hpiv,hbank,_,_⟩ := DenseRefreshPivot.ordered_exact D hs hq k shift _
    (effectiveAffineIdeal_ne_bot _) hSpan
  have hPre : runCapturedPre hn f D.zeta source.out r shift = some ⟨k,bank,spare⟩ := by
    rw [DenseN4Central.runCapturedPre,hk,Option.bind_some,hr]
  let data : MountedOwnerWrap.Received K n s source.v F w shift := ⟨x,r,k,bank,spare⟩
  refine ⟨data,?_,rfl,rfl,W',h,hStep,hNorm,hA,hSigned,hUniform,hb,he,hpiv,hbank⟩
  exact congrArg (Option.map (fun tail => (⟨x,r,tail⟩ : MountedOwnerWrap.Received K n s source.v F w shift))) hPre

/-- Shared early tags remain distinct from an absent result.
The selected case keeps the original labels and one exact packet
for each captured owner. -/
def Observed {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
    (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (f : DenseMaskRow K s) (owner : Fin a → K) (start : Fin a)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (e : ↑F.roots.toFinset ≃ Fin a)
    (source : Fin a → Captured K Q) (shift : Sh → ℕ)
    (result : Option (Reply K n s a F source shift)) : Prop :=
  ∃ shared, MountedOwnerNormalize.run F f D.zeta owner inputs start = some shared ∧
  match shared with
  | .widthSplit p g c =>
    result = some (.widthSplit p g c) ∧
    MarkedWidthGate.Exact F owner (MountedOwnerNormalize.profile inputs) start (.split p g c)
  | .normalized w _ step =>
    match step with
    | .rank r j p g c checks =>
      result = some (.rank r.val j.val p g c checks) ∧ MarkedOriginalSplit F p g c
    | .homogenizer j p g c checks =>
      result = some (.homogenizer j p g c checks) ∧ MarkedOriginalSplit F p g c
    | .empty checks =>
      result = some (.empty checks) ∧ ∀ i : ↑F.roots.toFinset,
        postFirstBoundedSelected D hs tp hp (row i) = none
    | .selected j v checks =>
      ∃ data, result = some (.continued w j checks data) ∧
        ∀ i, (inputs i).finite.rows = (source i).out.rows ∧
          OwnerExact D hs hq tp hp f (e.symm i) (row (e.symm i)) (source i) shift w v (data i)

set_option maxHeartbeats 1900000 in
/-- Actual shared normalization followed by one traversal of the
already acquired original owners. Proof-side witnesses name each
old scalar unit from its very same selected shared word. -/
theorem run_exact {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
    (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (owner : Fin a → K) (start : Fin a)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (e : ↑F.roots.toFinset ≃ Fin a)
    (he : ∀ i : ↑F.roots.toFinset, owner (e i) = i.val)
    (source : Fin a → Captured K Q) (shift : Sh → ℕ)
    (hw : ∀ (i : ↑F.roots.toFinset) j, (row i).width j = MountedOwnerNormalize.profile inputs (e i) j)
    (hfinite : ∀ (i : ↑F.roots.toFinset) r j, φ ((inputs (e i)).finite.finite r j) =
      postFirstN4FiniteFrame D hs tp hp (row i) r j)
    (hlead : ∀ i : ↑F.roots.toFinset, (inputs (e i)).leading = postFirstN4LeadingFrame D hs tp (row i))
    (auth : ∀ i : Fin a, (inputs i).finite.rows = (source i).out.rows ∧
      Authentic D hs tp (U (e.symm i)) (row (e.symm i)) (source i)) :
    Observed D hs hq tp hp row f owner start inputs e source shift
      (run F hn f D.zeta owner inputs start source shift) := by
  obtain ⟨shared,hShared,hExact⟩ := MountedOwnerNormalize.mountedOwnerNormalize_exact D hs tp hp row
    f hf hv htr hsp owner e he inputs start hw hfinite hlead
  have hRun : run F hn f D.zeta owner inputs start source shift =
      dispatch F hn f D.zeta owner source shift shared := by
    unfold run
    rw [hShared,Option.bind_some]
  refine ⟨shared,hShared,?_⟩
  cases shared with
  | widthSplit p g c => exact ⟨hRun,hExact⟩
  | normalized w entries step =>
    cases step with
    | rank r j p g c checks => exact ⟨hRun,hExact.2.2⟩
    | homogenizer j p g c checks => exact ⟨hRun,hExact.2.2⟩
    | empty checks => exact ⟨hRun,hExact.2.2⟩
    | selected j v checks =>
      have each (i : Fin a) : ∃ data,
          MountedOwnerWrap.receiveSelected F hn f D.zeta (owner i) (source i).target
            (source i).out shift w v = some data ∧
          OwnerExact D hs hq tp hp f (e.symm i) (row (e.symm i)) (source i) shift w v data := by
        have hLabel : owner i = (e.symm i).val := by simpa only [Equiv.apply_symm_apply] using he (e.symm i)
        obtain ⟨data,hd,ha⟩ := receive_exact D hs hq tp hp hn f hf ho hsp hprod hinj
          (e.symm i) (row (e.symm i)) (source i) (auth i).2 shift w v (hExact.2.2 (e.symm i))
        exact ⟨data,by rw [hLabel]; exact hd,ha⟩
      classical
      choose data hData hAuth using each
      exact ⟨data,hRun.trans (dispatch_selected_exact F hn f D.zeta owner source shift w entries j checks v
        data hData),fun i => ⟨(auth i).1,hAuth i⟩⟩


end

end PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverse
