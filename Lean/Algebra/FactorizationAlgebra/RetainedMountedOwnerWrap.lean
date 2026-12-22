module

public import FactorizationAlgebra.RetainedMountedOwnerNormalize
public import FactorizationAlgebra.RetainedDenseAllGradesRefresh

/-! A selected shared word is evaluated once at its original owner
and goes straight into the dense wrap and captured finite refresh.
No owner reruns the bounded selector. Early replies bypass the wrap. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerWrap

open DenseN4Central (capturedColumn capturedWidth runCapturedPre refreshWidth)
open DenseN4Wrap (Word Fraction)
open MountedOwnerNormalize (Size readWord readWord_project)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s u v z : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

abbrev Received (K : Type) [Field K] [DecidableEq K] (n s v : ℕ) (F : K[X])
    (w : (Fin (n+1) × Fin (n+1)) → ℕ) (shift : Fin (n+1) → ℕ) :=
  Word (N2KernelIndex (n+1)) w F ×
    ((a : Fraction K (n+1)) ×
      (k : DenseRefreshKernel.Output K n (refreshWidth n s v a.den.width)) ×
      DensePivotRun.State K (n+1) (DenseRefreshPivot.width k shift) × ℕ)

inductive Reply (K : Type) [Field K] [DecidableEq K] (n s v : ℕ) (F : K[X]) (shift : Fin (n+1) → ℕ)
  | widthSplit (word left right : K[X])
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)
  | refreshed (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
      (data : Received K n s v F w shift)

/-- Just the same packed owner word, its one wrap and one finite
pre-bank call. All finite columns come from the captured bank. -/
noncomputable def receiveSelected (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v) (shift : Sh → ℕ)
    (w : Ix → ℕ) (common : Fin (Size n w F) → K[X]) :
    Option (Received K n s v F w shift) :=
  let word := readWord w F common t
  let a := DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) word
  (runCapturedPre hn f ζ out a shift).map (fun tail => ⟨word,a,tail⟩)

/-- Rank, homogenizer, width-split and empty replies do not evaluate
a field word or touch the finite refresh. Only the shared selected
constructor reaches the actual owner consumer. -/
noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ t : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v) (shift : Sh → ℕ)
    (reply : MountedOwnerNormalize.Reply K n F) : Option (Reply K n s v F shift) :=
  match reply with
  | .widthSplit a g c => some (.widthSplit a g c)
  | .normalized w _ normalized =>
    match normalized with
    | .rank r j a g c checks => some (.rank r.val j.val a g c checks)
    | .homogenizer j a g c checks => some (.homogenizer j a g c checks)
    | .empty checks => some (.empty checks)
    | .selected j v checks =>
      (receiveSelected F hn f ζ t target out shift w v).map (.refreshed w j checks)

/-- On the actual shared selected constructor, the owner output is
just the direct receiver's reply with the same free slot and count. -/
theorem run_selected_read (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ t : K)
    (target : DenseMaskRow K z) (out : DenseOrbitAllGrades.Output K Q u v) (shift : Sh → ℕ)
    (w : Ix → ℕ) (entries : MarkedOuterFrame.Entries K Ix Ix SIdx) (free checks : ℕ)
    (common : Fin (Size n w F) → K[X]) :
    run F hn f ζ t target out shift (.normalized w entries (.selected free common checks)) =
      (receiveSelected F hn f ζ t target out shift w common).map (.refreshed w free checks) := rfl

omit [DecidableEq K] in
/-- For an already observed wrap, the finite part depends exactly on
the bounded t coefficients. Equality of those polynomial projections
does not identify the other packed coordinates or reselect them. -/
theorem fromWord_eq_of_t (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (target : DenseMaskRow K z)
    (out : DenseOrbitAllGrades.Output K Q u v) (w : Ix → ℕ)
    (x y : Word YIdx w F) (h : boundedNormT w F x = boundedNormT w F y) :
    DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) x =
      DenseN4Wrap.fromWord (F := F) w f ζ target Prod.fst (capturedColumn out) y := by
  have H (i : Ix) (k : Fin (w i+1)) : x (.inl ⟨i,k⟩) = y (.inl ⟨i,k⟩) := by
    have hc := congrArg (fun p : K[X] => p.coeff k.val) (congrFun h i)
    change (φ (fun l : Fin (w i+1) => x (.inl ⟨i,l⟩))).coeff k.val =
      (φ (fun l : Fin (w i+1) => y (.inl ⟨i,l⟩))).coeff k.val at hc
    simpa only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left k.isLt] using hc
  unfold DenseN4Wrap.fromWord
  rw [funext fun i => funext (H i)]

noncomputable section

variable {d m : ℕ}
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
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one

set_option maxHeartbeats 2400000 in
/-- Bind the inherited shared word to the actual existing scalar
receiver's unit. The common qFg is used only to prove the same
fraction, never to reconstruct or reselect the field word. -/
theorem selectedWrap_exact (f : DenseMaskRow K s) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (t : F.roots.toFinset) (W : V) (row : PostFirstNormRows D hs tp W)
    (out : DenseOrbitAllGrades.Output K Q u v) (hg : φ out.ready.g ≠ 0)
    (target : DenseMaskRow K z) (hTarget : row.target = algebraMap A Kb (φ target))
    (hCols : ∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
      denseMarkedBranchValue (F := F) (capturedColumn out i))
    (hDen : ∀ i b : Sh, φ (out.rows i b).1.den = C (((Q : ℕ) : K)) * (F * φ out.ready.g))
    (w : Ix → ℕ) (common : Fin (Size n w F) → K[X])
    (hSelected : postFirstBoundedSelected D hs tp hp row =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F common t.val)) :
    let x := readWord w F common t.val
    let a := DenseN4Wrap.fromWord (F := F) w f D.zeta target Prod.fst (capturedColumn out) x
    ∃ (W' : V) (h : Lˣ),
      consumePostFirstReceivedStep D hs hq tp row t (boundedNormT w F x) = some (W',h) ∧
      runPostFirstNormStep D hs hq tp hp t row = some (W',h) ∧
      Algebra.norm Kb (h : L) = algebraMap A Kb (φ target) ∧
      (∃ E' : V, (∀ j : Sh, E' (.inr j) = 0) ∧ W-divisor h = lam E') ∧
      W = lam W' + divisor h ∧ PostFirstUniform W' ∧
      read a.den ≠ 0 ∧ read a.num = (h : L)*read a.den := by
  let x := readWord w F common t.val
  let a := DenseN4Wrap.fromWord (F := F) w f D.zeta target Prod.fst (capturedColumn out) x
  have he : postFirstBoundedSelected D hs tp hp row =
      some (boundedNormT w F x,boundedNormY w F x) := hSelected
  obtain ⟨W',h,hRecv,hOld,hWrap,_,hNorm,⟨E',_,_,hE',had⟩,hSigned,hUniform⟩ :=
    consumePostFirstReceivedStep_exact D hs hq tp hp row ho hsp hprod hinj t
      (boundedNormT w F x) (boundedNormY w F x) he
  let den := C (((Q : ℕ) : K)) * (F * φ out.ready.g)
  have hc : den ≠ 0 := mul_ne_zero ((_root_.map_ne_zero C).mpr hq) (mul_ne_zero D.monic.ne_zero hg)
  have hChosen := DenseN4Wrap.chosen_read w Prod.fst (capturedColumn out) den hc
    (fun i => hDen i.2 i.1) x
  have hValue := DenseN4Wrap.wrap_scaled D hs hq f hf target _ _ den hc hChosen
  have hPack : postFirstN4Pack D hs tp row =
      normCommonPackedCols Prod.fst (fun i => denseMarkedBranchValue (F := F) (capturedColumn out i)) := by
    unfold postFirstN4Pack
    rw [funext hCols]
  rw [hPack,hTarget] at hWrap
  have hRaw : read a.num / read a.den = (h : L) := hValue.trans hWrap.symm
  have hb : read a.den ≠ 0 := fun hz => h.ne_zero (by rw [hz,div_zero] at hRaw; exact hRaw.symm)
  exact ⟨W',h,hRecv,hOld,hNorm.trans hTarget,⟨E',hE',by rw [had]; exact sub_sub_cancel _ _⟩,
    hSigned,hUniform,hb,(div_eq_iff hb).mp hRaw⟩

set_option maxHeartbeats 2400000 in
/-- The selected shared row refreshes the same captured original bank.
The original receiver's exact unit is used for the finite ideal; neither
the affine wrap nor the finite refresh reselects. -/
theorem run_selected_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (t : F.roots.toFinset) (pre : DensePivotRun.State K Q u) (out)
    (hOut : DenseOrbitAllGrades.restart hn f D.zeta d t.val pre = some out)
    (W : V) (row : PostFirstNormRows D hs tp W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hg : φ out.ready.g ≠ 0)
    (hgDiv : postNormPrefix D W Q = divisor
      (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg)))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (target : DenseMaskRow K z) (hTarget : row.target = algebraMap A Kb (φ target))
    (hCols : ∀ i : Ix, normCRT_reducedCols D W hs row.basis i =
      denseMarkedBranchValue (F := F) (capturedColumn out i))
    (shift : Sh → ℕ) (w : Ix → ℕ) (common : Fin (Size n w F) → K[X])
    (hSelected : postFirstBoundedSelected D hs tp hp row =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F common t.val)) :
    let x := readWord w F common t.val
    let a := DenseN4Wrap.fromWord (F := F) w f D.zeta target Prod.fst (capturedColumn out) x
    ∃ k bank spare, ∃ (W' : V) (h : Lˣ),
      runCapturedPre hn f D.zeta out a shift = some ⟨k,bank,spare⟩ ∧
      runPostFirstNormStep D hs hq tp hp t row = some (W',h) ∧
      Algebra.norm Kb (h : L) = algebraMap A Kb (φ target) ∧
      (∃ E' : V, (∀ j : Sh, E' (.inr j) = 0) ∧ W-divisor h = lam E') ∧
      W = lam W' + divisor h ∧ PostFirstUniform W' ∧
      read a.den ≠ 0 ∧ read a.num = (h : L)*read a.den ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  let x := readWord w F common t.val
  let a := DenseN4Wrap.fromWord (F := F) w f D.zeta target Prod.fst (capturedColumn out) x
  have hDen (i b : Sh) : φ (out.rows i b).1.den = C (((Q : ℕ) : K)) * (F * φ out.ready.g) := by
    rw [DenseOrbitAllGrades.restart_den hn f D.zeta d t.val pre out hOut i b,hf]
  obtain ⟨W',h,_,hStep,hNorm,hA,hSigned,hUniform,hb,he⟩ :=
    selectedWrap_exact D hs hq f hf tp hp ho hsp hprod hinj t W row out hg target hTarget
      hCols hDen w common hSelected
  obtain ⟨k,bank,spare,hPre,_,_,hPiv,hSpan⟩ := DenseN4Central.runCapturedPre_exact D hs hq hn f hf t pre out hOut
    (effectiveAffineIdeal (roundedOrbitExponents W)) W rfl hW hsp hg hgDiv hRows a h hb he shift
  exact ⟨k,bank,spare,W',h,hPre,hStep,hNorm,hA,hSigned,hUniform,hb,he,hPiv,hSpan⟩

/-- On the proof frame that observes the shared normalization, its
actual return specializes to the exact field word that is consumed.
This certificate is proof-only: the runtime takes the literal reply. -/
theorem ownerSelected_auth (tp : Fin m → K) (hp : (n+1).Prime)
    (U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1))
    (fr : PostFirstMarkedFrames D hs tp hp U)
    (hn : F ≠ 1) (hsp : F.Splits) (t : F.roots.toFinset)
    (free checks : ℕ) (common : Fin (Size n fr.width F) → K[X])
    (hShared : runPostFirstMarkedNormalize D hs tp hp U fr = .selected free common checks) :
    postFirstBoundedSelected D hs tp hp (fr.row t) =
      some (boundedNormT fr.width F (readWord fr.width F common t.val),
        boundedNormY fr.width F (readWord fr.width F common t.val)) :=
  postFirstMarkedSelected_auth D hs tp hp U fr hn hsp t free common checks hShared

variable {Owners : Type} [Fintype Owners] [DecidableEq Owners]

/-- Obtain the same field word directly from the actual outer caller's
selected reply and its acquired mounted-row correctness certificate.
This discharges the input expected by the selected receive theorem. -/
theorem mountedSelected_auth (tp : Fin m → K) (hp : (n+1).Prime)
    {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
    (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s) (hn : F ≠ 1) (hsp : F.Splits)
    (owner : Owners → K) (e : ↑F.roots.toFinset ≃ Owners)
    (he : ∀ i : ↑F.roots.toFinset, owner (e i) = i.val)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners)
    (hw : ∀ (i : ↑F.roots.toFinset) a, (row i).width a = MountedOwnerNormalize.profile inputs (e i) a)
    (hfinite : ∀ (i : ↑F.roots.toFinset) r a, φ ((inputs (e i)).finite.finite r a) =
      postFirstN4FiniteFrame D hs tp hp (row i) r a)
    (hlead : ∀ i : ↑F.roots.toFinset, (inputs (e i)).leading = postFirstN4LeadingFrame D hs tp (row i))
    (t : F.roots.toFinset) (w : Ix → ℕ) (entries : MarkedOuterFrame.Entries K Ix Ix SIdx)
    (free checks : ℕ) (common : Fin (Size n w F) → K[X])
    (hShared : MountedOwnerNormalize.run F f D.zeta owner inputs start =
      some (.normalized w entries (.selected free common checks))) :
    postFirstBoundedSelected D hs tp hp (row t) =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F common t.val) := by
  obtain ⟨reply,hReply,hExact⟩ := MountedOwnerNormalize.mountedOwnerNormalize_exact D hs tp hp row f hf hv hn hsp
    owner e he inputs start hw hfinite hlead
  rw [Option.some.inj (hReply.symm.trans hShared)] at hExact
  exact hExact.2.2 t


end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerWrap
