module

public import FactorizationAlgebra.RetainedMountedOwnerTraverse
public import FactorizationAlgebra.RetainedFinishedFieldHandoff
public import FactorizationAlgebra.RetainedTerminalDenseAggregate

/-! Finish one already selected shared round at the original owners.
At the cap the exact same finished banks are read by the terminal
aggregation interface, not by a later grade or root routine. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerSeal

open MountedOwnerTraverse (Captured traverse traverse_exact)
open FinishedFieldHandoff (Finished finishWidth)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s a m l : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

def shift (n d : ℕ) (i : Fin (n+1)) : ℕ := i.val*d

abbrev Sealed (K : Type) [Field K] [DecidableEq K] (n s l d : ℕ) (F : K[X])
    (w : (Fin (n+1) × Fin (n+1)) → ℕ) :=
  (data : MountedOwnerWrap.Received K n s l F w (shift n d)) ×
    Finished K (n+1) (finishWidth (DenseRefreshPivot.width data.2.2.1 (shift n d)) s d n) s

/-- Preserve the actual word, affine fraction and pre-bank alongside
the one finished bank. No orbit, target, or root request is made. -/
def sealOwner (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (t : K) (w : Ix → ℕ)
    (data : MountedOwnerWrap.Received K n s l F w (shift n d)) : Option (Sealed K n s l d F w) :=
  (FinishedFieldHandoff.finish f ζ d t data.2.2.2.1).map (Sigma.mk data)

inductive Reply (K : Type) [Field K] [DecidableEq K] (n s a d : ℕ)
    (F : K[X]) (source : Fin a → Captured K (n+1))
  | widthSplit (word left right : K[X])
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)
  | next (level : ℕ) (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
      (data : ∀ i : Fin a, Sealed K n s (source i).v d F w)
  | terminal (level : ℕ) (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
      (data : ∀ i : Fin a, Sealed K n s (source i).v d F w)

/-- The supplied index is the level just completed. Both the cap
and the ordinary handoff finish that same level once; the cap
returns the sealed data without requesting next geometry. -/
def dispatch (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (d level cap : ℕ)
    (owner : Fin a → K) (source : Fin a → Captured K Q)
    (reply : MountedOwnerTraverse.Reply K n s a F source (shift n d)) :
    Option (Reply K n s a d F source) :=
  match reply with
  | .widthSplit p g c => some (.widthSplit p g c)
  | .rank r j p g c checks => some (.rank r j p g c checks)
  | .homogenizer j p g c checks => some (.homogenizer j p g c checks)
  | .empty checks => some (.empty checks)
  | .continued w j checks data =>
    (traverse fun i => sealOwner F f ζ d (owner i) w (data i)).map fun cells =>
      if level < cap then .next level w j checks cells else .terminal level w j checks cells

noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d level cap : ℕ)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (source : Fin a → Captured K Q) : Option (Reply K n s a d F source) :=
  (MountedOwnerTraverse.run F hn f ζ owner inputs start source (shift n d)).bind
    (dispatch F f ζ d level cap owner source)

/-- The aggregate sees the actual finished rows, in the same slot
order, and their literal signed infinity coefficient. -/
def aggregatePacket (issued : Finished K Q l s) : TerminalDenseAggregate.Packet K Q :=
  ⟨l,DenseRefreshPivot.rows issued.seed,fun _ => issued.inf⟩

def terminalPackets (d : ℕ) (source : Fin a → Captured K Q)
    (reply : Reply K n s a d F source) : Option (Fin a → TerminalDenseAggregate.Packet K Q) :=
  match reply with
  | .terminal _ _ _ _ cells => some (fun i => aggregatePacket (cells i).2)
  | _ => none

theorem dispatch_continued_exact (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (d level cap : ℕ)
    (owner : Fin a → K) (source : Fin a → Captured K Q) (w : Ix → ℕ) (free checks : ℕ)
    (data : ∀ i, MountedOwnerWrap.Received K n s (source i).v F w (shift n d))
    (cells : ∀ i, Sealed K n s (source i).v d F w)
    (h : ∀ i, sealOwner F f ζ d (owner i) w (data i) = some (cells i)) :
    dispatch F f ζ d level cap owner source (.continued w free checks data) =
      some (if level < cap then .next level w free checks cells else .terminal level w free checks cells) :=
  congrArg (Option.map (fun q : ∀ i, Sealed K n s (source i).v d F w =>
    if level < cap then Reply.next level w free checks q else Reply.terminal level w free checks q))
    ((traverse_exact _ cells).mpr h)

noncomputable section

open DenseN4Central (clear scalarRows)
variable {d u : ℕ}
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
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "idealOf" => (fun T : V => effectiveAffineIdeal (roundedOrbitExponents T))

set_option maxHeartbeats 1600000 in
/-- Use the same literal refresh modulus of this raw wrap to
certify colength from the actual ordered bank, without a second
reduction or a supplied numerical dimension. -/
theorem colength_of_issued (f : DenseMaskRow K s) (hf : φ f = F)
    (U W : V) (row : PostFirstNormRows D hs tp U) (source : Captured K Q)
    (auth : MountedOwnerTraverse.Authentic D hs tp U row source)
    (r : DenseN4Wrap.Fraction K Q) (h : Lˣ) (hb : read r.den ≠ 0) (he : read r.num = (h : L)*read r.den)
    (pre : DensePivotRun.State K Q u)
    (hpiv : ∀ i, ShiftPivot (shift n d) (DensePivotIdeal.bankColumn pre i) i)
    (hSpan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows pre i)) =
      (idealOf (postNormOrbitMaximum D (U-divisor h))).restrictScalars A) :
    let E := idealOf (postNormOrbitMaximum D (U-divisor h))
    Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre := by
  let E := idealOf (postNormOrbitMaximum D (U-divisor h))
  let p := clear f D.zeta r
  let br := scalarRows (n := n) p.den
  let g := source.out.ready.g
  let G := DensePivotIdeal.bankColumn pre
  obtain ⟨_,_,_,_,hDen,hCross,_⟩ := DenseN4Central.clear_exact D hs hq f hf r h hb he
  let o : DenseN4Refresh.Output B L V := ⟨dec p.num,dec br,h,W⟩
  let M := DenseRefreshMatrix.literalModulus f g D.zeta br
  obtain ⟨hH,_⟩ := DenseRefreshMod.modulus_mem D hs hq f hf g auth.g_ne br hDen U auth.effective
    (idealOf U) rfl auth.g_div
  have hf' : φ f ≠ 0 := hf.symm ▸ D.monic.ne_zero
  have hMonic : (φ M).Monic := by
    unfold M
    rw [DenseRefreshMatrix.literalModulus_exact f g D.zeta br hf' hH]
    exact monic_normalize (mul_ne_zero hf' hH)
  have hMem : algebraMap A B (φ M) ∈ E :=
    DenseRefreshMatrix.returned_contains_modulus D hs hq f hf g auth.g_ne (idealOf U) U rfl
      auth.effective auth.g_div p.num br o rfl rfl hDen hCross
  have hDistinct : ShiftDistinct (shift n d) G := by
    intro i j k hi hj
    exact (shiftedPivot_unique _ _ (hpiv i) hi).trans (shiftedPivot_unique _ _ hj (hpiv j))
  have hspan' : Submodule.span A (Set.range fun i => (β).equivFun.symm (G i)) = E.restrictScalars A := by
    simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using hSpan
  obtain ⟨_,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    G (shift n d) E (effectiveAffineIdeal_ne_bot _) hDistinct hspan'
  exact DenseRefreshColength.pivot_colength D hs hq (shift n d) E pre hpiv c hc _ hMonic hMem

/-- A terminal bank is exactly the one just finished from the
still-retained raw pre-bank. Its admissible product packet reads
the physical rows, not a basis obtained from the proof. -/
def BankExact (f : DenseMaskRow K s) (t : F.roots.toFinset) (U W : V)
    (h : Lˣ) (w : Ix → ℕ) (data : MountedOwnerWrap.Received K n s l F w (shift n d))
    (cell : Sealed K n s l d F w) : Prop :=
  cell.1 = data ∧ cell.2.cover = f ∧ cell.2.zeta = D.zeta ∧ cell.2.d = d ∧
  cell.2.selected = t.val ∧ cell.2.r = (nextNormRoundingMultiplicity
    (postNormOrbitMaximum D (U-divisor h))).toNat ∧ cell.2.r < Q ∧
  splitCoverDivisorDegree W = 0 ∧ (∀ p : P, 0 ≤ W (.inl p)) ∧
  (∀ j, ShiftPivot (shift n d) (DensePivotIdeal.bankColumn cell.2.seed j) j) ∧
  TerminalDenseAggregate.Authentic D hs hq (aggregatePacket cell.2) W

/-- The actual ordered bank, signed sheets and rounded geometry.
The finite ideal alone does not determine negative coefficients. -/
structure RoundedBank (p : TerminalDenseAggregate.Packet K (n+1))
    (W : SplitCoverDivisor F (n+1)) : Prop where
  auth : TerminalDenseAggregate.Authentic D hs hq p W
  uniform : PostFirstUniform W
  noInert : TerminalRoundedDenominator.NoInertSupport D W

omit [DecidableEq K] in
/-- Among finite-effective divisors the minimum order attained in
the actual ideal determines every finite coefficient. -/
theorem effective_bank_unique (p : TerminalDenseAggregate.Packet K Q) (W W' : V)
    (hW : TerminalDenseAggregate.Authentic D hs hq p W)
    (hW' : TerminalDenseAggregate.Authentic D hs hq p W')
    (he : ∀ r : P, 0 ≤ W (.inl r)) (he' : ∀ r : P, 0 ≤ W' (.inl r)) : W = W' := by
  have hI : idealOf W = idealOf W' := by
    ext x
    change x ∈ (idealOf W).restrictScalars A ↔ x ∈ (idealOf W').restrictScalars A
    rw [← hW.span,← hW'.span]
  have ord_le (T U : V) (h : idealOf T = idealOf U) (r : P) :
      (roundedOrbitExponents U r : ℤ) ≤ (roundedOrbitExponents T r : ℤ) := by
    obtain ⟨x,hx,hn,hOrd⟩ := effectiveAffineIdeal_attains_order (roundedOrbitExponents T) r
    have hx' : x ∈ idealOf U := h ▸ hx
    exact (((effectiveAffineIdeal_mem_iff_orders _ _).mp hx').resolve_left hn r).trans_eq hOrd
  ext i
  cases i with
  | inl r =>
    have H := le_antisymm (ord_le W' W hI.symm r) (ord_le W W' hI r)
    change ((W (.inl r)).toNat : ℤ) = ((W' (.inl r)).toNat : ℤ) at H
    simpa only [Int.toNat_of_nonneg (he r),Int.toNat_of_nonneg (he' r)] using H
  | inr j => exact (hW.sheets j).symm.trans (hW'.sheets j)

omit [DecidableEq K] in
theorem rounded_bank_unique (p : TerminalDenseAggregate.Packet K Q) (W W' : V)
    (hW : RoundedBank D hs hq p W) (hW' : RoundedBank D hs hq p W') : W = W' :=
  effective_bank_unique D hs hq p W W' hW.auth hW'.auth hW.uniform.choose_spec.2.2.1
    hW'.uniform.choose_spec.2.2.1

set_option maxHeartbeats 1600000 in
theorem seal_of_adapted (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (t : F.roots.toFinset) (U E : V) (h : Lˣ)
    (hE : ∀ j : Sh, E (.inr j) = 0) (had : U-divisor h = lam E)
    (w : Ix → ℕ) (data : MountedOwnerWrap.Received K n s l F w (shift n d))
    (hSpan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows data.2.2.2.1 i)) =
      (idealOf (postNormOrbitMaximum D (U-divisor h))).restrictScalars A)
    (hCol : let I := idealOf (postNormOrbitMaximum D (U-divisor h))
      Module.Finite K (B ⧸ I) ∧ Module.finrank K (B ⧸ I) = DenseRefreshPivot.degreeSum data.2.2.2.1) :
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    let W := postNormLift D hq (splitInfinity_primitive D) hs t.val ht U h
    ∃ cell, sealOwner F f D.zeta d t.val w data = some cell ∧ BankExact D hs hq f t U W h w data cell := by
  obtain ⟨p,hp,hF,hζ,hd,hSel,_,hr,hR,hInf,hD,hW,hP,hBank⟩ :=
    FinishedFieldHandoff.finish_of_adapted D hs hq hn f hf t U E h hE had data.2.2.2.1 hSpan hCol
  let cell : Sealed K n s l d F w := ⟨data,p⟩
  refine ⟨cell,congrArg (Option.map (fun p => (⟨data,p⟩ : Sealed K n s l d F w))) hp,rfl,hF,hζ,hd,hSel,hr,hR,hD,hW,hP,?_⟩
  exact ⟨hBank,fun j => (hInf j).symm⟩

/-- Finish the actual selected owner, preserving precisely the h
named by the same reference check and its signed edge. -/
theorem seal_owner_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (t : F.roots.toFinset) (U : V) (row : PostFirstNormRows D hs tp U) (source : Captured K Q)
    (auth : MountedOwnerTraverse.Authentic D hs tp U row source)
    (w : Ix → ℕ) (v : Fin (MountedOwnerNormalize.Size n w F) → K[X])
    (data : MountedOwnerWrap.Received K n s source.v F w (shift n d))
    (hData : MountedOwnerTraverse.OwnerExact D hs hq tp hp f t row source (shift n d) w v data) :
    ∃ cell, sealOwner F f D.zeta d t.val w data = some cell ∧
      ∃ (W : V) (h : Lˣ), runPostFirstNormStep D hs hq tp hp t row = some (W,h) ∧
        read data.2.1.den ≠ 0 ∧ read data.2.1.num = (h : L)*read data.2.1.den ∧
        U = lam W + divisor h ∧ BankExact D hs hq f t U W h w data cell ∧
        PostFirstUniform W ∧ TerminalRoundedDenominator.NoInertSupport D W := by
  obtain ⟨_,_,W,h,hStep,_,⟨E,hE,had⟩,hSigned,hUniform,hB,hRaw,hPivot,hSpan⟩ := hData
  have hCol := colength_of_issued D hs hq tp f hf U W row source auth data.2.1 h hB hRaw
    data.2.2.2.1 hPivot hSpan
  obtain ⟨cell,hCell,hExact⟩ := seal_of_adapted D hs hq hn f hf t U E h hE had w data hSpan hCol
  have hW : W = postNormLift D hq (splitInfinity_primitive D) hs t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) U h := by
    unfold runPostFirstNormStep at hStep
    obtain ⟨x,_,e⟩ := Option.map_eq_some_iff.mp hStep
    obtain ⟨hW,hx⟩ := Prod.mk.inj e
    simpa only [hx] using hW.symm
  have hNo := TerminalRoundedDenominator.lift_noInert D hs hq t.val
    ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) U W h hW hSigned
  exact ⟨cell,hCell,W,h,hStep,hB,hRaw,hSigned,hW.symm ▸ hExact,hUniform,hNo⟩

/-- Literal source projection at the cap: the aggregate input uses
the exact same bank and signed sheets as the marked finish. -/
theorem terminalPackets_exact (f : DenseMaskRow K s) (level : ℕ)
    (source : Fin a → Captured K Q) (w : Ix → ℕ) (free checks : ℕ)
    (t : Fin a → ↑F.roots.toFinset) (U W : Fin a → V) (h : Fin a → Lˣ)
    (data : ∀ i, MountedOwnerWrap.Received K n s (source i).v F w (shift n d))
    (cells : ∀ i, Sealed K n s (source i).v d F w)
    (honest : ∀ i, BankExact D hs hq f (t i) (U i) (W i) (h i) w (data i) (cells i)) :
    terminalPackets d source (.terminal level w free checks cells) =
      some (fun i => aggregatePacket (cells i).2) ∧
    ∀ i, TerminalDenseAggregate.Authentic D hs hq (aggregatePacket (cells i).2) (W i) := by
  refine ⟨rfl,fun i => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,H⟩ := honest i
  exact H

/-- This witness concerns the actual earlier shared traversal.
It is not a family of caller-supplied proposed finite outputs. -/
def Observed {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
    (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (hn : 1 < Q) (f : DenseMaskRow K s) (owner : Fin a → K) (start : Fin a)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (e : ↑F.roots.toFinset ≃ Fin a)
    (source : Fin a → Captured K Q) (level cap : ℕ) (result : Reply K n s a d F source) : Prop :=
  ∃ old, MountedOwnerTraverse.run F hn f D.zeta owner inputs start source (shift n d) = some old ∧
  match old with
  | .widthSplit p g c => result = .widthSplit p g c ∧
      MarkedWidthGate.Exact F owner (MountedOwnerNormalize.profile inputs) start (.split p g c)
  | .rank r j p g c checks => result = .rank r j p g c checks ∧ MarkedOriginalSplit F p g c
  | .homogenizer j p g c checks => result = .homogenizer j p g c checks ∧ MarkedOriginalSplit F p g c
  | .empty checks => result = .empty checks ∧ ∀ i : ↑F.roots.toFinset,
      postFirstBoundedSelected D hs tp hp (row i) = none
  | .continued w free checks data =>
    ∃ cells, result = (if level < cap then .next level w free checks cells else .terminal level w free checks cells) ∧
      ∀ i, ∃ (W : V) (h : Lˣ),
        runPostFirstNormStep D hs hq tp hp (e.symm i) (row (e.symm i)) = some (W,h) ∧
        read (data i).2.1.den ≠ 0 ∧ read (data i).2.1.num = (h : L)*read (data i).2.1.den ∧
        U (e.symm i) = lam W + divisor h ∧ BankExact D hs hq f (e.symm i) (U (e.symm i)) W h w
          (data i) (cells i) ∧ PostFirstUniform W ∧ TerminalRoundedDenominator.NoInertSupport D W

set_option maxHeartbeats 2000000 in
/-- Finish the actual successful traversal from the single earlier
shared solve. The only post-selection calls in this controller
are the original owner finishes. At the cap the output instead
has the terminal constructor over those exact same banks. -/
theorem run_of_observed {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
    (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (owner : Fin a → K) (start : Fin a)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (e : ↑F.roots.toFinset ≃ Fin a)
    (he : ∀ i : ↑F.roots.toFinset, owner (e i) = i.val) (source : Fin a → Captured K Q)
    (level cap : ℕ)
    (auth : ∀ i, MountedOwnerTraverse.Authentic D hs tp (U (e.symm i)) (row (e.symm i)) (source i))
    (earlier : MountedOwnerTraverse.Observed D hs hq tp hp row f owner start inputs e source (shift n d)
      (MountedOwnerTraverse.run F hn f D.zeta owner inputs start source (shift n d))) :
    ∃ result, run F hn f D.zeta d level cap owner inputs start source = some result ∧
      Observed D hs hq tp hp row hn f owner start inputs e source level cap result := by
  obtain ⟨shared,_,hExact⟩ := earlier
  have route (old : MountedOwnerTraverse.Reply K n s a F source (shift n d))
      (h : MountedOwnerTraverse.run F hn f D.zeta owner inputs start source (shift n d) = some old) :
      run F hn f D.zeta d level cap owner inputs start source = dispatch F f D.zeta d level cap owner source old := by
    unfold run
    rw [h,Option.bind_some]
  cases shared with
  | widthSplit p g c =>
    exact ⟨.widthSplit p g c,route _ hExact.1,_,hExact.1,rfl,hExact.2⟩
  | normalized w entries step =>
    cases step with
    | rank r j p g c checks =>
      exact ⟨.rank r.val j.val p g c checks,route _ hExact.1,_,hExact.1,rfl,hExact.2⟩
    | homogenizer j p g c checks =>
      exact ⟨.homogenizer j p g c checks,route _ hExact.1,_,hExact.1,rfl,hExact.2⟩
    | empty checks => exact ⟨.empty checks,route _ hExact.1,_,hExact.1,rfl,hExact.2⟩
    | selected j v checks =>
      obtain ⟨data,hEarlier,hOwners⟩ := hExact
      have each (i : Fin a) :
          ∃ cell, sealOwner F f D.zeta d (owner i) w (data i) = some cell ∧
            ∃ (W : V) (h : Lˣ),
              runPostFirstNormStep D hs hq tp hp (e.symm i) (row (e.symm i)) = some (W,h) ∧
              read (data i).2.1.den ≠ 0 ∧ read (data i).2.1.num = (h : L)*read (data i).2.1.den ∧
              U (e.symm i) = lam W + divisor h ∧ BankExact D hs hq f (e.symm i) (U (e.symm i)) W h w
                (data i) cell ∧ PostFirstUniform W ∧ TerminalRoundedDenominator.NoInertSupport D W := by
        have hLabel : owner i = (e.symm i).val := by simpa only [Equiv.apply_symm_apply] using he (e.symm i)
        rw [hLabel]
        obtain ⟨cell,hCell,W,h,hStep,hDen,hRaw,hSigned,hBank,hUniform,hNo⟩ :=
          seal_owner_exact D hs hq tp hp hn f hf (e.symm i) (U (e.symm i)) (row (e.symm i)) (source i)
            (auth i) w v (data i) (hOwners i).2
        exact ⟨cell,hCell,W,h,hStep,hDen,hRaw,hSigned,hBank,hUniform,hNo⟩
      classical
      choose cells hCells hBank using each
      exact ⟨_,(route _ hEarlier).trans (dispatch_continued_exact F f D.zeta d level cap owner source
        w j checks data cells hCells),_,hEarlier,cells,rfl,hBank⟩


end

end PrimeFieldFactorization.RiemannRoch.MountedOwnerSeal
