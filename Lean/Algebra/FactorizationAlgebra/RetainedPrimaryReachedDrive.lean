module

public import FactorizationAlgebra.RetainedReachedScalarAuth
public import FactorizationAlgebra.RetainedMountedFirstIssued
public import FactorizationAlgebra.RetainedMountedIndividualLive

/-! One later round over the literal adjacent field. Each old sealed
owner yields one captured tuple and its own mounted frame. The existing
shared solver and its original sealing controller consume this vector. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedDrive
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar run NextGeometry orbit_word_nonzero)
open PrimaryReachedFrame (runMount)
open FinishedFieldHandoff (Finished mapWord)
open MountedOwnerLoop (Banks Chart)
open MountedOwnerTraverse (Captured traverse_exact)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local notation "Kb" => RatFunc K
local notation "φ" => denseCertificatePolynomial
local notation "Ix" => Fin Q × Fin Q

local instance primaryDriveDecEq : DecidableEq K := Classical.decEq _

variable {s m : ℕ}

abbrev Slot (k : Type) (n s m : ℕ) [Field k] :=
  DenseReducedN4Leading.Input k (n+1) m s × Captured k (n+1)

/-- Capture and mount in the same bind: there is no second
call to the handoff merely to recover its grades or target. -/
def prepareSlot (c : Chart K n s m) (b : Σ u, Finished (Old T) Q u s) : Option (Slot K n s m) :=
  (run T b.2).bind fun (out,r,target) =>
    (MountedReachedFrame.mountReached c.port (mapWord (scalar T) b.2.cover)
      (scalar T b.2.zeta) b.2.d c.alpha c.owner out r target).map
        (fun input => (input,⟨b.1,_,out,target⟩))

theorem prepareSlot_frame (c : Chart K n s m) (b : Σ u, Finished (Old T) Q u s) :
    (prepareSlot T c b).map Prod.fst = runMount T c.port c.alpha c.owner b.2 := by
  unfold prepareSlot runMount
  cases h : run T b.2 with
  | none => rfl
  | some p =>
    obtain ⟨out,r,target⟩ := p
    rw [Option.bind_some,Option.bind_some]
    let M := MountedReachedFrame.mountReached c.port (mapWord (scalar T) b.2.cover)
      (scalar T b.2.zeta) b.2.d c.alpha c.owner out r target
    let x : Captured K Q := ⟨b.1,_,out,target⟩
    change (M.map (fun input => (input,x))).map Prod.fst = M
    cases M <;> rfl

def prepare (c : Chart K n s m) (old : Banks (Old T) n s m) :=
  MountedOwnerTraverse.traverse (fun i => prepareSlot T c (old i))

/-- Ordinary successor only: the bound `level+1` selects the existing
ordinary seal branch, never the terminal packaging branch. -/
def drive (c : Chart K n s m) (old : Banks (Old T) n s m) (level : ℕ) :
    Option (Σ pre : Fin m → Slot K n s m,
      MountedOwnerSeal.Reply K n s m c.d c.F (fun i => (pre i).2)) :=
  (prepare T c old).bind fun pre =>
    (MountedOwnerSeal.run c.F c.order c.cover c.zeta c.d level (level+1) c.owner
      (fun i => (pre i).1) c.start (fun i => (pre i).2)).map (Sigma.mk pre)

theorem refuses_slot (c : Chart K n s m) (old : Banks (Old T) n s m) (level : ℕ)
    (i : Fin m) (h : runMount T c.port c.alpha c.owner (old i).2 = none) :
    drive T c old level = none := by
  have H : prepare T c old = none := by
    cases hp : prepare T c old with
    | none => rfl
    | some pre =>
      have hSlot : prepareSlot T c (old i) = some (pre i) := (traverse_exact _ _).mp hp i
      have hh := prepareSlot_frame T c (old i)
      rw [hSlot, h] at hh
      cases hh
  simp [drive,H]

variable {F : (Next T)[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q

/-- The issued reached tuple and geometry before supplying its norm.
The target and rows are attached to a literal successful handoff. -/
structure Issued {u : ℕ} (b : Finished (Old T) Q u s) (W : V) (tp : Fin m → K) where
  geom : (Old T)[X]
  geometry : NextGeometry T D hs hq b W geom
  out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n)
  target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n)
  issued : run T b = some (out,b.r,target)
  selected : out.ready.selected = scalar T b.selected
  inf : out.ready.inf = b.inf
  rows : DenseReducedGrades.Semantics D hs W out.rows
  den : ∀ i j, φ (out.rows i j).1.den = C ((Q : ℕ) : K)*(F*φ out.ready.g)
  monicOrbit : φ out.ready.g = normalize ((geom*(X-C b.selected)^b.r).map (scalar T))
  normalizedTarget : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / geom.eval b.selected) *
    geom * (X-C b.selected)^b.r).map (scalar T)
  off_selected : ∀ i (hr : F.IsRoot (tp i)), tp i ≠ scalar T b.selected →
    W (.inl (markedAffineCenter (q := Q) hs (tp i) hr)) = 0
/-- The same issued tuple, now equipped with a norm of its literal target. -/
structure Returned {u : ℕ} (b : Finished (Old T) Q u s) (W : V) (tp : Fin m → K)
    extends Issued T D hs hq b W tp where
  norm : ∃ a : Lˣ, Algebra.norm Kb (a : L) = algebraMap K[X] Kb (φ target)

def ctx (f : DenseMaskRow K s) (tp : Fin m → K) (start : Fin m)
    (port : RetainedScalarRootPort K Q) : Chart K n s m :=
  ⟨F,f,D.zeta,d,D.alpha,tp,start,port,T.prime.one_lt⟩

set_option maxHeartbeats 1500000 in
/-- One successful return yields both the actual prepared capture
and the exact row evidence consumed by the ordinary later solver. -/
theorem prepareSlot_exact (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (start : Fin m)
    (port : RetainedScalarRootPort K Q) (b : Σ u, Finished (Old T) Q u s)
    (hd : b.2.d = d) (hc : mapWord (scalar T) b.2.cover = f) (hζ : scalar T b.2.zeta = D.zeta)
    (i : Fin m) (hMark : scalar T b.2.selected = tp i) (W : V) (R : Returned T D hs hq b.2 W tp) :
    ∃ (slot : Slot K n s m) (row : PostFirstNormRows D hs tp W),
      prepareSlot T (ctx T D f tp start port) b = some slot ∧
      slot.2 = ⟨b.1,_,R.out,R.target⟩ ∧
      slot.1.finite.rows = slot.2.out.rows ∧
      (∀ i : Ix, row.width i = (slot.1.finite.rows i.2 i.1).2) ∧
      (∀ r i : Ix, φ (slot.1.finite.finite r i) = postFirstN4FiniteFrame D hs tp T.prime row r i) ∧
      slot.1.leading = postFirstN4LeadingFrame D hs tp row ∧
      MountedOwnerTraverse.Authentic D hs tp W row slot.2 := by
  obtain ⟨a,ha⟩ := R.norm
  have hf' : φ (mapWord (scalar T) b.2.cover) = F := hc ▸ hf
  have hAuth := ReachedScalarAuth.of_issued T D hs hq b.2 hf' tp hprod i hMark W R.geom
    R.geometry R.off_selected R.target R.normalizedTarget
  obtain ⟨input,row,hMounted,_,hTarget,hRows,_,hWidths,hFinite,hLead,hCols⟩ :=
    PrimaryReachedFrame.from_return_cols T D hs hq port b.2 hd hf' hv hζ tp hprod W R.geom
      R.geometry R.out R.target R.issued R.selected R.inf R.rows R.normalizedTarget hAuth a ha
  have hPrep := hMounted
  rw [PrimaryReachedFrame.runMount,R.issued,Option.bind_some] at hPrep
  let fresh : Captured K Q := ⟨b.1,_,R.out,R.target⟩
  have hPrep' : prepareSlot T (ctx T D f tp start port) b = some (input,fresh) := by
    rw [prepareSlot,R.issued,Option.bind_some]
    exact congrArg (Option.map (fun x => (x,fresh))) hPrep
  let P := (R.geom*(X-C b.2.selected)^b.2.r).map (scalar T)
  have hP : P ≠ 0 := orbit_word_nonzero T b.2 R.geom R.geometry.offmark
  have hg : φ R.out.ready.g ≠ 0 := by
    intro hz
    rw [R.monicOrbit] at hz
    exact hP (normalize_eq_zero.mp hz)
  have hDiv : postNormPrefix D W Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q (φ R.out.ready.g)) (basePolynomial_map_ne_zero hg)) := by
    have H := uniformOrbit_normalize_divisor D P hP
    have he : Units.mk0 (coverPolynomial F Q (normalize P))
        (basePolynomial_map_ne_zero (by simpa using hP)) =
        Units.mk0 (coverPolynomial F Q (φ R.out.ready.g)) (basePolynomial_map_ne_zero hg) := by
      apply Units.ext
      exact congrArg (coverPolynomial F Q) R.monicOrbit.symm
    rw [he] at H
    exact R.geometry.orbit.trans H.symm
  exact ⟨⟨input,fresh⟩,row,hPrep',rfl,hRows,hWidths,hFinite,hLead,
    ⟨R.geometry.effective,hg,hDiv,hTarget,R.rows,hCols,R.den⟩⟩

set_option maxHeartbeats 1900000 in
/-- One actual later step uses the original ordered marks, the
exact prepared captures, then the unchanged solver and owner seals.
The hypotheses authenticate that supplied window's geometry and norm;
no totality for future windows is asserted here. -/
theorem drive_exact (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s) (hF : F ≠ 1)
    (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (start : Fin m)
    (port : RetainedScalarRootPort K Q) (old : Banks (Old T) n s m) (level : ℕ)
    (W : Fin m → V)
    (hd : ∀ i, (old i).2.d = d) (hc : ∀ i, mapWord (scalar T) (old i).2.cover = f)
    (hζ : ∀ i, scalar T (old i).2.zeta = D.zeta)
    (oldLabels : Fin m → K₀) (hTp : tp = fun i => algebraMap K₀ K (oldLabels i))
    (hOld : ∀ i, (old i).2.selected = algebraMap K₀ (Old T) (oldLabels i))
    (R : ∀ i, Returned T D hs hq (old i).2 (W i) tp) :
    let e := MountedFirstIssued.rootEquiv D.monic hs tp hprod
    ∃ (pre : Fin m → Slot K n s m)
      (rows : ∀ t : ↥F.roots.toFinset, PostFirstNormRows D hs tp (W (e t)))
      (r : MountedOwnerSeal.Reply K n s m d F (fun i => (pre i).2)),
      prepare T (ctx T D f tp start port) old = some pre ∧
      (∀ i, (pre i).2 = ⟨(old i).1,_,(R i).out,(R i).target⟩) ∧
      (∀ i, (pre i).2.out.ready.selected = tp i) ∧
      drive T (ctx T D f tp start port) old level = some ⟨pre,r⟩ ∧
      MountedOwnerSeal.Observed D hs hq tp T.prime rows T.prime.one_lt f tp start
        (fun i => (pre i).1) e (fun i => (pre i).2) level (level+1) r := by
  let e := MountedFirstIssued.rootEquiv D.monic hs tp hprod
  have he := MountedFirstIssued.rootEquiv_label D.monic hs tp hprod
  have hi : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have hsp : F.Splits := hprod ▸ Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hMark (i : Fin m) : scalar T (old i).2.selected = tp i := by
    rw [hOld i, PrimaryReachedOwner.scalar_base, hTp]
  have each (i : Fin m) := prepareSlot_exact T D hs hq f hf hv tp hprod start port
    (old i) (hd i) (hc i) (hζ i) i (hMark i) (W i) (R i)
  choose pre rs hPre hCapt hRows hWidths hFinite hLead hAuth using each
  let rows (t : ↥F.roots.toFinset) := rs (e t)
  have hPrepare : prepare T (ctx T D f tp start port) old = some pre := (traverse_exact _ _).mpr hPre
  have hAuth' (i : Fin m) :
      MountedOwnerTraverse.Authentic D hs tp (W (e (e.symm i))) (rows (e.symm i)) (pre i).2 := by
    change MountedOwnerTraverse.Authentic D hs tp (W (e (e.symm i))) (rs (e (e.symm i))) (pre i).2
    exact (e.apply_symm_apply i).symm ▸ hAuth i
  have obs := MountedOwnerTraverse.run_exact D hs hq tp T.prime rows T.prime.one_lt f hf hv hF
    T.odd hsp hprod hi tp start (fun i => (pre i).1) e he (fun i => (pre i).2)
    (MountedOwnerSeal.shift n d) (fun t => hWidths (e t)) (fun t => hFinite (e t))
    (fun t => hLead (e t)) (fun i => ⟨hRows i,hAuth' i⟩)
  obtain ⟨reply,hRun,hObserved⟩ := MountedOwnerSeal.run_of_observed D hs hq tp T.prime rows
    T.prime.one_lt f hf tp start (fun i => (pre i).1) e he (fun i => (pre i).2)
    level (level+1) hAuth' obs
  have hLabels (i : Fin m) : (pre i).2.out.ready.selected = tp i := by
    rw [hCapt i]
    change (R i).out.ready.selected = tp i
    rw [(R i).selected,hOld i,PrimaryReachedOwner.scalar_base,hTp]
  refine ⟨pre,rows,reply,hPrepare,hCapt,hLabels,?_,hObserved⟩
  rw [drive,hPrepare,Option.bind_some]
  change (MountedOwnerSeal.run F T.prime.one_lt f D.zeta d level (level+1) tp
    (fun i => (pre i).1) start (fun i => (pre i).2)).map _ = _
  rw [hRun]
  rfl

section Continued

variable (tp : Fin m → Next T)
    (e : ↥F.roots.toFinset ≃ Fin m) (W : Fin m → SplitCoverDivisor F (n+1))
    (rows : ∀ t : ↥F.roots.toFinset, PostFirstNormRows D hs tp (W (e t)))
    (f : DenseMaskRow (Next T) s) (start : Fin m) (pre : Fin m → Slot (Next T) n s m)
    (level : ℕ) (w : (Fin (n+1) × Fin (n+1)) → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed (Next T) n s (pre i).2.v d F w)
    (observed : MountedOwnerSeal.Observed D hs hq tp T.prime rows T.prime.one_lt f tp start
      (fun i => (pre i).1) e (fun i => (pre i).2) level (level+1)
      (.next level w free checks cells))

include observed

/-- The selected ordinary branch exposes the same signed unit and
the rounded bank at each original owner, from its single observation. -/
theorem continued_edges :
    ∃ (W' : Fin m → V) (h : Fin m → Lˣ),
      ∀ i, W i = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
          (W' i) + coverPrincipalFinsupp D (h i) ∧
        (cells i).2.selected = (e.symm i).val ∧
        MountedOwnerSeal.RoundedBank D hs hq (MountedOwnerSeal.aggregatePacket (cells i).2) (W' i) := by
  obtain ⟨old,_,H⟩ := observed
  cases old with
  | widthSplit p g c => exact nomatch H.1
  | rank a b p g c checks => exact nomatch H.1
  | homogenizer a p g c checks => exact nomatch H.1
  | empty checks => exact nomatch H.1
  | continued widths j nc data =>
    obtain ⟨returned,he,hBanks⟩ := H
    rw [ite_eq_left (Nat.lt_succ_self level)] at he
    cases he
    have eW (i : Fin m) : W (e (e.symm i)) = W i := congrArg W (e.apply_symm_apply i)
    have each (i : Fin m) :
        ∃ (Wi : V) (hi : Lˣ), W i =
          principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) Wi +
            coverPrincipalFinsupp D hi ∧ (cells i).2.selected = (e.symm i).val ∧
          MountedOwnerSeal.RoundedBank D hs hq (MountedOwnerSeal.aggregatePacket (cells i).2) Wi := by
      obtain ⟨Wi,hi,_,_,_,hSigned,hBank,hUniform,hNo⟩ := hBanks i
      exact ⟨Wi,hi,(eW i).symm.trans hSigned,hBank.2.2.2.2.1,
        ⟨hBank.2.2.2.2.2.2.2.2.2.2,hUniform,hNo⟩⟩
    choose W' h hEdge hMark hBank using each
    exact ⟨W',h,fun i => ⟨hEdge i,hMark i,hBank i⟩⟩

/-- Compatibility projection of the same edges to the aggregate. -/
theorem continued_live
    (I₀ : V) (k : ℕ) (hLive : MountedOwnerLive.LiveAt D I₀ k (∑ i, W i)) :
    ∃ (W' : Fin m → V) (h : Fin m → Lˣ),
      (∀ i, W i = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
          (W' i) + coverPrincipalFinsupp D (h i) ∧
        (cells i).2.selected = (e.symm i).val) ∧
      MountedOwnerLive.LiveAt D I₀ (k+1) (∑ i, W' i) := by
  obtain ⟨W',h,he⟩ := continued_edges T D hs hq tp e W rows f start pre level w free checks cells observed
  exact ⟨W',h,fun i => ⟨(he i).1,(he i).2.1⟩,
    (MountedOwnerLive.live_sum_edge D I₀ k W W' h (fun i => (he i).1)).mp hLive⟩

/-- Advance each owner's seed witness on the very same selected edges
as the aggregate. The resulting existing bank invariant uses exactly
the newly sealed cells, not a second list of divisors. -/
theorem continued_individual
    (k : ℕ) (hLive : MountedOwnerLive.Live D k (∑ i, W i))
    (hEach : ∀ i, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) k (W i)) :
    MountedIndividualLive.IndividualBanks D hs hq (fun i => ⟨_,(cells i).2⟩) (k+1) := by
  obtain ⟨W',h,he⟩ := continued_edges T D hs hq tp e W rows f start pre level w free checks cells observed
  exact ⟨W',fun i => (he i).2.2,
    (MountedOwnerLive.live_sum_edge D _ k W W' h (fun i => (he i).1)).mp hLive,
    fun i => (MountedOwnerLive.live_edge D _ (W i) (W' i) k (h i) (he i).1).mp (hEach i)⟩

end Continued
end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedDrive
