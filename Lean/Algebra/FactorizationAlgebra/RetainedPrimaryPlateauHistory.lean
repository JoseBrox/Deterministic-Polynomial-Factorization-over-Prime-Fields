module

public import FactorizationAlgebra.RetainedPrimaryOwnerHistory
public import FactorizationAlgebra.RetainedPrimaryReachedDrive
public import FactorizationAlgebra.RetainedScalarInfinityTransfer

/-! At an equal-depth transition the literal primary-binomial
coefficient map is the identity after the dependent cast. A mapped
bank and the old sealed bank therefore determine one signed divisor,
and the very same individual history unit can be retained. No
transport to the auxiliary norm field is asserted here. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPlateauHistory
noncomputable section

/-- At fixed coefficients and radicand there is no independent chart
choice once the same deck root is fixed. -/
theorem chart_eq {K : Type} [Field K] {F : K[X]} {q d : ℕ} (htame : (q : K) ≠ 0)
    (D D' : SplitKummerInfinityData F q d) (hζ : D.zeta = D'.zeta) : D = D' := by
  have hS : D.S = D'.S := normalizedHensel_unique q htame _ _ D.constant_eq D'.constant_eq
    (D.hensel_eq.trans D'.hensel_eq.symm)
  have hA : D.alpha = D'.alpha := funext fun j => by rw [D.sheet_eq,D'.sheet_eq,hζ]
  cases D
  cases D'
  simp_all

open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryCoefficientHandoff (advance advance_same depth)
open FinishedFieldHandoff (Finished mapState)

section DepthBridge

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "A[" v "]" => PrimaryBinomialField.At (n+1) v T.omega

local instance atField (v : ℕ) : Field (PrimaryBinomialField.At (n+1) v T.omega) :=
  PrimaryBinomialField.field T.prime (fun h => (by decide : ¬ Odd 2) (h ▸ T.odd))
    (PrimaryBinomialField.exponent_pos T.prime T.primitive) T.full v

local instance atDecEq (v : ℕ) : DecidableEq (PrimaryBinomialField.At (n+1) v T.omega) :=
  Classical.decEq _

variable {v w : ℕ}
variable {P : (PrimaryBinomialField.At (n+1) v T.omega)[X]}
variable {F : (PrimaryBinomialField.At (n+1) w T.omega)[X]}
variable {d u s : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [FiniteDimensional (RatFunc (PrimaryBinomialField.At (n+1) v T.omega)) (CoverFunctionField P (n+1))]
variable [IsGalois (RatFunc (PrimaryBinomialField.At (n+1) v T.omega)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (PrimaryBinomialField.At (n+1) w T.omega)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (PrimaryBinomialField.At (n+1) w T.omega)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : PrimaryBinomialField.At (n+1) v T.omega) ≠ 0)
variable (hq : ((n+1 : ℕ) : PrimaryBinomialField.At (n+1) w T.omega) ≠ 0)

local notation "V₀" => SplitCoverDivisor P Q
local notation "V₁" => SplitCoverDivisor F Q
local notation "L₀" => CoverFunctionField P Q
local notation "L₁" => CoverFunctionField F Q
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D₀))
local notation "λ₁" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "step" le => AlgHom.toRingHom (advance Q v w T.omega le)

/-- The issued finite span and signed sheets determine the old sealed
divisor itself. The indexed witness is the literal old unit after
dependent transport, not a content-only existence theorem. -/
theorem indexed_bank (hle : v ≤ w) (he : w = v)
    (hP : P.map (step hle) = F) (hz : (step hle) D₀.zeta = D.zeta)
    (b : Finished A[v] Q u s)
    (W : V₀) (hOld : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket b) W)
    (U : V₁)
    (hEff : ∀ a : HeightOneSpectrum (CoverAffineIntegral F Q), 0 ≤ U (.inl a))
    (hSheets : ∀ i : Fin Q, U (.inr i) = b.inf)
    (hSpan : Submodule.span A[w][X] (Set.range fun i =>
      DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows (mapState (step hle) b.seed) i)) =
      (effectiveAffineIdeal (roundedOrbitExponents U)).restrictScalars A[w][X])
    (k : ℕ) (c : L₀ˣ) (hc : coverPrincipalFinsupp D₀ c = λ₀^[k+1] W - terminalInfinitySeed D₀) :
    HEq W U ∧ ∃ c' : L₁ˣ, HEq c c' ∧
      coverPrincipalFinsupp D c' = λ₁^[k+1] U - terminalInfinitySeed D := by
  subst w
  have hstep : (advance Q v v T.omega hle).toRingHom = RingHom.id A[v] := by
    rw [advance_same]
    rfl
  have hF : P = F := by simpa only [hstep,Polynomial.map_id] using hP
  clear hP
  subst F
  have hz' : D₀.zeta = D.zeta := by simpa only [hstep,RingHom.id_apply] using hz
  have hD := chart_eq hq₀ D₀ D hz'
  subst D
  rw [hstep,FinishedFieldHandoff.mapState_id] at hSpan
  have hAuth : TerminalDenseAggregate.Authentic D₀ hs₀ hq₀ (MountedOwnerSeal.aggregatePacket b) U := by
    refine ⟨?_,fun i => (hSheets i).symm⟩
    exact hSpan
  have hWU := MountedOwnerSeal.effective_bank_unique D₀ hs₀ hq₀ _ W U hOld.auth hAuth
    hOld.uniform.choose_spec.2.2.1 hEff
  subst U
  exact ⟨HEq.rfl,c,HEq.rfl,hc⟩


omit [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
  [FiniteDimensional (RatFunc (PrimaryBinomialField.At (n+1) v T.omega)) (CoverFunctionField P (n+1))]
  [IsGalois (RatFunc (PrimaryBinomialField.At (n+1) v T.omega)) (CoverFunctionField P (n+1))] in
theorem indexed_divisor_type (hle : v ≤ w) (he : w = v)
    (hP : P.map (step hle) = F) : V₀ = V₁ := by
  subst w
  have hstep : (advance Q v v T.omega hle).toRingHom = RingHom.id A[v] := by
    rw [advance_same]
    rfl
  have hf : P = F := by simpa only [hstep,Polynomial.map_id] using hP
  cases hf
  rfl

/-- This is a dependent cast of the entire existing divisor, not a
construction of finite prime support or a choice of a new dividend. -/
def indexedDividend (hle : v ≤ w) (he : w = v) (hP : P.map (step hle) = F) (W : V₀) : V₁ :=
  cast (indexed_divisor_type T hle he hP) W

omit [FiniteDimensional (RatFunc (PrimaryBinomialField.At (n+1) v T.omega)) (CoverFunctionField P (n+1))] in
/-- The four reused geometry fields of the actual retained bank. The
selecting polynomial, its value, and the orbit premise do not occur. -/
theorem indexed_geometry (hle : v ≤ w) (he : w = v)
    (hP : P.map (step hle) = F) (hz : (step hle) D₀.zeta = D.zeta)
    (b : Finished A[v] Q u s)
    (W : V₀) (hOld : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket b) W) :
    let U := indexedDividend T hle he hP W
    HEq W U ∧
    (∀ a : HeightOneSpectrum (CoverAffineIntegral F Q), 0 ≤ U (.inl a)) ∧
    splitCoverDivisorDegree U = 0 ∧
    (∀ i : Fin Q, U (.inr i) = b.inf) ∧
    Submodule.span A[w][X] (Set.range fun i =>
      DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows (mapState (step hle) b.seed) i)) =
      (effectiveAffineIdeal (roundedOrbitExponents U)).restrictScalars A[w][X] := by
  subst w
  have hstep : (advance Q v v T.omega hle).toRingHom = RingHom.id A[v] := by
    rw [advance_same]
    rfl
  have hf : P = F := by simpa only [hstep,Polynomial.map_id] using hP
  cases hf
  have hz' : D₀.zeta = D.zeta := by simpa only [hstep,RingHom.id_apply] using hz
  have hD := chart_eq hq₀ D₀ D hz'
  subst D
  dsimp only [indexedDividend]
  simp only [cast_eq,hstep,FinishedFieldHandoff.mapState_id]
  exact ⟨HEq.rfl,hOld.uniform.choose_spec.2.2.1,hOld.uniform.choose_spec.2.1,
    fun j => (hOld.auth.sheets j).symm,hOld.auth.span⟩

include hq₀ in
/-- The equal-depth cast carries both the aggregate and the individual
signed histories on the exact retained vector. No geometry, norm, or
new issue is required when the dividend is already this canonical cast. -/
theorem indexed_history {m : ℕ} (hle : v ≤ w) (he : w = v)
    (hP : P.map (step hle) = F) (hz : (step hle) D₀.zeta = D.zeta)
    (W : Fin m → V₀) (k : ℕ)
    (hSum : MountedOwnerLive.Live D₀ k (∑ j, W j))
    (hEach : ∀ j, MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) k (W j)) :
    let U := fun j => indexedDividend T hle he hP (W j)
    MountedOwnerLive.Live D k (∑ j, U j) ∧
      ∀ j, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) k (U j) := by
  subst w
  have hstep : (advance Q v v T.omega hle).toRingHom = RingHom.id A[v] := by
    rw [advance_same]
    rfl
  have hf : P = F := by simpa only [hstep,Polynomial.map_id] using hP
  cases hf
  have hz' : D₀.zeta = D.zeta := by simpa only [hstep,RingHom.id_apply] using hz
  have hD := chart_eq hq₀ D₀ D hz'
  subst D
  simpa only [indexedDividend,cast_eq] using And.intro hSum hEach

end DepthBridge

section Issued

open PrimaryReachedDrive (Issued)
variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "A" => Old T
local notation "B" => Next T
local instance oldDecEq : DecidableEq (Old T) := Classical.decEq _
local instance nextDecEq : DecidableEq (Next T) := Classical.decEq _

variable {P : (Old T)[X]} {F : (Next T)[X]} {d s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0) (hq : ((n+1 : ℕ) : Next T) ≠ 0)

local notation "V₀" => SplitCoverDivisor P Q
local notation "V₁" => SplitCoverDivisor F Q
local notation "L₀" => CoverFunctionField P Q
local notation "L₁" => CoverFunctionField F Q
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D₀))
local notation "λ₁" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

set_option maxHeartbeats 1500000 in
/-- The issued next dividend is the old bank's indexed dividend at a
literal plateau. The witness comes from that same slot, and only the
ordinal index of that slot’s signed relation is retained. No aggregate\nor history for an unrelated slot is needed. -/
theorem issued_from_history (he : depth p Q (ell+1) = depth p Q ell)
    (origin : K₀[X]) (hP : origin.map (algebraMap K₀ A) = P)
    (hF : origin.map (algebraMap K₀ B) = F)
    (hz₀ : D₀.zeta = algebraMap K₀ A T.zeta)
    (hz₁ : D.zeta = algebraMap K₀ B T.zeta)
    (old : MountedOwnerLoop.Banks A n s m) (i : Fin m) (k : ℕ)
    (W : V₀)
    (bank : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀ (MountedOwnerSeal.aggregatePacket (old i).2) W)
    (hist : MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) k W)
    (U : V₁) (tp : Fin m → B) (I : Issued T D hs hq (old i).2 U tp) :
    ∃ (c : L₀ˣ) (c' : L₁ˣ),
      HEq W U ∧ HEq c c' ∧
      coverPrincipalFinsupp D₀ c = λ₀^[k+1] W - terminalInfinitySeed D₀ ∧
      coverPrincipalFinsupp D c' = λ₁^[k+1] U - terminalInfinitySeed D := by
  obtain ⟨c,hc⟩ := hist
  have hPoly : P.map (scalar T) = F := by
    rw [← hP,← hF]
    exact PrimaryCoefficientHandoff.adjacent_base_polynomial T.prime.one_lt T.omega origin
  have hz : scalar T D₀.zeta = D.zeta := by
    rw [hz₀,hz₁,PrimaryReachedOwner.scalar_base]
  have hle : depth p Q ell ≤ depth p Q (ell+1) := by rw [he]
  obtain ⟨hWU,c',hcc',hc'⟩ := indexed_bank T D₀ D hs₀ hs hq₀ hq hle he
    hPoly hz (old i).2 W bank U I.geometry.effective I.geometry.sheets I.geometry.span k c hc
  exact ⟨c,c',hWU,hcc',hc,hc'⟩


/-- The actual next coefficient chart receives the old divisor by
identity at a plateau. No ideal or orbit is built. -/
def retainedDividend (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (W : V₀) : V₁ :=
  indexedDividend T (by rw [he]) he hP W

include hq₀ in
/-- Apply the exact cast of histories on the literal adjacent scheduled
fields. Both signed witnesses keep their existing index. -/
theorem retained_history (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (W : Fin m → V₀) (k : ℕ)
    (hSum : MountedOwnerLive.Live D₀ k (∑ j, W j))
    (hEach : ∀ j, MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) k (W j)) :
    let U := fun j => retainedDividend T he hP (W j)
    MountedOwnerLive.Live D k (∑ j, U j) ∧
      ∀ j, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) k (U j) :=
  indexed_history T D₀ D hq₀ (by rw [he]) he hP hz W k hSum hEach

omit [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))] in
/-- Only the original orbit equation and nonzero selected cofactor
remain as inputs to NextGeometry; the other fields come from the
same old bank. The orbit proof is used unchanged. -/
theorem geometry_of_retained (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    {u : ℕ} (b : Finished A Q u s)
    (W : V₀) (hOld : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket b) W)
    (j : A[X]) (hj : j.eval b.selected ≠ 0)
    (hOrbit : postNormPrefix D (retainedDividend T he hP W) Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q ((j*(X-C b.selected)^b.r).map (scalar T)))
      (basePolynomial_map_ne_zero (PrimaryReachedOwner.orbit_word_nonzero T b j hj)))) :
    PrimaryReachedOwner.NextGeometry T D hs hq b (retainedDividend T he hP W) j := by
  obtain ⟨_,hEff,hDeg,hSheets,hSpan⟩ :=
    indexed_geometry T D₀ D hs₀ hs hq₀ hq (by rw [he]) he hP hz b W hOld
  exact ⟨hEff,hDeg,hSheets,hSpan,hj,hOrbit⟩

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))] in
/-- Issue on the actual old finished bank at a plateau, with its one
unchanged advance call. Only explicit orbit/branch evidence and the
existing old row/mark checks remain. No norm or new mapped ideal is
constructed. -/
theorem issue_from_retained (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    {u : ℕ} (b : Finished A Q u s)
    (W : V₀) (hOld : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket b) W)
    (hCover : denseCertificatePolynomial b.cover = P) (hDeck : b.zeta = D₀.zeta) (hd : b.d = d)
    (hpiv : ∀ i : Fin Q, ShiftPivot (fun j : Fin Q => j.val*b.d) (DensePivotIdeal.bankColumn b.seed i) i)
    (hsp : F.Splits) (tp : Fin m → B)
    (j : A[X]) (hj : j.eval b.selected ≠ 0)
    (hOrbit : postNormPrefix D (retainedDividend T he hP W) Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q ((j*(X-C b.selected)^b.r).map (scalar T)))
      (basePolynomial_map_ne_zero (PrimaryReachedOwner.orbit_word_nonzero T b j hj))))
    (hOff : ∀ i (hr : F.IsRoot (tp i)), tp i ≠ scalar T b.selected →
      (retainedDividend T he hP W) (.inl (markedAffineCenter (q := Q) hs (tp i) hr)) = 0) :
    ∃ I : Issued T D hs hq b (retainedDividend T he hP W) tp, I.geom = j := by
  let G := geometry_of_retained T D₀ D hs₀ hs hq₀ hq he hP hz b W hOld j hj hOrbit
  obtain ⟨out,target,hRun,_,_,_,_,hSem,_,hG,hTarget⟩ :=
    FinishedFieldHandoff.advance_exact D hs hq (scalar T) T.prime.one_lt b hd
      (hCover ▸ hP) (hDeck ▸ hz) hsp hpiv (retainedDividend T he hP W)
      G.effective G.degree_zero G.sheets G.span j hj
      (PrimaryReachedOwner.orbit_word_nonzero T b j hj) hOrbit
  exact ⟨⟨j,G,out,target,hRun,hSem,hG,hTarget,hOff⟩,rfl⟩

end Issued

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPlateauHistory
