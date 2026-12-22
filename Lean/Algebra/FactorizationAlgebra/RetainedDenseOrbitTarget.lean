module

public import FactorizationAlgebra.RetainedDenseOrbitRestart
public import FactorizationAlgebra.RetainedRoundedHasseTarget

/-! The monic orbit word is not the next norm target. Read the actual
padding from the previous bank, then scale that same emitted word
at the original mark. This makes no root call and promises no norm. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitTarget

variable {K : Type} [Field K] [DecidableEq K] {n s u m v w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

def markedPower (pre : DensePivotRun.State K Q u) : ℕ :=
  DenseRefreshColength.paddingFromDegree Q (DenseRefreshPivot.degreeSum pre)

/-- The marked product-maker used precisely this power from that bank. -/
theorem markedPower_exact (f : Fin s → K) (t : K) (pre : DensePivotRun.State K Q u)
    (pkt : DenseRefreshMarked.Packet K Q (DenseRefreshMarked.width u s))
    (hPkt : DenseRefreshMarked.build f t pre = some pkt) : pkt.power.val = markedPower pre := by
  obtain ⟨p,h,pow,_⟩ := DenseRefreshMarked.build_exact f t pre
  exact (congrArg (fun p => p.power.val) (Option.some.inj (hPkt.symm.trans h))).trans pow

def read (f : Fin s → K) (pre : DensePivotRun.State K Q u) (p : DenseOrbitRestart.Ready K Q w v) :
    Option (ℕ × DenseMaskRow K v) :=
  let r := markedPower pre
  (readRoundedHasseTarget f p.g p.selected r).map (r,·)

/-- One real restart and one Hasse normalization; do not call the
previous norm solve again or query a root port here. -/
def run (f : Fin s → K) (ζ : K) (d : ℕ) (t : K) (pre : DensePivotRun.State K Q u) := do
  let p ← DenseOrbitRestart.restart f ζ d t pre
  let (r,g) ← read f pre p
  pure (p,r,g)

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local instance orbitTargetDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

include hs hq in
/-- Two full principal orbit certificates determine the same monic
base word. Compare the actual affine ideals then project onto the
power-basis scalar row; no global unit classification is required. -/
theorem normalize_eq_of_orbit (E : V) (hf : ∀ q : P, 0 ≤ E (.inl q))
    (g p : A) (hg : g.Monic) (hp : p ≠ 0)
    (hgE : E = divisor (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg.ne_zero)))
    (hpE : E = divisor (Units.mk0 (coverPolynomial F Q p) (basePolynomial_map_ne_zero hp))) :
    g = normalize p := by
  let f := (β).coord 0
  have he : (β) (0 : J) = 1 := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [affineMonomialBasis_value,Fin.val_zero,pow_zero,map_one]
  have h1 : f 1 = 1 := by
    change (β).coord 0 1 = _
    rw [← he,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]
  have HE := (roundedOrbit_principalIdeal D E g hg.ne_zero hf hgE).symm.trans
    (roundedOrbit_principalIdeal D E p hp hf hpE)
  have H := congrArg (fun I : Ideal B => Submodule.map f (I.restrictScalars A)) HE
  rw [principalCoordinate_map f h1,principalCoordinate_map f h1] at H
  have hs₀ : (Ideal.span {g} : Ideal A) = Ideal.span {p} := H
  have hn := normalize_eq_normalize_iff_associated.mpr (Ideal.span_singleton_eq_span_singleton.mp hs₀)
  simpa only [hg.normalize_eq_self] using hn

/-- The witness for the adapted old unit is identified using the
literal retained coefficient selection, not another runtime solve. -/
theorem issued_adapted (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row) :
    ∃ B₀ : V, (∀ j : J, B₀ (.inr j) = 0) ∧ W-divisor o.unit = lam B₀ := by
  obtain ⟨⟨a,y⟩,hsel,_,_,_,_⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  have H := (DenseN4Refresh.run_value D hs hq tp row t input).trans
    (DenseReducedN4Leading.solveStep_on_return D hs hq W tp hp row input t hwidth hfinite hlead a y hsel)
  rw [hout,Option.map_some] at H
  obtain ⟨next,h,_,hh,_,_,_,⟨B₀,_,_,hB,hAd⟩,_,_,_⟩ :=
    runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj t row
  have hu : o.unit = h := congrArg Prod.snd (Option.some.inj (H.trans hh))
  refine ⟨B₀,hB,?_⟩
  rw [hu,hAd,sub_sub_cancel]

set_option maxHeartbeats 1500000 in
/-- Authenticate the same prepared monic word and literal marked
padding against the same issued next lift. The Hasse read succeeds
with a nonzero central coefficient, and smaller coefficients vanish. -/
theorem target_of_adapted (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (t : K) (ht : F.IsRoot t) (W : V) (h : Lˣ) (B₀ : V) (hB : ∀ j : J, B₀ (.inr j) = 0)
    (had : W-divisor h = lam B₀)
    (pre : DensePivotRun.State K Q u) (p : DenseOrbitRestart.Ready K Q w v) (hSel : p.selected = t)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre)
    (hg : (φ p.g).Monic)
    (hgDiv : postNormPrefix D (postNormLift D hq (splitInfinity_primitive D) hs t ht W h) Q =
      divisor (Units.mk0 (coverPolynomial F Q (φ p.g)) (basePolynomial_map_ne_zero hg.ne_zero))) :
    let Z := postNormOrbitMaximum D (W-divisor h)
    let r := markedPower pre
    let W' := postNormLift D hq (splitInfinity_primitive D) hs t ht W h
    r < Q ∧ r = (nextNormRoundingMultiplicity Z).toNat ∧
    φ p.g = normalize (nextNormBasePolynomial D Z * (X-C t)^r) ∧
    (∀ a < r, denseMarkedHasse p.g t a = 0) ∧ denseMarkedHasse p.g t r ≠ 0 ∧
    ∃ target, read f pre p = some (r,target) ∧
      algebraMap A (RatFunc K) (φ target) = nextNormTargetFromReached D hs hq t ht W' := by
  dsimp only
  let Z := postNormOrbitMaximum D (W-divisor h)
  let r := markedPower pre
  let W' := postNormLift D hq (splitInfinity_primitive D) hs t ht W h
  have hFinite : ∀ j : J, (W-divisor h) (.inr j) = 0 := by
    intro j
    rw [had]
    change B₀ (.inr j) - coverPrincipalFinsuppDeck D B₀ (.inr j) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change B₀ (.inr j) - B₀ (.inr _) = 0
    rw [hB,hB,sub_self]
  have hZ : ∀ j : J, Z (.inr j) = 0 := postNormOrbitMaximum_finite D _ hFinite
  have hR : r = (nextNormRoundingMultiplicity Z).toNat :=
    DenseRefreshColength.padding_from_colength Z (postNormOrbitMaximum_nonnegative D _) hZ pre hCol.1 hCol.2
  obtain ⟨b,hb,hbDiv⟩ := nextNormRoundedOrbit_rawNorm D hs hq hsp t ht W h B₀ had
  change (b : L) = coverPolynomial F Q (nextNormBasePolynomial D Z * (X-C t)^((nextNormRoundingMultiplicity Z).toNat)) at hb
  rw [← hR] at hb
  let j := nextNormBasePolynomial D Z
  let P₀ := j*(X-C t)^r
  have hP₀ : P₀ ≠ 0 := mul_ne_zero (nextNormBasePolynomial_ne_zero D Z) (pow_ne_zero _ (X_sub_C_ne_zero t))
  have hb' : b = Units.mk0 (coverPolynomial F Q P₀) (basePolynomial_map_ne_zero hP₀) := Units.ext hb
  have hCycle : postNormPrefix D (W-divisor h) Q = 0 := by
    rw [had,postNormPrefix_lambda,postNormDeck_period,sub_self]
  have hW : ∀ q : P, 0 ≤ W' (.inl q) :=
    (postNormLift_exact D hq (splitInfinity_primitive D) hs t ht W h hCycle hFinite).2.2.1
  have hNorm : φ p.g = normalize P₀ := normalize_eq_of_orbit D hs hq _
    (roundedOrbitPrefix_finite_nonnegative D W' hW Q) _ P₀ hg hP₀ hgDiv (by rwa [hb'] at hbDiv)
  let k := P₀.leadingCoeff⁻¹
  have hk : k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP₀)
  have hj : j.eval t ≠ 0 :=
    nextNormBasePolynomial_at_mark D hs Z (nextNorm_orbitMax_at_mark D hs W h B₀ had) t ht
  have hgf : φ p.g = C k*j*(X-C t)^r := by
    rw [hNorm,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hP₀]
    dsimp only [P₀,k,j]
    ring
  obtain ⟨_,hNonzero,target,hTarget,hPoly⟩ := readRoundedHasseTarget_exact f p.g F hf t k j r hgf hk hj
  refine ⟨DenseRefreshMarked.padding_lt _,hR,hNorm,(roundedHasseTarget_central p.g t k j r hgf).2,
    hNonzero,target,?_,?_⟩
  · simp [read,hSel,show markedPower pre = r from rfl,hTarget]
  · rw [hPoly,nextNormTargetFromReached_eq D hs hq t ht W h B₀ hB had]
    unfold nextNormTarget nextNormTargetOnFinite
    dsimp only [j]
    rw [← hR]

set_option maxHeartbeats 1500000 in
/-- The actual next norm target, from the monic word computed by the
literal marked restart. The result transports no fresh norm witness
and makes no assumption that a root query will succeed. -/
theorem issued_target (f : Fin s → K) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row)
    (pre : DensePivotRun.State K Q u) (cr : ℕ) (inf : ℤ)
    (bank : DensePivotRun.State K Q (DenseRefreshFinal.width (DenseRefreshMarked.width u s)
      (fun i : J => i.val*d)))
    (hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf))
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows bank i)) =
      (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars A)
    (hi : ∀ j : J, o.next (.inr j) = inf)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre) :
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    let Z := postNormOrbitMaximum D (W-divisor o.unit)
    ∃ p r target, run f D.zeta d t.val pre = some (p,r,target) ∧
      p.selected = t.val ∧ p.seed = bank ∧ p.inf = inf ∧ r = markedPower pre ∧ r < Q ∧
      r = (nextNormRoundingMultiplicity Z).toNat ∧
      φ p.g = normalize (nextNormBasePolynomial D Z * (X-C t.val)^r) ∧
      algebraMap A (RatFunc K) (φ target) = nextNormTargetFromReached D hs hq t.val ht o.next := by
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  obtain ⟨p,hPrep,hSel,hInf,hBank,hg,hgDiv,_⟩ := DenseOrbitRestart.issued_ready D hs hq f hf hsp
    tp row t input o hout pre cr inf bank hFinish hspan hi
  obtain ⟨B₀,hB,had⟩ := issued_adapted D hs hq tp hp ho hsp hprod hinj row t input o hout hwidth hfinite hlead
  obtain ⟨_,_,_,_,_,hNext⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  rw [hNext] at hgDiv
  obtain ⟨hLt,hR,hNorm,_,_,target,hT,hRead⟩ :=
    target_of_adapted D hs hq f hf hsp t.val ht W o.unit B₀ hB had pre p hSel hCol hg hgDiv
  refine ⟨p,markedPower pre,target,?_,hSel,hBank,hInf,rfl,hLt,hR,hNorm,?_⟩
  · simp [run,hPrep,hT]
  · rwa [hNext]

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitTarget
