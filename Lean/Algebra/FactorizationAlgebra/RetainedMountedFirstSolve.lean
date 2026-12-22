module

public import FactorizationAlgebra.RetainedMountedFirstFrame
public import FactorizationAlgebra.RetainedDenseAllGradesRefresh
public import FactorizationAlgebra.RetainedFirstNormPromise

/-! One original first ramified selection, using the literal dense
finite and leading frames. The affine wrap consumes its retained
packed word, not a separately supplied multiplier or another solve. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstSolve

variable {K : Type} [Field K] [DecidableEq K] {n s m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

def width (input : DenseReducedN4Leading.Input K Q m s) (i : Ix) : ℕ :=
  (input.finite.rows i.2 i.1).2

def column (input : DenseReducedN4Leading.Input K Q m s) (i : Ix) : DenseMarkedBranchColumn K Q :=
  (input.finite.rows i.2 i.1).1

noncomputable def cFrame (input : DenseReducedN4Leading.Input K Q m s) (sb i : Ix) : K[X] :=
  φ (input.finite.finite sb i)

abbrev Selected (F : K[X]) (input : DenseReducedN4Leading.Input K Q m s) :=
  DenseN4Wrap.Word (N2KernelIndex Q) (width input) F

noncomputable def fromFrame (F : K[X]) (f : DenseMaskRow K s) (ζ t : K)
    (input : DenseReducedN4Leading.Input K Q m s) :
    Option (Selected F input × DenseN4Wrap.Fraction K Q) :=
  DenseN4Wrap.run (F := F) (width input) (cFrame input) (n2KernelCols ζ) input.leading
    f ζ (firstMarkNormTargetRow f t) Prod.fst (column input)

/-- Run the actual mounted first frame and select once. Retain the
input field, packed multiplier word and pair of affine words. -/
noncomputable def run (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K) :
    Option ((input : DenseReducedN4Leading.Input K Q m s) ×
      Selected F input × DenseN4Wrap.Fraction K Q) := do
  let input ← MountedFirstFrame.runMountedFirstFrame port hn f ζ d α t tp
  (fromFrame F f ζ t input).map fun out => ⟨input,out⟩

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
local notation "read" => DenseN4Wrap.read (F := F)
local notation "val" => denseMarkedBranchValue (F := F)

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem source_fields {G H : Kb} (e : G = H) {t : K}
    (a : MarkedBranchSource F Q G t) (b : MarkedBranchSource F Q H t)
    (hw : a.w = b.w) (hr : a.residueRoot = b.residueRoot) :
    (e ▸ a) = b := by
  cases e
  cases a
  cases b
  cases hw
  cases hr
  rfl

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem source_frame_eq {G H : Kb} (e : G = H) (tp : Fin m → K)
    (a : ∀ j, MarkedBranchSource F Q G (tp j)) (b : ∀ j, MarkedBranchSource F Q H (tp j))
    (hw : ∀ j, (a j).w = (b j).w) (hr : ∀ j, (a j).residueRoot = (b j).residueRoot)
    (hp : (n+1).Prime) (pack : Ix → J → L) :
    branchSourceCRTFrame tp a hp hs D.zeta D.zeta_pow_eq_one pack =
      branchSourceCRTFrame tp b hp hs D.zeta D.zeta_pow_eq_one pack := by
  cases e
  have H : a = b := funext fun j => source_fields rfl (a j) (b j) (hw j) (hr j)
  rw [H]

set_option maxHeartbeats 1800000 in
include hq in
/-- The issued dense selection is the original first ramified selection
itself. The literal affine wrap denotes that exact old nonzero unit;
its denominator is nonzero and the literal cross-product is verified. -/
theorem run_exact (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : K) (ht : F.IsRoot t) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := Q) hs t ht = divisor a + (E₀-deck E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t) :
    ∃ (old : FirstMarkRootedN4Result K L n m) (input : DenseReducedN4Leading.Input K Q m s)
      (x : Selected F input) (p : DenseN4Wrap.Fraction K Q),
      runFirstMarkRootedN4 D hs t ht port tp hprod hp = some old ∧
      run F port hn f D.zeta d D.alpha t tp = some ⟨input,x,p⟩ ∧
      input.finite.roots = old.roots ∧ input.finite.rows = MountedFirstFrame.rows hn f d D.zeta t ∧
      boundedNormT (width input) F x = old.u ∧ boundedNormY (width input) F x = old.y ∧
      read p.den ≠ 0 ∧ read p.num = (old.unit : L)*read p.den ∧
      Algebra.norm Kb (old.unit : L) = firstMarkN4Target (F := F) t := by
  obtain ⟨input,row,hMounted,hRoots,hTarget,hRows,hSrc,hCol,hW,hC,hL⟩ :=
    MountedFirstFrame.runMountedFirstFrame_exact D hs hq port hn f hf hv t ht tp hprod hp ho hsp hd E₀ a hN0 hG
  obtain ⟨old,hOldRoots,_,hOld,hSelected,hPower,hNorm,_,_,_,_,_⟩ :=
    runFirstMarkRootedN4_exact D hs t ht port tp hprod hp hd E₀ a hN0 hG ho hq hsp
  let U := firstRamificationLift (q := Q) hs t ht
  let G := firstMarkN4Target (F := F) t
  let source := firstMarkSourceOfReturnedTable hs t ht port tp hprod old.roots hOldRoots
  let cols (i : Ix) := firstMarkInfinityReducedValue D t i.1 i.2
  let δ (i : Ix) := firstMarkInfinityWidth d i.1 i.2
  let Δ : A := (X-C t)*F
  have hΔ : Δ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) D.monic.ne_zero
  have hRootsEq : input.finite.roots = old.roots := Option.some.inj (hRoots.symm.trans hOldRoots)
  have hc : normCRT_reducedCols D U hs row.basis = cols := funext hCol
  have hw : width input = δ := by
    funext i
    unfold width
    rw [hRows,MountedFirstFrame.rows_exact]
  have hw' : row.width = δ := funext hW
  have hVal (i : Ix) : val (column input i) = cols i := by
    unfold column
    rw [hRows,MountedFirstFrame.rows_exact]
    exact DenseN4Wrap.firstFraction_read D hs hq hn f hf t i.1 i.2
  have hDen (i : Ix) : φ (column input i).den = Δ := by
    unfold column
    rw [hRows,MountedFirstFrame.rows_exact]
    change φ (DenseN4Wrap.firstCentralDen f t) = Δ
    rw [DenseN4Wrap.firstCentralDen_exact,hf]
  have hCf : cFrame input = branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one
      (normCommonPackedCols Prod.fst cols) := by
    have H : cFrame input = postFirstN4FiniteFrame D hs tp hp row := funext fun sb => funext (hC sb)
    rw [H,postFirstN4FiniteFrame,postFirstN4Pack,hc]
    apply source_frame_eq D hs hTarget tp row.source source
    · exact fun j => (hSrc j).1
    · intro j
      exact (hSrc j).2.trans (by rw [hRootsEq]; rfl)
  have hLf : input.leading = (normBoundaryChange (fun _ : J => 1)).comp
      (normGaugeFiniteLeadingFrame D U G Prod.fst cols δ) := by
    rw [hL,postFirstN4LeadingFrame,hTarget,hc,hw']
  have hGd : algebraMap A Kb (φ (firstMarkNormTargetRow f t)) = G := firstMarkN4Target_dense t f hf
  have hj : solveBoundedNormN4Power D (width input) (cFrame input) (n2KernelCols D.zeta) input.leading
      (algebraMap A Kb (φ (firstMarkNormTargetRow f t)))
      (normCommonPackedCols Prod.fst (fun i => val (column input i))) = some old.unit := by
    rw [hw,hCf,hLf,hGd,funext hVal]
    exact hPower
  obtain ⟨x,p,hx,hWrap,hP,hCprod⟩ := DenseN4Wrap.run_exact D hs hq (width input) (cFrame input)
    (n2KernelCols D.zeta) input.leading f hf (firstMarkNormTargetRow f t) Prod.fst (column input) Δ hΔ hDen old.unit hj
  have hSel := DenseN4Wrap.selectedWord_projection (F := F) (width input) (cFrame input) (n2KernelCols D.zeta) input.leading
  have hExact : solveBoundedNormRelation (width input) F (cFrame input) (n2KernelCols D.zeta)
      (normLeadingEntries input.leading) normLeadingTarget = some (old.u,old.y) := by
    rw [hw,hCf,hLf]
    exact hSelected
  rw [hx,Option.map_some,hExact] at hSel
  obtain ⟨hU,hY⟩ := Prod.mk.inj (Option.some.inj hSel)
  exact ⟨old,input,x,p,hOld,by simp [run,hMounted,fromFrame,hWrap],hRootsEq,hRows,hU,hY,hP,hCprod,hNorm⟩

end

/-- Only the later finite congruence expects qFg. Multiply numerator
and denominator by q together, after the first selection and wrap. -/
def refreshColumn (p : DenseMarkedBranchColumn K Q) : DenseMarkedBranchColumn K Q :=
  let qword : Fin 1 → K := fun _ => ((Q : ℕ) : K)
  let a := DenseN4Wrap.scale qword ⟨p.nWidth,p.num⟩
  ⟨a.width,p.dWidth,DensePivotRun.unpack (DensePivotRun.pack a.rows),
    denseMaskFreeze fun j => ((Q : ℕ) : K)*p.den j⟩

def refreshRows (input : DenseReducedN4Leading.Input K Q m s) : J → J → DenseReducedGrades.Entry K Q :=
  let rows := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    (refreshColumn (input.finite.rows i b).1,(input.finite.rows i b).2)
  fun i b => rows[b.val][i.val]

omit [DecidableEq K] in
theorem refreshRows_exact (input : DenseReducedN4Leading.Input K Q m s) (i b : J) :
    refreshRows input i b = (refreshColumn (input.finite.rows i b).1,(input.finite.rows i b).2) := by
  simp only [refreshRows,Vector.getElem_ofFn]

def runPre (hn : 1 < Q) (f : DenseMaskRow K s) (ζ t : K)
    (input : DenseReducedN4Leading.Input K Q m s) (p : DenseN4Wrap.Fraction K Q) (shift : J → ℕ) :
    Option ((k : DenseRefreshKernel.Output K n (DenseN4Central.refreshWidth n s 2 p.den.width)) ×
      DensePivotRun.State K Q (DenseRefreshPivot.width k shift) × ℕ) :=
  (DenseN4Central.runRefresh hn f (DenseN4Wrap.firstLinear t) ζ p (refreshRows input)).bind fun k =>
    match DenseRefreshPivot.run k shift with
    | .done bank spare => some ⟨k,bank,spare⟩
    | _ => none

/-- One first selection, then one native finite refresh on its own
issued affine words; no captured uniform-grade run is started. -/
noncomputable def runWithPre (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K)
    (shift : J → ℕ) :=
  (run F port hn f ζ d α t tp).bind fun head =>
    (runPre hn f ζ t head.1 head.2.2 shift).map fun tail => Sigma.mk head tail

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
local notation "read" => DenseN4Wrap.read (F := F)
local notation "val" => denseMarkedBranchValue (F := F)
local notation "dec" => DenseRefreshMod.read D hs hq
local instance firstSolveDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem refreshColumn_den (p : DenseMarkedBranchColumn K Q) :
    φ (refreshColumn p).den = C ((Q : ℕ) : K)*φ p.den :=
  roundedHasseTarget_scale_exact p.den (Q : ℕ)

include hq in
omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem refreshColumn_value (p : DenseMarkedBranchColumn K Q) :
    val (refreshColumn p) = val p := by
  let qword : Fin 1 → K := fun _ => ((Q : ℕ) : K)
  have he : φ qword = C ((Q : ℕ) : K) := by simp [qword,denseCertificatePolynomial]
  let a := DenseN4Wrap.scale qword ⟨p.nWidth,p.num⟩
  have Hnum : (fun j => φ ((refreshColumn p).num j)) = fun j => φ (a.rows j) := by
    funext j
    change φ (DensePivotRun.unpack (DensePivotRun.pack a.rows) j) = _
    rw [DensePivotRun.unpack_pack]
  rw [show val (refreshColumn p) =
      read a / coverPolynomial F Q (φ (refreshColumn p).den) by
        unfold denseMarkedBranchValue DenseN4Wrap.read
        rw [Hnum]]
  rw [DenseN4Wrap.scale_read,he,refreshColumn_den]
  change coverPolynomial F Q (C ((Q : ℕ) : K))*read ⟨p.nWidth,p.num⟩ /
    coverPolynomial F Q (C ((Q : ℕ) : K)*φ p.den) = _
  rw [show coverPolynomial F Q (C ((Q : ℕ) : K)*φ p.den) =
    coverPolynomial F Q (C ((Q : ℕ) : K))*coverPolynomial F Q (φ p.den) by simp only [coverPolynomial,map_mul],
    mul_div_mul_left _ _ (basePolynomial_map_ne_zero (C_ne_zero.mpr hq))]
  rfl

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
set_option maxHeartbeats 600000 in
private theorem first_affine_coeff (i : F.roots.toFinset) (p : HeightOneSpectrum B) :
    firstMarkReferenceDividend D hs i (.inl p) =
      (Finsupp.single (markedAffineCenter hs i.val (firstMarkReferenceRoot D i)) (1 : ℤ)) p := by
  let p₀ : HeightOneSpectrum B := markedAffineCenter (q := Q) hs i.val (firstMarkReferenceRoot D i)
  change (Finsupp.single (.inl p₀) 1 - Finsupp.single (.inr 0) 1 : V) (.inl p) =
    (Finsupp.single p₀ 1 : HeightOneSpectrum B →₀ ℤ) p
  have H : (Sum.inl p : CoverPrincipalPlace F Q) ≠ Sum.inr 0 := by intro h; cases h
  rw [sub_apply,Finsupp.single_eq_of_ne H,sub_zero]
  by_cases hp : p = p₀
  · rw [hp,Finsupp.single_eq_same,Finsupp.single_eq_same]
  · have H' : (Sum.inl p : CoverPrincipalPlace F Q) ≠ Sum.inl p₀ := fun h => hp (Sum.inl.inj h)
    rw [Finsupp.single_eq_of_ne H',Finsupp.single_eq_of_ne hp]

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- At the first edge the implicit effective affine ideal in the
generic refresh theorem is exactly the original marked prime. -/
theorem first_affineIdeal (i : F.roots.toFinset) :
    effectiveAffineIdeal (roundedOrbitExponents (firstMarkReferenceDividend D hs i)) =
      (markedAffineCenter hs i.val (firstMarkReferenceRoot D i)).asIdeal := by
  classical
  have H : roundedOrbitExponents (firstMarkReferenceDividend D hs i) =
      Finsupp.single (markedAffineCenter hs i.val (firstMarkReferenceRoot D i)) 1 := by
    ext p
    change (firstMarkReferenceDividend D hs i (.inl p)).toNat = _
    rw [first_affine_coeff D hs i p]
    by_cases h : p = markedAffineCenter hs i.val (firstMarkReferenceRoot D i)
    · rw [h,Finsupp.single_eq_same,Finsupp.single_eq_same]; rfl
    · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h]; rfl
  rw [H,effectiveAffineIdeal_single_exponent,pow_one]

set_option maxHeartbeats 1500000 in
/-- The first finite refresh uses the original linear orbit generator.
It needs no uniformity assumption on the initial infinity divisor. -/
theorem runPre_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (i : F.roots.toFinset) (hsp : F.Splits) (hd : 1 ≤ d)
    (input : DenseReducedN4Leading.Input K Q m s)
    (hRows : input.finite.rows = MountedFirstFrame.rows hn f d D.zeta i.val)
    (p : DenseN4Wrap.Fraction K Q) (h : Lˣ) (hb : read p.den ≠ 0)
    (he : read p.num = (h : L)*read p.den) (shift : J → ℕ) :
    let U := firstMarkReferenceDividend D hs i
    let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor h)))
    ∃ k bank spare, runPre hn f D.zeta i.val input p shift = some ⟨k,bank,spare⟩ ∧
      DenseRefreshPivot.run k shift = .done bank spare ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) = E.restrictScalars A ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (DenseRefreshPivot.rows bank j) := by
  let t := i.val
  let ht := firstMarkReferenceRoot D i
  let U := firstMarkReferenceDividend D hs i
  let I := effectiveAffineIdeal (roundedOrbitExponents U)
  let g := DenseN4Wrap.firstLinear t
  have hg : φ g ≠ 0 := by rw [DenseN4Wrap.firstLinear_exact]; exact X_sub_C_ne_zero _
  have hb₀ : ∀ p : HeightOneSpectrum B, 0 ≤ U (.inl p) := by
    classical
    intro p
    change 0 ≤ firstMarkReferenceDividend D hs i (.inl p)
    rw [first_affine_coeff D hs,Finsupp.single_apply]
    split <;> decide
  have hgDiv : postNormPrefix D U Q =
      divisor (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)) := by
    have H : Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg) =
        Units.mk0 (coverPolynomial F Q (X-C t)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t)) :=
      Units.ext (congrArg (coverPolynomial F Q) (DenseN4Wrap.firstLinear_exact t))
    rw [H]
    exact (firstNorm_dividendOrbit D hs hq i).trans (postNormMark_linear_divisor D hq
      (splitInfinity_primitive D) hs t ht).symm
  have den (i' b : J) : φ (refreshRows input i' b).1.den = C ((Q : ℕ) : K)*(F*φ g) := by
    rw [refreshRows_exact,refreshColumn_den,hRows,MountedFirstFrame.rows_exact]
    change C ((Q : ℕ) : K)*φ (DenseN4Wrap.firstCentralDen f t) = _
    rw [DenseN4Wrap.firstCentralDen_exact,DenseN4Wrap.firstLinear_exact,hf,mul_comm (X-C t)]
  have eq (i' b : J) : val (refreshRows input i' b).1 = val (MountedFirstFrame.rows hn f d D.zeta t i' b).1 := by
    rw [refreshRows_exact,refreshColumn_value (F := F) hq,hRows]
  have wd (i' b : J) : (refreshRows input i' b).2 = (MountedFirstFrame.rows hn f d D.zeta t i' b).2 := by
    rw [refreshRows_exact,hRows]
  have H := MountedFirstFrame.rows_semantics D hs hq hn f hf t ht hsp hd
  have HS : DenseReducedGrades.Semantics D hs U (refreshRows input) := by
    refine ⟨fun i' b => ?_,fun i' b => ?_,fun i' b q => ?_,fun b z => ?_,
      fun i' b => ?_,fun i' b => ?_,fun b => ?_⟩
    · rw [den]
      exact mul_ne_zero (C_ne_zero.mpr hq) (mul_ne_zero D.monic.ne_zero hg)
    · rw [eq]; exact H.nonzero i' b
    · rw [eq]; exact H.finite i' b q
    · simp_rw [eq]; exact H.coord b z
    · rw [eq,wd]; exact H.height i' b
    · rw [wd]; exact H.width_le i' b
    · simp_rw [eq]; exact H.lead b
  obtain ⟨k,hk,hKSpan⟩ := DenseN4Central.runRefresh_exact_of_den D hs hq hn f hf g hg i
    I U rfl hb₀ hsp hgDiv (refreshRows input) den HS p h hb he
  obtain ⟨bank,cr,hr,_,_,hp,hSpan,c,hc⟩ := DenseRefreshPivot.ordered_exact D hs hq k shift _
    (effectiveAffineIdeal_ne_bot _) hKSpan
  exact ⟨k,bank,cr,by rw [runPre,hk,Option.bind_some,hr],hr,hp,hSpan,c,hc⟩

set_option maxHeartbeats 1700000 in
/-- The actual first selected word can now cross straight to an
ordered finite pre-padding bank. No first infinity uniformity is
assumed or asserted. -/
theorem runWithPre_exact (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (i : F.roots.toFinset) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (E₀ : V) (a : Lˣ)
    (hN0 : firstMarkReferenceDividend D hs i = divisor a + (E₀-deck E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) i.val) (shift : J → ℕ) :
    let U := firstMarkReferenceDividend D hs i
    ∃ old input x p k bank spare,
      runFirstMarkRootedN4 D hs i.val (firstMarkReferenceRoot D i) port tp hprod hp = some old ∧
      runWithPre F port hn f D.zeta d D.alpha i.val tp shift = some ⟨⟨input,x,p⟩,k,bank,spare⟩ ∧
      input.finite.roots = old.roots ∧
      boundedNormT (width input) F x = old.u ∧ boundedNormY (width input) F x = old.y ∧
      read p.den ≠ 0 ∧ read p.num = (old.unit : L)*read p.den ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor old.unit)))
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) = E.restrictScalars A ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (DenseRefreshPivot.rows bank j) := by
  obtain ⟨old,input,x,p,hOld,hRun,hRoots,hRows,hU,hY,hDen,hCross,_⟩ :=
    run_exact D hs hq port hn f hf hv i.val (firstMarkReferenceRoot D i) tp hprod hp ho hsp hd E₀ a hN0 hG
  obtain ⟨k,bank,spare,hPre,_,hpiv,hSpan,c,hc⟩ :=
    runPre_exact D hs hq hn f hf i hsp hd input hRows p old.unit hDen hCross shift
  exact ⟨old,input,x,p,k,bank,spare,hOld,by simp [runWithPre,hRun,hPre],hRoots,hU,hY,hDen,hCross,hpiv,hSpan,c,hc⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstSolve
