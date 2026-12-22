module

public import FactorizationAlgebra.RetainedFirstMarkDenseN4Wrap
public import FactorizationAlgebra.RetainedDenseReducedN4Leading
public import FactorizationAlgebra.RetainedFirstMarkLaurentEnvelope

/-! The first ramified frame reads the literal first fractions with
denominator (X−t)F and the genuine indexed infinity weights. Its
finite and leading sides agree with one reference row, without
producing another column bank or running the bounded solve. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstFrame

variable {K : Type} [Field K] [DecidableEq K] {n s m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

/-- Build and freeze the original first-fraction rows once in grade-first
order. Both sides of the frame use this literal bank. -/
def rows (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ t : K) :
    J → J → DenseReducedGrades.Entry K Q :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    let p := DenseN4Wrap.firstFraction hn f d ζ t b i
    ({p with num := DensePivotRun.unpack (DensePivotRun.pack p.num)},firstMarkInfinityWidth d b i)
  fun i b => tab[b.val][i.val]

omit [DecidableEq K] in
theorem rows_exact (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ t : K) (i b : J) :
    rows hn f d ζ t i b = (DenseN4Wrap.firstFraction hn f d ζ t b i,firstMarkInfinityWidth d b i) := by
  let p := DenseN4Wrap.firstFraction hn f d ζ t b i
  have H : rows hn f d ζ t i b =
      ({p with num := DensePivotRun.unpack (DensePivotRun.pack p.num)},firstMarkInfinityWidth d b i) := by
    simp only [rows,Vector.getElem_ofFn,p]
  rw [H,DensePivotRun.unpack_pack]

/-- Unlike a later rounded lift, the weights of the first frame are
not constant across sheets. -/
def firstRead (f : DenseMaskRow K s) (d : ℕ) (α : J → K)
    (bank : J → J → DenseReducedGrades.Entry K Q) : Ix → J → Option K :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J => Vector.ofFn fun j : J =>
    denseNormLeadingRead f d (bank i b).1 (α j) (-((bank i b).2 : ℤ)) (firstMarkInfinityWeight b j)
  fun i j => tab[i.1.val][i.2.val][j.val]

theorem firstRead_exact (f : DenseMaskRow K s) (d : ℕ) (α : J → K)
    (bank : J → J → DenseReducedGrades.Entry K Q) (i : Ix) (j : J) :
    firstRead f d α bank i j =
      denseNormLeadingRead f d (bank i.2 i.1).1 (α j) (-((bank i.2 i.1).2 : ℤ))
        (firstMarkInfinityWeight i.1 j) := by
  simp only [firstRead,Vector.getElem_ofFn]

def prepareLeading (f : DenseMaskRow K s) (target : DenseMaskRow K v)
    (d : ℕ) (α : J → K) (bank : J → J → DenseReducedGrades.Entry K Q) :
    Option (((Ix → K) →ₗ[K] Matrix J J K)) :=
  let read := firstRead f d α bank
  if ∀ a : Ix × J, (read a.1 a.2).isSome then
    some (Fintype.linearCombination K (DenseReducedN4Leading.normalizeColumns target read))
  else none

/-- One root admission and one finite/leading mount of the original
ramified chart. The target is its literal derivative-scaled linear row. -/
def runMountedFirstFrame (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K) :
    Option (DenseReducedN4Leading.Input K Q m s) := do
  let bank := rows hn f d ζ t
  let target := firstMarkNormTargetRow f t
  let finite ← DenseReducedN4Frame.fromPackets port f target t tp 1 ζ bank 0
  (prepareLeading f target d α finite.rows).map fun leading => ⟨finite,leading⟩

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
local notation "E₁" => firstRamificationLift (q := Q) hs
local notation "val" => denseMarkedBranchValue (F := F)
local notation "ord" => coverAffinePrincipalCoeff F Q
local instance mountedFirstDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L

omit [DecidableEq K] in
theorem scalar_exact (f : DenseMaskRow K s) (hf : φ f = F) (t x : K) :
    denseMarkedHasse (firstMarkNormTargetRow f t) x 0 = F.derivative.eval t * (x-t) := by
  rw [denseMarkedHasse_exact,taylor_coeff_zero,firstMarkNormTargetRow_exact f hf]
  simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- The same certified port sees exactly the first chart's scalar in
the original order, including the fixed root one at the ramified mark. -/
theorem rootTable_exact (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (t : K) (tp : Fin m → K) :
    runRoundedBranchRootTable port (firstMarkNormTargetRow f t) t tp =
      runFirstMarkRootTable port (F.derivative.eval t) t tp := by
  unfold runRoundedBranchRootTable runFirstMarkRootTable
  congr 1
  funext j
  rw [runRoundedBranchRoot,runFirstMarkBranchRoot,scalar_exact f hf]

include hs in
theorem scalarAuth (f : DenseMaskRow K s) (hf : φ f = F) (t : K) (ht : F.IsRoot t) (tp : Fin m → K) :
    RoundedBranchScalarsAuth F (firstMarkN4Target (F := F) t) (firstMarkNormTargetRow f t) t tp 1 := by
  have h (x : K) : roundedBranchScalar (firstMarkNormTargetRow f t) t x = firstMarkBranchResidue F t x := by
    rw [roundedBranchScalar,firstMarkBranchResidue,scalar_exact f hf]
  have hw (x : K) : roundedBranchWeight t x 1 = firstMarkBranchWeight t x := rfl
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hw]
    exact (firstMarkBranchUnitPart_exact hs t ht (tp i)).1
  · rw [hw,h]
    exact (firstMarkBranchUnitPart_exact hs t ht (tp i)).2
  · rw [h]
    exact firstMarkBranchResidue_ne_zero hs t ht (tp i)

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem eval_eq_base (p : A) :
    aeval (infinityCoverX F Q) p = algebraMap A L p := by
  change p.eval₂ (infinityCoverConst F Q) (infinityCoverX F Q) = _
  rw [← coverPolynomial_eq_eval₂,IsScalarTower.algebraMap_apply A Kb L]
  rfl

omit [DecidableEq K] in
include hq in
set_option maxHeartbeats 1500000 in
/-- The finite lattice and its unique coordinates are for the literal
first column array. The same array has the checked widths and
independent sheet-wise leading vectors. -/
theorem rows_semantics (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (t : K) (ht : F.IsRoot t) (hsp : F.Splits) (hd : 1 ≤ d) :
    DenseReducedGrades.Semantics D hs (E₁ t ht) (rows hn f d D.zeta t) := by
  let bank := rows hn f d D.zeta t
  let col (b i : J) := firstMarkInfinityReducedValue D t b i
  have hval (i b : J) : val (bank i b).1 = col b i := by
    rw [show bank i b = _ from rows_exact hn f d D.zeta t i b]
    exact DenseN4Wrap.firstFraction_read D hs hq hn f hf t b i
  have hden (i b : J) : φ (bank i b).1.den ≠ 0 := by
    rw [show bank i b = _ from rows_exact hn f d D.zeta t i b]
    change φ (DenseN4Wrap.firstCentralDen f t) ≠ 0
    rw [DenseN4Wrap.firstCentralDen_exact,hf]
    exact mul_ne_zero (X_sub_C_ne_zero _) D.monic.ne_zero
  have he (b : J) (c : J → A) : Fintype.linearCombination A (col b) c =
      hermiteEval (infinityCoverX F Q) (col b) c := by
    simp only [Fintype.linearCombination_apply,Algebra.smul_def,hermiteEval,eval_eq_base]
  have hFinite (b : J) := firstMarkInfinityReduced_finite_exact D hs t ht
    (splitInfinity_primitive D) hq hsp b
  have hsingle (b i : J) :
      hermiteEval (infinityCoverX F Q) (col b) (Pi.single i (1 : A)) = col b i := by
    rw [← he,Fintype.linearCombination_apply_single,one_smul]
  have hnz (i b : J) : val (bank i b).1 ≠ 0 := by
    intro hz
    have H := (hFinite b).1 (Pi.single i 1) ((hsingle b i).trans ((hval i b).symm.trans hz))
    have Hj := congrFun H i
    simp at Hj
  have hu (b : J) : Function.Injective (Fintype.linearCombination A (col b)) := by
    intro c e h
    apply sub_eq_zero.mp
    apply (hFinite b).1
    rw [← he,map_sub,h,sub_self]
  have hw (b : J) : (fun j : J => postNormPrefix D (E₁ t ht) b.val (.inr j)) = firstMarkInfinityWeight b :=
    funext fun j => firstMarkInfinityPrefix D hs t ht b.val (Nat.le_of_lt_succ b.isLt) j
  refine ⟨hden,hnz,?_,?_,?_,?_,?_⟩
  · intro i b p
    have H := ((hFinite b).2 (col b i)).mpr ⟨Pi.single i 1,(hsingle b i).symm⟩
    rw [hval]
    exact (H.resolve_left (by rw [← hval]; exact hnz i b)) p
  · intro b z
    change _ ↔ ∃! c : J → A, z = ∑ i : J, (algebraMap A Kb (c i)) • val (bank i b).1
    simp_rw [hval]
    have H := (hFinite b).2 z
    change _ ↔ ∃! c : J → A, z = ∑ i : J, (algebraMap A Kb (c i)) • col b i
    change (z = 0 ∨ ∀ p, normFiniteRequirement D (E₁ t ht) hs b.val p ≤ ord z p) ↔
      ∃ c : J → A, z = hermiteEval (infinityCoverX F Q) (col b) c at H
    simp_rw [← he] at H
    constructor
    · intro hz
      obtain ⟨c,hc⟩ := H.mp hz
      refine ⟨c,?_,?_⟩
      · simpa only [Fintype.linearCombination_apply,Algebra.smul_def,IsScalarTower.algebraMap_apply A Kb L] using hc
      · intro e hE
        apply hu b
        rw [← hc]
        simpa only [Fintype.linearCombination_apply,Algebra.smul_def,IsScalarTower.algebraMap_apply A Kb L] using hE.symm
    · rintro ⟨c,hc,_⟩
      apply H.mpr
      refine ⟨c,?_⟩
      simpa only [Fintype.linearCombination_apply,Algebra.smul_def,IsScalarTower.algebraMap_apply A Kb L] using hc
  · intro i b
    rw [hval,hw,rows_exact hn f d D.zeta t i b]
    exact firstMarkInfinityHeight_exact D t hd b i
  · intro i b
    rw [rows_exact hn f d D.zeta t i b]
    exact Nat.le_of_succ_le_succ (firstMarkLaurentSlots_max d hd b i)
  · intro b
    change LinearIndependent K (fun i : J => normInfinityLead D
      (fun j => postNormPrefix D (E₁ t ht) b.val (.inr j)) (val (bank i b).1))
    simp_rw [hval,hw]
    exact firstMarkInfinityLeading_independent D t hd b

set_option maxHeartbeats 1500000 in
include hq in
theorem prepareLeading_exact (f : DenseMaskRow K s) (hf : φ f = F) (target : DenseMaskRow K v)
    (t : K) (ht : F.IsRoot t) (bank : J → J → DenseReducedGrades.Entry K Q)
    (H : DenseReducedGrades.Semantics D hs (E₁ t ht) bank)
    (tp : Fin m → K) (row : PostFirstNormRows D hs tp (E₁ t ht))
    (hG : row.target = algebraMap A Kb (φ target))
    (hcol : ∀ i : Ix, normCRT_reducedCols D (E₁ t ht) hs row.basis i = val (bank i.2 i.1).1)
    (hwidth : ∀ i : Ix, row.width i = (bank i.2 i.1).2) :
    prepareLeading f target d D.alpha bank = some (postFirstN4LeadingFrame D hs tp row) := by
  let c (i : Ix) (j : J) := (normInfinityScaled D (fun r => postNormPrefix D (E₁ t ht) i.1.val (.inr r))
    (normCRT_reducedCols D (E₁ t ht) hs row.basis i) (-(row.width i : ℤ)) j).coeff 0
  have hread (i : Ix) (j : J) : firstRead f d D.alpha bank i j = some (c i j) := by
    rw [firstRead_exact]
    let w (a : J) := postNormPrefix D (E₁ t ht) i.1.val (.inr a)
    have hw : w = firstMarkInfinityWeight i.1 := funext fun a =>
      firstMarkInfinityPrefix D hs t ht i.1.val (Nat.le_of_lt_succ i.1.isLt) a
    have G := denseNormLeadingRead_exact D hq f hf (bank i.2 i.1).1 (H.den i.2 i.1) (H.nonzero i.2 i.1)
      (-((bank i.2 i.1).2 : ℤ)) w (H.height i.2 i.1).le j
    rw [show firstMarkInfinityWeight i.1 j = w j from congrFun hw.symm j]
    change _ = some ((normInfinityScaled D w
      (normCRT_reducedCols D (E₁ t ht) hs row.basis i) (-(row.width i : ℤ)) j).coeff 0)
    rw [hcol,hwidth]
    exact G
  have hcheck : ∀ a : Ix × J, (firstRead f d D.alpha bank a.1 a.2).isSome := by
    intro a
    rw [hread]
    rfl
  unfold prepareLeading
  rw [ite_eq_left hcheck]
  apply congrArg some
  unfold postFirstN4LeadingFrame normGaugeFiniteLeadingFrame
  have g : denseNormLead target = row.target.num.leadingCoeff / row.target.denom.leadingCoeff := by
    rw [hG,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,Polynomial.leadingCoeff_one,div_one,denseNormLead_exact]
  let R (i : Ix) : Matrix J J K := fun j k => if ((finRotate Q).symm : J → J)^[i.1.val] j = k then
    c i j * normGaugeResidueTwist (row.target.num.leadingCoeff / row.target.denom.leadingCoeff) i.1.val j
    else 0
  have hg (i : Ix) : DenseReducedN4Leading.gauge target (firstRead f d D.alpha bank) i = R i := by
    ext j k
    simp only [DenseReducedN4Leading.gauge,R,hread,Option.getD_some,g]
  apply (Pi.basisFun K Ix).ext
  intro i
  calc
    _ = normBoundaryChange (fun _ : J => 1) (R i) := by
      rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul,DenseReducedN4Leading.normalizeColumns_exact,hg]
    _ = _ := by
      change _ = ((normBoundaryChange (fun _ : J => 1)).comp (Fintype.linearCombination K R))
        ((Pi.basisFun K Ix) i)
      rw [Pi.basisFun_apply,LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul]

include hq in
set_option maxHeartbeats 1600000 in
/-- The genuine first-edge scalar admission, finite CRT and first
sheet-dependent Laurent frame are those of one original norm row.
The old norm premise is explicit; no bounded solve is run here. -/
theorem runMountedFirstFrame_exact (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : K) (ht : F.IsRoot t) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (E₀ : V) (a : Lˣ)
    (hN0 : E₁ t ht = coverPrincipalFinsupp D a + (E₀-coverPrincipalFinsuppDeck D E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t) :
    ∃ (input : DenseReducedN4Leading.Input K Q m s) (row : PostFirstNormRows D hs tp (E₁ t ht)),
      runMountedFirstFrame port hn f D.zeta d D.alpha t tp = some input ∧
      runFirstMarkRootTable port (F.derivative.eval t) t tp = some input.finite.roots ∧
      row.target = firstMarkN4Target (F := F) t ∧
      input.finite.rows = rows hn f d D.zeta t ∧
      (∀ j, (row.source j).w = firstMarkBranchWeight t (tp j) ∧
        (row.source j).residueRoot = input.finite.roots[j.val]) ∧
      (∀ i : Ix, normCRT_reducedCols D (E₁ t ht) hs row.basis i = firstMarkInfinityReducedValue D t i.1 i.2) ∧
      (∀ i : Ix, row.width i = firstMarkInfinityWidth d i.1 i.2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hs tp row := by
  let bank := rows hn f d D.zeta t
  let target := firstMarkNormTargetRow f t
  let U := E₁ t ht
  let G := firstMarkN4Target (F := F) t
  have H := rows_semantics D hs hq hn f hf t ht hsp hd
  obtain ⟨xs,hFirst⟩ := firstMarkRootTable_N0_some D hs t ht port tp hprod E₀ a hN0 hG ho
  have hXs : runRoundedBranchRootTable port target t tp = some xs := (rootTable_exact port f hf t tp).trans hFirst
  obtain ⟨frame,row,hFrame,hRoots,hRows,_,hGT,hSrc,hCols,hFinite,_⟩ :=
    DenseReducedN4Frame.fromPackets_exact D hs hq U bank H port f hf hv target t tp 1 0
      hprod hp ho G (scalarAuth hs f hf t ht tp) ⟨E₀,a,hN0,hG⟩ xs hXs
  have hTarget : row.target = algebraMap A Kb (φ target) :=
    hGT.trans (firstMarkN4Target_dense t f hf).symm
  have hValue (i : Ix) : normCRT_reducedCols D U hs row.basis i = val (bank i.2 i.1).1 := by
    rw [← hRows]
    exact (hCols i).1
  have hWidth (i : Ix) : row.width i = (bank i.2 i.1).2 := by rw [← hRows]; exact (hCols i).2
  have hLead := prepareLeading_exact D hs hq f hf target t ht bank H tp row hTarget hValue hWidth
  let input : DenseReducedN4Leading.Input K Q m s := ⟨frame,postFirstN4LeadingFrame D hs tp row⟩
  refine ⟨input,row,?_,hFirst.trans (congrArg some hRoots.symm),hGT,hRows,?_,?_,?_,hFinite,rfl⟩
  · simp [runMountedFirstFrame,← show bank = rows hn f d D.zeta t from rfl,← show target = firstMarkNormTargetRow f t from rfl,
      hFrame,hRows,hLead,input]
  · intro j
    exact ⟨(hSrc j).1,(hSrc j).2.trans (by rw [show input.finite.roots = xs from hRoots])⟩
  · intro i
    rw [hValue,show bank i.2 i.1 = _ from rows_exact hn f d D.zeta t i.2 i.1]
    exact DenseN4Wrap.firstFraction_read D hs hq hn f hf t i.1 i.2
  · intro i
    rw [hWidth,show bank i.2 i.1 = _ from rows_exact hn f d D.zeta t i.2 i.1]

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstFrame
