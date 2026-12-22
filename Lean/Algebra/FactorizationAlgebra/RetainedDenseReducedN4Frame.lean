module

public import FactorizationAlgebra.RetainedDenseReducedGrades
public import FactorizationAlgebra.RetainedRoundedSourceAuthentication
public import FactorizationAlgebra.RetainedDenseBranchCRTCaller

/-! Use the original admitted scalar root table to reweight the
already acquired complementary columns. The canonical corrected
basis is a certificate for the same values; it never rebuilds the
numerical finite frame. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedN4Frame

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v u z m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "E" => DenseReducedGrades.Entry K Q
local notation "φ" => denseCertificatePolynomial

structure Output (K : Type) (q marks s : ℕ) where
  roots : Vector K marks
  finite : (Fin q × Fin q) → (Fin q × Fin q) → DenseMaskRow K s
  rows : Fin q → Fin q → DenseReducedGrades.Entry K q
  stages : ℕ

/-- Freeze all original numerical Hasse slots before CRT's guard
and coefficient reads. Neither reading an admitted root nor using a
slot from the packed table triggers another Hasse scan. -/
def frozenTable (f : DenseMaskRow K s) (tp : Fin m → K) (wt : Fin m → ℤ)
    (ζ : K) (rows : J → J → E) : Fin m → Ix → J → Option K :=
  let raw := denseRootFreeBranchResidues f tp wt ζ (fun i b => (rows i b).1)
  let tab := Vector.ofFn fun j => Vector.ofFn fun b : J => Vector.ofFn fun a : J =>
    Vector.ofFn fun i : J => raw j (a,b) i
  fun j sb i => tab[j.val][sb.2.val][sb.1.val][i.val]

theorem frozenTable_exact (f : DenseMaskRow K s) (tp : Fin m → K) (wt : Fin m → ℤ)
    (ζ : K) (rows : J → J → E) :
    frozenTable f tp wt ζ rows = denseRootFreeBranchResidues f tp wt ζ (fun i b => (rows i b).1) := by
  funext j sb i
  simp only [frozenTable,Vector.getElem_ofFn]

/-- Root admission sees the actual original target, not the monic
orbit representative used in the complementary packet denominator.
A refusal stops before the numerical Hasse table is mounted. -/
def fromPackets (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (target : DenseMaskRow K z) (t : K) (tp : Fin m → K)
    (r : ℕ) (ζ : K) (rows : J → J → E) (stages : ℕ) :
    Option (Output K Q m s) :=
  (runRoundedBranchRootTable port target t tp).bind fun xs =>
    let table := frozenTable f tp (fun j => roundedBranchWeight t (tp j) r) ζ rows
    (denseBranchCRTAssemble f tp (roundedBranchReweighted xs table)).map fun M =>
      ⟨xs,M,rows,stages⟩

def run (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (g : Fin v → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (target : DenseMaskRow K z) (t : K) (tp : Fin m → K) (r : ℕ) :
    Option (Output K Q m s) := do
  let (rows,stages) ← DenseReducedGrades.build hn f g ζ d pole a maxShift
  fromPackets port f target t tp r ζ rows stages

theorem run_read (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (g : Fin v → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (target : DenseMaskRow K z) (t : K) (tp : Fin m → K) (r : ℕ)
    (rows : J → J → E) (stages : ℕ)
    (h : DenseReducedGrades.build hn f g ζ d pole a maxShift = some (rows,stages)) :
    run port hn f g ζ d pole a maxShift target t tp r =
      fromPackets port f target t tp r ζ rows stages := by
  rw [run,h]
  rfl

theorem fromPackets_root_reject (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (target : DenseMaskRow K z) (t : K) (tp : Fin m → K)
    (r : ℕ) (ζ : K) (rows : J → J → E) (stages : ℕ)
    (h : runRoundedBranchRootTable port target t tp = none) :
    fromPackets port f target t tp r ζ rows stages = none := by
  rw [fromPackets,h]
  rfl

private theorem zeroColumn_read (t : K) (w : ℤ) (ζ ρ deriv : K) (a b : J) :
    denseBranchColumnResidue (denseBranchZeroColumn K Q) t w ζ ρ deriv a b = some 0 := by
  have H (k : ℕ) : denseMarkedHasse (fun _ : Fin 0 => (0 : K)) t k = 0 :=
    denseBranchHasse_outside _ _ (Nat.zero_le k)
  have he : denseBranchFirstHasse (fun _ : Fin 1 => (1 : K)) t = some 0 := by
    apply (denseBranchFirstHasse_some _ _ _).mpr
    simp [denseMarkedHasse_exact,denseCertificatePolynomial]
  unfold denseBranchColumnResidue denseBranchZeroColumn denseBranchResidue
  simp only [he,denseBranchBelowZero,Nat.zero_min,List.range_zero,List.all_nil,
    H,mul_zero,zero_div,ite_true,ite_self]
  rfl

/-- Off-grade slots are zero; same-grade slots are obtained by
multiplying the admitted root power into the original retained slot.
This equality only specifies the single numerical reweighting. -/
theorem reweighted_exact (f : DenseMaskRow K s) (tp : Fin m → K) (wt : Fin m → ℤ)
    (ζ : K) (xs : Vector K m) (rows : J → J → E) :
    roundedBranchReweighted xs (denseRootFreeBranchResidues f tp wt ζ (fun i b => (rows i b).1)) =
      denseBranchSourceResidues f tp wt (fun j => xs[j.val]) ζ
        (denseBranchGradePack Prod.fst (fun i : Ix => (rows i.2 i.1).1)) := by
  funext j sb i
  by_cases h : i.1 = sb.2
  · rw [roundedBranchReweighted,ite_eq_left h]
    unfold denseBranchSourceResidues
    change _ = denseBranchColumnResidue
      (if i.1 = sb.2 then (rows i.2 i.1).1 else denseBranchZeroColumn K Q)
      (tp j) (wt j) ζ xs[j.val] (denseMarkedHasse f (tp j) 1) sb.1 sb.2
    rw [ite_eq_left h,h]
    exact (denseBranchColumnResidue_reweight ..).symm
  · rw [roundedBranchReweighted,ite_eq_right h]
    unfold denseBranchSourceResidues
    change _ = denseBranchColumnResidue
      (if i.1 = sb.2 then (rows i.2 i.1).1 else denseBranchZeroColumn K Q)
      (tp j) (wt j) ζ xs[j.val] (denseMarkedHasse f (tp j) 1) sb.1 sb.2
    rw [ite_eq_right h,zeroColumn_read]

/-- Every stored coefficient row interpolates its actual guarded input
at each original mark. This proof uses only the emitted dense matrix,
not a new matrix built from a reference frame. -/
theorem emitted_eval (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (hm : F.Monic) (hs : F.Separable) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (read : Fin m → Ix → Ix → Option K)
    (M : Ix → Ix → DenseMaskRow K s) (hM : denseBranchCRTAssemble f tp read = some M)
    (j : Fin m) (sb i : Ix) :
    read j sb i = some ((φ (M sb i)).eval (tp j)) := by
  let res (j : Fin m) (sb i : Ix) := (read j sb i).getD 0
  have H (j : Fin m) (sb i : Ix) : read j sb i = some (res j sb i) := by
    unfold res
    cases h : read j sb i with
    | none =>
      have he := (denseBranchCRTAssemble_none_iff f tp read).mpr ⟨j,sb,i,h⟩
      rw [hM] at he
      cases he
    | some x => rfl
  obtain ⟨M',ha,he⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod read res H
  have hs' := Option.some.inj (hM.symm.trans ha)
  subst M'
  rw [H,he]
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  exact congrArg some (normCRT_assemble_eval F tp hprod hinj (fun j => res j sb i) j).symm

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "Kbase" => RatFunc K
local notation "val" => denseMarkedBranchValue (F := F)
local instance n4FrameDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [DecidableEq K] in
/-- Unique finite coordinates in the actual packet order give a
canonical-module basis, whose fractions are exactly the actual
packet values pointwise. -/
theorem canonical_values (W : V) (rows : J → J → E)
    (H : DenseReducedGrades.Semantics D hs W rows) (b : J) :
    ∃ basis : Module.Basis J A
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D W hs b.val))),
      ∀ i, affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D W hs b.val)) i = val (rows i b).1 := by
  let col (i : J) := val (rows i b).1
  let req := normFiniteRequirement D W hs b.val
  have he (c : J → A) : hermiteEval (infinityCoverX F Q) col c =
      ∑ i : J, (algebraMap A Kbase (c i)) • col i := by
    unfold hermiteEval
    apply Finset.sum_congr rfl
    intro i _
    have He : aeval (infinityCoverX F Q) (c i) = coverPolynomial F Q (c i) := by
      change (c i).eval₂ (infinityCoverConst F Q) (infinityCoverX F Q) = _
      rw [← coverPolynomial_eq_eval₂]
    rw [He,Algebra.smul_def]
    rfl
  apply firstMark_basis_of_fraction_coordinates req col ?_ ?_
  · intro c hc
    obtain ⟨u,_,hu⟩ := (H.coord b 0).mp (Or.inl rfl)
    rw [he] at hc
    exact (hu c hc.symm).trans (hu 0 (by simp)).symm
  · intro x
    simp_rw [he]
    constructor
    · intro hx
      obtain ⟨c,hc,_⟩ := (H.coord b x).mp hx
      exact ⟨c,hc⟩
    · rintro ⟨c,hc⟩
      rw [hc]
      let S := correctedAffineIdeal req
      have Ha : ∀ i : J, ∃ a : B, a ∈ S ∧ col i = algebraMap B L a / affineClearingValue req :=
        fun i => (correctedAffineIdeal_fraction_iff req (col i)).mp (Or.inr (H.finite i b))
      classical
      choose a ha ha' using Ha
      let y : S.restrictScalars A := ∑ i : J, c i • (⟨a i,ha i⟩ : S.restrictScalars A)
      apply (correctedAffineIdeal_fraction_iff req _).mpr
      refine ⟨y.val,y.property,?_⟩
      let emb := IsScalarTower.toAlgHom A B L
      have He : emb y.val = ∑ i : J, (algebraMap A L (c i)) * emb (a i) := by
        simp only [y,Submodule.coe_sum,Submodule.coe_smul,map_sum,Algebra.smul_def]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,AlgHom.commutes]
      simp_rw [ha',Algebra.smul_def,← IsScalarTower.algebraMap_apply A Kbase L,← mul_div_assoc]
      rw [← Finset.sum_div]
      exact congrArg (fun z : L => z/affineClearingValue req) He.symm

omit [DecidableEq K] in
/-- Assemble the reference proof row for these exact outputs; the
target, source and widths remain those of the reached execution.
The original norm promise is not inferred from admission. -/
theorem row_exact (W : V) (rows : J → J → E) (H : DenseReducedGrades.Semantics D hs W rows)
    (tp : Fin m → K) (G : Kbase) (src : ∀ j, MarkedBranchSource F Q G (tp j))
    (promise : ∃ (E₀ : V) (a : Lˣ),
      W = coverPrincipalFinsupp D a + (E₀-coverPrincipalFinsuppDeck D E₀) ∧ Algebra.norm Kbase (a : L) = G) :
    ∃ row : PostFirstNormRows D hs tp W,
      row.target = G ∧
      (∀ j, (row.source j).w = (src j).w ∧ (row.source j).residueRoot = (src j).residueRoot) ∧
      (∀ i : Ix, normCRT_reducedCols D W hs row.basis i = val (rows i.2 i.1).1) ∧
      ∀ i : Ix, row.width i = (rows i.2 i.1).2 := by
  choose basis hv using canonical_values D hs W rows H
  let row : PostFirstNormRows D hs tp W := {
    target := G
    source := src
    basis := basis
    width := fun i => (rows i.2 i.1).2
    reduced := by
      intro b
      change LinearIndependent K (fun i => normInfinityLead D
        (fun j => postNormPrefix D W b.val (.inr j))
        (affineIdealFractionBasis (basis b) (affineNegativeDenominator (normFiniteRequirement D W hs b.val)) i))
      simp_rw [hv]
      exact H.lead b
    exactWidth := by
      rintro ⟨b,i⟩
      rw [normCRT_reducedCols,hv]
      exact H.height i b
    normPromise := promise
  }
  exact ⟨row,rfl,fun _ => ⟨rfl,rfl⟩,fun i => hv i.1 i.2,fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
include hq in
theorem fromPackets_exact (W : V) (rows : J → J → E) (H : DenseReducedGrades.Semantics D hs W rows)
    (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (target : DenseMaskRow K z) (t : K) (tp : Fin m → K) (r stages : ℕ)
    (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime) (ho : Odd Q)
    (G : Kbase) (auth : RoundedBranchScalarsAuth F G target t tp r)
    (promise : ∃ (E₀ : V) (a : Lˣ),
      W = coverPrincipalFinsupp D a + (E₀-coverPrincipalFinsuppDeck D E₀) ∧ Algebra.norm Kbase (a : L) = G)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs) :
    ∃ (out : Output K Q m s) (row : PostFirstNormRows D hs tp W),
      fromPackets port f target t tp r D.zeta rows stages = some out ∧
      out.roots = xs ∧ out.rows = rows ∧ out.stages = stages ∧ row.target = G ∧
      (∀ j, (row.source j).w = roundedBranchWeight t (tp j) r ∧ (row.source j).residueRoot = xs[j.val]) ∧
      (∀ i : Ix, normCRT_reducedCols D W hs row.basis i = val (out.rows i.2 i.1).1 ∧
        row.width i = (out.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (out.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i) ∧
      (∀ j sb i, roundedBranchReweighted xs
        (frozenTable f tp (fun j => roundedBranchWeight t (tp j) r) D.zeta rows) j sb i =
          some ((φ (out.finite sb i)).eval (tp j))) := by
  let src := roundedSourceOfReturnedTable G target t tp r (cubicBranch_originalRoot tp hprod) port auth xs hx
  obtain ⟨row,hG,hsrc,hvals,hwidth⟩ := row_exact D hs W rows H tp G src promise
  let p (i : Ix) := (rows i.2 i.1).1
  obtain ⟨a,ha,ha'⟩ :=
    denseBranchSourceCRT_postFirst D hs tp hp row ho hq f hf hv hprod p hvals (fun i => H.den i.2 i.1)
  have hw : (fun j => (row.source j).w) = fun j => roundedBranchWeight t (tp j) r :=
    funext fun j => (hsrc j).1
  have hr : (fun j => (row.source j).residueRoot) = fun j => xs[j.val] :=
    funext fun j => (hsrc j).2
  have ha'' := ha
  unfold denseBranchSourceCRT at ha''
  rw [hw,hr,← reweighted_exact f tp _ D.zeta xs rows] at ha''
  have hFrozen : denseBranchCRTAssemble f tp (roundedBranchReweighted xs
      (frozenTable f tp (fun j => roundedBranchWeight t (tp j) r) D.zeta rows)) = some a := by
    rw [frozenTable_exact]
    exact ha''
  refine ⟨⟨xs,a,rows,stages⟩,row,?_,rfl,rfl,rfl,hG,fun j => hsrc j,fun i => ⟨hvals i,hwidth i⟩,ha',?_⟩
  · rw [fromPackets,hx,Option.bind_some]
    dsimp only
    rw [hFrozen]
    rfl
  · exact emitted_eval f hf hv D.monic hs tp hprod _ _ hFrozen

end
end PrimeFieldFactorization.RiemannRoch.DenseReducedN4Frame
