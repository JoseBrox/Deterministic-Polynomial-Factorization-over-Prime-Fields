module

public import FactorizationAlgebra.RetainedFirstMarkSource

/-! Ordered first-mark root acquisition feeds the actual first bounded
N4 vector. The root table is executable; the polynomial/Laurent CRT
interpretation below remains the existing noncomputable Lean model. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

/-- Process the complete indexed mark table in its original order.
The first rejected root aborts before any finite CRT frame is read. -/
def runFirstMarkRootTable {K : Type} [Field K] [DecidableEq K] {q m : ℕ}
    (port : RetainedScalarRootPort K q) (derivativeAtMark t : K) (tp : Fin m → K) :
    Option (Vector K m) :=
  Vector.ofFnM (fun j => runFirstMarkBranchRoot port derivativeAtMark t (tp j))

private theorem firstMark_ofFnM_some_iff {α : Type} {m : ℕ} (f : Fin m → Option α)
    (xs : Vector α m) : Vector.ofFnM f = some xs ↔ ∀ i : Fin m, f i = some xs[i.val] := by
  constructor
  · induction m with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      rw [Vector.ofFnM_succ]
      intro h i
      obtain ⟨ys,hy,hz⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y,hy',e⟩ := Option.bind_eq_some_iff.mp hz
      have ex : ys.push y = xs := Option.some.inj e
      subst xs
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.val_last,Vector.getElem_push_eq] using hy'
      · simpa only [Fin.val_castSucc,Vector.getElem_push_lt j.isLt] using
          ih (fun j => f j.castSucc) ys hy j
  · intro h
    have H : f = fun j => (pure xs[j.val] : Option α) := funext h
    calc
      Vector.ofFnM f = Vector.ofFnM (fun j => (pure xs[j.val] : Option α)) :=
        congrArg (fun g : Fin m → Option α => Vector.ofFnM g) H
      _ = some (Vector.ofFn (fun j : Fin m => xs[j.val])) := Vector.ofFnM_pure
      _ = some xs := congrArg some Vector.ofFn_getElem

theorem firstMarkRootTable_exact {K : Type} [Field K] [DecidableEq K] {q m : ℕ}
    (port : RetainedScalarRootPort K q) (g t : K) (tp : Fin m → K) (xs : Vector K m) :
    runFirstMarkRootTable port g t tp = some xs ↔
      ∀ j : Fin m, runFirstMarkBranchRoot port g t (tp j) = some xs[j.val] :=
  firstMark_ofFnM_some_iff _ _

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d m : ℕ}
local notation "A" => K[X]
local notation "Q" => (n+1)
local notation "J" => Fin (n+1)
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)

omit [DecidableEq K] in
theorem firstMark_root_in_product (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (i : Fin m) : F.IsRoot (tp i) := by
  change F.eval (tp i) = 0
  rw [hprod,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Authenticate the returned entries, without the N0 witness. The
witness is only for existence/success of the table, not a read callback. -/
def firstMarkSourceOfReturnedTable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (xs : Vector K m)
    (hx : runFirstMarkRootTable port (F.derivative.eval t) t tp = some xs) (i : Fin m) :
    MarkedBranchSource F Q (firstMarkN4Target (F := F) t) (tp i) := by
  have hr := (firstMarkRootTable_exact port (F.derivative.eval t) t tp xs).mp hx i
  have hpow : xs[i.val]^Q = firstMarkBranchResidue F t (tp i) := by
    by_cases h : tp i = t
    · have h1 : (1 : K) = xs[i.val] := Option.some.inj (by
        simpa only [runFirstMarkBranchRoot,ite_eq_left h] using hr)
      rw [← h1,firstMarkBranchResidue,ite_eq_left h,one_pow]
    · rw [firstMarkBranchResidue,ite_eq_right h]
      exact port.sound _ _ (by simpa only [runFirstMarkBranchRoot,ite_eq_right h] using hr)
  have hn : xs[i.val] ≠ 0 := by
    intro hz
    rw [hz,zero_pow (Nat.succ_ne_zero n)] at hpow
    exact firstMarkBranchResidue_ne_zero hs t ht _ hpow.symm
  obtain ⟨hden,hres⟩ := firstMarkBranchUnitPart_exact hs t ht (tp i)
  exact ⟨firstMark_root_in_product tp hprod i,firstMarkBranchWeight t (tp i),
    hden,xs[i.val],hn,hpow.trans hres.symm⟩

/-- The selected source root is exactly the corresponding issued table
entry, not an existentially chosen root for the CRT step. -/
theorem firstMarkSourceOfReturnedTable_root (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (xs : Vector K m)
    (hx : runFirstMarkRootTable port (F.derivative.eval t) t tp = some xs) (i : Fin m) :
    (firstMarkSourceOfReturnedTable hs t ht port tp hprod xs hx i).residueRoot = xs[i.val] := rfl

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

/-- Under the same original N0, all per-mark attempts in the actual
ordered root table succeed. The **actual** table is then passed to N4. -/
theorem firstMarkRootTable_N0_some (D : SplitKummerInfinityData F (n+1) d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := (n+1)) hs t ht =
      coverPrincipalFinsupp D a + (E₀ - coverPrincipalFinsuppDeck D E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t)
    (ho : Odd Q) :
    ∃ xs : Vector K m, runFirstMarkRootTable port (F.derivative.eval t) t tp = some xs := by
  classical
  have H (i : Fin m) : ∃ r, runFirstMarkBranchRoot port (F.derivative.eval t) t (tp i) = some r := by
    obtain ⟨src,_,hr⟩ := firstMarkBranchSource_from_N0 D hs t ht port E₀ a hN0 hG ho
      (tp i) (firstMark_root_in_product tp hprod i)
    exact ⟨src.residueRoot,hr⟩
  choose r hr using H
  refine ⟨Vector.ofFn r,(firstMarkRootTable_exact _ _ _ _ _).mpr ?_⟩
  intro i
  simpa only [Vector.getElem_ofFn] using hr i

/-- Data from the composed run: the issued ordered root table, the
actual single bounded solution, and the unit read from it. -/
structure FirstMarkRootedN4Result (K : Type) [Field K] (Ext : Type) [Field Ext] (n m : ℕ) where
  roots : Vector K m
  u : Fin (n+1) × Fin (n+1) → K[X]
  y : N2KernelIndex (n+1) → K[X]
  unit : Extˣ

/-- Literal composed first-edge route. Geometry supplies the existing
Cframe and Lframe **after** acquiring the actual table. It solves
exactly once and keeps (u,y) with the wrap read from that same pair. -/
def runFirstMarkRootedN4 (D : SplitKummerInfinityData F (n+1) d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime) : Option (FirstMarkRootedN4Result K L n m) :=
  (runFirstMarkRootTable port (F.derivative.eval t) t tp).pbind fun roots hroots =>
    let source := firstMarkSourceOfReturnedTable hs t ht port tp hprod roots hroots
    let G := firstMarkN4Target (F := F) t
    let cols := fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2
    let width := fun i : J × J => firstMarkInfinityWidth d i.1 i.2
    let pack := normCommonPackedCols Prod.fst cols
    let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack
    let Lframe := (normBoundaryChange (fun _ : J => 1)).comp
      (normGaugeFiniteLeadingFrame D (firstRamificationLift hs t ht) G Prod.fst cols width)
    (solveBoundedNormRelation width F Cframe (n2KernelCols D.zeta)
      (normLeadingEntries Lframe) normLeadingTarget).bind fun uy =>
      let σ := coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
      let w := n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients pack uy.1) n)
      if hw : w ≠ 0 then some ⟨roots,uy.1,uy.2,Units.mk0 w hw⟩ else none

omit [FiniteDimensional Kb L] in
/-- A rejected mark is rejected by the actual composed N4 caller, not
just by a separate check outside it. No norm witness is needed here. -/
theorem runFirstMarkRootedN4_none_of_table (D : SplitKummerInfinityData F (n+1) d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
    (h : runFirstMarkRootTable port (F.derivative.eval t) t tp = none) :
    runFirstMarkRootedN4 D hs t ht port tp hprod hp = none := by
  rw [runFirstMarkRootedN4,Option.pbind_none' h]

set_option maxHeartbeats 850000 in
/-- The same original N0 implies success of the actual composed run.
The unchanged N4 solver returns the same unit, and its own bounded
(u,y) and adapted divisor are carried through, with no supplied
per-mark source table and no second bounded solve in the runner. -/
theorem runFirstMarkRootedN4_exact (D : SplitKummerInfinityData F (n+1) d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
    (hd : 1 ≤ d) (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := (n+1)) hs t ht =
      coverPrincipalFinsupp D a + (E₀ - coverPrincipalFinsuppDeck D E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t)
    (ho : Odd Q) (hq : ((n+1 : ℕ) : K) ≠ 0) (hsplit : F.Splits) :
    ∃ (out : FirstMarkRootedN4Result K L n m)
      (hroots : runFirstMarkRootTable port (F.derivative.eval t) t tp = some out.roots)
      (A₀ : V),
      let source := firstMarkSourceOfReturnedTable hs t ht port tp hprod out.roots hroots
      let G := firstMarkN4Target (F := F) t
      let cols := fun i : J × J => firstMarkInfinityReducedValue D t i.1 i.2
      let width := fun i : J × J => firstMarkInfinityWidth d i.1 i.2
      let pack := normCommonPackedCols Prod.fst cols
      let Cframe := branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack
      let Lframe := (normBoundaryChange (fun _ : J => 1)).comp
        (normGaugeFiniteLeadingFrame D (firstRamificationLift hs t ht) G Prod.fst cols width)
      runFirstMarkRootedN4 D hs t ht port tp hprod hp = some out ∧
      solveBoundedNormRelation width F Cframe (n2KernelCols D.zeta)
        (normLeadingEntries Lframe) normLeadingTarget = some (out.u,out.y) ∧
      solveBoundedNormN4Power D width Cframe (n2KernelCols D.zeta) Lframe G pack = some out.unit ∧
      Algebra.norm Kb (out.unit : L) = G ∧
      (out.unit : L) = n4WrapRead (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) G
        (n4CoeffPositivePower (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) G (n4ChosenBaseCoefficients pack out.u) n) ∧
      coverPrincipalFinsupp D out.unit = firstRamificationLift hs t ht -
        (A₀ - coverPrincipalFinsuppDeck D A₀) ∧ 0 ≤ A₀ ∧
      splitCoverDivisorDegree A₀ ≤ (n : ℤ)*F.natDegree ∧
      ∀ j : J, A₀ (.inr j) = 0 := by
  classical
  obtain ⟨roots,hroots⟩ := firstMarkRootTable_N0_some D hs t ht port tp hprod E₀ a hN0 hG ho
  let source := firstMarkSourceOfReturnedTable hs t ht port tp hprod roots hroots
  have hinj : Function.Injective tp :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  obtain ⟨u,y,h,A₀,hr,hN,hn,hw,ha,he,hdeg,hinf⟩ :=
    firstMarkN4_allSheets_adapted D hs t ht hd E₀ a hN0 hG hp ho hq hsplit tp source hprod hinj
  refine ⟨⟨roots,u,y,h⟩,hroots,A₀,?_,hr,hN,hn,hw,ha,he,hdeg,hinf⟩
  · rw [runFirstMarkRootedN4,Option.pbind_some' hroots]
    dsimp only at hr hw ⊢
    rw [hr,Option.bind_some,← hw,dite_eq_left h.ne_zero,Units.mk0_val]

end
end PrimeFieldFactorization.RiemannRoch
