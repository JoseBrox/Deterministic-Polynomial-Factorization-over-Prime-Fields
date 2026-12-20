module

public import FactorizationAlgebra.HermiteCommonInfinityJet

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K] {m q : ℕ}

/-- Reads a reverse coefficient without constructing the noncomputable
polynomial reversal. For out-of-range indices the original coefficient
is already zero. -/
def reverseCoeffRead (p : K[X]) (k : ℕ) : K :=
  p.coeff (revAtFun p.natDegree k)

theorem reverseCoeffRead_exact (p : K[X]) (k : ℕ) :
    reverseCoeffRead p k = p.reverse.coeff k := by
  rw [coeff_reverse]
  rfl

/-- Derive the finite solver's input data from the actual polynomial
columns. The leading-coefficient test drops zero coordinates even when
their artificially assigned natural degree would raise the height. -/
def buildHermiteJetTables [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (B : Fin m → Fin q → K[X]) : HermiteJetTables K m q where
  radicand := reverseCoeffRead F
  colRev := fun j i => reverseCoeffRead (B j i)
  height := fun j =>
    (Finset.univ.filter (fun i => (B j i).leadingCoeff ≠ 0)).sup
      (fun i => (B j i).natDegree + i.val * d)
  weight := fun j i => (B j i).natDegree + i.val * d
  phase := fun j => ζ⁻¹ ^ j.val

theorem buildHermiteJetTables_auth [DecidableEq K] {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (B : Fin m → Fin q → K[X]) :
    (buildHermiteJetTables F d D.zeta B).Authentic D B := by
  refine ⟨funext (reverseCoeffRead_exact F),
    funext (fun j => funext (fun i => funext (reverseCoeffRead_exact (B j i)))),
    ?_, rfl, funext (fun j => (D.sheet_eq j).symm)⟩
  funext j
  unfold infinityHeight
  change (Finset.univ.filter (fun i => (B j i).leadingCoeff ≠ 0)).sup
    (infinityWeight d (B j)) = _
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leadingCoeff_ne_zero]

/-- Materialize only the requested prefix of the normalized infinity
root. This invokes the existing finite Hensel recurrence, not a series
oracle. -/
def buildInfinityRootPrefix (q N : ℕ) (a : ℕ → K) : Array K :=
  Array.ofFn fun k : Fin N => henselPrefix q a N k.val

theorem buildInfinityRootPrefix_get (q N : ℕ) (a : ℕ → K) (k : ℕ) (hk : k < N) :
    (buildInfinityRootPrefix q N a).getD k 0 = henselPrefix q a N k := by
  simp [buildInfinityRootPrefix, hk]

/-- Materialize one shared prefix of the root and a table of the first
q powers, retaining exactly N coefficients per power. No fast
convolution or bit-cost bound is asserted. -/
def buildInfinityPowerTable (q N : ℕ) (a : ℕ → K) : Array (Array K) :=
  let root := buildInfinityRootPrefix q N a
  Array.ofFn fun i : Fin q => Array.ofFn fun k : Fin N =>
    henselPowCoeff (fun t => root.getD t 0) i.val k.val

def readInfinityPower (powers : Array (Array K)) (i k : ℕ) : K :=
  (powers.getD i #[]).getD k 0

theorem buildInfinityPowerTable_shape (q N : ℕ) (a : ℕ → K) :
    (buildInfinityRootPrefix q N a).size = N ∧
    (buildInfinityPowerTable q N a).size = q ∧
    ∀ i : Fin q, ((buildInfinityPowerTable q N a).getD i.val #[]).size = N := by
  refine ⟨by simp [buildInfinityRootPrefix], by simp [buildInfinityPowerTable], ?_⟩
  intro i
  simp [buildInfinityPowerTable, i.isLt]

theorem buildInfinityPowerTable_get (q N : ℕ) (a : ℕ → K) (i : Fin q) (k : ℕ) (hk : k < N) :
    readInfinityPower (buildInfinityPowerTable q N a) i.val k =
      henselPowCoeff (henselPrefix q a N) i.val k := by
  simp only [readInfinityPower, buildInfinityPowerTable, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, hk, i.isLt, ↓reduceDIte, Option.getD_some]
  apply henselPowCoeff_congr_prefix
  intro t ht
  exact (Array.getD_eq_getD_getElem?).symm.trans (buildInfinityRootPrefix_get q N a t (ht.trans_lt hk))

private theorem normalizedReverse_eq_chartRoot {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) :
    normalizedHensel q (reverseCoeffRead F) = D.S := by
  have ha : reverseCoeffRead F 0 = 1 := by rw [reverseCoeffRead_exact, coeff_zero_reverse, D.monic]
  apply normalizedHensel_unique q hq _ _ (normalizedHensel_const ..) D.constant_eq
  rw [normalizedHensel_power q hq _ ha, D.hensel_eq]
  ext k
  exact reverseCoeffRead_exact _ _

/-- Each retained coefficient is the coefficient of the actual normalized
root on the split infinity chart, even when the proof uses a supplied D. -/
theorem buildInfinityRootPrefix_chart {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) (N : ℕ) (k : Fin N) :
    (buildInfinityRootPrefix q N (reverseCoeffRead F)).getD k.val 0 =
      PowerSeries.coeff k.val D.S := by
  rw [buildInfinityRootPrefix_get q N _ _ k.isLt, ← normalizedReverse_eq_chartRoot D hq]
  exact (normalizedHensel_prefix q _ N k).symm

/-- Each retained precomputed power is authenticated against D.S. The
sheet phase is applied separately, so a single table serves all sheets. -/
theorem buildInfinityPowerTable_chart {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) (N : ℕ) (i : Fin q) (k : Fin N) :
    readInfinityPower (buildInfinityPowerTable q N (reverseCoeffRead F)) i.val k.val =
      PowerSeries.coeff k.val (D.S ^ i.val) := by
  rw [buildInfinityPowerTable_get q N _ _ _ k.isLt, ← normalizedReverse_eq_chartRoot D hq]
  exact henselPowCoeff_prefix_eq q _ N i.val k.val k.isLt

/-- No row can demand more precision than the largest row interval. -/
def infinityPreparedPrecision (order : Fin q → ℕ) : ℕ :=
  Finset.univ.sup order

/-- Fill the jet matrix from precomputed root powers and the reversed
numerator coefficients. Two shifts are subtracted only after testing
their inequalities; no wrapped or negative exponents are read. -/
def hermitePreparedJet (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (a : CoeffIndex width) : K :=
  let extra := H - (T.height a.1 + a.2.val)
  if extra ≤ r.2.val then
    ∑ i : Fin q,
      let δ := T.height a.1 - T.weight a.1 i
      if δ ≤ r.2.val - extra then
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (r.2.val - extra - δ),
          T.colRev a.1 i ij.1 * (T.phase r.1 ^ i.val * readInfinityPower powers i.val ij.2)
      else 0
  else 0

/-- Exact execution refinement: using one precomputed table at the common
finite cutoff gives the original authenticated jet matrix. -/
theorem hermitePreparedJet_exact (T : HermiteJetTables K m q)
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (a : CoeffIndex width) :
    hermitePreparedJet T (buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand)
      H width order r a = hermiteCommonJet T H width order r a := by
  have hN : r.2.val < infinityPreparedPrecision order :=
    r.2.isLt.trans_le (Finset.le_sup (f := order) (Finset.mem_univ r.1))
  unfold hermitePreparedJet hermiteCommonJet
  dsimp only
  split_ifs
  · unfold finiteInfinityJetRow
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split_ifs
    · apply Finset.sum_congr rfl
      intro ij hij
      have hk := Finset.HasAntidiagonal.antidiagonal.snd_le hij
      have hj : ij.2 < infinityPreparedPrecision order := by omega
      rw [buildInfinityPowerTable_get q _ _ _ _ hj]
      congr 2
      apply henselPowCoeff_congr_prefix
      intro t ht
      exact (henselPrefix_stable q T.radicand _ t (ht.trans_lt hj)).trans
        (henselPrefix_stable q T.radicand _ t (by omega)).symm
    · rfl
  · rfl

/-- Actual execution from the radicand, supplied polynomial Hermite
columns, primitive-root phase, denominator degree and multiplier box.
No table-authenticity certificate or common cap is a runtime input. -/
def solveHermitePrepared [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (B : Fin m → Fin q → K[X]) (cDegree : ℕ) (width : Fin m → ℕ) (req : Fin q → ℤ) :
    Option (CoeffIndex width → K) :=
  let T := buildHermiteJetTables F d ζ B
  let H := hermiteJetCap T width
  let order := hermiteCommonOrders req H cDegree
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  solveHermiteMeet width order (hermitePreparedJet T powers H width order)

theorem solveHermitePrepared_eq [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (B : Fin m → Fin q → K[X]) (cDegree : ℕ) (width : Fin m → ℕ) (req : Fin q → ℤ) :
    let T := buildHermiteJetTables F d ζ B
    solveHermitePrepared F d ζ B cDegree width req =
      solveHermiteCommonJet T (hermiteJetCap T width) cDegree width req := by
  dsimp [solveHermitePrepared, solveHermiteCommonJet]
  congr 1
  funext r a
  exact hermitePreparedJet_exact _ _ _ _ r a

/-- Exact boxed meet for actual polynomial columns with no caller-supplied
table or precision/cap authentication. The finite chart still supplies
columns, a width box, the nonzero common denominator and independent
coordinate semantics; no global completeness or cost is claimed. -/
theorem solveHermitePrepared_exact [DecidableEq K]
    {F : K[X]} {d : ℕ} [Fact (Irreducible (coverKummerPolynomial F q))]
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (B : Fin m → Fin q → K[X]) (c : K[X]) (hc : c ≠ 0)
    (width : Fin m → ℕ) (req : Fin q → ℤ)
    (hfree : ∀ u, u ≠ 0 → hermiteCommonSection (F := F) B c width u ≠ 0) :
    (∀ u, solveHermitePrepared F d D.zeta B c.natDegree width req = some u →
      hermiteCommonSection (F := F) B c width u ≠ 0 ∧
        ∀ j, req j ≤ coverInfinityOrder D j (hermiteCommonSection (F := F) B c width u)) ∧
    (solveHermitePrepared F d D.zeta B c.natDegree width req = none ↔
      ¬ ∃ u, u ≠ 0 ∧ ∀ j,
        req j ≤ coverInfinityOrder D j (hermiteCommonSection (F := F) B c width u)) := by
  rw [solveHermitePrepared_eq]
  let T := buildHermiteJetTables F d D.zeta B
  have hT := buildHermiteJetTables_auth D B
  exact solveHermiteCommonJet_exact D hq T B hT c hc (hermiteJetCap T width) width
    (hermiteJetCap_covers T D B hT width) req hfree

end PrimeFieldFactorization.RiemannRoch
