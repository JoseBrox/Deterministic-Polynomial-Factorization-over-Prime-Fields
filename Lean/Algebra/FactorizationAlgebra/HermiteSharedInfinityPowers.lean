module

public import FactorizationAlgebra.HermitePreparedInfinityJet

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K]

/-- Multiply two power prefixes modulo z^N. Every array entry is formed
from an actual finite antidiagonal; no coefficient at index N is read. -/
def mulInfinityPrefixes (N : ℕ) (v w : Array K) : Array K :=
  Array.ofFn fun k : Fin N =>
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k.val, v.getD ij.1 0 * w.getD ij.2 0

theorem mulInfinityPrefixes_get (N : ℕ) (v w : Array K) (k : ℕ) (hk : k < N) :
    (mulInfinityPrefixes N v w).getD k 0 =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, v.getD ij.1 0 * w.getD ij.2 0 := by
  simp [mulInfinityPrefixes, hk]

/-- Store S^0 through S^(p-1) by p-1 truncated multiplications, each
extending the table with the next power rather than redoing earlier
convolutions. All rows have the same finite precision N. -/
def buildRecursiveInfinityPowers (N : ℕ) (root : Array K) : ℕ → Array (Array K)
  | 0 => #[]
  | 1 => #[Array.ofFn fun k : Fin N => if k.val = 0 then 1 else 0]
  | p + 2 =>
    let rows := buildRecursiveInfinityPowers N root (p + 1)
    rows.push (mulInfinityPrefixes N (rows.getD p #[]) root)

@[simp] theorem buildRecursiveInfinityPowers_size (N : ℕ) (root : Array K) (p : ℕ) :
    (buildRecursiveInfinityPowers N root p).size = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    cases p with
    | zero => rfl
    | succ p => simp [buildRecursiveInfinityPowers, ih]

theorem buildRecursiveInfinityPowers_get (N : ℕ) (root : Array K) (p i k : ℕ)
    (hi : i < p) (hk : k < N) :
    readInfinityPower (buildRecursiveInfinityPowers N root p) i k =
      henselPowCoeff (fun t => root.getD t 0) i k := by
  induction p generalizing i k with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      have h : i = 0 := by omega
      subst i
      simp [readInfinityPower, buildRecursiveInfinityPowers, henselPowCoeff, hk]
    | succ p =>
      by_cases he : i = p + 1
      · subst i
        -- The new final row is power p+1, the previous power is at p.
        let prev := buildRecursiveInfinityPowers N root (p+1)
        have hprev : prev.size = p+1 := buildRecursiveInfinityPowers_size N root (p+1)
        have he : (prev.push (mulInfinityPrefixes N (prev.getD p #[]) root)).getD (p+1) #[] =
            mulInfinityPrefixes N (prev.getD p #[]) root := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_left hprev.symm, Option.getD_some]
        change ((prev.push (mulInfinityPrefixes N (prev.getD p #[]) root)).getD (p+1) #[]).getD k 0 = _
        rw [he, mulInfinityPrefixes_get N _ _ k hk, henselPowCoeff]
        apply Finset.sum_congr rfl
        intro ij hij
        congr 1
        exact ih p ij.1 (by omega)
          ((Finset.HasAntidiagonal.antidiagonal.fst_le hij).trans_lt hk)
      · have hlt : i < p+1 := by omega
        let prev := buildRecursiveInfinityPowers N root (p+1)
        have hprev : prev.size = p+1 := buildRecursiveInfinityPowers_size N root (p+1)
        have he' : (prev.push (mulInfinityPrefixes N (prev.getD p #[]) root)).getD i #[] =
            prev.getD i #[] := by
          simp [Array.getElem?_push, hprev, he]
        change ((prev.push (mulInfinityPrefixes N (prev.getD p #[]) root)).getD i #[]).getD k 0 = _
        rw [he']
        exact ih i k hlt hk

/-- Shares the normalized Hensel prefix throughout all truncated powers. -/
def buildSharedInfinityPowers (q N : ℕ) (a : ℕ → K) : Array (Array K) :=
  buildRecursiveInfinityPowers N (buildInfinityRootPrefix q N a) q

theorem buildSharedInfinityPowers_get (q N : ℕ) (a : ℕ → K) (i : Fin q) (k : ℕ) (hk : k < N) :
    readInfinityPower (buildSharedInfinityPowers q N a) i.val k =
      henselPowCoeff (henselPrefix q a N) i.val k := by
  rw [buildSharedInfinityPowers, buildRecursiveInfinityPowers_get _ _ _ _ _ i.isLt hk]
  apply henselPowCoeff_congr_prefix
  intro t ht
  exact buildInfinityRootPrefix_get q N a t (ht.trans_lt hk)

/-- The truncated recursion returns coefficients of the powers of the
actual normalized chart root, not merely a formal fixed-point test. -/
theorem buildSharedInfinityPowers_chart {F : K[X]} {q d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) (N : ℕ) (i : Fin q) (k : Fin N) :
    readInfinityPower (buildSharedInfinityPowers q N (reverseCoeffRead F)) i.val k.val =
      PowerSeries.coeff k.val (D.S ^ i.val) := by
  rw [← buildInfinityPowerTable_chart D hq N i k,
    buildInfinityPowerTable_get q N _ i k.val k.isLt]
  exact buildSharedInfinityPowers_get q N _ i k.val k.isLt

/-- Explicit multiplication-term count for the dense power-table stage
only. A single convolution at row k has k+1 terms. This count excludes the
Hensel root itself, finite chart, matrix fill, elimination, and bit costs. -/
def recursiveInfinityPowerTerms (q N : ℕ) : ℕ :=
  (q - 1) * (∑ k ∈ Finset.range N, (Finset.HasAntidiagonal.antidiagonal k).card)

theorem recursiveInfinityPowerTerms_mul_two (q N : ℕ) :
    recursiveInfinityPowerTerms q N * 2 = (q - 1) * (N * (N + 1)) := by
  unfold recursiveInfinityPowerTerms
  rw [mul_assoc]
  congr 1
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.Nat.card_antidiagonal, Nat.add_mul, ih]
    ring

theorem recursiveInfinityPowerTerms_le (q N : ℕ) :
    recursiveInfinityPowerTerms q N ≤ (q - 1) * (N * N) := by
  unfold recursiveInfinityPowerTerms
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _ ∈ Finset.range N, N := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.Nat.card_antidiagonal]
      exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    _ = _ := by simp

variable {m q : ℕ}

/-- Enough precision can be shared across different matrices. A shifted
lookup never reaches beyond its own row's index, independent of the
sizes and signs used to obtain that row interval. -/
theorem hermitePreparedJet_read_congr (T : HermiteJetTables K m q) (A B : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (a : CoeffIndex width)
    (h : ∀ i : Fin q, ∀ k ≤ r.2.val, readInfinityPower A i.val k = readInfinityPower B i.val k) :
    hermitePreparedJet T A H width order r a = hermitePreparedJet T B H width order r a := by
  unfold hermitePreparedJet
  dsimp only
  split_ifs
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · apply Finset.sum_congr rfl
      intro ij hij
      have hk := Finset.HasAntidiagonal.antidiagonal.snd_le hij
      rw [h i ij.2 (by omega)]
    · rfl
  · rfl

theorem hermitePreparedJet_shared_exact (T : HermiteJetTables K m q)
    (N H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (hN : infinityPreparedPrecision order ≤ N) (r : JetIndex order) (a : CoeffIndex width) :
    hermitePreparedJet T (buildSharedInfinityPowers q N T.radicand) H width order r a =
      hermiteCommonJet T H width order r a := by
  rw [← hermitePreparedJet_exact T H width order]
  apply hermitePreparedJet_read_congr
  intro i k hk
  have hr : r.2.val < infinityPreparedPrecision order :=
    r.2.isLt.trans_le (Finset.le_sup (f := order) (Finset.mem_univ r.1))
  have hl := hk.trans_lt hr
  have hb := hl.trans_le hN
  rw [buildSharedInfinityPowers_get q N _ i k hb, buildInfinityPowerTable_get q _ _ i k hl]
  apply henselPowCoeff_congr_prefix
  intro t ht
  exact (henselPrefix_stable q T.radicand _ t (ht.trans_lt hb)).trans
    (henselPrefix_stable q T.radicand _ t (ht.trans_lt hl)).symm

/-- The existing prepared-solver arguments for a single constrained
section. Several requests may have different signed bounds, denominator
degrees and column polynomials but refer to the same cover. -/
structure HermiteInfinityRequest (K : Type*) [Field K] (m q : ℕ) where
  B : Fin m → Fin q → K[X]
  cDegree : ℕ
  width : Fin m → ℕ
  req : Fin q → ℤ

def hermiteRequestPrecision [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (R : HermiteInfinityRequest K m q) : ℕ :=
  let T := buildHermiteJetTables F d ζ R.B
  infinityPreparedPrecision (hermiteCommonOrders R.req (hermiteJetCap T R.width) R.cDegree)

/-- Maximum precision over the actual signed row intervals in a finite
batch. Empty batches and empty row sets contribute zero. -/
def hermiteBatchPrecision [DecidableEq K] {b : ℕ} (F : K[X]) (d : ℕ) (ζ : K)
    (R : Fin b → HermiteInfinityRequest K m q) : ℕ :=
  Finset.univ.sup (fun i => hermiteRequestPrecision F d ζ (R i))

/-- The allocated precision is the least uniform bound on the actual
signed row lengths. This does not claim each row consumes that whole
prefix, or that a sharper cutoff exploiting zero columns is impossible. -/
theorem hermiteBatchPrecision_le_iff [DecidableEq K] {b : ℕ}
    (F : K[X]) (d : ℕ) (ζ : K) (R : Fin b → HermiteInfinityRequest K m q) (N : ℕ) :
    hermiteBatchPrecision F d ζ R ≤ N ↔
      ∀ i j, ((R i).req j +
        (hermiteJetCap (buildHermiteJetTables F d ζ (R i).B) (R i).width : ℤ)
        - (R i).cDegree).toNat ≤ N := by
  simp only [hermiteBatchPrecision, hermiteRequestPrecision, infinityPreparedPrecision,
    hermiteCommonOrders, numeratorJetLength, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Execute one request against the already prepared root-power table.
Both batch constructors use this same matrix and Gaussian solver path. -/
def solveHermiteRequestWithPowers [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (powers : Array (Array K)) (r : HermiteInfinityRequest K m q) :
    Option (CoeffIndex r.width → K) :=
  let T := buildHermiteJetTables F d ζ r.B
  let H := hermiteJetCap T r.width
  let order := hermiteCommonOrders r.req H r.cDegree
  solveHermiteMeet r.width order (hermitePreparedJet T powers H r.width order)

/-- The shared table is allocated once outside the request callback; a
request builds its own column data and calls elimination, not Hensel. -/
def solveHermitePreparedBatch [DecidableEq K] {b : ℕ} (F : K[X]) (d : ℕ) (ζ : K)
    (R : Fin b → HermiteInfinityRequest K m q) :
    (i : Fin b) → Option (CoeffIndex (R i).width → K) :=
  let N := hermiteBatchPrecision F d ζ R
  let powers := buildSharedInfinityPowers q N (reverseCoeffRead F)
  fun i => solveHermiteRequestWithPowers F d ζ powers (R i)

/-- Reusing one larger table preserves the exact return value of each
independent invocation of the checked retained prepared solver. -/
theorem solveHermitePreparedBatch_eq [DecidableEq K] {b : ℕ} (F : K[X]) (d : ℕ) (ζ : K)
    (R : Fin b → HermiteInfinityRequest K m q) (i : Fin b) :
    solveHermitePreparedBatch F d ζ R i =
      solveHermitePrepared F d ζ (R i).B (R i).cDegree (R i).width (R i).req := by
  rw [solveHermitePrepared_eq]
  dsimp only [solveHermitePreparedBatch, solveHermiteRequestWithPowers, solveHermiteCommonJet]
  congr 1
  funext r a
  exact hermitePreparedJet_shared_exact _ _ _ _ _
    (Finset.le_sup (f := fun i => hermiteRequestPrecision F d ζ (R i)) (Finset.mem_univ i)) r a

end PrimeFieldFactorization.RiemannRoch
