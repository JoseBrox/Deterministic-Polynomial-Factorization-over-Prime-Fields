module

public import FactorizationAlgebra.BerlekampSplitReduction
public import FactorizationAlgebra.ExactMonic

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

section
variable {K : Type*} [Field K] {n b : ℕ}

/-- The public row positions need not be consecutive, and selected rows need
not individually be coordinate projections of the kernel basis. -/
def pivotMinor (A : Matrix (Fin n) (Fin b) K) (ρ : Fin b → Fin n) :
    Matrix (Fin b) (Fin b) K := fun i j => A (ρ i) j

def dotFinite {d : ℕ} (a x : Fin d → K) : K :=
  ((List.finRange d).map (fun i => a i * x i)).sum

theorem dotFinite_eq {d : ℕ} (a x : Fin d → K) :
    dotFinite a x = ∑ i, a i * x i := by
  unfold dotFinite
  have H : (List.finRange d).toFinset = Finset.univ := by ext i; simp
  rw [← H]
  exact (List.sum_toFinset _ (List.nodup_finRange d)).symm

def evalCols {d e : ℕ} (A : Matrix (Fin d) (Fin e) K) (x : Fin e → K) :
    Fin d → K := fun i => dotFinite (A i) x

theorem evalCols_eq {d e : ℕ} (A : Matrix (Fin d) (Fin e) K) (x : Fin e → K) :
    evalCols A x = A.mulVec x := by
  funext i
  simp [evalCols, dotFinite_eq, Matrix.mulVec_apply, dotProduct]

/-- J is a verified left inverse of the selected square row minor. -/
def pivotCoords (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K)
    (y : Fin n → K) : Fin b → K :=
  evalCols J (fun i => y (ρ i))

theorem pivotCoords_leftInverse (A : Matrix (Fin n) (Fin b) K) (ρ : Fin b → Fin n)
    (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1) (c : Fin b → K) :
    pivotCoords ρ J (A.mulVec c) = c := by
  have H : (fun i => A.mulVec c (ρ i)) = (pivotMinor A ρ).mulVec c := rfl
  rw [pivotCoords, evalCols_eq, H, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]

/-- Verify a supplied inverse, without computing a determinant or assuming
that the selected rows are the first b coefficient rows. -/
def pivotInverseOK [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K) : Bool :=
  (List.finRange b).all fun i => (List.finRange b).all fun j =>
    decide (dotFinite (J i) (fun k => A (ρ k) j) = if i = j then 1 else 0)

theorem pivotInverseOK_spec [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K) :
    pivotInverseOK A ρ J = true ↔ J * pivotMinor A ρ = 1 := by
  simp only [pivotInverseOK, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    dotFinite_eq]
  constructor
  · intro h
    ext i j
    simpa [Matrix.mul_apply, pivotMinor, Matrix.one_apply] using h i j
  · intro h i j
    simpa [Matrix.mul_apply, pivotMinor, Matrix.one_apply] using congrFun (congrFun h i) j

/-- A left inverse proves unique coordinates only for vectors IN the span.
For arbitrary vectors, the guard compares every coefficient of A*c with y. -/
def pivotCoordsChecked [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K)
    (y : Fin n → K) : Option (Fin b → K) :=
  let c := pivotCoords ρ J y
  if (List.finRange n).all (fun i => decide (evalCols A c i = y i)) then some c else none

theorem pivotCoordsChecked_spec [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1)
    (y : Fin n → K) (c : Fin b → K) :
    pivotCoordsChecked A ρ J y = some c ↔ A.mulVec c = y := by
  unfold pivotCoordsChecked
  have C : ((List.finRange n).all (fun i => decide (evalCols A (pivotCoords ρ J y) i = y i))) =
      true ↔ A.mulVec (pivotCoords ρ J y) = y := by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies, evalCols_eq]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  by_cases H : A.mulVec (pivotCoords ρ J y) = y
  · have H' := C.mpr H
    simp only [H', ite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact H
    · intro he
      rw [← he, pivotCoords_leftInverse A ρ J hJ]
  · have H' : ((List.finRange n).all (fun i => decide (evalCols A (pivotCoords ρ J y) i = y i))) ≠
        true := fun hh => H (C.mp hh)
    simp only [H', ite_false, reduceCtorEq, false_iff]
    intro he
    apply H
    rw [← he, pivotCoords_leftInverse A ρ J hJ]

/-- Product vectors are in coefficient coordinates of the original block
quotient. Table columns are the pivot coordinates of those vectors. -/
def pivotMulTable (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K)
    (products : Fin b → Fin n → K) : Matrix (Fin b) (Fin b) K :=
  fun i j => pivotCoords ρ J (products j) i

/-- Return a complete table only if the minor is valid and every actual
product reconstructs. One executable check for all native coordinates. -/
def pivotMulTableChecked [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K)
    (products : Fin b → Fin n → K) : Option (Matrix (Fin b) (Fin b) K) :=
  if pivotInverseOK A ρ J &&
      (List.finRange b).all (fun j => (pivotCoordsChecked A ρ J (products j)).isSome) then
    some (pivotMulTable ρ J products)
  else none

theorem pivotMulTableChecked_spec [DecidableEq K] (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K)
    (products : Fin b → Fin n → K) :
    pivotMulTableChecked A ρ J products = some (pivotMulTable ρ J products) ↔
      J * pivotMinor A ρ = 1 ∧ ∀ j, ∃ c, A.mulVec c = products j := by
  by_cases h : J * pivotMinor A ρ = 1
  · have H := (pivotInverseOK_spec A ρ J).mpr h
    have lhs (j : Fin b) : (pivotCoordsChecked A ρ J (products j)).isSome = true ↔
        ∃ c, A.mulVec c = products j := by
      cases hz : pivotCoordsChecked A ρ J (products j) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨c,hc⟩
        have E := (pivotCoordsChecked_spec A ρ J h (products j) c).mpr hc
        rw [hz] at E
        contradiction
      | some c =>
        simp only [Option.isSome_some, true_iff]
        exact ⟨c, (pivotCoordsChecked_spec A ρ J h (products j) c).mp hz⟩
    simp [pivotMulTableChecked, H, h, List.all_eq_true, lhs]
  · have H : pivotInverseOK A ρ J ≠ true := fun H => h ((pivotInverseOK_spec A ρ J).mp H)
    simp [pivotMulTableChecked, H, h]

/-- B is proof-only projection to fixed-algebra component marks.  The
runtime extractor does not enumerate those marks. -/
theorem pivotMulTable_intertwines (A : Matrix (Fin n) (Fin b) K) (ρ : Fin b → Fin n)
    (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1)
    (y : Fin b → Fin n → K) (image : ∀ j, ∃ c, A.mulVec c = y j)
    (mark : Fin b → (Fin n → K) →ₗ[K] K) (B : Matrix (Fin b) (Fin b) K)
    (hB : ∀ i j, B i j = mark i (fun r => A r j))
    (w : Fin b → K) (hprod : ∀ i j, mark i (y j) = w i * B i j) :
    B * pivotMulTable ρ J y = Matrix.diagonal w * B := by
  ext i j
  obtain ⟨c,hc⟩ := image j
  have H (k : Fin b) : pivotMulTable ρ J y k j = c k := by
    change pivotCoords ρ J (y j) k = c k
    rw [← hc, pivotCoords_leftInverse A ρ J hJ]
  have C : A.mulVec c = ∑ k : Fin b, c k • (fun r => A r k) := by
    funext r
    simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, show _ = w i * B i j from rfl, ← hprod]
  simp only [H, ← hc, C, map_sum, map_smul, smul_eq_mul, hB]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Only boundary shape matters for executable block quotient arithmetic.
All coordinates outside [0,n) are explicitly zero. -/
def supportVec (x : Fin n → K) (i : ℕ) : K :=
  if h : i < n then x ⟨i,h⟩ else 0

def rawKernelProducts (f : ℕ → K) (A : Matrix (Fin n) (Fin b) K)
    (label : Fin n → K) (j : Fin b) (i : Fin n) : K :=
  ExactMonic.normalMul n f (supportVec label) (supportVec (fun r => A r j)) i.val

theorem rawKernelProducts_quotient (F : K[X]) (hF : F.Monic)
    (f : ℕ → K) (hf : ∀ i, f i = F.coeff i)
    (A : Matrix (Fin F.natDegree) (Fin b) K) (label : Fin F.natDegree → K) (j : Fin b) :
    AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec (rawKernelProducts f A label j))) =
      AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec label)) *
        AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec fun r => A r j)) := by
  have E : ExactMonic.poly F.natDegree (supportVec (rawKernelProducts f A label j)) =
      ExactMonic.poly F.natDegree (ExactMonic.normalMul F.natDegree f
        (supportVec label) (supportVec fun r => A r j)) := by
    ext i
    by_cases hi : i < F.natDegree <;>
      simp [ExactMonic.coeff_poly, hi, supportVec, rawKernelProducts]
  rw [E, funext hf]
  exact ExactMonic.normalMul_image F hF _ _

theorem nativeVec_quotient_injective (F : K[X]) (hF : F.Monic) :
    Function.Injective (fun y : Fin F.natDegree → K =>
      AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec y))) := by
  intro a c h
  have E := (ExactMonic.eq_image_iff F hF _ _).mp h
  funext i
  simpa [supportVec, i.isLt] using E i i.isLt

/-- An arithmetic product computed from the actual monic remainder is in
the represented span exactly when its recovered coordinates recompose. -/
theorem rawKernelProducts_checked_iff [DecidableEq K] (F : K[X]) (hF : F.Monic)
    (f : ℕ → K) (hf : ∀ i, f i = F.coeff i)
    (A : Matrix (Fin F.natDegree) (Fin b) K) (ρ : Fin b → Fin F.natDegree)
    (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1)
    (label : Fin F.natDegree → K) (j : Fin b) (c : Fin b → K) :
    pivotCoordsChecked A ρ J (rawKernelProducts f A label j) = some c ↔
      AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec (A.mulVec c))) =
        AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec label)) *
          AdjoinRoot.mk F (ExactMonic.poly F.natDegree (supportVec fun r => A r j)) := by
  rw [← rawKernelProducts_quotient F hF f hf A label j, pivotCoordsChecked_spec A ρ J hJ]
  exact (nativeVec_quotient_injective F hF).eq_iff.symm

/-- This is exactly the M read by the public splitter, not a matrix on
the full block quotient. Modulus/authentic labels are consumed by the
product constructor above; scalar marks remain proof-side. -/
theorem berlekampFirstSplitParameter_of_pivot {p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (hp : b^3 < p) (A : Matrix (Fin n) (Fin b) (ZMod p)) (ρ : Fin b → Fin n)
    (J : Matrix (Fin b) (Fin b) (ZMod p)) (hJ : J * pivotMinor A ρ = 1)
    (y : ℕ → Fin b → Fin n → ZMod p)
    (image : ∀ t, t ≤ b^3 → ∀ j, ∃ c, A.mulVec c = y t j)
    (mark : Fin b → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (v : Fin b → Fin b → ZMod p)
    (B Q : Matrix (Fin b) (Fin b) (ZMod p))
    (hB : ∀ i j, B i j = v j i)
    (hmark : ∀ i j, B i j = mark i (fun r => A r j))
    (hBQ : B * Q = 1) (hQB : Q * B = 1)
    (hprod : ∀ t, t ≤ b^3 → ∀ i j,
      mark i (y t j) = berlekampMoment v (t : ZMod p) i * B i j) :
    let M := fun t => pivotMulTable ρ J (y t)
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable ∧
        Function.Injective (berlekampMoment v (t : ZMod p)) := by
  apply berlekampFirstSplitParameter_of_table hb hp v _ B Q hB hBQ hQB
  intro t ht
  exact pivotMulTable_intertwines A ρ J hJ _ (image t ht) mark B hmark _ (hprod t ht)


end

section MixedFixture
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev K₁₁ := ZMod 11
private def fixtureA : Matrix (Fin 4) (Fin 2) K₁₁ :=
  !![1,2; 0,0; 1,3; 0,0]
private def fixtureRows : Fin 2 → Fin 4 := ![0,2]
private def fixtureInv : Matrix (Fin 2) (Fin 2) K₁₁ := !![3,9; 10,1]
private def fixtureMod (i : ℕ) : K₁₁ := if i=4 ∨ i=0 then 1 else if i=2 then 3 else 0
private def fixtureLabel (t : ℕ) : Fin 4 → K₁₁ :=
  if t=0 then ![1,0,0,0] else ![1,0,1,0]
private def fixtureTable (t : ℕ) : Matrix (Fin 2) (Fin 2) K₁₁ :=
  pivotMulTable fixtureRows fixtureInv (rawKernelProducts fixtureMod fixtureA (fixtureLabel t))
private def fixtureB : Matrix (Fin 2) (Fin 2) K₁₁ := !![3,8; 7,9]
private def fixtureQ : Matrix (Fin 2) (Fin 2) K₁₁ := !![5,9; 1,9]
private def fixtureW : Fin 2 → K₁₁ := ![3,7]

example : fixtureInv * pivotMinor fixtureA fixtureRows = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

example : fixtureTable 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem fixture_conj :
    ∃ P : (Matrix (Fin 2) (Fin 2) K₁₁)ˣ,
      fixtureTable 1 =
        (P : Matrix _ _ K₁₁) * Matrix.diagonal fixtureW * (P : Matrix _ _ K₁₁)⁻¹ := by
  have BQ : fixtureB * fixtureQ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have QB : fixtureQ * fixtureB = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨fixtureQ,fixtureB,QB,BQ⟩, ?_⟩
  change fixtureTable 1 = fixtureQ * Matrix.diagonal fixtureW * fixtureQ⁻¹
  rw [Matrix.inv_eq_right_inv QB]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- False then true for the actual table made by bounded monic products and
nonconsecutive mixed pivots, not by inserting a diagonal witness as input. -/
example : berlekampFirstSplitParameter 2 fixtureTable = some 1 := by
  let good (t : ℕ) :=
    normalize (EuclideanDomain.gcd (fixtureTable t).charpoly (fixtureTable t).charpoly.derivative) = 1
  have h0 : ¬good 0 := by
    have H : fixtureTable 0 = (1 : Matrix (Fin 2) (Fin 2) K₁₁) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have C : fixtureTable 0 = (1 : Matrix (Fin 2) (Fin 2) K₁₁) *
        Matrix.diagonal (fun _ => (1 : K₁₁)) * (1 : Matrix (Fin 2) (Fin 2) K₁₁)⁻¹ := by
      simp [H, Matrix.diagonal_one]
    have G := (berlekamp_matrix_acceptance _ 1 _ C).2
    exact fun g => (by decide : (0 : Fin 2) ≠ 1) ((G.mp g) (show (1 : K₁₁) = 1 from rfl))
  have h1 : good 1 := by
    obtain ⟨P,hP⟩ := fixture_conj
    apply (berlekamp_matrix_acceptance _ P _ hP).2.mpr
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : fixtureW _ ≠ fixtureW _) h)
  change firstCertifiedTest good (List.range 9) = some 1
  change firstCertifiedTest good [0,1,2,3,4,5,6,7,8] = some 1
  simp [firstCertifiedTest,h0,h1]

example : pivotInverseOK fixtureA fixtureRows fixtureInv = true := by decide
example : pivotInverseOK fixtureA ![0,1] fixtureInv = false := by decide

end MixedFixture

section NonimageFixture
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev K₅ := ZMod 5
-- Audit’s foil: the same selected minor and inverse are valid, but the
-- product of the altered non-fixed column with b0 is outside the column span.
private def foilA : Matrix (Fin 3) (Fin 2) K₅ := !![1,2; 0,1; 2,1]
private def foilRows : Fin 2 → Fin 3 := ![0,2]
private def foilJ : Matrix (Fin 2) (Fin 2) K₅ := !![3,4; 4,3]
private def foilF (i : ℕ) : K₅ := if i=3 then 1 else if i=1 then 2 else 0
private def foilProduct := rawKernelProducts foilF foilA ![1,0,2] 1

example : pivotInverseOK foilA foilRows foilJ = true := by decide
example : List.ofFn foilProduct = [2,2,1] := by decide
example : List.ofFn (pivotCoords foilRows foilJ foilProduct) = [0,1] := by decide
example : (pivotCoordsChecked foilA foilRows foilJ foilProduct).isNone = true := by decide
end NonimageFixture

end PrimeFieldFactorization
