module

public import FactorizationAlgebra.RetainedIssuedSelectedNormal
public import FactorizationAlgebra.RetainedIssuedWindowNorm
public import FactorizationAlgebra.RetainedFiniteExtensionNorm

/-! Auxiliary norm and selected normalization for an already issued
rounded target. The actual row is mapped, not chosen again. The
transported divisor and its orbit/fixedness certificates are separate
inputs to the scheduled descent. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedWindowNorm
noncomputable section

open FinishedFieldHandoff (mapWord word_polynomial read_map read_selected_unit selected_norm_witness_unit)
open FixedCoverCoordinates (ratMap ratMap_polynomial coverMap)
local notation "φ" => denseCertificatePolynomial

section Read
variable {K E : Type} [Field K] [DecidableEq K] [Field E] [DecidableEq E]
variable {F : K[X]} {s u : ℕ}

omit [DecidableEq K] [DecidableEq E] in
/-- Transport the selected regular unit identity from the literal
normalization formula. Neither a denominator scan nor another Hasse
read is needed on either field. -/
theorem mapped_formula_regular (e : K →+* E) (target : DenseMaskRow K u)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t) (r : ℕ) (j : K[X]) (hj : j.eval t ≠ 0)
    (hTarget : φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r) :
    let N := branchNormUnitPart (F.map e)
      (algebraMap E[X] (RatFunc E) (φ (mapWord e target))) (r : ℤ)
    N.denom.eval (e t) ≠ 0 ∧ N.num.eval (e t) / N.denom.eval (e t) = 1 := by
  have htE : (F.map e).IsRoot (e t) := by
    change (F.map e).eval (e t) = 0
    rw [eval_map_apply,ht,map_zero]
  have hjE : (j.map e).eval (e t) ≠ 0 := by
    rw [eval_map_apply]
    exact (map_ne_zero_iff e e.injective).mpr hj
  apply FinishedFieldHandoff.selected_unit_of_formula hs.map (e t) htE r (j.map e) hjE
  rw [word_polynomial,hTarget,Polynomial.derivative_map,eval_map_apply,eval_map_apply]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,map_div₀,map_pow]

/-- The selected norm-unit residue remains one on the exact mapped
rounded row, for the literal original read and exponent. -/
theorem mapped_read_regular (e : K →+* E) (f : DenseMaskRow K s) (g target : DenseMaskRow K u)
    (hf : φ f = F) (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (r : ℕ) (k : K) (j : K[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hOrbit : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target) :
    let N := branchNormUnitPart (F.map e)
      (algebraMap E[X] (RatFunc E) (φ (mapWord e target))) (r : ℤ)
    N.denom.eval (e t) ≠ 0 ∧ N.num.eval (e t) / N.denom.eval (e t) = 1 := by
  have htE : (F.map e).IsRoot (e t) := by
    change (F.map e).eval (e t) = 0
    rw [eval_map_apply,ht,map_zero]
  have hjE : (j.map e).eval (e t) ≠ 0 := by
    rw [eval_map_apply]
    exact (map_ne_zero_iff e e.injective).mpr hj
  have hgE : φ (mapWord e g) = C (e k)*(j.map e)*(X-C (e t))^r := by
    rw [word_polynomial,hOrbit,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have hrE : readRoundedHasseTarget (mapWord e f) (mapWord e g) (e t) r = some (mapWord e target) := by
    rw [read_map,hRead]
    rfl
  exact read_selected_unit (mapWord e f) (mapWord e g) (mapWord e target)
    ((word_polynomial e f).trans (congrArg (Polynomial.map e) hf)) hs.map (e t) htE
    r (e k) (j.map e) ((map_ne_zero_iff e e.injective).mpr hk) hjE hgE hrE

omit [DecidableEq K] [Field E] [DecidableEq E] in
/-- The nonzero target polynomial follows from the literal formula,
without replaying the Hasse read. -/
theorem formula_ne_zero (target : DenseMaskRow K u) (hs : F.Separable)
    (t : K) (ht : F.IsRoot t) (r : ℕ) (j : K[X]) (hj : j.eval t ≠ 0)
    (hTarget : φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r) :
    φ target ≠ 0 := by
  rw [hTarget]
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (div_ne_zero
    (pow_ne_zero _ (stripRootDerivative F hs t ht)) hj)) (fun h => hj (h ▸ eval_zero)))
    (pow_ne_zero _ (X_sub_C_ne_zero t))

omit [Field E] [DecidableEq E] in
/-- The exact derivative normalization retained by a successful read. -/
theorem read_formula (f : DenseMaskRow K s) (g target : DenseMaskRow K u)
    (hf : φ f = F) (t : K) (r : ℕ) (k : K) (j : K[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hOrbit : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target) :
    φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r := by
  obtain ⟨_,_,other,hOther,hTarget⟩ :=
    readRoundedHasseTarget_exact f g F hf t k j r hOrbit hk hj
  have hSame := Option.some.inj (hOther.symm.trans hRead)
  subst other
  exact hTarget

omit [Field E] [DecidableEq E] in
/-- The accepted derivative-normalized row has a nonzero polynomial,
including when its selected multiplicity is positive. -/
theorem target_ne_zero (f : DenseMaskRow K s) (g target : DenseMaskRow K u)
    (hf : φ f = F) (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (r : ℕ) (k : K) (j : K[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hOrbit : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target) : φ target ≠ 0 :=
  formula_ne_zero target hs t ht r j hj (read_formula f g target hf t r k j hk hj hOrbit hRead)

end Read

section LocalUnit
variable {E : Type} [Field E] {F : E[X]} {n d u : ℕ}
variable [Fact (Nat.Prime (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (t : E) (ht : F.IsRoot t)
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "LR" => BranchRing F Q t (branchRootProof F Q t ht)
local notation "ι" => branchFieldMap F Q t (branchRootProof F Q t ht)
local notation "Y" => coverBranchCoordinate (F := F) (q := Q)

include D hs in
/-- The same auxiliary norm word, after removing precisely the
selected Y-power, supplies the literal marked unit needed by descent. -/
theorem normalized_unit (ho : Odd Q) (target : DenseMaskRow E u) (r : ℕ)
    (hReg : let N := branchNormUnitPart F (algebraMap E[X] (RatFunc E) (φ target)) (r : ℤ)
      N.denom.eval t ≠ 0 ∧ N.num.eval t / N.denom.eval t = 1)
    (a : Lˣ) (ha : Algebra.norm (RatFunc E) (a : L) = algebraMap E[X] (RatFunc E) (φ target)) :
    let N := branchNormUnitPart F (algebraMap E[X] (RatFunc E) (φ target)) (r : ℤ)
    ∃ (v : LRˣ),
      (a : L) = ι (v : LR) * (ι (branchY F Q t (branchRootProof F Q t ht)))^(r : ℤ) ∧
      Algebra.norm (RatFunc E) (ι (v : LR)) = N ∧
      localResidue (branchEval F Q t (branchRootProof F Q t ht)) (v : LR) ^ Q = 1 := by
  let N := branchNormUnitPart F (algebraMap E[X] (RatFunc E) (φ target)) (r : ℤ)
  obtain ⟨_,v,hv,hres⟩ := selected_norm_witness_unit D hs Fact.out ho t ht target (r : ℤ) hReg a ha
  have hy : ι (branchY F Q t (branchRootProof F Q t ht)) = Y := by
    rw [coverMarkFieldMap_on_chart,coverChartMap_y]
    rfl
  have hNZ := coverBranchCoordinate_ne_zero (q := Q) D.monic
  refine ⟨v,?_,?_,hres⟩
  · rw [hy]
    exact (div_eq_iff (zpow_ne_zero _ hNZ)).mp hv
  · have hnY : Algebra.norm (RatFunc E) Y = coverRadicand F := by
      rw [show Algebra.norm (RatFunc E) Y = (-1)^Q * -(coverRadicand F) from
        norm_root_X_pow_sub_C (Nat.succ_ne_zero n),ho.neg_one_pow,neg_mul_neg,one_mul]
    change Algebra.norm (RatFunc E) (ι (v : LR)) = N
    rw [← hv,div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,ha,hnY]
    rw [show N = algebraMap E[X] (RatFunc E) (φ target) / (coverRadicand F)^(r : ℤ) from rfl,div_eq_mul_inv]

end LocalUnit

section AuxiliaryExists
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u : ℕ}
variable [Fact (Nat.Prime (n+1))]
local notation "Q" => (n+1)

/-- The exact norm and its marked normalization over this field.
The norm word and the local unit are not independent witnesses. -/
def MarkedAuxNorm (F : K[X]) (q : ℕ) [NeZero q]
    [Fact (Irreducible (coverKummerPolynomial F q))]
    (t : K) (G : RatFunc K) (r : ℕ) : Prop :=
  ∃ (ht : F.IsRoot t) (a : (CoverFunctionField F q)ˣ)
      (v : (BranchRing F q t (branchRootProof F q t ht))ˣ),
    let v₀ := branchFieldMap F q t (branchRootProof F q t ht) v
    let N := branchNormUnitPart F G (r : ℤ)
    Algebra.norm (RatFunc K) (a : CoverFunctionField F q) = G ∧
    (a : CoverFunctionField F q) = v₀ * (coverBranchCoordinate (F := F) (q := q))^(r : ℤ) ∧
    Algebra.norm (RatFunc K) v₀ = N ∧
    N.denom.eval t ≠ 0 ∧ N.num.eval t / N.denom.eval t = 1 ∧
    localResidue (branchEval F q t (branchRootProof F q t ht)) (v : BranchRing F q t _) ^ q = 1

/-- A proof-only finite extension with the canonical Hensel series
and the image of the original deck scalar. The norm and the local
factorization refer to the same word and the same mapped mark. -/
def NormalizedAux (F : K[X]) (q d : ℕ) [NeZero q] (ζ t : K) (target : DenseMaskRow K u) (r : ℕ) : Prop :=
  ∃ (E' : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K E' ∧
    let e := algebraMap K E'
    let F' := F.map e
    ∃ (hI : Irreducible (coverKummerPolynomial F' q)),
      let _ : Fact (Irreducible (coverKummerPolynomial F' q)) := ⟨hI⟩
      ∃ (D : SplitKummerInfinityData F' q d),
        D.zeta = e ζ ∧ D.S = normalizedHensel q (fun k => F'.reverse.coeff k) ∧
        MarkedAuxNorm F' q (e t) (algebraMap E'[X] (RatFunc E') (φ (mapWord e target))) r

/-- Only the chart is selected from the auxiliary existence proof.
Geometry can be indexed by it without choosing a new norm word. -/
structure AuxChart (F : K[X]) (q d : ℕ) (ζ : K) where
  E : IntermediateField K (AlgebraicClosure K)
  finiteDim : FiniteDimensional K E
  irreducible : Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q)
  data : SplitKummerInfinityData (F.map (algebraMap K E)) q d
  deckScalar : data.zeta = algebraMap K E ζ
  hensel : data.S = normalizedHensel q (fun k => (F.map (algebraMap K E)).reverse.coeff k)

namespace AuxChart

variable {q : ℕ} [NeZero q] {ζ : K}
variable (A : AuxChart F q d ζ)

abbrev polynomial : A.E[X] := F.map (algebraMap K A.E)

abbrev irreducibleFact : Fact (Irreducible (coverKummerPolynomial A.polynomial q)) := ⟨A.irreducible⟩

omit [DecidableEq K] in
theorem tame : (q : A.E) ≠ 0 := (splitInfinity_primitive A.data).neZero'.out

abbrev coverFiniteDim : let _ := A.irreducibleFact
    FiniteDimensional (RatFunc A.E) (CoverFunctionField A.polynomial q) :=
  let _ := A.irreducibleFact
  (AdjoinRoot.powerBasis A.irreducible.ne_zero).finite

omit [DecidableEq K] in
theorem coverGalois : let _ := A.irreducibleFact
    IsGalois (RatFunc A.E) (CoverFunctionField A.polynomial q) :=
  let _ := A.irreducibleFact
  (coverKummer_galois_degree A.polynomial (NeZero.ne q) A.irreducible A.data.zeta
    (splitInfinity_primitive A.data)).1

def HasNorm (t : K) (target : DenseMaskRow K u) (r : ℕ) : Prop :=
  let _ := A.irreducibleFact
  let e := algebraMap K A.E
  MarkedAuxNorm A.polynomial q (e t)
    (algebraMap A.E[X] (RatFunc A.E) (φ (mapWord e target))) r

omit [DecidableEq K] in
theorem exists_chart {t : K} {target : DenseMaskRow K u} {r : ℕ}
    (h : NormalizedAux F q d ζ t target r) :
    ∃ A : AuxChart F q d ζ, A.HasNorm t target r := by
  obtain ⟨E',hfin,hI,D,hζ,hS,hNorm⟩ := h
  exact ⟨⟨E',hfin,hI,D,hζ,hS⟩,hNorm⟩

/-- Proof-only selection of one chart belonging to the very same
existence proof. No field construction or root search is executed. -/
def choose {t : K} {target : DenseMaskRow K u} {r : ℕ}
    (h : NormalizedAux F q d ζ t target r) : AuxChart F q d ζ :=
  (exists_chart h).choose

omit [DecidableEq K] in
theorem choose_hasNorm {t : K} {target : DenseMaskRow K u} {r : ℕ}
    (h : NormalizedAux F q d ζ t target r) : (choose h).HasNorm t target r :=
  (exists_chart h).choose_spec

end AuxChart

omit [DecidableEq K] in
/-- The literal normalized target has a genuine auxiliary norm without
a second read or a supplied raw orbit word. The divisor admission
needed for scheduled descent is not included. -/
theorem exists_normalized_formula (hm : F.Monic) (hs : F.Separable) (hdeg : F.natDegree = Q*d)
    (ho : Odd Q) (ζ : K) (hζ : IsPrimitiveRoot ζ Q) (t : K) (ht : F.IsRoot t)
    (target : DenseMaskRow K u) (r : ℕ) (j : K[X]) (hj : j.eval t ≠ 0)
    (hTarget : φ target = C (F.derivative.eval t ^ r / j.eval t) * j * (X-C t)^r) :
    NormalizedAux F Q d ζ t target r := by
  classical
  have hNZ := formula_ne_zero target hs t ht r j hj hTarget
  have hder := stripRootDerivative F hs t ht
  obtain ⟨E',hfin,hI,cols,den,_,_,_,hn⟩ := FiniteExtensionNorm.exists_actual_norm
    F (φ target) (1:K[X]) (Fact.out : Nat.Prime Q) t ht hder one_ne_zero
  let e := algebraMap K E'
  let F' := F.map e
  let target' := mapWord e target
  let _ : Fact (Irreducible (coverKummerPolynomial F' Q)) := ⟨hI⟩
  let _ : FiniteDimensional (RatFunc E') (CoverFunctionField F' Q) := (AdjoinRoot.powerBasis hI.ne_zero).finite
  have hzE := hζ.map_of_injective e.injective
  let _ : IsGalois (RatFunc E') (CoverFunctionField F' Q) :=
    (coverKummer_galois_degree F' (Nat.succ_ne_zero n) hI (e ζ) hzE).1
  have hdE : F'.natDegree = Q*d := by rw [show F' = F.map e from rfl,natDegree_map_eq_of_injective e.injective,hdeg]
  let D := normalizedKummerInfinityData F' Q d (hm.map e) hdE hzE.neZero'.out (e ζ) hzE
  have htE : F'.IsRoot (e t) := by change (F.map e).eval (e t) = 0; rw [eval_map_apply,ht,map_zero]
  have hsE : F'.Separable := hs.map
  let a₀ := FiniteExtensionNorm.quotient F' cols den
  have hnE : Algebra.norm (RatFunc E') a₀ = algebraMap E'[X] (RatFunc E') (φ target') := by
    rw [show Algebra.norm (RatFunc E') a₀ = _ from hn,Polynomial.map_one,map_one,div_one]
    rw [show φ target' = (φ target).map e from word_polynomial e target]
  have hNZ' : φ target' ≠ 0 := by
    rw [show φ target' = (φ target).map e from word_polynomial e target]
    exact (Polynomial.map_ne_zero_iff e.injective).mpr hNZ
  have hNZ₀ : a₀ ≠ 0 := Algebra.norm_ne_zero_iff.mp (by
    rw [hnE]
    exact RatFunc.algebraMap_ne_zero hNZ')
  let a := Units.mk0 a₀ hNZ₀
  have hReg := mapped_formula_regular e target hs t ht r j hj hTarget
  obtain ⟨v,hv,hvN,hvr⟩ := normalized_unit D hsE (e t) htE ho target' r hReg a hnE
  have hY : branchFieldMap F' Q (e t) (branchRootProof F' Q (e t) htE)
      (branchY F' Q (e t) (branchRootProof F' Q (e t) htE)) =
        coverBranchCoordinate (F := F') (q := Q) := by
    rw [coverMarkFieldMap_on_chart,coverChartMap_y]
    rfl
  exact ⟨E',hfin,hI,D,rfl,rfl,htE,a,v,hnE,by simpa only [hY] using hv,hvN,hReg.1,hReg.2,hvr⟩

/-- Over some finite coefficient extension, the literal issued
polynomial has a genuine norm witness, whose own selected unit is
regular and has norm residue one. This is not a scheduled-field
availability claim until its actual reached divisor is admitted. -/
theorem exists_normalized_aux (hm : F.Monic) (hs : F.Separable) (hdeg : F.natDegree = Q*d)
    (ho : Odd Q) (ζ : K) (hζ : IsPrimitiveRoot ζ Q) (t : K) (ht : F.IsRoot t)
    (f : DenseMaskRow K s) (g target : DenseMaskRow K u) (hf : φ f = F)
    (r : ℕ) (k : K) (j : K[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hOrbit : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target) :
    ∃ (E' : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K E' ∧
      let e := algebraMap K E'
      let F' := F.map e
      let target' := mapWord e target
      let T := algebraMap E'[X] (RatFunc E') (φ target')
      ∃ (hI : Irreducible (coverKummerPolynomial F' Q)),
        let _ : Fact (Irreducible (coverKummerPolynomial F' Q)) := ⟨hI⟩
        ∃ (D : SplitKummerInfinityData F' Q d) (htE : F'.IsRoot (e t)),
          D.zeta = e ζ ∧
          ∃ (a : (CoverFunctionField F' Q)ˣ)
            (v : (BranchRing F' Q (e t) (branchRootProof F' Q (e t) htE))ˣ),
            let v₀ := branchFieldMap F' Q (e t) (branchRootProof F' Q (e t) htE) v
            let N := branchNormUnitPart F' T (r : ℤ)
            Algebra.norm (RatFunc E') (a : CoverFunctionField F' Q) = T ∧
            (a : CoverFunctionField F' Q) = v₀ * (coverBranchCoordinate (F := F') (q := Q))^(r : ℤ) ∧
            Algebra.norm (RatFunc E') v₀ = N ∧
            N.denom.eval (e t) ≠ 0 ∧ N.num.eval (e t) / N.denom.eval (e t) = 1 ∧
            localResidue (branchEval F' Q (e t) (branchRootProof F' Q (e t) htE))
              (v : BranchRing F' Q (e t) _) ^ Q = 1 := by
  obtain ⟨E',hfin,hI,D,hζE,_,htE,a,v,hn,hv,hvN,hdom,hreg,hres⟩ :=
    exists_normalized_formula hm hs hdeg ho ζ hζ t ht target r j hj
      (read_formula f g target hf t r k j hk hj hOrbit hRead)
  exact ⟨E',hfin,hI,D,htE,hζE,a,v,hn,hv,hvN,hdom,hreg,hres⟩

end AuxiliaryExists

section Descent
variable {p : ℕ} [Fact p.Prime] {K E : Type} [Field K] [Fintype K] [DecidableEq K]
variable [Field E] [Finite E] [DecidableEq E]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E]
variable [IsScalarTower (ZMod p) K E]
variable {F : K[X]} {n d s u : ℕ} [Fact (Nat.Prime (n+1))]
local notation "Q" => (n+1)
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F' Q
local notation "Lₖ" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F' Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (P : (ZMod p)[X]) (hBase : P.map (algebraMap (ZMod p) K) = F) (hsp : P.Splits)
variable (z : K) (hz : algebraMap K E z = D.zeta)
variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
variable (hq : ((n+1 : ℕ) : E) ≠ 0)
omit [Fintype K] [Finite E] [DecidableEq K] [DecidableEq E] in
theorem lift_separable (h : F.Separable) : (F.map (algebraMap K E)).Separable := h.map
local notation "hs'" => lift_separable (E := E) hs
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "sigma" => coverKummerGenerator F' Q D.zeta D.zeta_pow_eq_one

include ht in
omit [Fintype K] [Finite E] [DecidableEq K] [DecidableEq E] in
private theorem root_mapped : (F.map (algebraMap K E)).IsRoot (algebraMap K E t) := by
  change (F.map (algebraMap K E)).eval (algebraMap K E t) = 0
  rw [eval_map_apply,ht,map_zero]

include hBase hsp z hz hs ht hq in
omit [DecidableEq K] in
/-- Descend an auxiliary norm of the exact emitted target using its
already authenticated selected regular quotient. The transported live
and fixed dividend and its orbit divisor remain separate inputs. -/
theorem descend_normalized (hd : 0 < d) (ho : Odd Q) (ell : ℕ) (hell : 2 ≤ ell)
    (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q ell)
    (target : DenseMaskRow K u) (r : ℕ)
    (hReg : let N := branchNormUnitPart (F.map (algebraMap K E)) (algebraMap E[X] (RatFunc E) (φ (mapWord e target))) (r : ℤ)
      N.denom.eval (e t) ≠ 0 ∧ N.num.eval (e t) / N.denom.eval (e t) = 1)
    (U : V) (hU : DivisorFrobenius.action D hq (Separable.squarefree hs') U = U)
    (live : MountedOwnerLive.LiveAt D (terminalInfinitySeed D) (ell-2) U)
    (a b : Lˣ)
    (ha : Algebra.norm (RatFunc E) (a : L) = algebraMap E[X] (RatFunc E) (φ (mapWord e target)))
    (hb : (b : L) = algebraMap (RatFunc E) L (algebraMap E[X] (RatFunc E) (φ (mapWord e target))))
    (hOrbit : postNormPrefix D U Q = divisor b) :
    ∃ (x : IssuedLevelPair.numerator D ell) (v : Lˣ) (aK : Lₖˣ),
      U = lam x.val.1 + divisor a ∧
      coverMap (E := E) F Q (aK : Lₖ) = (a : L) * (v : L) / sigma (v : L) ∧
      Algebra.norm (RatFunc K) (aK : Lₖ) = algebraMap K[X] (RatFunc K) (φ target) := by
  let htE : (F').IsRoot (e t) := root_mapped (E := E) t ht
  let G := algebraMap K[X] (RatFunc K) (φ target)
  let G' := algebraMap E[X] (RatFunc E) (φ (mapWord e target))
  have hRat : ratMap e G = G' := by
    change ratMap e (algebraMap K[X] (RatFunc K) (φ target)) =
      algebraMap E[X] (RatFunc E) (φ (mapWord e target))
    rw [ratMap_polynomial,word_polynomial]
  obtain ⟨u,hu,huN,_⟩ := normalized_unit D hs' (e t) htE ho (mapWord e target) r hReg a ha
  obtain ⟨x,hx,hEdge,_⟩ := IssuedLevelPair.admit_norm D hs' ell hell (e t) htE U live G' a b ha hb hOrbit
  have he : U = lam x.val.1 + divisor a := by rw [hx]; exact hEdge
  -- Align the already admitted literal level with the window caller's 1-based index.
  have hCall {l : ℕ} (hl : 2 ≤ l)
      (hW : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q l)
      (y : IssuedLevelPair.numerator D l) (hy : U = lam y.val.1 + divisor a) :
      ∃ (v : Lˣ) (aK : Lₖˣ),
        coverMap (E := E) F Q (aK : Lₖ) = (a : L) * (v : L) / sigma (v : L) ∧
        Algebra.norm (RatFunc K) (aK : Lₖ) = G := by
    cases l with
    | zero => omega
    | succ k₁ =>
      let N := branchNormUnitPart F' G' (r : ℤ)
      obtain ⟨_,v,aK,_,hv,hNk⟩ := IssuedWindowNorm.norm_at_window P hBase D hq hs'
        (TwistedLevelPair.tame_unit hq) hsp z hz t htE hd k₁ hW y U hU a hy
        (r : ℤ) u hu G (ha.trans hRat.symm) N huN hReg.1 hReg.2
      exact ⟨v,aK,hv,hNk⟩
  obtain ⟨v,aK,hv,hNk⟩ := hCall hell hsize x he
  exact ⟨x,v,aK,he,hv,hNk⟩

include hBase hsp z hz hs ht hq in
/-- On one admitted reached owner, descend the same auxiliary norm
word normalized at the literal selected power. The transported live
and fixed dividend and its orbit divisor remain separate inputs. -/
theorem descend_received (hd : 0 < d) (ho : Odd Q) (ell : ℕ) (hell : 2 ≤ ell)
    (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q ell)
    (f : DenseMaskRow K s) (g target : DenseMaskRow K u) (hf : φ f = F)
    (r : ℕ) (k : K) (j : K[X]) (hk : k ≠ 0) (hj : j.eval t ≠ 0)
    (hRaw : φ g = C k*j*(X-C t)^r)
    (hRead : readRoundedHasseTarget f g t r = some target)
    (U : V) (hU : DivisorFrobenius.action D hq (Separable.squarefree hs') U = U)
    (live : MountedOwnerLive.LiveAt D (terminalInfinitySeed D) (ell-2) U)
    (a b : Lˣ)
    (ha : Algebra.norm (RatFunc E) (a : L) = algebraMap E[X] (RatFunc E) (φ (mapWord e target)))
    (hb : (b : L) = algebraMap (RatFunc E) L (algebraMap E[X] (RatFunc E) (φ (mapWord e target))))
    (hOrbit : postNormPrefix D U Q = divisor b) :
    ∃ (x : IssuedLevelPair.numerator D ell) (v : Lˣ) (aK : Lₖˣ),
      U = lam x.val.1 + divisor a ∧
      coverMap (E := E) F Q (aK : Lₖ) = (a : L) * (v : L) / sigma (v : L) ∧
      Algebra.norm (RatFunc K) (aK : Lₖ) = algebraMap K[X] (RatFunc K) (φ target) := by
  have hReg := mapped_read_regular e f g target hf hs t ht r k j hk hj hRaw hRead
  exact descend_normalized D P hBase hsp z hz hs t ht hq hd ho ell hell hsize target r hReg
    U hU live a b ha hb hOrbit

end Descent

end
end PrimeFieldFactorization.RiemannRoch.ReachedWindowNorm
