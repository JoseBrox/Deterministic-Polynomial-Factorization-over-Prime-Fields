module

public import FactorizationAlgebra.RetainedExecutableWorkingField
public import FactorizationAlgebra.RetainedMarkedPullback
public import FactorizationAlgebra.RetainedFactorFreeFinite

/-! Obtain valuations from the original authenticated effective ideal,
not from an independent divisor label vector. Hasse coefficients avoid
ordinary-derivative failure in small characteristic. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d w v : ℕ}

local notation "poly" => denseCertificatePolynomial

def denseMarkedHasse (a : DenseMaskRow K w) (t : K) (k : ℕ) : K :=
  ∑ j : Fin w, a j * (Nat.choose j.val k : K) * t ^ (j.val-k)

omit [DecidableEq K] in
theorem denseMarkedHasse_exact (a : DenseMaskRow K w) (t : K) (k : ℕ) :
    denseMarkedHasse a t k = ((poly a).taylor t).coeff k := by
  rw [taylor_coeff]
  simp only [denseMarkedHasse,denseCertificatePolynomial,map_sum,hasseDeriv_monomial,
    eval_finsetSum,eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq K] in
private theorem markTaylor_order (p : K[X]) (hp : p ≠ 0) (t : K) :
    (p.taylor t).natTrailingDegree = p.rootMultiplicity t := by
  obtain ⟨g,hg,hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp t
  have he : g.eval t ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
  have hg0 : g.taylor t ≠ 0 := fun h => he (by
    have := congrArg (fun z : K[X] => z.coeff 0) h
    simpa only [taylor_coeff_zero,coeff_zero] using this)
  have ht0 : (g.taylor t).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (by simpa only [taylor_coeff_zero] using he))
  conv_lhs => rw [hg]
  rw [taylor_mul,taylor_pow,taylor_X_sub_C,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hg0,
    natTrailingDegree_X_pow,ht0,add_zero]

omit [DecidableEq K] in
private theorem denseMarkedHasse_first (a : DenseMaskRow K w) (t : K)
    (ha : poly a ≠ 0) :
    (poly a).rootMultiplicity t < w ∧
    denseMarkedHasse a t ((poly a).rootMultiplicity t) ≠ 0 ∧
    ∀ k, denseMarkedHasse a t k ≠ 0 → (poly a).rootMultiplicity t ≤ k := by
  let p := (poly a).taylor t
  have hp : p ≠ 0 := (taylor_eq_zero _ _).not.mpr ha
  have he := markTaylor_order (poly a) ha t
  have ht : p.natTrailingDegree < w := by
    by_contra! h
    apply (coeff_natTrailingDegree_ne_zero.mpr hp)
    apply coeff_eq_zero_of_natDegree_lt
    rw [show p.natDegree = (poly a).natDegree from natDegree_taylor _ _]
    by_contra! hk
    have H := denseCertificatePolynomial_coeff a (poly a).natDegree
    rw [coeff_natDegree] at H
    exact (leadingCoeff_ne_zero.mpr ha) (H.trans
      (by simp [denseCertificateRead,show ¬(poly a).natDegree < w by omega]))
  refine ⟨he ▸ ht,?_,?_⟩
  · rw [denseMarkedHasse_exact,← he]
    exact coeff_natTrailingDegree_ne_zero.mpr hp
  · intro k hk
    rw [denseMarkedHasse_exact] at hk
    exact he ▸ natTrailingDegree_le_of_ne_zero hk

section ActualOrder
variable [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "Y" => coverBranchCoordinate (F := F) (q := q)
local notation "cp" => coverPolynomial F q

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "p₀" => markedAffineCenter (q := q) hsep t ht
local notation "val₀" => (HeightOneSpectrum.valuation L p₀)

omit [DecidableEq K] in
private theorem valuationLinear : val₀ (cp (X-C t)) = exp (-(q : ℤ)) := by
  have h := coverAffinePrincipalCoeff_value F q (cp (X-C t))
    (basePolynomial_map_ne_zero (X_sub_C_ne_zero t)) p₀
  change exp (-coverAffinePrincipalCoeff F q (cp (X-C t)) p₀) = _ at h
  rw [show coverAffinePrincipalCoeff F q (cp (X-C t)) p₀ = (q : ℤ) from
    markedLinear_global_order hsep t ht] at h
  exact h.symm

omit [DecidableEq K] in
private theorem valuationBasePoly (p : K[X]) (hp : p ≠ 0) :
    val₀ (cp p) = exp (-((q : ℤ) * (p.rootMultiplicity t : ℤ))) := by
  let κ : K[X] →+* L := (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))
  obtain ⟨g,hg,hnot⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp t
  have hg' : algebraMap K[X] B g ∉ (p₀).asIdeal := by
    change g ∉ (p₀).asIdeal.under K[X]
    rw [markedAffineCenter_under]
    exact fun h => hnot (Ideal.mem_span_singleton.mp h)
  have hu : val₀ (cp g) = 1 := by
    change val₀ (algebraMap K[X] L g) = 1
    rw [IsScalarTower.algebraMap_apply K[X] B L]
    exact ((p₀).valuation_eq_one_iff_notMem (K := L)).mpr hg'
  change val₀ (κ p) = _
  conv_lhs => rw [hg]
  rw [map_mul,map_pow,map_mul,map_pow]
  change val₀ (cp (X-C t)) ^ p.rootMultiplicity t * val₀ (cp g) = _
  rw [hu,mul_one]
  rw [valuationLinear hsep t ht,← exp_nsmul,nsmul_eq_mul]
  congr 1
  ring

omit [DecidableEq K] in
private theorem valuationY : val₀ (Y : L) = exp (-1 : ℤ) := by
  rw [show val₀ (Y : L) = stripMarkValuation F q hsep t ht Y from
    branchGlobalValuation_eq_strip F q hsep t ht Y]
  unfold coverBranchCoordinate
  simpa only [coverChartMap_y] using stripMarkValuation_y F q hsep t ht

noncomputable def markedTermOrder (a : Fin q → K[X]) (t : K) (i : Fin q) : ℕ :=
  q * (a i).rootMultiplicity t + i.val

omit [DecidableEq K] in
private theorem valuationTerm (a : Fin q → K[X]) (i : Fin q) (ha : a i ≠ 0) :
    val₀ (cp (a i) * (Y : L) ^ i.val) = exp (-(markedTermOrder a t i : ℤ)) := by
  rw [map_mul,map_pow,valuationBasePoly hsep t ht _ ha,valuationY hsep t ht,
    ← exp_nsmul,← exp_add,nsmul_eq_mul]
  simp only [markedTermOrder,Nat.cast_add,Nat.cast_mul]
  congr 1
  ring

omit [DecidableEq K] [NeZero q] in
private theorem markedTermOrder_inj (a : Fin q → K[X]) :
    Function.Injective (markedTermOrder a t) := by
  intro i j h
  apply Fin.ext
  have H := congrArg (fun n : ℕ => n % q) h
  simpa [markedTermOrder,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using H

/-- Distinct Y indices have disjoint congruence classes of orders.
Thus no cancellation changes the smallest nonzero summand order. -/
theorem affineRows_marked_min (a : Fin q → K[X]) (ha : ∃ i, a i ≠ 0) :
    ∃ i, a i ≠ 0 ∧ (∀ j, a j ≠ 0 → markedTermOrder a t i ≤ markedTermOrder a t j) ∧
      val₀ (coverNumerator F q a) = exp (-(markedTermOrder a t i : ℤ)) := by
  let s := (Finset.univ : Finset (Fin q)).filter fun i => a i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s (markedTermOrder a t) hs
  have hin : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨i,hin,fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),?_⟩
  change val₀ (∑ j, cp (a j) * (Y : L)^j.val) = _
  rw [← valuationTerm hsep t ht a i hin]
  apply Valuation.map_sum_eq_of_lt _ (Finset.mem_univ i)
  intro j hj
  have hji := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
  rw [valuationTerm hsep t ht a i hin]
  by_cases haj : a j = 0
  · simp [haj,coverPolynomial]
  · rw [valuationTerm hsep t ht a j haj,exp_lt_exp]
    have hd := (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haj⟩)).lt_of_ne
      ((markedTermOrder_inj t a).ne hji.symm)
    exact neg_lt_neg (by exact_mod_cast hd)

omit [DecidableEq K] [NeZero q] in
/-- If every basis generator belonged to the next higher prime power,
the entire genuine effective ideal would. The attained-order witness
rules that out, so some literal basis generator attains the order. -/
theorem effectiveAffineBasis_attains (e : P →₀ ℕ) (p : P)
    (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal e))) :
    ∃ j, p.valuation L (algebraMap B L (b j : B)) = exp (-(e p : ℤ)) := by
  let J := (p.asIdeal ^ (e p+1)).restrictScalars K[X]
  obtain ⟨x,hx,hx0,horder⟩ := effectiveAffineIdeal_attains_order e p
  let x' : ↥(affineIdealModule (effectiveAffineIdeal e)) := ⟨x,hx⟩
  have hb (j : Fin q) : p.valuation L (algebraMap B L (b j : B)) ≤ exp (-(e p : ℤ)) :=
    (effectiveAffineIdeal_mem_iff_valuations e (b j : B)).mp (b j).property p
  by_contra! h
  have hm (j : Fin q) : (b j : B) ∈ J := by
    change (b j : B) ∈ p.asIdeal^(e p+1)
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    have hl := (hb j).lt_of_ne (h j)
    by_cases hz : (b j : B) = 0
    · simp [hz]
    · have hbn := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hz
      rw [← coverAffinePrincipalCoeff_value F q _ hbn p,exp_lt_exp] at hl
      rw [← coverAffinePrincipalCoeff_value F q _ hbn p,exp_le_exp]
      omega
  have hJ : x ∈ J := by
    let i := (affineIdealModule (effectiveAffineIdeal e)).subtype
    have H := congrArg (fun z => i z) (b.sum_repr x')
    change i (∑ j, b.repr x' j • b j) = x at H
    rw [← H,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem J _ (hm j)
  change x ∈ p.asIdeal^(e p+1) at hJ
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := L),
    ← coverAffinePrincipalCoeff_value F q _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hx0) p,
    horder,exp_le_exp] at hJ
  omega

variable {ζ : K} (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0)

/-- At the original ramified mark the effective coefficient is the
minimum over the represented matrix's nonzero Taylor/Y terms. This
uses neither a prime/fibre list nor a supplied valuation mask. -/
theorem originalBasis_marked_min (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal e)))
    (A : Fin q → Fin q → DenseMaskRow K w)
    (hA : denseCertificateMatrix A = affineIdealMatrix ζ hz hq hsep.squarefree b) :
    let a (j : Fin q) (i : Fin q) := poly (A i j)
    (∀ i j, a j i ≠ 0 → e p₀ ≤ markedTermOrder (a j) t i) ∧
    ∃ i j, a j i ≠ 0 ∧ e p₀ = markedTermOrder (a j) t i := by
  dsimp only
  let a (j : Fin q) (i : Fin q) := poly (A i j)
  have he (j : Fin q) :
      coverNumerator F q (a j) = algebraMap B L (b j : B) := by
    rw [← affineMonomialRows_value ζ hz hq hsep.squarefree (b j : B)]
    congr 1
    funext i
    have H := congrFun (congrFun hA i) j
    rw [affineIdealMatrix,LinearMap.toMatrix_apply] at H
    exact H
  have hn (j : Fin q) : ∃ i, a j i ≠ 0 := by
    by_contra! h
    have H : coverNumerator F q (a j) = 0 := by simp [coverNumerator,h,coverPolynomial]
    have h0 := (map_eq_zero_iff _ (IsFractionRing.injective B L)).mp ((he j).symm.trans H)
    exact b.ne_zero j (Subtype.ext h0)
  have H (j : Fin q) := affineRows_marked_min hsep t ht (a j) (hn j)
  choose i hi hmin hv using H
  have hlo (j : Fin q) : e p₀ ≤ markedTermOrder (a j) t (i j) := by
    have hh := (effectiveAffineIdeal_mem_iff_valuations e (b j : B)).mp (b j).property p₀
    rw [← he j,hv j,exp_le_exp] at hh
    exact_mod_cast (neg_le_neg_iff.mp hh)
  refine ⟨fun i j hi => (hlo j).trans (hmin j i hi),?_⟩
  obtain ⟨j,hj⟩ := effectiveAffineBasis_attains e p₀ b
  rw [← he j,hv j] at hj
  refine ⟨i j,j,hi j,?_⟩
  exact_mod_cast neg_injective (exp_injective hj.symm)

end ActualOrder

section NativeOrder
variable [NeZero q]

/-- Search the entire represented rectangle ordered by q·k+i.
For each weight any nonzero basis-column Hasse coefficient witnesses
that it is a candidate. The mathematical guarantee supplies a hit. -/
def denseMarkedWeightCandidates (A : Fin q → Fin q → DenseMaskRow K w) (t : K) :
    Finset ℕ :=
  (Finset.range (q*w)).filter fun n =>
    ∃ j : Fin q, denseMarkedHasse (A ⟨n % q,Nat.mod_lt _ (NeZero.pos q)⟩ j) t (n/q) ≠ 0

def denseMarkedOrder (A : Fin q → Fin q → DenseMaskRow K w) (t : K) : ℕ :=
  ((denseMarkedWeightCandidates A t).inf (fun n => (n : WithTop ℕ))).untopD 0

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

/-- The order actually computed from dense columns at a genuine
ramified mark is the exponent of the original effective ideal. -/
theorem denseMarkedOrder_exact (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    {ζ : K} (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0)
    (e : P →₀ ℕ) (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal e)))
    (A : Fin q → Fin q → DenseMaskRow K w)
    (hA : denseCertificateMatrix A = affineIdealMatrix ζ hz hq hsep.squarefree b) :
    denseMarkedOrder A t = e (markedAffineCenter hsep t ht) := by
  let m := e (markedAffineCenter hsep t ht)
  obtain ⟨hlo,⟨i,j,hij,he⟩⟩ := originalBasis_marked_min hsep t ht hz hq e b A hA
  dsimp only at hlo hij he
  have hm : m ∈ denseMarkedWeightCandidates A t := by
    have H := denseMarkedHasse_first (A i j) t hij
    let k := (poly (A i j)).rootMultiplicity t
    change m = q*k+i.val at he
    have hq0 := NeZero.pos q
    have heM : (q*k+i.val) % q = i.val := by
      simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
    have heD : (q*k+i.val) / q = k := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hq0,Nat.div_eq_of_lt i.isLt,zero_add]
    rw [denseMarkedWeightCandidates,Finset.mem_filter,Finset.mem_range,he,heD]
    constructor
    · have hkw : k+1 ≤ w := by exact H.1
      calc
        q*k+i.val < q*k+q := Nat.add_lt_add_left i.isLt _
        _ = q*(k+1) := by rw [Nat.mul_succ]
        _ ≤ q*w := Nat.mul_le_mul_left _ hkw
    · refine ⟨j,?_⟩
      have hi : (⟨(q*k+i.val)%q,Nat.mod_lt _ hq0⟩ : Fin q) = i := Fin.ext heM
      rw [hi]
      exact H.2.1
  have hLower (n : ℕ) (hn : n ∈ denseMarkedWeightCandidates A t) : m ≤ n := by
    let i : Fin q := ⟨n % q,Nat.mod_lt _ (NeZero.pos q)⟩
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hn).2
    have hOn : poly (A i j) ≠ 0 := by
      intro hz
      exact hj (by rw [denseMarkedHasse_exact,hz,map_zero,coeff_zero])
    have hk := (denseMarkedHasse_first (A i j) t hOn).2.2 (n/q) hj
    have hi := hlo i j hOn
    change m ≤ q*(poly (A i j)).rootMultiplicity t+i.val at hi
    calc
      m ≤ q*(poly (A i j)).rootMultiplicity t+i.val := hi
      _ ≤ q*(n/q)+i.val := Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
      _ = n := by
        change q*(n/q)+n%q = n
        rw [Nat.add_comm,Nat.mod_add_div]
  unfold denseMarkedOrder
  have hI : (denseMarkedWeightCandidates A t).inf (fun n => (n : WithTop ℕ)) = (m : WithTop ℕ) :=
    le_antisymm (Finset.inf_le hm) (Finset.le_inf fun n hn => by exact_mod_cast hLower n hn)
  rw [hI]
  rfl

/-- On the selected solver's original input the computed order is
literally the finite coefficient used for that mark's valuation label. -/
theorem denseMarkedOrder_from_level (D : SplitKummerInfinityData F q d)
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hsep : F.Separable)
    (a : RetainedFactorFreeLevel K q) (Div Tgt : SplitCoverDivisor F q)
    (auth : RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree a Div Tgt)
    (t : K) (ht : F.IsRoot t) :
    (denseMarkedOrder a.affine.finiteBasis t : ℤ) = branchS2DivisorCoeff F q hsep Div t ht := by
  obtain ⟨e,b,hb,he⟩ := auth.eBasis
  rw [denseMarkedOrder_exact hsep t ht hz hq e b a.affine.finiteBasis hb]
  exact (he _).symm

end NativeOrder

section NativeMasks
variable [Fintype K] [NeZero q]

def denseMarkedEval (f : DenseMaskRow K v) (t : K) : K :=
  ∑ i : Fin v, f i * t^i.val

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem denseMarkedEval_exact (f : DenseMaskRow K v) (t : K) :
    denseMarkedEval f t = (poly f).eval t := by
  simp [denseMarkedEval,denseCertificatePolynomial,eval_finsetSum,eval_monomial]

def denseMarkedLinear (t : K) : DenseMaskRow K v :=
  denseMaskFreeze fun i => if i.val = 1 then 1 else if i.val = 0 then -t else 0

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem denseMarkedLinear_exact (hv : 1 < v) (t : K) :
    poly (denseMarkedLinear (v := v) t) = X-C t := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_sub,coeff_X,coeff_C]
  by_cases hj : j < v
  · rcases eq_or_ne j 1 with rfl | hj1
    · simp [denseCertificateRead,hj,denseMarkedLinear]
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp [denseCertificateRead,hj,denseMarkedLinear]
      · simp [denseCertificateRead,hj,denseMarkedLinear,hj1,hj0]
  · have h1 : j ≠ 1 := by omega
    have h0 : j ≠ 0 := by omega
    simp [denseCertificateRead,hj,h1,h0]

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem markMask_sub_exact (a b : DenseMaskRow K v) :
    poly (denseMarkSub a b) = poly a - poly b := by
  ext j
  rw [coeff_sub]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hj : j < v <;> simp [denseMarkSub,denseCertificateRead,hj]

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem markMask_one_exact (hv : 0 < v) :
    poly (denseMarkConst (K := K) (w := v) 1) = 1 := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_one]
  by_cases hj : j < v
  · simp [denseMarkConst,denseCertificateRead,hj]
  · simp [denseCertificateRead,hj,show j ≠ 0 by omega]

/-- Boolean equality to one given mark, over the original mark
quotient. Coefficient arithmetic is fully dense. -/
def denseSingleMarkMask (f : DenseMaskRow K v) (t : K) : DenseMaskRow K v :=
  denseMarkSub (denseMarkConst 1) (denseMarkPow f (denseMarkedLinear t) (Fintype.card K-1))

omit [NeZero q] in
private theorem denseSingleMarkMask_exact (f : DenseMaskRow K v) (hf : poly f = F)
    (hm : F.Monic) (hv : 1 < v) (t : K) :
    AdjoinRoot.mk F (poly (denseSingleMarkMask f t)) = valuationBucketMask F (X-C t) := by
  rw [denseSingleMarkMask,markMask_sub_exact,markMask_one_exact (by omega),map_sub,map_one,
    denseMarkPow_exact hf hm,denseMarkedLinear_exact hv,valuationBucketMask]

/-- Exact executable reference: scan the finite working field, keep
actual original roots, and bucket each by the actual ideal order.
This does not use a supplied valuation vector; it is not a fast
root search or a fast mask-production algorithm. -/
def denseOriginalValuationMasks (f : DenseMaskRow K v)
    (A : Fin q → Fin q → DenseMaskRow K w) (j : Fin q) : DenseMaskRow K v :=
  let bucket := (Finset.univ : Finset K).filter fun t =>
    denseMarkedEval f t = 0 ∧ denseMarkedOrder A t % q = j.val
  denseMaskFreeze fun i => ∑ t ∈ bucket, denseSingleMarkMask f t i

private theorem poly_dense_bucket_sum (s : Finset K) (f : DenseMaskRow K v) :
    poly (denseMaskFreeze fun i => ∑ t ∈ s, denseSingleMarkMask f t i) =
      ∑ t ∈ s, poly (denseSingleMarkMask f t) := by
  ext i
  rw [finsetSum_coeff]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hi : i < v <;> simp [denseCertificateRead,hi]

/-- Exact specialization of the computed packet, with no supplied
enumeration of roots and no valuation-mask authentication premise. -/
theorem denseOriginalValuationMasks_exact (f : DenseMaskRow K v) (hf : poly f = F)
    (hm : F.Monic) (hv : 1 < v) (A : Fin q → Fin q → DenseMaskRow K w)
    (t : K) (ht : F.IsRoot t) (j : Fin q) :
    markSpecialization F t ht (AdjoinRoot.mk F (poly (denseOriginalValuationMasks f A j))) =
      if denseMarkedOrder A t % q = j.val then 1 else 0 := by
  unfold denseOriginalValuationMasks
  rw [poly_dense_bucket_sum,map_sum,map_sum]
  simp only [denseSingleMarkMask_exact f hf hm hv,valuationBucketMask_eval]
  let s := (Finset.univ : Finset K).filter fun x =>
    denseMarkedEval f x = 0 ∧ denseMarkedOrder A x % q = j.val
  change (∑ x ∈ s, if (X-C x).eval t = 0 then (1 : K) else 0) = _
  have hx (x : K) : (X-C x).eval t = 0 ↔ t = x := by simp [sub_eq_zero]
  simp_rw [hx]
  have hmem : t ∈ s ↔ denseMarkedOrder A t % q = j.val := by
    simp [s,denseMarkedEval_exact,hf,IsRoot.def.mp ht]
  by_cases he : denseMarkedOrder A t % q = j.val
  · rw [ite_eq_left he,Finset.sum_eq_single_of_mem t (hmem.mpr he)]
    · simp
    · intro x _ hxt
      simp [Ne.symm hxt]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro x hxm
    have hxt : t ≠ x := fun h => he (hmem.mp (h ▸ hxm))
    exact ite_eq_right hxt

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Automatically generated masks satisfy the exact valuation input
contract of the existing selected-state caller. -/
theorem denseOriginalValuationMasks_from_level
    (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hsep : F.Separable) (f : DenseMaskRow K v) (hf : poly f = F) (hv : 1 < v)
    (a : RetainedFactorFreeLevel K q) (Div Tgt : SplitCoverDivisor F q)
    (auth : RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree a Div Tgt)
    (t : K) (ht : F.IsRoot t) (j : Fin q) :
    markSpecialization F t ht
      (AdjoinRoot.mk F (poly (denseOriginalValuationMasks f a.affine.finiteBasis j))) =
      if j.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0 := by
  rw [denseOriginalValuationMasks_exact f hf D.monic hv,
    ← denseMarkedOrder_from_level D hz hq hsep a Div Tgt auth t ht,
    Int.cast_natCast,ZMod.val_natCast]
  by_cases h : j.val = denseMarkedOrder a.affine.finiteBasis t % q <;> simp [h,eq_comm]

end NativeMasks

/-- Specialize the actual native reader/runner with automatically
computed masks from the selected level's original dense basis. The
root port is still explicit; the field scan is a finite reference. -/
def runNativeWorkingFactorAutoMasks {p n : ℕ} [Fact (Nat.Prime p)]
    {M : ExecutableWorking.Modulus p n} [NeZero q] (s : ℕ)
    (ζ : ExecutableWorking.E M) (f : Fin v → ExecutableWorking.E M)
    (A : ℕ → RetainedFactorFreeLevel (ExecutableWorking.E M) q) (N : ℕ)
    (port : RetainedScalarRootPort (ExecutableWorking.E M) q) :=
  ExecutableWorking.runNativeWorkingFactor s ζ f A N port
    (fun t => denseOriginalValuationMasks f (A t).affine.finiteBasis)

end PrimeFieldFactorization.RiemannRoch
