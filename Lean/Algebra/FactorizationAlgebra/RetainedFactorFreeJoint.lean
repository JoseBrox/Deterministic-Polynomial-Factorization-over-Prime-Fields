module

public import FactorizationAlgebra.RetainedFactorFreeFinite

/-! Native projected kernel for the literal cross equations of the
factor-free retained S2 test, with optional simultaneous infinity rows. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {q n t u v r e : ℕ}

abbrev CrossVars (q n t : ℕ) := (Fin q × Fin n) ⊕ (Fin q × (Fin q × Fin t))
abbrev CrossRows (q r e : ℕ) := (Fin q × (Fin q × Fin r)) ⊕ Fin e
abbrev crossSize (q n t r e : ℕ) := (q*n+q*(q*t))+(q*(q*r)+e)

def crossColIndex (q n t r e : ℕ) : CrossVars q n t ⊕ Fin (q*(q*r)+e) ≃ Fin (crossSize q n t r e) :=
  ((Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv)

def crossRowIndex (q n t r e : ℕ) : CrossRows q r e ⊕ Fin (q*n+q*(q*t)) ≃ Fin (crossSize q n t r e) :=
  ((Equiv.sumCongr ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv).trans finAddFlip

/-- The jth finite block reads the common x and only its own witness z_j.
Every infinity row reads just the original numerator. -/
def crossJointEntry (L : Fin q → Fin q → Fin q → Fin u → K) (M : Fin q → Fin q → Fin v → K)
    (J : Fin e → Fin q × Fin n → K) : CrossRows q r e → CrossVars q n t → K
  | .inl (j,i,k), .inl (a,h) => affineModularShift (L j i a) h.val k.val
  | .inl (j,i,k), .inr (j',a,h) => if j=j' then -affineModularShift (M i a) h.val k.val else 0
  | .inr r, .inl a => J r a
  | .inr _, .inr _ => 0

def crossJointMatrix (L : Fin q → Fin q → Fin q → Fin u → K) (M : Fin q → Fin q → Fin v → K)
    (J : Fin e → Fin q × Fin n → K) : Matrix (Fin (crossSize q n t r e)) (Fin (crossSize q n t r e)) K :=
  fun i j => match (crossRowIndex q n t r e).symm i, (crossColIndex q n t r e).symm j with
  | .inl a,.inl b => crossJointEntry L M J a b
  | _,_ => 0

private theorem crossJointMatrix_kernel (L : Fin q → Fin q → Fin q → Fin u → K)
    (M : Fin q → Fin q → Fin v → K) (J : Fin e → Fin q × Fin n → K)
    (z : Fin (crossSize q n t r e) → K) :
    (crossJointMatrix L M J).mulVec z = 0 ↔
      ∀ a : CrossRows q r e, ∑ b : CrossVars q n t, crossJointEntry L M J a b *
        z (crossColIndex q n t r e (.inl b)) = 0 := by
  let A := crossJointMatrix (r := r) (t := t) L M J
  let ri := crossRowIndex q n t r e
  let ci := crossColIndex q n t r e
  have E (i : CrossRows q r e ⊕ Fin (q*n+q*(q*t))) :
      A.mulVec z (ri i) = match i with
        | .inl i => ∑ j : CrossVars q n t, crossJointEntry L M J i j * z (ci (.inl j))
        | .inr _ => 0 := by
    unfold Matrix.mulVec dotProduct
    rw [← ci.sum_comp,Fintype.sum_sum_type]
    cases i <;> simp [A,ri,ci,crossJointMatrix]
  constructor
  · intro h i
    exact (E (.inl i)).symm.trans (congrFun h _)
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := ri.surjective j
    rw [E]
    cases i with
    | inl i => exact h i
    | inr i => rfl

private theorem cross_shift_coeff (a : Fin u → K) (x : Fin n → K) (k : ℕ) :
    (∑ l, affineModularShift a l.val k * x l) =
      (denseCertificatePolynomial a * denseCertificatePolynomial x).coeff k := by
  have E : denseCertificatePolynomial x = ∑ i : Fin n, monomial i.val (x i) := rfl
  rw [E,Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  rw [← C_mul_X_pow_eq_monomial, ← mul_left_comm, coeff_C_mul, coeff_mul_X_pow',
    denseCertificatePolynomial_coeff]
  unfold affineModularShift
  split_ifs <;> ring

private theorem crossJoint_finite_row (L : Fin q → Fin q → Fin q → Fin u → K)
    (M : Fin q → Fin q → Fin v → K) (J : Fin e → Fin q × Fin n → K)
    (x : CrossVars q n t → K) (j i : Fin q) (k : Fin r) :
    (∑ b, crossJointEntry L M J (.inl (j,i,k)) b * x b) =
      ((∑ a : Fin q, denseCertificatePolynomial (L j i a) *
        denseCertificatePolynomial (fun h => x (.inl (a,h)))) -
       (∑ a : Fin q, denseCertificatePolynomial (M i a) *
        denseCertificatePolynomial (fun h => x (.inr (j,a,h))))).coeff k.val := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,coeff_sub,finsetSum_coeff,finsetSum_coeff]
  have H : (∑ j' : Fin q, ∑ p : Fin q × Fin t, (if j=j' then
        -affineModularShift (M i p.1) p.2.val k.val else 0) * x (.inr (j',p))) =
      ∑ p : Fin q × Fin t, -affineModularShift (M i p.1) p.2.val k.val * x (.inr (j,p)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj
      simp [Ne.symm hj]
    · simp
  simp only [crossJointEntry]
  rw [Fintype.sum_prod_type,H,Fintype.sum_prod_type]
  simp_rw [neg_mul,Finset.sum_neg_distrib,cross_shift_coeff,sub_eq_add_neg]

private theorem crossJoint_hi_coeff (a : Fin u → K) (x : Fin n → K) (k : ℕ) (hk : u+n ≤ k) :
    (denseCertificatePolynomial a * denseCertificatePolynomial x).coeff k = 0 := by
  rw [← cross_shift_coeff]
  apply Finset.sum_eq_zero
  intro l _
  have H : ¬ k-l.val < u := by have := l.isLt; omega
  simp [affineModularShift,denseCertificateRead,H]

/-- The square padding only gives an implementation shape for Gaussian
elimination; the projection keeps only the genuine numerator coordinates. -/
def solveFactorFreeBox [DecidableEq K] (L : Fin q → Fin q → Fin q → Fin u → K)
    (M : Fin q → Fin q → Fin v → K) (J : Fin e → Fin q × Fin n → K) (t : ℕ) : Option (Fin q × Fin n → K) :=
  let r := u+n+(v+t)
  solveAffineProjectedKernel (crossJointMatrix (r := r) (t := t) L M J)
    (fun a => crossColIndex q n t r e (.inl (.inl a)))

/-- Exact projected Gaussian controller, with a separate bounded witness
vector per lattice generator and optional signed-infinity equations. -/
theorem solveFactorFreeBox_exact [DecidableEq K] (L : Fin q → Fin q → Fin q → Fin u → K)
    (M : Fin q → Fin q → Fin v → K) (J : Fin e → Fin q × Fin n → K) (t : ℕ) :
    let Good (x : Fin q × Fin n → K) := x ≠ 0 ∧
      (∀ j, ∃ z : Fin q → Fin t → K, denseCertificateMatrix (L j) *ᵥ
        (fun i => denseCertificatePolynomial (fun h => x (i,h))) =
        denseCertificateMatrix M *ᵥ (fun i => denseCertificatePolynomial (z i))) ∧
      ∀ r, ∑ a, J r a * x a = 0
    (∀ x, solveFactorFreeBox L M J t = some x → Good x) ∧
      (solveFactorFreeBox L M J t = none ↔ ¬ ∃ x, Good x) := by
  classical
  dsimp only
  let r := u+n+(v+t)
  let A := crossJointMatrix (r := r) (t := t) L M J
  let ci := crossColIndex q n t r e
  let pick := fun a : Fin q × Fin n => ci (.inl (.inl a))
  have faithful (x : CrossVars q n t → K) (j : Fin q) :
      (∀ i (k : Fin r), ∑ b, crossJointEntry L M J (.inl (j,i,k)) b * x b = 0) ↔
        denseCertificateMatrix (L j) *ᵥ (fun i => denseCertificatePolynomial (fun h => x (.inl (i,h)))) =
        denseCertificateMatrix M *ᵥ (fun i => denseCertificatePolynomial (fun h => x (.inr (j,i,h)))) := by
    constructor
    · intro H
      funext i
      apply sub_eq_zero.mp
      ext k
      rw [coeff_zero]
      change ((∑ a, denseCertificatePolynomial (L j i a) * denseCertificatePolynomial (fun h => x (.inl (a,h)))) -
        ∑ a, denseCertificatePolynomial (M i a) * denseCertificatePolynomial (fun h => x (.inr (j,a,h)))).coeff k = 0
      by_cases hk : k < r
      · rw [← crossJoint_finite_row L M J x j i (⟨k,hk⟩ : Fin r)]
        exact H i ⟨k,hk⟩
      · rw [coeff_sub,finsetSum_coeff,finsetSum_coeff]
        have lh : u+n ≤ k := by dsimp [r] at hk; omega
        have rh : v+t ≤ k := by dsimp [r] at hk; omega
        simp_rw [crossJoint_hi_coeff _ _ _ lh, crossJoint_hi_coeff _ _ _ rh,Finset.sum_const_zero,sub_zero]
    · intro H i k
      rw [crossJoint_finite_row]
      change (((denseCertificateMatrix (L j) *ᵥ (fun i => denseCertificatePolynomial (fun h => x (.inl (i,h))))) i) -
        ((denseCertificateMatrix M *ᵥ (fun i => denseCertificatePolynomial (fun h => x (.inr (j,i,h))))) i)).coeff _ = 0
      rw [H,sub_self,coeff_zero]
  have infrow (x : CrossVars q n t → K) (i : Fin e) :
      (∑ b, crossJointEntry L M J (.inr i : CrossRows q r e) b * x b) = ∑ a, J i a * x (.inl a) := by
    simp [Fintype.sum_sum_type,crossJointEntry]
  have hs (x : Fin q × Fin n → K) (hx : solveFactorFreeBox L M J t = some x) :
      x ≠ 0 ∧ (∀ j, ∃ z : Fin q → Fin t → K, denseCertificateMatrix (L j) *ᵥ
        (fun i => denseCertificatePolynomial (fun h => x (i,h))) =
        denseCertificateMatrix M *ᵥ (fun i => denseCertificatePolynomial (z i))) ∧
      ∀ r, ∑ a, J r a * x a = 0 := by
    obtain ⟨hnz,y,hy,hp⟩ := solveAffineProjectedKernel_sound A pick x hx
    let z := fun a : CrossVars q n t => y (ci (.inl a))
    have he (a) : z (.inl a) = x a := congrFun hp a
    have H := (crossJointMatrix_kernel L M J y).mp hy
    refine ⟨hnz, ?_, ?_⟩
    · intro j
      refine ⟨fun i h => z (.inr (j,i,h)),?_⟩
      have E := (faithful z j).mp (fun i k => H (.inl (j,i,k)))
      simpa only [he] using E
    · intro i
      have E := H (.inr i)
      change ∑ b, crossJointEntry L M J (.inr i : CrossRows q r e) b * z b = 0 at E
      rw [infrow] at E
      simpa only [he] using E
  refine ⟨hs,?_⟩
  constructor
  · rintro hn ⟨x,hx,hfin,hI⟩
    choose w hw using hfin
    let z : CrossVars q n t → K
      | .inl a => x a
      | .inr (j,i,k) => w j i k
    let y : Fin (crossSize q n t r e) → K := fun k => Sum.elim z (fun _ => 0) (ci.symm k)
    have H (a : CrossVars q n t) : y (ci (.inl a)) = z a := by
      change Sum.elim z (fun _ => (0 : K)) (ci.symm (ci (.inl a))) = z a
      rw [Equiv.symm_apply_apply]
      rfl
    have hy : A.mulVec y = 0 := (crossJointMatrix_kernel L M J y).mpr (by
      intro row
      change ∑ b, crossJointEntry L M J row b * y (ci (.inl b)) = 0
      have E : (∑ b, crossJointEntry L M J row b * y (ci (.inl b))) =
          ∑ b, crossJointEntry L M J row b * z b :=
        Finset.sum_congr rfl fun b _ => congrArg (fun x : K => crossJointEntry L M J row b * x) (H b)
      rw [E]
      rcases row with ⟨j,i,k⟩ | i
      · exact (faithful z j).mpr (hw j) i k
      · rw [infrow]
        exact hI i)
    have hp : y ∘ pick = x := funext (fun a => H (.inl a))
    obtain ⟨z',hz'⟩ := solveAffineProjectedKernel_complete A pick y hy (hp.symm ▸ hx)
    change solveAffineProjectedKernel A pick = none at hn
    rw [hn] at hz'
    contradiction
  · intro hn
    cases h : solveFactorFreeBox L M J t with
    | none => rfl
    | some x => exact False.elim (hn ⟨x,hs x h⟩)

section Generated

/-- Dense deck substitution in the fixed monomial chart. -/
def retainedCrossDeckPacket (ζ : K) (a : Fin q → Fin u → K) : Fin q → Fin u → K :=
  fun i k => ζ^i.val * a i k

/-- Embed a base scalar in the constant Y row. -/
def retainedCrossScalarPacket (q : ℕ) (s : DownstairsScalarPacket K) : Fin q → Fin s.width → K :=
  fun i k => if i.val=0 then s.coeffs.get k else 0

def RetainedDownstairsInput.crossLeftSeedWidth (a : RetainedDownstairsInput K q) (v : ℕ) : ℕ :=
  a.infinityCorrection.denWidth + (a.reductionCorrection.numWidth+v) + (a.basisWidth+v)

def RetainedDownstairsInput.crossLeftSeed (a : RetainedDownstairsInput K q) (f : Fin v → K) (j : Fin q) :
    Fin q → Fin (a.crossLeftSeedWidth v) → K :=
  denseAffinePacketMul f (a.crossDenominator f) (fun i => a.finiteBasis i j)

/-- For block j, multiply by b*I_j; the column index is the input Y power. -/
def RetainedDownstairsInput.crossLeft (a : RetainedDownstairsInput K q) (f : Fin v → K) :
    Fin q → Fin q → Fin q → Fin (a.crossLeftSeedWidth v + v) → K :=
  fun j => affineSupportPrincipalMatrix f (a.crossLeftSeed f j)

def RetainedDownstairsInput.crossRightSeedWidth (a : RetainedDownstairsInput K q) (v : ℕ) : ℕ :=
  a.infinityCorrection.numWidth + (a.reductionCorrection.denWidth+v) + (a.basisWidth+v)

def RetainedDownstairsInput.crossRightWidth (a : RetainedDownstairsInput K q) (f : Fin v → K) : ℕ :=
  (a.carrier f).width+(a.crossRightSeedWidth v+v)

/-- The jth output column is s*a*σ(I_j), all computed as dense words. -/
def RetainedDownstairsInput.crossRight (a : RetainedDownstairsInput K q) (ζ : K) (f : Fin v → K) :
    Fin q → Fin q → Fin (a.crossRightWidth f) → K := fun i j =>
  let σcol := retainedCrossDeckPacket ζ (fun i => a.finiteBasis i j)
  let sc := retainedCrossScalarPacket q (a.carrier f)
  let p := denseAffinePacketMul (w := a.crossRightSeedWidth v) f (a.crossNumerator f) σcol
  denseAffinePacketMul f sc p i

noncomputable section

variable {F : K[X]} {d : ℕ} [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A₀" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L₀" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "j₀" => algebraMap R L₀
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A₀ (RatFunc K) L₀
local instance : IsFractionRing R L₀ := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L₀

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "basis" => affineMonomialBasis (F := F) D.zeta hz hq hF
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "liftσ" => galRestrict A₀ (RatFunc K) L₀ R σ
local notation "readAff" => fun {w : ℕ} (a : Fin q → Fin w → K) => aval (denseAffineRawPolynomial a)

private theorem scalarRead_poly (a : Fin u → K) (c : K) :
    denseCertificatePolynomial (fun k => c*a k) = C c * denseCertificatePolynomial a := by
  ext k
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hk : k < u <;> simp [denseCertificateRead,hk]

omit [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
private theorem crossRead_rows (a : Fin q → Fin u → K) (i : Fin q) :
    (basis).equivFun (readAff a) i = denseCertificatePolynomial (a i) := by
  dsimp only
  rw [Module.Basis.equivFun_apply,denseAffineRawPolynomial_value, (basis).repr_sum_self]

omit [FiniteDimensional (RatFunc K) L₀] in
private theorem retainedCrossDeck_basis (i : Fin q) : liftσ ((basis) i) =
    (algebraMap A₀ R (C (D.zeta ^ i.val))) * (basis) i := by
  apply IsIntegralClosure.algebraMap_injective R A₀ L₀
  rw [algebraMap_galRestrict_apply,map_mul,← IsScalarTower.algebraMap_apply,
    affineMonomialBasis_value D.zeta hz hq hF,map_pow,← coverChartMap_y,
    coverKummerGenerator_y,mul_pow,← map_pow,← map_pow]
  rw [IsScalarTower.algebraMap_apply A₀ (RatFunc K) L₀]
  rfl

omit [FiniteDimensional (RatFunc K) L₀] in
theorem retainedCrossDeckPacket_value (a : Fin q → Fin u → K) :
    readAff (retainedCrossDeckPacket D.zeta a) = liftσ (readAff a) := by
  dsimp only
  rw [denseAffineRawPolynomial_value,denseAffineRawPolynomial_value,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change denseCertificatePolynomial (fun k : Fin u => D.zeta^i.val*a i k) • (basis) i = _
  rw [scalarRead_poly,map_smul,retainedCrossDeck_basis D hz hq hF i]
  simp only [Algebra.smul_def,map_mul]
  ring

omit [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
theorem retainedCrossScalarPacket_value (s : DownstairsScalarPacket K) :
    readAff (retainedCrossScalarPacket q s) = algebraMap A₀ R s.poly := by
  dsimp only
  let i₀ : Fin q := ⟨0,NeZero.pos q⟩
  have h0 : (basis) i₀ = 1 := by
    apply IsIntegralClosure.algebraMap_injective R A₀ L₀
    rw [affineMonomialBasis_value D.zeta hz hq hF,map_one]
    exact pow_zero _
  rw [denseAffineRawPolynomial_value,Finset.sum_eq_single i₀]
  · rw [h0,Algebra.smul_def,mul_one]
    congr 1
  · intro j _ hj
    have H : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [retainedCrossScalarPacket,H,denseCertificatePolynomial]
  · intro H
    exact (H (Finset.mem_univ _)).elim

omit [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
theorem retainedCrossLeft_value (a : RetainedDownstairsInput K q) (f : Fin v → K)
    (hf : denseCertificatePolynomial f = F) (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : denseCertificateMatrix a.finiteBasis = affineIdealMatrix D.zeta hz hq hF b)
    (z : Fin q → A₀) (j : Fin q) :
    denseCertificateMatrix (a.crossLeft f j) *ᵥ z =
      (basis).equivFun (readAff (a.crossDenominator f) * (basis).equivFun.symm z * (b j).val) := by
  change (Matrix.of fun i k => denseCertificatePolynomial (affineSupportPrincipalMatrix f (a.crossLeftSeed f j) i k)) *ᵥ z = _
  dsimp only
  have E := denseAffinePacketMul_value D.zeta hz hq hF f hf (w := a.crossLeftSeedWidth v)
    le_rfl (a.crossDenominator f) (fun i => a.finiteBasis i j)
  change aval (denseAffineRawPolynomial (a.crossLeftSeed f j)) = _ at E
  rw [affineSupportPrincipalMatrix_mulVec D hz hq hF f hf,E,
    retainedFactorFree_column_value D hz hq hF a e b hM j]
  congr 1
  ring

omit [FiniteDimensional (RatFunc K) L₀] in
theorem retainedCrossRight_value (a : RetainedDownstairsInput K q) (f : Fin v → K)
    (hf : denseCertificatePolynomial f = F) (e : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)))
    (hM : denseCertificateMatrix a.finiteBasis = affineIdealMatrix D.zeta hz hq hF b) :
    denseCertificateMatrix (a.crossRight D.zeta f) =
      retainedCrossMatrix D hz hq hF (effectiveAffineIdeal e) b (a.carrier f).poly (readAff (a.crossNumerator f)) := by
  apply Matrix.ext
  intro i j
  change denseCertificatePolynomial (a.crossRight D.zeta f i j) = _
  rw [← crossRead_rows D hz hq hF (fun i => a.crossRight D.zeta f i j) i]
  change (basis).equivFun (readAff (fun i => a.crossRight D.zeta f i j)) i = _
  let p := retainedCrossDeckPacket D.zeta (fun i => a.finiteBasis i j)
  let U := denseAffinePacketMul (w := a.crossRightSeedWidth v) f (a.crossNumerator f) p
  have E := denseAffinePacketMul_value D.zeta hz hq hF f hf (w := a.crossRightWidth f)
    le_rfl (retainedCrossScalarPacket q (a.carrier f)) U
  have E' := denseAffinePacketMul_value D.zeta hz hq hF f hf (w := a.crossRightSeedWidth v)
    le_rfl (a.crossNumerator f) p
  change (basis).equivFun (aval (denseAffineRawPolynomial
    (denseAffinePacketMul (w := a.crossRightWidth f) f (retainedCrossScalarPacket q (a.carrier f)) U))) i =
      (basis).repr ((algebraMap A₀ R (a.carrier f).poly) * readAff (a.crossNumerator f) * liftσ (b j).val) i
  have Hs := retainedCrossScalarPacket_value D hz hq hF (a.carrier f)
  have Hd := retainedCrossDeckPacket_value D hz hq hF (fun i => a.finiteBasis i j)
  dsimp only at Hs Hd
  change aval (denseAffineRawPolynomial p) = _ at Hd
  rw [E,E',Hs,Hd,retainedFactorFree_column_value D hz hq hF a e b hM j,
    ← mul_assoc,Module.Basis.equivFun_apply]

end
end Generated

section Solver

/-- Conservative common coefficient width from the actual output packet
sizes, not a bound provided by the caller for the unknown multipliers. -/
def RetainedDownstairsInput.crossWitnessWidth (a : RetainedDownstairsInput K q) (f : Fin v → K) (n : ℕ) : ℕ :=
  retainedCrossLeftWidth v n a + (q-1)*a.crossRightWidth f + 1

def solveFactorFreeGeneratedBox [DecidableEq K] (a : RetainedDownstairsInput K q) (ζ : K)
    (f : Fin v → K) (J : Fin e → Fin q × Fin n → K) : Option (Fin q × Fin n → K) :=
  solveFactorFreeBox (a.crossLeft f) (a.crossRight ζ f) J (a.crossWitnessWidth f n)

/-- The numerator width forced by the literal computed carrier and the
actual signed infinity orders. -/
def RetainedDownstairsInput.crossNumeratorWidth [DecidableEq K] (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (req : Fin q → ℤ) : ℕ :=
  infinityUniformNumeratorCap (retainedDenseDegree (a.carrier f).coeffs.get) req + 1

/-- Both the finite rows and the simultaneous signed infinity rows are
computed, then fed to one Gaussian projection. -/
def solveRetainedFactorFree [DecidableEq K] (d : ℕ) (ζ : K) (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (req : Fin q → ℤ) : Option (Fin q × Fin (a.crossNumeratorWidth f req) → K) :=
  let T := affineJointTables f (retainedDenseDegree f) d ζ
  let width := fun _ : Fin q => a.crossNumeratorWidth f req
  let H := hermiteJetCap T width
  let order := hermiteCommonOrders req H (retainedDenseDegree (a.carrier f).coeffs.get)
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  solveFactorFreeGeneratedBox a ζ f
    (fun r x => hermitePreparedJet T powers H width order (finSigmaFinEquiv.symm r) ⟨x.1,x.2⟩)

noncomputable section

variable {F : K[X]} {d : ℕ} [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A₀" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L₀" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "j₀" => algebraMap R L₀
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A₀ (RatFunc K) L₀
local instance : IsFractionRing R L₀ := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L₀

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "basis" => affineMonomialBasis (F := F) D.zeta hz hq hF
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "liftσ" => galRestrict A₀ (RatFunc K) L₀ R σ
local notation "readAff" => fun {w : ℕ} (a : Fin q → Fin w → K) => aval (denseAffineRawPolynomial a)

private theorem denseCrossDegree (a : Fin v → K) : (denseCertificatePolynomial a).natDegree ≤ v := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right (not_lt_of_ge hk.le)]

omit [FiniteDimensional (RatFunc K) L₀] in
/-- The projected kernel is exact on the actual affine equations, with
infinity rows present but interpreted separately below. -/
theorem solveFactorFreeGeneratedBox_exact [DecidableEq K] (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (e₀ : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e₀)))
    (hM : denseCertificateMatrix a.finiteBasis = affineIdealMatrix D.zeta hz hq hF b)
    (hs : (a.carrier f).poly ≠ 0) (ha : readAff (a.crossNumerator f) ≠ 0)
    (J : Fin e → Fin q × Fin n → K) :
    let Good (x : Fin q × Fin n → K) := x ≠ 0 ∧
      (∀ j, ∃ z : Fin q → A₀,
        readAff (a.crossDenominator f) * readAff (fun i k => x (i,k)) * (b j).val =
        algebraMap A₀ R (a.carrier f).poly * readAff (a.crossNumerator f) *
          (∑ i, z i • liftσ (b i).val)) ∧ ∀ r, ∑ a, J r a * x a = 0
    (∀ x, solveFactorFreeGeneratedBox a D.zeta f J = some x → Good x) ∧
      (solveFactorFreeGeneratedBox a D.zeta f J = none ↔ ¬ ∃ x, Good x) := by
  dsimp only
  let w := a.crossWitnessWidth f n
  let r := retainedCrossLeftWidth v n a
  let k := a.crossRightWidth f
  let s := (a.carrier f).poly
  let pA := readAff (a.crossNumerator f)
  let pB := readAff (a.crossDenominator f)
  let M := retainedCrossMatrix D hz hq hF (effectiveAffineIdeal e₀) b s pA
  have HM : denseCertificateMatrix (a.crossRight D.zeta f) = M := retainedCrossRight_value D hz hq hF a f hf e₀ b hM
  have hk (i j : Fin q) : (M i j).natDegree ≤ k := by
    rw [← HM]
    exact denseCrossDegree _
  have finite (x : Fin q × Fin n → K) (j : Fin q) :
      (∃ z : Fin q → Fin w → K, denseCertificateMatrix (a.crossLeft f j) *ᵥ
        (fun i => denseCertificatePolynomial (fun h => x (i,h))) =
        denseCertificateMatrix (a.crossRight D.zeta f) *ᵥ (fun i => denseCertificatePolynomial (z i))) ↔
      (∃ z : Fin q → A₀, pB * readAff (fun i h => x (i,h)) * (b j).val =
        algebraMap A₀ R s * pA * (∑ i, z i • liftσ (b i).val)) := by
    rw [retainedCrossEquation_box D hz hq hF (effectiveAffineIdeal e₀) b s hs pA ha _ k r hk
      (retainedCrossLeft_natDegree_le D hz hq hF a f hf e₀ b hM (fun i h => x (i,h)) j)]
    have hx : (basis).equivFun.symm (fun i => denseCertificatePolynomial (fun h => x (i,h))) =
        readAff (fun i h => x (i,h)) := by
      apply (basis).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      exact (crossRead_rows D hz hq hF (fun i h => x (i,h)) i).symm
    constructor
    · rintro ⟨z,hz'⟩
      refine ⟨z,(basis).equivFun.injective ?_⟩
      rw [retainedCrossLeft_value D hz hq hF a f hf e₀ b hM,hx,HM,
        retainedCrossMatrix_mulVec D hz hq hF] at hz'
      exact hz'
    · rintro ⟨z,hz'⟩
      refine ⟨z,?_⟩
      rw [retainedCrossLeft_value D hz hq hF a f hf e₀ b hM,hx,HM,
        retainedCrossMatrix_mulVec D hz hq hF]
      exact congrArg (basis).equivFun hz'
  have H := solveFactorFreeBox_exact (a.crossLeft f) (a.crossRight D.zeta f) J w
  change (∀ x, solveFactorFreeBox _ _ J w = some x → _) ∧ (solveFactorFreeBox _ _ J w = none ↔ _)
  refine ⟨fun x hx => let h := H.1 x hx; ⟨h.1,fun j => (finite x j).mp (h.2.1 j),h.2.2⟩,?_⟩
  rw [H.2]
  constructor
  · rintro hn ⟨x,hx,hf',hJ⟩
    exact hn ⟨x,hx,fun j => (finite x j).mpr (hf' j),hJ⟩
  · rintro hn ⟨x,hx,hf',hJ⟩
    exact hn ⟨x,hx,fun j => (finite x j).mp (hf' j),hJ⟩

omit [NeZero q] [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
private theorem retainedCross_coverPoly (s : A₀) : coverPolynomial F q s = algebraMap A₀ L₀ s := by
  rw [IsScalarTower.algebraMap_apply A₀ (RatFunc K) L₀]
  rfl

omit [NeZero q] [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
private theorem retainedCross_unitNumerator (j : Fin q) :
    coverNumerator F q (affineJointUnitColumns j) = (AdjoinRoot.root (coverKummerPolynomial F q))^j.val := by
  unfold coverNumerator
  rw [Finset.sum_eq_single j]
  · simp [affineJointUnitColumns,retainedCross_coverPoly]
  · intro i _ hi
    simp [affineJointUnitColumns,hi,retainedCross_coverPoly]
  · simp

omit [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
private theorem retainedCross_commonSection (s : A₀) (x : Fin q × Fin n → K) :
    hermiteCommonSection (F := F) affineJointUnitColumns s (fun _ : Fin q => n) (fun a => x (a.1,a.2)) =
    j₀ (readAff (fun i h => x (i,h))) / algebraMap A₀ L₀ s := by
  have E (i : Fin q) := crossRead_rows D hz hq hF (fun i h => x (i,h)) i
  have T : coverNumerator F q (fun i => denseCertificatePolynomial (fun h => x (i,h))) =
      j₀ (readAff (fun i h => x (i,h))) := by
    simp_rw [← E]
    exact affineMonomialRows_value D.zeta hz hq hF _
  rw [← T,← retainedCross_coverPoly]
  unfold hermiteCommonSection
  rw [Fintype.sum_sigma,coverNumerator,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [retainedCross_unitNumerator,div_eq_mul_inv, ← mul_assoc,retainedCross_coverPoly]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  congr 2
  unfold denseCertificatePolynomial
  rw [map_sum]
  simp_rw [C_mul_X_pow_eq_monomial]

omit [FiniteDimensional (RatFunc K) L₀] [IsGalois (RatFunc K) L₀] in
private theorem retainedCross_read_ne_zero (x : Fin q × Fin n → K) (hx : x ≠ 0) :
    j₀ (readAff (fun i h => x (i,h))) ≠ 0 := by
  apply (map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective R A₀ L₀)).mpr
  intro H
  apply hx
  funext a
  have E := crossRead_rows D hz hq hF (fun i h => x (i,h)) a.1
  rw [H,LinearEquiv.map_zero] at E
  have E' := congrArg (fun p : A₀ => p.coeff a.2.val) E
  change (0 : A₀).coeff _ = _ at E'
  rw [coeff_zero,denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left a.2.isLt] at E'
  exact E'.symm

/-- The factor-free, one-system driver on a genuine retained S2 target.
Returns the very same boxed numerator over the computed carrier, or
rules out every principal witness. No prime slots, revised ideal basis,
separate finite certificate, or signed jet table is supplied. -/
theorem solveRetainedFactorFree_exact [DecidableEq K] (a : RetainedDownstairsInput K q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (e₀ : P →₀ ℕ)
    (b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e₀)))
    (hM : denseCertificateMatrix a.finiteBasis = affineIdealMatrix D.zeta hz hq hF b)
    (N t : ℕ) (Div : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (hDiv : ∀ p : P, Div t (.inl p) = (e₀ p : ℤ))
    (C B : ℕ → L₀ˣ) (hC : (C t : L₀) = correctionRowValue F q a.infinityCorrection.rows)
    (hB : (B t : L₀) = correctionRowValue F q a.reductionCorrection.rows)
    (hdeg : splitCoverDivisorDegree (preparedS2Target D
      (retainedPrincipalTarget D N Div Wlast) C B t) = 0) :
    let Tgt := preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t
    let req := preparedPrincipalInfinity Tgt
    let run := solveRetainedFactorFree d D.zeta a f req
    (run = none ↔ ¬ ∃ g : L₀ˣ, coverPrincipalFinsupp D g = Tgt) ∧
    (∀ x, run = some x → ∃ g : L₀ˣ,
      (g : L₀) = j₀ (readAff (fun i h => x (i,h))) / algebraMap A₀ L₀ (a.carrier f).poly ∧
      coverPrincipalFinsupp D g = Tgt) := by
  dsimp only
  let Tgt := preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B t
  let req := preparedPrincipalInfinity Tgt
  let s := (a.carrier f).poly
  let n := a.crossNumeratorWidth f req
  let T := affineJointTables (q := q) f (retainedDenseDegree f) d D.zeta
  let width := fun _ : Fin q => n
  let cap := hermiteJetCap T width
  let order := hermiteCommonOrders req cap (retainedDenseDegree (a.carrier f).coeffs.get)
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  let E := finSigmaFinEquiv (n := order)
  let J := fun r (x : Fin q × Fin n) => hermitePreparedJet T powers cap width order (E.symm r) ⟨x.1,x.2⟩
  let out := solveFactorFreeGeneratedBox a D.zeta f J
  let val := fun x : Fin q × Fin n → K => j₀ (readAff (fun i h => x (i,h))) / algebraMap A₀ L₀ s
  have hsz : s ≠ 0 := (a.carrier_exact D hz hq hF f hf e₀ b hM N t Div Wlast hW hDiv C B hC hB).1
  have hs₀ : algebraMap A₀ L₀ s ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A₀ (RatFunc K) L₀]
    exact (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hsz)
  have hDeg : retainedDenseDegree (a.carrier f).coeffs.get = s.natDegree := retainedDenseDegree_exact _
  have hn : n = infinityUniformNumeratorCap s.natDegree req + 1 := by
    change infinityUniformNumeratorCap (retainedDenseDegree (a.carrier f).coeffs.get) req + 1 = _
    rw [hDeg]
  let pA := readAff (a.crossNumerator f)
  let pB := readAff (a.crossDenominator f)
  have hR : (C t : L₀)/(B t : L₀) = j₀ pA/j₀ pB := a.crossRatio D hz hq hF f hf _ _ hC hB
  have ha : pA ≠ 0 := by
    intro H
    exact div_ne_zero (C t).ne_zero (B t).ne_zero (by rw [hR,H,map_zero,zero_div])
  have H := solveFactorFreeGeneratedBox_exact D hz hq hF a f hf e₀ b hM hsz ha J
  have nz (x : Fin q × Fin n → K) (hx : x ≠ 0) : val x ≠ 0 :=
    div_ne_zero (retainedCross_read_ne_zero D hz hq hF x hx) hs₀
  have hI (x : Fin q × Fin n → K) (hx : x ≠ 0) :
      (∀ r, ∑ a, J r a * x a = 0) ↔ ∀ j, req j ≤ coverInfinityOrder D j (val x) := by
    have ht := affineJointTables_auth D f hf (hf ▸ (retainedDenseDegree_exact f).symm)
    have hv := retainedCross_commonSection D hz hq hF s x
    have HJet := hermiteCommonJet_kernel_iff D hq T affineJointUnitColumns ht s hsz cap width
      (hermiteJetCap_covers T D affineJointUnitColumns ht width) req
      (fun a => x (a.1,a.2)) (hv.symm ▸ nz x hx)
    change hermiteCommonSection (F := F) affineJointUnitColumns s width (fun a => x (a.1,a.2)) = val x at hv
    rw [hv] at HJet
    have Hord : order = hermiteCommonOrders req cap s.natDegree := by
      change hermiteCommonOrders req cap (retainedDenseDegree (a.carrier f).coeffs.get) = _
      rw [hDeg]
    have H' : (∀ r : JetIndex order, jetMatrix width order (hermiteCommonJet T cap width order)
        (fun a => x (a.1,a.2)) r = 0) ↔ ∀ j, req j ≤ coverInfinityOrder D j (val x) := by
      rw [Hord]
      exact HJet
    rw [← H']
    have Ej (r : JetIndex order) : (∑ a, J (E r) a * x a) =
        jetMatrix width order (hermiteCommonJet T cap width order) (fun a => x (a.1,a.2)) r := by
      unfold jetMatrix
      rw [Fintype.sum_prod_type,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      change hermitePreparedJet T powers cap width order (E.symm (E r)) ⟨i,k⟩ * x (i,k) = _
      rw [Equiv.symm_apply_apply,hermitePreparedJet_exact]
    constructor
    · intro h r
      exact (Ej r).symm.trans (h (E r))
    · intro h r
      obtain ⟨r,rfl⟩ := E.surjective r
      exact (Ej r).trans (h r)
  change (out = none ↔ _) ∧ (∀ x, out = some x → ∃ g : L₀ˣ, (g : L₀) = val x ∧ _)
  have Hsome (x : Fin q × Fin n → K) (hx : out = some x) :
      ∃ g : L₀ˣ, (g : L₀) = val x ∧ coverPrincipalFinsupp D g = Tgt := by
    have hx' := H.1 x hx
    let g : L₀ˣ := Units.mk0 (val x) (nz x hx'.1)
    refine ⟨g,rfl,principal_of_effective_difference D Tgt hdeg _ ?_⟩
    rintro (p | j)
    · exact (retainedS2_finite_cross_iff D N t Div Wlast hW e₀ hDiv C B b pA pB hR s hsz _
        (retainedCross_read_ne_zero D hz hq hF x hx'.1)).mpr hx'.2.1 p
    · exact (hI x hx'.1).mp hx'.2.2 j
  refine ⟨?_,Hsome⟩
  constructor
  · intro hnone hprin
    have Rep : ∃ x : Fin q → Fin n → K, j₀ (readAff x) ≠ 0 ∧
        (∀ j, ∃ z : Fin q → A₀, pB * readAff x * (b j).val = (algebraMap A₀ R s) * pA *
          (∑ i, z i • liftσ (b i).val)) ∧ ∀ j, req j ≤ coverInfinityOrder D j
            (j₀ (readAff x) / algebraMap A₀ L₀ s) := by
      rw [hn]
      exact (a.principal_iff_boundedLattice D hz hq hF f hf e₀ b hM N t Div Wlast
        hW hDiv C B hC hB hdeg).mp hprin
    obtain ⟨x,hx,hfin,hInf⟩ := Rep
    let y : Fin q × Fin n → K := fun a => x a.1 a.2
    have hy : y ≠ 0 := by
      intro hy
      have E : x = 0 := funext (fun i => funext (fun k => congrFun hy (i,k)))
      apply hx
      rw [E]
      change j₀ (aval (denseAffineRawPolynomial (0 : Fin q → Fin n → K))) = 0
      rw [denseAffineRawPolynomial_value]
      simp [denseCertificatePolynomial]
    exact (H.2.mp hnone) ⟨y,hy,hfin,(hI y hy).mpr hInf⟩
  · intro Hnone
    cases hx : out with
    | none => rfl
    | some x =>
      obtain ⟨g,_,hg⟩ := Hsome x hx
      exact (Hnone ⟨g,hg⟩).elim

end
end Solver

end PrimeFieldFactorization.RiemannRoch
