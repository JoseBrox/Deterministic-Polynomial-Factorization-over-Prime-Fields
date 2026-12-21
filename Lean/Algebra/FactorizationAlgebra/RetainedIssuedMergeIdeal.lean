module

public import FactorizationAlgebra.RetainedTerminalMerge
public import FactorizationAlgebra.RetainedFactorFreeFinite

/-! Retain the single prepared merge vector and its numerator on the
existing corrected basis. The effective output ideal is a colon of
that literal numerator by the same input ideal. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local notation "emb" => (algebraMap B L)
local notation "ord" => coverAffinePrincipalCoeff F q
local instance instIssuedMergeIdealDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
local instance instIssuedMergeIdealFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (A : SplitCoverDivisor F q) (b : PreparedMergeBasis A)
local notation "Vfin" => (-preparedPrincipalFinite A)
local notation "req" => mergeInfinityRequirement A
local notation "w" => correctedIdealMeetWidth D hz hq hF Vfin b req
local notation "I" => correctedAffineIdeal Vfin

/-- The selected integral numerator, using the literal corrected
basis. Its dense coordinate read is the multiply by the actual
input matrix, not a reconstruction from prime exponents. -/
def issuedMergeNumerator (x : CoeffIndex w → K) : B :=
  (b.equivFun.symm (multipliers w x)).val

def issuedMergeNumeratorRows (x : CoeffIndex w → K) : Fin q → K[X] :=
  affineIdealMatrix D.zeta hz hq hF b *ᵥ multipliers w x

omit [DecidableEq K] in
theorem issuedMergeNumeratorRows_repr (x : CoeffIndex w → K) :
    issuedMergeNumeratorRows D hz hq hF A b x =
      ((affineMonomialBasis D.zeta hz hq hF).repr (issuedMergeNumerator D hz hq hF A b x) :
        Fin q → K[X]) :=
  affineIdealMatrix_mulVec D.zeta hz hq hF b (multipliers w x)

omit [DecidableEq K] in
theorem issuedMergeNumerator_mem (x : CoeffIndex w → K) :
    issuedMergeNumerator D hz hq hF A b x ∈ I :=
  (b.equivFun.symm (multipliers w x)).property

omit [DecidableEq K] in
theorem issuedMergeSection_eq (x : CoeffIndex w → K) :
    correctedIdealMeetSection D hz hq hF Vfin b req x =
      emb (issuedMergeNumerator D hz hq hF A b x) / affineClearingValue Vfin := by
  rw [correctedIdealMeetSection_eq,affineIdealFractionBasis_eval]
  rfl

/-- Observe the vector of the one actual prepared merge solve. The
older merge result is the projection onto the same R and g. -/
def runPreparedMergeIssued :
    Option (V × Lˣ × (CoeffIndex w → K)) :=
  (solveCorrectedIdealPrepared D hz hq hF Vfin b req).bind fun x =>
    let g := correctedIdealMeetSection D hz hq hF Vfin b req x
    if h : g ≠ 0 then
      let gU := Units.mk0 g h
      some (A + coverPrincipalFinsupp D gU,gU,x)
    else none

theorem runPreparedMergeIssued_projection :
    (runPreparedMergeIssued D hz hq hF A b).map (fun r => (r.1,r.2.1)) =
      runPreparedMerge D hz hq hF A b := by
  unfold runPreparedMergeIssued runPreparedMerge
  cases h : solveCorrectedIdealPrepared D hz hq hF Vfin b req with
  | none => rfl
  | some x =>
    rw [Option.bind_some,Option.bind_some]
    dsimp only
    by_cases H : correctedIdealMeetSection D hz hq hF Vfin b req x ≠ 0
    · rw [dite_eq_left H,dite_eq_left H]; rfl
    · rw [dite_eq_right H,dite_eq_right H]; rfl

theorem runPreparedMergeIssued_read {R : V} {g : Lˣ} {x : CoeffIndex w → K}
    (hout : runPreparedMergeIssued D hz hq hF A b = some (R,g,x)) :
    solveCorrectedIdealPrepared D hz hq hF Vfin b req = some x ∧
    R = A + coverPrincipalFinsupp D g ∧
    (g : L) = emb (issuedMergeNumerator D hz hq hF A b x) / affineClearingValue Vfin ∧
    issuedMergeNumerator D hz hq hF A b x ≠ 0 ∧
    (∀ p : P, 0 ≤ R (.inl p)) := by
  have Hrun : runPreparedMerge D hz hq hF A b = some (R,g) := by
    rw [← runPreparedMergeIssued_projection D hz hq hF A b,hout]
    rfl
  obtain ⟨R',g',Hrun',_,_,hfin,_,_⟩ := runPreparedMerge_exact D hz hq hF A b
  have he := Prod.mk.inj (Option.some.inj (Hrun.symm.trans Hrun'))
  obtain ⟨rfl,rfl⟩ := he
  unfold runPreparedMergeIssued at hout
  cases Hsol : solveCorrectedIdealPrepared D hz hq hF Vfin b req with
  | none => rw [Hsol] at hout; contradiction
  | some u =>
    rw [Hsol,Option.bind_some] at hout
    dsimp only at hout
    by_cases hnonzero : correctedIdealMeetSection D hz hq hF Vfin b req u ≠ 0
    · rw [dite_eq_left hnonzero] at hout
      have htuple := Option.some.inj hout
      obtain ⟨rfl,e⟩ := Prod.mk.inj htuple
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have hv := issuedMergeSection_eq D hz hq hF A b u
      refine ⟨rfl,rfl,hv,?_,hfin⟩
      intro hz0

      apply hnonzero
      rw [hv,hz0,map_zero,zero_div]
    · rw [dite_eq_right hnonzero] at hout; contradiction

omit [DecidableEq K] [NeZero q] in
private theorem issuedOrder_div (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) (p : P) :
    ord (x/y) p = ord x p - ord y p := by
  let v := p.valuation L
  change -log (v (x/y)) = -log (v x) - -log (v y)
  rw [map_div₀,log_div ((map_ne_zero v).mpr hx) ((map_ne_zero v).mpr hy)]
  ring

omit [DecidableEq K] [NeZero q] in
private theorem issuedPrincipal_mem_orders (u : B) (hu : u ≠ 0) (x : B) :
    x ∈ Ideal.span {u} ↔ x = 0 ∨ ∀ p : P, ord (emb u) p ≤ ord (emb x) p := by
  rw [Ideal.mem_span_singleton]
  by_cases hx : x = 0
  · simp [hx]
  rw [or_iff_right hx]
  have hu' := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hu
  have hx' := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hx
  have H : (∀ p : P, ord (emb u) p ≤ ord (emb x) p) ↔
      ∀ p : P, 0 ≤ ord (emb x/emb u) p := by
    apply forall_congr' fun p => ?_
    rw [issuedOrder_div _ _ hx' hu',sub_nonneg]
  rw [H,← coverAffine_integral_iff_nonnegative_orders _ (div_ne_zero hx' hu'),
    IsIntegralClosure.isIntegral_iff (A := B)]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,by rw [map_mul,mul_comm, mul_div_cancel_right₀ _ hu']⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,(IsFractionRing.injective B L) (by rw [map_mul,mul_comm,(eq_div_iff hu').mp hz])⟩

omit [DecidableEq K] [NeZero q] in
private theorem issuedAffineOrder_nonneg (u : B) (hu : u ≠ 0) (p : P) :
    0 ≤ ord (emb u) p :=
  (coverAffine_integral_iff_nonnegative_orders _
    ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hu)).mp
    ((IsIntegralClosure.isIntegral_iff (A := B)).mpr ⟨u,rfl⟩) p

/-- The clearing denominator cancels geometrically: the effective
finite ideal of the observed R is precisely the colon of the
**issued** integral numerator by the **actual** input ideal. -/
theorem runPreparedMergeIssued_colon {R : V} {g : Lˣ} {x : CoeffIndex w → K}
    (hout : runPreparedMergeIssued D hz hq hF A b = some (R,g,x)) :
    effectiveAffineIdeal (terminalAffineExp R) =
      (Ideal.span {issuedMergeNumerator D hz hq hF A b x}).colon (I : Set B) := by
  obtain ⟨_,hR,hg,hu,hEff⟩ := runPreparedMergeIssued_read D hz hq hF A b hout
  let u := issuedMergeNumerator D hz hq hF A b x
  let e := correctedAffineExponent Vfin
  have hCoeff (p : P) :
      (terminalAffineExp R p : ℤ) = ord (emb u) p - (e p : ℤ) := by
    rw [terminalAffineExp_eq R hEff p,hR,add_apply]
    change A (.inl p) + ord (g : L) p = _
    rw [hg,issuedOrder_div _ _ ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hu)
      (affineClearingValue_ne_zero Vfin),show (e p : ℤ) = ord (affineClearingValue Vfin) p - A (.inl p) from
        by rw [correctedAffineExponent_eq]; rfl]
    ring
  ext a
  by_cases ha : a = 0
  · subst a
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  let J : Ideal B := Ideal.span {u}
  have ha' := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha
  have hJC (a : B) : a ∈ J ↔ a = 0 ∨ ∀ p : P, ((ord (emb u) p).toNat : ℤ) ≤ ord (emb a) p := by
    rw [issuedPrincipal_mem_orders u hu a]
    simp_rw [Int.toNat_of_nonneg (issuedAffineOrder_nonneg u hu _)]
  have hJ (a : B) : a ∈ J ↔ a = 0 ∨ ∀ p : P, (ord (emb u) p).toNat ≤ ord (emb a) p :=
    hJC a
  have hMap : a ∈ J.colon (I : Set B) ↔ AffineLatticeMapsInto (effectiveAffineIdeal e) J (emb a) := by
    rw [Submodule.mem_colon]
    change (∀ z ∈ effectiveAffineIdeal e, a*z ∈ J) ↔ _
    exact ⟨fun h z hz => ⟨a*z,h z hz,(map_mul emb _ _)⟩,fun h z hz => by
      obtain ⟨y,hy,hey⟩ := h z hz
      have H : y = a*z := (IsFractionRing.injective B L) (by rw [hey,map_mul])
      exact H ▸ hy⟩
  change a ∈ effectiveAffineIdeal (terminalAffineExp R) ↔ a ∈ J.colon (I : Set B)
  rw [hMap,affineLatticeMapsInto_iff e J (fun p => (ord (emb u) p).toNat) hJ (emb a) ha',
    effectiveAffineIdeal_mem_iff_orders,or_iff_right ha]
  simp_rw [Int.toNat_of_nonneg (issuedAffineOrder_nonneg u hu _)]
  exact forall_congr' fun p => by rw [hCoeff]; omega

end
end PrimeFieldFactorization.RiemannRoch
