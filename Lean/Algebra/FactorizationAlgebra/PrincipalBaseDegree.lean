module

public import FactorizationAlgebra.PrincipalXDegree

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

local instance : Module.Finite K[X] B :=
  IsIntegralClosure.finite K[X] (RatFunc K) L B

local instance : Module.IsTorsionFree K[X] L :=
  .trans_faithfulSMul K[X] (RatFunc K) L

local instance : Module.Free K[X] B :=
  IsIntegralClosure.module_free K[X] (RatFunc K) L B

local instance : Module.Flat K[X] B := Module.Flat.of_free

abbrev affineBaseIdeal (g : K[X]) : Ideal K[X] := Ideal.span {g}

section IrreducibleBase
variable (g : K[X]) [Fact (Irreducible g)]

theorem affineBaseIdeal_ne_bot : affineBaseIdeal g ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (Fact.out : Irreducible g).ne_zero

abbrev affineIntegralBase {F : K[X]} {q : ℕ} (g : K[X]) : CoverAffineIntegral F q := algebraMap K[X] (CoverAffineIntegral F q) g
abbrev affineBaseValue {F : K[X]} {q : ℕ} (g : K[X]) : CoverFunctionField F q := coverPolynomial F q g

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineBaseValue_ne_zero :
    affineBaseValue (F := F) (q := q) g ≠ 0 :=
  (map_ne_zero_iff _ (AdjoinRoot.of (coverKummerPolynomial F q)).injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Fact.out : Irreducible g).ne_zero)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineIntegralBase_ne_zero : (affineIntegralBase (F := F) (q := q) g) ≠ 0 := by
  intro h
  have H := congrArg Subtype.val h
  change algebraMap K[X] L g = 0 at H
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L] at H
  exact affineBaseValue_ne_zero (F := F) (q := q) g H

/-- Each prime over (g) is an actual nonzero prime of the normalized affine normalization. -/
def affinePrimeOverBase (P : (affineBaseIdeal g).primesOver B) : HeightOneSpectrum B :=
  ⟨P.val,inferInstance,Ideal.ne_bot_of_mem_primesOver (affineBaseIdeal_ne_bot g) P.property⟩

/-- The order on the exact affine carrier equals the multiplicity in the
extension of the principal ideal (g). -/
theorem affineBase_order_eq_ramification (P : (affineBaseIdeal g).primesOver B) :
    coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) g) (affinePrimeOverBase g P) =
      (P.val.ramificationIdx K[X] : ℤ) := by
  let x : B := affineIntegralBase g
  let p := affinePrimeOverBase g P
  let n := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x})).factors
  have hx : x ≠ 0 := affineIntegralBase_ne_zero g
  have he : algebraMap B L x = affineBaseValue (F := F) (q := q) g := by
    change algebraMap K[X] L g = _
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  have hm : (affineBaseIdeal g).map (algebraMap K[X] B) = Ideal.span {x} := by
    rw [Ideal.map_span,Set.image_singleton]
  have hm0 : (affineBaseIdeal g).map (algebraMap K[X] B) ≠ ⊥ := by
    rw [hm]
    apply mt Ideal.span_singleton_eq_bot.mp
    exact hx
  have hdiv (m : ℕ) : p.asIdeal ^ m ∣ Ideal.span {x} ↔ m ≤ n := by
    rw [← p.intValuation_le_pow_iff_dvd, p.intValuation_if_neg hx,exp_le_exp,neg_le_neg_iff]
    exact Int.ofNat_le
  have hr : P.val.ramificationIdx K[X] = n := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (affineBaseIdeal g) P.val hm0,hm]
    exact multiplicity_eq_of_dvd_of_not_dvd ((hdiv n).mpr le_rfl)
      (fun h => Nat.not_succ_le_self n ((hdiv (n+1)).mp h))
  unfold coverAffinePrincipalCoeff
  rw [← he,p.valuation_of_algebraMap,p.intValuation_if_neg hx,log_exp,neg_neg,hr]

omit [Fact (Irreducible g)] in
/-- At every other affine prime the exact coefficient is zero, not just
omitted by the finite summation. -/
theorem affineBase_order_eq_zero_of_notMem (p : HeightOneSpectrum B)
    (h : (affineIntegralBase g : B) ∉ p.asIdeal) :
    coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) g) p = 0 := by
  have he : algebraMap B L (affineIntegralBase g : B) = affineBaseValue (F := F) (q := q) g := by
    change algebraMap K[X] L g = _
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  unfold coverAffinePrincipalCoeff
  rw [← he,(p.valuation_eq_one_iff_notMem (K := L)).mpr h,log_one,neg_zero]

omit [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineBase_mem_iff_under (p : HeightOneSpectrum B) :
    (affineIntegralBase g : B) ∈ p.asIdeal ↔ p.asIdeal.under K[X] = affineBaseIdeal g := by
  constructor
  · intro h
    exact (Ideal.IsMaximal.eq_of_le (I := affineBaseIdeal g) inferInstance (Ideal.IsPrime.ne_top')
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show g ∈ p.asIdeal.under K[X] from h)))).symm
  · intro h
    change g ∈ p.asIdeal.under K[X]
    rw [h]
    exact Ideal.subset_span (by simp)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineBase_residueDegree_eq_inertia (P : (affineBaseIdeal g).primesOver B) :
    Module.finrank K (B ⧸ P.val) = g.natDegree * P.val.inertiaDeg K[X] := by
  let A := K[X] ⧸ affineBaseIdeal g
  let : Field A := Ideal.Quotient.field _
  have he : Module.finrank K A = g.natDegree := finrank_quotient_span_eq_natDegree
  let : Module.Free A (B ⧸ P.val) := Module.Free.of_divisionRing A _
  have ht := Module.finrank_mul_finrank K A (B ⧸ P.val)
  rw [he, ← Ideal.inertiaDeg_eq_of_isMaximal (affineBaseIdeal g) P.val] at ht
  exact ht.symm

theorem finitePart_base_irreducible_degree :
    (∑ P : (affineBaseIdeal g).primesOver B,
      (Module.finrank K (B ⧸ P.val) : ℤ) *
        coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) g) (affinePrimeOverBase g P)) =
      (g.natDegree : ℤ) * (q : ℤ) := by
  have H := Ideal.sum_ramification_inertia_eq_finrank (affineBaseIdeal g) B
  rw [affine_cover_finrank] at H
  refine Eq.trans ?_ (congrArg (fun n : ℕ => (g.natDegree : ℤ) * (n : ℤ)) H)
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [affineBase_residueDegree_eq_inertia g,affineBase_order_eq_ramification g,Nat.cast_mul]
  simp only [Nat.cast_mul]
  ring

theorem affineBase_coeff_ne_zero_iff_under (p : HeightOneSpectrum B) :
    coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) g) p ≠ 0 ↔
      p.asIdeal.under K[X] = affineBaseIdeal g := by
  constructor
  · intro hn
    by_contra ht
    exact hn (affineBase_order_eq_zero_of_notMem g p (fun h => ht ((affineBase_mem_iff_under g p).mp h)))
  · intro ht
    have hm : (affineIntegralBase g : B) ∈ p.asIdeal := (affineBase_mem_iff_under g p).mpr ht
    have he : algebraMap B L (affineIntegralBase g : B) = affineBaseValue (F := F) (q := q) g := by
      change algebraMap K[X] L g = _
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
      rfl
    have hv := (p.valuation_lt_one_iff_mem (K := L) (affineIntegralBase g : B)).mpr hm
    change p.valuation L (algebraMap B L (affineIntegralBase g : B)) < 1 at hv
    rw [he] at hv
    have hval := coverAffinePrincipalCoeff_value F q (affineBaseValue (F := F) (q := q) g)
      (affineBaseValue_ne_zero (F := F) (q := q) g) p
    intro hz
    rw [hz,neg_zero,exp_zero] at hval
    exact (ne_of_lt hv) hval.symm

/-- This finite index set covers exactly the affine support of the pullback of g, with no repeats. -/
def affinePrimeOverBaseSupportEquiv : (affineBaseIdeal g).primesOver B ≃
    {p : HeightOneSpectrum B //
      coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) g) p ≠ 0} :=
  Equiv.ofBijective
    (fun P => ⟨affinePrimeOverBase g P,
      (affineBase_coeff_ne_zero_iff_under g _).mpr (Ideal.over_def P.val (affineBaseIdeal g)).symm⟩)
    ⟨fun P Q h => Subtype.ext (congrArg (fun r => r.val.asIdeal) h), fun p => by
      let P : (affineBaseIdeal g).primesOver B :=
        ⟨p.val.asIdeal,p.val.isPrime,⟨((affineBase_coeff_ne_zero_iff_under g p.val).mp p.property).symm⟩⟩
      exact ⟨P,Subtype.ext (HeightOneSpectrum.ext rfl)⟩⟩

variable [NeZero q]

omit [Fact (Irreducible g)] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [NeZero q] in
theorem basePolynomial_infinityOrder (D : SplitKummerInfinityData F q d)
    (j : Fin q) (hg : g ≠ 0) :
    coverInfinityOrder D j (coverPolynomial F q g) = -(g.natDegree : ℤ) := by
  rw [coverInfinityOrder,coverPolynomial,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact infinityPolynomialMap_order g hg

omit [NeZero q] in
theorem principalBaseIrreducible_degree_zero (D : SplitKummerInfinityData F q d) :
    (∑ P : (affineBaseIdeal g).primesOver B,
      (Module.finrank K (B ⧸ P.val) : ℤ) *
        coverAffinePrincipalCoeff F q (coverPolynomial F q g) (affinePrimeOverBase g P)) +
    (∑ j : Fin q, coverInfinityOrder D j (coverPolynomial F q g)) = 0 := by
  rw [finitePart_base_irreducible_degree g]
  simp [basePolynomial_infinityOrder g D _ (Fact.out : Irreducible g).ne_zero, mul_comm]

end IrreducibleBase

/-- Closed-point weight over the constant field: actual finite residue
dimension, and one at each point of the authenticated split infinity fiber. -/
def coverPlaceDegree (p : CoverPrincipalPlace F q) : ℤ :=
  match p with
  | .inl v => Module.finrank K (B ⧸ v.asIdeal)
  | .inr _ => 1

/-- The weighted sum is over the actual finite support, so cancellation is exact. -/
def splitCoverDivisorDegree : SplitCoverDivisor F q →+ ℤ where
  toFun D := D.sum (fun p n => coverPlaceDegree p * n)
  map_zero' := by simp
  map_add' D E := Finsupp.sum_add_index' (fun p => mul_zero (coverPlaceDegree p))
    (fun p a b => mul_add (coverPlaceDegree p) a b)

variable [NeZero q]

omit [NeZero q] in
theorem splitCoverDegree_principal_mul (D : SplitKummerInfinityData F q d) (u v : Lˣ) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D (u*v)) =
      splitCoverDivisorDegree (coverPrincipalFinsupp D u) +
        splitCoverDivisorDegree (coverPrincipalFinsupp D v) := by
  have H := congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)
  change coverPrincipalFinsupp D (u*v) =
    coverPrincipalFinsupp D u + coverPrincipalFinsupp D v at H
  rw [H,map_add]

omit [NeZero q] in
theorem splitCoverDegree_principal_div (D : SplitKummerInfinityData F q d) (u v : Lˣ) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D (u/v)) =
      splitCoverDivisorDegree (coverPrincipalFinsupp D u) -
        splitCoverDivisorDegree (coverPrincipalFinsupp D v) := by
  have H := congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)
  change coverPrincipalFinsupp D (u/v) =
    coverPrincipalFinsupp D u - coverPrincipalFinsupp D v at H
  rw [H,map_sub]

omit [NeZero q] in
theorem splitCoverDegree_principal_irreducible (D : SplitKummerInfinityData F q d)
    (g : K[X]) [Fact (Irreducible g)] (u : Lˣ) (hu : (u : L) = coverPolynomial F q g) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D u) = 0 := by
  classical
  let I := (affineBaseIdeal g).primesOver B
  let e : I ↪ CoverPrincipalPlace F q :=
    ⟨fun P => .inl (affinePrimeOverBase g P), fun _ _ h =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (Sum.inl.inj h))⟩
  let f : Fin q ↪ CoverPrincipalPlace F q := ⟨Sum.inr,Sum.inr_injective⟩
  let H := coverPrincipalFinsupp D u
  have hd : Disjoint (Finset.univ.map e) (Finset.univ.map f) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,_,h⟩ := Finset.mem_map.mp hq
    change Sum.inr b = Sum.inl (affinePrimeOverBase g a) at h
    cases h
  have hs : H.support = Finset.univ.map e ∪ Finset.univ.map f := by
    ext p
    rw [Finsupp.mem_support_iff,Finset.mem_union,Finset.mem_map,Finset.mem_map]
    cases p with
    | inl v =>
      change coverAffinePrincipalCoeff F q (u : L) v ≠ 0 ↔
        (∃ P : I, P ∈ Finset.univ ∧ Sum.inl (affinePrimeOverBase g P) = Sum.inl v) ∨ _
      rw [hu]
      constructor
      · intro hv
        obtain ⟨P,hP⟩ := (affinePrimeOverBaseSupportEquiv (F := F) (q := q) g).surjective ⟨v,hv⟩
        exact Or.inl ⟨P,Finset.mem_univ _,congrArg (fun x => Sum.inl x.val) hP⟩
      · rintro (⟨P,_,hP⟩ | ⟨j,_,hj⟩)
        · rw [← Sum.inl.inj hP]
          exact (affinePrimeOverBaseSupportEquiv g P).property
        · change Sum.inr j = Sum.inl v at hj
          cases hj
    | inr j =>
      change coverInfinityOrder D j (u : L) ≠ 0 ↔ _
      rw [hu,basePolynomial_infinityOrder g D j (Fact.out : Irreducible g).ne_zero]
      constructor
      · intro _
        exact Or.inr ⟨j,Finset.mem_univ _,rfl⟩
      · intro _
        have hn := natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible g))
        exact fun h => by omega
  change (∑ p ∈ H.support, coverPlaceDegree p * H p) = 0
  rw [hs,Finset.sum_union hd,Finset.sum_map,Finset.sum_map]
  change (∑ P : I, (Module.finrank K (B ⧸ P.val) : ℤ) *
        coverAffinePrincipalCoeff F q (u : L) (affinePrimeOverBase g P)) +
    (∑ j : Fin q, 1 * coverInfinityOrder D j (u : L)) = 0
  simpa only [hu,one_mul] using principalBaseIrreducible_degree_zero g D

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [NeZero q] in
theorem basePolynomial_map_ne_zero {g : K[X]} (hg : g ≠ 0) :
    coverPolynomial F q g ≠ 0 :=
  (map_ne_zero_iff _ (AdjoinRoot.of (coverKummerPolynomial F q)).injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hg)

omit [NeZero q] in
theorem splitCoverDegree_principal_baseUnit (D : SplitKummerInfinityData F q d)
    (g : K[X]) (hg : IsUnit g) (u : Lˣ) (hu : (u : L) = coverPolynomial F q g) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D u) = 0 := by
  suffices coverPrincipalFinsupp D u = 0 by rw [this,map_zero]
  ext p
  cases p with
  | inl v =>
    change coverAffinePrincipalCoeff F q (u : L) v = 0
    rw [hu]
    have hn : (affineIntegralBase (F := F) (q := q) g) ∉ v.asIdeal := by
      intro h
      exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h
        ((algebraMap K[X] B).isUnit_map hg))
    exact affineBase_order_eq_zero_of_notMem g v hn
  | inr j =>
    change coverInfinityOrder D j (u : L) = 0
    rw [hu,basePolynomial_infinityOrder g D j hg.ne_zero,natDegree_eq_zero_of_isUnit hg]
    simp

omit [NeZero q] in
theorem splitCoverDegree_principal_basePolynomial (D : SplitKummerInfinityData F q d)
    (g : K[X]) (u : Lˣ) (hu : (u : L) = coverPolynomial F q g) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D u) = 0 := by
  revert u
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro u hu
    exact (u.ne_zero (hu.trans (by simp only [coverPolynomial,map_zero]))).elim
  | unit g hg =>
    exact splitCoverDegree_principal_baseUnit D g hg
  | mul a i ha hi ih =>
    intro u hu
    let : Fact (Irreducible i) := ⟨hi⟩
    let ua : Lˣ := Units.mk0 _ (basePolynomial_map_ne_zero ha)
    let ui : Lˣ := Units.mk0 _ (basePolynomial_map_ne_zero hi.ne_zero)
    have h : u = ui * ua := by
      apply Units.ext
      rw [hu]
      exact map_mul ((AdjoinRoot.of (coverKummerPolynomial F q)).comp
        (algebraMap K[X] (RatFunc K))) i a
    rw [h,splitCoverDegree_principal_mul,splitCoverDegree_principal_irreducible D i ui rfl,
      ih ua rfl,add_zero]

omit [NeZero q] in
/-- Every nonzero base rational function, pulled back to this cover, has
total degree zero. The statement concerns the same unit used by the
canonical signed principal divisor, and does not cover arbitrary functions
of the extension. -/
theorem splitCoverDegree_principal_baseRational (D : SplitKummerInfinityData F q d)
    (r : RatFunc K) (u : Lˣ)
    (hu : (u : L) = algebraMap (RatFunc K) L r) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D u) = 0 := by
  revert u
  induction r using RatFunc.induction_on with
  | f a b hb =>
    intro u hu
    have hu' : (u : L) = coverPolynomial F q a / coverPolynomial F q b := by
      rw [hu,map_div₀]
      rfl
    have ha : a ≠ 0 := fun h => u.ne_zero (hu'.trans (by simp only [h,coverPolynomial,map_zero,zero_div]))
    let ua : Lˣ := Units.mk0 _ (basePolynomial_map_ne_zero ha)
    let ub : Lˣ := Units.mk0 _ (basePolynomial_map_ne_zero hb)
    have he : u = ua/ub := Units.ext hu'
    rw [he,splitCoverDegree_principal_div,
      splitCoverDegree_principal_basePolynomial D a ua rfl,
      splitCoverDegree_principal_basePolynomial D b ub rfl,sub_self]

end
end PrimeFieldFactorization.RiemannRoch
