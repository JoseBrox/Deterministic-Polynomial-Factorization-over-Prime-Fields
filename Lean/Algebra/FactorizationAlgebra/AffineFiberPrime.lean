module

public import FactorizationAlgebra.AffineIdealPresentation

/-! Exact two-generator ideals for finite fibres of the actual normalized
affine chart. The fibres may be ramified or have non-rational residue
fields. A residue factor is input; this is not a factoring routine. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain WithZero FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K k : Type} [Field K] [Field k] {F : K[X]} {q : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

/-- Send a raw polynomial into the actual integral closure. -/
def affinePrimeRawHom : K[X][X] →+* B :=
  (affineChartEquiv ζ hz hq hF).toRingHom.comp (AdjoinRoot.mk (equation F q))

theorem affinePrimeRawHom_surjective :
    Function.Surjective (affinePrimeRawHom (F := F) ζ hz hq hF) :=
  (affineChartEquiv ζ hz hq hF).surjective.comp AdjoinRoot.mk_surjective

theorem affinePrimeRawHom_C (a : K[X]) :
    affinePrimeRawHom (F := F) ζ hz hq hF (C a) = algebraMap K[X] B a :=
  (affineChartEquiv ζ hz hq hF).commutes a

/-- This actual normalized-ring map sends Y to the literal root of the
supplied residue polynomial. The lower coefficient ring is reduced by θ. -/
def affineFiberResidue (θ : K[X] →+* k) (φ : k[X])
    (hφ : φ ∣ (equation F q).map θ) : B →+* AdjoinRoot φ :=
  (AdjoinRoot.map θ (equation F q) φ hφ).comp (affineChartEquiv ζ hz hq hF).symm.toRingHom

theorem affineFiberResidue_value (θ : K[X] →+* k) (φ : k[X])
    (hφ : φ ∣ (equation F q).map θ) (a : K[X][X]) :
    affineFiberResidue ζ hz hq hF θ φ hφ (affinePrimeRawHom ζ hz hq hF a) =
      AdjoinRoot.mk φ (a.map θ) := by
  change AdjoinRoot.map θ (equation F q) φ hφ ((affineChartEquiv ζ hz hq hF).symm
    (affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) a))) = _
  rw [AlgEquiv.symm_apply_apply]
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem affineFiberResidue_surjective (θ : K[X] →+* k) (hθ : Function.Surjective θ)
    (φ : k[X]) (hφ : φ ∣ (equation F q).map θ) :
    Function.Surjective (affineFiberResidue ζ hz hq hF θ φ hφ) := by
  intro z
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨b,rfl⟩ := map_surjective θ hθ a
  exact ⟨affinePrimeRawHom ζ hz hq hF b, affineFiberResidue_value ζ hz hq hF θ φ hφ b⟩

/-- There are exactly these two needed generators. No choice of a
monogenic basis of a different order or an unramified fibre is assumed. -/
def affineFiberGenIdeal (π : K[X]) (liftφ : K[X][X]) : Ideal B :=
  Ideal.span {affinePrimeRawHom ζ hz hq hF (C π), affinePrimeRawHom ζ hz hq hF liftφ}

theorem affineFiberGenIdeal_rawIdealSpan (π : K[X]) (liftφ : K[X][X]) :
    affineFiberGenIdeal ζ hz hq hF π liftφ = rawIdealSpan ζ hz hq hF [C π,liftφ] := by
  unfold affineFiberGenIdeal rawIdealSpan
  congr 1
  ext x
  constructor
  · intro hx
    rcases (show x = affinePrimeRawHom ζ hz hq hF (C π) ∨
      x = affinePrimeRawHom ζ hz hq hF liftφ by simpa using hx) with rfl | rfl
    · exact ⟨C π, List.mem_cons_self, rfl⟩
    · exact ⟨liftφ, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · rintro ⟨a,ha,rfl⟩
    change a ∈ [C π,liftφ] at ha
    rcases (List.mem_cons.mp ha) with rfl | ha
    · exact Set.mem_insert _ _
    · have ha' := List.mem_singleton.mp ha
      subst a
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private theorem affineFiberMap_polynomial_zero (θ : K[X] →+* k) (π : K[X])
    (hπ : ∀ a, θ a = 0 ↔ π ∣ a) (a : K[X][X]) :
    a.map θ = 0 ↔ C π ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  simp_rw [← hπ, ← coeff_map]
  refine ⟨fun h i => by rw [h, coeff_zero], fun h => ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  exact fun i => h i

theorem affineFiberResidue_ker (θ : K[X] →+* k) (hθ : Function.Surjective θ)
    (π : K[X]) (hπ : ∀ a, θ a = 0 ↔ π ∣ a) (φ : k[X])
    (hφ : φ ∣ (equation F q).map θ) (liftφ : K[X][X]) (hlift : liftφ.map θ = φ) :
    RingHom.ker (affineFiberResidue ζ hz hq hF θ φ hφ) =
        affineFiberGenIdeal ζ hz hq hF π liftφ := by
  let V := affinePrimeRawHom (F := F) ζ hz hq hF
  let ρ := affineFiberResidue ζ hz hq hF θ φ hφ
  let I := affineFiberGenIdeal ζ hz hq hF π liftφ
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := affinePrimeRawHom_surjective ζ hz hq hF x
    change ρ (V a) = 0 at hx
    rw [affineFiberResidue_value, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨b,hb⟩ := hx
    obtain ⟨d,hd⟩ := map_surjective θ hθ b
    have H : (a-liftφ*d).map θ = 0 := by rw [Polynomial.map_sub, Polynomial.map_mul, hlift, hd, hb, sub_self]
    obtain ⟨e,he⟩ := (affineFiberMap_polynomial_zero θ π hπ (a-liftφ*d)).mp H
    have ha : a = C π*e + liftφ*d := sub_eq_iff_eq_add.mp he
    change V a ∈ I
    rw [ha,map_add,map_mul,map_mul]
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp [V])))
      (I.mul_mem_right _ (Ideal.subset_span (by simp [V])))
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (show x = V (C π) ∨ x = V liftφ by simpa [V] using hx) with rfl | rfl
    · change ρ (V (C π)) = 0
      rw [affineFiberResidue_value, Polynomial.map_C, (hπ _).mpr dvd_rfl, C_0, map_zero]
    · change ρ (V liftφ) = 0
      rw [affineFiberResidue_value, hlift, AdjoinRoot.mk_self]

variable {π : K[X]}

theorem affineFiberGenIdeal_maximal (θ : K[X] →+* k) (hθ : Function.Surjective θ)
    (hπ : ∀ a, θ a = 0 ↔ π ∣ a) (φ : k[X]) (hi : Irreducible φ)
    (hφ : φ ∣ (equation F q).map θ) (liftφ : K[X][X]) (hlift : liftφ.map θ = φ) :
    (affineFiberGenIdeal ζ hz hq hF π liftφ).IsMaximal := by
  let : Fact (Irreducible φ) := ⟨hi⟩
  rw [← affineFiberResidue_ker ζ hz hq hF θ hθ π hπ φ hφ liftφ hlift]
  exact RingHom.ker_isMaximal_of_surjective _
    (affineFiberResidue_surjective ζ hz hq hF θ hθ φ hφ)

/-- For the actual residue field of a downstairs irreducible π, the same
two raw polynomials generate the kernel of the canonical quotient map. -/
theorem affineFiberPrimeGenerators_ker (π : K[X]) [Fact (Irreducible π)]
    (φ : (AdjoinRoot π)[X])
    (hφ : φ ∣ (equation F q).map (AdjoinRoot.mk π)) (liftφ : K[X][X])
    (hlift : liftφ.map (AdjoinRoot.mk π) = φ) :
    RingHom.ker (affineFiberResidue ζ hz hq hF (AdjoinRoot.mk π) φ hφ) =
      affineFiberGenIdeal ζ hz hq hF π liftφ :=
  affineFiberResidue_ker ζ hz hq hF _ AdjoinRoot.mk_surjective π
    (fun _ => AdjoinRoot.mk_eq_zero) φ hφ liftφ hlift

/-- Agreement with the existing labelled evaluation, including y=0 in
a ramified fibre. The map is on the same integral closure as the divisor. -/
theorem affineMarkGenerators_ker (x y : K) (h : y ^ q = F.eval x) :
    RingHom.ker ((evalPoint F q x y h).toRingHom.comp
      (affineChartEquiv ζ hz hq hF).symm.toRingHom) =
      affineFiberGenIdeal ζ hz hq hF (X-C x) (X-C (C y)) := by
  let θ := evalRingHom x
  let φ : K[X] := X-C y
  have hθ : Function.Surjective θ := fun y => ⟨C y, eval_C⟩
  have hπ (a : K[X]) : θ a = 0 ↔ X-C x ∣ a := dvd_iff_isRoot.symm
  have hφ : φ ∣ (equation F q).map θ := by
    apply dvd_iff_isRoot.mpr
    simp [equation, θ, h]
  have hlift : (X-C (C y) : K[X][X]).map θ = φ := by simp [θ,φ]
  rw [← affineFiberResidue_ker ζ hz hq hF θ hθ _ hπ φ hφ _ hlift]
  ext z
  obtain ⟨a,rfl⟩ := affinePrimeRawHom_surjective ζ hz hq hF z
  simp only [RingHom.mem_ker, affineFiberResidue_value, AdjoinRoot.mk_eq_zero]
  rw [show ((evalPoint F q x y h).toRingHom.comp
      (affineChartEquiv ζ hz hq hF).symm.toRingHom)
        (affinePrimeRawHom ζ hz hq hF a) = a.eval₂ θ y by
    change evalPoint F q x y h ((affineChartEquiv ζ hz hq hF).symm
      (affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) a))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact evalPoint_mk F q x y h a]
  rw [dvd_iff_isRoot, IsRoot, eval_map]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance instAffineFiberDedekind : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- A supplied irreducible fibre factor produces a nonzero prime of the
actual normalized chart with the exact downstairs contraction. -/
theorem affineFiberFactor_actualPlace (π : K[X]) [Fact (Irreducible π)]
    (φ : (AdjoinRoot π)[X]) (hi : Irreducible φ)
    (hφ : φ ∣ (equation F q).map (AdjoinRoot.mk π)) (liftφ : K[X][X])
    (hlift : liftφ.map (AdjoinRoot.mk π) = φ) :
    ∃ p : P, p.asIdeal = affineFiberGenIdeal ζ hz hq hF π liftφ ∧
      p.asIdeal.under K[X] = Ideal.span {π} := by
  let : Fact (Irreducible φ) := ⟨hi⟩
  let I := affineFiberGenIdeal ζ hz hq hF π liftφ
  have hm : I.IsMaximal := affineFiberGenIdeal_maximal ζ hz hq hF
    (AdjoinRoot.mk π) AdjoinRoot.mk_surjective (fun _ => AdjoinRoot.mk_eq_zero) φ hi hφ liftφ hlift
  have hn : I ≠ ⊥ := by
    have H : affinePrimeRawHom ζ hz hq hF (C π) ∈ I := Ideal.subset_span (by simp)
    intro hb
    rw [hb, Ideal.mem_bot, affinePrimeRawHom_C] at H
    have E := congrArg (algebraMap B L) H
    rw [← IsScalarTower.algebraMap_apply K[X] B L, map_zero,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) L] at E
    exact ((map_ne_zero (algebraMap (RatFunc K) L)).mpr
      (RatFunc.algebraMap_ne_zero (Fact.out : Irreducible π).ne_zero)) E
  refine ⟨⟨I,hm.isPrime,hn⟩,rfl, ?_⟩
  ext a
  change algebraMap K[X] B a ∈ affineFiberGenIdeal ζ hz hq hF π liftφ ↔ a ∈ Ideal.span {π}
  rw [← affineFiberPrimeGenerators_ker ζ hz hq hF π φ hφ liftφ hlift,
    ← affinePrimeRawHom_C ζ hz hq hF a, RingHom.mem_ker, affineFiberResidue_value,
    Polynomial.map_C, AdjoinRoot.mk_C, Ideal.mem_span_singleton]
  change AdjoinRoot.of φ (AdjoinRoot.mk π a) = 0 ↔ π ∣ a
  rw [map_eq_zero_iff _ (AdjoinRoot.of φ).injective, AdjoinRoot.mk_eq_zero]

/-- Every actual finite place admits a residue factor at its actual
downstairs contraction, including when that fibre is not squarefree.
This is existence/authentication; the place is not decoded computationally. -/
theorem affineActualPrimeGenerators (p : P) (π : K[X]) [Fact (Irreducible π)]
    (hp : Ideal.span {π} = p.asIdeal.under K[X]) :
    ∃ (φ : (AdjoinRoot π)[X]) (liftφ : K[X][X]),
      Irreducible φ ∧ φ ∣ (equation F q).map (AdjoinRoot.mk π) ∧
        liftφ.map (AdjoinRoot.mk π) = φ ∧
        affineFiberGenIdeal ζ hz hq hF π liftφ = p.asIdeal := by
  let V := affinePrimeRawHom (F := F) ζ hz hq hF
  let θ := AdjoinRoot.mk π
  let R := Polynomial.mapRingHom θ
  let J := p.asIdeal.comap V
  have hV : Function.Surjective V := affinePrimeRawHom_surjective ζ hz hq hF
  have hR : Function.Surjective R := map_surjective θ AdjoinRoot.mk_surjective
  let : J.IsMaximal := Ideal.comap_isMaximal_of_surjective V hV
  have hπ : V (C π) ∈ p.asIdeal := by
    change affinePrimeRawHom ζ hz hq hF (C π) ∈ _
    rw [affinePrimeRawHom_C]
    change π ∈ p.asIdeal.under K[X]
    rw [← hp]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hk : RingHom.ker R ≤ J := by
    intro a ha
    have H : a.map θ = 0 := ha
    obtain ⟨b,hb⟩ := (affineFiberMap_polynomial_zero θ π (fun _ => AdjoinRoot.mk_eq_zero) a).mp H
    change V a ∈ p.asIdeal
    rw [hb,map_mul]
    exact p.asIdeal.mul_mem_right _ hπ
  let I := J.map R
  let : I.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hR hk
  let φ := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {φ} = I := Ideal.span_singleton_generator I
  have hi : Irreducible φ := by
    apply (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField (Polynomial.not_isField _)).mpr
    change (Ideal.span {φ}).IsMaximal
    rw [hI]
    infer_instance
  have hd : φ ∣ (equation F q).map θ := by
    apply Ideal.mem_span_singleton.mp
    rw [hI]
    apply Ideal.mem_map_of_mem R
    change V (equation F q) ∈ p.asIdeal
    change affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) (equation F q)) ∈ _
    rw [AdjoinRoot.mk_self,map_zero]
    exact p.asIdeal.zero_mem
  have hφI : φ ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton φ)
  obtain ⟨liftφ,hliftP,hlift⟩ := (Ideal.mem_map_iff_of_surjective R hR).mp hφI
  refine ⟨φ,liftφ,hi,hd,hlift, ?_⟩
  refine (affineFiberGenIdeal_maximal ζ hz hq hF θ AdjoinRoot.mk_surjective
    (fun _ => AdjoinRoot.mk_eq_zero) φ hi hd liftφ hlift).eq_of_le p.isPrime.ne_top' ?_
  apply Ideal.span_le.mpr
  intro z hz₁
  rcases (show z = V (C π) ∨ z = V liftφ by simpa [V] using hz₁) with rfl | rfl
  · exact hπ
  · exact hliftP

/-- Apply the previous statement to the actual normalized downstairs
polynomial of a place; there is no separate place-matching premise. -/
theorem affineActualPrimeDownstairsGenerators (p : P) :
    let π := affinePrimeBasePolynomial p
    ∃ (φ : (AdjoinRoot π)[X]) (liftφ : K[X][X]),
      Irreducible φ ∧ φ ∣ (equation F q).map (AdjoinRoot.mk π) ∧
        liftφ.map (AdjoinRoot.mk π) = φ ∧
        affineFiberGenIdeal ζ hz hq hF π liftφ = p.asIdeal := by
  let π := affinePrimeBasePolynomial p
  have hp : Ideal.span {π} = p.asIdeal.under K[X] := affinePrimeBasePolynomial_span p
  have hm : π.Monic := affinePrimeBasePolynomial_monic p
  have hP : (Ideal.span {π}).IsPrime := by rw [hp]; infer_instance
  have hi : Irreducible π := ((Ideal.span_singleton_prime hm.ne_zero).mp hP).irreducible
  let : Fact (Irreducible π) := ⟨hi⟩
  exact affineActualPrimeGenerators ζ hz hq hF p π hp

/-- Direct generator-list shape for the existing corrected prime-power
product presentation. Its existence is not a procedure for reading labels. -/
theorem affineActualPrimeDownstairs_rawIdealSpan (p : P) :
    let π := affinePrimeBasePolynomial p
    ∃ (φ : (AdjoinRoot π)[X]) (liftφ : K[X][X]),
       Irreducible φ ∧ φ ∣ (equation F q).map (AdjoinRoot.mk π) ∧
        liftφ.map (AdjoinRoot.mk π) = φ ∧
        rawIdealSpan ζ hz hq hF [C π,liftφ] = p.asIdeal := by
  obtain ⟨φ,liftφ,hi,hd,hlift,hspan⟩ :=
    affineActualPrimeDownstairsGenerators ζ hz hq hF p
  exact ⟨φ,liftφ,hi,hd,hlift,(affineFiberGenIdeal_rawIdealSpan ζ hz hq hF _ _).symm.trans hspan⟩

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The rational ramification mark already used for correction is the
same global place, not merely an isomorphic construction or equal rank. -/
theorem affineBranchGlobalPlace_generators (t : K) (hp : (0 : K)^q = F.eval t)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    (branchGlobalPlace F q t hp ht hs).asIdeal =
      affineFiberGenIdeal ζ hz hq hF (X-C t) X := by
  let V := affinePrimeRawHom (F := F) ζ hz hq hF
  let f := (evalPoint F q t 0 hp).toRingHom.comp
    (affineChartEquiv ζ hz hq hF).symm.toRingHom
  have hf : Function.Surjective f := by
    intro z
    refine ⟨affineChartEquiv ζ hz hq hF (algebraMap K (Chart F q) z), ?_⟩
    change evalPoint F q t 0 hp ((affineChartEquiv ζ hz hq hF).symm
      (affineChartEquiv ζ hz hq hF (algebraMap K (Chart F q) z))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (evalPoint F q t 0 hp).commutes z
  have hk : RingHom.ker f = affineFiberGenIdeal ζ hz hq hF (X-C t) X := by
    simpa [f] using affineMarkGenerators_ker ζ hz hq hF t 0 hp
  have hmax : (affineFiberGenIdeal ζ hz hq hF (X-C t) X).IsMaximal :=
    hk ▸ RingHom.ker_isMaximal_of_surjective f hf
  let p := branchGlobalPlace F q t hp ht hs
  symm
  apply hmax.eq_of_le p.isPrime.ne_top'
  apply Ideal.span_le.mpr
  intro z hz₁
  rcases (show z = V (C (X-C t)) ∨ z = V X by simpa [V] using hz₁) with rfl | rfl
  · change affinePrimeRawHom ζ hz hq hF (C (X-C t)) ∈ (branchGlobalPlace F q t hp ht hs).asIdeal
    rw [branchGlobalPlace_mem, affinePrimeRawHom_C, ← IsScalarTower.algebraMap_apply K[X] B L]
    exact branchValuation_base_parameter_lt_one F q t hp ht hs
  · change V X ∈ (branchGlobalPlace F q t hp ht hs).asIdeal
    rw [branchGlobalPlace_mem]
    have E : algebraMap B L (V X) = branchFieldMap F q t hp (branchY F q t hp) := by
      change algebraMap B L (affineChartEquiv ζ hz hq hF
        (AdjoinRoot.mk (equation F q) X)) = _
      rw [affineChartEquiv_value, AdjoinRoot.mk_X, coverMarkFieldMap_on_chart]
      rfl
    rw [E, (branchValuation_of_signedUnit F q t hp ht hs _ 1 1 (by simp)).1,
      ← exp_zero, exp_lt_exp]
    norm_num

end
end PrimeFieldFactorization.RiemannRoch
