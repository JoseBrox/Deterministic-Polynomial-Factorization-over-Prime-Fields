module

public import FactorizationAlgebra.RetainedRamifiedBlockOrder
public import FactorizationAlgebra.RetainedConstantExtensionSufficiency
public import FactorizationAlgebra.RetainedPrimaryReachedDescent
public import FactorizationAlgebra.RetainedIssuedPowerSplit
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Elementary descent of the exact norm target. The two cyclic
coboundaries are connected by the literal constant-extension norm
product, not an auxiliary transported divisor or a new norm solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial hiding map_div
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ElementaryNormDescent
noncomputable section

open FixedCoverCoordinates (ratMap ratMap_fraction ratMap_polynomial)
open RelativeCoboundaryBlocks (block block_value)

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n : ℕ}
local notation "q" => (n+1)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "Lk" => CoverFunctionField F q
local notation "Base" => RatFunc E
local notation "J" => algebraMap Base L
local notation "m" => Module.finrank K E
local notation "τ" => CoefficientFrobenius.scheduled E F q
local notation "θ" => FiniteField.frobeniusAlgHom K E
local notation "ψ" => CoefficientFrobenius.coefficients (AlgHom.toRingHom θ)

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
local instance : FiniteDimensional Base L := (AdjoinRoot.powerBasis (Fact.out : Irreducible
  (coverKummerPolynomial F₀ q)).ne_zero).finite
local notation "Gal" => L ≃ₐ[Base] L

variable (ζ : E) (hζ : IsPrimitiveRoot ζ (n+1))
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one

omit [Finite E] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
  [IsGalois (RatFunc E) L] in
private theorem coefficient_on_base (G : Base) : τ (J G) = J (ψ G) :=
  CoefficientFrobenius.action_of E F q θ G

omit [Finite E] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
  [IsGalois (RatFunc E) L] in
/-- Relative coefficient Frobenius fixes an actual embedded base rational word. -/
theorem embedded_scalar_fixed (G : RatFunc K) : τ (J (ratMap φ G)) = J (ratMap φ G) := by
  obtain ⟨p,d,_,rfl⟩ := RatFunc.induction_on (P := fun G =>
    ∃ (p d : K[X]), d ≠ 0 ∧ G = algebraMap K[X] (RatFunc K) p/algebraMap K[X] (RatFunc K) d)
    G (fun p d hd => ⟨p,d,hd,rfl⟩)
  rw [ratMap_fraction]
  change CoefficientFrobenius.action E F q θ (AdjoinRoot.of _ _) = _
  rw [CoefficientFrobenius.action_fraction,Polynomial.map_map,Polynomial.map_map,
    show (AlgHom.toRingHom θ).comp φ = φ from AlgHom.comp_algebraMap θ]
  rfl

include hζ in
omit [Finite E] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
  [IsGalois (RatFunc E) L] in
private theorem deck_commutes (hfix : θ ζ = ζ) : Function.Commute (τ : L → L) (σ : L → L) :=
  DFunLike.congr_fun (CoefficientFrobenius.commutes_deck E F q θ ζ hζ.pow_eq_one hfix)

include hζ in
omit [Finite E] [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
/-- The first cyclic Hilbert 90 is on the checked cover, not on
coefficient Frobenius. The coboundary sign is σ(b)/b. -/
theorem exists_deck_coboundary (hfix : θ ζ = ζ) (a : Lˣ)
    (G : RatFunc K) (hG : Algebra.norm Base (a : L) = ratMap φ G) :
    ∃ b : Lˣ, τ (a : L)/(a : L) = σ (b : L)/(b : L) := by
  classical
  have gen := coverKummer_selected_generator F₀ Fact.out ζ hζ
  let _ : IsCyclic Gal := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,eq_top_iff.mpr (fun δ _ => gen δ)⟩
  have hc (δ : Gal) : Function.Commute (τ : L → L) (δ : L → L) := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (gen δ))
    rw [← hi,AlgEquiv.coe_pow]
    exact (deck_commutes ζ hζ hfix).iterate_right i
  have hn : Algebra.norm Base (τ (a : L)) = Algebra.norm Base (a : L) := by
    apply (J).injective
    calc
      _ = ∏ δ : Gal, δ (τ (a : L)) := Algebra.norm_eq_prod_automorphisms _ _
      _ = ∏ δ : Gal, τ (δ (a : L)) := Finset.prod_congr rfl (fun δ _ => (hc δ _).symm)
      _ = τ (J (Algebra.norm Base (a : L))) := by rw [Algebra.norm_eq_prod_automorphisms,map_prod]
      _ = _ := hG.symm ▸ embedded_scalar_fixed (F := F) (n := n) G
  have H : Algebra.norm Base (τ (a : L)/(a : L)) = 1 := by
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,hn,mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)]
  obtain ⟨b,hb⟩ := groupCohomology.exists_div_of_norm_eq_one gen H
  refine ⟨b⁻¹,?_⟩
  rw [Units.val_inv_eq_inv_val,map_inv₀,inv_div_inv]
  exact hb.symm

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [IsGalois (RatFunc E) L] in
/-- The actual cover block of a base scalar is exactly the embedded
constant-extension product of that same rational scalar. -/
theorem block_scalar (p : Baseˣ) :
    (block F q m (Units.map (J).toMonoidHom p) : L) = J (ConstantExtensionNorm.cyclicProduct K E (p : Base)) := by
  have H (i : ℕ) : (τ^i) (J (p : Base)) = J ((ψ : Base → Base)^[i] (p : Base)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',RingHom.mul_def,RingHom.comp_apply,ih,Function.iterate_succ_apply',coefficient_on_base]
  rw [block_value,ConstantExtensionNorm.cyclicProduct,map_prod]
  exact Finset.prod_congr rfl (fun i _ => H i)

include hζ in
/-- Remove the same descended C by its literal constant-product
preimage, apply the second cyclic Hilbert 90, and descend the resulting
word with the norm G unchanged. -/
theorem norm_of_constant_product (hfix : θ ζ = ζ) (a b : Lˣ)
    (G : RatFunc K) (hG : Algebra.norm Base (a : L) = ratMap φ G)
    (hCob : τ (a : L)/(a : L) = σ (b : L)/(b : L))
    (C : (RatFunc K)ˣ) (hC : J (ratMap φ (C : RatFunc K)) = (block F q m b : L))
    (p : Baseˣ) (hp : ConstantExtensionNorm.cyclicProduct K E (p : Base) = ratMap φ (C : RatFunc K)) :
    ∃ v : Lˣ, ∃ d : Lkˣ,
      FixedCoverCoordinates.coverMap (E := E) F q (d : Lk) = (a : L)*(v : L)/σ (v : L) ∧
      Algebra.norm (RatFunc K) (d : Lk) = G := by
  let p' := Units.map (J).toMonoidHom p
  let b' := b/p'
  have hb' : (b' : L) = (b : L)/J (p : Base) := Units.val_div_eq_div_val _ _
  have hCob' : τ (a : L)/(a : L) = σ (b' : L)/(b' : L) := by
    rw [hCob,hb',map_div₀,AlgEquiv.commutes,
      div_div_div_cancel_right₀ ((_root_.map_ne_zero J).mpr p.ne_zero)]
  have hb1 : ∏ i ∈ Finset.range m, (τ^i) (b' : L) = 1 := by
    simp_rw [hb',map_div₀]
    rw [Finset.prod_div_distrib,← block_value F q m b,
      show (∏ i ∈ Finset.range m, (τ^i) (J (p : Base))) = (block F q m p' : L) from
        (block_value F q m p').symm,block_scalar,hp,hC,div_self (block F q m b).ne_zero]
  obtain ⟨v,hv⟩ := MarkedNormOrbit.exists_cyclic_div τ m Module.finrank_pos
    (CoefficientFrobenius.scheduled_orderOf E F q) b' hb1
  have htV : τ (v : L) = (b' : L)*(v : L) := (div_eq_iff v.ne_zero).mp hv
  have htA : τ (a : L) = σ (b' : L)/(b' : L)*(a : L) := (div_eq_iff a.ne_zero).mp hCob'
  have hsV : σ (v : L) ≠ 0 := (_root_.map_ne_zero σ).mpr v.ne_zero
  have hsB : σ (b' : L) ≠ 0 := (_root_.map_ne_zero σ).mpr b'.ne_zero
  let x := (a : L)*(v : L)/σ (v : L)
  have hFixed : x ≠ 0 ∧ τ x = x ∧ Algebra.norm Base x = Algebra.norm Base (a : L) := by
    refine ⟨div_ne_zero (mul_ne_zero a.ne_zero v.ne_zero) hsV,?_,?_⟩
    · unfold x
      rw [map_div₀,map_mul,deck_commutes ζ hζ hfix,htA,htV,map_mul]
      field_simp [hsV,hsB,b'.ne_zero]
    · have hV : Algebra.norm Base (v : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr v.ne_zero
      unfold x
      rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_eq_of_algEquiv,map_mul,
        mul_inv_cancel_right₀ hV]
  obtain ⟨d,hD,hn⟩ := FixedCoverCoordinates.descend_corrected F q ζ hζ.pow_eq_one a v hFixed
  exact ⟨v,d,hD,(ratMap φ).injective (hn.trans hG)⟩


section Geometry
open IsDedekindDomain UniqueFactorizationMonoid
variable {d j : ℕ} [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
local instance : FiniteDimensional (RatFunc K) Lk := (AdjoinRoot.powerBasis (Fact.out : Irreducible
  (coverKummerPolynomial F q)).ne_zero).finite
local notation "I" => algebraMap K[X] (RatFunc K)

set_option maxHeartbeats 1300000 in
include hs in
/-- Use the same old issued orbit, with the stripped root power at
each original mark. All places of the reduced C are accounted for
without transporting a single old divisor or basis into E. -/
theorem norm_of_issued_geometry (hq : ((q:ℕ):K) ≠ 0) (hprime : Nat.Prime q) (hOdd : Odd q)
    (W : SplitCoverDivisor F q) (u target : K[X]) (hu : u ≠ 0)
    (c : K) (hc : c ≠ 0) (hTarget : target = Polynomial.C c*u)
    (hDiv : postNormPrefix D W q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F q u) (basePolynomial_map_ne_zero hu)))
    (tp : Fin j → K) (hprod : F = ∏ i, (X-Polynomial.C (tp i)))
    (s : Fin j → ℤ)
    (hPowers : ∀ i, ∃ z : K, z ≠ 0 ∧
      let N := branchNormUnitPart F (I target) (s i)
      N.denom.eval (tp i) ≠ 0 ∧ N.num.eval (tp i)/N.denom.eval (tp i) = z^q)
    (a : Lˣ) (ha : Algebra.norm Base (a : L) = ratMap φ (I target)) :
    ∃ b : Lkˣ, Algebra.norm (RatFunc K) (b : Lk) = I target := by
  classical
  let ζ₀ := D.zeta
  let hζ₀ := splitInfinity_primitive D
  let ζ₁ := φ ζ₀
  let hζ₁ := ConstantPrimeComap.mapped_primitive (E := E) hζ₀
  have hfix : θ ζ₁ = ζ₁ := (θ).commutes ζ₀
  obtain ⟨b,hb⟩ := exists_deck_coboundary ζ₁ hζ₁ hfix a (I target) ha
  obtain ⟨_,_,C,hC⟩ := RelativeCoboundaryBlocks.full_block_descends F q ζ₁ hζ₁ hfix a b hb
  suffices H : ∃ p : Base, p ≠ 0 ∧ ConstantExtensionNorm.cyclicProduct K E p = ratMap φ (C : RatFunc K) by
    obtain ⟨p,hp,hPN⟩ := H
    let p' := Units.mk0 p hp
    obtain ⟨_,v,_,hv⟩ := norm_of_constant_product ζ₁ hζ₁ hfix a b (I target) ha hb C hC p' hPN
    exact ⟨v,hv⟩
  apply ConstantExtensionNorm.exists_preimage_of_prime_exponents K E (C : RatFunc K) C.ne_zero
  intro g hgM hgI _
  let g₀ : {g : K[X] // Irreducible g} := ⟨g,hgI⟩
  by_cases hBranch : g ∣ F
  · obtain ⟨i,_,hi⟩ := hgI.prime.exists_mem_finset_dvd (hprod ▸ hBranch)
    have hgEq : g = X-Polynomial.C (tp i) := Polynomial.eq_of_monic_of_associated hgM
      (monic_X_sub_C _) (hgI.associated_of_dvd (irreducible_X_sub_C _) hi)
    subst g
    let h := X-Polynomial.C (φ (tp i))
    have hmap : (g₀).val.map φ = h := by
      change ((X-Polynomial.C (tp i)) : K[X]).map φ = _
      rw [Polynomial.map_sub,map_X,map_C]
    have ht : (F₀).IsRoot (φ (tp i)) := by
      change (F.map φ).eval (φ (tp i)) = 0
      rw [eval_map_apply,show F.eval (tp i) = 0 from cubicBranch_originalRoot tp hprod i,map_zero]
    obtain ⟨z,hz,hD,hR⟩ := hPowers i
    have H := RamifiedBlockOrder.ramified_dvd_order (F := F) (n := n) (tp i) hs.map ht ζ₁ hζ₁
      (ConstantPrimeComap.degree_ne_zero (E := E) hq) hOdd ζ₀ z rfl hz a b (I target) (s i)
      ha hD hR hb C hC
    exact ⟨h,monic_X_sub_C _,irreducible_X_sub_C _,hmap.symm ▸ dvd_rfl,
      (ConstantBaseOrder.order_eq_signed_factor_counts g₀ hgM (C : RatFunc K)) ▸ H⟩
  · have hMapNZ : g.map φ ≠ 0 := Polynomial.map_ne_zero hgI.ne_zero
    have hNormFactors : normalizedFactors (g.map φ) ≠ 0 := fun H =>
      hgI.not_isUnit ((Polynomial.isUnit_map φ).mp ((normalizedFactors_eq_zero_iff hMapNZ).mp H))
    obtain ⟨h,hh⟩ := Multiset.exists_mem_of_ne_zero hNormFactors
    obtain ⟨hhI,hhM,hhD⟩ := (Polynomial.mem_normalizedFactors_iff hMapNZ).mp hh
    let h₀ : {h : E[X] // Irreducible h} := ⟨h,hhI⟩
    let _ : Fact (Irreducible h) := ⟨hhI⟩
    let S := CoverAffineIntegral F₀ q
    let _ : (affineBaseIdeal h).IsPrime := (coverPolynomialPlace h₀).isPrime
    let _ : FaithfulSMul E[X] S := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      intro x y he
      apply RatFunc.algebraMap_injective E
      apply (J).injective
      rw [← IsScalarTower.algebraMap_apply E[X] Base L,← IsScalarTower.algebraMap_apply E[X] Base L,
        IsScalarTower.algebraMap_apply E[X] S L,IsScalarTower.algebraMap_apply E[X] S L,he])
    obtain ⟨P⟩ := (Ideal.nonempty_primesOver (affineBaseIdeal h) :
      Nonempty (Ideal.primesOver (affineBaseIdeal h) S))
    let w := affinePrimeOverBase h P
    have hw : w.asIdeal.LiesOver (affineBaseIdeal h) := P.prop.2
    have H := OffBranchBlockOrder.issued_dvd_order D hs hq hprime W u target hu c hc hTarget hDiv
      g₀ h₀ hhD hBranch w hw a b C ha hb hC
    exact ⟨h,hhM,hhI,hhD,(ConstantBaseOrder.order_eq_signed_factor_counts g₀ hgM (C : RatFunc K)) ▸ H⟩

end Geometry


section Scheduled

open PrimaryReachedOwner (Tower Old Next scalar orbit_word_nonzero)
open FinishedFieldHandoff (Finished mapWord word_polynomial)
open PrimaryReachedDrive (Issued Returned)
open ReachedWindowNorm (AuxChart)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p ell : ℕ} [Fact (Nat.Prime p)]
variable (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "word" => denseCertificatePolynomial
variable [Fintype (Next T)]
variable {F₁ : (Next T)[X]} {d₁ u₁ s₁ m₁ : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F₁ (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F₁ (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F₁ (n+1))]
variable (D₁ : SplitKummerInfinityData F₁ (n+1) d₁) (hs₁ : F₁.Separable)
variable (hq₁ : ((n+1:ℕ):Next T) ≠ 0)

set_option maxHeartbeats 1800000 in
omit [Fact (Nat.Prime p)] in
/-- Fill the norm field of this same issued record, from its original
geometry and the genuine off-selected power receipts of its own
normalized target. There is no auxiliary mapped-support premise. -/
theorem returned_of_all_pass
    (b : Finished (Old T) q u₁ s₁) (hf : word (mapWord (scalar T) b.cover) = F₁)
    (ht : F₁.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F₁ q) (tp : Fin m₁ → KK) (hprod : F₁ = ∏ i, (X-C (tp i)))
    (I₁ : Issued T D₁ hs₁ hq₁ b W tp)
    (hPass : ∀ i, tp i ≠ scalar T b.selected → ∃ z : KK, z^q = (word I₁.target).eval (tp i)) :
    ∃ (R : Returned T D₁ hs₁ hq₁ b W tp), R.toIssued = I₁ := by
  classical
  let t := scalar T b.selected
  let A := PrimaryReachedDescent.issuedAuxChart T D₁ hs₁ hq₁ b hf ht W tp I₁
  let _ : FiniteDimensional KK A.E := A.finiteDim
  let _ : Finite A.E := Module.finite_of_finite (R := KK)
  let _ := A.irreducibleFact
  let _ := A.coverFiniteDim
  let _ := A.coverGalois
  have H := PrimaryReachedDescent.exists_issued_aux T D₁ hs₁ hq₁ b hf ht W tp I₁
  have hn : A.HasNorm I₁.out.ready.selected I₁.target b.r := AuxChart.choose_hasNorm H
  obtain ⟨_,a,_,ha,_,_,_,_,_⟩ := hn
  let f := algebraMap KK A.E
  let g := word I₁.target
  let J₁ := algebraMap KK[X] (RatFunc KK)
  have hN : Algebra.norm (RatFunc A.E) (a : CoverFunctionField A.polynomial q) = ratMap f (J₁ g) := by
    rw [ratMap_polynomial]
    exact ha.trans (congrArg (algebraMap A.E[X] (RatFunc A.E)) (word_polynomial f I₁.target))
  obtain ⟨hj,hformula⟩ := PrimaryReachedDescent.issued_shape T D₁ hs₁ hq₁ b hf W tp I₁
  let k := F₁.derivative.eval t ^ b.r / (I₁.geom.map (scalar T)).eval t
  let U := (I₁.geom*(X-C b.selected)^b.r).map (scalar T)
  have hk : k ≠ 0 := div_ne_zero (pow_ne_zero _ (stripRootDerivative F₁ hs₁ t ht)) hj
  have hU : U ≠ 0 := orbit_word_nonzero T b I₁.geom I₁.geometry.offmark
  have hTarget : g = C k*U := by
    unfold g U
    rw [hformula,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,mul_assoc]
  have hOwn : ∃ i, t = tp i := by
    rw [IsRoot.def,hprod,eval_prod] at ht
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ht
    exact ⟨i,by simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hi⟩
  obtain ⟨i,hi⟩ := hOwn
  have hAuth := ReachedScalarAuth.of_issued T D₁ hs₁ hq₁ b hf tp hprod i hi W
    I₁.geom I₁.geometry I₁.off_selected I₁.target I₁.normalizedTarget
  let weights : Fin m₁ → ℤ := fun i => roundedBranchWeight t (tp i) b.r
  have hRoots (i : Fin m₁) : ∃ z : KK, z ≠ 0 ∧
      let N := branchNormUnitPart F₁ (J₁ g) (weights i)
      N.denom.eval (tp i) ≠ 0 ∧ N.num.eval (tp i)/N.denom.eval (tp i) = z^q := by
    by_cases hh : tp i = t
    · refine ⟨1,one_ne_zero,hAuth.regular i,?_⟩
      rw [hAuth.residue i,roundedBranchScalar,ite_eq_left hh,one_pow]
    · obtain ⟨z,hz⟩ := hPass i hh
      have hR : roundedBranchScalar I₁.target t (tp i) = (word I₁.target).eval (tp i) := by
        rw [roundedBranchScalar,ite_eq_right hh,denseMarkedHasse_exact,taylor_coeff_zero]
      have hZ : z ≠ 0 := fun h0 => hAuth.nonzero i (by rw [hR,← hz,h0,zero_pow (Nat.succ_ne_zero n)])
      exact ⟨z,hZ,hAuth.regular i,(hAuth.residue i).trans (hR.trans hz.symm)⟩
  obtain ⟨v,hv⟩ := norm_of_issued_geometry D₁ hs₁ hq₁ T.prime T.odd W U g hU k hk hTarget
    I₁.geometry.orbit tp hprod weights hRoots a hN
  exact ⟨⟨I₁,⟨v,hv⟩⟩,rfl⟩

set_option maxHeartbeats 1500000 in
/-- Consume exactly the no-split observation of the existing native
guard. The solver, original target and failure branches are unchanged. -/
theorem returned_of_native_none [DecidableEq (Next T)] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]
    (reader : PrimeFieldScalarReader (K := Next T) p)
    (b : Finished (Old T) q u₁ s₁) (hf : word (mapWord (scalar T) b.cover) = F₁)
    (g : (ZMod p)[X]) (hF : F₁ = g.map (algebraMap (ZMod p) KK))
    (hm : g.Monic) (hS : g.Splits) (hSep : g.Separable) (hd : 1 < g.natDegree)
    (W : SplitCoverDivisor F₁ q) (tp : Fin m₁ → KK) (hprod : F₁ = ∏ i, (X-C (tp i)))
    (ht : F₁.IsRoot (scalar T b.selected)) (I₁ : Issued T D₁ hs₁ hq₁ b W tp)
    (hNone : IssuedPowerSplit.native reader (mapWord (scalar T) b.cover)
      (Fintype.card KK) q I₁.target = none) :
    ∃ (R : Returned T D₁ hs₁ hq₁ b W tp), R.toIssued = I₁ :=
  returned_of_all_pass T D₁ hs₁ hq₁ b hf ht W tp hprod I₁
    ((IssuedPowerSplit.issued_native_exact T D₁ hs₁ hq₁ reader b hf g hF hm hS hSep hd
      W tp hprod ht I₁).1.mp hNone)

end Scheduled

end
end PrimeFieldFactorization.RiemannRoch.ElementaryNormDescent
