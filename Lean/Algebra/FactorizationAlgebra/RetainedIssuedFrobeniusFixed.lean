module

public import FactorizationAlgebra.RetainedAffineFieldExtension
public import FactorizationAlgebra.RetainedFinitePlaceFrobenius
public import FactorizationAlgebra.RetainedInfinityPlaceFrobenius

/-! A finished packet comes from the scheduled base. Its embedded
columns and their integral ideal are relatively Frobenius-invariant.
This does not fix each finite prime in that ideal. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFrobeniusFixed

noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable (F : K[X]) (q : ℕ)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "A" => Chart F q
local notation "A₀" => Chart F₀ q
local notation "B" => CoverAffineIntegral F q
local notation "B₀" => CoverAffineIntegral F₀ q
local notation "H" => equation F q
local notation "H₀" => equation F₀ q
local notation "L₀" => CoverFunctionField F₀ q
local notation "τ" => MarkedCoefficientFrobenius.chart E F q
local notation "θ" => AffineFieldExtension.chartMap φ F q
local notation "fr" => FiniteField.frobeniusAlgHom K E

omit [Finite E] in
/-- The actual coefficient action fixes the image of the old
affine chart, with X and Y in their unchanged basis positions. -/
theorem chart_comp : (τ).comp θ = θ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change τ (θ (algebraMap K[X] A p)) = θ (algebraMap K[X] A p)
    rw [AffineFieldExtension.chartMap_base,AdjoinRoot.algebraMap_eq,
      MarkedCoefficientFrobenius.chart_of,Polynomial.map_map]
    rw [show (fr).toRingHom.comp φ = φ from AlgHom.comp_algebraMap fr]
  · change τ (θ (yCoord F q)) = θ (yCoord F q)
    rw [AffineFieldExtension.chartMap_y,MarkedCoefficientFrobenius.chart_Y]

omit [Finite E] in
theorem chart_ideal_fixed (I : Ideal A) : (I.map θ).map τ = I.map θ := by
  rw [Ideal.map_map,chart_comp]

variable [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (ζ₀ : E) (hz₀ : IsPrimitiveRoot ζ₀ q) (hq₀ : (q : E) ≠ 0) (hF₀ : Squarefree (F.map (algebraMap K E)))
local notation "ρ" => AffineFieldExtension.affineMap φ F q ζ hz hq hF ζ₀ hz₀ hq₀ hF₀
local notation "σ₀" => FinitePlaceFrobenius.integralEquiv E F q ζ₀ hz₀ hq₀ hF₀

/-- The concrete field-embedding chart square conjugates to the
concrete relative automorphism on the normalized affine ring. -/
theorem integral_comp : (σ₀).toRingHom.comp ρ = ρ := by
  apply RingHom.ext
  intro x
  let e₀ := affineChartEquiv ζ₀ hz₀ hq₀ hF₀
  let y := (affineChartEquiv ζ hz hq hF).symm x
  change e₀ ((FinitePlaceFrobenius.chartEquiv E F q)
    (e₀.symm (e₀ (θ y)))) = e₀ (θ y)
  rw [AlgEquiv.symm_apply_apply]
  apply congrArg e₀
  change τ (θ y) = θ y
  exact DFunLike.congr_fun (chart_comp (E := E) F q) y

/-- This fixes the actual extended ideal even at an old finite place
whose several new primes are permuted rather than fixed. -/
theorem integral_ideal_fixed (I : Ideal B) : (I.map ρ).map (σ₀).toRingHom = I.map ρ := by
  rw [Ideal.map_map,integral_comp]

end

section Finished
variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n d s u : ℕ}
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "B" => CoverAffineIntegral F Q
local notation "B₀" => CoverAffineIntegral F₀ Q
local notation "L₀" => CoverFunctionField F₀ Q
local notation "P₀" => HeightOneSpectrum B₀
local notation "V" => SplitCoverDivisor F₀ Q
variable [source : Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [target : Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (D₀ : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (hs₀ : (F.map (algebraMap K E)).Separable) (hq₀ : ((n+1 : ℕ) : E) ≠ 0)
local notation "ζ" => splitInfinity_primitive D
local notation "ζ₀" => splitInfinity_primitive D₀
local notation "ρ" => AffineFieldExtension.affineMap φ F Q D.zeta ζ hq hs.squarefree
  D₀.zeta ζ₀ hq₀ hs₀.squarefree
local notation "σ₀" => FinitePlaceFrobenius.integralEquiv E F Q D₀.zeta ζ₀ hq₀ hs₀.squarefree
local notation "dec" => @DenseRefreshMod.read K _ F n d source D hs hq _
local notation "dec₀" => @DenseRefreshMod.read E _ F₀ n d target D₀ hs₀ hq₀ _
local notation "order" => coverAffinePrincipalCoeff F₀ Q
local notation "perm" => FinitePlaceFrobenius.pullback E F Q D₀.zeta ζ₀ hq₀ hs₀.squarefree

/-- The actual coefficient-embedded finished packet still has its
literal ordered columns. Their scalar-extension span is the very
Frobenius-invariant ideal, not a basis selected independently. -/
theorem finished_fixed (p : FinishedFieldHandoff.Finished K Q u s) (I : Ideal B)
    (hSpan : Submodule.span K[X] (Set.range fun i => dec (DenseRefreshPivot.rows p.seed i)) =
      I.restrictScalars K[X]) :
    let rows := fun i => dec₀ (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState φ p.seed) i)
    (∀ i, σ₀ (rows i) = rows i) ∧
    Submodule.span E[X] (Set.range rows) = (I.map ρ).restrictScalars E[X] ∧
    (I.map ρ).map (σ₀).toRingHom = I.map ρ := by
  refine ⟨?_,AffineFieldExtension.finished_span φ D hs hq D₀ hs₀ hq₀ p I hSpan,
    integral_ideal_fixed F Q D.zeta ζ hq hs.squarefree D₀.zeta ζ₀ hq₀ hs₀.squarefree I⟩
  intro i
  change σ₀ (dec₀ (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState φ p.seed) i)) =
    dec₀ (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState φ p.seed) i)
  rw [AffineFieldExtension.read_mapped_bank φ D hs hq D₀ hs₀ hq₀]
  exact DFunLike.congr_fun (integral_comp F Q D.zeta ζ hq hs.squarefree D₀.zeta ζ₀ hq₀ hs₀.squarefree) _

variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]

omit source in
/-- A fixed effective ideal implies constant multiplicities along
the actual relative place permutation, including moving places.
Use the least order attained by the ideal at each place. -/
theorem effective_exponent_fixed (v : P₀ →₀ ℕ)
    (hFixed : (effectiveAffineIdeal v).map (σ₀).toRingHom = effectiveAffineIdeal v)
    (p : P₀) : v (perm p) = v p := by
  let I := effectiveAffineIdeal v
  let eB := σ₀
  have hImage {x : B₀} (hx : x ∈ I) : eB x ∈ I := by
    change I.map (eB.toRingHom) = I at hFixed
    rw [← hFixed]
    exact Ideal.mem_map_of_mem eB.toRingHom hx
  have hOrder (x : B₀) :
      order (algebraMap B₀ L₀ (eB x)) p =
        order (algebraMap B₀ L₀ x) (perm p) := by
    rw [← FinitePlaceFrobenius.integralEquiv_field E F Q D₀.zeta ζ₀ hq₀ hs₀.squarefree]
    exact FinitePlaceFrobenius.affine_coefficient E F Q D₀.zeta ζ₀ hq₀ hs₀.squarefree p _
  obtain ⟨x,hx,hx₀,hxord⟩ := effectiveAffineIdeal_attains_order v (perm p)
  obtain ⟨y,hy,hy₀,hyord⟩ := effectiveAffineIdeal_attains_order v p
  apply Int.ofNat.inj
  apply le_antisymm
  · have hy' : y ∈ I.map eB.toRingHom := hFixed.symm ▸ hy
    obtain ⟨z,hz,hzy⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp hy'
    change eB z = y at hzy
    have hz₀ : z ≠ 0 := fun h => hy₀ (hzy.symm.trans (h ▸ eB.map_zero))
    have R := ((effectiveAffineIdeal_mem_iff_orders v z).mp hz).resolve_left hz₀ (perm p)
    rw [← hOrder,hzy,hyord] at R
    exact R
  · have hx'₀ : eB x ≠ 0 := fun h => hx₀ (eB.injective (h.trans eB.map_zero.symm))
    have R := ((effectiveAffineIdeal_mem_iff_orders v (eB x)).mp (hImage hx)).resolve_left hx'₀ p
    rw [hOrder,hxord] at R
    exact R

/-- On the exact transported effective divisor of the issued bank,
the finite coefficients are fixed and the uniform signed infinity
coefficients are unchanged under the actual Laurent permutation.
No arbitrary new prime is identified with a former base prime. -/
theorem finished_divisor_fixed (p : FinishedFieldHandoff.Finished K Q u s) (I : Ideal B)
    (hSource : Submodule.span K[X] (Set.range fun i => dec (DenseRefreshPivot.rows p.seed i)) =
      I.restrictScalars K[X])
    (W : V) (hEff : ∀ p : P₀, 0 ≤ W (.inl p)) (hInf : ∀ i : J, W (.inr i) = p.inf)
    (hTarget : Submodule.span E[X] (Set.range fun i =>
      dec₀ (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState φ p.seed) i)) =
        (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars E[X]) :
    ∀ x : P₀ ⊕ J,
      W (Sum.map perm ((InfinityPlaceFrobenius.sheetPermutation (K := K) D₀).symm) x) = W x := by
  have hFixed := (finished_fixed D hs hq D₀ hs₀ hq₀ p I hSource).2.2
  have hSpan := (finished_fixed D hs hq D₀ hs₀ hq₀ p I hSource).2.1
  have hI : I.map ρ = effectiveAffineIdeal (roundedOrbitExponents W) := by
    ext x
    change x ∈ (I.map ρ).restrictScalars E[X] ↔ x ∈
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars E[X]
    rw [← hSpan,hTarget]
  rw [hI] at hFixed
  intro x
  cases x with
  | inl p =>
    have H := effective_exponent_fixed D₀ hs₀ hq₀ (roundedOrbitExponents W) hFixed p
    have H' := congrArg (fun x : ℕ => (x : ℤ)) H
    change ((W (.inl (perm p))).toNat : ℤ) = ((W (.inl p)).toNat : ℤ) at H'
    simpa only [Sum.map_inl,Int.toNat_of_nonneg (hEff p),Int.toNat_of_nonneg (hEff (perm p))] using H'
  | inr i => exact (hInf _).trans (hInf i).symm

end Finished
end PrimeFieldFactorization.RiemannRoch.IssuedFrobeniusFixed
