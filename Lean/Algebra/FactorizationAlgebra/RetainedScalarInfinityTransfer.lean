module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import FactorizationAlgebra.RetainedMountedOwnerLive

/-! The same cover function retains its order after coefficient
extension at each literal named split infinity sheet. The proof uses
the actual normalized Laurent embeddings, not an identification of
finite primes or a new chosen witness. -/

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScalarInfinityTransfer
noncomputable section

open FixedCoverCoordinates (ratMap ratMap_fraction coverMap coverMap_of coverMap_y)

/-- Extend Laurent coefficients without changing any exponent. -/
def laurentMap {K E : Type*} [Field K] [Field E] (e : K →+* E) :
    LaurentSeries K →+* LaurentSeries E where
  toFun x := x.map e
  map_zero' := by ext i; simp
  map_one' := by ext i; simp
  map_add' x y := by ext i; exact map_add e _ _
  map_mul' x y := HahnSeries.map_mul e.toNonUnitalRingHom

section Laurent

variable {K E : Type*} [Field K] [Field E] (e : K →+* E)

theorem laurent_coeff (x : LaurentSeries K) (i : ℤ) :
    (laurentMap e x).coeff i = e (x.coeff i) := rfl

theorem laurent_single (i : ℤ) (c : K) :
    laurentMap e (HahnSeries.single i c) = HahnSeries.single i (e c) := by
  ext j
  rw [laurent_coeff]
  simp only [HahnSeries.coeff_single]
  by_cases h : j=i <;> simp [h]

theorem laurent_order (x : LaurentSeries K) :
    (laurentMap e x).order = x.order := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [map_zero,HahnSeries.order_zero,HahnSeries.order_zero]
  let y := laurentMap e x
  have hy : y ≠ 0 := (map_ne_zero (laurentMap e)).mpr hx
  have h₁ : x.coeff x.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hx
  have h₂ : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [laurent_coeff]
    exact (map_ne_zero e).mpr h₁
  · apply HahnSeries.order_le_of_coeff_ne_zero
    intro hz
    exact h₂ (by dsimp only [y]; rw [laurent_coeff,hz,map_zero])

theorem laurent_powerSeries (P : PowerSeries K) :
    laurentMap e (infinityPS P) = infinityPS (PowerSeries.map e P) := by
  ext i
  rw [laurent_coeff]
  change e ((P : LaurentSeries K).coeff i) =
    ((PowerSeries.map e P : PowerSeries E) : LaurentSeries E).coeff i
  rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe]
  split_ifs
  · rw [map_zero]
  · exact (PowerSeries.coeff_map _ _ _).symm

theorem laurent_polynomial (P : K[X]) :
    laurentMap e (infinityPolynomialMap P) = infinityPolynomialMap (P.map e) := by
  have h : (laurentMap e).comp infinityPolynomialMap =
      infinityPolynomialMap.comp (Polynomial.mapRingHom e) := by
    apply Polynomial.ringHom_ext
    · intro c
      change laurentMap e (infinityPolynomialMap (C c)) = infinityPolynomialMap ((C c).map e)
      rw [Polynomial.map_C]
      change laurentMap e (eval₂ infinityConst (infinityZ : LaurentSeries K)⁻¹ (C c)) =
        eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ (C (e c))
      rw [eval₂_C,eval₂_C]
      exact laurent_powerSeries e (PowerSeries.C c) |>.trans
        (congrArg infinityPS (PowerSeries.map_C e c))
    · change laurentMap e (infinityPolynomialMap X) = infinityPolynomialMap (X.map e)
      rw [Polynomial.map_X]
      change laurentMap e (eval₂ infinityConst (infinityZ : LaurentSeries K)⁻¹ X) =
        eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ X
      simp only [eval₂_X,map_inv₀,laurent_single,map_one]
  exact DFunLike.congr_fun h P

end Laurent

theorem laurent_rational {K E : Type} [Field K] [Field E] (e : K →+* E) (z : RatFunc K) :
    laurentMap e (infinityRatFuncMap z) = infinityRatFuncMap (ratMap e z) := by
  induction z using RatFunc.induction_on with
  | f P Q _ =>
    rw [ratMap_fraction]
    simp only [map_div₀,infinityRatFuncMap_ofPolynomial,laurent_polynomial]

section Chart

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {F : K[X]} {q d : ℕ}
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F q
local notation "L'" => CoverFunctionField F' q
variable (D : SplitKummerInfinityData F q d)
variable (D' : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
variable (hq' : (q : E) ≠ 0) (hz : algebraMap K E D.zeta = D'.zeta)

include hq' in
/-- Uniqueness of the normalized Hensel root identifies the two series,
with no chosen matching of Laurent factors. -/
theorem hensel_map : PowerSeries.map e D.S = D'.S := by
  apply normalizedHensel_unique q hq'
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,D.constant_eq,map_one]
  · exact D'.constant_eq
  · rw [← map_pow,D.hensel_eq,D'.hensel_eq]
    ext i
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_reverse,
      coeff_reverse,natDegree_map_eq_of_injective (e).injective,coeff_map]

include hq' hz in
theorem sheet_root_map (i : Fin q) : laurentMap e (infinityY D i) = infinityY D' i := by
  have hα : e (D.alpha i) = D'.alpha i := by rw [D.sheet_eq,D'.sheet_eq,map_pow,map_inv₀,hz]
  unfold infinityY infinitySheet infinityMonomial
  rw [map_mul,laurent_single,map_one,laurent_powerSeries,map_mul,PowerSeries.map_C,hensel_map D D' hq',hα]

include hq' hz in
/-- The two actual cover embeddings commute with scalar extension at
the same sheet number. Neither the mark nor the Laurent parameter moves. -/
theorem embedding_transport (i : Fin q) :
    (laurentMap e).comp (coverInfinityMap D i) =
      (coverInfinityMap D' i).comp (coverMap (E := E) F q) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change laurentMap e (coverInfinityMap D i (AdjoinRoot.of _ z)) =
      coverInfinityMap D' i (coverMap (E := E) F q (AdjoinRoot.of _ z))
    rw [coverInfinityMap_of,coverMap_of,coverInfinityMap_of]
    exact laurent_rational e z
  · change laurentMap e (coverInfinityMap D i (AdjoinRoot.root _)) =
      coverInfinityMap D' i (coverMap (E := E) F q (AdjoinRoot.root _))
    rw [coverInfinityMap_y,coverMap_y,coverInfinityMap_y]
    exact sheet_root_map D D' hq' hz i

include hq' hz in
theorem order_transport (i : Fin q) (g : L) :
    coverInfinityOrder D' i (coverMap (E := E) F q g) = coverInfinityOrder D i g := by
  have h := DFunLike.congr_fun (embedding_transport D D' hq' hz i) g
  change laurentMap e (coverInfinityMap D i g) =
    coverInfinityMap D' i (coverMap (E := E) F q g) at h
  change (coverInfinityMap D' i (coverMap (E := E) F q g)).order = (coverInfinityMap D i g).order
  rw [← h,laurent_order]

end Chart

section Live

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F Q
local notation "L'" => CoverFunctionField F' Q
local notation "V" => SplitCoverDivisor F Q
local notation "V'" => SplitCoverDivisor F' Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
variable (D' : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "deck'" => coverPrincipalFinsuppDeck D'
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "lam'" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D'))
local notation "rot" => Equiv.symm (finRotate Q)

/-- A common signed sheet shift disappears under every positive
iterate of the actual deck difference. In particular any two uniform
infinity rows have the same iterated infinity coefficients. -/
theorem shifted_sheet_iterates (W : V) (U : V') (c : ℤ)
    (hSheets : ∀ i : Fin Q, U (.inr i) = W (.inr i) + c) (j : ℕ) (i : Fin Q) :
    (lam'^[j+1] U) (.inr i) = (lam^[j+1] W) (.inr i) := by
  induction j generalizing i with
  | zero =>
    rw [Function.iterate_one,Function.iterate_one]
    change U (.inr i) - deck' U (.inr i) = W (.inr i) - deck W (.inr i)
    simp only [coverPrincipalFinsuppDeck_apply]
    change U (.inr i) - U (.inr (rot i)) = W (.inr i) - W (.inr (rot i))
    rw [hSheets i,hSheets (rot i)]
    abel
  | succ j ih =>
    rw [show lam'^[j+1+1] U = lam' (lam'^[j+1] U) from Function.iterate_succ_apply' _ _ _,
      show lam^[j+1+1] W = lam (lam^[j+1] W) from Function.iterate_succ_apply' _ _ _]
    change (lam'^[j+1] U) (.inr i) - deck' (lam'^[j+1] U) (.inr i) =
      (lam^[j+1] W) (.inr i) - deck (lam^[j+1] W) (.inr i)
    simp only [coverPrincipalFinsuppDeck_apply]
    change (lam'^[j+1] U) (.inr i) - (lam'^[j+1] U) (.inr (rot i)) =
      (lam^[j+1] W) (.inr i) - (lam^[j+1] W) (.inr (rot i))
    rw [ih i,ih (rot i)]

theorem terminal_seed_sheet (i : Fin Q) :
    terminalInfinitySeed D' (.inr i) = terminalInfinitySeed D (.inr i) := by
  simp only [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
  change (Finsupp.single (.inr 0) 1 : V') (.inr (rot i)) -
      (Finsupp.single (.inr 0) 1 : V') (.inr i) =
    (Finsupp.single (.inr 0) 1 : V) (.inr (rot i)) -
      (Finsupp.single (.inr 0) 1 : V) (.inr i)
  classical
  simp only [Finsupp.single_apply,Sum.inr.injEq]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]

/-- The transported *same* old witness gives the infinity half of
the corresponding LiveAt equality. The affine half is explicitly
not proved here. Arbitrary signed sheets must satisfy the stated
matching, rather than merely the same degree. -/
theorem live_infinity_half (hq' : (((n+1 : ℕ)) : E) ≠ 0) (hz : e D.zeta = D'.zeta)
    (j : ℕ) (W : V) (U : V') (c : Lˣ)
    (hOld : coverPrincipalFinsupp D c = lam^[j+1] W - terminalInfinitySeed D)
    (hSheets : ∀ i : Fin Q, (lam'^[j+1] U) (.inr i) = (lam^[j+1] W) (.inr i))
    (i : Fin Q) :
    coverPrincipalFinsupp D' (Units.map (coverMap (E := E) F Q).toMonoidHom c) (.inr i) =
      (lam'^[j+1] U - terminalInfinitySeed D') (.inr i) := by
  calc
    _ = coverPrincipalFinsupp D c (.inr i) := order_transport D D' hq' hz i (c : L)
    _ = (lam^[j+1] W - terminalInfinitySeed D) (.inr i) :=
      congrArg (fun V₀ : V => V₀ (.inr i)) hOld
    _ = _ := by rw [sub_apply,sub_apply,hSheets i,terminal_seed_sheet D D' i]

/-- Complete the same witness's divisor from its authenticated
finite coefficients. No affine coefficient is inferred by this
completion, and no new principal witness is selected. -/
theorem live_divisor_of_finite (hq' : (((n+1 : ℕ)) : E) ≠ 0) (hz : e D.zeta = D'.zeta)
    (j : ℕ) (W : V) (U : V') (c : Lˣ)
    (hOld : coverPrincipalFinsupp D c = lam^[j+1] W - terminalInfinitySeed D)
    (hSheets : ∀ i : Fin Q, (lam'^[j+1] U) (.inr i) = (lam^[j+1] W) (.inr i))
    (hFin : ∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F' Q),
      coverPrincipalFinsupp D' (Units.map (coverMap (E := E) F Q).toMonoidHom c) (.inl p) =
        (lam'^[j+1] U - terminalInfinitySeed D') (.inl p)) :
    coverPrincipalFinsupp D' (Units.map (coverMap (E := E) F Q).toMonoidHom c) =
      lam'^[j+1] U - terminalInfinitySeed D' := by
  apply Finsupp.ext
  intro p
  cases p with
  | inl p => exact hFin p
  | inr i => exact live_infinity_half D D' hq' hz j W U c hOld hSheets i

end Live

end
end PrimeFieldFactorization.RiemannRoch.ScalarInfinityTransfer
