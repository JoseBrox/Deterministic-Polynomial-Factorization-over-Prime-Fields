module

public import FactorizationAlgebra.RetainedDenseReducedN4Leading
public import FactorizationAlgebra.RetainedFirstRoundedReadback
public import FactorizationAlgebra.RetainedFirstRoundedPivotProduct

/-! The selected wrapped unit supplies two literal affine elements
before taking their quotient. Its actual next finite ideal is defined
by membership against the preceding carried prefixes and by the
original marked translate. This does not acquire a new dense ideal
basis or enumerate places. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Refresh
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "Kbase" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "ι" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F Q

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kbase L B σ
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local instance refreshDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kbase L
local instance refreshFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kbase L

/-- Clear the two actual sides of the wrap by the same base
polynomial. This is the existing exact rational-coordinate read,
not a new chosen lift or a dense arithmetic cost claim. -/
def wrapParts (G : Kbase) (c : J → L) : B × B :=
  let x := algebraMap Kbase L G * σ (c (Fin.last n))
  let y := c 0
  (algebraMap A B (firstRoundedReadDen y) * firstRoundedReadNum D hs hq x,
   algebraMap A B (firstRoundedReadDen x) * firstRoundedReadNum D hs hq y)

omit [DecidableEq K] [FiniteDimensional Kbase L] [IsGalois Kbase L] in
theorem wrapParts_value (G : Kbase) (c : J → L) :
    ι (wrapParts D hs hq G c).1 / ι (wrapParts D hs hq G c).2 = n4WrapRead σ G c := by
  let x := algebraMap Kbase L G * σ (c (Fin.last n))
  let y := c 0
  let e := algebraMap A L (firstRoundedReadDen x)
  let f := algebraMap A L (firstRoundedReadDen y)
  have he : e ≠ 0 := basePolynomial_map_ne_zero (firstRoundedReadDen_monic x).ne_zero
  have hf : f ≠ 0 := basePolynomial_map_ne_zero (firstRoundedReadDen_monic y).ne_zero
  change ι (algebraMap A B (firstRoundedReadDen y) * firstRoundedReadNum D hs hq x) /
    ι (algebraMap A B (firstRoundedReadDen x) * firstRoundedReadNum D hs hq y) = x/y
  rw [map_mul,map_mul,← IsScalarTower.algebraMap_apply A B L,← IsScalarTower.algebraMap_apply A B L,
    firstRoundedReadNum_exact D hs hq,firstRoundedReadNum_exact D hs hq]
  change f*(e*x)/(e*(f*y)) = _
  calc
    _ = (e*f*x)/(e*f*y) := by congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (mul_ne_zero he hf)

structure Output (Aff Ext Div : Type) [Monoid Ext] where
  numerator : Aff
  denominator : Aff
  unit : Extˣ
  next : Div

/-- Capture the literal two affine sides of this same powered word
and use their quotient in the unchanged post-norm lift. A zero
wrap is rejected just as in the original receiver. -/
def fromPower (t : F.roots.toFinset) (W : V) (G : Kbase) (c : J → L) : Option (Output B L V) :=
  let ab := wrapParts D hs hq G c
  let v := ι ab.1 / ι ab.2
  if hv : v ≠ 0 then
    let h := Units.mk0 v hv
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    some ⟨ab.1,ab.2,h,postNormLift D hq (splitInfinity_primitive D) hs t.val ht W h⟩
  else none

theorem fromPower_value (t : F.roots.toFinset) (W : V) (G : Kbase) (c : J → L) :
    (fromPower D hs hq t W G c).map (fun o => (o.next,o.unit)) =
      (if hv : n4WrapRead σ G c ≠ 0 then some (Units.mk0 (n4WrapRead σ G c) hv) else none).map
        (fun h => (postNormLift D hq (splitInfinity_primitive D) hs t.val
          ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) W h,h)) := by
  unfold fromPower
  dsimp only
  rw [wrapParts_value D hs hq]
  split <;> rfl

theorem fromPower_parts (t : F.roots.toFinset) (W : V) (G : Kbase) (c : J → L)
    (out : Output B L V) (h : fromPower D hs hq t W G c = some out) :
    (out.numerator,out.denominator) = wrapParts D hs hq G c ∧
    out.denominator ≠ 0 ∧ ι out.numerator = ι out.denominator * (out.unit : L) ∧
    out.next = postNormLift D hq (splitInfinity_primitive D) hs t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) W out.unit := by
  unfold fromPower at h
  dsimp only at h
  split at h
  · rename_i hn
    cases h
    obtain ⟨_,hb⟩ := div_ne_zero_iff.mp hn
    refine ⟨rfl,?_,?_,rfl⟩
    · intro he
      change (wrapParts D hs hq G c).2 = 0 at he
      exact hb (by rw [he,map_zero])
    · change ι (wrapParts D hs hq G c).1 =
        ι (wrapParts D hs hq G c).2 * (ι (wrapParts D hs hq G c).1 / ι (wrapParts D hs hq G c).2)
      rw [mul_comm,div_mul_cancel₀ _ hb]
  · cases h

/-- Solve once on the same returned finite and leading rows, then
read the literal affine pair from the one selected cyclic power. -/
def run (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) : Option (Output B L V) :=
  (DenseReducedN4Leading.solve F D.zeta input).bind fun selected =>
    fromPower D hs hq t W row.target
      (n4CoeffPositivePower σ row.target
        (n4ChosenBaseCoefficients (postFirstN4Pack D hs tp row) selected.1) n)

theorem run_value (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) :
    (run D hs hq tp row t input).map (fun o => (o.next,o.unit)) =
      DenseReducedN4Leading.solveStep D hs hq W tp row t input := by
  unfold run DenseReducedN4Leading.solveStep
  cases h : DenseReducedN4Leading.solve F D.zeta input with
  | none => rfl
  | some selected =>
    simp only [Option.bind_some]
    rw [fromPower_value D hs hq]
    rfl

theorem run_parts (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s)
    (out : Output B L V) (h : run D hs hq tp row t input = some out) :
    ∃ selected, DenseReducedN4Leading.solve F D.zeta input = some selected ∧
      (out.numerator,out.denominator) = wrapParts D hs hq row.target
        (n4CoeffPositivePower σ row.target
          (n4ChosenBaseCoefficients (postFirstN4Pack D hs tp row) selected.1) n) ∧
      out.denominator ≠ 0 ∧ ι out.numerator = ι out.denominator * (out.unit : L) ∧
      out.next = postNormLift D hq (splitInfinity_primitive D) hs t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) W out.unit := by
  unfold run at h
  obtain ⟨selected,hsel,hout⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨selected,hsel,fromPower_parts D hs hq t W _ _ out hout⟩

omit [DecidableEq K] [FiniteDimensional Kbase L] in
theorem prefix_parts (a b : B) (h : Lˣ) (he : ι a = ι b * (h : L)) (j : ℕ) :
    ι (firstRoundedNumeratorPrefix D a j) =
      ι (firstRoundedNumeratorPrefix D b j) * (firstRoundedUnitPrefix D h j : L) := by
  induction j with
  | zero => simp [firstRoundedNumeratorPrefix,firstRoundedUnitPrefix]
  | succ j ih =>
    rw [firstRoundedNumeratorPrefix,firstRoundedNumeratorPrefix,firstRoundedUnitPrefix,map_mul,map_mul,
      algebraMap_galRestrict_apply A,algebraMap_galRestrict_apply A,ih,he,map_mul]
    change _ = _ * ((h : L) * σ (firstRoundedUnitPrefix D h j : L))
    ring

omit [DecidableEq K] [FiniteDimensional Kbase L] in
private theorem prefix_nonzero (b : B) (hb : b ≠ 0) (j : ℕ) :
    firstRoundedNumeratorPrefix D b j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    rw [firstRoundedNumeratorPrefix]
    refine mul_ne_zero hb (fun H => ih ((τ).injective ?_))
    simpa only [map_zero] using H

omit [DecidableEq K] in
private theorem order_mul (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) (p : P) :
    ord (x*y) p = ord x p + ord y p := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,WithZero.log_mul ((_root_.map_ne_zero (p.valuation L)).mpr hx)
    ((_root_.map_ne_zero (p.valuation L)).mpr hy),neg_add]

omit [DecidableEq K] [FiniteDimensional Kbase L] in
private theorem prefix_sub (W H : V) (j : ℕ) :
    postNormPrefix D (W-H) j = postNormPrefix D W j - postNormPrefix D H j := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih => rw [postNormPrefix,ih,map_sub,postNormPrefix,postNormPrefix]; abel

omit [DecidableEq K] in
private theorem prefix_mem (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a b x : B) (hb : b ≠ 0) (hx : x ≠ 0) (h : Lˣ)
    (he : ι a = ι b * (h : L)) (j : ℕ) :
    firstRoundedNumeratorPrefix D a j * x ∈
      (Ideal.span {firstRoundedNumeratorPrefix D b j}) *
        effectiveAffineIdeal (roundedOrbitExponents (postNormPrefix D W j)) ↔
      ∀ p : P, postNormPrefix D W j (.inl p) ≤
        ord (firstRoundedUnitPrefix D h j : L) p + ord (ι x) p := by
  let Aj := firstRoundedNumeratorPrefix D a j
  let Bj := firstRoundedNumeratorPrefix D b j
  let Uj := firstRoundedUnitPrefix D h j
  have hxL : ι x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hx
  have hBL : ι Bj ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr (prefix_nonzero D b hb j)
  have hprod : (Uj : L)*ι x ≠ 0 := mul_ne_zero Uj.ne_zero hxL
  have H (y : B) : Bj*y = Aj*x ↔ ι y = (Uj : L)*ι x := by
    rw [← (IsFractionRing.injective B L).eq_iff,map_mul,map_mul,
      show ι Aj = ι Bj * (Uj : L) from prefix_parts D a b h he j,mul_assoc]
    exact ⟨mul_left_cancel₀ hBL,congrArg (ι Bj * ·)⟩
  have hj (p : P) : (roundedOrbitExponents (postNormPrefix D W j) p : ℤ) =
      postNormPrefix D W j (.inl p) := Int.toNat_of_nonneg (roundedOrbitPrefix_finite_nonnegative D W hW j p)
  rw [Ideal.mem_span_singleton_mul]
  change (∃ y ∈ _, Bj*y = Aj*x) ↔ _
  constructor
  · rintro ⟨y,hy,hy'⟩
    rw [H] at hy'
    have hny : y ≠ 0 := fun hy0 => hprod (hy'.symm.trans (by rw [hy0,map_zero]))
    rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right hny] at hy
    intro p
    have H' := hy p
    rwa [hj,hy',order_mul _ _ Uj.ne_zero hxL] at H'
  · intro hm
    have hi : IsIntegral A ((Uj : L)*ι x) :=
      (coverAffine_integral_iff_nonnegative_orders _ hprod).mpr fun p => by
        rw [order_mul _ _ Uj.ne_zero hxL]
        exact (roundedOrbitPrefix_finite_nonnegative D W hW j p).trans (hm p)
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff («A» := B)).mp hi
    refine ⟨y,?_,(H y).mpr hy⟩
    rw [effectiveAffineIdeal_mem_iff_orders]
    refine Or.inr fun p => ?_
    rw [hj,hy,order_mul _ _ Uj.ne_zero hxL]
    exact hm p

omit [DecidableEq K] in
/-- Exact general refresh test, on the same actual carried prefix
ideals of W. No assumption of principal prefixes or one base-point
support is needed for this identity. -/
theorem idealTest_exact (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (I : Ideal B) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (a b x : B) (hb : b ≠ 0) (h : Lˣ) (he : ι a = ι b * (h : L)) :
    x ∈ effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h))) ↔
    ∀ j : J, firstRoundedNumeratorPrefix D a j.val * x ∈
      (Ideal.span {firstRoundedNumeratorPrefix D b j.val}) * carriedNormPrefixIdeal D I j.val := by
  by_cases hx : x = 0
  · subst x
    simp
  have hZ := postNormOrbitMaximum_nonnegative D (W-divisor h)
  rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right hx]
  simp_rw [carriedNormPrefixIdeal_exact D I W hI hW,prefix_mem D W hW a b x hb hx h he]
  simp only [roundedOrbitExponents_apply _ hZ,postNormOrbitMaximum_apply]
  have H (j : ℕ) (p : P) : postNormPrefix D (W-divisor h) j (.inl p) =
      postNormPrefix D W j (.inl p) - ord (firstRoundedUnitPrefix D h j : L) p := by
    rw [prefix_sub,sub_apply,firstRoundedPrefix_principal,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
  constructor
  · intro hmem j p
    have hj := Finset.le_sup'
      (fun i => postNormPrefix D (W-divisor h) i (.inl p)) (Finset.mem_range.mpr j.isLt)
    rw [H] at hj
    linarith [hmem p]
  · intro hmem p
    apply Finset.sup'_le
    intro j hj
    rw [H]
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hmem ⟨j,Finset.mem_range.mp hj⟩ p)

def padding (Z : V) : ℕ :=
  (((n+1 : ℕ) : ℤ)*postNormLiftPole (splitCoverDivisorDegree Z) Q - splitCoverDivisorDegree Z).toNat

omit [DecidableEq K] [FiniteDimensional Kbase L] [IsGalois Kbase L] in
theorem padding_exact (Z : V) :
    (padding Z : ℤ) =
      ((n+1 : ℕ) : ℤ)*postNormLiftPole (splitCoverDivisorDegree Z) Q - splitCoverDivisorDegree Z := by
  let a := splitCoverDivisorDegree Z
  let a' := a+((n+1 : ℕ) : ℤ)-1
  have hn : (0 : ℤ) < ((n+1 : ℕ) : ℤ) := by positivity
  have H := Int.mul_ediv_add_emod a' ((n+1 : ℕ) : ℤ)
  have H₀ := Int.emod_nonneg a' (ne_of_gt hn)
  have H₁ := Int.emod_lt_of_pos a' hn
  change ((n+1 : ℕ) : ℤ) * postNormLiftPole a Q + a' % ((n+1 : ℕ) : ℤ) = a' at H
  dsimp only [a'] at H H₀ H₁
  apply Int.toNat_of_nonneg
  change 0 ≤ ((n+1 : ℕ) : ℤ) * postNormLiftPole a Q - a
  omega

/-- The actual next affine ideal multiplies the maximum-prefix ideal
by the original marked power with the actual rounding padding. -/
theorem nextIdeal_exact (t : F.roots.toFinset) (W : V) (h : Lˣ) :
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    let Z := postNormOrbitMaximum D (W-divisor h)
    let W' := postNormLift D hq (splitInfinity_primitive D) hs t.val ht W h
    effectiveAffineIdeal (roundedOrbitExponents W') =
      effectiveAffineIdeal (roundedOrbitExponents Z) * (markedAffineCenter hs t.val ht).asIdeal^(padding Z) := by
  dsimp only
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  let Z := postNormOrbitMaximum D (W-divisor h)
  let a := splitCoverDivisorDegree Z
  let p := postNormLiftPole a Q
  let W' := postNormLift D hq (splitInfinity_primitive D) hs t.val ht W h
  have hcut : W' + p • baseInfinityPullback D hq (splitInfinity_primitive D) =
      Z + (padding Z : ℤ) • postNormMark hs t.val ht := by
    rw [padding_exact]
    exact (postNormLift_finite_part D hq (splitInfinity_primitive D) hs t.val ht W h).1
  have he : roundedOrbitExponents W' =
      roundedOrbitExponents (Z+(padding Z : ℤ) • postNormMark hs t.val ht) := by
    rw [← hcut]
    ext x
    change (W' (.inl x)).toNat =
      ((W' + p • baseInfinityPullback D hq (splitInfinity_primitive D)) (.inl x)).toNat
    rw [add_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,add_zero]
  change effectiveAffineIdeal (roundedOrbitExponents W') =
    effectiveAffineIdeal (roundedOrbitExponents Z) * (markedAffineCenter hs t.val ht).asIdeal^(padding Z)
  rw [he,roundedOrbitExponents_add_mark hs t.val ht Z (postNormOrbitMaximum_nonnegative D _),
    effectiveAffineIdeal_add_exponents,effectiveAffineIdeal_single_exponent]

theorem returned_refresh (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (out : Output B L V)
    (hout : run D hs hq tp row t input = some out) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (I : Ideal B) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W)) :
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    let Z := postNormOrbitMaximum D (W-divisor out.unit)
    (∀ x : B, x ∈ effectiveAffineIdeal (roundedOrbitExponents Z) ↔
      ∀ j : J, firstRoundedNumeratorPrefix D out.numerator j.val * x ∈
        (Ideal.span {firstRoundedNumeratorPrefix D out.denominator j.val}) * carriedNormPrefixIdeal D I j.val) ∧
    effectiveAffineIdeal (roundedOrbitExponents out.next) =
      effectiveAffineIdeal (roundedOrbitExponents Z) * (markedAffineCenter hs t.val ht).asIdeal^(padding Z) := by
  obtain ⟨_,_,_,hb,he,hnext⟩ := run_parts D hs hq tp row t input out hout
  dsimp only
  refine ⟨fun x => idealTest_exact D W hW I hI out.numerator out.denominator x hb out.unit he,?_⟩
  rw [hnext]
  exact nextIdeal_exact D hs hq t W out.unit

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Refresh
