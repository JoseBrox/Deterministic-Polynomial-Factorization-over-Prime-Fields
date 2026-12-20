module

public import FactorizationAlgebra.RetainedNormRankOne

/-! The exact cyclic coefficients of the rank-one section in the
public coefficient lattices, with true signed bounds. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K
local notation "κ" => algebraMap Kb L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "deg" => splitCoverDivisorDegree

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "ev" => coverInfinityMap D
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

omit [FiniteDimensional Kb L] in
private theorem normRankOne_branch_fixed (hs : F.Separable) :
    deck (actualBranchDivisor (q := (n+1)) D.monic hs) =
      actualBranchDivisor (q := (n+1)) D.monic hs := by
  classical
  unfold actualBranchDivisor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  let ht : F.IsRoot t.val := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  let p : CoverPrincipalPlace F (n+1) := .inl (markedAffineCenter hs t.val ht)
  change deck (Finsupp.single p 1) = Finsupp.single p 1
  have H : coverPrincipalDeckEquiv D p = p := by
    rw [coverPrincipalDeckEquiv_apply]
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F (n+1) t.val _ ht _ D.zeta D.zeta_pow_eq_one)
  change Finsupp.domCongr (coverPrincipalDeckEquiv D).symm (Finsupp.single p 1) = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,(Equiv.symm_apply_eq _).mpr H.symm]

omit [FiniteDimensional Kb L] in
private theorem normRankOne_deck_nonneg_iter (A : V) (hA : 0 ≤ A) (b : ℕ) :
    0 ≤ deck^[b] A := by
  induction b with
  | zero => exact hA
  | succ b ih =>
    intro p
    rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply]
    exact ih _

/-- Literal cyclic coefficients of the trace rank-one map, in the
same verifier splitting as the existing N4 recovery. -/
def normRankOneCyclicCoeffs (a s t : Lˣ) (b : J) : L :=
  (s : L) * (σ^b.val) (t : L) / n4Twist σ (a : L) b.val


/-- The selected cyclic coefficients represent exactly the constructed
trace retraction followed by its section in the verifier splitting. -/
theorem normRankOne_cyclic_trace (a s t : Lˣ) (x : L) :
    n4SplitAct σ (a : L) (normRankOneCyclicCoeffs D a s t) x =
      (s : L) * κ (Algebra.trace Kb L ((t : L) * x)) := by
  classical
  have hi : Function.Injective (fun j : J => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : J => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  rw [n4SplitAct_apply,trace_eq_sum_automorphisms]
  rw [← Fintype.sum_equiv e (fun j => (σ^j.val) ((t : L)*x))
    (fun τ => τ ((t : L)*x)) (fun _ => rfl),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [normRankOneCyclicCoeffs,div_mul_cancel₀ _ (n4Twist_ne_zero σ a _),map_mul,mul_assoc]

/-- No auxiliary coefficient-order condition is needed for the
geometric section. One literal divisor identity, with the actual
branch term and both opposite infinity shifts, gives every required
finite over-lattice membership and true infinity order separately. -/
theorem normRankOne_coeff_orders (E E₀ : V) (a s t : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀))
    (hs : F.Separable) (m : ℤ)
    (hA : 0 ≤ divisor s + E₀ + infinityDivisorOfSheets (fun _ : J => m))
    (hB : 0 ≤ divisor t - E₀ + n • actualBranchDivisor (q := (n+1)) D.monic hs +
      infinityDivisorOfSheets (fun _ : J => -m)) (b : J) :
    let c := normRankOneCyclicCoeffs D a s t b
    c ≠ 0 ∧ (∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord c p) ∧
      normInfinityHeight D (fun r => postNormPrefix D E b.val (.inr r)) c ≤ 0 := by
  classical
  obtain ⟨u,hu,huv⟩ := normFiniteTwist_telescopes D E E₀ a hN0 b.val
  let c : Lˣ := s * (coverPrincipalDeckUnits D)^[b.val] t * u⁻¹
  have hc : normRankOneCyclicCoeffs D a s t b = (c : L) := by
    unfold c normRankOneCyclicCoeffs
    rw [Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,normRankOne_val_deck D,hu,div_eq_mul_inv]
  let R₀ := actualBranchDivisor (q := (n+1)) D.monic hs
  let I₀ := (infinityDivisorOfSheets (fun _ : J => m) : V)
  let B₀ := divisor t - E₀ + n • R₀ - I₀
  have hb₀ : 0 ≤ B₀ := by
    simpa only [B₀,R₀,I₀,normRankOne_allInfinity_neg,sub_eq_add_neg] using hB
  have hv (k : ℕ) : deck^[k] B₀ = deck^[k] (divisor t) - deck^[k] E₀ + n • R₀ - I₀ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,map_sub,map_add,map_sub,map_nsmul,normRankOne_branch_fixed,
        normRankOne_allInfinity_fixed]
      simp only [Function.iterate_succ_apply',R₀,I₀]
  have hdiv : 0 ≤ divisor c + postNormPrefix D E b.val + n • R₀ := by
    have H := add_nonneg hA (normRankOne_deck_nonneg_iter D B₀ hb₀ b.val)
    rw [hv b.val] at H
    convert H using 1
    unfold c
    rw [normRankOne_div_mul D,normRankOne_div_mul D,normRankOne_div_inv D,normRankOne_div_deck D,huv]
    change _ = (divisor s + E₀ + I₀) + (deck^[b.val] (divisor t) - deck^[b.val] E₀ + n • R₀ - I₀)
    abel
  dsimp only
  rw [hc]
  refine ⟨c.ne_zero,?_,?_⟩
  · intro p
    rw [normFiniteRequirement_apply]
    have H := hdiv (.inl p)
    simp only [add_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff,smul_apply,nsmul_eq_mul] at H
    change 0 ≤ ord (c : L) p + postNormPrefix D E b.val (.inl p) + (n : ℤ)*R₀ (.inl p) at H
    change -(_ + (n : ℤ)*R₀ (.inl p)) ≤ ord (c : L) p
    linarith
  · unfold normInfinityHeight
    rw [Finset.sup'_le_iff]
    intro r _
    have H := hdiv (.inr r)
    have hR : R₀ (.inr r) = 0 := by simp [R₀,actualBranchDivisor,_root_.sum_apply]
    simp only [add_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff,smul_apply,hR,smul_zero,add_zero] at H
    change 0 ≤ coverInfinityOrder D r (c : L) + postNormPrefix D E b.val (.inr r) at H
    change -coverInfinityOrder D r (c : L) - postNormPrefix D E b.val (.inr r) ≤ 0
    linarith

local notation "rot" => Equiv.symm (finRotate (n+1))

private theorem normRankOne_rot_iter (b : ℕ) (j : J) :
    (rot^[b]) j = j - Fin.ofNat (n+1) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_symm_apply]
    have H : Fin.ofNat (n+1) (b+1) = Fin.ofNat (n+1) b + 1 := by
      apply Fin.ext
      exact Nat.add_mod b 1 (n+1)
    rw [H]
    abel

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normRankOne_eval_deckPow (x : L) (b : ℕ) (j : J) :
    ev j ((σ^b) x) = ev (rot^[b] j) x := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',AlgEquiv.mul_apply,show ev j (σ ((σ^b) x)) = ev (rot j) ((σ^b) x) from
      RingHom.congr_fun (coverInfinityMap_deck D j) _,ih,Function.iterate_succ_apply]

/-- Summing the real cyclic columns in the already constructed G-only
Laurent frame gives exactly the normalized outer product. This is a
same-coordinate identity, not an arbitrary supplied coordinate match. -/
theorem normRankOne_cyclic_gauge_matrix (E E₀ : V) (a s t : Lˣ) (G : Kb) (m : ℤ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (j k : J) :
    let S := normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j
    let U := normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) k
    let g := normGaugeDiagonal D E E₀ a
    (∑ b : J, normGaugeLocalColumn D E G b.val (normRankOneCyclicCoeffs D a s t b) 0 j k) =
      (g j * S) * ((g k)⁻¹ * U) := by
  let b₀ : J := j-k
  have H (b : J) : (rot^[b.val]) j = k ↔ b = b₀ := by
    have H' : Fin.ofNat (n+1) b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    rw [normRankOne_rot_iter,H']
    constructor
    · intro he
      simp only [b₀]
      rw [← he,sub_sub_cancel]
    · intro h
      rw [h,show b₀ = j-k from rfl,sub_sub_cancel]
  classical
  dsimp only
  have Hsum :
      (∑ b : J, normGaugeLocalColumn D E G b.val (normRankOneCyclicCoeffs D a s t b) 0 j k) =
        normGaugeLocalColumn D E G b₀.val (normRankOneCyclicCoeffs D a s t b₀) 0 j k := by
    refine Finset.sum_eq_single b₀ ?_ (by simp)
    intro b _ hb
    simp [normGaugeLocalColumn,(H b).not.mpr hb]
  rw [Hsum]
  have hjk := (H b₀).mpr rfl
  rw [normGaugeLocalColumn,ite_eq_left hjk,normGauge_twist_conj D E E₀ a G hG,hjk]
  unfold normCommonLocalTwist normInfinityScaled normRankOneCyclicCoeffs
  rw [hjk,zero_add,map_div₀,map_mul,normRankOne_eval_deckPow D,hjk]
  let g := normGaugeDiagonal D E E₀ a
  let w (r : J) := E₀ (.inr r)
  let e := postNormPrefix D E b₀.val (.inr j)
  let α := ev j (n4Twist σ (a : L) b₀.val)
  have hα : α ≠ 0 := (_root_.map_ne_zero (ev j)).mpr (n4Twist_ne_zero σ a _)
  have hg : g k ≠ 0 := (normRankOne_gauge_order D E E₀ a hN0 k).1
  change (infinityMonomial e * (ev j (s : L) * ev k (t : L) / α)) *
      (g j * (infinityMonomial (w j - w k - e) * α) / g k) =
      (g j * (infinityMonomial (m+w j) * ev j (s : L))) *
      ((g k)⁻¹ * (infinityMonomial (-m + -w k) * ev k (t : L)))
  have he : (infinityMonomial e : T) * infinityMonomial (w j-w k-e) =
      infinityMonomial (m+w j) * infinityMonomial (-m + -w k) := by
    rw [infinityMonomial_mul,infinityMonomial_mul]
    congr 1
    ring
  calc
    _ = (infinityMonomial e * infinityMonomial (w j-w k-e)) *
        (g j * ev j (s : L) * ((g k)⁻¹ * ev k (t : L))) := by
      field_simp [hα,hg]
    _ = _ := by rw [he]; ring


/-- Real reduced polynomial coordinates of the geometric witness.
For each cyclic coefficient this is the same finite fractional
column basis used by the bounded solver, not a second representation.
The actual signed heights force the exact N1 width of every entry. -/
theorem normRankOne_coefficient_polynomials (E : V) (hs : F.Separable) (b : J)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (δ : J → ℕ)
    (hli : LinearIndependent K (fun i =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r)) (affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i)))
    (hδ : ∀ i, normInfinityHeight D (fun r : J => postNormPrefix D E b.val (.inr r))
      (affineIdealFractionBasis basis (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i) =
      -(δ i : ℤ))
    (c : L) (hc : c ≠ 0) (hfinite : ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord c p)
    (hinf : normInfinityHeight D (fun r : J => postNormPrefix D E b.val (.inr r)) c ≤ 0) :
    ∃ (u : J → Ap),
      c = hermiteEval (infinityCoverX F (n+1)) (affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D E hs b.val))) u ∧
        ∀ i, (u i).natDegree ≤ δ i := by
  let R := normFiniteRequirement D E hs b.val
  let w (r : J) := postNormPrefix D E b.val (.inr r)
  let cols := affineIdealFractionBasis basis (affineNegativeDenominator R)
  obtain ⟨u,hu⟩ := (correctedAffineIdeal_fraction_coordinates R basis).2 c |>.mp (Or.inr hfinite)
  have h0 : u ≠ 0 := by
    intro he
    apply hc
    rw [hu,he]
    simp [hermiteEval]
  obtain ⟨j,_,hj,hmax⟩ := normInfinity_predictable D w cols hli u h0
  change c = hermiteEval (infinityCoverX F (n+1)) cols u at hu
  rw [← hu] at hj
  refine ⟨u,hu,fun i => ?_⟩
  by_cases hi : u i = 0
  · simp [hi]
  · have H := (hmax i hi).trans_eq hj.symm
    change ((u i).natDegree : ℤ) + normInfinityHeight D w (cols i) ≤ normInfinityHeight D w c at H
    rw [show normInfinityHeight D w (cols i) = -(δ i : ℤ) from hδ i] at H
    change normInfinityHeight D w c ≤ 0 at hinf
    omega


/-- Same-witness existence in the public reduced polynomial columns
and in the actual G-only infinity frame. The only omitted condition
for full bounded-solver consistency is the finite coupled CRT
congruence, not the geometry, degree bounds or prescribed image. -/
theorem normRankOne_reduced_geometric_solution
    (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hs : F.Separable) (hsplit : F.Splits) (hq : ((n+1 : ℕ) : K) ≠ 0) (hn : 0 < n)
    (basis : ∀ b : J, Module.Basis J Ap
      ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (δ : J → J → ℕ)
    (hli : ∀ b : J, LinearIndependent K (fun i =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r)) (affineIdealFractionBasis (basis b)
        (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i)))
    (hδ : ∀ b i : J, normInfinityHeight D (fun r : J => postNormPrefix D E b.val (.inr r))
      (affineIdealFractionBasis (basis b) (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i) =
      -(δ b i : ℤ))
    (v : J → K) (hv : v ≠ 0) :
    ∃ (s t : Lˣ) (u : J → J → Ap) (φ : J → K),
      Algebra.trace Kb L ((s : L)*t) = 1 ∧
      (∀ b i, (u b i).natDegree ≤ δ b i) ∧
      (∀ b, normRankOneCyclicCoeffs D a s t b =
        hermiteEval (infinityCoverX F (n+1))
          (affineIdealFractionBasis (basis b) (affineNegativeDenominator (normFiniteRequirement D E hs b.val)))
          (u b)) ∧
      (∀ j k : J,
        (∑ b : J, normGaugeLocalColumn D E G b.val (normRankOneCyclicCoeffs D a s t b) 0 j k).coeff 0 =
          v j * φ k) ∧ ∑ j : J, v j * φ j = 1 := by
  obtain ⟨m,s,t,ht,hsf,htf,hi,hfix⟩ := normRankOne_gauge_section D E E₀ a hN0 hs hsplit hq hn v hv
  obtain ⟨hA,hB,_,_⟩ := normRankOne_divisors D E₀ hs hsplit hq m s t hsf htf
    (fun r => ⟨(hi r).1,(hi r).2.1⟩)
  have he (b : J) := normRankOne_coeff_orders D E E₀ a s t hN0 hs m hA hB b
  have H (b : J) := normRankOne_coefficient_polynomials D E hs b (basis b) (δ b) (hli b) (hδ b)
    (normRankOneCyclicCoeffs D a s t b) (he b).1 (he b).2.1 (he b).2.2
  choose u hu hdegree using H
  let U := fun k : J => normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) k
  let S := fun j : J => normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j
  let g := normGaugeDiagonal D E E₀ a
  let φ (k : J) := ((g k)⁻¹ * U k).coeff 0
  refine ⟨s,t,u,φ,ht,hdegree,hu,?_,hfix⟩
  intro j k
  rw [normRankOne_cyclic_gauge_matrix D E E₀ a s t G m hN0 hG]
  change ((g j * S j) * ((g k)⁻¹ * U k)).coeff 0 = v j * φ k
  have hj : g j * S j ∈ branchNormRegular :=
    Subring.mul_mem _ (normRankOne_gauge_order D E E₀ a hN0 j).2.2.1 (hi j).1
  have hk : (g k)⁻¹ * U k ∈ branchNormRegular := (hi k).2.2.2
  rw [normRankOne_coeff _ _ hj hk]
  exact congrArg (fun z => z * φ k) (hi j).2.2.1


end
end PrimeFieldFactorization.RiemannRoch
