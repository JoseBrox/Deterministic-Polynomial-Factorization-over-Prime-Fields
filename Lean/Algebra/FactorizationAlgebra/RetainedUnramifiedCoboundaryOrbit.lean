module

public import FactorizationAlgebra.RetainedFinitePlaceFrobenius
public import FactorizationAlgebra.CyclicCoverPrimeDeck

/-! Finite orbit calculation for a supplied relative Frobenius rotation,
using the actual pullbacks and integer orders. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.UnramifiedCoboundaryOrbit
noncomputable section

private theorem telescoping {G : Type} [Group G] [Fintype G]
    (s : G) (gen : ∀ g : G, g ∈ Subgroup.zpowers s) (k : ℕ) (A B : G → ℤ)
    (rel : ∀ g : G, B (g*s) - B g = A (g*s^k) - A g) :
    (∑ g : G, B g) = (k : ℤ)*(∑ g : G, A g) +
      (Fintype.card G : ℤ)*(B 1 - ∑ j ∈ Finset.range k, A (s^j)) := by
  let T (g : G) := ∑ j ∈ Finset.range k, A (g*s^j)
  have ht (g : G) : T (g*s) + A g = T g + A (g*s^k) := by
    calc
      _ = ∑ j ∈ Finset.range (k+1), A (g*s^j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero,mul_one,T,pow_succ',mul_assoc]
      _ = _ := Finset.sum_range_succ _ _
  let f (g : G) := B g - T g
  have hf (g : G) : f (g*s) = f g := by
    dsimp only [f]
    linarith [ht g,rel g]
  have hfp (i : ℕ) : f (s^i) = f 1 := by
    induction i with
    | zero => rw [pow_zero]
    | succ i ih => rw [pow_succ,hf,ih]
  have hc (g : G) : f g = f 1 := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (gen g))
    exact hi ▸ hfp i
  have hshift (j : ℕ) : ∑ g : G, A (g*s^j) = ∑ g : G, A g :=
    Fintype.sum_equiv (Equiv.mulRight (s^j)) _ _ (fun _ => rfl)
  have hT : (∑ g : G, T g) = (k : ℤ) * ∑ g : G, A g := by
    unfold T
    rw [Finset.sum_comm]
    simp_rw [hshift]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hB (g : G) : B g = T g + f 1 := by
    rw [← hc g]
    simp [f]
  calc
    (∑ g : G, B g) = ∑ g : G, (T g + f 1) := Finset.sum_congr rfl fun g _ => hB g
    _ = _ := by
      rw [Finset.sum_add_distrib,hT,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [f,T]

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q : ℕ} [NeZero q]
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "T" => CoverAffineIntegral F₀ q
local notation "A" => E[X]
local notation "Base" => RatFunc E
local notation "τ" => CoefficientFrobenius.scheduled E F q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]

local instance : IsDedekindDomain T := integralClosure.isDedekindDomain A Base L
local instance : IsFractionRing T L := integralClosure.isFractionRing_of_finite_extension Base L
local notation "P" => HeightOneSpectrum T
local notation "Gal" => L ≃ₐ[Base] L
local notation "ord" => coverAffinePrincipalCoeff F₀ q
local notation "pull" => coverGaloisPlacePullback («A» := A)

omit [Fintype K] [Finite E] [NeZero q] in
private theorem ord_div (w : P) (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x/y) w = ord x w - ord y w := by
  unfold coverAffinePrincipalCoeff
  rw [map_div₀,log_div ((_root_.map_ne_zero (w.valuation L)).mpr hx)
    ((_root_.map_ne_zero (w.valuation L)).mpr hy)]
  ring

private theorem exp_sum {α : Type} (s : Finset α) (a : α → ℤ) :
    WithZero.exp (∑ i ∈ s, a i) = ∏ i ∈ s, WithZero.exp (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,exp_add,ih]

omit [Fintype K] [Finite E] [NeZero q] in
/-- The order of the actual determinant norm at an unramified base
place equals the sum over all actual deck pullbacks of an upper point.
The sum uses group indices, including repetitions when a point has a
stabilizer. -/
theorem unramified_norm_order (p : {g : E[X] // Irreducible g}) (w : P)
    (hw : w.asIdeal.LiesOver (coverPolynomialPlace p).asIdeal)
    (he : w.asIdeal.ramificationIdx A = 1) (a : Lˣ) :
    coverBaseOrder (.some p) (Algebra.norm Base (a : L)) =
      ∑ g : Gal, ord (a : L) (pull g w) := by
  classical
  let _ := hw
  let _ : Module.IsTorsionFree A L := .trans_faithfulSMul A Base L
  let _ : Module.IsTorsionFree A T := IsIntegralClosure.isTorsionFree A L
  have hN : Algebra.norm Base (a : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hbase := HeightOneSpectrum.valuation_liesOver L (coverPolynomialPlace p) w
    (Algebra.norm Base (a : L))
  rw [he,pow_one,coverBaseOrder_valuation_eq_exp_neg p _ hN] at hbase
  rw [Algebra.norm_eq_prod_automorphisms,map_prod] at hbase
  simp_rw [coverGaloisPlacePullback_valuation («A» := A),← coverAffinePrincipalCoeff_value F₀ q
    (a : L) a.ne_zero] at hbase
  rw [← exp_sum,Finset.sum_neg_distrib] at hbase
  exact neg_injective (exp_inj.mp hbase)

variable (ζ : E) (hζ : IsPrimitiveRoot ζ q) (hq : (q : E) ≠ 0)
variable (hF : Squarefree (F.map (algebraMap K E)))
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one
local notation "Ψ" => FinitePlaceFrobenius.pullback E F q ζ hζ hq hF

private theorem tau_order (r : ℕ) (x : L) (v : P) :
    ord ((τ^r) x) v = ord x ((Ψ : P → P)^[r] v) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Function.iterate_succ_apply]
    change ord (τ ((τ^r) x)) v = _
    rw [FinitePlaceFrobenius.affine_coefficient E F q ζ hζ hq hF,ih]

/-- At the same unramified point, a supplied relative power acting as the
chosen deck rotation at its supplied upper point makes the sum of orders of the
supplied block coboundary divisible by q, when the actual norm order
is divisible by q. Both coordinate maps are pullbacks. No old/new
fibre identification or claim of reaching such a rotation is made. -/
theorem dvd_order_sum_of_rotation
    (p : {g : E[X] // Irreducible g}) (w : P)
    (hw : w.asIdeal.LiesOver (coverPolynomialPlace p).asIdeal)
    (he : w.asIdeal.ramificationIdx A = 1) (a c : Lˣ) (r k : ℕ)
    (hfix : FiniteField.frobeniusAlgHom K E ζ = ζ)
    (hrot : (Ψ : P → P)^[r] w = pull (σ^k) w)
    (hC : (τ^r) (a : L) / (a : L) = σ (c : L) / (c : L))
    (hG : (q : ℤ) ∣ coverBaseOrder (.some p) (Algebra.norm Base (a : L))) :
    (q : ℤ) ∣ ∑ g : Gal, ord (c : L) (pull g w) := by
  classical
  let A₀ (g : Gal) := ord (a : L) (pull g w)
  let B₀ (g : Gal) := ord (c : L) (pull g w)
  have hgen : ∀ g : Gal, g ∈ Subgroup.zpowers σ :=
    coverKummer_selected_generator F₀ Fact.out ζ hζ
  have hc₀ : Function.Commute (τ : L → L) (σ : L → L) :=
    DFunLike.congr_fun (CoefficientFrobenius.commutes_deck E F q
      (FiniteField.frobeniusAlgHom K E) ζ hζ.pow_eq_one hfix)
  have hpull (g : Gal) (x : L) (v : P) :
      ord (g x) v = ord x (pull g v) :=
    congrArg (fun z => -WithZero.log z) (coverGaloisPlacePullback_valuation («A» := A) g v x)
  have hrotA (g : Gal) : ord ((τ^r) (a : L)) (pull g w) = A₀ (g*σ^k) := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hgen g))
    have hg : Function.Commute ((τ^r : L →+* L) : L → L) (g : L → L) := by
      rw [← hi,RingHom.coe_pow,AlgEquiv.coe_pow]
      exact (hc₀.iterate_left r).iterate_right i
    calc
      _ = ord (g ((τ^r) (a : L))) w := (hpull g _ w).symm
      _ = ord ((τ^r) (g (a : L))) w := congrArg (fun x => ord x w) (hg _).symm
      _ = ord (g (a : L)) (pull (σ^k) w) := by rw [tau_order ζ hζ hq hF,hrot]
      _ = A₀ (g*σ^k) := by
        rw [hpull,← coverGaloisPlacePullback_comp]
        change ord (a : L) (pull (σ^k*g) w) = A₀ (g*σ^k)
        rw [show σ^k*g = g*σ^k from hi ▸ pow_mul_comm σ k i]
  have hrel (g : Gal) : B₀ (g*σ) - B₀ g = A₀ (g*σ^k) - A₀ g := by
    have H := congrArg (fun x : L => ord x (pull g w)) hC
    rw [ord_div _ _ _ ((_root_.map_ne_zero (τ^r)).mpr a.ne_zero) a.ne_zero,
      ord_div _ _ _ ((_root_.map_ne_zero σ).mpr c.ne_zero) c.ne_zero,
      hrotA] at H
    have hσ : ord (σ (c : L)) (pull g w) = B₀ (g*σ) := by
      change _ = ord (c : L) (pull (g*σ) w)
      rw [hpull,← coverGaloisPlacePullback_comp]
    rw [hσ] at H
    exact H.symm
  have ha : (q : ℤ) ∣ ∑ g : Gal, A₀ g := (unramified_norm_order p w hw he a) ▸ hG
  have hc : Fintype.card Gal = q := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]
    exact (coverKummer_galois_degree F₀ (NeZero.ne q) Fact.out ζ hζ).2
  have H := telescoping σ hgen k A₀ B₀ hrel
  change (q : ℤ) ∣ ∑ g : Gal, B₀ g
  rw [H,hc]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_right _ _)

end
end PrimeFieldFactorization.RiemannRoch.UnramifiedCoboundaryOrbit
