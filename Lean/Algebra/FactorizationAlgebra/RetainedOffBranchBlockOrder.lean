module

public import FactorizationAlgebra.RetainedUpperFactorCycle
public import FactorizationAlgebra.RetainedUnramifiedCoboundaryOrbit
public import FactorizationAlgebra.RetainedRelativeCoboundaryBlocks
public import FactorizationAlgebra.RetainedConstantBaseOrder
public import FactorizationAlgebra.RetainedSealedOrbitRead

/-! The signed order of the actual descended full coboundary block
at one off-branch prime. The rotating case uses the norm order at the
actual inert old contraction; the fixed case does not need that order. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.OffBranchBlockOrder
noncomputable section

open FixedCoverCoordinates (ratMap)
open RelativeCoboundaryBlocks (block block_value)

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q : ℕ} [NeZero q]
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "A" => E[X]
local notation "B" => CoverAffineIntegral F₀ q
local notation "Base" => RatFunc E
local notation "m" => Module.finrank K E
local notation "τ" => CoefficientFrobenius.scheduled E F q
local notation "P" => HeightOneSpectrum B
local notation "ord" => coverAffinePrincipalCoeff F₀ q
local notation "r" => ConstantExtensionNorm.factorPeriod K E
local notation "J" => algebraMap Base L
local notation "Gal" => L ≃ₐ[Base] L

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
local instance : FiniteDimensional Base L := (AdjoinRoot.powerBasis (Fact.out : Irreducible
  (coverKummerPolynomial F₀ q)).ne_zero).finite
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A Base L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Base L
local notation "pull" => coverGaloisPlacePullback («A» := A) («B» := B)

omit [Finite E] [IsGalois (RatFunc E) L] [NeZero q] in
private theorem block_append (x y : ℕ) (b : Lˣ) :
    (block F q (x+y) b : L) = (block F q x b : L) * (τ^x) (block F q y b : L) := by
  rw [block_value,block_value F q x,block_value F q y,Finset.prod_range_add,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_add,RingHom.mul_def,RingHom.comp_apply]

omit [Fintype K] [Finite E] [NeZero q] in
private theorem order_mul (w : P) (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
    ord (a*b) w = ord a w + ord b w := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,log_mul ((_root_.map_ne_zero (w.valuation L)).mpr ha)
    ((_root_.map_ne_zero (w.valuation L)).mpr hb),neg_add]

variable (ζ : E) (hζ : IsPrimitiveRoot ζ q) (hq : (q : E) ≠ 0)
variable (hF : Squarefree (F.map (algebraMap K E)))
local notation "Ψ" => FinitePlaceFrobenius.pullback E F q ζ hζ hq hF
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one
local notation "θ" => FiniteField.frobeniusAlgHom K E

private theorem iterated_order (n : ℕ) (a : L) (w : P) :
    ord ((τ^n) a) w = ord a ((Ψ : P → P)^[n] w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Function.iterate_succ_apply]
    change ord (τ ((τ^n) a)) w = _
    rw [FinitePlaceFrobenius.affine_coefficient E F q ζ hζ hq hF,ih]

/-- Group the literal full product into consecutive blocks of
length n, retaining precisely the signed order of each block. -/
theorem repeated_block_order (n s : ℕ) (b : Lˣ) (w : P) :
    ord (block F q (n*s) b : L) w =
      ∑ i ∈ Finset.range s, ord (block F q n b : L) (((Ψ : P → P)^[n])^[i] w) := by
  induction s with
  | zero => simp [block,coverAffinePrincipalCoeff]
  | succ s ih =>
    rw [Nat.mul_succ,block_append,order_mul w _ _ (block F q (n*s) b).ne_zero
      ((_root_.map_ne_zero (τ^(n*s))).mpr (block F q n b).ne_zero),
      ih,Finset.sum_range_succ,iterated_order ζ hζ hq hF,Function.iterate_mul]

omit [Fintype K] [Finite E] in
private theorem sum_deck_powers (hprime : q.Prime) (k : ℕ) (hk0 : 0 < k) (hk : k < q)
    [Fintype Gal] (f : Gal → ℤ) :
    (∑ i ∈ Finset.range q, f ((σ^k)^i)) = ∑ g : Gal, f g := by
  classical
  have card : Nat.card Gal = q := (IsGalois.card_aut_eq_finrank Base L).trans
    (coverKummer_galois_degree F₀ (NeZero.ne q) Fact.out ζ hζ).2
  have ho : orderOf σ = q := (orderOf_eq_card_of_forall_mem_zpowers
    (coverKummer_selected_generator F₀ Fact.out ζ hζ)).trans card
  have hc : (orderOf σ).Coprime k := by
    rw [ho,hprime.coprime_iff_not_dvd]
    exact fun hd => (not_le_of_gt hk) (Nat.le_of_dvd hk0 hd)
  have ho' : orderOf (σ^k) = q := hc.orderOf_pow.trans ho
  let p (i : Fin q) : Gal := (σ^k)^i.val
  have hi : Function.Injective p := by
    intro i j h
    apply Fin.ext
    have H := (isOfFinOrder_of_finite (σ^k)).pow_inj_mod.mp h
    rwa [ho',Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at H
  have hcard : Fintype.card (Fin q) = Fintype.card Gal := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,card]
  let e := Equiv.ofBijective p ⟨hi,
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hi⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype K] [Finite E] [IsGalois (RatFunc E) L] in
private theorem periodic_sum {T : Type*} [Group T] (x : T) (n s : ℕ) (hx : x^n = 1)
    (f : T → ℤ) :
    (∑ i ∈ Finset.range (n*s), f (x^i)) = (s:ℤ)*(∑ i ∈ Finset.range n, f (x^i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul,hx,one_pow,one_mul]

/-- Signed exponent divisibility for the SAME descended full
coboundary C. The only old geometric fact consumed is the norm-order
divisibility at the actual inert contraction, and only on rotation. -/
theorem offBranch_dvd_order (ζK : K) (hζK : IsPrimitiveRoot ζK q) (hqK : (q:K) ≠ 0)
    (hsep : F.Separable) (hprime : q.Prime)
    [Fact (Irreducible (coverKummerPolynomial F q))]
    [IsGalois (RatFunc K) (CoverFunctionField F q)]
    (g : {g : K[X] // Irreducible g}) (h : {h : E[X] // Irreducible h})
    (hd : h.val ∣ g.val.map φ) (hoff : ¬ g.val ∣ F)
    (w : P) (hw : w.asIdeal.LiesOver (affineBaseIdeal h.val))
    (a b : Lˣ) (G : RatFunc K) (C : (RatFunc K)ˣ)
    (hN : Algebra.norm Base (a : L) = ratMap φ G)
    (hCob : τ (a : L)/(a : L) =
      coverKummerGenerator F₀ q (φ ζK) (ConstantPrimeComap.mapped_primitive (E := E) hζK).pow_eq_one
        (b : L)/(b : L))
    (hC : J (ratMap φ (C : RatFunc K)) = (block F q m b : L))
    (hInertOrder : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      p.asIdeal.LiesOver (affineBaseIdeal g.val) → p.asIdeal.inertiaDeg K[X] = q →
        (q:ℤ) ∣ coverBaseOrder (.some g) G) :
    (↑(m / r h.val):ℤ) ∣ coverBaseOrder (.some g) (C : RatFunc K) := by
  classical
  let z := φ ζK
  let hz := ConstantPrimeComap.mapped_primitive (E := E) hζK
  let hqE := ConstantPrimeComap.degree_ne_zero (E := E) hqK
  let hFE := ConstantPrimeComap.mapped_squarefree (E := E) hsep
  have hz0 : θ z = z := (θ).commutes ζK
  have hf : ¬ h.val ∣ F₀ := by
    intro H
    rcases g.prop.isCoprime_or_dvd F with H' | H'
    · exact h.prop.not_isUnit ((H'.map (Polynomial.mapRingHom φ)).isUnit_of_dvd' hd H)
    · exact hoff H'
  let _ : Fact (Irreducible h.val) := ⟨h.prop⟩
  let _ : Fact (Irreducible g.val) := ⟨g.prop⟩
  let Q : (affineBaseIdeal h.val).primesOver B := ⟨w.asIdeal,w.isPrime,hw⟩
  have he : w.asIdeal.ramificationIdx A = 1 :=
    affineOffBranch_ramificationIdx_one z hz hqE hFE hf Q
  let n := r h.val
  let s := m/n
  have hm : n*s = m := Nat.mul_div_cancel' (ConstantExtensionNorm.poly_period K E h.val).minimalPeriod_dvd
  let c := block F q n b
  let read := FinitePlaceFrobenius.pullback E F q z hz hqE hFE
  let δ := coverKummerGenerator F₀ q z hz.pow_eq_one
  have hOrder : coverBaseOrder (.some g) (C : RatFunc K) =
      ∑ i ∈ Finset.range s, ord (c : L) (((read : P → P)^[n])^[i] w) := by
    rw [← ConstantBaseOrder.order_upper_off_branch z hz hqE hFE g h hd hf w hw _ C.ne_zero,
      hC,← hm,repeated_block_order z hz hqE hFE]
  rcases UpperFactorCycle.factor_fibre z hz hqE hFE h.val hf hprime hz0 w hw with
    hfix | ⟨k,hk0,hk,hrot,_,hqs⟩
  · have H (i : ℕ) : ((read : P → P)^[n])^[i] w = w := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih]; exact hfix
    rw [hOrder]
    simp only [H,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact dvd_mul_right _ _
  · let f (g' : Gal) : ℤ := ord (c : L) (pull g' w)
    obtain ⟨p,_,hp,hi⟩ := ConstantPrimeComap.inert_comap_of_nonidentity_rotation
      ζK hζK hqK hsep g.val h.val hoff hprime hd w hw n k hk0 hk hrot
    have hG0 : G ≠ 0 := by
      intro H
      rw [H,map_zero] at hN
      exact (Algebra.norm_ne_zero_iff.mpr a.ne_zero) hN
    have hG : (q:ℤ) ∣ coverBaseOrder (.some h) (Algebra.norm Base (a : L)) := by
      rw [hN,ConstantBaseOrder.order_ratMap g h hd G hG0]
      exact hInertOrder p hp hi
    have hBlock := RelativeCoboundaryBlocks.block_coboundary F q z hz hz0 a b hCob n
    have hSum := UnramifiedCoboundaryOrbit.dvd_order_sum_of_rotation
      z hz hqE hFE h w hw he a c n k hz0 hrot hBlock hG
    obtain ⟨j,hj⟩ := hqs
    have hper : (δ^k)^q = 1 := by
      have hCard := (IsGalois.card_aut_eq_finrank Base L).trans
        (coverKummer_galois_degree F₀ (NeZero.ne q) Fact.out z hz).2
      have ho := (orderOf_eq_card_of_forall_mem_zpowers
        (coverKummer_selected_generator F₀ Fact.out z hz)).trans hCard
      calc
        _ = (δ^q)^k := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ = _ := by rw [show δ^q = 1 from (congrArg (fun t => δ^t) ho).symm.trans (pow_orderOf_eq_one δ),one_pow]
    have hI (i : ℕ) : ((read : P → P)^[n])^[i] w = pull ((δ^k)^i) w := by
      rw [UpperFactorCycle.iterate_rotation z hz hqE hFE hz0 w n k hrot,← pow_mul]
    have H : coverBaseOrder (.some g) (C : RatFunc K) =
        (j:ℤ)*(∑ g' : Gal, f g') := by
      rw [hOrder]
      simp_rw [hI]
      change (∑ i ∈ Finset.range s, f ((δ^k)^i)) = _
      rw [show s = q*j from hj,periodic_sum (δ^k) q j hper f,sum_deck_powers z hz hprime k hk0 hk f]
    obtain ⟨u,hu⟩ := hSum
    refine ⟨u,?_⟩
    rw [H,show (∑ g' : Gal, f g') = (q:ℤ)*u from hu,show m / n = q*j from hj,Nat.cast_mul]
    ring


section IssuedTarget

variable {n d : ℕ} [NeZero (n+1)]
local notation "Qd" => (n+1)
local notation "R" => CoverFunctionField F₀ Qd
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
local instance : FiniteDimensional (RatFunc K) (CoverFunctionField F Qd) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F Qd)).ne_zero).finite


/-- At the issued nonmonic target, the real retained orbit equation
supplies the inert case; no independently specified order or
constant-extension norm preimage is necessary. -/
theorem issued_dvd_order (D : SplitKummerInfinityData F Qd d) (hsep : F.Separable)
    (hqK : ((Qd : ℕ):K) ≠ 0) (hprime : Nat.Prime Qd)
    (W : SplitCoverDivisor F Qd) (u target : K[X]) (hu : u ≠ 0)
    (c : K) (hc : c ≠ 0) (hTarget : target = Polynomial.C c*u)
    (hDiv : postNormPrefix D W Qd = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Qd u) (basePolynomial_map_ne_zero hu)))
    (g : {g : K[X] // Irreducible g}) (h : {h : E[X] // Irreducible h})
    (hd : h.val ∣ g.val.map φ) (hoff : ¬ g.val ∣ F)
    (w : HeightOneSpectrum (CoverAffineIntegral F₀ Qd))
    (hw : w.asIdeal.LiesOver (affineBaseIdeal h.val))
    (a b : Rˣ) (C : (RatFunc K)ˣ)
    (hN : Algebra.norm Base (a : R) = ratMap φ (algebraMap K[X] (RatFunc K) target))
    (hCob : CoefficientFrobenius.scheduled E F Qd (a : R)/(a : R) =
      coverKummerGenerator F₀ Qd (φ D.zeta)
        (ConstantPrimeComap.mapped_primitive (E := E) (splitInfinity_primitive D)).pow_eq_one
        (b : R)/(b : R))
    (hC : algebraMap Base R (ratMap φ (C : RatFunc K)) = (block F Qd m b : R)) :
    (↑(m / r h.val):ℤ) ∣ coverBaseOrder (.some g) (C : RatFunc K) := by
  apply offBranch_dvd_order D.zeta (splitInfinity_primitive D) hqK hsep hprime
    g h hd hoff w hw a b _ C hN hCob hC
  intro p hp hi
  exact ⟨W (.inl p),SealedOrbitRead.normalized_inert_unramified_order D hsep hqK W u target hu
    c hc hTarget hDiv g p hp hoff hi⟩

end IssuedTarget

end
end PrimeFieldFactorization.RiemannRoch.OffBranchBlockOrder
