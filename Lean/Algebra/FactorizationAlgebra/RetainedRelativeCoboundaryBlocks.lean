module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates

/-! Literal products of the relative coefficient conjugates of a
supplied deck coboundary. The full-period product lies on the original
rational base; no norm preimage is produced here. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial hiding map_div
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.RelativeCoboundaryBlocks
noncomputable section

open FixedCoverCoordinates (ratMap rational_fixed)
variable {K E : Type} [Field K] [Fintype K] [Field E] [Algebra K E]
variable (F : K[X]) (q : ℕ)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "G" => coverKummerPolynomial F₀ q
local notation "L" => CoverFunctionField F₀ q
local notation "B" => RatFunc E
local notation "τ" => CoefficientFrobenius.scheduled E F q
local notation "m" => Module.finrank K E
local notation "fr" => FiniteField.frobeniusAlgHom K E

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]

/-- The actual ordered block: each term is the corresponding coefficient
Frobenius iterate of the same supplied unit. -/
def block (r : ℕ) (b : Lˣ) : Lˣ :=
  ∏ j ∈ Finset.range r, Units.map ((τ^j).toMonoidHom) b

theorem block_value (r : ℕ) (b : Lˣ) :
    (block F q r b : L) = ∏ j ∈ Finset.range r, (τ^j) (b : L) := by
  rw [block,Units.coe_prod]
  rfl

variable [NeZero q]
variable (ζ : E) (hζ : IsPrimitiveRoot ζ q)
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one

omit [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
private theorem commutes (hfix : fr ζ = ζ) (r : ℕ) (x : L) :
    (τ^r) (σ x) = σ ((τ^r) x) := by
  have H : Function.Commute (τ : L → L) (σ : L → L) :=
    DFunLike.congr_fun (CoefficientFrobenius.commutes_deck E F q (fr) ζ hζ.pow_eq_one hfix)
  exact (H.iterate_left r) x

/-- The literal supplied quotient transports to any block of relative
Frobenius conjugates. This is the σ(cᵣ)/cᵣ orientation. -/
theorem block_coboundary (hfix : fr ζ = ζ) (a b : Lˣ)
    (hC : τ (a : L) / (a : L) = σ (b : L) / (b : L)) (r : ℕ) :
    (τ^r) (a : L) / (a : L) = σ (block F q r b : L) / (block F q r b : L) := by
  induction r with
  | zero =>
    simp [block, a.ne_zero]
  | succ r ih =>
    have H := congrArg (fun x : L => (τ^r) x) hC
    rw [map_div₀,map_div₀,commutes F q ζ hζ hfix] at H
    change (τ^(r+1)) (a : L) / (τ^r) (a : L) = _ at H
    have ha := (_root_.map_ne_zero (τ^r)).mpr a.ne_zero
    rw [block_value F q (r+1),Finset.prod_range_succ,← block_value F q r]
    calc
      _ = ((τ^(r+1)) (a : L) / (τ^r) (a : L)) * ((τ^r) (a : L) / (a : L)) :=
        (div_mul_div_cancel₀ ha).symm
      _ = _ := by rw [H,ih,div_mul_div_comm,map_mul,mul_comm (σ ((τ^r) (b : L))),mul_comm ((τ^r) (b : L))]

variable [Finite E]

/-- Rotation permutes the terms of the full actual coefficient
period. This part does not need the deck relation. -/
theorem full_block_frobenius_fixed (b : Lˣ) :
    τ (block F q m b : L) = (block F q m b : L) := by
  have ht : τ^m = 1 :=
    (CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _)
  have he : (τ^m) (b : L) = (b : L) := by
    rw [ht]
    rfl
  apply mul_right_cancel₀ b.ne_zero
  have H : τ (block F q m b : L) * (b : L) = (block F q (m+1) b : L) := by
    rw [block_value F q m,block_value F q (m+1),map_prod,Finset.prod_range_succ']
    simp only [pow_zero,RingHom.one_def,RingHom.id_apply,pow_succ',RingHom.mul_def,RingHom.comp_apply]
  rw [H,block_value F q (m+1),Finset.prod_range_succ,he,← block_value]

variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]

/-- The same full-period product is deck-fixed by the block identity
and coefficient-fixed by rotation. First read it in E(X), then descend
its exact canonical numerator and monic denominator to K(X).
No norm preimage or chosen-E divisor comparison is assumed or returned. -/
theorem full_block_descends (hfix : fr ζ = ζ) (a b : Lˣ)
    (hC : τ (a : L) / (a : L) = σ (b : L) / (b : L)) :
    τ (block F q m b : L) = (block F q m b : L) ∧
    σ (block F q m b : L) = (block F q m b : L) ∧
    ∃ c : (RatFunc K)ˣ, algebraMap B L (ratMap φ (c : RatFunc K)) =
      (block F q m b : L) := by
  let C := block F q m b
  have ht := full_block_frobenius_fixed F q b
  have H := block_coboundary F q ζ hζ hfix a b hC m
  rw [(CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _),
    RingHom.one_def,RingHom.id_apply,div_self a.ne_zero] at H
  have hs : σ (C : L) = (C : L) := (div_eq_one_iff_eq C.ne_zero).mp H.symm
  have hGal (δ : L ≃ₐ[B] L) : δ (C : L) = (C : L) := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (coverKummer_selected_generator F₀ Fact.out ζ hζ δ))
    have hp (j : ℕ) : (σ^j) (C : L) = (C : L) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hs]
    exact hi ▸ hp i
  obtain ⟨z,hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (C : L)).mpr hGal
  have hψ : CoefficientFrobenius.coefficients (fr).toRingHom z = z := by
    apply (algebraMap B L).injective
    trans τ (algebraMap B L z)
    · exact (CoefficientFrobenius.action_of E F q (fr) z).symm
    · rw [hz,ht]
  obtain ⟨p,d,_,_,_,hp⟩ := rational_fixed z hψ
  let c := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) d
  have hc : algebraMap B L (ratMap φ c) = (C : L) := by rw [show ratMap φ c = z from hp,hz]
  have hc0 : c ≠ 0 := by
    intro he
    rw [he,map_zero,map_zero] at hc
    exact C.ne_zero hc.symm
  exact ⟨ht,hs,Units.mk0 c hc0,hc⟩

end
end PrimeFieldFactorization.RiemannRoch.RelativeCoboundaryBlocks
