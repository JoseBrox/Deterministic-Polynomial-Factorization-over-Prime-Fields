module

public import FactorizationAlgebra.RetainedDensePivotIdeal
public import FactorizationAlgebra.RetainedComplementaryPrefixIdeal
public import RetainedDensePivotRunF7

/-! The terminal dense bank of the nine existing alternate F7 packets
is an ordered basis of the second effective ideal of the actual
issued rounded divisor. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DensePivotIdealF7
open FirstMarkPositiveF7 FirstAlternateF7 DensePivotIdeal

noncomputable section

local instance denseIdealF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseIdealF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseIdealF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseIdealF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance denseIdealF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance denseIdealF7fraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree
local notation "emb" => (algebraMap B Lf)
local notation "τ" => galRestrict k[X] Kb Lf B σ
local notation "orderAt" => coverAffinePrincipalCoeff F (2+1)

def I : Ideal B := effectiveAffineIdeal (roundedOrbitExponents W)

def generator : B := ⟨alternateVector,alternateVector_integral⟩

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem generator_order (p : P) :
    (roundedOrbitExponents W p : ℤ) = orderAt (emb generator) p := by
  change ((W (.inl p)).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg (wAffine p),alternateRoundedSigned,add_apply,
    show E₀ (.inl p) = 0 from infinityDivisorOfSheets_affine _ p,add_zero]
  rfl

theorem first_ideal_principal : I = Ideal.span {generator} := by
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  change a ∈ effectiveAffineIdeal (roundedOrbitExponents W) ↔ _
  rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right ha,Ideal.mem_span_singleton]
  let c := emb generator
  let x := emb a
  have hc : c ≠ 0 := alternateVector_ne_zero
  have hx : x ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective B Lf)).mpr ha
  have hv (p : P) : orderAt x p = orderAt c p + orderAt (x/c) p := by
    have H : orderAt (c*(x/c)) p = orderAt c p + orderAt (x/c) p := by
      unfold coverAffinePrincipalCoeff
      rw [map_mul,WithZero.log_mul ((_root_.map_ne_zero (p.valuation Lf)).mpr hc)
        ((_root_.map_ne_zero (p.valuation Lf)).mpr (div_ne_zero hx hc)),neg_add]
    rw [mul_comm c,div_mul_cancel₀ _ hc] at H
    exact H
  constructor
  · intro H
    have H' : IsIntegral k[X] (x/c) := (coverAffine_integral_iff_nonnegative_orders _
      (div_ne_zero hx hc)).mpr fun p => by
        have hp' := H p
        rw [generator_order] at hp'
        change orderAt c p ≤ orderAt x p at hp'
        rw [hv] at hp'
        omega
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff («A» := B)).mp H'
    refine ⟨y,(IsFractionRing.injective B Lf) ?_⟩
    symm
    change emb (generator*y) = x
    rw [map_mul,show emb generator = c from rfl,hy,mul_comm c,div_mul_cancel₀ _ hc]
  · rintro ⟨y,hy⟩ p
    have he : x/c = emb y := by
      have H := congrArg emb hy
      rw [map_mul] at H
      exact (div_eq_iff hc).mpr (H.trans (mul_comm _ _))
    have hi : IsIntegral k[X] (x/c) := (IsIntegralClosure.isIntegral_iff («A» := B)).mpr ⟨y,he.symm⟩
    have H := (coverAffine_integral_iff_nonnegative_orders _ (div_ne_zero hx hc)).mp hi p
    rw [generator_order]
    change orderAt c p ≤ orderAt x p
    rw [hv]
    omega

def original (i : J) : B := generator * (β) i
def deck (j : J) : B := τ (original j)

theorem original_span :
    Submodule.span k[X] (Set.range original) = I.restrictScalars k[X] := by
  let f : B →ₗ[k[X]] B := LinearMap.mulLeft k[X] generator
  rw [show original = f ∘ (β) from rfl,Set.range_comp,← Submodule.map_span,(β).span_eq,first_ideal_principal]
  ext x
  rw [Submodule.mem_map]
  change (∃ z, z ∈ (⊤ : Submodule k[X] B) ∧ generator*z = x) ↔
    x ∈ Ideal.span {generator}
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,_,hz'⟩
    exact ⟨z,hz'.symm⟩
  · rintro ⟨z,hz'⟩
    exact ⟨z,Submodule.mem_top,hz'.symm⟩

theorem deck_span :
    Submodule.span k[X] (Set.range deck) = (retainedDeckIdeal D I).restrictScalars k[X] := by
  let f := (τ).toLinearEquiv.toLinearMap
  rw [show deck = f ∘ original from rfl,Set.range_comp,← Submodule.map_span,original_span]
  ext x
  rw [Submodule.mem_map]
  change (∃ z, z ∈ I ∧ τ z = x) ↔ x ∈ retainedDeckIdeal D I
  exact (retainedDeckIdeal_mem_iff D I x).symm

def packets (i j : J) : DensePivotRun.Words k (2+1) 20 :=
  DensePivotRun.pack (DensePivotCancelF7.mount (StreamingPivotBankF7.packet i j))

theorem same_input_order : productWords packets = DensePivotRunF7.inputs := rfl

theorem literal_packet_value (i j : J) :
    (β).equivFun.symm (packetColumn (packets i j)) = original i * deck j := by
  apply IsFractionRing.injective B Lf
  let C := packetColumn (packets i j)
  have he : (fun t => (β).repr ((β).equivFun.symm C) t) = C :=
    (β).equivFun.apply_symm_apply C
  have hC : C = StreamingPivotBankF7.column (StreamingPivotBankF7.packet i j) := by
    dsimp only [C,packetColumn,packets]
    rw [DensePivotRun.unpack_pack,DensePivotCancelF7.mount_exact]
    rfl
  change emb ((β).equivFun.symm C) = emb (original i * deck j)
  rw [← affineMonomialRows_value (2 : k) hz h3 hsep.squarefree,he,hC,
    StreamingPivotBankF7.packet_values,deck]
  rw [map_mul emb,algebraMap_galRestrict_apply k[X]]
  simp only [original,map_mul,affineMonomialBasis_value]
  rfl

theorem second_ideal_exact : carriedNormPrefixIdeal D I 2 = I * retainedDeckIdeal D I := by
  change I * retainedDeckIdeal D (I * retainedDeckIdeal D ⊤) = _
  have E : retainedDeckIdeal D (⊤ : Ideal B) = ⊤ := by
    unfold retainedDeckIdeal
    exact Ideal.map_top _
  rw [E,Ideal.mul_top]

/-- The selected original roots and exact issued W yield this real
executed product stage, with all three physical pivot slots authentic. -/
theorem issued_terminal_J2 :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ t f, DensePivotRun.run StreamingPivotBankF7.weights DensePivotRunF7.inputs = .done t f ∧
        (DensePivotRun.reveal t).cols none = 0 ∧
        (∀ j, ShiftPivot StreamingPivotBankF7.weights (bankColumn t j) j) ∧
        ∃ c : Module.Basis J k[X] ↥(affineIdealModule (carriedNormPrefixIdeal D I 2)),
          ∀ j, (c j).val = (β).equivFun.symm (bankColumn t j) := by
  obtain ⟨out,_,hcall,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  refine ⟨out,hcall,hroot,?_⟩
  have hn : I * retainedDeckIdeal D I ≠ ⊥ := by
    rw [← second_ideal_exact,carriedNormPrefixIdeal_exact D I W rfl wAffine]
    exact effectiveAffineIdeal_ne_bot _
  have hk : ∀ a ∈ columnsProduct packets, shiftedColumnKey StreamingPivotBankF7.weights a ≤ 3*20 := by
    unfold columnsProduct
    rw [same_input_order,DensePivotRunF7.inputs_exact]
    exact StreamingPivotBankF7.prepared_key_bound
  obtain H := product_bank_basis (2 : k) hz h3 hsep.squarefree
    I (retainedDeckIdeal D I) hn original deck original_span deck_span
    packets StreamingPivotBankF7.weights literal_packet_value hk
  rw [second_ideal_exact]
  simpa only [same_input_order] using H

end
end PrimeFieldFactorization.RiemannRoch.DensePivotIdealF7
