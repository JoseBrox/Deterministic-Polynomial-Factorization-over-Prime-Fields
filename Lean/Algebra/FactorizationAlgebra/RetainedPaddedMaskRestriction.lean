module

public import FactorizationAlgebra.RetainedQuotientNativeRead

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PaddedMaskRestriction

noncomputable section

variable {K : Type} [Field K]
variable (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) {H : K[X]}
local notation "φ" => (algebraMap (ZMod p) K)
local notation "F" => (h.map φ)

/-- Restrict the same mask, via its literal monic representative, to
the embedded original polynomial. No marked value is sampled here. -/
def restrict (hmH : H.Monic) (M : MarkAlgebra H) : MarkAlgebra F :=
  AdjoinRoot.mk F (AdjoinRoot.modByMonicHom hmH M)

theorem restrict_mk (hmH : H.Monic) (hd : F ∣ H) (r : K[X]) :
    restrict p h hmH (AdjoinRoot.mk H r) = AdjoinRoot.mk F r := by
  rw [restrict,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.mk_eq_mk,modByMonic_eq_sub_mul_div,
    sub_sub_cancel_left,dvd_neg]
  exact hd.trans (dvd_mul_right H _)

theorem remainder (hm : h.Monic) (hmH : H.Monic) (M : MarkAlgebra H) :
    AdjoinRoot.modByMonicHom (hm.map φ) (restrict p h hmH M) =
      (AdjoinRoot.modByMonicHom hmH M) %ₘ F :=
  AdjoinRoot.modByMonicHom_mk (hm.map φ) _

/-- Only divisibility of the chart polynomials is needed; no native
coefficient assertion is made for the larger-chart representative. -/
theorem restrict_evaluation (hmH : H.Monic) (hd : F ∣ H) (M : MarkAlgebra H)
    (x : K) (hx : (F).IsRoot x) :
    markSpecialization F x hx (restrict p h hmH M) =
      markSpecialization H x (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hd)) M := by
  rw [restrict,mark_specialization_mk]
  let r := AdjoinRoot.modByMonicHom hmH M
  calc
    r.eval x = markSpecialization H x _ (AdjoinRoot.mk H r) :=
      (mark_specialization_mk _ _ _ _).symm
    _ = _ := congrArg (markSpecialization H x _) (AdjoinRoot.mk_leftInverse _ _)

variable [CharP K p]

theorem read_restricted (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (hmH : H.Monic) (hd : F ∣ H) (R : PrimeFieldScalarReader (K := K) p) (M : MarkAlgebra H)
    (hb : ∀ t (_ht : (F).IsRoot t), ∀ hT : H.IsRoot t,
      markSpecialization H t hT M = 0 ∨ markSpecialization H t hT M = 1) :
    let a := readOriginalQuotientMask p h hm R (restrict p h hmH M)
    a.map φ = (AdjoinRoot.modByMonicHom hmH M) %ₘ F ∧
      ∀ t (_ht : h.IsRoot t) (hT : H.IsRoot (φ t)),
        φ (a.eval t) = markSpecialization H (φ t) hT M := by
  obtain ⟨eq_map,heval⟩ := readOriginalQuotientMask_exact p h hm hs hsep hne R
    (restrict p h hmH M) (fun t ht => by rw [restrict_evaluation p h hmH hd]; exact hb t ht _)
  refine ⟨eq_map.trans (remainder p h hm hmH M),?_⟩
  intro t ht hT
  exact (heval t ht).trans (restrict_evaluation p h hmH hd M _ _)

variable [DecidableEq K]
variable {q : ℕ}

abbrev LargerReply (H : K[X]) (q : ℕ) := (K[X] × K[X]) ⊕ (Fin q → MarkAlgebra H)

/-- Reference adapter for an observed larger-chart mask reply. Search
once in original-mask index order, not on the padded marks. A larger
early split has no original-chart certificate here and is not forwarded. -/
def finish (hm : h.Monic) (hmH : H.Monic) (R : PrimeFieldScalarReader (K := K) p) :
    Option (LargerReply H q) → Option (Fin q × (ZMod p)[X] × (ZMod p)[X])
  | some (.inr M) =>
    (selectPreparedMaskGcd F (hm.map φ) (fun j => restrict p h hmH (M j))).map fun (j,g) =>
      (j,readPrimeFieldPolynomial p R g,readPrimeFieldPolynomial p R (F /ₘ g))
  | _ => none

/-- The selected index is the one actually passing on the restricted
mask. Both native factors come from the same existing working gcd and
quotient, not from a fresh search on the padded chart. -/
theorem finish_exact (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (hmH : H.Monic) (hd : F ∣ H) (R : PrimeFieldScalarReader (K := K) p)
    (M : Fin q → MarkAlgebra H)
    (hb : ∀ j t (_ht : (F).IsRoot t) (hT : H.IsRoot t),
      markSpecialization H t hT (M j) = 0 ∨ markSpecialization H t hT (M j) = 1)
    {j : Fin q} {g₀ c₀ : (ZMod p)[X]}
    (he : finish p h hm hmH R (some (.inr M)) = some (j,g₀,c₀)) :
    let a := readOriginalQuotientMask p h hm R (restrict p h hmH (M j))
    a.map φ = (AdjoinRoot.modByMonicHom hmH (M j)) %ₘ F ∧
      selectPreparedMaskGcd F (hm.map φ) (fun k => restrict p h hmH (M k)) = some (j,g₀.map φ) ∧
      g₀ = normalize (EuclideanDomain.gcd h (1-a)) ∧ c₀ = h /ₘ g₀ ∧
      c₀.map φ = F /ₘ (g₀.map φ) ∧ ProperSplit h g₀ c₀ ∧
      ∀ t (_ht : h.IsRoot t) (hT : H.IsRoot (φ t)),
        φ (a.eval t) = markSpecialization H (φ t) hT (M j) ∧
        (g₀.IsRoot t ↔ markSpecialization H (φ t) hT (M j) = 1) ∧
        (c₀.IsRoot t ↔ markSpecialization H (φ t) hT (M j) = 0) := by
  obtain ⟨⟨k,g⟩,hp,he⟩ := Option.map_eq_some_iff.mp he
  change (k,readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R (F /ₘ g)) = _ at he
  obtain ⟨hk,he⟩ := Prod.mk.inj he
  obtain ⟨hg₀,hc₀⟩ := Prod.mk.inj he
  subst k
  let a := readOriginalQuotientMask p h hm R (restrict p h hmH (M j))
  let d := normalize (EuclideanDomain.gcd h (1-a))
  obtain ⟨ha,hval⟩ := read_restricted p h hm hs hsep hne hmH hd R (M j) (hb j)
  have heₘ := ha.trans (remainder p h hm hmH (M j)).symm
  have hg : d.map φ = g :=
    (marked_selected_gcd_map p h a _ heₘ).trans
      (selectPreparedMaskGcd_sound (hm.map φ) _ j g hp).1.symm
  obtain ⟨dm,_,_,_,hleft,hright⟩ := split_test_monic_gcd h (1-a) hm hsep
  change d.Monic at dm
  have hc : (h /ₘ d).map φ = F /ₘ g := by rw [map_divByMonic _ dm,hg]
  have eg : g₀ = d := by rw [← hg₀,← hg,readPrimeFieldPolynomial_map]
  have ec : c₀ = h /ₘ d := by rw [← hc₀,← hc,readPrimeFieldPolynomial_map]
  have hProper : ProperSplit h d (h /ₘ d) := by
    obtain ⟨b,hb,hb₁,_⟩ := split_native_proper_pair_descends p h hm hs g (F /ₘ g)
      (selectPreparedMaskGcd_proper (hm.map φ) _ j g hp)
    have H := Polynomial.map_injective φ (φ).injective (hb₁.trans hg.symm)
    rwa [H] at hb
  rw [eg,ec]
  refine ⟨ha,by rwa [hg],rfl,rfl,by rw [hg,hc],hProper,?_⟩
  intro t ht hT
  have hv := hval t ht hT
  have he₁ : a.eval t = 1 ↔ markSpecialization H (φ t) hT (M j) = 1 := by
    rw [← hv, ← map_one φ, (φ).injective.eq_iff]
  have hzero : (1-a).eval t = 0 ↔ markSpecialization H (φ t) hT (M j) = 1 := by
    rw [eval_sub,eval_one,sub_eq_zero,eq_comm,he₁]
  have hcomp : markSpecialization H (φ t) hT (M j) ≠ 1 ↔
      markSpecialization H (φ t) hT (M j) = 0 := by
    rcases hb j _ (nativeRoot_in_originalChart p h t ht) hT with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ⟨hv,(hleft t ht).trans hzero,(hright t ht).trans (hzero.not.trans hcomp)⟩

omit [CharP K p] in
theorem finish_of_original_mixed (hm : h.Monic) (hmH : H.Monic) (hd : F ∣ H)
    (R : PrimeFieldScalarReader (K := K) p) (M : Fin q → MarkAlgebra H) (j : Fin q)
    (t u : ZMod p) (ht : h.IsRoot t) (hu : h.IsRoot u)
    (htH : H.IsRoot (φ t)) (huH : H.IsRoot (φ u))
    (h1 : markSpecialization H (φ t) htH (M j) = 1)
    (h0 : markSpecialization H (φ u) huH (M j) = 0) :
    (finish p h hm hmH R (some (.inr M))).isSome := by
  obtain ⟨i,g,he⟩ := selectPreparedMaskGcd_some_of_mixed (hm.map φ)
    (fun j => restrict p h hmH (M j)) j (φ t) (φ u)
    (nativeRoot_in_originalChart p h t ht) (nativeRoot_in_originalChart p h u hu)
    (by rw [restrict_evaluation p h hmH hd]; exact h1)
    (by rw [restrict_evaluation p h hmH hd]; exact h0)
  rw [finish,he]
  rfl

/-- Under Boolean labels exactly an original hit and an original
miss are needed. In particular a split confined to padding is refused. -/
theorem finish_isSome_iff (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (hmH : H.Monic) (hd : F ∣ H) (R : PrimeFieldScalarReader (K := K) p)
    (M : Fin q → MarkAlgebra H)
    (hb : ∀ j t (_ht : (F).IsRoot t) (hT : H.IsRoot t),
      markSpecialization H t hT (M j) = 0 ∨ markSpecialization H t hT (M j) = 1) :
    (finish p h hm hmH R (some (.inr M))).isSome ↔
      ∃ (j : Fin q) (t u : ZMod p) (_ht : h.IsRoot t) (_hu : h.IsRoot u)
        (htH : H.IsRoot (φ t)) (huH : H.IsRoot (φ u)),
        markSpecialization H (φ t) htH (M j) = 1 ∧ markSpecialization H (φ u) huH (M j) = 0 := by
  constructor
  · intro hsome
    obtain ⟨⟨j,g,c⟩,he⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_,_,hg,hc,_,hp,hl⟩ := finish_exact p h hm hs hsep hne hmH hd R M hb he
    let a := readOriginalQuotientMask p h hm R (restrict p h hmH (M j))
    have hg₁ : g ≠ 1 := fun H => by have h := hp.leftPositive; rw [H,natDegree_one] at h; omega
    have hc₁ : c ≠ 1 := fun H => by
      have hh := hp.factorization
      rw [H,mul_one] at hh
      have he := hp.leftStrict
      rw [hh] at he
      exact (lt_irrefl _ he)
    have hh := (split_test_endpoints h (1-a) hm hs hsep).2.2
    rw [← hg, ← hc] at hh
    obtain ⟨⟨t,ht,ht0⟩,⟨u,hu,hu0⟩⟩ := hh.mp ⟨hg₁,hc₁⟩
    obtain ⟨_,_,_,_,hleft,hright⟩ := split_test_monic_gcd h (1-a) hm hsep
    rw [← hg] at hleft hright
    rw [← hc] at hright
    let htH := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (nativeRoot_in_originalChart p h t ht)).trans hd)
    let huH := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (nativeRoot_in_originalChart p h u hu)).trans hd)
    exact ⟨j,t,u,ht,hu,htH,huH,(hl t ht htH).2.1.mp ((hleft t ht).mpr ht0),
      (hl u hu huH).2.2.mp ((hright u hu).mpr hu0)⟩
  · rintro ⟨j,t,u,ht,hu,htH,huH,h1,h0⟩
    exact finish_of_original_mixed p h hm hmH hd R M j t u ht hu htH huH h1 h0

end
end PrimeFieldFactorization.RiemannRoch.PaddedMaskRestriction
