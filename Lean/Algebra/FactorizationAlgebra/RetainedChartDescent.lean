module

public import FactorizationAlgebra.RetainedMeetBinary
public import FactorizationAlgebra.MarkedNativeBridge

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (H : K[X]) (q : ℕ) [NeZero q]

omit [Fintype K] [DecidableEq K] in
/-- At one mark, an authenticated valuation has only one summand. At
label j its convolution reads just the phase at j-v. No uniqueness of
a solver-returned phase or legality of the chosen gamma is a premise. -/
private theorem convolution_at_mark (V P : Fin q → MarkAlgebra H)
    (t : K) (ht : H.IsRoot t) (v j : Fin q)
    (hV : ∀ a, markSpecialization H t ht (V a) = if a = v then 1 else 0) :
    markSpecialization H t ht (ramificationLabelTest V P j) =
      markSpecialization H t ht (P (j-v)) := by
  let e := markSpecialization H t ht
  change e (ramificationLabelTest V P j) = e _
  have E (a b : Fin q) :
      e (if a+b = j then V a * P b else 0) =
        if a+b = j then e (V a) * e (P b) else 0 := by
    split <;> simp only [map_mul, map_zero]
  simp only [ramificationLabelTest, map_sum, E, e, hV]
  rw [Finset.sum_eq_single v]
  · simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single (j-v)]
    · simp [add_comm v]
    · intro b _ hb
      have hne : ¬v+b = j := by
        intro he
        apply hb
        rw [← he, add_comm, add_sub_cancel_right]
      simp [hne]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · simp

/-- An actual successful scalar readout is Boolean on the original
chart as soon as its valuation masks are authenticated there. -/
private theorem branchReturned_bools (ζ γ : K) (V M : Fin q → MarkAlgebra H)
    (A B : K[X][X]) (h : callBranchS2 H q ζ γ V A B = some (.inr M))
    (t : K) (ht : H.IsRoot t) (v : Fin q)
    (hv : ∀ a, markSpecialization H t ht (V a) = if a = v then 1 else 0) (j : Fin q) :
    markSpecialization H t ht (M j) = 0 ∨ markSpecialization H t ht (M j) = 1 := by
  unfold callBranchS2 at h
  cases hcase : branchWeightedRegularOrSplit H q A B with
  | none => simp [hcase] at h
  | some out =>
    cases out with
    | split g c => simp [hcase] at h
    | regular N D =>
      simp only [hcase, Option.map_some, Option.some.injEq, Sum.inr.injEq] at h
      rw [← h, convolution_at_mark H q _ _ t ht v j hv, branchS2PhaseMask_specializes]
      split <;> simp

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]

/-- The selected regular/mask branch of the binary meet lands in the
original, unpadded chart. Every output mask is represented by its actual
monic remainder there, with coefficients in the prime field. A proper
working-field gcd on that mask is the image of the corresponding native
gcd and its exact quotient. Only the *input* valuation mask has a
specialization hypothesis; no readout, phase or reconstructed mask is
given as a certificate. No claim is made that any mask passes the strict
degree test, or about a different driver branch. -/
theorem binarySelectedMasks_descend
    {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
    (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hn : h ≠ 1)
    (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (V : ℕ → Fin q → MarkAlgebra (h.map (algebraMap (ZMod p) K)))
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (v : SelectedMeet (K := K) width)
    (hv : runBinaryRetainedMeet width order jets N = some v)
    (M : Fin q → MarkAlgebra (h.map (algebraMap (ZMod p) K)))
    (hout : callBinaryMeetS2 width order jets (h.map (algebraMap (ZMod p) K)) q N ζ gamma V
      C B den columns = some (v.1, some (.inr M)))
    (hV : ∀ t : ZMod p,
      ∀ ht : (h.map (algebraMap (ZMod p) K)).IsRoot (algebraMap (ZMod p) K t),
      ∃ s : Fin q, ∀ j,
        markSpecialization _ _ ht (V v.1 j) = if j = s then 1 else 0) :
    ∀ j : Fin q,
      let φ := algebraMap (ZMod p) K
      let F := h.map φ
      let r := AdjoinRoot.modByMonicHom (hm.map φ) (M j)
      let D := normalize (EuclideanDomain.gcd F (1-r))
      ∃ a : (ZMod p)[X], a.map φ = r ∧
        ∀ (_hpos : 0 < D.natDegree) (_hlt : D.natDegree < F.natDegree),
          let d := normalize (EuclideanDomain.gcd h (1-a))
          ProperSplit h d (h /ₘ d) ∧ d.map φ = D ∧
            (h /ₘ d).map φ = F /ₘ D := by
  intro j
  dsimp only
  let φ := algebraMap (ZMod p) K
  let F := h.map φ
  let Fm : F.Monic := hm.map φ
  let r := AdjoinRoot.modByMonicHom Fm (M j)
  let D := normalize (EuclideanDomain.gcd F (1-r))
  let rows := retainedCircuitRows F q (selectedMeetRows width C B den columns v)
  have hcall : callBranchS2 F q ζ (gamma v) (V v.1) rows.num rows.den = some (.inr M) := by
    simp only [callBinaryMeetS2, hv, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      true_and, callRetainedCircuitS2, Option.bind_some] at hout
    change (if rows.num ≠ 0 ∧ rows.den ≠ 0 then _ else none) = _ at hout
    split at hout
    · exact hout
    · contradiction
  have F1 : F ≠ 1 := by
    intro he
    apply hn
    apply Polynomial.map_injective φ φ.injective
    change mapRingHom φ h = mapRingHom φ 1
    rw [map_one]
    exact he
  have hd : r.natDegree < h.natDegree := by
    rw [← natDegree_map φ (p := h)]
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (M j)
    change (AdjoinRoot.modByMonicHom Fm (M j)).natDegree < F.natDegree
    rw [← hb, AdjoinRoot.modByMonicHom_mk Fm]
    exact natDegree_modByMonic_lt _ Fm F1
  have hbool (t : ZMod p) (ht : h.IsRoot t) :
      r.eval (φ t) = 0 ∨ r.eval (φ t) = 1 := by
    have Ht : F.IsRoot (φ t) := by
      change (h.map φ).eval (φ t) = 0
      rw [eval_map, eval₂_at_apply, (IsRoot.def.mp ht), map_zero]
    obtain ⟨s,hs⟩ := hV t Ht
    have he : r.eval (φ t) = markSpecialization F (φ t) Ht (M j) := by
      rw [← AdjoinRoot.mk_leftInverse Fm (M j)]
      exact (mark_specialization_mk _ _ _ _).symm
    rw [he]
    exact branchReturned_bools F q _ _ _ _ _ _ hcall _ Ht s hs j
  obtain ⟨a, ha⟩ := (existsUnique_primeField_polynomial_of_frobenius_fixed p K r
    (reduced_boolean_mask_fixed p h hm hs hsep r hd hbool)).exists
  refine ⟨a, ha, ?_⟩
  intro hpos hlt
  let d := normalize (EuclideanDomain.gcd h (1-a))
  have hdmap : d.map φ = D := marked_selected_gcd_map p h a r ha
  have hddiv : d ∣ h := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hdm : d.Monic := by
    apply monic_normalize
    intro he
    exact hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp he).1
  have hprod : d * (h /ₘ d) = h := by
    have hh := modByMonic_add_div h d
    rwa [(modByMonic_eq_zero_iff_dvd hdm).mpr hddiv, zero_add] at hh
  have hdeg : d.natDegree = D.natDegree := (natDegree_map φ).symm.trans (congrArg natDegree hdmap)
  have Hdeg : F.natDegree = h.natDegree := natDegree_map φ
  exact ⟨properSplit_of_degree_test hm hdm hprod (hdeg ▸ hpos) (hdeg ▸ Hdeg ▸ hlt),
    hdmap, by rw [map_divByMonic _ hdm, hdmap]⟩

end
end FactorizationAlgebra.CyclicCoverMarks
