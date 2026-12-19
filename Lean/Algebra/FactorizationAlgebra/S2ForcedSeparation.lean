module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators

namespace PrimeFieldFactorization

section
variable {J L I : Type*} [AddCommGroup J] [AddCommGroup L] [Fintype I]

/-- Ambient quotient used only on the eligible pairs of the manuscript's T₁.
The relation is the image of the same integral infinity vector in both slots. -/
abbrev s2Relation (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) :=
  LinearMap.range (cls.prod lamL)

abbrev S2Ambient (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) :=
  (J × L) ⧸ s2Relation cls lamL

theorem s2_equal_labels_give_integral_relation {q : ℕ}
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (a : J) (W : L)
    (ε : I → S2Ambient cls lamL) (labels : I → ZMod q)
    (hsum : ∑ i, ε i = 0)
    (hclass : (Submodule.Quotient.mk (a,W) : S2Ambient cls lamL) =
      ∑ i, (labels i).val • ε i) (c : ZMod q) (hc : ∀ i, labels i = c) :
    ∃ B : L, cls B = a ∧ lamL B = W := by
  have hz : (Submodule.Quotient.mk (a,W) : S2Ambient cls lamL) = 0 := by
    calc
      _ = ∑ i, (labels i).val • ε i := hclass
      _ = ∑ i, c.val • ε i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := by rw [Finset.sum_nsmul, hsum, nsmul_zero]
  obtain ⟨B,hB⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  exact ⟨B, congrArg Prod.fst hB, congrArg Prod.snd hB⟩

/-- Assemble the T₁ expansion from the pullback decomposition and the degree
equation. Here B₀ is the degree-zero part of the integral infinity correction,
while Binf is the pullback of infinity minus q times the fixed infinity point.
The geometric function/divisor argument provides the displayed class equation. -/
theorem s2_expansion_from_degree_corrected_pullback {q : ℕ}
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (x : I → J) (e W B₀ Binf : L)
    (a : J) (labels : I → ZMod q) (dW dP : ℤ)
    (hdegree : (∑ i, ((labels i).val : ℤ)) + dW + (q : ℤ) * dP = 0)
    (hB₀ : lamL B₀ = W + dW • e) (hBinf : lamL Binf = (q : ℤ) • e)
    (hD : a = (∑ i, (labels i).val • x i) + cls (B₀ + dP • Binf)) :
    (Submodule.Quotient.mk (a,W) : S2Ambient cls lamL) =
      ∑ i, (labels i).val • (Submodule.Quotient.mk (x i,e) : S2Ambient cls lamL) := by
  let π := (s2Relation cls lamL).mkQ
  let B := B₀ + dP • Binf
  have hw : (∑ i, (labels i).val • e) + lamL B = W := by
    simp only [B, map_add, map_zsmul, hB₀, hBinf, smul_smul]
    have hn : (∑ i, (labels i).val • e) = (∑ i, ((labels i).val : ℤ)) • e := by
      classical
      have hh (S : Finset I) :
          (∑ i ∈ S, (labels i).val • e) = (∑ i ∈ S, ((labels i).val : ℤ)) • e := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih => simp [Finset.sum_insert, hi, ih, add_smul]
      exact hh Finset.univ
    rw [hn]
    rw [mul_comm dP (q : ℤ)]
    calc
      _ = W + ((∑ i, ((labels i).val : ℤ)) + dW + (q : ℤ) * dP) • e := by
        simp only [add_smul]; ac_rfl
      _ = W := by rw [hdegree, zero_smul, add_zero]
  have hb : (a,W) = (∑ i, (labels i).val • (x i,e)) + (cls.prod lamL) B := by
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, LinearMap.prod_apply]
      exact hD
    · simp only [Prod.snd_add, Prod.snd_sum, LinearMap.prod_apply]
      exact hw.symm
  have hzero : π ((cls.prod lamL) B) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  change π (a,W) = ∑ i, (labels i).val • π (x i,e)
  rw [hb, map_add, hzero, add_zero, map_sum]
  simp only [map_nsmul]

/-- Lean form of the maximal-index contradiction in Theorem separation111.
The terminal exclusion may come from any exact residue map killing lamL.
The expansion must be for the *last actual common* corrected divisor. -/
theorem s2_forced_separation_at_last_success {q : ℕ}
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (lamJ : J →ₗ[ℤ] J)
    (a : ℕ → J) (W : ℕ → L) (last m : ℕ) (hlast : last ≤ m)
    (lamInjective : Function.Injective lamL)
    (chainA : ∀ t < m, lamJ (a (t+1)) = a t)
    (chainW : ∀ t < m, lamL (W (t+1)) = W t)
    (hmax : ∀ t, last < t → t ≤ m → lamJ (a t) ≠ cls (W t))
    (hterminal : ∀ w : L, lamL w ≠ W m)
    (ε : I → S2Ambient cls lamL) (hsum : ∑ i, ε i = 0)
    (labels : I → ZMod q)
    (hclass : (Submodule.Quotient.mk (a last,W last) : S2Ambient cls lamL) =
      ∑ i, (labels i).val • ε i) :
    ∃ i j : I, labels i ≠ labels j := by
  classical
  by_contra! h
  have hconst : ∃ c : ZMod q, ∀ i, labels i = c := by
    cases isEmpty_or_nonempty I with
    | inl hi => exact ⟨0, fun i => (hi.elim i)⟩
    | inr hi =>
      obtain ⟨i⟩ := hi
      exact ⟨labels i, fun j => h j i⟩
  obtain ⟨c,hc⟩ := hconst
  obtain ⟨B,hJB,hLB⟩ :=
    s2_equal_labels_give_integral_relation cls lamL _ _ ε labels hsum hclass c hc
  by_cases hh : last = m
  · subst last
    exact hterminal B hLB
  · have hlt : last < m := by omega
    have hsucc : lamJ (a (last+1)) = cls (W (last+1)) := by
      rw [chainA last hlt, ← hJB, lamInjective (hLB.trans (chainW last hlt).symm)]
    exact hmax (last+1) (by omega) (by omega) hsucc

/-- A nonzero terminal residue gives the required integral exclusion; an
identity only over rational coefficients cannot substitute for this guard. -/
theorem s2_terminal_exclusion_of_residue {q : ℕ}
    (lamL : L →ₗ[ℤ] L) (res : L →ₗ[ℤ] ZMod q)
    (hkill : ∀ w, res (lamL w) = 0) (W : L) (hn : res W ≠ 0) :
    ∀ w : L, lamL w ≠ W :=
  fun w h => hn ((congrArg res h).symm.trans (hkill w))


/-- The divisor of the cover coordinate supplies one *integral* relation:
both the class sum and the infinity sum must be represented by the same B. -/
theorem s2_augmentation_relation
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (x : I → J) (e B : L)
    (hx : (∑ i, x i) = cls B) (hB : Fintype.card I • e = lamL B) :
    (∑ i, (Submodule.Quotient.mk (x i,e) : S2Ambient cls lamL)) = 0 := by
  let π := (s2Relation cls lamL).mkQ
  change (∑ i, π (x i,e)) = 0
  rw [← map_sum]
  have hp : (∑ i, (x i,e)) = (cls.prod lamL) B := by
    ext
    · simp only [Prod.fst_sum, LinearMap.prod_apply]
      exact hx
    · simp only [Prod.snd_sum, LinearMap.prod_apply, Finset.sum_const, Finset.card_univ]
      exact hB
  rw [hp]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)

/-- Arithmetic part of terminal primitivity: the actual residue of Wₘ is
the reduced integer N/qʳ times a unit. -/
theorem s2_terminal_exclusion_of_unit_residue {q n : ℕ}
    (lamL : L →ₗ[ℤ] L) (res : L →ₗ[ℤ] ZMod q)
    (hkill : ∀ w, res (lamL w) = 0) (W : L)
    (u : (ZMod q)ˣ) (hres : res W = (n : ZMod q) * (u : ZMod q)) (hn : ¬ q ∣ n) :
    ∀ w : L, lamL w ≠ W := by
  apply s2_terminal_exclusion_of_residue lamL res hkill W
  rw [hres]
  intro hz
  have hz' : (n : ZMod q) = 0 := (Units.mul_left_inj u).mp (hz.trans (zero_mul _).symm)
  have hv := congrArg ZMod.val hz'
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  exact hn (Nat.dvd_of_mod_eq_zero hv)

/-- Combined S2 reduction. Index I is the finite type of original roots.
The needed label theorem is now exactly the degree-corrected pullback
identity on the genuine last successful common divisor, not a premise
already asserting separation or a root subset. -/
theorem s2_forced_separation_from_pullback {q n : ℕ}
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (lamJ : J →ₗ[ℤ] J)
    (a : ℕ → J) (W : ℕ → L) (last m : ℕ) (hlast : last ≤ m)
    (lamInjective : Function.Injective lamL)
    (chainA : ∀ t < m, lamJ (a (t+1)) = a t)
    (chainW : ∀ t < m, lamL (W (t+1)) = W t)
    (hmax : ∀ t, last < t → t ≤ m → lamJ (a t) ≠ cls (W t))
    (res : L →ₗ[ℤ] ZMod q) (hkill : ∀ w, res (lamL w) = 0)
    (u : (ZMod q)ˣ) (hres : res (W m) = (n : ZMod q) * (u : ZMod q)) (hn : ¬ q ∣ n)
    (x : I → J) (e Brel B₀ Binf : L)
    (hx : (∑ i, x i) = cls Brel) (hB : Fintype.card I • e = lamL Brel)
    (labels : I → ZMod q) (dW dP : ℤ)
    (hdegree : (∑ i, ((labels i).val : ℤ)) + dW + (q : ℤ) * dP = 0)
    (hB₀ : lamL B₀ = W last + dW • e) (hBinf : lamL Binf = (q : ℤ) • e)
    (hD : a last = (∑ i, (labels i).val • x i) + cls (B₀ + dP • Binf)) :
    ∃ i j : I, labels i ≠ labels j :=
  s2_forced_separation_at_last_success cls lamL lamJ a W last m hlast lamInjective
    chainA chainW hmax (s2_terminal_exclusion_of_unit_residue lamL res hkill _ u hres hn)
    (fun i => Submodule.Quotient.mk (x i,e))
    (s2_augmentation_relation cls lamL x e Brel hx hB)
    labels (s2_expansion_from_degree_corrected_pullback cls lamL x e _ B₀ Binf _ labels dW dP
      hdegree hB₀ hBinf hD)


/-- Output on the exact marked roots: the geometric indices are the subtype
of original roots. Equality of the actual phase-plus-valuation observations
would imply equality of their geometry residues. -/
theorem s2_separated_original_roots {q : ℕ} {T : Type*} (root : T → Prop)
    (labels : {t // root t} → ZMod q) (val phase : T → Fin q)
    (hlabel : ∀ t : {x // root x}, labels t = ((val t + phase t).val : ZMod q))
    (hsep : ∃ i j : {x // root x}, labels i ≠ labels j) :
    ∃ t u, root t ∧ root u ∧ val t + phase t ≠ val u + phase u := by
  obtain ⟨i,j,hij⟩ := hsep
  exact ⟨i,j,i.property,j.property,fun h => hij (by rw [hlabel i, hlabel j, h])⟩

/-- The immediate preceding success in the actual descending class chain.
Iterating this proves the initial-segment assertion used in binary search. -/
theorem s2_success_predecessor
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (lamJ : J →ₗ[ℤ] J)
    (aNow aNext : J) (WNow WNext : L)
    (commute : ∀ w, lamJ (cls w) = cls (lamL w))
    (ha : lamJ aNext = aNow) (hW : lamL WNext = WNow)
    (hNext : lamJ aNext = cls WNext) : lamJ aNow = cls WNow := by
  rw [← ha, hNext, commute, hW]

end

end PrimeFieldFactorization
