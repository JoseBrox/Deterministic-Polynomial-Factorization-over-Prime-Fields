module

public import FactorizationAlgebra.MarkedCyclicCaller
public import FactorizationAlgebra.PrimeFieldDescent
public import FactorizationAlgebra.SplitQuotient

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Pull a physical two-mark value back to the original diagonal T=U,
without choosing a root or identifying the two marks in the caller. -/
def ramificationDiagonal (F : K[X]) :
    RamificationMarkAlgebra F F →+* AdjoinRoot F :=
  AdjoinRoot.lift (RingHom.id _) (AdjoinRoot.root F) (by
    rw [eval₂_map]
    exact AdjoinRoot.eval₂_root F)

theorem ramificationDiagonal_specializes
    (F : K[X]) (a : RamificationMarkAlgebra F F) (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (ramificationDiagonal F a) =
      ramificationPairProjection F F t t ht ht a := by
  obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective a
  unfold ramificationDiagonal ramificationPairProjection
  rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, hom_eval₂]
  have hr : markSpecialization F t ht (AdjoinRoot.root F) = t := by
    unfold markSpecialization
    rw [AdjoinRoot.lift_root]
  rw [hr]
  rfl

/-- Canonical working-field representative, computed by quotient reduction,
rather than by reconstructing values from named roots. -/
def markedDiagonalRepresentative (F : K[X]) (hm : F.Monic)
    (a : RamificationMarkAlgebra F F) : K[X] :=
  AdjoinRoot.modByMonicHom hm (ramificationDiagonal F a)

theorem markedDiagonalRepresentative_eval
    (F : K[X]) (hm : F.Monic) (a : RamificationMarkAlgebra F F) (t : K) (ht : F.IsRoot t) :
    (markedDiagonalRepresentative F hm a).eval t =
      ramificationPairProjection F F t t ht ht a := by
  calc
    _ = markSpecialization F t ht (AdjoinRoot.mk F (markedDiagonalRepresentative F hm a)) :=
      (mark_specialization_mk F _ t ht).symm
    _ = markSpecialization F t ht (ramificationDiagonal F a) :=
      congrArg (markSpecialization F t ht) (AdjoinRoot.mk_leftInverse hm _)
    _ = _ := ramificationDiagonal_specializes F a t ht

theorem markedDiagonalRepresentative_degree
    (F : K[X]) (hm : F.Monic) (hn : F ≠ 1) (a : RamificationMarkAlgebra F F) :
    (markedDiagonalRepresentative F hm a).natDegree < F.natDegree := by
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (ramificationDiagonal F a)
  unfold markedDiagonalRepresentative
  rw [← hA, AdjoinRoot.modByMonicHom_mk hm]
  exact natDegree_modByMonic_lt A hm hn

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]

/-- On the manuscript's completely split separable base input, a reduced
mask with Boolean values on the original diagonal is genuinely native.
The degree guard supplies the missing direction from values to coefficients. -/
theorem reduced_boolean_mask_fixed
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (r : K[X]) (hr : r.natDegree < h.natDegree)
    (hbool : ∀ t : ZMod p, h.IsRoot t →
      r.eval (algebraMap (ZMod p) K t) = 0 ∨ r.eval (algebraMap (ZMod p) K t) = 1) :
    ∀ i, (r.coeff i) ^ p = r.coeff i := by
  classical
  let φ := algebraMap (ZMod p) K
  let ψ := frobenius K p
  let roots := h.roots.toFinset
  have hc : Fintype.card roots = h.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      hs.natDegree_eq_card_roots]
  have hev (x : roots) : (r.map ψ).eval (φ (x : ZMod p)) = r.eval (φ (x : ZMod p)) := by
    have hx : h.IsRoot (x : ZMod p) :=
      (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp x.property)
    have hfx : ψ (φ (x : ZMod p)) = φ (x : ZMod p) :=
      (pow_prime_eq_self_iff_scalar p K _).mpr ⟨x, rfl⟩
    have key : ψ (r.eval (φ (x : ZMod p))) = (r.map ψ).eval (φ (x : ZMod p)) := by
      rw [← eval₂_id, hom_eval₂, hfx, RingHom.comp_id, eval_map]
    rw [← key]
    rcases hbool x hx with h0 | h1
    · change r.eval (φ (x : ZMod p)) = 0 at h0
      rw [h0, map_zero]
    · change r.eval (φ (x : ZMod p)) = 1 at h1
      rw [h1, map_one]
  have hf : r.map ψ = r := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun x : roots => φ (x : ZMod p))
      (fun a b hab => Subtype.ext (φ.injective hab)) hev
    rw [hc, natDegree_map ψ, max_self]
    exact hr
  intro i
  exact (coeff_map ψ i).symm.trans (congrArg (fun z : K[X] => z.coeff i) hf)


/-- Compile a concrete marked mask to the native gcd endpoint. Roots are
proof witnesses only: quotient pullback and reduction happen on the mask. -/
theorem marked_mask_native_gcd
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (hn : h ≠ 1)
    (mask : RamificationMarkAlgebra (h.map (algebraMap (ZMod p) K))
        (h.map (algebraMap (ZMod p) K)))
    (test : ZMod p → Bool)
    (hsem : ∀ t, ∀ ht' :
        (h.map (algebraMap (ZMod p) K)).IsRoot (algebraMap (ZMod p) K t),
      ramificationPairProjection _ _ _ _ ht' ht' mask = if test t then 1 else 0)
    (hit : ∃ t, h.IsRoot t ∧ test t = true)
    (miss : ∃ t, h.IsRoot t ∧ test t = false) :
    ∃ a : (ZMod p)[X],
      a.map (algebraMap (ZMod p) K) = markedDiagonalRepresentative _ (hm.map _) mask ∧
      (∀ t, h.IsRoot t → a.eval t = if test t then 1 else 0) ∧
      ProperSplit h (normalize (EuclideanDomain.gcd h (1 - a)))
        (h /ₘ normalize (EuclideanDomain.gcd h (1 - a))) := by
  classical
  let φ := algebraMap (ZMod p) K
  let H := h.map φ
  have Hm : H.Monic := hm.map φ
  have Hn : H ≠ 1 := by
    intro he
    have hz : H.natDegree = 0 := Hm.natDegree_eq_zero.mpr he
    have hh : h.natDegree = 0 := (natDegree_map φ).symm.trans hz
    exact hn (hm.natDegree_eq_zero.mp hh)
  let r := markedDiagonalRepresentative H Hm mask
  have sem (t : ZMod p) (ht : h.IsRoot t) : r.eval (φ t) = if test t then 1 else 0 := by
    have ht' : H.IsRoot (φ t) := by
      change (h.map φ).eval (φ t) = 0
      rw [eval_map, eval₂_at_apply, (IsRoot.def.mp ht), map_zero]
    exact (markedDiagonalRepresentative_eval H Hm mask (φ t) ht').trans (hsem t ht')
  have hd : r.natDegree < h.natDegree :=
    (markedDiagonalRepresentative_degree H Hm Hn mask).trans_eq (natDegree_map φ)
  have hf := reduced_boolean_mask_fixed p h hm hs hsep r hd (fun t ht => by
    rw [sem t ht]
    cases test t <;> simp)
  obtain ⟨a, ha⟩ :=
    (existsUnique_primeField_polynomial_of_frobenius_fixed p K r hf).exists
  have haeval (t : ZMod p) (ht : h.IsRoot t) :
      a.eval t = if test t then 1 else 0 := by
    apply φ.injective
    have he := sem t ht
    rw [← ha, eval_map, eval₂_at_apply] at he
    cases htst : test t <;> simpa only [htst, Bool.false_eq_true, ite_false, ite_true, map_zero, map_one] using he
  obtain ⟨e, he⟩ := split_quotient_equiv_eval h hm hs hsep
  have hdvd : h ∣ a * (a - 1) := by
    have hz : AdjoinRoot.mk h (a * (a - 1)) = AdjoinRoot.mk h 0 := by
      apply e.injective
      funext t
      change e (Ideal.Quotient.mk _ (a * (a - 1))) t = e (Ideal.Quotient.mk _ 0) t
      rw [he, he, eval_mul, eval_sub, eval_one, eval_zero]
      have ht := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
      rw [haeval t ht]
      cases test (t : ZMod p) <;> simp
    simpa only [sub_zero] using AdjoinRoot.mk_eq_mk.mp hz
  have hnot (b : (ZMod p)[X]) (t : ZMod p) (ht : h.IsRoot t)
      (hb : b.eval t ≠ 0) : ¬ h ∣ b := by
    rintro ⟨v, rfl⟩
    exact hb (by rw [eval_mul, IsRoot.def.mp ht, zero_mul])
  obtain ⟨t, ht, h1⟩ := hit
  obtain ⟨u, hu, h0⟩ := miss
  have hna := hnot a t ht (by rw [haeval t ht, h1]; simp)
  have hnb := hnot (a - 1) u hu (by rw [eval_sub, eval_one, haeval u hu, h0]; simp)
  have hz : h ∣ (1 - a) * a := by
    rw [← neg_sub, neg_mul, mul_comm (a - 1) a]
    exact dvd_neg.mpr hdvd
  have hnz : ¬ h ∣ 1 - a := by
    rw [← neg_sub, dvd_neg]
    exact hnb
  exact ⟨a, ha, haeval, native_properSplit_of_product_zero_mod h (1 - a) a hm hz hnz hna⟩



omit [CharP K p] in
/-- The selected native gcd is literally the working-field normalized gcd
of the reduced marked mask, not just associated to it. This keeps the
verification endpoint aligned even if the implementation takes that gcd
before reading its verified native coefficients. -/
theorem marked_selected_gcd_map
    [DecidableEq K] (h a : (ZMod p)[X]) (r : K[X])
    (ha : a.map (algebraMap (ZMod p) K) = r) :
    (normalize (EuclideanDomain.gcd h (1 - a))).map (algebraMap (ZMod p) K) =
      normalize (EuclideanDomain.gcd (h.map (algebraMap (ZMod p) K)) (1 - r)) := by
  rw [map_normalize, ← gcd_map]
  simp [ha]

/-- Consume the actual marked caller output, including the valuation masks and
the two actual separated S2 diagonal values, not independently supplied
Boolean vectors. Producer obligations are the globally typed diagonal data
and the actual separation theorem. -/
theorem marked_caller_to_native_gcd [Fintype K] [DecidableEq K]
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hn : h ≠ 1)
    (q : ℕ) [NeZero q] (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    {Data : Type*} (input : Data)
    (solve : Data → (SimultaneousCyclicCover (h.map (algebraMap (ZMod p) K)) q →+*
      MarkAlgebra (h.map (algebraMap (ZMod p) K))) →
      Option (MarkedLocalReply (h.map (algebraMap (ZMod p) K)) (h.map (algebraMap (ZMod p) K)) q))
    (r : MarkedLocalReply (h.map (algebraMap (ZMod p) K)) (h.map (algebraMap (ZMod p) K)) q)
    (hsolve : solve input (tautologicalCyclicMark _ q (NeZero.ne q)) = some r)
    (hr : MarkedReplyValid _ _ q (NeZero.ne q) r)
    (V : Fin q → RamificationMarkAlgebra (h.map (algebraMap (ZMod p) K)) (h.map (algebraMap (ZMod p) K)))
    (v phase : ZMod p → Fin q)
    (hV : ∀ t (ht : (h.map (algebraMap (ZMod p) K)).IsRoot (algebraMap (ZMod p) K t)) a,
      ramificationPairProjection _ _ _ _ ht ht (V a) = if a = v t then 1 else 0)
    (hphase : ∀ t (ht : (h.map (algebraMap (ZMod p) K)).IsRoot (algebraMap (ZMod p) K t)),
      (relativeFibreMark _ _ q (NeZero.ne q) _ _ ht ht r.numerator /
        relativeFibreMark _ _ q (NeZero.ne q) _ _ ht ht r.denominator) /
          markSpecialization _ _ ht r.gamma = ζ ^ (phase t).val)
    (hsepLabels : ∃ t u, h.IsRoot t ∧ h.IsRoot u ∧ v t + phase t ≠ v u + phase u) :
    ∃ masks, callMarkedReadout _ q (NeZero.ne q) ζ input solve = some masks ∧
      ∃ (j : Fin q) (a : (ZMod p)[X]),
        a.map (algebraMap (ZMod p) K) = markedDiagonalRepresentative _ (hm.map _)
          (ramificationLabelTest V masks j) ∧
        (∀ t, h.IsRoot t → a.eval t = if v t + phase t = j then 1 else 0) ∧
        ProperSplit h (normalize (EuclideanDomain.gcd h (1 - a)))
          (h /ₘ normalize (EuclideanDomain.gcd h (1 - a))) := by
  classical
  obtain ⟨masks, hmasks, hmask⟩ :=
    call_marked_ramification_labels _ q ζ hζ input solve r hsolve hr V
  obtain ⟨t, u, ht, hu, htu⟩ := hsepLabels
  let j := v t + phase t
  let test : ZMod p → Bool := fun x => decide (v x + phase x = j)
  have he (x : ZMod p) (hx : (h.map (algebraMap (ZMod p) K)).IsRoot (algebraMap (ZMod p) K x)) :
      ramificationPairProjection _ _ _ _ hx hx (ramificationLabelTest V masks j) =
        if test x then 1 else 0 := by
    simpa [test] using
      hmask _ _ hx hx (v x) (phase x) (hV x hx) (hphase x hx) j
  obtain ⟨a, ha, hav, hag⟩ := marked_mask_native_gcd p h hm hs hsep hn
    (ramificationLabelTest V masks j) test he
    ⟨t, ht, by simp [test, j]⟩ ⟨u, hu, by simp [test, j, htu.symm]⟩
  exact ⟨masks, hmasks, j, a, ha, fun x hx => by simpa [test] using hav x hx, hag⟩

end

end PrimeFieldFactorization
