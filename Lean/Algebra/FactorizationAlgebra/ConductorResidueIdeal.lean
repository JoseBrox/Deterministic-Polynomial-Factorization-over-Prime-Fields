import FactorizationAlgebra.ConductorWitnessTransfer

namespace PrimeFieldFactorization.ConductorResidueIdeal

open Polynomial QuadraticConductorBatch QuadraticConductorSymbol ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer

variable {q T N : Nat}

abbrev O (T N : Nat) := IntOrder T N

noncomputable def omegaWord (T N : Nat) : O T N :=
  AdjoinRoot.root (intPoly T N)

/-- The map from the integral order really is the existing reduction
modulo q followed by the chosen quadratic residue evaluation. -/
noncomputable def reduceAt (s : Site q T N) : O T N →+* ZMod q :=
  s.atLeft.comp (specialize q T N)

@[simp] theorem reduceAt_omegaWord (s : Site q T N) :
    reduceAt s (omegaWord T N) = s.left := by
  simp only [reduceAt, omegaWord, RingHom.comp_apply, specialize, Site.atLeft, Site.atRoot,
    AdjoinRoot.lift_root]

noncomputable def residueIdeal (s : Site q T N) : Ideal (O T N) :=
  Ideal.span {(q : O T N), omegaWord T N - (s.left.val : O T N)}

abbrev Residue (s : Site q T N) := O T N ⧸ residueIdeal s

theorem residueIdeal_le_ker [Fact q.Prime] (s : Site q T N) :
    residueIdeal s ≤ RingHom.ker (reduceAt s) := by
  have _ : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with he | he
  · subst x
    simp [RingHom.mem_ker]
  · have he' := Set.mem_singleton_iff.mp he
    subst x
    simp [RingHom.mem_ker]

/-- The descended map starts from a quotient by two explicit ideal
generators, not from a quotient by a renamed evaluation kernel. -/
noncomputable def toScalar [Fact q.Prime] (s : Site q T N) : Residue s →+* ZMod q :=
  Ideal.Quotient.lift (residueIdeal s) (reduceAt s)
    (fun _ hx => RingHom.mem_ker.mp (residueIdeal_le_ker s hx))

@[simp] theorem toScalar_mk [Fact q.Prime] (s : Site q T N) (x : O T N) :
    toScalar s (Ideal.Quotient.mk (residueIdeal s) x) = reduceAt s x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem residue_eq_omega [Fact q.Prime] (s : Site q T N) :
    Ideal.Quotient.mk (residueIdeal s) (omegaWord T N) = (s.left.val : Residue s) := by
  have hm : omegaWord T N - (s.left.val : O T N) ∈ residueIdeal s :=
    Ideal.subset_span (by simp)
  have he := (Ideal.Quotient.eq_zero_iff_mem).mpr hm
  simpa only [map_sub, map_natCast, sub_eq_zero] using he

private theorem residue_q_zero (s : Site q T N) : (q : Residue s) = 0 := by
  have hm : (q : O T N) ∈ residueIdeal s := Ideal.subset_span (by simp)
  simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem).mpr hm

private noncomputable def fromScalar [Fact q.Prime] (s : Site q T N) : ZMod q →+* Residue s := by
  let _ : Nontrivial (Residue s) := (toScalar s).domain_nontrivial
  let _ : CharP (Residue s) q :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime q)).mpr (residue_q_zero s)
  exact ZMod.castHom (dvd_refl q) (Residue s)

private theorem from_to [Fact q.Prime] (s : Site q T N) :
    (fromScalar s).comp (toScalar s) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply AdjoinRoot.ringHom_ext
  · exact Subsingleton.elim _ _
  · change fromScalar s (toScalar s (Ideal.Quotient.mk (residueIdeal s) (omegaWord T N))) =
      Ideal.Quotient.mk (residueIdeal s) (omegaWord T N)
    rw [toScalar_mk, reduceAt_omegaWord, residue_eq_omega s]
    have _ : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
    rw [← map_natCast (fromScalar s) s.left.val, ZMod.natCast_zmod_val]

/-- Residue field of the chosen split prime. The inverse is the natural
map lifting an F_q representative to the explicit order quotient. -/
noncomputable def residueEquiv [Fact q.Prime] (s : Site q T N) : Residue s ≃+* ZMod q :=
  { toScalar s with
    invFun := fromScalar s
    left_inv := DFunLike.congr_fun (from_to s)
    right_inv := DFunLike.congr_fun (RingHom.ext_zmod ((toScalar s).comp (fromScalar s)) (RingHom.id _)) }

theorem residueIdeal_eq_kernel [Fact q.Prime] (s : Site q T N) :
    residueIdeal s = RingHom.ker (reduceAt s) := by
  apply le_antisymm (residueIdeal_le_ker s)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (residueEquiv s).injective
  change toScalar s (Ideal.Quotient.mk (residueIdeal s) x) = toScalar s 0
  rw [toScalar_mk, map_zero]
  exact RingHom.mem_ker.mp hx

theorem residueIdeal_maximal [Fact q.Prime] (s : Site q T N) : (residueIdeal s).IsMaximal := by
  rw [residueIdeal_eq_kernel]
  apply RingHom.ker_isMaximal_of_surjective
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(a : O T N), map_intCast _ _⟩

/-- The other point of the same split quadratic fibre. -/
def opposite (s : Site q T N) : Site q T N :=
  ⟨s.right,s.left,s.distinct.symm,(add_comm _ _).trans s.trace_eq,
    (mul_comm _ _).trans s.norm_eq⟩

theorem residueIdeals_distinct [Fact q.Prime] (s : Site q T N) :
    residueIdeal s ≠ residueIdeal (opposite s) := by
  intro he
  have hm : omegaWord T N - (s.left.val : O T N) ∈ residueIdeal s :=
    Ideal.subset_span (by simp)
  have hc := RingHom.mem_ker.mp (residueIdeal_le_ker (opposite s) (he ▸ hm))
  have _ : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have h : s.right - s.left = 0 := by simpa [opposite] using hc
  exact s.distinct (sub_eq_zero.mp h).symm

private theorem omegaWord_relation (T N : Nat) :
    omegaWord T N ^ 2 + (-(T : O T N) * omegaWord T N + N) = 0 := by
  have h := AdjoinRoot.mk_self (f := intPoly T N)
  change AdjoinRoot.mk (intPoly T N) (X^2 + (C (-(T : ℤ))*X + C (N : ℤ))) = 0 at h
  simp only [map_add, map_mul, map_pow, map_neg, map_natCast, AdjoinRoot.mk_X] at h
  exact h

/-- An externally obtained degree-one reduction into F_q is not a new
kind of site: the image of the integral generator chooses one of the
two roots, and the ring map is determined by that single value. -/
theorem reduction_cases [Fact q.Prime] (s : Site q T N) (f : O T N →+* ZMod q) :
    f = reduceAt s ∨ f = reduceAt (opposite s) := by
  let z := f (omegaWord T N)
  have hz : z^2 + (-(T : ZMod q)*z + N) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_neg, map_natCast, map_zero, z] using
      congrArg f (omegaWord_relation T N)
  have he : (z-s.left)*(z-s.right) = 0 := calc
    (z-s.left)*(z-s.right) = z^2 + (-(T : ZMod q)*z + N) := by
      rw [← s.trace_eq, ← s.norm_eq]
      ring
    _ = 0 := hz
  have hh (t : Site q T N) (ht : z = t.left) : f = reduceAt t := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · change z = reduceAt t (omegaWord T N)
      exact ht.trans (reduceAt_omegaWord t).symm
  rcases mul_eq_zero.mp he with hb | hb
  · exact Or.inl (hh s (sub_eq_zero.mp hb))
  · exact Or.inr (hh (opposite s) (sub_eq_zero.mp hb))

/-- Classification of actual ideals with degree-one residue field in
this split fibre, including an independently supplied residue map. -/
theorem residueIdeal_cases [Fact q.Prime] (s : Site q T N) (P : Ideal (O T N))
    (e : (O T N ⧸ P) ≃+* ZMod q) :
    P = residueIdeal s ∨ P = residueIdeal (opposite s) := by
  let f := e.toRingHom.comp (Ideal.Quotient.mk P)
  have hP : P = RingHom.ker f := by
    ext x
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    change _ = 0 ↔ e (Ideal.Quotient.mk P x) = 0
    rw [← map_zero e, e.injective.eq_iff]
  rcases reduction_cases s f with h | h
  · exact Or.inl (hP.trans (h ▸ (residueIdeal_eq_kernel s).symm))
  · exact Or.inr (hP.trans (h ▸ (residueIdeal_eq_kernel (opposite s)).symm))

noncomputable instance residueField [Fact q.Prime] (s : Site q T N) : Field (Residue s) :=
  let _ : (residueIdeal s).IsMaximal := residueIdeal_maximal s
  Ideal.Quotient.field _

theorem reduceAt_intImage (s : Site q T N) (a : IntPair) :
    reduceAt s (intImage T N a) = (a.1 : ZMod q) + a.2*s.left := by
  simp only [intImage, map_add, map_mul, map_intCast]
  rw [← omegaWord, reduceAt_omegaWord]

/-- The actual products of classes in the residue field of the chosen
maximal ideal. Every term is an original integral word, then raised
to the fixed exponent; no scalar model is used in this definition. -/
noncomputable def residueProduct [Fact q.Prime] (s : Site q T N)
    (side : IntPair × IntPair → IntPair) : Fixed → Residue s
  | [] => 1
  | a :: xs =>
    (Ideal.Quotient.mk (residueIdeal s) (intImage T N (side (factorWords T a))))^a.2.natAbs *
      residueProduct s side xs

theorem toScalar_residueNumerator [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    toScalar s (residueProduct s Prod.fst xs) = evalFixed q T s.left xs := by
  induction xs with
  | nil => simp [residueProduct, evalFixed]
  | cons a xs ih =>
    simp only [residueProduct, map_mul, map_pow, toScalar_mk, reduceAt_intImage, ih, evalFixed]

private theorem atLeft_factorDenominator (s : Site q T N) (a : IntPair × Int) :
    reduceAt s (intImage T N (factorWords T a).2) =
      ((factorWords T a).1.1 : ZMod q) + (factorWords T a).1.2*s.right := by
  rw [reduceAt_intImage]
  unfold factorWords
  split
  · simp only [conjugateWord, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
    rw [← s.trace_eq]
    ring
  · simp only [conjugateWord, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
    rw [← s.trace_eq]
    ring

theorem toScalar_residueDenominator [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    toScalar s (residueProduct s Prod.snd xs) = evalFixed q T s.right xs := by
  induction xs with
  | nil => simp [residueProduct, evalFixed]
  | cons a xs ih =>
    simp only [residueProduct, map_mul, map_pow, toScalar_mk, atLeft_factorDenominator, ih, evalFixed]

noncomputable def residueRatio [Fact q.Prime] (s : Site q T N) (xs : Fixed) : Residue s :=
  residueProduct s Prod.fst xs / residueProduct s Prod.snd xs

theorem residueRatio_maps [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    toScalar s (residueRatio s xs) = evalFixed q T s.left xs / evalFixed q T s.right xs := by
  rw [residueRatio, map_div₀, toScalar_residueNumerator, toScalar_residueDenominator]

/-- The excluded integral supports make both residues nonzero in the
authentic ideal quotient, so the ratio represents a multiplicative
class; the proof does not silently use division by zero. -/
theorem residueProducts_ne_zero [Fact q.Prime] (s : Site q T N) (xs : Fixed)
    (hs : OffSupports T N xs q) :
    residueProduct s Prod.fst xs ≠ 0 ∧ residueProduct s Prod.snd xs ≠ 0 := by
  have hu := assembly_unit_of_offSupports q T N xs hs
  have hn (t : Site q T N) : evalFixed q T t.right xs ≠ 0 := by
    have he :
        t.atLeft (image q T N (assemble q T N xs).2) = evalFixed q T t.right xs := by
      rw [assemble_conjugate q T N xs, t.conjugate_coordinate]
      exact assemble_eval q T N _ _ xs
    simpa only [he, isUnit_iff_ne_zero] using hu.map t.atLeft
  constructor
  · intro h
    apply hn (opposite s)
    change evalFixed q T s.left xs = 0
    rw [← toScalar_residueNumerator, h, map_zero]
  · intro h
    apply hn s
    rw [← toScalar_residueDenominator, h, map_zero]

/-- The ordinary residue-field power symbol, evaluated in the authentic
ideal quotient, agrees with the literal ratio predicate at the scan boundary. -/
theorem residueSymbol_iff [Fact q.Prime] (s : Site q T N) (r : Nat) (xs : Fixed) :
    residueRatio s xs ^ ((q-1)/r) ≠ 1 ↔ RatioNontrivial q r T N xs s := by
  unfold RatioNontrivial
  change ¬ _ = _ ↔ ¬ _ = _
  apply not_congr
  rw [← residueRatio_maps s xs, ← map_pow, ← map_one (toScalar s)]
  exact (residueEquiv s).injective.eq_iff.symm

/-- The exact analytic endpoint can use the genuine power in the split
prime's residue field, and all checks subsequently use the original
scalar comparison without an orientation transfer premise. -/
theorem cmWitness_of_residueSymbol (phase : Phase) (C : Nat) (d : ConductorScan.Data)
    (T N : Nat) (xs : Fixed) (q : Nat) (hp : q.Prime)
    (hb : q ≤ cutoff phase C d.r d.D d.p)
    (hv : d.r ∣ q-1) (hv2 : ¬ d.r*d.r ∣ q-1) (ha : q ∉ d.avoid)
    (hin : InputCondition phase d q) (hs : OffSupports T N xs q)
    (s : Site q T N)
    (hn : let _ : Fact q.Prime := ⟨hp⟩; residueRatio s xs ^ ((q-1)/d.r) ≠ 1) :
    CMWitness phase C d T N xs q := by
  let _ : Fact q.Prime := ⟨hp⟩
  exact ⟨hp, hb, hv, hv2, ha, hin, hs, s, (residueSymbol_iff s d.r xs).mp hn⟩

end PrimeFieldFactorization.ConductorResidueIdeal
