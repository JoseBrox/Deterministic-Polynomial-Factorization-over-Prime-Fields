module

public import FactorizationAlgebra.BranchS2Caller

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
variable {K : Type*} [Field K] {q : ℕ} [NeZero q] {ζ γ γ' : K}

/-- Two legal norm roots differ by one fixed deck phase. The exponent in
the forward phase readout can be left unreduced; reduction modulo q does
not change its value. This does not equate the executable callers. -/
theorem normRootChoice_shift (hζ : IsPrimitiveRoot ζ q)
    (hγ : γ ≠ 0) (hγ' : γ' ≠ 0) (hroot : γ' ^ q = γ ^ q) :
    ∃ k : Fin q, γ' = γ * ζ ^ k.val ∧
      ∀ (x : K) (j : Fin q), x / γ' = ζ ^ j.val ↔ x / γ = ζ ^ (j.val + k.val) := by
  have E : (γ' / γ) ^ q = 1 := by rw [div_pow,hroot,div_self (pow_ne_zero _ hγ)]
  obtain ⟨k,hk,hpow⟩ := hζ.eq_pow_of_pow_eq_one E
  let k₀ : Fin q := ⟨k,hk⟩
  have eqγ : γ' = γ * ζ ^ k₀.val := by
    have H := (div_eq_iff hγ).mp hpow.symm
    exact H.trans (mul_comm _ _)
  refine ⟨k₀,eqγ,?_⟩
  intro x j
  have hk0 : ζ ^ k₀.val ≠ 0 := by
    intro h
    apply hγ'
    rw [eqγ,h,mul_zero]
  rw [eqγ, ← div_div, div_eq_iff hk0, pow_add]

/-- At every original mark, changing the same scalar norm root preserves
exactly the pairwise equalities of normalized residues. In particular it
cannot change whether the phases distinguish two marks. -/
theorem normRootChoice_distinguishes (hγ : γ ≠ 0) (hγ' : γ' ≠ 0)
    {M : Type*} (residue : M → K) (a b : M) :
    residue a / γ = residue b / γ ↔ residue a / γ' = residue b / γ' := by
  have cancel (t : K) (ht : t ≠ 0) :
      residue a / t = residue b / t ↔ residue a = residue b := by
    rw [div_eq_iff ht,div_mul_cancel₀ _ ht]
  rw [cancel γ hγ,cancel γ' hγ']

omit [NeZero q] in
/-- After adding the same authenticated valuation residue at each mark,
the equality partition of original labels is independent of which legal
common norm root was returned. This is weaker than equality of the
select-first mask or resulting factor. -/
theorem normRootChoice_label_partition (hζ : IsPrimitiveRoot ζ q)
    (hγ : γ ≠ 0) (hγ' : γ' ≠ 0) {M : Type*}
    (residue : M → K) (valuation phase phase' : M → Fin q)
    (h : ∀ t, residue t / γ = ζ ^ (phase t).val)
    (h' : ∀ t, residue t / γ' = ζ ^ (phase' t).val) (a b : M) :
    valuation a + phase a = valuation b + phase b ↔
      valuation a + phase' a = valuation b + phase' b := by
  have E (u v : Fin q) : ζ ^ (u+v).val = ζ^u.val * ζ^v.val := by
    change ζ ^ ((u.val+v.val) % q) = _
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one,pow_add]
  have inj (u v : Fin q) : u = v ↔ ζ^u.val = ζ^v.val :=
    ⟨fun h => by rw [h], fun h => Fin.ext (hζ.pow_inj u.isLt v.isLt h)⟩
  rw [inj (valuation a + phase a) _,inj (valuation a + phase' a) _,E,E,E,E,
    ← h a,← h b,← h' a,← h' b,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact normRootChoice_distinguishes hγ hγ'
    (fun t => ζ ^ (valuation t).val * residue t) a b


end FactorizationAlgebra.CyclicCoverMarks
