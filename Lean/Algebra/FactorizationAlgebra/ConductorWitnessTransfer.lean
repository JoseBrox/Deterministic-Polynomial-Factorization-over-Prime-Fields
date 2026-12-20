import FactorizationAlgebra.ConductorFixedScan

namespace PrimeFieldFactorization.ConductorWitnessTransfer

open ConductorScan ConductorFixedAssembly QuadraticConductorBatch
  QuadraticConductorSymbol QuadraticConductorUnit ConductorFixedScan

/-- The excluded integral support is expressed using the actual
quadratic norm of each fixed word, not a local Boolean oracle. -/
def normZ (T N : Nat) (a : IntPair) : Int :=
  a.1*a.1 + (T : Int)*(a.1*a.2) + (N : Int)*(a.2*a.2)

def OffSupports (T N : Nat) (xs : Fixed) (q : Nat) : Prop :=
  ∀ x ∈ xs, ¬ (q : Int) ∣ normZ T N x.1

theorem normWord_cast (q T N : Nat) (hq : 0 < q) (a : IntPair) :
    (normWord q T N (reducePair q a) : ZMod q) = (normZ T N a : ZMod q) := by
  simp only [normWord, normZ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    reducePair, reduceInt_cast q hq, Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- Every separately supported denominator remains invertible after local
assembly. Its inverse is not needed to execute the scan. -/
theorem assembly_unit_of_offSupports (q T N : Nat) [Fact q.Prime] (xs : Fixed)
    (hs : OffSupports T N xs q) :
    IsUnit (image q T N (assemble q T N xs).2) := by
  have hp := (Fact.out : Nat.Prime q).pos
  induction xs with
  | nil => simp [assemble, image_eq]
  | cons a xs ih =>
    have hword : IsUnit (image q T N (reducePair q a.1)) := by
      apply (unit_iff_norm_nonzero q T N _).mpr
      intro he
      apply hs a (by simp)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [← normWord_cast q T N hp a.1, he, Nat.cast_zero]
    have hfactor : IsUnit (image q T N (reducePair q (factorWords T a).2)) := by
      unfold factorWords
      split
      · exact hword
      · rw [conjugateWord_correct]
        exact hword.map (conj q T N)
    simp only [assemble, packed_correct q T N hp, powPair_correct q T N hp]
    exact (hfactor.pow _).mul (ih fun x hx => hs x (by simp [hx]))

private theorem mod_one_iff {q m : Nat} (hq : 0 < q) (hm : 1 < m) :
    q%m = 1 ↔ m ∣ q-1 := by
  constructor
  · intro h
    refine ⟨q/m, ?_⟩
    have he := Nat.div_add_mod q m
    omega
  · intro h
    have he : q-1+1 = q := by omega
    rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add]
    simp [Nat.mod_eq_of_lt hm]

inductive Phase where
  | calibration
  | affine

/-- Integer envelopes for A₀ = r log(2rD) and A₁ = r log(2rDp).
The absolute constant belongs to the analytic result, not the scan. -/
def cutoff (phase : Phase) (C r D p : Nat) : Nat :=
  let z := match phase with
    | .calibration => 2*r*D
    | .affine => 2*r*D*p
  C*(r*(z.log2+1))^2

private theorem mul_lt_pow_two {x y u v : Nat}
    (hx : x < 2^u) (hy : y < 2^v) : x*y < 2^(u+v) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_left x hy.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))

/-- Both distinct analytic windows fit the single setup bound O(r²L²).
Here L is the integer bit length of p, and cD is the uniform constant
in the separately supplied D ≤ cD L². No change to either witness test. -/
theorem cutoff_le_uniform (phase : Phase) (C r D p cD : Nat)
    (hrp : r ≤ p) (hD : D ≤ cD*(p.log2+1)^2) :
    cutoff phase C r D p ≤ C*(r*((cD.log2+7)*(p.log2+1)))^2 := by
  let L := p.log2+1
  have hp : p < 2^L := Nat.lt_log2_self
  have hr : r < 2^L := hrp.trans_lt hp
  have hL : L < 2^L := L.lt_two_pow_self
  have hc : cD < 2^(cD.log2+1) := Nat.lt_log2_self
  have hhD : D < 2^(cD.log2+1+(L+L)) :=
    hD.trans_lt (by simpa only [pow_two] using mul_lt_pow_two hc (mul_lt_pow_two hL hL))
  have hz : 2*r*D < 2^(2+L+(cD.log2+1+(L+L))) :=
    mul_lt_pow_two (mul_lt_pow_two (by decide : 2 < 2^2) hr) hhD
  have hzP := mul_lt_pow_two hz hp
  have ht : 2+L+(cD.log2+1+(L+L))+L ≤ (cD.log2+7)*L := by
    have hcL : cD.log2+3 ≤ (cD.log2+3)*L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (cD.log2+3) (show 1 ≤ L by
        dsimp [L]; omega)
    rw [show cD.log2+7 = (cD.log2+3)+4 by omega, Nat.add_mul]
    omega
  have hk (z e : Nat) (he : e ≤ (cD.log2+7)*L) (h : z < 2^e) :
      z.log2+1 ≤ (cD.log2+7)*L := by
    by_cases hz0 : z = 0
    · subst z
      simp only [Nat.log2_zero, zero_add]
      exact Nat.one_le_of_lt (Nat.mul_pos (by omega) (by dsimp [L]; omega))
    · exact (Nat.succ_le_of_lt ((Nat.log2_lt hz0).mpr h)).trans he
  have huu : (match phase with | .calibration => 2*r*D | .affine => 2*r*D*p).log2+1
      ≤ (cD.log2+7)*L := by
    cases phase
    · exact hk _ _ (by omega) hz
    · exact hk _ _ ht hzP
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ huu) _)

/-- In calibration p is not degree one, so congruence already excludes it.
For the affine class the ramified prime p is explicitly inadmissible. -/
def InputCondition (phase : Phase) (d : ConductorScan.Data) (q : Nat) : Prop :=
  match phase with
  | .calibration => d.p % d.r ≠ 1
  | .affine => q ≠ d.p

/-- The order hypothesis used by the paper's calibration implies that
the input prime fails the rational degree-one congruence automatically. -/
theorem calibrationInput_of_order (d : ConductorScan.Data) (q : Nat)
    (hord : 1 < orderOf (d.p : ZMod d.r)) :
    InputCondition .calibration d q := by
  intro h
  have he : (d.p : ZMod d.r) = 1 := by
    rw [← ZMod.natCast_mod d.p d.r, h, Nat.cast_one]
  rw [he, orderOf_one] at hord
  omega

/-- The mathematical residue symbol has the actual oriented scalar ratio
for the original integral words. It is not the executable comparison. -/
def RatioNontrivial (q r T N : Nat) [Fact q.Prime] (xs : Fixed)
    (s : ConductorSplitSite.Site q T N) : Prop :=
  (evalFixed q T s.left xs / evalFixed q T s.right xs)^((q-1)/r) ≠ 1

/-- This packet's remaining existential content is the analytic input.
Its split site is at the prepared quadratic order and its support
exclusions concern the original integer coefficients. -/
def CMWitness (phase : Phase) (C : Nat) (d : ConductorScan.Data)
    (T N : Nat) (xs : Fixed) (q : Nat) : Prop :=
  ∃ hP : q.Prime, let _ : Fact q.Prime := ⟨hP⟩
    q ≤ cutoff phase C d.r d.D d.p ∧
    d.r ∣ q-1 ∧ ¬ d.r*d.r ∣ q-1 ∧
    q ∉ d.avoid ∧ InputCondition phase d q ∧ OffSupports T N xs q ∧
    ∃ s : ConductorSplitSite.Site q T N, RatioNontrivial q d.r T N xs s

theorem candidate_of_cmWitness (phase : Phase) (C : Nat) (d : ConductorScan.Data)
    (T N : Nat) (xs : Fixed) (hr : 2 ≤ d.r) (hTN : T^2+d.D = 4*N) (q : Nat)
    (hw : CMWitness phase C d T N xs q) :
    2 ≤ q ∧ q ≤ cutoff phase C d.r d.D d.p ∧ Eligible d T N xs q := by
  obtain ⟨hp, hb, hv, hv2, ha, hin, hs, s, hsymbol⟩ := hw
  let _ : Fact q.Prime := ⟨hp⟩
  have hqr : q%d.r = 1 := (mod_one_iff hp.pos (by omega)).mpr hv
  have hnR : q ≠ d.r := by
    intro he
    rw [he, Nat.mod_self] at hqr
    omega
  have hq : 2 < q := by
    have he := hp.two_le
    by_contra! h
    have eq : q = 2 := by omega
    have ht : 2 < d.r := by omega
    rw [eq, Nat.mod_eq_of_lt ht] at hqr
    omega
  have hr2 : 1 < d.r*d.r :=
    lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hr hr)
  have hnR2 : q%(d.r*d.r) ≠ 1 := fun hh => hv2 ((mod_one_iff hp.pos hr2).mp hh)
  have hnp : q ≠ d.p := by
    cases phase with
    | calibration => exact fun hh => hin (hh ▸ hqr)
    | affine => exact hin
  have hD : d.D % q ≠ 0 := by
    have hd := ((discriminant_iff_site d.D q T N hq hTN).mpr ⟨s⟩).1
    intro hh
    apply hd
    rw [← ZMod.natCast_mod d.D q, hh, Nat.cast_zero, neg_zero]
  have hu := assembly_unit_of_offSupports q T N xs hs
  have hright : evalFixed q T s.right xs ≠ 0 := by
    have he :
        s.atLeft (image q T N (assemble q T N xs).2) = evalFixed q T s.right xs := by
      rw [assemble_conjugate q T N xs, s.conjugate_coordinate]
      exact assemble_eval q T N _ _ xs
    simpa only [he, isUnit_iff_ne_zero] using hu.map s.atLeft
  have hd : (evalFixed q T s.right xs)^((q-1)/d.r) ≠ 0 := pow_ne_zero _ hright
  have hs' :
      (evalFixed q T s.left xs)^((q-1)/d.r) ≠
        (evalFixed q T s.right xs)^((q-1)/d.r) := by
    intro he
    apply hsymbol
    rw [div_pow, he, div_self hd]
  exact ⟨hp.two_le, hb, ⟨hp.two_le, hnR, hnp, hD, ha, hqr, hnR2⟩, hp, s, hu, hs'⟩

/-- From the precise CM candidate-existence statement, the actual first
scan succeeds within the same integer window. No separate correctness
assumption for the arithmetic, split, symbol, or support guards. -/
theorem first_scan_of_cmWitness (phase : Phase) (C : Nat) (d : ConductorScan.Data)
    (T N : Nat) (xs : Fixed) (hr : 2 ≤ d.r) (hTN : T^2+d.D = 4*N)
    (h : ∃ q, CMWitness phase C d T N xs q) :
    let B := cutoff phase C d.r d.D d.p
    ∃ q, search d T N xs B = (some q,q-1) ∧ Eligible d T N xs q ∧
      2 ≤ q ∧ q ≤ B ∧ ∀ j, 2 ≤ j → j < q → ¬ Eligible d T N xs j := by
  let B := cutoff phase C d.r d.D d.p
  obtain ⟨q, hq⟩ := h
  have hw := candidate_of_cmWitness phase C d T N xs hr hTN q hq
  obtain ⟨ell, he, _, _⟩ := search_of_bounded_witness d T N xs hr hTN B ⟨q, hw⟩
  have hc := (search_counts d T N xs B).2 ell he
  have hf := (search_first_iff d T N xs hr hTN B ell).1 he
  exact ⟨ell, Prod.ext he hc, hf.1, hf.2.1.1, hf.2.1.2, hf.2.2⟩

end PrimeFieldFactorization.ConductorWitnessTransfer
