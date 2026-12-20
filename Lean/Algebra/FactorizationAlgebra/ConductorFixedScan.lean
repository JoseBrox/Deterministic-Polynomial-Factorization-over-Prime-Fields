import FactorizationAlgebra.ConductorFixedAssembly
import FactorizationAlgebra.RationalNonsquare
import PrimeFieldFactorization.ConductorScan


namespace PrimeFieldFactorization.ConductorFixedScan

open Polynomial ConductorScan ConductorFixedAssembly QuadraticConductorSymbol QuadraticConductorUnit

/-- Executable reference primality. This is not a claim about the bit cost
of the manuscript's sieve or a primality oracle. -/
def primeFlag (q : Nat) : Bool := decide q.Prime

/-- Euler's test of the nonzero discriminant, with no root extraction. -/
def splitFlag (D q : Nat) : Bool :=
  if 2 < q ∧ negN q D ≠ 0 then !RationalNonsquare.test q (negN q D) else false

theorem splitFlag_iff_discriminant (D q : Nat) [Fact q.Prime] (hq : 2 < q) :
    splitFlag D q = true ↔ -(D : ZMod q) ≠ 0 ∧ IsSquare (-(D : ZMod q)) := by
  have hp := (Fact.out : Nat.Prime q).pos
  have hz : negN q D = 0 ↔ -(D : ZMod q) = 0 := by
    rw [← negN_cast q D hp]
    have hl : negN q D < q := Nat.mod_lt _ hp
    simpa [Nat.mod_eq_of_lt hl] using (ZMod.natCast_eq_natCast_iff' (negN q D) 0 q).symm
  have ht := RationalNonsquare.test_correct q (negN q D)
  rw [RationalNonsquare.eligible, negN_cast q D hp] at ht
  by_cases hn : negN q D = 0
  · simp [splitFlag, hn, hz.mp hn]
  · have hh : -(D : ZMod q) ≠ 0 := fun h => hn (hz.mpr h)
    simp only [hq, true_and] at ht
    have hN := ht.trans (and_iff_right hh)
    simp only [splitFlag, hq, hn, not_false_eq_true, and_self, ite_true, hh, true_and,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hN, not_not]

theorem discriminant_iff_site (D q T N : Nat) [Fact q.Prime] (hq : 2 < q)
    (hTN : T^2 + D = 4*N) :
    (-(D : ZMod q) ≠ 0 ∧ IsSquare (-(D : ZMod q))) ↔
      Nonempty (ConductorSplitSite.Site q T N) := by
  let F := ZMod q
  have hh : (T : F)^2 + (D : F) = 4 * (N : F) := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : F)) hTN
  have hd : (T : F)^2 - 4 * (N : F) = -(D : F) := by linear_combination hh
  constructor
  · rintro ⟨hn, a, ha⟩
    have h2 : (2 : F) ≠ 0 := by
      intro he
      have hc : ((2 : Nat) : ZMod q) = ((0 : Nat) : ZMod q) := by exact_mod_cast he
      have hm := (ZMod.natCast_eq_natCast_iff' 2 0 q).mp hc
      simp [Nat.mod_eq_of_lt hq] at hm
    let u : F := ((T : F)+a)/2
    have hu : 2*u - T = a := by
      dsimp [u]
      field_simp [h2]
      ring
    have hu0 : 2*u ≠ (T : F) := by
      intro hz
      have hA : a = 0 := by rw [← hu, hz, sub_self]
      exact hn (by simp [ha, hA])
    have hpol : u^2 + (-(T : F)*u + N) = 0 := by
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2*2 by norm_num]
        exact mul_ne_zero h2 h2
      refine (mul_eq_zero.mp ?_).resolve_left h4
      calc
        4*(u^2 + (-(T : F)*u + N)) =
            (2*u-T)^2 - ((T : F)^2-4*N) := by ring
        _ = 0 := by rw [hu, hd, ha, pow_two, sub_self]
    have hroot : (poly q T N).IsRoot u := by
      simpa only [IsRoot, poly, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hpol
    exact ⟨ConductorSplitSite.Site.ofSimpleRoot u hroot hu0⟩
  · rintro ⟨s⟩
    have hd' : -(D : F) = (s.left-s.right)^2 := calc
      -(D : F) = (T : F)^2-4*N := hd.symm
      _ = (s.left-s.right)^2 := by rw [← s.trace_eq, ← s.norm_eq]; ring
    rw [hd']
    exact ⟨pow_ne_zero _ (sub_ne_zero.mpr s.distinct), ⟨s.left-s.right, pow_two _⟩⟩

theorem gate_odd (d : ConductorScan.Data) (hr : 2 ≤ d.r) (q : Nat)
    (hg : arithmeticGate d q) : 2 < q := by
  rcases hg with ⟨hl, hne, _, _, _, hm, _⟩
  by_contra! h
  have he : q = 2 := by omega
  have hr' : 2 < d.r := by omega
  rw [he, Nat.mod_eq_of_lt hr'] at hm
  omega

/-- The arithmetic symbol is the existing fixed integer-word assembly.
ConductorScan and guardedProbe use the identical power (q−1)/r. -/
def symbolFlag (r T N : Nat) (xs : Fixed) (q _exponent : Nat) : Bool :=
  let v := assemble q T N xs
  (guardedProbe q r T N v.1 v.2).1

def test (d : ConductorScan.Data) (T N : Nat) (xs : Fixed) (q : Nat) : Bool :=
  ConductorScan.test d primeFlag (splitFlag d.D) (symbolFlag d.r T N xs) q

/-- An eligible prime has the actual split site and the actual tested
fixed-coordinate value, not just an oracle's abstract success flag. -/
def Eligible (d : ConductorScan.Data) (T N : Nat) (xs : Fixed) (q : Nat) : Prop :=
  arithmeticGate d q ∧ q.Prime ∧ ∃ s : ConductorSplitSite.Site q T N,
    IsUnit (image q T N (assemble q T N xs).2) ∧
      (evalFixed q T s.left xs)^((q-1)/d.r) ≠
        (evalFixed q T s.right xs)^((q-1)/d.r)

theorem test_correct (d : ConductorScan.Data) (T N : Nat) (xs : Fixed)
    (hr : 2 ≤ d.r) (hTN : T^2+d.D = 4*N) (q : Nat) :
    test d T N xs q = true ↔ Eligible d T N xs q := by
  by_cases hg : arithmeticGate d q
  · by_cases hp : q.Prime
    · have hq := gate_odd d hr q hg
      let _ : Fact q.Prime := ⟨hp⟩
      have hs := (splitFlag_iff_discriminant d.D q hq).trans
        (discriminant_iff_site d.D q T N hq hTN)
      have hdvd := (arithmeticGate_valuationOne d q hr hg).1
      have he := Nat.mod_eq_zero_of_dvd hdvd
      simp only [test, ConductorScan.test, hg, ite_true, primeFlag, hp, decide_true,
        Eligible, true_and]
      constructor
      · intro hh
        by_cases h : splitFlag d.D q = true
        · obtain ⟨s⟩ := hs.mp h
          have ht : symbolFlag d.r T N xs q ((q-1)/d.r) = true := by simpa [h] using hh
          have hv := (probe_iff_fixed q d.r T N s xs).mp ht
          exact ⟨s,hv.1.2.2.2,hv.2⟩
        · simp [h] at hh
      · rintro ⟨s,hu,hn⟩
        have h := hs.mpr ⟨s⟩
        have ht : symbolFlag d.r T N xs q ((q-1)/d.r) = true :=
          (probe_iff_fixed q d.r T N s xs).mpr ⟨⟨by omega,by omega,he,hu⟩,hn⟩
        simp [h, ht]
    · simp [test, ConductorScan.test, hg, primeFlag, hp, Eligible]
  · simp [test, ConductorScan.test, hg, Eligible]

/-- Inclusive increasing scan of [2,bound] with an exact number of tests.
The bound is supplied; this definition uses no analytic witness oracle. -/
def search (d : ConductorScan.Data) (T N : Nat) (xs : Fixed) (bound : Nat) :
    Option Nat × Nat :=
  WitnessScan.scan (test d T N xs) (candidates bound)

theorem search_first_iff (d : ConductorScan.Data) (T N : Nat) (xs : Fixed)
    (hr : 2 ≤ d.r) (hTN : T^2+d.D = 4*N) (bound q : Nat) :
    (search d T N xs bound).1 = some q ↔
      Eligible d T N xs q ∧ (2 ≤ q ∧ q ≤ bound) ∧
        ∀ j, 2 ≤ j → j < q → ¬ Eligible d T N xs j := by
  simp only [search, WitnessScan.scan_first]
  have h := @List.find?_range'_eq_some 2 (bound-1) q (test d T N xs)
  change (candidates bound).find? (test d T N xs) = some q ↔
    _ ∧ (2 ≤ q ∧ q ≤ bound) ∧ _
  change (candidates bound).find? (test d T N xs) = some q ↔
    test d T N xs q = true ∧ q ∈ candidates bound ∧
      ∀ j, 2 ≤ j → j < q → (!test d T N xs j) = true at h
  simpa only [mem_candidates, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    test_correct d T N xs hr hTN] using h

/-- Exact successful count, and worst-case count including empty intervals. -/
theorem search_counts (d : ConductorScan.Data) (T N : Nat) (xs : Fixed) (bound : Nat) :
    (search d T N xs bound).2 ≤ bound-1 ∧
      ∀ q, (search d T N xs bound).1 = some q → (search d T N xs bound).2 = q-1 :=
  ⟨call_bound _ _, fun q h => hit_count _ _ q h⟩

/-- If the analytic argument provides a genuine prime in the supplied
inclusive interval, the executable search terminates successfully there.
This does not assert that GRH or CM ERH has been formalized. -/
theorem search_of_bounded_witness (d : ConductorScan.Data) (T N : Nat) (xs : Fixed)
    (hr : 2 ≤ d.r) (hTN : T^2+d.D = 4*N) (bound : Nat)
    (hw : ∃ q, 2 ≤ q ∧ q ≤ bound ∧ Eligible d T N xs q) :
    ∃ q, (search d T N xs bound).1 = some q ∧
      Eligible d T N xs q ∧ (2 ≤ q ∧ q ≤ bound) := by
  cases h : (search d T N xs bound).1 with
  | none =>
    obtain ⟨q,hlo,hhi,he⟩ := hw
    have ht := WitnessScan.scan_none _ _ h q (mem_candidates bound q |>.mpr ⟨hlo,hhi⟩)
    exact (Bool.noConfusion (ht.symm.trans ((test_correct d T N xs hr hTN q).mpr he)))
  | some q =>
    have he := (search_first_iff d T N xs hr hTN bound q).mp h
    exact ⟨q,rfl,he.1,he.2.1⟩

-- x²−x+2 has discriminant −7. The actual probe first detects at
-- 43; forbidding that previously selected conductor moves the hit to 79.
example : search ⟨3,101,7,[]⟩ 1 2 [((0,1),1)] 42 = (none,41) := by decide
example : search ⟨3,101,7,[]⟩ 1 2 [((0,1),1)] 43 = (some 43,42) := by decide
example : search ⟨3,101,7,[43]⟩ 1 2 [((0,1),1)] 79 = (some 79,78) := by decide
example : search ⟨3,101,7,[]⟩ 1 2 [((0,1),1)] 1 = (none,0) := by decide

end PrimeFieldFactorization.ConductorFixedScan
