import FactorizationAlgebra.PublicSerialPrimeLookup
import FactorizationAlgebra.SharedCMWitnessSmallEuler
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace PrimeFieldFactorization.RationalNonsquare

private theorem eq_of_small_residue_zero {p a : Nat} [Fact p.Prime] [Fact a.Prime]
    (z : p % a = 0) : p = a := by
  by_contra h
  have E := ZMod.natCast_mod p a
  rw [z, Nat.cast_zero] at E
  exact ZMod.prime_ne_zero a p (Ne.symm (show p ≠ a from h)) E.symm

/-- Interpret the observed nonzero negative-base Euler bit for any odd
prime candidate. The single unchanged-sign case is p = 1, a = 3 mod 4.
This is only the meaning of the recorded bit, not another probe. -/
theorem corrected_negative_euler (p a : Nat) [Fact p.Prime] [Fact a.Prime]
    (hp : 2 < p) (ha : 2 < a) (nz : p % a ≠ 0) :
    let ok := decide ((a-p%a)^((a-1)/2)%a=1)
    (if p%4=1 ∧ a%4=3 then ok else !ok) = true ↔ eligible p a := by
  intro ok
  let rho := p % a
  let s := legendreSym a (-(rho : Int))
  have pTwo : p ≠ 2 := by omega
  have aTwo : a ≠ 2 := by omega
  have pOdd : p%2=1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).2 pTwo
  have aOdd : a%2=1 := ((Fact.out : a.Prime).mod_two_eq_one_iff_ne_two).2 aTwo
  have p13 : p%4=1 ∨ p%4=3 := by omega
  have a13 : a%4=1 ∨ a%4=3 := by omega
  have same : p ≠ a := by
    intro e
    exact nz (by simp [e])
  have apnz : (a : ZMod p) ≠ 0 := ZMod.prime_ne_zero p a same
  have rhoNe : (rho : ZMod a) ≠ 0 := by
    simpa only [rho, ZMod.natCast_mod] using ZMod.prime_ne_zero a p same.symm
  have negInt : ((-(rho : Int) : Int) : ZMod a) ≠ 0 := by
    simpa only [Int.cast_neg, Int.cast_natCast] using neg_ne_zero.mpr rhoNe
  have rhoLt : rho < a := Nat.mod_lt _ (by omega)
  have sub : ((a-rho : Nat) : ZMod a) = ((-(rho : Int) : Int) : ZMod a) := by
    rw [Nat.cast_sub (Nat.le_of_lt rhoLt), ZMod.natCast_self, zero_sub, Int.cast_neg,
      Int.cast_natCast]
  have C := legendreSym.eq_pow a (-(rho : Int))
  rw [← sub, show a/2=(a-1)/2 by omega, ← Nat.cast_pow] at C
  have powOne : ((a-rho)^((a-1)/2)%a=1) ↔ (s : ZMod a)=1 := by
    rw [show s = legendreSym a (-(rho : Int)) from rfl, C]
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt (by omega : 1<a)] using
      (ZMod.natCast_eq_natCast_iff' ((a-rho)^((a-1)/2)) 1 a).symm
  have signs : s = 1 ∨ s = -1 := legendreSym.eq_one_or_neg_one a negInt
  have castOne : (s : ZMod a)=1 ↔ s=1 := by
    let _ : Fact (2<a) := ⟨ha⟩
    rcases signs with H | H
    · simp [H]
    · simpa only [H, Int.cast_neg, Int.cast_one, ZMod.neg_one_ne_one] using
        (show False ↔ (-1 : Int)=1 from by decide)
  have observed : ok = decide (s=1) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [ok, rho, decide_eq_true_eq] using powOne.trans castOne
  have reduce : legendreSym a (rho : Int) = legendreSym a (p : Int) := by
    simp only [rho, legendreSym, Int.cast_natCast, ZMod.natCast_mod]
  have negS : s = if a%4=3 then -legendreSym a (p : Int) else legendreSym a (p : Int) := by
    dsimp only [s]
    rw [legendreSym.at_neg (p:=a) aTwo, reduce]
    rcases a13 with A | A
    · simp [A, ZMod.χ₄_nat_one_mod_four A]
    · simp [A, ZMod.χ₄_nat_three_mod_four A]
  have sign : legendreSym p (a : Int) = if p%4=1 ∧ a%4=3 then -s else s := by
    rcases p13 with P | P <;> rcases a13 with A | A
    · simp [P, A, negS, legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=a) P aTwo]
    · simp [P, A, negS, legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=a) P aTwo]
    · simp [P, A, negS, legendreSym.quadratic_reciprocity_one_mod_four (p:=a) (q:=p) A pTwo]
    · simp [P, A, negS, legendreSym.quadratic_reciprocity_three_mod_four (p:=a) (q:=p) A P]
  have target : eligible p a ↔ legendreSym p (a : Int) = -1 := by
    constructor
    · rintro ⟨_, _, h⟩
      exact (legendreSym.eq_neg_one_iff' p (a:=a)).2 h
    · intro h
      exact ⟨hp, apnz, (legendreSym.eq_neg_one_iff' p (a:=a)).1 h⟩
  rw [target, sign, observed]
  by_cases flip : p%4=1 ∧ a%4=3 <;> rcases signs with H | H <;> norm_num [flip,H]

/-- At the actual first odd trial we specialize the generic sign rule
only at a=3. Zero is the diagonal and cannot supply a nonsquare. -/
theorem first_odd_meaning :
    PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup.CorrectedSmallRefusal.SuccessorMarkLoan.BinaryOddMeaning := by
  intro p prime hp
  let _ : Fact p.Prime := ⟨prime⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · intro z
    have E := eq_of_small_residue_zero (p:=p) (a:=3) z
    subst p
    refine ⟨rfl, ?_⟩
    rintro ⟨_, nonzero, _⟩
    exact nonzero (ZMod.natCast_self 3)
  · intro bit nz read
    rw [read]
    have H := corrected_negative_euler p 3 hp (by decide) nz
    have odd : p%2=1 := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
    by_cases P : p%4=3
    · have Q : p%4≠1 := by omega
      simpa [P,Q] using H
    · have Q : p%4=1 := by omega
      simpa [P,Q] using H

end PrimeFieldFactorization.RationalNonsquare

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup.CorrectedSmallRefusal.SuccessorMarkLoan

/-- Interpret the actual marked winner using the checked reciprocity
proof. The same Gate receiver owns all of the charged tape rows. -/
abbrev mounted_marked_winner_orientation_with_reciprocity :=
  @mounted_marked_winner_orientation_using (by
    intro p a aTag hpPrime haPrime hp ha three nz observed
    let _ : Fact (Nat.Prime p) := ⟨hpPrime⟩
    let _ : Fact (Nat.Prime a) := ⟨haPrime⟩
    exact (PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler.corrected_negative_euler
      p a hp ha nz).mp (by simpa [three] using observed))

/-- Interpret the actual first odd tape outcome without another trial. -/
abbrev mounted_binary_first_odd :=
  @mounted_binary_first_odd_observed_using
    PrimeFieldFactorization.RationalNonsquare.first_odd_meaning

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup.CorrectedSmallRefusal.SuccessorMarkLoan

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup

/-- The arithmetic meaning used by both projections of the same
candidate-2 readout. -/
private theorem binaryTwoMeaningChecked : BinaryTwoMeaning := by
    intro p prime hp
    let _ : Fact p.Prime := ⟨prime⟩
    have odd : p%2=1 := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have nz : ((2 : Nat) : ZMod p) ≠ 0 := by
      intro z
      have D := (ZMod.natCast_eq_zero_iff 2 p).mp z
      exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide : 0 < (2 : Nat)) D)
    have sq : IsSquare ((2 : Nat) : ZMod p) ↔ p%8=1 ∨ p%8=7 := by
      simpa only [Nat.cast_ofNat] using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega))
    change (p%8=3 ∨ p%8=5) ↔
      2<p ∧ ((2 : Nat) : ZMod p) ≠ 0 ∧ ¬ IsSquare ((2 : Nat) : ZMod p)
    constructor
    · intro yes
      refine ⟨hp,nz,?_⟩
      intro root
      have sqclass := sq.mp root
      omega
    · rintro ⟨_,_,nonsquare⟩
      have notSquareClass : ¬ (p%8=1 ∨ p%8=7) := fun h => nonsquare (sq.mpr h)
      omega

/-- Interpret the actual restored candidate-2 verdict via the
checked supplement for 2. No odd-prime trial modulo 2 is run. -/
abbrev mounted_binary_nonsquare_two :=
  @mounted_binary_nonsquare_two_using binaryTwoMeaningChecked

/-- From the original issued frame, the measured false-two reply
certifies firstness if the actual candidate-3 reply accepts. -/
abbrev mounted_binary_first_odd_firstness :=
  @CorrectedSmallRefusal.SuccessorMarkLoan.mounted_binary_first_odd_firstness_using
    binaryTwoMeaningChecked PrimeFieldFactorization.RationalNonsquare.first_odd_meaning

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup
