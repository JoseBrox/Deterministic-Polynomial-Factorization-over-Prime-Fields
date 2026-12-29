import FactorizationAlgebra.SharedCMWitness
import PrimeFieldFactorization.SetupSharedSiteSmallEuler
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace PrimeFieldFactorization.SharedCMWitness

/-- Semantic boundary for the same reached p and prime candidate a.
The caller supplies the finite readout of their residue and two low-bit
tags, and the small symbol for that residue. No mounted execution is
asserted. In particular the diagonal is rejected on actual zero. -/
theorem eligible_iff_reached_small_legendre
    (p a rho p4 a4 : Nat) (s : Int) [Fact p.Prime] [Fact a.Prime]
    (hp : 2 < p) (ha : 3 < a)
    (remainder : rho = p % a) (pTag : p4 = p % 4) (aTag : a4 = a % 4)
    (symbol : s = legendreSym a (rho : Int)) :
    decide (rho ≠ 0 ∧ (if p4 = 3 ∧ a4 = 1 then -s else s) = 1) = true ↔ eligible p a := by
  subst rho
  subst p4
  subst a4
  subst s
  rw [decide_eq_true_eq]
  by_cases same : p = a
  · subst a
    simp [eligible]
  · have pp : p.Prime := Fact.out
    have ap : a.Prime := Fact.out
    have pTwo : p ≠ 2 := by omega
    have aTwo : a ≠ 2 := by omega
    have pOdd : p % 2 = 1 := (pp.mod_two_eq_one_iff_ne_two).2 pTwo
    have aOdd : a % 2 = 1 := (ap.mod_two_eq_one_iff_ne_two).2 aTwo
    have p13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have a13 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have factor :
        (-1 : Int) ^ (p / 2) * (-1) ^ (a / 2 * (p / 2)) =
          (if p % 4 = 3 ∧ a % 4 = 1 then -1 else 1) := by
      rw [pow_mul]
      rcases p13 with P | P <;> rcases a13 with A | A
      · norm_num [P, ZMod.neg_one_pow_div_two_of_one_mod_four P,
          ZMod.neg_one_pow_div_two_of_one_mod_four A]
      · norm_num [P, ZMod.neg_one_pow_div_two_of_one_mod_four P,
          ZMod.neg_one_pow_div_two_of_three_mod_four A]
      · norm_num [P, A, ZMod.neg_one_pow_div_two_of_three_mod_four P,
          ZMod.neg_one_pow_div_two_of_one_mod_four A]
      · norm_num [P, A, ZMod.neg_one_pow_div_two_of_three_mod_four P,
          ZMod.neg_one_pow_div_two_of_three_mod_four A]
    have reduce : legendreSym a ((p % a : Nat) : Int) = legendreSym a (p : Int) := by
      simp only [legendreSym, Int.cast_natCast, ZMod.natCast_mod]
    have flip :
        (if p % 4 = 3 ∧ a % 4 = 1 then -legendreSym a (p : Int)
          else legendreSym a (p : Int)) = legendreSym p (-(a : Int)) := by
      calc
        _ = (if p % 4 = 3 ∧ a % 4 = 1 then -1 else 1) * legendreSym a (p : Int) := by
          split <;> simp
        _ = ((-1 : Int) ^ (p / 2) * (-1) ^ (a / 2 * (p / 2))) *
            legendreSym a (p : Int) := by rw [factor]
        _ = _ := by
          rw [legendreSym.at_neg pTwo, ZMod.χ₄_eq_neg_one_pow pOdd,
            legendreSym.quadratic_reciprocity' (p:=a) (q:=p) aTwo pTwo, mul_assoc]
    have apnz : (a : ZMod p) ≠ 0 := ZMod.prime_ne_zero p a same
    have panz : (p : ZMod a) ≠ 0 := ZMod.prime_ne_zero a p (Ne.symm same)
    have modnz : p % a ≠ 0 := by
      intro hz
      apply panz
      simpa only [Nat.cast_zero] using
        (ZMod.natCast_eq_natCast_iff' p 0 a).2 (by simpa only [Nat.zero_mod] using hz)
    have negnz : ((-(a : Int) : Int) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_neg, Int.cast_natCast] using neg_ne_zero.mpr apnz
    have square : legendreSym p (-(a : Int)) = 1 ↔ IsSquare (-(a : ZMod p)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using legendreSym.eq_one_iff p negnz
    have target := character_iff_square p hp apnz
    rw [reduce, flip]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨hp,ha,ap,apnz,target.mpr (square.mp h)⟩
    · intro h
      exact ⟨modnz,square.mpr (target.mp h.2.2.2.2)⟩

end PrimeFieldFactorization.SharedCMWitness

namespace PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler

open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization.SharedCMWitness (eligible eligible_iff_reached_small_legendre)

/-- The saved engine tests a-(p%a), not p%a. Its bit is flipped unless
both physical second bits are zero. The zero route is separate. -/
theorem corrected_negative_euler (p a : Nat) [Fact p.Prime] [Fact a.Prime]
    (hp : 2<p) (ha : 3<a) (nz : p%a≠0) :
    corrected (decide (p%4=3) || decide (a%4=3))
      (decide ((a-p%a)^((a-1)/2)%a=1)) = true ↔ eligible p a := by
  let rho := p%a
  let s := legendreSym a (rho : Int)
  have rhoLt : rho<a := Nat.mod_lt _ (by omega)
  have aOne : 1<a := by omega
  have aTwo : a≠2 := by omega
  have pTwo : p≠2 := by omega
  have aOdd : a%2=1 := ((Fact.out : a.Prime).mod_two_eq_one_iff_ne_two).2 aTwo
  have pOdd : p%2=1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).2 pTwo
  have p13 : p%4=1 ∨ p%4=3 := by omega
  have a13 : a%4=1 ∨ a%4=3 := by omega
  have rhoNe : (rho : ZMod a) ≠ 0 := by
    intro z
    have H := (ZMod.natCast_eq_natCast_iff' rho 0 a).1
      (by simpa only [Nat.cast_zero] using z)
    exact nz (by simpa only [Nat.mod_eq_of_lt rhoLt,Nat.zero_mod] using H)
  have rhoInt : ((rho : Int) : ZMod a) ≠ 0 := by
    simpa only [Int.cast_natCast] using rhoNe
  have negInt : ((-(rho : Int) : Int) : ZMod a) ≠ 0 := by
    simpa only [Int.cast_neg] using neg_ne_zero.mpr rhoInt
  have sub : ((a-rho : Nat) : ZMod a) = ((-(rho : Int) : Int) : ZMod a) := by
    rw [Nat.cast_sub (Nat.le_of_lt rhoLt),ZMod.natCast_self,zero_sub,Int.cast_neg,Int.cast_natCast]
  have C := legendreSym.eq_pow a (-(rho : Int))
  rw [←sub,show a/2=(a-1)/2 by omega,←Nat.cast_pow] at C
  have powOne : ((a-rho)^((a-1)/2)%a=1) ↔ (legendreSym a (-(rho : Int)) : ZMod a)=1 := by
    rw [C, ← (Nat.cast_one : ((1 : Nat) : ZMod a) = 1),
      ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt aOne]
  have negOne : (legendreSym a (-(rho : Int)) : ZMod a)=1 ↔ legendreSym a (-(rho : Int))=1 := by
    let : Fact (2<a) := ⟨by omega⟩
    rcases legendreSym.eq_one_or_neg_one a negInt with H | H
    · simp [H]
    · simpa only [H,Int.cast_neg,Int.cast_one,ZMod.neg_one_ne_one] using
        (show False ↔ (-1 : Int)=1 from by decide)
  have ok : decide ((a-p%a)^((a-1)/2)%a=1) = decide (legendreSym a (-(rho : Int))=1) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using powOne.trans negOne
  have sign : legendreSym a (-(rho : Int)) = if a%4=3 then -s else s := by
    rw [legendreSym.at_neg (p:=a) aTwo]
    rcases a13 with A | A
    · simp [s,A,ZMod.χ₄_nat_one_mod_four A]
    · simp [s,A,ZMod.χ₄_nat_three_mod_four A]
  have spec := eligible_iff_reached_small_legendre p a rho (p%4) (a%4) s hp ha rfl rfl rfl rfl
  have casesS : s=1 ∨ s= -1 := legendreSym.eq_one_or_neg_one a rhoInt
  rw [ok,sign,←spec]
  rcases p13 with P | P <;> rcases a13 with A | A <;>
    rcases casesS with S | S <;> simp [corrected,P,A,S,show rho≠0 from nz]

private theorem at_least_two {n x : Nat} (fit : x<2^n) (big : 2<x) : 2≤n := by
  cases n with
  | zero => simp only [Nat.pow_zero] at fit; omega
  | succ n =>
    cases n with
    | zero => norm_num at fit; omega
    | succ n => omega

private theorem two_cells {α : Type} (xs : List α) (h : 2≤xs.length) :
    ∃ b c rest, xs=b::c::rest := by
  cases xs with
  | nil => simp at h
  | cons b xs =>
    cases xs with
    | nil => simp at h
    | cons c rest => exact ⟨b,c,rest,rfl⟩

private theorem bit1_odd {α : Type} (get : α → Bool) (x y : α) (rest : List α)
    (odd : represented get (x::y::rest)%2=1) :
    get y = decide (represented get (x::y::rest)%4=3) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases X : get x <;> cases Y : get y <;>
    simp [represented,X,Y,bitN] at * <;> omega

/-- Connect the exact reached p/a rows to the same-bank eligibility
suffix. The clocks are separate and have a literal shared boundary. -/
theorem mounted_true_seek_eligibility (nu w p a : Nat) [Fact p.Prime] [Fact a.Prime]
    (ps : List Bool) (counter : Counter) (gate : ConductorGateTape.State)
    (raw : RawCandidateLower.Cursor) (tail : List Cell) (dst : BlankLeft)
    (role : TapeRoles) (pa py po pm seen basePast expPast : List Bool)
    (pFit : p<2^nu) (aFit : a<2^w) (hp : 2<p) (ha : 3<a) :
    let prime : WordHead := ⟨ps,canonicalBits nu p⟩
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let park : Park := ⟨counter,gate,raw,[.start],(encode w 0 0 a).map .raw++ .stop::tail⟩
    let u := EulerInit.ports role pa py po pm seen basePast expPast []
    let held := SmallReciprocityFeed.carried park msb u dst
    ∃ (rows : List Digit) (state : State) (b : Bool),
      let s := saved (ConductorRemainderTape.classify (p%a)) prime [.start] rows tail
      execute SmallReciprocityFeed.tick (nu+ConductorRemainderTape.cost w nu)
        (.seeking (.seek prime [.start] park msb u dst)) =
        (.work held s,[ConductorRemainderTape.classify (p%a)]) ∧
      ChargedSegment tick (.inlet (.work held s)) state [] (suffixBudget w a) ∧
      (b=true ↔ eligible p a) ∧
      ((p%a=0 ∧ b=false ∧ state=.zero held s) ∨
        ∃ (ml mr : List EulerExponent.Mark) (f : CycleFrame),
        p%a≠0 ∧
        state=.ready (parked held prime [.start]) b ml mr f
          ⟨basePast,canonicalBits w (a-p%a)⟩ ⟨canonicalBits w (a/2)++expPast,[]⟩
          [.start] (rows.map .raw++ .stop::tail)) := by
  intro prime msb park u held
  have aBig : 2<a := by omega
  obtain ⟨rows,wl,mv,rv,E⟩ := SmallReciprocityFeed.mounted_from_true_seek nu w p a
    ps counter gate raw tail u dst pFit aFit (by omega)
  let s := saved (ConductorRemainderTape.classify (p%a)) prime [.start] rows tail
  by_cases Z : p%a=0
  · have R : s = saved .zero prime [.start] rows tail := by
      simp only [s,Z,ConductorRemainderTape.classify]
    have zeroRun : execute tick 1 (.inlet (.work held s)) = (.zero held s,[]) := by
      rw [R]
      exact mounted_saved_zero held prime [.start] rows tail
    have no : false=true ↔ eligible p a := by
      simpa [Z] using
        (eligible_iff_reached_small_legendre p a (p%a) (p%4) (a%4)
          (legendreSym a ((p%a : Nat) : Int)) hp ha rfl rfl rfl rfl)
    exact ⟨rows,.zero held s,false,E,⟨1,by unfold suffixBudget; omega,zeroRun⟩,no,Or.inl ⟨Z,rfl,rfl⟩⟩
  · have pOdd := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).2 (by omega)
    have aOdd := ((Fact.out : a.Prime).mod_two_eq_one_iff_ne_two).2 (by omega)
    obtain ⟨b0,b1,bs,H⟩ := two_cells (canonicalBits nu p)
      (by simpa only [canonicalBits_length] using at_least_two pFit hp)
    obtain ⟨d0,d1,ds,J⟩ := two_cells rows (by rw [wl]; exact at_least_two aFit aBig)
    have pv : represented id (b0::b1::bs)=p := by
      rw [←H]
      simpa only [canonicalBits,represented_map,id_eq] using
        (encode_read nu p 0 0 pFit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    have pb : b1=decide (p%4=3) := by
      simpa only [pv,id_eq] using bit1_odd id b0 b1 bs (by rw [pv]; exact pOdd)
    have av : represented Digit.p (d0::d1::ds)=a := J ▸ mv
    have ab : d1.p=decide (a%4=3) := by
      simpa only [av] using bit1_odd Digit.p d0 d1 ds (by rw [av]; exact aOdd)
    obtain ⟨ml,mr,f,K⟩ := mounted_saved_nonzero held role w p a ps b0 b1 bs [.start] d0 d1 ds tail
      pa py po pm seen basePast expPast (by rfl) (J ▸ wl) av (J ▸ rv) aFit aBig aOdd Z
    let b := corrected (b1 || d1.p) (decide ((a-p%a)^((a-1)/2)%a=1))
    let state := State.ready (parked held prime [.start]) b ml mr f
      ⟨basePast,canonicalBits w (a-p%a)⟩ ⟨canonicalBits w (a/2)++expPast,[]⟩
      [.start] (rows.map .raw++ .stop::tail)
    have trace : ChargedSegment tick (.inlet (.work held s)) state [] (suffixBudget w a) := by
      simpa only [state,b,s,prime,H,J] using K
    have ok : b=true ↔ eligible p a := by
      simpa only [b,pb,ab] using corrected_negative_euler p a hp ha Z
    exact ⟨rows,state,b,E,trace,ok,Or.inr ⟨ml,mr,f,Z,rfl⟩⟩

end PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler
