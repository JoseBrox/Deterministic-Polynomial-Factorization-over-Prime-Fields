import FactorizationAlgebra.ConductorFixedScan
import PrimeFieldFactorization.MultiplierResultReissue

namespace PrimeFieldFactorization.ConductorEulerTape
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue
open ConductorFixedScan QuadraticConductorSymbol RationalNonsquare

/-- Identify the exact arithmetic bit computed by the mounted Euler
machine with the existing executable split callback, not just with an
abstract quadratic-residue predicate. -/
theorem splitFlag_eq (D q : Nat) (qbig : 2<q) (odd : q%2=1) (nonzero : D%q ≠ 0) :
    splitFlag D q = decide ((q-D%q)^((q-1)/2)%q=1) := by
  let y := q-D%q
  have qp : 0<q := by omega
  have R := Nat.mod_lt D qp
  have hy : y < q := by dsimp [y]; omega
  have y0 : y ≠ 0 := by dsimp [y]; omega
  have El : (q-1)/2 = q/2 := by omega
  have En : negN q D = y := Nat.mod_eq_of_lt hy
  let a := (modPowCount q y (q/2)).1
  let b := y^(q/2)%q
  have ha : a < q := modPowCount_lt qp y (q/2)
  have hb : b < q := Nat.mod_lt _ qp
  have E : (a : ZMod q) = (b : ZMod q) := by
    change ((modPowCount q y (q/2)).1 : ZMod q) = ((y^(q/2)%q : Nat) : ZMod q)
    rw [modPowCount_correct,ZMod.natCast_mod,Nat.cast_pow]
  have V : a=b := by
    have H := (ZMod.natCast_eq_natCast_iff' a b q).mp E
    simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using H
  rw [El]
  change splitFlag D q = decide (b=1)
  have G : splitFlag D q = !decide (a ≠ 1) := by
    simp [splitFlag,En,qbig,y0,RationalNonsquare.test,Nat.mod_eq_of_lt hy,a]
  rw [G,V]
  by_cases h : b=1 <;> simp [h]

/-- Same-clock split callback segment from mounted operands. The initial
negative residue and the shifted exponent word are inputs; no claim is
made here about their production cost or the primality stage. -/
theorem mounted_splitFlag (role : TapeRoles) (n q D : Nat)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (nonzero : D%q ≠ 0) :
    let y := q-D%q
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n y⟩
    ∃ r out, ChargedSegment eulerTick
      (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
      (.done (splitFlag D q) r base ⟨e.reverse++ep,[]⟩) (out++[splitFlag D q])
      (powerBudget n e + (n+2)) := by
  simpa only [splitFlag_eq D q qbig odd nonzero] using
    mounted_euler role n q D pa py po pm seen bp ep hq qbig odd nonzero

end PrimeFieldFactorization.ConductorEulerTape
