import FactorizationAlgebra.PublicSquarefreeDivision

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeDivision (State fromRaw)
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherNormalizeRows (Row)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond (Workspace)

namespace PublicSquarefreeDivisionKernelFixture

set_option maxRecDepth 520000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rawUnit7 : List Bool :=
  [true,false,false,true,false,false,true,false,false,true,false,false]
private def rawDivisor7 : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]
private def one := packet [true,false,false,false]
private def three := packet [true,true,false,false]
private def five := packet [true,false,true,false]
private def six := packet [false,true,true,false]
private def fUnit := one++one++one++one
private def fNonunit := five++five++three++one

private abbrev Observation := List Nat × List (List PackedCell) × List (List Bool)

private def snapshot (tag rows : Nat) (r : Row) (c x : PackedHead) (b : WordHead) (w : Workspace) :
    Option Observation :=
  match readCoeffsAt (p := 7) 4 rows c.rest,readCoeffsAt (p := 7) 4 4 r.output.rest with
  | some (cs,[]),some (fs,[]) =>
    some (tag::cs.map ZMod.val++fs.map ZMod.val,
      [c.past,c.rest,x.past,x.rest,r.input.past,r.input.rest,r.output.past,r.output.rest,
        w.target.past,w.target.rest,w.divisor.past,w.divisor.rest],
      [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest,
        r.fixed.spentExponent.past,r.fixed.spentExponent.rest,r.fixed.raw.past,r.fixed.raw.rest,
        r.fixed.degree.past,r.fixed.degree.rest,r.fixed.leading.past,r.fixed.leading.rest])
  | _,_ => none

private def check (k : Nat) (bs : List Bool) : Option Observation :=
  let prior := (execute PublicSquarefreeDivision.tick k (fromRaw 7 bs)).1
  match prior with
  | .singleton .. | .terminal _ => none
  | _ =>
    match (PublicSquarefreeDivision.tick prior).1 with
    | .singleton r x c b w => snapshot 1 1 r c x b w
    | .terminal (.zero r c x b w) => snapshot 2 2 r c x b w
    | _ => none

/-- Genuine raw F7 positive-degree gcd. The real leading-one launch,
followed by three cancellations, clears its working remainder lane.
The same f and c packets survive; no quotient word is claimed here. -/
theorem actual_zero7 :
    check 19918 rawDivisor7 =
      some ([2,6,1,5,5,3,1],[[],six++one,[],[],[],fNonunit,[],fNonunit,[],[],[],[]],
        [[],[true,true,true,false],[],[true,false,false,false],[],[],
          [true,false,true,false],[],rawDivisor7.reverse,[],[],[true,true,true],[],[true,false,false,false]]) := by
  decide +kernel

/-- The guarded singleton uses actual emitted c=1 and intact f.
Its quotient is the parked original normalized f itself. -/
theorem actual_unit7 :
    check 11875 rawUnit7 =
      some ([1,1,1,1,1,1],[[],one,[],fUnit,[],fUnit,[],fUnit,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[],
          [true,false,true,false],[],rawUnit7.reverse,[],[],[true,true,true],[],[true,false,false,false]]) := by
  decide +kernel

/-- Math-only meaning of the exact F7 packets checked above; the
positive-degree packet for the quotient is not physically emitted. -/
theorem literal_quotient7 :
    let F := ofDense ([5,5,3,1] : List (ZMod 7))
    let G := ofDense ([6,1] : List (ZMod 7))
    let Q := ofDense ([2,4,1] : List (ZMod 7))
    F /ₘ G=Q ∧ F %ₘ G=0 := by
  dsimp only
  let F := ofDense ([5,5,3,1] : List (ZMod 7))
  let G := ofDense ([6,1] : List (ZMod 7))
  let Q := ofDense ([2,4,1] : List (ZMod 7))
  have g : G.Monic := PublicSquarefreeDivision.monic_dense [6]
  have gd : G.natDegree=1 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [6] 1 one_ne_zero)
  have qd : Q.natDegree=2 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [2,4] 1 one_ne_zero)
  have fd : F.natDegree=3 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [5,5,3] 1 one_ne_zero)
  have M : (G*Q).natDegree≤3 := le_trans (natDegree_mul_le) (by rw [gd,qd])
  have product : G*Q=F := by
    ext i
    by_cases small : i<4
    · interval_cases i <;> rw [Polynomial.coeff_mul] <;> decide +kernel
    · rw [coeff_eq_zero_of_natDegree_lt (show (G*Q).natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega)]
  exact div_modByMonic_unique Q 0 g
    ⟨by simpa only [zero_add] using product,by rw [degree_zero]; exact Ne.bot_lt (degree_eq_bot.not.mpr g.ne_zero)⟩

end PublicSquarefreeDivisionKernelFixture
