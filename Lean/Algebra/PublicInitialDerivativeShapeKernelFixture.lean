import FactorizationAlgebra.PublicInitialDerivativeShape
import PublicHigherDerivativeTrimKernelFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicInitialDerivativeShape (fromTrim)

namespace PublicInitialDerivativeShapeKernelFixture

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Literal F₂ 1+X+X²: the genuine trimmed derivative [1] reaches
the unit writer, which returns [1] in the distinct blank destination. -/
theorem raw2 :
    ∃ t ≤ 2245, ∃ (r : Row) (events : List Bool),
      execute PublicInitialDerivativeShape.tick t (fromTrim (PublicHigherDerivativeTrim.fromRaw 2 [true,true,true])) =
        (.unit (.ready ⟨r,⟨[],[]⟩,⟨[],paddedCoefficients [(1 : ZMod 2)]⟩,⟨[],[]⟩,
          ⟨⟨[],paddedCoefficients [(1 : ZMod 2)]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩),events) := by
  obtain ⟨i,hi,r,events,H,_,_,_,_⟩ := PublicHigherDerivativeTrimKernelFixture.raw2
  have T : ChargedSegment PublicHigherDerivativeTrim.tick
      (PublicHigherDerivativeTrim.fromRaw 2 [true,true,true])
      (.ready r ⟨[],paddedCoefficients [(1 : ZMod 2)]⟩) events 2225 :=
    ⟨i,hi,H⟩
  have P := PublicInitialDerivativeShape.reached_trim _ _ _ _ _ T
  have Q := (PublicInitialDerivativeShape.initial_singleton r ⟨[],[]⟩ ⟨[],[]⟩
    (1 : ZMod 2) one_ne_zero).2
  obtain ⟨j,hj,hJ⟩ := P.join Q
  exact ⟨j,hj,r,events,by simpa only [List.append_nil] using hJ⟩

private def first7 : List Bool := [true,true,false,false]
private def post7 : List PackedCell :=
  [.data true,.data false,.data false,.sep]
private def lane7 : PackedHead := ⟨[],packet first7 ++ .data false :: post7⟩
private def bits7 : List Bool := [true,false,false,false,true,false,true,true,false]

/-- Literal F₇ nonmonic input: the positive-degree derivative is rewound
unchanged and is handed to the ordinary capture path with its blank work lane. -/
theorem raw7 :
    ∃ t ≤ 6040, ∃ (r : Row) (events : List Bool),
      execute PublicInitialDerivativeShape.tick t (fromTrim (PublicHigherDerivativeTrim.fromRaw 7 bits7)) =
        (.cross (.prior (.ready r lane7) ⟨[],[]⟩ ⟨[],[]⟩) PublicRemainderSecond.blank,events) := by
  obtain ⟨i,hi,r,events,H,_,_⟩ := PublicHigherDerivativeTrimKernelFixture.raw7
  have T : ChargedSegment PublicHigherDerivativeTrim.tick (PublicHigherDerivativeTrim.fromRaw 7 bits7)
      (.ready r lane7) events 6025 := ⟨i,hi,H⟩
  have P := PublicInitialDerivativeShape.reached_trim _ _ _ _ _ T
  have Q := PublicInitialDerivativeShape.initial_positive r ⟨[],[]⟩ ⟨[],[]⟩ PublicRemainderSecond.blank
    first7 false post7 (by decide)
  obtain ⟨j,hj,hJ⟩ := P.join Q
  exact ⟨j,hj,r,events,by simpa only [List.append_nil,lane7] using hJ⟩

end PublicInitialDerivativeShapeKernelFixture
