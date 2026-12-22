import FactorizationAlgebra.PublicQuotientTerminal

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientTerminal (State Saved fromRaw)

namespace PublicQuotientTerminalKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rawGap : List Bool :=
  [true,false,false,false,true,true,false,false,false,false,true,true,true,false,false]
private def rawUnit : List Bool :=
  [true,false,false,true,false,false,true,false,false,true,false,false]

private def rawMore : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]

private def bitsOne := [true,false,false,false]
private def bitsFour := [false,false,true,false]
private def bitsSix := [false,true,true,false]
private def zero := packet [false,false,false,false]
private def one := packet bitsOne
private def six := packet bitsSix
private def fGap := one++six++zero++six++one
private def fUnit := one++one++one++one
private def cGap := six++one
private def qGap := six++zero++zero++one

private def packedEq (h : PackedHead) (past rest : List PackedCell) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def observedQ (h : PackedHead) (cells : List PackedCell) (residues : List Nat) : Bool :=
  packedEq h [] cells &&
    match readCoeffsAt (p := 7) 4 residues.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=residues)
    | _ => false

private def parked (s : Saved) (f g x : List PackedCell) (raw lead : List Bool) : Bool :=
  packedEq s.row.input [] f && packedEq s.row.output [] f &&
  packedEq s.g [] g && packedEq s.x [] x &&
  packedEq s.work.target [] [] && packedEq s.work.divisor [] [] && wordEq s.work.coefficient [] [] &&
  wordEq s.b [] lead && wordEq s.row.frame.modulus [] [true,true,true,false] &&
  wordEq s.row.fixed.spentExponent [true,false,true,false] [] && wordEq s.row.fixed.raw raw.reverse []

private def gapCheck : Bool :=
  let v := (execute PublicQuotientTerminal.tick 25273 (fromRaw 7 rawGap)).1
  match v with
  | .prior (.settled (.zero r g x b w) incoming) =>
    parked ⟨r,g,x,b,w⟩ fGap cGap [] rawGap bitsOne &&
    observedQ incoming (qGap++zero) [6,0,0,1,0] &&
    let endBefore := (execute PublicQuotientTerminal.tick 66 v).1
    match endBefore with
    | .trim ⟨.done,trimmed⟩ o =>
      parked o fGap cGap [] rawGap bitsOne && observedQ trimmed qGap [6,0,0,1] &&
      match (PublicQuotientTerminal.tick endBefore).1 with
      | .ready o q => parked o fGap cGap [] rawGap bitsOne && observedQ q qGap [6,0,0,1]
      | _ => false
    | _ => false
  | _ => false

private def unitCheck : Bool :=
  let s := (execute PublicQuotientTerminal.tick 11876 (fromRaw 7 rawUnit)).1
  match s,(PublicQuotientTerminal.tick s).1 with
  | .prior (.first (.prior (.singleton ..) priorBlank)),.unit o unused =>
    parked o fUnit one fUnit rawUnit bitsFour &&
    packedEq priorBlank [] [] && packedEq unused [] [] && observedQ o.row.output fUnit [1,1,1,1]
  | _,_ => false

/-- Raw F7 gap run: authenticated zero enters with [6,0,0,1,0].
The last physical zero record is erased; its two interior peers
remain. The original quotient head is rewound to [6,0,0,1] at
tick 25340 with exact surviving width, separators and no tail. -/
theorem actual_canonical_gap7 : gapCheck=true := by
  decide +kernel

/-- The guarded c=1 case uses the authentic parked input at 11877.
The distinct quotient scratch remains unopened and blank. -/
theorem actual_unit_alias7 : unitCheck=true := by
  decide +kernel

private def moreCheck : Bool :=
  let v := (execute PublicQuotientTerminal.tick 18451 (fromRaw 7 rawMore)).1
  let f := packet [true,false,true,false]++packet [true,false,true,false]++
    packet [true,true,false,false]++one
  let x := packet [true,false,true,false]++packet [false,true,false,false]
  let qCells := zero++packet bitsFour++one++zero
  match v,(PublicQuotientTerminal.tick v).1 with
  | .prior (.resume (.divide (.upstream (.ready .again r g rest b w))) priorQ),
      .outside (.resume (.divide (.upstream (.ready .again r' g' rest' b' w'))) q) =>
    parked ⟨r,g,rest,b,w⟩ f cGap x rawMore bitsOne &&
    parked ⟨r',g',rest',b',w'⟩ f cGap x rawMore bitsOne &&
    observedQ priorQ qCells [0,4,1,0] && observedQ q qCells [0,4,1,0]
  | _,_ => false

/-- Raw F7 (X−1)²(X−2) needs a third actual term. After the first
two writes the original ready-again state is refused at 18452
without starting that third cancellation or emitting a quotient. -/
theorem actual_refuses_third7 : moreCheck=true := by
  decide +kernel

/-- Exact ordinary mathematical division of the same literal F7
packets, independently of the executable trim. -/
theorem literal_gap_quotient7 :
    let F := ofDense ([1,6,0,6,1] : List (ZMod 7))
    let G := ofDense ([6,1] : List (ZMod 7))
    let Q := ofDense ([6,0,0,1] : List (ZMod 7))
    F /ₘ G=Q ∧ F %ₘ G=0 := by
  dsimp only
  let F := ofDense ([1,6,0,6,1] : List (ZMod 7))
  let G := ofDense ([6,1] : List (ZMod 7))
  let Q := ofDense ([6,0,0,1] : List (ZMod 7))
  have g : G.Monic := PublicSquarefreeDivision.monic_dense [6]
  have gd : G.natDegree=1 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [6] 1 one_ne_zero)
  have qd : Q.natDegree=3 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [6,0,0] 1 one_ne_zero)
  have fd : F.natDegree=4 := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept [1,6,0,6] 1 one_ne_zero)
  have M : (G*Q).natDegree≤4 := le_trans natDegree_mul_le (by rw [gd,qd])
  have product : G*Q=F := by
    ext i
    by_cases small : i<5
    · interval_cases i <;> rw [Polynomial.coeff_mul] <;> decide +kernel
    · rw [coeff_eq_zero_of_natDegree_lt (show (G*Q).natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega)]
  exact div_modByMonic_unique Q 0 g
    ⟨by simpa only [zero_add] using product,by rw [degree_zero]; exact Ne.bot_lt (degree_eq_bot.not.mpr g.ne_zero)⟩

end PublicQuotientTerminalKernelFixture
