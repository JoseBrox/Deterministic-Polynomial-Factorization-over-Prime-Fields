import PrimeFieldFactorization.BinaryCoefficientDirectives
import FactorizationAlgebra.ForwardPolynomialEncoderLink

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive BinaryQueryState where
  | generate (d : DirectiveHeads) (y : PackedHead) (u : AccPorts)
  | query (counter : WordHead) (s : ForwardQueryState)

private def beginBinaryQuery (d : DirectiveHeads) (y : PackedHead) (u : AccPorts) : BinaryQueryState :=
  .query d.count (.prepare ⟨.copyX,d.source,y,⟨[],[]⟩,⟨[],[]⟩,[]⟩
    ⟨d.seek,⟨.choose,d.select,⟨[],[]⟩,⟨[],[]⟩,[],[],[],[]⟩,u⟩)

/-- One stationary handoff passes the actual restored source and newly
generated directives to the forward query. The query counter is retained
as an inactive tape. -/
def binaryQueryTick : BinaryQueryState → BinaryQueryState × List Bool
  | .generate d y u =>
    match d.phase with
    | .ready => (beginBinaryQuery d y u,[])
    | _ =>
      let r := directiveTick d
      (.generate r.1 y u,r.2)
  | .query c s =>
    let r := forwardQueryTick s
    (.query c r.1,r.2)

private theorem readyBridge (s : DirectiveHeads) (y : PackedHead) (u : AccPorts) (k : Nat)
    (h : (execute directiveTick k s).1.phase = .ready) :
    ∃ j ≤ k+1, execute binaryQueryTick j (.generate s y u) =
      (beginBinaryQuery (execute directiveTick k s).1 y u,(execute directiveTick k s).2) := by
  have terminalStep (r : DirectiveHeads) (e : r.phase = .ready) :
      binaryQueryTick (.generate r y u) = (beginBinaryQuery r y u,[]) := by simp [binaryQueryTick,e]
  induction k generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    rw [execute.eq_2,terminalStep s h]
    rfl
  | succ k ih =>
    cases e : s.phase with
    | ready =>
      have idle (i : Nat) : execute directiveTick i s = (s,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,directiveTick,e,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [idle]
      simp only [execute.eq_2,execute.eq_1,terminalStep s e,List.nil_append]
    | scan | dec | counterBack | sourceBack | seekBack | selectBack =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,H⟩ := ih (directiveTick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,binaryQueryTick,e,H]⟩

private theorem liftQuery (c : WordHead) (s : ForwardQueryState) (k : Nat) :
    execute binaryQueryTick k (.query c s) =
      let t := execute forwardQueryTick k s
      (.query c t.1,t.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,binaryQueryTick,ih]

/-- Initial inputs: two forward streams of canonical field words and a
little-endian binary degree request. No unary layout or descending source
appears in this state. -/
def binaryCoefficientInput {p : Nat} (f g : Polynomial (ZMod p)) (n D : Nat)
    (counter : List Bool) : BinaryQueryState :=
  .generate (directiveInput n (ascCoeff f 0 (D+1)) counter) ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
    ⟨⟨[],(encode n 0 0 p).map Digit.p⟩,⟨[],canonicalBits n 0⟩,[],[]⟩

private theorem prepareBinary {p : Nat} (f g : Polynomial (ZMod p)) (n D k : Nat) (counter : List Bool)
    (hk : k ≤ D) (hv : represented id counter = k) :
    ∃ j bits, j ≤ directiveSteps n counter.length (D+1) k+1 ∧
      execute binaryQueryTick j (binaryCoefficientInput f g n D counter) =
        (.query ⟨[],bits⟩ (forwardCoefficientInput f g n D k),[]) := by
  let xs := ascCoeff f 0 (D+1)
  let y : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
  let u : AccPorts := ⟨⟨[],(encode n 0 0 p).map Digit.p⟩,⟨[],canonicalBits n 0⟩,[],[]⟩
  have HL : xs.length = D+1 := by simp [xs,ascCoeff]
  have HK : k < xs.length := by omega
  obtain ⟨bits,E⟩ := binaryDirectivesRun n k xs counter HK hv
  obtain ⟨j,H,J⟩ := readyBridge (directiveInput n xs counter) y u _ (by rw [E])
  rw [E] at J
  rw [HL] at H
  refine ⟨j,bits,H,?_⟩
  simpa only [binaryCoefficientInput,forwardCoefficientInput,forwardEncoderInput,beginBinaryQuery,HL,
    show D+1-(k+1) = D-k by omega,List.replicate_succ,xs,y,u] using J

/-- End to end from binary query and forward canonical streams, charging
directive generation, input reorientation, head positioning, and the same
schoolbook convolution that computes the actual polynomial coefficient.
No model of fast arithmetic or repeated queries is asserted. -/
theorem binaryCoefficientRun {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (n D k : Nat)
    (counter : List Bool) (hk : k ≤ D) (hp : p < 2^n) (hv : represented id counter = k) :
    let a : PackedHead := ⟨(packNat n (ascCoeff f 0 (D+1))).reverse,[]⟩
    let b : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
    let bits := canonicalBits n ((f*g).coeff k).val
    ∃ steps finalCounter seek r fr w,
      steps ≤ directiveSteps n counter.length (D+1) k+1 +
        (forwardEncoderSteps n (D+1) (D+1)+1 +
        ((n+2)*(D-k)+1 + liveTermCap n*(k+1)+(n+5))) ∧
      execute binaryQueryTick steps (binaryCoefficientInput f g n D counter) =
        (.query finalCounter (.compute a b (.run seek (.second (.finished r fr bits.reverse)))),w++bits) ∧
      fr.streamX.rest = packNat n (ascCoeff f (k+1) (D-k)) ∧
      fr.streamY.rest = [] ∧
      represented id bits = ((f*g).coeff k).val := by
  obtain ⟨i,c,hi,I⟩ := prepareBinary f g n D k counter hk hv
  obtain ⟨j,seek,r,fr,w,hj,J,X,Y,V⟩ := forwardCoefficientRun f g n D k hk hp
  refine ⟨i+j,⟨[],c⟩,seek,r,fr,w,by omega,?_,X,Y,V⟩
  rw [execute_add,I]
  dsimp only
  rw [liftQuery,J]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
