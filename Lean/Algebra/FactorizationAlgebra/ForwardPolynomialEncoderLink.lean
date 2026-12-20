import PrimeFieldFactorization.ForwardPolynomialEncoder
import FactorizationAlgebra.PackedPolynomialCoefficient

namespace PrimeFieldTapeLedger.ReducedAddTape

structure ForwardQueryPorts where
  seek : WordHead
  initial : PairLoader
  scalar : AccPorts

inductive ForwardQueryState where
  | prepare (s : ForwardEncoder) (u : ForwardQueryPorts)
  | compute (xSource ySource : PackedHead) (s : CoefficientState)

/-- The only handoff passes the physically produced heads, not coefficient
data from the host, to the existing loader. Sources remain mounted. -/
def startForwardQuery (s : ForwardEncoder) (u : ForwardQueryPorts) : ForwardQueryState :=
  .compute s.xIn s.yIn (.align u.seek
    {u.initial with streamX := s.xOut,streamY := s.yOut} u.scalar)

def forwardQueryTick : ForwardQueryState → ForwardQueryState × List Bool
  | .prepare s u =>
    match s.phase with
    | .ready => (startForwardQuery s u,[])
    | _ =>
      let r := forwardEncoderTick s
      (.prepare r.1 u,r.2)
  | .compute a b s =>
    let r := coefficientTick s
    (.compute a b r.1,r.2)

private theorem readyBridge (s : ForwardEncoder) (u : ForwardQueryPorts) (k : Nat)
    (h : (execute forwardEncoderTick k s).1.phase = .ready) :
    ∃ j ≤ k+1, execute forwardQueryTick j (.prepare s u) =
      (startForwardQuery (execute forwardEncoderTick k s).1 u,
        (execute forwardEncoderTick k s).2) := by
  have terminalStep (r : ForwardEncoder) (e : r.phase = .ready) :
      forwardQueryTick (.prepare r u) = (startForwardQuery r u,[]) := by simp [forwardQueryTick,e]
  induction k generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    rw [execute.eq_2,terminalStep s h]
    rfl
  | succ k ih =>
    cases e : s.phase with
    | ready =>
      have idle (i : Nat) : execute forwardEncoderTick i s = (s,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,forwardEncoderTick,e,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [idle]
      simp only [execute.eq_2,execute.eq_1,terminalStep s e,List.nil_append]
    | copyX | seekY | nextY | collect | emit | rewindX | rewindY | bad =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,H⟩ := ih (forwardEncoderTick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,forwardQueryTick,e,H]⟩

private theorem queryLift (a b : PackedHead) (s : CoefficientState) (k : Nat) :
    execute forwardQueryTick k (.compute a b s) =
      let t := execute coefficientTick k s
      (.compute a b t.1,t.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,forwardQueryTick,ih]

private theorem reverseCoeff {p : Nat} (g : Polynomial (ZMod p)) (D : Nat) :
    (ascCoeff g 0 (D+1)).reverse = descCoeff g D 0 (D+1) := by
  unfold ascCoeff descCoeff
  rw [← List.map_reverse,List.reverse_range']
  simp [← List.range_eq_range',List.map_map,Function.comp_def]

/-- Both source polynomials are supplied in the same forward coefficient
format. Direction does not depend on host computation of any coefficient.
Position and length still use the explicitly supplied unary instructions. -/
def forwardCoefficientInput {p : Nat} (f g : Polynomial (ZMod p)) (n D k : Nat) :
    ForwardQueryState :=
  .prepare (forwardEncoderInput n (ascCoeff f 0 (D+1)) (ascCoeff g 0 (D+1)))
    ⟨⟨[],List.replicate (D-k) true⟩,
      ⟨.choose,⟨[],false::List.replicate k false⟩,⟨[],[]⟩,⟨[],[]⟩,[],[],[],[]⟩,
      ⟨⟨[],(encode n 0 0 p).map Digit.p⟩,⟨[],canonicalBits n 0⟩,[],[]⟩⟩

private theorem prepareForward {p : Nat} (f g : Polynomial (ZMod p)) (n D k : Nat) :
    let a : PackedHead := ⟨(packNat n (ascCoeff f 0 (D+1))).reverse,[]⟩
    let b : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
    ∃ j ≤ forwardEncoderSteps n (D+1) (D+1)+1,
      execute forwardQueryTick j (forwardCoefficientInput f g n D k) =
        (.compute a b (denseCoefficientInput f g n D k [] [] [] [] [] [] [] [] [] []),[]) := by
  let xs := ascCoeff f 0 (D+1)
  let ys := ascCoeff g 0 (D+1)
  let ports : ForwardQueryPorts :=
    ⟨⟨[],List.replicate (D-k) true⟩,
      ⟨.choose,⟨[],false::List.replicate k false⟩,⟨[],[]⟩,⟨[],[]⟩,[],[],[],[]⟩,
      ⟨⟨[],(encode n 0 0 p).map Digit.p⟩,⟨[],canonicalBits n 0⟩,[],[]⟩⟩
  have E := forwardEncoderRun n xs ys
  have goalReady : (execute forwardEncoderTick
      (forwardEncoderSteps n xs.length ys.length) (forwardEncoderInput n xs ys)).1.phase = .ready := by
    rw [E]
  obtain ⟨j,B,J⟩ := readyBridge (forwardEncoderInput n xs ys) ports _ goalReady
  rw [E] at J
  have lenX : xs.length = D+1 := by simp [xs,ascCoeff]
  have lenY : ys.length = D+1 := by simp [ys,ascCoeff]
  rw [lenX,lenY] at B
  exact ⟨j,B,by simpa only [forwardCoefficientInput,startForwardQuery,ports,denseCoefficientInput,
    xs,ys,reverseCoeff] using J⟩

/-- End to end from two same-direction streams of canonical words. This
pays for constructing and rewinding the polynomial streams, mounting them
in the fixed controller, positioning at k, and evaluating the coefficient.
Only canonical input packets and unary query directives are assumed. -/
theorem forwardCoefficientRun {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (n D k : Nat)
    (hk : k ≤ D) (hp : p < 2^n) :
    let a : PackedHead := ⟨(packNat n (ascCoeff f 0 (D+1))).reverse,[]⟩
    let b : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
    let bits := canonicalBits n ((f*g).coeff k).val
    ∃ steps seek r fr w,
      steps ≤ forwardEncoderSteps n (D+1) (D+1)+1 +
        ((n+2)*(D-k)+1 + liveTermCap n*(k+1)+(n+5)) ∧
      execute forwardQueryTick steps (forwardCoefficientInput f g n D k) =
        (.compute a b (.run seek (.second (.finished r fr bits.reverse))),w++bits) ∧
      fr.streamX.rest = packNat n (ascCoeff f (k+1) (D-k)) ∧
      fr.streamY.rest = [] ∧
      represented id bits = ((f*g).coeff k).val := by
  obtain ⟨i,hi,I⟩ := prepareForward f g n D k
  obtain ⟨j,r,fr,w,hj,J,_,X,Y,_,V⟩ :=
    denseCoefficientRun f g n D k hk hp [] [] [] [] [] [] [] [] [] []
  refine ⟨i+j,⟨List.replicate (D-k) true++[],[]⟩,r,fr,w,by omega,?_,
    congrArg PackedHead.rest X,congrArg PackedHead.rest Y,V⟩
  rw [execute_add,I]
  dsimp only
  rw [queryLift,J]
  simp only [List.append_nil,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
