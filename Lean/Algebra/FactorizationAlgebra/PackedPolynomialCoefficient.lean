import PrimeFieldFactorization.LiveConvolutionLoop
import FactorizationAlgebra.ReducedAddTapeFieldLink
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The extra instruction head holds unary seeks. On each seek, advance
the actual descending Y head to the next packet separator; X stays fixed.
At the blank, enter the existing multiplier at its original loading state. -/
inductive CoefficientState where
  | align (seek : WordHead) (loading : PairLoader) (ports : AccPorts)
  | walkY (seek : WordHead) (loading : PairLoader) (ports : AccPorts)
  | run (seek : WordHead) (s : TwoTermState)
  | bad

def coefficientTick : CoefficientState → CoefficientState × List Bool
  | .align seek l u =>
      match seek.rest with
      | [] => (.run seek (.first (.loading l u)),[])
      | true::rs => (.walkY (seek.advance true rs) l u,[])
      | false::_ => (.bad,[])
  | .walkY seek l u =>
      match l.streamY.rest with
      | (.data b)::rs =>
        (.walkY seek {l with streamY := ⟨.data b::l.streamY.past,rs⟩} u,[])
      | .sep::rs =>
        (.align seek {l with streamY := ⟨.sep::l.streamY.past,rs⟩} u,[])
      | [] => (.bad,[])
  | .run seek s =>
      let next := liveConvolutionTick s
      (.run seek next.1,next.2)
  | .bad => (.bad,[])

private theorem walkYRun (seek : WordHead) (l : PairLoader) (ports : AccPorts)
    (ys : List Bool) (pre post : List PackedCell) :
    execute coefficientTick (ys.length+1)
      (.walkY seek {l with streamY := ⟨pre,packet ys++post⟩} ports) =
    (.align seek {l with streamY := ⟨(packet ys).reverse++pre,post⟩} ports,[]) := by
  induction ys generalizing pre with
  | nil => simp [execute,coefficientTick,packet]
  | cons y ys ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [coefficientTick,packet,List.map_cons,List.cons_append]
    rw [show ys.map PackedCell.data ++ [.sep] ++ post = packet ys ++ post by rfl]
    rw [ih]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem seekYRun (n : Nat) (words : List Nat) (l : PairLoader) (ports : AccPorts)
    (ss : List Bool) (pre post : List PackedCell) :
    execute coefficientTick ((n+2)*words.length)
      (.align ⟨ss,List.replicate words.length true⟩
        {l with streamY := ⟨pre,packNat n words++post⟩} ports) =
    (.align ⟨List.replicate words.length true++ss,[]⟩
      {l with streamY := ⟨(packNat n words).reverse++pre,post⟩} ports,[]) := by
  induction words generalizing ss pre with
  | nil => simp [execute,packNat]
  | cons y words ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((n+2)*words.length) (n+2),execute_add]
    rw [show n+2 = (n+1)+1 by omega,execute.eq_2]
    simp only [List.replicate_succ,coefficientTick,WordHead.advance,packNat,List.flatMap_cons,
      List.append_assoc]
    have T := walkYRun ⟨true::ss,List.replicate words.length true⟩ l ports
      (canonicalBits n y) pre (packNat n words++post)
    rw [canonicalBits_length] at T
    simp only [packNat] at T ih
    rw [T]
    dsimp only
    rw [ih]
    have C : List.replicate words.length true ++ true::ss =
        true::(List.replicate words.length true ++ ss) := by
      calc
        _ = (List.replicate words.length true++[true])++ss := by rw [List.append_assoc]; rfl
        _ = _ := by rw [← List.replicate_succ',List.replicate_succ]; rfl
    simp [List.reverse_append,List.append_assoc,C]

private theorem runLift (seek : WordHead) (j : Nat) (s : TwoTermState) :
    execute coefficientTick j (.run seek s) =
      let t := execute liveConvolutionTick j s
      (.run seek t.1,t.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [execute.eq_2,coefficientTick,ih]

open Polynomial Finset

/-- Fixed left coefficient tape, in increasing degree. -/
def ascCoeff {p : Nat} (f : Polynomial (ZMod p)) (start count : Nat) : List Nat :=
  (List.range' start count).map (fun i => (f.coeff i).val)

/-- Fixed right coefficient tape, in decreasing degree. -/
def descCoeff {p : Nat} (g : Polynomial (ZMod p)) (top start count : Nat) : List Nat :=
  (List.range' start count).map (fun i => (g.coeff (top-i)).val)

/-- Only the specification forms pairs; no paired diagonal is built by
the executable controller. -/
private def specPairs {p : Nat} (f g : Polynomial (ZMod p)) (k start count : Nat) :
    List (Nat × Nat) :=
  (List.range' start count).map (fun i => ((f.coeff i).val,(g.coeff (k-i)).val))

private theorem alignedX {p : Nat} (f g : Polynomial (ZMod p)) (D k : Nat) (h : k ≤ D) :
    ascCoeff f 0 (D+1) =
      (f.coeff 0).val :: (specPairs f g k 1 k).map Prod.fst ++ ascCoeff f (k+1) (D-k) := by
  unfold ascCoeff specPairs
  rw [show D+1 = k+1+(D-k) by omega,← List.range'_append_1,List.range'_succ]
  simp [List.map_map,Function.comp_def]

private theorem alignedY {p : Nat} (f g : Polynomial (ZMod p)) (D k : Nat) (h : k ≤ D) :
    descCoeff g D 0 (D+1) =
      descCoeff g D 0 (D-k) ++
        ((g.coeff k).val :: (specPairs f g k 1 k).map Prod.snd) := by
  unfold descCoeff specPairs
  rw [show D+1 = D-k+(k+1) by omega,← List.range'_append_1,List.map_append,List.range'_succ]
  simp only [Nat.zero_add,List.map_cons,List.map_map]
  have E : D-(D-k) = k := by omega
  rw [E]
  congr 2
  rw [List.range'_eq_map_range,List.range'_eq_map_range]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [show D-(D-k+1+i) = k-(1+i) by omega]

/-- Initial mounted tapes represent complete coefficient ranges 0…D and
D…0, unchanged as k varies. Width, position and length only affect the given
layout; the transition never evaluates a coefficient or performs Nat indexing. -/
def denseCoefficientInput {p : Nat} (f g : Polynomial (ZMod p)) (n D k : Nat)
    (seekPast selectorPast px py accPast spare out pm : List Bool)
    (lx ly : List PackedCell) : CoefficientState :=
  .align ⟨seekPast,List.replicate (D-k) true⟩
    ⟨.choose,⟨selectorPast,false::List.replicate k false⟩,
      ⟨lx,packNat n (ascCoeff f 0 (D+1))⟩,⟨ly,packNat n (descCoeff g D 0 (D+1))⟩,
      px,py,[],[]⟩
    ⟨⟨pm,(encode n 0 0 p).map Digit.p⟩,⟨accPast,canonicalBits n 0⟩,spare,out⟩

private theorem modulusIndependent (n a x p : Nat) :
    (encode n a x p).map Digit.p = (encode n 0 0 p).map Digit.p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (low p)) (ih (a/2) (x/2) (p/2))

private theorem sumListRange {R : Type} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
    List.sum_singleton,ih,Finset.sum_range_succ]

private theorem trueCoeff {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (k : Nat) :
    packedDotValue (((f.coeff 0).val,(g.coeff k).val) :: specPairs f g k 1 k) % p =
      ((f*g).coeff k).val := by
  have E : (((f.coeff 0).val,(g.coeff k).val) :: specPairs f g k 1 k) =
      specPairs f g k 0 (k+1) := by
    simp [specPairs,List.range'_succ]
  have F : (packedDotValue (specPairs f g k 0 (k+1)) : ZMod p) = (f*g).coeff k := by
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
    simp only [packedDotValue,specPairs,List.map_map,Function.comp_def,← List.range_eq_range',
      sumListRange,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [E,← ZMod.val_natCast]
  exact congrArg ZMod.val F

private theorem inputAlign {p : Nat} (f g : Polynomial (ZMod p)) (n D k : Nat) (hk : k ≤ D)
    (seekPast selectorPast px py accPast spare out pm : List Bool) (lx ly : List PackedCell) :
    let ts := specPairs f g k 1 k
    let x := (f.coeff 0).val
    let y := (g.coeff k).val
    let padX := ascCoeff f (k+1) (D-k)
    let skipY := descCoeff g D 0 (D-k)
    let alignedYpast := (packNat n skipY).reverse++ly
    let sought : WordHead := ⟨List.replicate (D-k) true++seekPast,[]⟩
    execute coefficientTick ((n+2)*(D-k)+1)
      (denseCoefficientInput f g n D k seekPast selectorPast px py accPast spare out pm lx ly) =
    (.run sought (.first
      (packedAccInput n 0 p [] x y (ts.map Prod.fst++padX) (ts.map Prod.snd)
        selectorPast (List.replicate k false) px py accPast spare out pm lx alignedYpast)),[]) := by
  let ts := specPairs f g k 1 k
  let x := (f.coeff 0).val
  let y := (g.coeff k).val
  let padX := ascCoeff f (k+1) (D-k)
  let skipY := descCoeff g D 0 (D-k)
  let t : PairLoader := ⟨.choose,⟨selectorPast,false::List.replicate k false⟩,
    ⟨lx,packNat n (ascCoeff f 0 (D+1))⟩,⟨ly,[]⟩,px,py,[],[]⟩
  let ports : AccPorts := ⟨⟨pm,(encode n 0 0 p).map Digit.p⟩,
    ⟨accPast,canonicalBits n 0⟩,spare,out⟩
  have EY : descCoeff g D 0 (D+1) = skipY ++ (y::ts.map Prod.snd) := alignedY f g D k hk
  have EX : ascCoeff f 0 (D+1) = x :: (ts.map Prod.fst++padX) := alignedX f g D k hk
  have skipLen : skipY.length = D-k := by simp [skipY,descCoeff]
  have T := seekYRun n skipY t ports seekPast ly (packNat n (y::ts.map Prod.snd))
  rw [skipLen] at T
  dsimp only
  rw [execute_add]
  simp only [denseCoefficientInput,EY,packNat,List.flatMap_append]
  simp only [packNat,t,ports] at T
  rw [T]
  simp only [execute.eq_2,execute.eq_1,coefficientTick,List.nil_append]
  simp [packedAccInput,pairLoadAt,EX,packNat,modulusIndependent,pairedPrefixX,pairedPrefixY,x,y,ts,padX,skipY]

/-- For any requested degree k≤D, the same actual mounted coefficient
streams work, without an externally prepared diagonal. The right-only seek
and the entire convolution execute in one local controller. Only the input
layout/position directives are supplied; there is no polynomial dependence
in the compiled transition. The last emitted word contains the exact product
coefficient. This does not claim fast multiplication or repeated queries. -/
theorem denseCoefficientRun {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (n D k : Nat)
    (hk : k ≤ D) (hp : p < 2^n)
    (seekPast selectorPast px py accPast spare out pm : List Bool) (lx ly : List PackedCell) :
    let sought : WordHead := ⟨List.replicate (D-k) true++seekPast,[]⟩
    let bits := canonicalBits n ((f*g).coeff k).val
    ∃ steps r fr written,
      steps ≤ (n+2)*(D-k)+1 + liveTermCap n*(k+1)+(n+5) ∧
      execute coefficientTick steps
        (denseCoefficientInput f g n D k seekPast selectorPast px py accPast spare out pm lx ly) =
        (.run sought (.second (.finished r fr (bits.reverse++out))),written++bits) ∧
      fr.selector = ⟨List.replicate (k+1) false++selectorPast,[]⟩ ∧
      fr.streamX = ⟨(packNat n (ascCoeff f 0 (k+1))).reverse++lx,
        packNat n (ascCoeff f (k+1) (D-k))⟩ ∧
      fr.streamY = ⟨(packNat n (descCoeff g D 0 (D+1))).reverse++ly,[]⟩ ∧
      r.modulus = ⟨pm,canonicalBits n p⟩ ∧
      represented id bits = ((f*g).coeff k).val := by
  let ts := specPairs f g k 1 k
  let x := (f.coeff 0).val
  let y := (g.coeff k).val
  let padX := ascCoeff f (k+1) (D-k)
  let skipY := descCoeff g D 0 (D-k)
  let sy := (packNat n skipY).reverse++ly
  let sought : WordHead := ⟨List.replicate (D-k) true++seekPast,[]⟩
  let sd := (n+2)*(D-k)+1
  have TL : ts.length = k := by simp [ts,specPairs]
  have TB : ∀ t ∈ ts, t.1 < p ∧ t.2 < 2^n := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨ZMod.val_lt _,(ZMod.val_lt _).trans hp⟩
  have align := inputAlign f g n D k hk seekPast selectorPast px py accPast spare out pm lx ly
  change execute coefficientTick sd
      (denseCoefficientInput f g n D k seekPast selectorPast px py accPast spare out pm lx ly) =
    (.run sought (.first
      (packedAccInput n 0 p [] x y (ts.map Prod.fst++padX) (ts.map Prod.snd)
        selectorPast (List.replicate k false) px py accPast spare out pm lx sy)),[]) at align
  obtain ⟨j,r,w,hj,J,M,_,_,V⟩ :=
    packedLiveConvolution n p 0 [] x y ts padX [] selectorPast px py accPast spare out pm lx sy
      hp (NeZero.pos _) (ZMod.val_lt _) ((ZMod.val_lt (g.coeff k)).trans hp) TB
  rw [TL,Nat.zero_add,trueCoeff f g k] at J
  rw [Nat.zero_add,trueCoeff f g k] at V
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,TL] at hj
  let dest := drainedPackets n ts (false :: selectorPast)
    ((packet (canonicalBits n x)).reverse ++ (pairedPrefixX n []).reverse ++ lx)
    ((packet (canonicalBits n y)).reverse ++ (pairedPrefixY n []).reverse ++ sy)
    (packNat n padX) (packNat n [])
  simp only [List.append_nil] at J
  refine ⟨sd+j,r,dest,w,by unfold sd; omega,?_,?_,?_,?_,M,V⟩
  · rw [execute_add,align]
    dsimp only
    rw [runLift,J]
    rfl
  · simp only [dest,drainedPackets,TL]
    rw [List.replicate_succ',List.append_assoc]
    rfl
  · have X : ascCoeff f 0 (k+1) = x :: ts.map Prod.fst := by
      simp [ascCoeff,x,ts,specPairs,List.range'_succ,List.map_map,Function.comp_def]
    simp [dest,drainedPackets,pairedPrefixX,pairedPrefixY,packNat,X,List.reverse_append,List.append_assoc,padX]
  · have Y : descCoeff g D 0 (D+1) = skipY ++ y::ts.map Prod.snd := alignedY f g D k hk
    simp [dest,drainedPackets,pairedPrefixY,packNat,Y,sy,List.reverse_append,List.append_assoc]

end PrimeFieldTapeLedger.ReducedAddTape
