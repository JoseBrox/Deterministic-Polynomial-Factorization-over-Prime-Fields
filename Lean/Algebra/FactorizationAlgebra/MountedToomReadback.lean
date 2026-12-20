import FactorizationAlgebra.MountedToomInterpolation
import FactorizationAlgebra.MountedToomNormalization

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Routing preserves the independently mounted divider ruler and both
blank scratch/output ports while interpolation works. Once ready, the
real numerator head becomes the divider's input without copying it. -/
inductive ToomReadbackState (k : Nat) where
  | interpolate (s : ToomInterpolationState (frozenToomWeights (2*k-1))) (ruler scratch output : WordHead)
  | normalize (s : ExactDivideState (toomFixedDivisor k)) (bank : ToomSampleBank (2*k-1))

private def finishedInterpolation {k : Nat} :
    ToomInterpolationState (frozenToomWeights (2*k-1)) → Bool
  | .ready _ _ => true
  | _ => false

private def beginToomNormalization {k : Nat} (ruler scratch output : WordHead)
    (s : ToomInterpolationState (frozenToomWeights (2*k-1))) : ToomReadbackState k :=
  match s with
  | .ready bank numerator => .normalize (.division ⟨.seek,numerator,scratch⟩ ruler output) bank
  | _ => .interpolate s ruler scratch output

def toomReadbackTick {k : Nat} : ToomReadbackState k → ToomReadbackState k × List Bool
  | .interpolate s ruler scratch output =>
    if finishedInterpolation s then (beginToomNormalization ruler scratch output s,[])
    else let t := toomInterpolationTick _ s; (.interpolate t.1 ruler scratch output,t.2)
  | .normalize s bank =>
    let t := exactDivideTick (toomFixedDivisor_pos k) s
    (.normalize t.1 bank,t.2)

private theorem readyInterpolationIdle {k : Nat} (s : ToomInterpolationState (frozenToomWeights (2*k-1)))
    (h : finishedInterpolation s = true) : toomInterpolationTick _ s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem toomNormalizeLift {k : Nat} (n : Nat)
    (s : ExactDivideState (toomFixedDivisor k)) (bank : ToomSampleBank (2*k-1)) :
    execute toomReadbackTick n (.normalize s bank) =
      let u := execute (exactDivideTick (toomFixedDivisor_pos k)) n s
      (.normalize u.1 bank,u.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,toomReadbackTick,ih]

/-- Initial mounting specification, not a tape preparation algorithm.
The samples, delay rulers, zero accumulator, output-width ruler and
blank output/scratch heads are already in place. -/
def mountedToomReadbackInput (w k : Nat) (ys ds : Fin (2*k-1) → List Bool)
    (outWidth : List Bool) : ToomReadbackState k :=
  .interpolate (mountedToomInterpolationInput (2*k-1) w (2*(w+toomSlack k)) ys ds)
    ⟨[],outWidth⟩ ⟨[],[]⟩ ⟨[],[]⟩

/-- One complete mounted Toom post-multiplication stage. Every stencil
term acts on the same signed accumulator. Once the full mask is reached,
the actual nonnegative numerator is routed into the exact fixed divider.
The proof leaves the bank and rulers rewound, both temporary arithmetic
tapes blank, and the canonical whole product at the output origin. -/
theorem mountedToomReadback (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) (samples delays : Fin (2*k-1) → List Bool)
    (outWidth : List Bool) (hk : 0 < k) (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (outLen : outWidth.length = xs.length+ys.length)
    (sampleLen : ∀ i, (samples i).length ≤ 2*(w+toomSlack k))
    (sampleValue : ∀ i, represented id (samples i) = (toomSamples mulBits w k xs ys)[i.val]?.getD 0)
    (delayLen : ∀ j, (delays j).length = w*j.val)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b) :
    let n := 2*k-1
    let L := toomAccumulatorWidth n w (2*(w+toomSlack k))
    ChargedSegment (toomReadbackTick (k := k))
      (mountedToomReadbackInput w k samples delays outWidth)
      (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outWidth⟩ ⟨[],toomUnsignedLayer mulBits w k xs ys⟩)
        (preparedToomSampleBank samples delays))
      [] (n*n*(2*L+4)+4*L+2*outWidth.length+11) := by
  let n := 2*k-1
  let sampleWidth := 2*(w+toomSlack k)
  let L := toomAccumulatorWidth n w sampleWidth
  let read (i : Nat) : Int := ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat)
  have bound (i : Nat) (hi : i < n) : (read i).natAbs ≤ 2^sampleWidth :=
    (toomSampleValueFits mulBits w k xs ys M i hi).le
  have values (i : Fin n) : (represented id (samples i) : Int) = read i.val := by
    dsimp only [read]
    exact_mod_cast sampleValue i
  obtain ⟨numerator,Len,Value,t,ht,T⟩ := mountedToomInterpolation n w sampleWidth read samples delays
    sampleLen values delayLen bound
  let bank := preparedToomSampleBank samples delays
  let input := mountedToomInterpolationInput n w sampleWidth samples delays
  have D : ChargedSegment toomReadbackTick (mountedToomReadbackInput w k samples delays outWidth)
      (.normalize (exactDivideInput (toomFixedDivisor k) numerator outWidth) bank) [] (t+1) := by
    exact toomChargedRoute (toomInterpolationTick _) toomReadbackTick finishedInterpolation
      (fun s => .interpolate s ⟨[],outWidth⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (beginToomNormalization ⟨[],outWidth⟩ ⟨[],[]⟩ ⟨[],[]⟩) readyInterpolationIdle
      (fun s h => by simp [toomReadbackTick,h])
      (fun s h => by simp [toomReadbackTick,h]) (start := input) T rfl
  have Num := mountedToomFullMaskNumerator mulBits w k xs ys numerator hk hx hy M Value
  obtain ⟨u,hu,U⟩ := mountedToomNormalize mulBits w k xs ys numerator outWidth hk hx hy outLen M Num
  have C : ChargedSegment toomReadbackTick
      (.normalize (exactDivideInput (toomFixedDivisor k) numerator outWidth) bank)
      (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outWidth⟩ ⟨[],toomUnsignedLayer mulBits w k xs ys⟩) bank)
      [] (4*numerator.length+2*outWidth.length+9) := by
    refine ⟨u,hu,?_⟩
    rw [toomNormalizeLift,U]
  obtain ⟨cost,hCost,K⟩ := D.join C
  refine ⟨cost,?_,K⟩
  change cost ≤ n*n*(2*L+4)+4*L+2*outWidth.length+11
  change t ≤ n*n*(2*L+4)+1 at ht
  change numerator.length = L at Len
  omega

end PrimeFieldTapeLedger.ReducedAddTape
