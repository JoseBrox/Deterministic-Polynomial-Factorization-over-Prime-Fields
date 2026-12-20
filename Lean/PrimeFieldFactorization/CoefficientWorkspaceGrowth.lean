import PrimeFieldFactorization.LiveConvolutionLoop

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Count the represented cells of a physical Boolean or packet tape.
These are proof-only projections and are not read by the controllers. -/
def wordCells (w : WordHead) := w.past.length+w.rest.length
def packetCells (w : PackedHead) := w.past.length+w.rest.length
def workCells (w : Heads) := w.left.length+w.here.length+w.outPast.length
def threeCells (w : ThreeTapes) := wordCells w.t0+wordCells w.t1+wordCells w.t2
def frameCells (w : CycleFrame) :=
  threeCells w.tapes+wordCells w.modulus+wordCells w.multiplier+w.left.length+w.here.length

private theorem roleCells (q : TapeRoles) (w : ThreeTapes) :
    threeCells (selectRoles q w) = threeCells w := by
  cases q <;> simp only [selectRoles,threeCells] <;> omega
private theorem issueCells (q : TapeRoles) (w : ThreeTapes) :
    threeCells (issuePhysical q w) = threeCells w := by
  cases q <;> simp only [issuePhysical,threeCells] <;> omega

private theorem leftCells (s : Heads) (q : Mode) : workCells (leftOf s q) = workCells s := by
  cases s with
  | mk mode left here out => cases left <;> simp [leftOf,workCells] <;> omega

set_option linter.unusedSimpArgs false in
private theorem arithmeticGrowth (s : Heads) : workCells (tick s).1 ≤ workCells s+1 := by
  unfold tick
  split <;> simp only [Prod.fst,leftCells] <;> simp_all [workCells] <;> omega

private def mountedCells (s : Mounted) := wordCells s.x+wordCells s.y+wordCells s.p+workCells s.work
private def bitCells (s : BitBlock) := wordCells s.reader+mountedCells s.adder
private def handoffCells (s : Handoff) :=
  wordCells s.acc+wordCells s.power+wordCells s.modWord+s.left.length+s.here.length
private def doubleCells (s : DoubleMount) := wordCells s.source+wordCells s.modulus+workCells s.work
private def routeCells (s : DoubleRoute) := wordCells s.power+wordCells s.modulus+s.left.length+s.here.length

set_option linter.unusedSimpArgs false in
private theorem mountedGrowth (s : Mounted) : mountedCells (mountedTick s).1 ≤ mountedCells s+1 := by
  unfold mountedTick
  split
  · split <;> simp_all [mountedCells,wordCells,WordHead.advance,workCells,leftOf] <;>
      first | omega | split <;> simp_all [workCells] <;> omega
  · split <;> simp only [Prod.fst,mountedCells,leftCells] <;> simp_all [workCells] <;> omega
  · have H := arithmeticGrowth s.work
    simp [mountedCells]
    omega
  · simp

private theorem gatedGrowth (b : Bool) (s : Mounted) :
    mountedCells (gatedTick b s).1 ≤ mountedCells s+1 := by
  unfold gatedTick
  split
  · simp_all [mountedCells,wordCells,WordHead.advance,workCells]
    omega
  · exact mountedGrowth s

set_option linter.unusedSimpArgs false in
private theorem bitGrowth (s : BitBlock) :
    bitCells (bitTick s).1 ≤ bitCells s+1 := by
  unfold bitTick
  split
  · split <;> simp_all [bitCells,wordCells,WordHead.advance] <;> omega
  · rename_i b _
    have H := gatedGrowth b s.adder
    simp [bitCells]
    omega

set_option linter.unusedSimpArgs false in
private theorem handoffGrowth (s : Handoff) :
    handoffCells (handoffTick s).1 ≤ handoffCells s := by
  unfold handoffTick
  split
  all_goals (try split) <;> simp_all [handoffCells,wordCells] <;> omega

set_option linter.unusedSimpArgs false in
private theorem doubleGrowth (s : DoubleMount) :
    doubleCells (doubleTick s).1 ≤ doubleCells s+1 := by
  unfold doubleTick
  split
  · split <;> simp_all [doubleCells,wordCells,WordHead.advance,workCells,leftOf] <;>
      first | omega | split <;> simp_all [workCells] <;> omega
  · split <;> simp only [Prod.fst,doubleCells,leftCells] <;> simp_all [workCells] <;> omega
  · have H := arithmeticGrowth s.work
    simp [doubleCells]
    omega
  · simp

set_option linter.unusedSimpArgs false in
private theorem routeGrowth (s : DoubleRoute) :
    routeCells (doubleRouteTick s).1 ≤ routeCells s := by
  unfold doubleRouteTick
  split
  all_goals (try split) <;> simp_all [routeCells,wordCells] <;> omega

/-- Additive potential on the same six physical heads in their different
finite-control roles. In particular the logical double-operand ghost view
is never counted as a second physical tape. -/
def multiplierCells : MultiplierState → Nat
  | .boundary r | .halted r => frameCells r
  | .accumulate _ s => bitCells s
  | .accBack _ s old bit => handoffCells s+wordCells old+wordCells bit
  | .double _ s acc bit => doubleCells s+wordCells acc+wordCells bit
  | .powerBack _ s old acc bit => routeCells s+wordCells old+wordCells acc+wordCells bit

/-- Any arithmetic transition increases represented live workspace by at
most one actual cell. No unfunded writes at role changes. -/
theorem multiplierCellGrowth (s : MultiplierState) :
    multiplierCells (multiplierTick s).1 ≤ multiplierCells s+1 := by
  cases s with
  | boundary r =>
    simp only [multiplierTick]
    split
    · simp [multiplierCells]
    · have R := roleCells r.roles r.tapes
      simp only [multiplierCells,framedBitView,bitCells,mountedCells,frameCells,workCells]
      unfold threeCells at R
      simp [wordCells,threeCells] at R ⊢
      omega
  | accumulate q s =>
    simp only [multiplierTick]
    split
    · simp [multiplierCells,bitCells,mountedCells,handoffCells,handoffFrom,workCells,wordCells]
      omega
    · have H := bitGrowth s
      simpa only [multiplierCells] using H
  | accBack q s old bit =>
    simp only [multiplierTick]
    split
    · simp [multiplierCells,handoffCells,handoffDouble,doubleCells,wordCells,workCells]
      omega
    · have H := handoffGrowth s
      simp [multiplierCells]
      omega
  | double q s acc bit =>
    simp only [multiplierTick]
    split
    · simp [multiplierCells,doubleCells,routeCells,routeDouble,workCells,wordCells]
      omega
    · have H := doubleGrowth s
      simp [multiplierCells]
      omega
  | powerBack q s old acc bit =>
    simp only [multiplierTick]
    split
    · simp only [multiplierCells,commitCycle,frameCells,routeCells]
      rw [issueCells]
      simp only [threeCells]
      omega
    · have H := routeGrowth s
      simp [multiplierCells]
      omega
  | halted r => simp [multiplierTick,multiplierCells]

def packedFrameCells (s : PackedFrame) :=
  wordCells s.selector+packetCells s.streamX+packetCells s.streamY

def loaderCells (s : PairLoader) :=
  packedFrameCells (packedFrame s)+s.xPast.length+s.yPast.length+s.rulerLeft.length+s.rulerHere.length

def portCells (s : AccPorts) :=
  wordCells s.modulus+wordCells s.accumulator+s.arithmeticPast.length+s.returnPast.length

set_option linter.unusedSimpArgs false in
/-- Per-transition capacity for actual packed dispatch, including its rewind ruler. -/
theorem loaderCellGrowth (s : PairLoader) :
    loaderCells (pairLoadTick s).1 ≤ loaderCells s+3 := by
  unfold pairLoadTick
  split
  · split <;> simp_all [loaderCells,packedFrameCells,packedFrame,wordCells,WordHead.advance] <;> omega
  · split <;>
      simp_all [loaderCells,packedFrameCells,packedFrame,packetCells] <;>
      first | omega | (split <;> simp_all <;> omega)
  · simp
  · simp

def accumCells : DenseAccState → Nat
  | .loading s u => loaderCells s+portCells u
  | .rewind s fr u => routeCells s+packedFrameCells fr+portCells u
  | .product s fr out => multiplierCells s+packedFrameCells fr+out.length
  | .extract r fr out | .finished r fr out => frameCells r+packedFrameCells fr+out.length

private theorem issueAccCells (r : CycleFrame) (h : WordHead)
    (H : wordCells h = wordCells (selectRoles r.roles r.tapes).t0) :
    frameCells (issueAcc r h) = frameCells r := by
  simp only [issueAcc,frameCells]
  rw [issueCells]
  simp only [threeCells,H]
  have C := roleCells r.roles r.tapes
  unfold threeCells at C
  omega

set_option linter.unusedSimpArgs false in
private theorem extractGrowth (r : CycleFrame) (fr : PackedFrame) (out : List Bool) :
    accumCells (denseAccTick (.extract r fr out)).1 ≤ accumCells (.extract r fr out)+1 := by
  cases h : (selectRoles r.roles r.tapes).t0.rest with
  | nil => simp [denseAccTick,scalarIOTick,h,accumCells]
  | cons b bs =>
    have H : wordCells ((selectRoles r.roles r.tapes).t0.advance b bs) =
        wordCells (selectRoles r.roles r.tapes).t0 := by
      simp [wordCells,WordHead.advance,h]
      omega
    simp [denseAccTick,scalarIOTick,h,accumCells,issueAccCells r _ H]
    omega

theorem accumulationCellGrowth (s : DenseAccState) :
    accumCells (denseAccTick s).1 ≤ accumCells s+3 := by
  cases s with
  | loading s u =>
    simp only [denseAccTick]
    split
    · simp [accumCells,routeCells,pairRemount,loaderCells,wordCells]
      omega
    · have H := loaderCellGrowth s
      simp [accumCells]; omega
  | rewind s fr u =>
    simp only [denseAccTick]
    split
    · simp [accumCells,multiplierCells,beginAccum,frameCells,threeCells,routeCells,portCells,wordCells]
      omega
    · have H := routeGrowth s
      simp [accumCells]; omega
  | product s fr out =>
    simp only [denseAccTick]
    split
    · cases s <;> simp [productAccReturn,accumCells,multiplierCells]
    · have H := multiplierCellGrowth s
      simp [accumCells]; omega
  | extract r fr out => exact Nat.le_trans (extractGrowth r fr out) (by omega)
  | finished r fr out => simp [denseAccTick,accumCells]

/-- The extra buffer for reading/rewinding the next operand uses the same
mounted arithmetic frame and selector, not another copy of the input. -/
def liveCells : TwoTermState → Nat
  | .first s | .second s => accumCells s
  | .read r fr out | .back r fr out => frameCells r+packedFrameCells fr+out.length
  | .bad => 0

private theorem writeCapacity (h : WordHead) (v : Bool) : wordCells (writeRight h v) ≤ wordCells h+1 := by
  cases h with
  | mk past rest => cases rest <;> simp [wordCells,writeRight] <;> omega

private theorem moveCapacity (h : WordHead) : wordCells (moveLeft h) = wordCells h := by
  cases h with
  | mk past rest => cases past <;> simp [wordCells,moveLeft] <;> omega

private theorem stageCapacity (r : CycleFrame) (pow mul : WordHead) (l : List Cell) :
    frameCells (stageFrame r pow mul l) =
      wordCells (selectRoles r.roles r.tapes).t0+wordCells pow+wordCells (selectRoles r.roles r.tapes).t2+
      wordCells r.modulus+wordCells mul+l.length+r.here.length := by
  simp only [stageFrame,selectNextTerm,frameCells]
  rw [issueCells]
  rfl

set_option linter.unusedSimpArgs false in
private theorem readGrowth (r : CycleFrame) (fr : PackedFrame) (out : List Bool) :
    liveCells (twoTermTick (.read r fr out)).1 ≤ liveCells (.read r fr out)+3 := by
  simp only [twoTermTick]
  split
  · have R := roleCells r.roles r.tapes
    unfold threeCells at R
    simp only [liveCells,frameCells,selectNextTerm]
    rw [issueCells]
    simp_all [threeCells,packedFrameCells,packetCells,wordCells,writeRight]
    omega
  · simp_all [liveCells,packedFrameCells,packetCells]
    omega
  · simp [liveCells]

set_option linter.unusedSimpArgs false in
private theorem backGrowth (r : CycleFrame) (fr : PackedFrame) (out : List Bool) :
    liveCells (twoTermTick (.back r fr out)).1 ≤ liveCells (.back r fr out)+3 := by
  simp only [twoTermTick]
  split
  · have R := roleCells r.roles r.tapes
    unfold threeCells at R
    simp only [liveCells,frameCells,selectNextTerm]
    rw [issueCells]
    simp_all [threeCells,moveCapacity]
    omega
  · simp [liveCells,accumCells,multiplierCells]
  · simp [liveCells]

set_option linter.unusedSimpArgs false in
theorem liveCellGrowth (s : TwoTermState) :
    liveCells (liveConvolutionTick s).1 ≤ liveCells s+3 := by
  cases s with
  | first a =>
    cases a with
    | loading l u =>
      simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.loading l u)
    | rewind l fr u =>
      simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.rewind l fr u)
    | extract l fr u =>
      simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.extract l fr u)
    | finished l fr u =>
      simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.finished l fr u)
    | product r fr out =>
      cases r with
      | halted r =>
        simp only [liveConvolutionTick]
        split
        · simp [liveCells,accumCells,multiplierCells]
        · simp only [twoTermTick]
          split <;> simp_all [liveCells,accumCells,multiplierCells,packedFrameCells,wordCells,WordHead.advance] <;> omega
      | boundary r =>
        simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.product (.boundary r) fr out)
      | accumulate q r =>
        simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.product (.accumulate q r) fr out)
      | accBack q r u b =>
        simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.product (.accBack q r u b) fr out)
      | double q r a b =>
        simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.product (.double q r a b) fr out)
      | powerBack q r u a b =>
        simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth (.product (.powerBack q r u a b) fr out)
  | second a => simpa only [liveConvolutionTick,twoTermTick,liveCells] using accumulationCellGrowth a
  | read r fr out => simpa only [liveConvolutionTick] using readGrowth r fr out
  | back r fr out =>
    have H := backGrowth r fr out
    have X (t : TwoTermState × List Bool) : liveCells (handoffExit .first t).1 = liveCells t.1 := by
      rcases t with ⟨t,z⟩
      cases t <;> rfl
    simpa only [liveConvolutionTick,X] using H
  | bad => simp [liveConvolutionTick,twoTermTick,liveCells]

/-- Meta-level composition of additive live-cell potentials along actual
local transitions. There is no clock tape serving this induction. -/
theorem executeCellGrowth {S : Type} (tick : S → S × List Bool) (cells : S → Nat) (c : Nat)
    (step : ∀ s, cells (tick s).1 ≤ cells s+c) (s : S) (k : Nat) :
    cells (execute tick k s).1 ≤ cells s+c*k := by
  induction k generalizing s with
  | zero => simp [execute]
  | succ k ih =>
    rw [execute.eq_2]
    have H := ih (tick s).1
    have G := step s
    rw [Nat.mul_succ]
    dsimp only
    omega

end PrimeFieldTapeLedger.ReducedAddTape
