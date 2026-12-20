import PrimeFieldFactorization.CoefficientWorkspaceGrowth
import FactorizationAlgebra.RawBinaryCoefficientQuery

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Count all cells that are live in the active one-query machine. The
append-only common sink is deliberately outside this potential. -/
def coefficientCells : CoefficientState → Nat
  | .align seek l u | .walkY seek l u => wordCells seek+loaderCells l+portCells u
  | .run seek s => wordCells seek+liveCells s
  | .bad => 0

set_option linter.unusedSimpArgs false in
private theorem coefficientGrowth (s : CoefficientState) :
    coefficientCells (coefficientTick s).1 ≤ coefficientCells s+3 := by
  cases s with
  | align seek l u =>
    simp only [coefficientTick]
    split <;> simp_all [coefficientCells,liveCells,accumCells,wordCells,WordHead.advance] <;> omega
  | walkY seek l u =>
    simp only [coefficientTick]
    split <;> simp_all [coefficientCells,loaderCells,packedFrameCells,packedFrame,packetCells] <;> omega
  | run seek s =>
    have H := liveCellGrowth s
    simp [coefficientTick,coefficientCells]
    omega
  | bad => simp [coefficientTick,coefficientCells]

def encoderCells (s : ForwardEncoder) :=
  packetCells s.xIn+packetCells s.yIn+packetCells s.xOut+packetCells s.yOut+s.scratch.length

set_option linter.unusedSimpArgs false in
private theorem encodeGrowth (s : ForwardEncoder) :
    encoderCells (forwardEncoderTick s).1 ≤ encoderCells s+3 := by
  unfold forwardEncoderTick
  split
  all_goals (try split) <;> simp_all [encoderCells,packetCells] <;> omega

def forwardPortsCells (u : ForwardQueryPorts) :=
  wordCells u.seek+loaderCells u.initial+portCells u.scalar

def forwardQueryCells : ForwardQueryState → Nat
  | .prepare e u => encoderCells e+forwardPortsCells u
  | .compute x y q => packetCells x+packetCells y+coefficientCells q

private theorem forwardEnterCells (e : ForwardEncoder) (u : ForwardQueryPorts) :
    forwardQueryCells (startForwardQuery e u) ≤ encoderCells e+forwardPortsCells u := by
  simp [forwardQueryCells,startForwardQuery,coefficientCells,encoderCells,forwardPortsCells,
    loaderCells,packedFrameCells,packedFrame]
  omega

private theorem forwardQueryGrowth (s : ForwardQueryState) :
    forwardQueryCells (forwardQueryTick s).1 ≤ forwardQueryCells s+3 := by
  cases s with
  | prepare e u =>
    simp only [forwardQueryTick]
    split
    · exact Nat.le_trans (forwardEnterCells e u) (by simp [forwardQueryCells])
    · have H := encodeGrowth e
      simp [forwardQueryCells]
      omega
  | compute x y q =>
    have H := coefficientGrowth q
    simp [forwardQueryTick,forwardQueryCells]
    omega

def directiveCells (s : DirectiveHeads) :=
  packetCells s.source+wordCells s.count+wordCells s.seek+wordCells s.select

set_option linter.unusedSimpArgs false in
private theorem directiveGrowth (s : DirectiveHeads) :
    directiveCells (directiveTick s).1 ≤ directiveCells s+3 := by
  unfold directiveTick
  split
  all_goals (try split) <;> (try split) <;> simp_all [directiveCells,packetCells,wordCells,WordHead.advance] <;> omega

def binaryQueryCells : BinaryQueryState → Nat
  | .generate s y u => directiveCells s+packetCells y+portCells u
  | .query c s => wordCells c+forwardQueryCells s

private theorem binaryQueryGrowth (s : BinaryQueryState) :
    binaryQueryCells (binaryQueryTick s).1 ≤ binaryQueryCells s+3 := by
  cases s with
  | generate r y u =>
    simp only [binaryQueryTick]
    split
    · change wordCells r.count +
          forwardQueryCells (.prepare ⟨.copyX,r.source,y,⟨[],[]⟩,⟨[],[]⟩,[]⟩
            ⟨r.seek,⟨.choose,r.select,⟨[],[]⟩,⟨[],[]⟩,[],[],[],[]⟩,u⟩) ≤ _
      simp [binaryQueryCells,forwardQueryCells,forwardPortsCells,encoderCells,loaderCells,
        packedFrameCells,packedFrame,directiveCells,packetCells,wordCells]
      omega
    · have H := directiveGrowth r
      simp [binaryQueryCells]
      omega
  | query c s =>
    have H := forwardQueryGrowth s
    simp [binaryQueryTick,binaryQueryCells]
    omega

def framerCells (s : RawFramer) := wordCells s.input+wordCells s.ruler+packetCells s.output

set_option linter.unusedSimpArgs false in
private theorem rawFramerGrowth (s : RawFramer) :
    framerCells (rawFramerTick s).1 ≤ framerCells s+3 := by
  unfold rawFramerTick
  split
  all_goals (try split) <;> (try split) <;> simp_all [framerCells,packetCells,wordCells,WordHead.advance] <;> omega

def rawQueryCells : RawQueryState → Nat
  | .left s y q z => framerCells s+wordCells y+wordCells q+wordCells z
  | .right s x rawX q z => framerCells s+packetCells x+wordCells rawX+wordCells q+wordCells z
  | .query x y s => wordCells x+wordCells y+binaryQueryCells s

/-- Growth along the whole raw-input controller, including bits executed
inside actual field arithmetic. Head renamings spend no hidden cells. -/
theorem rawQueryCellGrowth (s : RawQueryState) :
    rawQueryCells (rawQueryTick s).1 ≤ rawQueryCells s+3 := by
  cases s with
  | left r y q z =>
    simp only [rawQueryTick]
    split
    · change rawQueryCells (.right ⟨.start,y,r.ruler,⟨[],[]⟩⟩ r.output r.input q z) ≤ _
      simp [rawQueryCells,framerCells,packetCells]
      omega
    · have H := rawFramerGrowth r
      simp [rawQueryCells]
      omega
  | right r x rawX q z =>
    simp only [rawQueryTick]
    split
    · change rawQueryCells (.query rawX r.input
        (.generate ⟨.scan false,x,q,⟨[],[]⟩,⟨[],[]⟩⟩ r.output ⟨r.ruler,z,[],[]⟩)) ≤ _
      simp [rawQueryCells,binaryQueryCells,directiveCells,framerCells,portCells,wordCells]
      omega
    · have H := rawFramerGrowth r
      simp [rawQueryCells]
      omega
  | query x y s =>
    have H := binaryQueryGrowth s
    simp [rawQueryTick,rawQueryCells]
    omega

theorem rawQueryExecutionCells (s : RawQueryState) (k : Nat) :
    rawQueryCells (execute rawQueryTick k s).1 ≤ rawQueryCells s+3*k :=
  executeCellGrowth rawQueryTick rawQueryCells 3 rawQueryCellGrowth s k

end PrimeFieldTapeLedger.ReducedAddTape
