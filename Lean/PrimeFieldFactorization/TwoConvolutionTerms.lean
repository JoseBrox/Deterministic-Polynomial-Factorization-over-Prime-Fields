import PrimeFieldFactorization.ConvolutionAccum
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Advance one physical word head, replacing its old cell (if any). -/
def writeRight (h : WordHead) (b : Bool) : WordHead :=
  ⟨b :: h.past, h.rest.tail⟩

def moveLeft (h : WordHead) : WordHead :=
  match h.past with
  | [] => h
  | b::bs => ⟨bs,b::h.rest⟩

/-- Updates the power and multiplier slots without moving any other head. -/
def selectNextTerm (r : CycleFrame) (pow mul : WordHead) : CycleFrame :=
  let heads := selectRoles r.roles r.tapes
  { r with tapes := issuePhysical r.roles { heads with t1 := pow }, multiplier := mul }

inductive TwoTermState where
  | first (s : DenseAccState)
  | read (r : CycleFrame) (fr : PackedFrame) (out : List Bool)
  | back (r : CycleFrame) (fr : PackedFrame) (out : List Bool)
  | second (s : DenseAccState)
  | bad

/-- The first multiplier's terminal accumulator stays on its actual physical
tape. The next pair is copied from the current packed heads, overwriting the
old power word and extending the exhausted multiplier tape. Each copied pair
marks one cell of the existing scratch ruler, which controls both rewinds. -/
def twoTermTick : TwoTermState → TwoTermState × List Bool
  | .first (.product (.halted r) fr out) =>
    match fr.selector.rest with
    | false::tail => (.read r { fr with selector := fr.selector.advance false tail } out,[])
    | _ => (.bad,[])
  | .first s =>
    let t := denseAccTick s
    (.first t.1,t.2)
  | .read r fr out =>
    let pow := (selectRoles r.roles r.tapes).t1
    match fr.streamX.rest, fr.streamY.rest, pow.rest, r.multiplier.rest with
    | .data x::xs, .data y::ys, _::_, [] =>
      let v := selectNextTerm r (writeRight pow x) (writeRight r.multiplier y)
      (.read { v with left := .done (zeroCell false)::r.left } 
        { fr with streamX := ⟨.data x::fr.streamX.past,xs⟩,
                  streamY := ⟨.data y::fr.streamY.past,ys⟩ } out,[])
    | .sep::xs, .sep::ys, [], [] =>
      (.back r { fr with streamX := ⟨.sep::fr.streamX.past,xs⟩, streamY := ⟨.sep::fr.streamY.past,ys⟩ } out,[])
    | _,_,_,_ => (.bad,[])
  | .back r fr out =>
    match r.left with
    | .done _::ls =>
      let pow := (selectRoles r.roles r.tapes).t1
      let v := selectNextTerm r (moveLeft pow) (moveLeft r.multiplier)
      (.back { v with left := ls } fr out,[])
    | [.start] => (.second (.product (.boundary r) fr out),[])
    | _ => (.bad,[])
  | .second s =>
    let t := denseAccTick s
    (.second t.1,t.2)
  | .bad => (.bad,[])

def consecutiveDone (s : TwoTermState) (pBits : List Bool)
    (afterX afterY : List PackedCell) : Bool :=
  match s with
  | .second (.finished r fr out) =>
    decide (out = pBits ∧ fr.selector.rest = [] ∧ fr.selector.past = [false,false] ∧
      fr.streamX.rest = afterX ∧ fr.streamY.rest = afterY ∧ r.left = [.start] ∧ r.here = [])
  | _ => false

def evenFixture : TwoTermState := .first
  (packedAccInput 2 1 2 [] 1 0 [1] [1] [] [false] [] [] [] [] [] [] [] [])

def oddFixture : TwoTermState := .first
  (packedAccInput 3 4 7 [] 6 5 [3,0] [2,4] [] [false] [] [] [] [] [] [] [] [])

/-- Nonzero live accumulator and a second product that changes it:
1 + 1*0 + 1*1 = 0 in F₂. -/
theorem evenFixture_exact :
    consecutiveDone (execute twoTermTick 198 evenFixture).1 [false,false] [] [] = false ∧
    consecutiveDone (execute twoTermTick 199 evenFixture).1 [false,false] [] [] = true := by
  set_option maxRecDepth 8192 in
  decide

/-- 4 + 6*5 + 3*2 = 5 in F₇. The untouched trailing words stay mounted. -/
theorem oddFixture_exact :
    consecutiveDone (execute twoTermTick 363 oddFixture).1
      [true,false,true] (packNat 3 [0]) (packNat 3 [4]) = false ∧
    consecutiveDone (execute twoTermTick 364 oddFixture).1
      [true,false,true] (packNat 3 [0]) (packNat 3 [4]) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 3000000 in
  decide

/-- At the end of the nine charged handoff transitions, the actual active
accumulator still represents 6, the two copied inputs represent 3 and 2,
and the same selector has consumed both directives. -/
theorem oddFixture_handoff :
    (match (execute twoTermTick 190 oddFixture).1 with
      | .second (.product (.boundary r) fr _) =>
        let t := selectRoles r.roles r.tapes
        decide (represented id t.t0.rest = 6 ∧ represented id t.t1.rest = 3 ∧
          represented id r.multiplier.rest = 2 ∧ fr.selector.past = [false,false])
      | _ => false) = true := by
  set_option maxRecDepth 8192 in
  decide

end PrimeFieldTapeLedger.ReducedAddTape
