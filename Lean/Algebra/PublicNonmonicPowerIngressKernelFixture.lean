import FactorizationAlgebra.NumberedPowerReturn
import FactorizationAlgebra.NumberedOccupiedOverwrite
import FactorizationAlgebra.PublicPowerRawReturn
import FactorizationAlgebra.PublicHigherNormalizeRows
import FactorizationAlgebra.PublicNonmonicPowerIngress
import PrimeFieldFactorization.RadixOutputWindow

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicPowerIngress hiding tick

namespace PublicNonmonicPowerIngressKernelFixture

private def raw7 : List Bool := [true,true,false,false,true,false]
private def exponent7 : List Bool := [false,true,false,true]
private def kept7 : Preserved :=
  ⟨⟨⟨raw7.reverse,[]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,
    ⟨[],packet [true,true,false,false]++packet [false,true,false,false]⟩,
    ⟨[],exponent7.reverse⟩⟩

set_option maxRecDepth 8192 in
/-- Raw F7 2X+3 is sent to the original power controller with the
actual restored p=7 ruler, base 2, physical one/zero, and MSB exponent 5. -/
theorem ready7 :
    execute PublicNonmonicPowerIngress.tick 150 (fromRaw 7 raw7) =
      (.powering kept7
        (.scan (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] [])
          ⟨[],[false,true,false,false]⟩ ⟨[],exponent7⟩),[]) := rfl

/-- Run that exact real F7 continuation. The live result is 4, not a
precomputed answer or an inverse callback. -/
theorem inverse7 :
    ∃ t ≤ 150+ResultReissue.powerBudget 4 exponent7, ∃ r out,
      execute PublicNonmonicPowerIngress.tick t (fromRaw 7 raw7) =
        (.powering kept7 (.done r ⟨[],[false,true,false,false]⟩ ⟨exponent7.reverse,[]⟩),out) ∧
      represented id (selectRoles r.roles r.tapes).t0.rest = 4 := by
  obtain ⟨r,out,_,hV,k,hk,E⟩ :=
    ResultReissue.square_and_multiply .abc 4 7 2 [] [] [] [] [] [] [] exponent7
      (by decide) (by decide) (by decide)
  refine ⟨150+k,by omega,r,out,?_,hV⟩
  rw [execute_add,ready7]
  change (let z := execute PublicNonmonicPowerIngress.tick k (State.powering kept7 (.scan (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] []) ⟨[],[false,true,false,false]⟩ ⟨[],exponent7⟩)); (z.1,[]++z.2)) = _
  rw [powerLift]
  change (let z := execute ResultReissue.powerTick k (.scan (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] []) ⟨[],canonicalBits 4 2⟩ ⟨[],exponent7⟩); (State.powering kept7 z.1,[]++z.2)) = _
  rw [E]
  rfl

private def raw17 : List Bool := [true,true,false,false,false, false,true,false,false,false]
private def exponent17 : List Bool := [false,false,true,true,true,true]

set_option maxRecDepth 8192 in
/-- Real propagated borrow past three zero cells in the mounted F17
modulus. The same packed source restores and the MSB exponent is 15. -/
theorem borrow17 :
    execute PublicNonmonicPowerIngress.tick 200 (fromRaw 17 raw17) =
      (.powering ⟨⟨⟨raw17.reverse,[]⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,
        ⟨[],packet [true,true,false,false,false,false]++packet [false,true,false,false,false,false]⟩,
        ⟨[],exponent17.reverse⟩⟩
        (.scan (cycleFrameAt .abc 6 1 0 17 [] [] [] [] [] [])
          ⟨[],[false,true,false,false,false,false]⟩ ⟨[],exponent17⟩),[]) := rfl

set_option maxRecDepth 8192 in
/-- F2's only nonzero leading scalar is one. The actual prior monic
output is untouched and the added inverse workstations stay blank. -/
theorem bypass2 :
    execute PublicNonmonicPowerIngress.tick 150 (fromRaw 2 [true,true]) =
      (.input (.linear ⟨.ready,⟨[true,true],[]⟩,⟨[],packet [true,false]++packet [true,false]⟩,
        ⟨[],[false,true]⟩,⟨[],[true]⟩,
        ⟨[],[.data true,.data true,.data false,.sep,.data true,.sep,.data true,.sep,.data false,
          .data true,.sep,.data true,.data false,.sep,.data true,.data false,.sep]⟩⟩) blank,[]) := rfl


private def base7 : WordHead := ⟨[],[false,true,false,false]⟩
private def exp7after : WordHead := ⟨[false],[true,false,true]⟩
private def firstSquare7 : ResultReissue.Work :=
  (execute ResultReissue.tick 10
    (ResultReissue.begin .square (cycleFrameAt .abc 4 1 0 7 [] [] [] [] [] []) base7)).1

set_option maxRecDepth 8192 in
/-- Reach the first square from the same raw ingress, then take the
issued right word without scanning the old multiplier history. -/
theorem first_square_right7 :
    execute PublicNonmonicPowerIngress.tick 161 (fromRaw 7 raw7) =
      (.powering kept7 (.prepare firstSquare7 false exp7after),[]) ∧
    ResultReissue.powerTick (.prepare firstSquare7 false exp7after) =
      (.multiply (.boundary (ResultReissue.issue firstSquare7)) false base7 exp7after,[]) ∧
    execute radixWindowTick 10
      ⟨.copy,(ResultReissue.issue firstSquare7).multiplier,
        firstSquare7.modulus,⟨[],[]⟩⟩ =
      (⟨.ready,⟨[false,false,false,true],[]⟩,
        ⟨[],[true,true,true,false]⟩,⟨[],[true,false,false,false]⟩⟩,[]) := by
  refine ⟨?_,rfl,rfl⟩
  rw [show 161 = 150+11 by decide,execute_add,ready7]
  simp only [powerLift,List.nil_append]
  rfl


set_option maxRecDepth 8192 in
/-- The selected left word of that same reached square is copied onto
a raw scratch head, and the original left cursor is restored. -/
theorem first_square_left7 :
    let r := ResultReissue.issue firstSquare7
    let l := (selectRoles r.roles r.tapes).t1
    execute radixLoanTick 10 ⟨.copy,l,r.modulus,⟨[],[]⟩⟩ =
      (⟨.ready,l,r.modulus,⟨[],[true,false,false,false]⟩⟩,[]) ∧
    execute radixLoanTick 6
      ⟨.copy,⟨[true,false,true],[false,true]⟩,⟨[],[true,false]⟩,⟨[],[]⟩⟩ =
      (⟨.ready,⟨[true,false,true],[false,true]⟩,⟨[],[true,false]⟩,⟨[],[false,true]⟩⟩,[]) :=
  ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- The issued F7 square's zero slot is already occupied. Given the
four-bit residue of 1 in the reducer's output slot, the raw return
step writes it to that destination and rewinds without consuming the
residue or scanning either older history. This does not run the reducer. -/
theorem first_square_raw_write7 :
    let r := ResultReissue.issue firstSquare7
    let dest := (selectRoles r.roles r.tapes).t0
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    execute PublicHigherNormalizeRows.rawOverwriteTick 10 ⟨.copy,res,r.modulus,dest⟩ =
      (⟨.ready,res,r.modulus,⟨dest.past,res.rest⟩⟩,[]) ∧
    execute PublicHigherNormalizeRows.rawOverwriteTick 6
      ⟨.copy,⟨[true,false],[false,true,false]⟩,⟨[],[false,false]⟩,
        ⟨[false,true],[true,false,true]⟩⟩ =
      (⟨.ready,⟨[true,false],[false,true,false]⟩,⟨[],[false,false]⟩,
        ⟨[false,true],[false,true,true]⟩⟩,[]) := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Starting with the actual issued F7 square and its consumed reader,
an already supplied residue overwrites the occupied destination and
re-enters the original scan, with one paid admission row. -/
theorem first_square_raw_resume7 :
    let r := ResultReissue.issue firstSquare7
    let dest := (selectRoles r.roles r.tapes).t0
    let spent : WordHead := ⟨[false,false,false,true],[]⟩
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    let ret := PublicNonmonicLinearOutput.restore
      {PublicNonmonicLinearOutput.parked r with multiplier := spent} ⟨dest.past,res.rest⟩ r.left
    execute PublicPowerRawReturn.tick 13
      (.overwrite kept7 r spent base7 exp7after false ⟨.copy,res,r.modulus,dest⟩) =
      (.publicPower (.powering kept7 (.scan ret base7 exp7after)),[]) := rfl

set_option maxRecDepth 8192 in
/-- After only the first right-loan move the next digit is zero but
occupied; it cannot admit the public continuation. -/
theorem first_square_unspent_stalls7 :
    let r := ResultReissue.issue firstSquare7
    let partSpent := (execute radixWindowTick 1
      ⟨.copy,r.multiplier,firstSquare7.modulus,⟨[],[]⟩⟩).1.product
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    let q := PublicPowerRawReturn.State.overwrite kept7 r partSpent base7 exp7after false
      ⟨.ready,res,r.modulus,res⟩
    partSpent.rest = [false,false,false] ∧ PublicPowerRawReturn.tick q = (q,[]) := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- The issued F7 square's real occupied destination and four-cell
ruler accept a supplied residue in the same ten standard-tape rows. -/
theorem first_square_numbered_write7 :
    let r := ResultReissue.issue firstSquare7
    let dest := (selectRoles r.roles r.tapes).t0
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    NumberedOccupiedOverwrite.machine.runToHalt 10
        (NumberedOccupiedOverwrite.copyCfg res dest r.modulus) =
      some (10,NumberedOccupiedOverwrite.readyCfg res ⟨dest.past,res.rest⟩ r.modulus) := by
  exact NumberedOccupiedOverwrite.mountedOverwrite [true,true,true,false] [true,false,false,false]
    [false,false,false,false] [] [] [] [] rfl rfl

private def initialSix (N : ℕ) (hN : 6 ≤ N) : NumberedOccupiedOverwrite.LaneSelection N where
  address := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun z : Fin N => z.val) h)⟩
  select := fun i => if h : i.val < 6 then some ⟨i.val,h⟩ else none
  exactSelect := by
    intro i j
    split_ifs with h
    · simp only [Option.some.injEq,Fin.ext_iff]
      rfl
    · constructor
      · intro h'; contradiction
      · intro h'
        have e : i.val = j.val := congrArg Fin.val h'
        omega

private def resumeLanes : NumberedOccupiedOverwrite.LaneSelection 8 := initialSix 8 (by decide)

private def withReader (s : FixedBitMultitape.Config (Fin 3) 6) (reader : WordHead) :
    FixedBitMultitape.Config (Fin 3) 8 :=
  (s.1,fun i => match resumeLanes.select i with
    | some j => s.2 j
    | none => prepackedWordTape reader.past reader.rest (decide (i = 7)))

private theorem withReader_project (s : FixedBitMultitape.Config (Fin 3) 6) (reader : WordHead) :
    NumberedOccupiedOverwrite.project resumeLanes (withReader s reader) = s := by
  obtain ⟨q,ts⟩ := s
  change (q,_) = (q,ts)
  congr 1
  funext j
  have H := (resumeLanes.exactSelect (resumeLanes.address j) j).2 rfl
  change (match resumeLanes.select (resumeLanes.address j) with
    | some k => ts k | none => _) = ts j
  rw [H]

set_option maxRecDepth 8192 in
/-- The actual F7 right-loan result is already consumed. Its two
parked reader tapes survive the ten numbered writeback rows and
three stationary return rows. The supplied residue is not computed
here, and the earlier loan is not a numbered-machine claim. -/
theorem first_square_numbered_resume7 :
    let r := ResultReissue.issue firstSquare7
    let dest := (selectRoles r.roles r.tapes).t0
    let spent := (execute radixWindowTick 10
      ⟨.copy,r.multiplier,firstSquare7.modulus,⟨[],[]⟩⟩).1.product
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    let acc : WordHead := ⟨dest.past,res.rest⟩
    let s := withReader (NumberedOccupiedOverwrite.copyCfg res dest r.modulus) spent
    let ret := PublicNonmonicLinearOutput.restore
      {PublicNonmonicLinearOutput.parked r with multiplier := spent} acc r.left
    ∃ t,
      (NumberedPowerReturn.machine resumeLanes 6 false).runToHalt 13
        (NumberedPowerReturn.writing s) = some (13,NumberedPowerReturn.stopped false t.2) ∧
      NumberedOccupiedOverwrite.project resumeLanes t =
        NumberedOccupiedOverwrite.readyCfg res acc r.modulus ∧
      t.2 6 = s.2 6 ∧ t.2 7 = s.2 7 ∧
      execute PublicNonmonicPowerIngress.tick 2
        (.powering kept7 (.multiply (.boundary ret) false base7 exp7after)) =
          (.powering kept7 (.scan ret base7 exp7after),[]) := by
  dsimp only
  have hSpent := congrArg (fun z : RadixWindow × List Bool => z.1.product) first_square_right7.2.2
  have hEmpty : (execute radixWindowTick 10
    ⟨.copy,(ResultReissue.issue firstSquare7).multiplier,firstSquare7.modulus,⟨[],[]⟩⟩).1.product.rest = [] :=
    congrArg WordHead.rest hSpent
  have hOcc (word : WordHead) (h : word.rest = []) :
      ((withReader (NumberedOccupiedOverwrite.copyCfg
        ⟨[],[true,false,false,false]⟩
        (selectRoles (ResultReissue.issue firstSquare7).roles (ResultReissue.issue firstSquare7).tapes).t0
        (ResultReissue.issue firstSquare7).modulus) word).2 6).head = false := by
    obtain ⟨p,rs⟩ := word
    change rs = [] at h
    subst rs
    rfl
  obtain ⟨t,hRun,hResult,hOff⟩ := NumberedPowerReturn.mountedReturn resumeLanes 6 false _
    [true,true,true,false] [true,false,false,false] [false,false,false,false] [] [] [] []
    (by decide) (by decide) (withReader_project ..) (by decide) (hOcc _ hEmpty)
  exact ⟨t,hRun,hResult,hOff 6 (by decide),hOff 7 (by decide),
    PublicPowerWrittenResume.resume_written_public kept7 _ _ _ _ _ false hEmpty⟩

set_option maxRecDepth 8192 in
/-- One step of the actual right loan leaves an occupied zero, not
a blank. Neither the data bit nor a ready tag can admit it. -/
theorem first_square_numbered_unspent7 :
    let r := ResultReissue.issue firstSquare7
    let spent := (execute radixWindowTick 1
      ⟨.copy,r.multiplier,firstSquare7.modulus,⟨[],[]⟩⟩).1.product
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    let s := withReader (NumberedOccupiedOverwrite.readyCfg res res r.modulus) spent
    (s.2 7).head = false ∧
      (NumberedPowerReturn.machine resumeLanes 6 false).step (NumberedPowerReturn.writing s) = none :=
  ⟨rfl,NumberedPowerReturn.ready_occupied_stops resumeLanes 6 false _ rfl⟩

private def scanLanes : NumberedOccupiedOverwrite.LaneSelection 10 := initialSix 10 (by decide)

private def expPair : Bool ↪ Fin 10 where
  toFun := fun v => if v then 9 else 8
  inj' := by intro a b; cases a <;> cases b <;> decide

private def withExponent (s : FixedBitMultitape.Config (Fin 3) 8) (e : WordHead) :
    FixedBitMultitape.Config (Fin 3) 10 :=
  (s.1,fun i => if h : i.val < 8 then s.2 ⟨i.val,h⟩
    else prepackedWordTape e.past e.rest (decide (i = 9)))

private theorem withExponent_project (s : FixedBitMultitape.Config (Fin 3) 8) (e : WordHead) :
    NumberedOccupiedOverwrite.project scanLanes (withExponent s e) =
      NumberedOccupiedOverwrite.project resumeLanes s := by
  obtain ⟨q,ts⟩ := s
  change (q,_) = (q,_)
  congr 1
  funext j
  change (if h : j.val < 8 then ts ⟨j.val,h⟩ else _) = ts (resumeLanes.address j)
  rw [dite_eq_left (by omega : j.val < 8)]
  rfl

set_option maxRecDepth 8192 in
/-- On the same supplied-residue return fixture, one additional
numbered row consumes exactly the first exponent bit. The exponent
pair was parked at entry, and the previous thirteen rows are not
replayed or charged twice. Preparation itself has not yet run. -/
theorem first_square_numbered_next_scan7 :
    let r := ResultReissue.issue firstSquare7
    let dest := (selectRoles r.roles r.tapes).t0
    let spent := (execute radixWindowTick 10
      ⟨.copy,r.multiplier,firstSquare7.modulus,⟨[],[]⟩⟩).1.product
    let res : WordHead := ⟨[],[true,false,false,false]⟩
    let acc : WordHead := ⟨dest.past,res.rest⟩
    let s := withExponent (withReader (NumberedOccupiedOverwrite.copyCfg res dest r.modulus) spent)
      exp7after
    let ret := PublicNonmonicLinearOutput.restore
      {PublicNonmonicLinearOutput.parked r with multiplier := spent} acc r.left
    ∃ t,
      (NumberedPowerReturn.scanMachine scanLanes 6 false expPair).runToHalt 14
        (NumberedPowerReturn.scanLift (NumberedPowerReturn.writing s)) =
      some (14,(.inr (some true),NumberedPowerReturn.scanTapes expPair t.2)) ∧
      NumberedOccupiedOverwrite.project scanLanes t =
        NumberedOccupiedOverwrite.readyCfg res acc r.modulus ∧
      (∀ v, NumberedPowerReturn.scanTapes expPair t.2 (expPair v) =
        prepackedWordTape [true,false] [false,true] v) ∧
      NumberedPowerReturn.scanTapes expPair t.2 6 = s.2 6 ∧
      NumberedPowerReturn.scanTapes expPair t.2 7 = s.2 7 ∧
      ResultReissue.powerTick (.scan ret base7 exp7after) =
        (.prepare (ResultReissue.begin .square ret base7) true ⟨[true,false],[false,true]⟩,[]) := by
  dsimp only
  have hSpent := congrArg (fun z : RadixWindow × List Bool => z.1.product) first_square_right7.2.2
  rw [hSpent]
  let r := ResultReissue.issue firstSquare7
  let dest := (selectRoles r.roles r.tapes).t0
  let res : WordHead := ⟨[],[true,false,false,false]⟩
  let spent : WordHead := ⟨[false,false,false,true],[]⟩
  let before := withExponent (withReader (NumberedOccupiedOverwrite.copyCfg res dest r.modulus) spent)
    exp7after
  have hProj : NumberedOccupiedOverwrite.project scanLanes before =
      NumberedOccupiedOverwrite.copyCfg res dest r.modulus := by
    simp only [before,withExponent_project,withReader_project]
  obtain ⟨t,hRun,hResult,hOff⟩ := NumberedPowerReturn.mountedReturn scanLanes 6 false before
    [true,true,true,false] [true,false,false,false] [false,false,false,false] [] [] [] []
    (by decide) (by decide) hProj (by decide) rfl
  have hPair (v : Bool) : t.2 (expPair v) = prepackedWordTape [false] [true,false,true] v := by
    rw [hOff _ (by cases v <;> decide)]
    cases v <;> rfl
  refine ⟨t,NumberedPowerReturn.append_scan_occupied scanLanes 6 expPair 13 _ t.2
    [false] [false,true] true hRun hPair,hResult,?_,?_,?_,rfl⟩
  · exact NumberedPowerReturn.scanTapes_track expPair t.2 [false] [false,true] true hPair
  · rw [NumberedPowerReturn.scanTapes_off _ _ _ (by decide),hOff 6 (by decide)]
  · rw [NumberedPowerReturn.scanTapes_off _ _ _ (by decide),hOff 7 (by decide)]

end PublicNonmonicPowerIngressKernelFixture
