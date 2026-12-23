import CSLibReciprocalSeedTransfer

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

local macro "mac_origin " m:ident i:ident : term =>
  pure ⟨Lean.mkIdent ((Lean.Name.num (`_private ++ m.getId) 0) ++ i.getId)⟩

inductive DenseMACPhase where
  | scan (carry borrow : Bool)
  | back (useDiff : Bool)
  | emit (useDiff : Bool)
  | rewind | ready
  deriving DecidableEq, Fintype

private def macNumber : Fin 12 ≃ Fin 6 × Bool :=
  (finProdFinEquiv (m:=6) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def macPort (i : Fin 6) (b : Bool) : Fin 12 := macNumber.symm (i,b)

private def macRead (h : Fin 12 → Bool) (i : Fin 6) : Bool × Bool :=
  (h (macPort i false),h (macPort i true))

private def macRow (h : Fin 12 → Bool)
    (action : Fin 6 → Option (Option Bool × Dir)) : Fin 12 → Bool × Option Dir := fun j =>
  let (i,b) := macNumber j
  match action i with
  | none => (h j,none)
  | some (none,d) => (h j,some d)
  | some (some x,d) => (wordBitCode x b,some d)

private def macMoveFive (d : Dir) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then none else some (none,d)

private def macScan (c : PairBit) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=3 then some (some c.sum,.right)
  else if i=4 then some (some c.diff,.right)
  else macMoveFive .right i

private def macEmit (b : Bool) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then some (some b,.right)
  else if i=3 ∨ i=4 then some (none,.right) else none

private def macResultMove (d : Dir) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then some (none,d) else none

/-- One coefficient of the existing reduced addition, on the mounted product
cursor, old addend and exact-width modulus. The original addColumn and
chooseDiff write/select sum and difference strips. At the modulus fence the
three original cursors return to their starting cells before output. -/
def denseMACCoefficient : FixedBitMultitape DenseMACPhase 12 where
  controlFinite := inferInstance
  transition q h :=
    let rd := macRead h
    let row := macRow h
    match q with
    | .scan carry borrow =>
      if (rd 2).1 then
        if (rd 0).1 && (rd 1).1 then
          let z := addColumn ⟨(rd 0).2,(rd 1).2,(rd 2).2⟩ carry borrow
          some (.scan z.2.1 z.2.2,row (macScan z.1))
        else none
      else some (.back (chooseDiff carry borrow),row (macMoveFive .left))
    | .back diff =>
      if (rd 2).1 then some (.back diff,row (macMoveFive .left))
      else some (.emit diff,row (macMoveFive .right))
    | .emit diff =>
      if (rd 3).1 then
        some (.emit diff,row (macEmit (selected diff ⟨⟨false,false,false⟩,(rd 3).2,(rd 4).2⟩)))
      else some (.rewind,row (macResultMove .left))
    | .rewind =>
      if (rd 5).1 then some (.rewind,row (macResultMove .left))
      else some (.ready,row (macResultMove .right))
    | .ready => none

private def macBank (x y d a b o : WordHead) : Fin 12 → Tape Bool := fun j =>
  let (i,v) := macNumber j
  seedPlace ((![x,y,d,a,b,o] : Fin 6 → WordHead) i) v

private theorem macBankAt (x y d a b o : WordHead) (i : Fin 6) (v : Bool) :
    macBank x y d a b o (macPort i v) = seedPlace ((![x,y,d,a,b,o] : Fin 6 → WordHead) i) v := by
  simp only [macBank,macPort,Equiv.apply_symm_apply]

private def macBlank : WordHead := ⟨[],[]⟩

private def macF7Bits : List Bool :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBits

private def macF7Addend : WordHead := ⟨[],[false,true,true]⟩
private def macF7Divisor : WordHead := ⟨[],[true,true,true]⟩

private def macF7LocalStart : FixedBitMultitape.Config DenseMACPhase 12 :=
  (.scan false false,macBank ⟨[],macF7Bits⟩ macF7Addend macF7Divisor
    macBlank macBlank macBlank)

private theorem macTapeExt (a b : Tape Bool) (H : a.head=b.head)
    (L : a.left=b.left) (R : a.right=b.right) : a=b := by
  cases a; cases b
  cases H; cases L; cases R; rfl

set_option maxHeartbeats 1500000 in
private theorem macF7LocalRun :
    denseMACCoefficient.run 16 macF7LocalStart =
      (.ready,macBank ⟨[],macF7Bits⟩ macF7Addend macF7Divisor
        ⟨[true,true,true],[]⟩ ⟨[false,false,false],[]⟩ ⟨[],[false,false,false]⟩) := by
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j <;> apply macTapeExt <;> try rfl
  all_goals
    apply ListBlank.ext
    intro n
    by_cases H : n<16
    · interval_cases n <;> rfl
    · have P : n=(n-16)+16 := by omega
      generalize n-16=k at P
      subst n
      rfl

private def macF7DenseNumber :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseNumber

private def macF7Product (v : Bool) : Fin 668 :=
  macF7DenseNumber.symm (.inl (.inl 14,v))

private theorem macF7ProductNe : macF7Product false ≠ macF7Product true := by
  intro E
  have C := macF7DenseNumber.symm.injective E
  cases C

private abbrev MacF7Bank := Fin 678 → Tape Bool
private def macF7Number : Fin 678 ≃ Fin 668 ⊕ Fin 10 := (finSumFinEquiv (m:=668) (n:=10)).symm
private def macOld (i : Fin 668) : Fin 678 := macF7Number.symm (.inl i)
private def macExtra (i : Fin 10) : Fin 678 := macF7Number.symm (.inr i)

private def macAddTwo (i : Fin 10) : Fin 12 := ⟨i.val+2,by omega⟩

private def macF7Lanes : ResidentTapeLanes 12 678 where
  address i :=
    if h : i.val≥2 then macExtra ⟨i.val-2,by omega⟩
    else if i=0 then macOld (macF7Product false) else macOld (macF7Product true)
  select j :=
    match macF7Number j with
    | .inl i =>
      if i=macF7Product false then some 0
      else if i=macF7Product true then some 1 else none
    | .inr i => some (macAddTwo i)
  selected := by
    intro i
    by_cases H : i.val≥2
    · simp [H,macExtra,macAddTwo]
    · have C : i=0 ∨ i=1 := by
        have K : i.val=0 ∨ i.val=1 := by omega
        rcases K with K|K <;> first | exact Or.inl (Fin.ext K) | exact Or.inr (Fin.ext K)
      rcases C with rfl|rfl
      · simp [macOld]
      · simp [macOld,Ne.symm macF7ProductNe]
  exactSelect := by
    intro j i E
    rw [←macF7Number.symm_apply_apply j]
    cases C : macF7Number j with
    | inl z =>
      simp only [C] at E
      split at E
      · rename_i F
        simp only [Option.some.injEq] at E
        subst i z
        rfl
      · split at E
        · rename_i F
          simp only [Option.some.injEq] at E
          subst i z
          rfl
        · contradiction
    | inr z =>
      simp only [C,Option.some.injEq] at E
      subst i
      have K : (macAddTwo z).val≥2 := by simp [macAddTwo]
      simp only [K,dite_true]
      congr 2

private def macOldLanes : ResidentTapeLanes 668 678 where
  address := macOld
  select j := match macF7Number j with | .inl i => some i | .inr _ => none
  selected i := by simp [macOld]
  exactSelect j i E := by
    rw [←macF7Number.symm_apply_apply j]
    cases h : macF7Number j <;> simp only [h,reduceCtorEq,Option.some.injEq] at E
    subst i
    rfl

private theorem macLanesProduct (v : Bool) :
    macF7Lanes.address (macPort 0 v)=macOld (macF7Product v) := by
  cases v <;> rfl

private def macDenseCore : FixedBitMultitape (DenseInvokePhase (ResidentControl 2 (by decide))) 668 :=
  (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCore)
    2 (by decide) (by decide)

private abbrev MacCore := DenseInvokePhase (ResidentControl 2 (by decide))

private def macGate : MacCore → Option DenseMACPhase
  | .compute (.inr (.inr (.correction (.ready _)))) => some (.scan false false)
  | _ => none

private def macF7Extra (i : Fin 10) : Tape Bool :=
  macBank macBlank macF7Addend macF7Divisor macBlank macBlank macBlank (macAddTwo i)

private theorem macF7Extra_eq (i : Fin 10) : macF7Extra i=macF7LocalStart.2 (macAddTwo i) := by
  fin_cases i <;> rfl

private def macMountF7 (bank : Fin 668 → Tape Bool) : MacF7Bank := fun j =>
  match macF7Number j with
  | .inl i => bank i
  | .inr i => macF7Extra i

/-- The optional source-side composition. The original controller runs
as-is; its actual residue-ready stop issues a single stationary gate.
The old bank injects at startup. The old addend and exact scalar modulus,
and three blank pairs, are allocated with it; no computed product is
loaded or passed as an argument to the runtime. -/
def f7DenseMACPrefix :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    (residentTapeMachine macOldLanes macDenseCore)
    (residentTapeMachine macF7Lanes denseMACCoefficient) macGate

private def macF7Initial : FixedBitMultitape.Config (MacCore ⊕ DenseMACPhase) 678 :=
  (.inl (.pack (.left .choose)),
    macMountF7 (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseBank))

private theorem macGateOnOutput {hk : 0<2} {s : FixedBitMultitape.Config (ResidentControl 2 hk) 668}
    {old : ToomFixedBatchState 2 660 hk}
    (P : s.1=(residentConfig (.reciprocal old)).1)
    (V : (toomFixedBatchOutput
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldCorrection)
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldNumber)
      old).isSome=true) :
    macGate (.compute s.1)=some (.scan false false) := by
  rw [P]
  rcases old with ⟨q,t⟩
  cases q with
  | correction p => cases p <;> first | contradiction | rfl
  | _ => contradiction

private theorem macF7Attach (s : FixedBitMultitape.Config MacCore 668) (u : MacF7Bank)
    (Q : residentTapeView macOldLanes (.scan false false,u)=
      (DenseMACPhase.scan false false,s.2))
    (Pair : ∀ v, s.2 (macF7Product v)=seedPlace ⟨[],macF7Bits⟩ v)
    (Extra : ∀ i, u (macExtra i)=macF7LocalStart.2 (macAddTwo i)) :
    residentTapeView macF7Lanes (.scan false false,u)=macF7LocalStart := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases H : i.val≥2
  · let j : Fin 10 := ⟨i.val-2,by omega⟩
    change u ((macF7Lanes).address i)=macF7LocalStart.2 i
    rw [show macF7Lanes.address i=macExtra j from dite_eq_left H,Extra j]
    have U : macAddTwo j=i := Fin.ext (by change i.val-2+2=i.val; omega)
    rw [U]
  · have C : i=macPort 0 false ∨ i=macPort 0 true := by
      have K : i.val=0 ∨ i.val=1 := by omega
      rcases K with K|K <;> first | exact Or.inl (Fin.ext K) | exact Or.inr (Fin.ext K)
    have one (v : Bool) : u (macF7Lanes.address (macPort 0 v))=macF7LocalStart.2 (macPort 0 v) := by
      rw [macLanesProduct]
      rw [show u (macOld (macF7Product v))=s.2 (macF7Product v) from congrFun (congrArg Prod.snd Q) _,
        Pair v]
      change _=macBank _ _ _ _ _ _ (macPort 0 v)
      rw [macBankAt]
      rfl
    rcases C with rfl|rfl
    · exact one false
    · exact one true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Actual source-side F7 continuation before serialization. The only
additional 17 rows are a stationary handoff plus 16 exact add/rewind
rows on the literal old residue pair, reading its first coefficient.
The old product and addend cursors are restored; the separate result
is three occupied zero digits (1+6 mod 7). The two scratch strips are
not claimed cleared. There is no full MAC register or remainder ABI. -/
theorem actual_f7_dense_mac_prefix :
    ∃ (j : Nat) (u out : MacF7Bank),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget) ∧
      f7DenseMACPrefix.run (j+1) macF7Initial=(.inr (.scan false false),u) ∧
      f7DenseMACPrefix.run (j+17) macF7Initial=(.inr .ready,out) ∧
      (∀ v, out (macOld (macF7Product v))=seedPlace ⟨[],macF7Bits⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 1 v))=seedPlace ⟨[],[false,true,true]⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 5 v))=seedPlace ⟨[],[false,false,false]⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 2 v))=seedPlace macF7Divisor v) ∧
      (∀ i, macF7Lanes.select i=none → out i=u i) ∧
      represented id [false,false,false] = ((1 : ZMod 7)+6).val := by
  obtain ⟨s,old,word,_,Runs,_,_,View,_,Pair,Word,Output,_⟩ := actual_f7_dense_resident_correction
  obtain ⟨ticks,Bound,Run⟩ := Runs
  let z : FixedBitMultitape.Config MacCore 668 := (.compute s.1,s.2)
  let start : FixedBitMultitape.Config MacCore 668 :=
    (.pack (.left .choose),
      mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseBank)
  have Reach : macDenseCore.run ticks start=z := by
    have T := denseInvokeMultitape_run macF7DenseNumber
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseLeft)
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseRight)
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseResidentMachine)
        (by decide) (by decide))
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldEntry) (by decide)).1
      start ticks
    exact T.trans (congrArg Prod.fst Run)
  have Seen := congrArg Option.isSome Output
  have Stop : macDenseCore.step z=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCoreReady)
      2 (by decide) (by decide) s old View Seen
  let M := residentTapeMachine macOldLanes macDenseCore
  let N := residentTapeMachine macF7Lanes denseMACCoefficient
  let a : FixedBitMultitape.Config MacCore 678 := (start.1,macMountF7 start.2)
  let t := M.run ticks a
  have Init : residentTapeView macOldLanes a=start := by
    refine Prod.ext rfl (funext fun i => ?_)
    change macMountF7 start.2 (macOld i)=_
    simp [macMountF7,macOld]
  obtain ⟨Old,Keep⟩ := residentTapeRun macOldLanes macDenseCore a ticks
  change residentTapeView macOldLanes t=macDenseCore.run ticks (residentTapeView macOldLanes a) at Old
  rw [Init,Reach] at Old
  have TS : M.step t=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      macOldLanes macDenseCore t (Old.symm ▸ Stop)
  obtain ⟨j,J,H⟩ := M.runToHalt_of_run a ticks TS
  have Exact : M.runToHalt j a=some (j,t) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M a t ticks j H
  have Gate : macGate t.1=some (.scan false false) := by
    rw [show t.1=z.1 from congrArg Prod.fst Old]
    exact macGateOnOutput (congrArg Prod.fst View) Seen
  have Prefix : f7DenseMACPrefix.run (j+1) macF7Initial=(.inr (.scan false false),t.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      M N macGate a t (.scan false false) j Exact Gate
  have P (v : Bool) : z.2 (macF7Product v)=seedPlace ⟨[],macF7Bits⟩ v := by
    exact (Pair v).trans (toomStandardWordTape_eq Word v)
  have E (i : Fin 10) : t.2 (macExtra i)=macF7LocalStart.2 (macAddTwo i) := by
    rw [Keep (macExtra i) (by simp [macOldLanes,macExtra])]
    change macMountF7 start.2 (macExtra i)=_
    simpa [macMountF7,macExtra] using macF7Extra_eq i
  have Attach := macF7Attach z t.2 (by
    exact Prod.ext rfl (congrArg (fun q : FixedBitMultitape.Config MacCore 668 => q.2) Old)) P E
  let b : FixedBitMultitape.Config DenseMACPhase 678 := (.scan false false,t.2)
  let out := N.run 16 b
  obtain ⟨Projected,Preserved⟩ := residentTapeRun macF7Lanes denseMACCoefficient b 16
  rw [Attach,macF7LocalRun] at Projected
  have Whole : f7DenseMACPrefix.run (j+17) macF7Initial=(.inr out.1,out.2) := by
    rw [show j+17=j+1+16 by omega,FixedBitMultitape.run_add,Prefix]
    exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      M N macGate b 16
  refine ⟨j,t.2,out.2,J.trans Bound,Prefix,?_,?_,?_,?_,?_,Preserved,by decide⟩
  · rw [Whole,show out.1=.ready from congrArg Prod.fst Projected]
  · intro v
    rw [←macLanesProduct]
    exact (congrFun (congrArg Prod.snd Projected) (macPort 0 v)).trans (by change macBank _ _ _ _ _ _ (macPort 0 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 1 v)).trans (by change macBank _ _ _ _ _ _ (macPort 1 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 5 v)).trans (by change macBank _ _ _ _ _ _ (macPort 5 v)=_; rw [macBankAt]; rfl)

  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 2 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 2 v)=_; rw [macBankAt]; rfl)

/-- The sixteen local rows do not include stuttering. -/
theorem actual_f7_dense_mac_local_clock :
    (denseMACCoefficient.runToHalt 16 macF7LocalStart).map Prod.fst=some 16 := by
  rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
