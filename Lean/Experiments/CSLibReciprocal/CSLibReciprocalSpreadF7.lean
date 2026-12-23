import CSLibReciprocalSpread
import FactorizationAlgebra.PackedFieldProduct

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

private abbrev F7SpreadLane := ToomGlobalRole 2 ⊕ Fin 4

private def f7SpreadWires : ToomAmbientWires 2 F7SpreadLane :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,Sum.elim some (fun _ => none),fun _ => rfl,by
    rintro (a|a) i E
    · exact congrArg Sum.inl (Option.some.inj E)
    · contradiction⟩

private def f7SpreadPorts : Fin 4 ↪ F7SpreadLane :=
  ⟨![.inl (.inl 2),.inr 0,.inr 1,.inr 2],by
    intro i j E
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7SpreadLeft := canonicalBits 14 (6+5*128)
private def f7SpreadRight := canonicalBits 14 (6+2*128)
private def f7SpreadRuler := List.replicate 7 false
private def f7SpreadCount := List.replicate 3 true
private def f7SpreadSeed := canonicalBits 7 18
private def f7RawProduct := packFixedBlocks 7 [36,42,10,0]
private def f7WideProduct := packFixedBlocks 14 [36,42,10]

private def f7SpreadInitial : ToomAmbientRootState 2 F7SpreadLane :=
  ⟨.enter,Equiv.refl _,fun j => wordBitMount ⟨[],match j with
    | .inl (.inl i) => (![f7SpreadLeft,f7SpreadRight,[]] : Fin 3 → List Bool) i
    | .inl (.inr _) => []
    | .inr i => (![f7SpreadRuler,[],f7SpreadCount,f7SpreadSeed] : Fin 4 → List Bool) i⟩,
    continuationBitMount (toomContinuationCodec 2) [],continuationBitMount toomDepthBitCodec []⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 450000 in
/-- The actual Toom root computes the packed F7 inputs 646 and 262
on their once-mounted operand pairs. Its exact physical 28-bit product
(including seven occupied high zeros) is the narrow spread source.
The same numbered board receives the 42-bit wide word, with the
original raw/count rewound and the initially parked seed untouched. -/
theorem actual_f7_spread_at_product_egress {n : Nat}
    (number : Fin n ≃ ToomFixedScheduleAddr 2 F7SpreadLane) :
    ∃ (out : ToomAmbientRootState 2 F7SpreadLane) (ticks : Nat) (s : Fin 4 → BaseBitPair),
      ToomFullAmbientBaseRoot (by decide : 0<2) (by decide : 1<2) f7SpreadWires
        f7SpreadLeft f7SpreadRight f7SpreadInitial out ∧
      ticks≤179 ∧ (f7RawProduct.drop 21)=List.replicate 7 false ∧
      let start := spreadProductStart number out
      let t := execute (spreadProductFixedTick number f7SpreadPorts) ticks start
      t.1.1=.ready ∧ t.2=[] ∧
      (∀ i v, t.1.2 (number.symm (.inl (f7SpreadPorts i,v)))=toomStandardBitTape (s i v)) ∧
      WordBitView (s 0) ⟨[],f7RawProduct⟩ ∧ WordBitView (s 1) ⟨[],f7SpreadRuler⟩ ∧
      WordBitView (s 2) ⟨[],f7WideProduct⟩ ∧ WordBitView (s 3) ⟨[],f7SpreadCount⟩ ∧
      ∀ v, t.1.2 (number.symm (.inl ((.inr 3 : F7SpreadLane),v))) =
        toomStandardBitTape (wordBitMount ⟨[],f7SpreadSeed⟩ v) := by
  have I : ToomAmbientRootInput f7SpreadWires f7SpreadInitial f7SpreadLeft f7SpreadRight :=
    ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,fun _ => wordBitMount_view _,
      continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  obtain ⟨out,F⟩ := mountedToomFullAmbientBaseRoot (by decide : 0<2) (by decide : 1<2) I (by decide)
  have Keep (j : Fin 4) : out.bank (.inr j)=f7SpreadInitial.bank (.inr j) :=
    F.other _ (by intro i E; cases E)
  have RawWitness : flatBaseMixedProduct f7SpreadLeft f7SpreadRight=f7RawProduct := by decide
  have R : WordBitView (out.bank (f7SpreadPorts 0)) ⟨[],f7RawProduct⟩ := RawWitness ▸ F.product
  have W : WordBitView (out.bank (f7SpreadPorts 1)) ⟨[],f7SpreadRuler⟩ :=
    (Keep 0).symm ▸ wordBitMount_view _
  have X : WordBitView (out.bank (f7SpreadPorts 2)) ⟨[],[]⟩ :=
    (Keep 1).symm ▸ wordBitMount_view _
  have N : WordBitView (out.bank (f7SpreadPorts 3)) ⟨[],List.replicate 3 true⟩ :=
    (Keep 2).symm ▸ wordBitMount_view _
  obtain ⟨ticks,s,L,Done,Quiet,View,Raw,Ruler,Wide,Count,Parked⟩ :=
    mountedSpreadProductSlots number f7SpreadPorts f7SpreadWires (Equiv.refl _) out
      f7RawProduct f7SpreadRuler 3 rfl F.port R W X N
  have E : spreadProductWords f7SpreadRuler.length 3 f7RawProduct=f7WideProduct := by decide
  rw [E] at Wide
  refine ⟨out,ticks,s,F,L,by decide,Done,Quiet,View,Raw,Ruler,Wide,Count,?_⟩
  intro v
  have A : spreadParked (k:=2) f7SpreadPorts (.inl ((.inr 3 : F7SpreadLane),v)) := by
    intro i
    fin_cases i <;> decide
  rw [Parked _ A]
  simp only [spreadProductStart,Equiv.apply_symm_apply]
  rw [Keep 3]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
