import FactorizationAlgebra.MountedToomFlatRootReciprocalBits
import MountedToomFlatRootDecodeBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootReciprocalFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false
private def radixCaller (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[],ruler⟩ else wordBitMount ⟨[],[]⟩
private def start (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) :
    FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) :=
  ⟨.choose,flatRootRadixEnter done track radixCaller,wordBitMount ⟨[],[true,false]⟩,wordBitMount ⟨[],[]⟩⟩
private def mu := canonicalBits 40 157073089682
private def divisor := canonicalBits 4 7
private def outWidth := List.replicate 3 false
private def parked (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => mu | 1 => divisor | 2 => ruler | 3 => outWidth | _ => []⟩

private theorem parkOK : FlatReciprocalFirstParked parked 7 mu divisor ruler outWidth := by
  refine ⟨wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact (canonicalReciprocalCertificate (by decide : 1<7) 40).2

/-- The actual width-19 root produced its raw product, the real count
and window admitted the original 40-cell scratch, and that same block
is the left input of the real first reciprocal multiply. Only the
independent reciprocal temporary product receives the 80-bit result. -/
theorem realRootFirstReciprocalProduct :
    ∃ (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) (entry exit : FlatReciprocalFirstState 2),
      WordBitView (done.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (start done track)=(admitted,[]) ∧
      flatRootReciprocalFirstEnter admitted parked=some entry ∧
      WordBitView (entry.schoolbook.bank (.inl (.inr 1))) ⟨[],bits++[false,false]⟩ ∧
      ChargedSegment flatRootReciprocalFirstTick entry exit [] 18979 ∧ exit.phase=.shiftSkip ∧
      WordBitView (exit.schoolbook.bank (.inr 4)) ⟨[],canonicalBits 80 331176200820412122⟩ ∧
      WordBitView (exit.schoolbook.bank (.inl (.inr 1))) ⟨[],bits++[false,false]⟩ ∧
      WordBitView (exit.schoolbook.bank (.inr 0)) ⟨[],mu⟩ ∧
      WordBitView (exit.schoolbook.bank (.inr 5)) ⟨[],[]⟩ ∧
      exit.schoolbook.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      WordBitView exit.output ⟨[],[]⟩ ∧ WordBitView exit.count ⟨[true],[false]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) exit.schoolbook.stack [] ∧
      ContinuationBitView toomDepthBitCodec exit.schoolbook.depth [] := by
  obtain ⟨done,track,_w,admitted,Product,Probe,_Watch,Run,_Mode,_Land,Count,_Occ,_Bit,Output,Block,_Source,Stack,Depth⟩ :=
    ToomFlatRootDecodeFixture.realRootFirstReducerAdmission
  let s := start done track
  let b := flatRootRadixRole a
  obtain ⟨q,A⟩ := mountedToomFlatDecodeAdmit b s ruler bits [] [false] rfl (wordBitMount_view _)
    Product (wordBitMount_view _) (wordBitMount_view _)
  have AR : execute (flatDecodeAdmissionTick b) 125 s=(q,[]) := A.physical
  have Run' : execute (flatDecodeAdmissionTick b) 125 s=(admitted,[]) := Run
  have Same : q=admitted := congrArg Prod.fst (AR.symm.trans Run')
  subst q
  obtain ⟨entry,exit,E,R,_Ref,O,_Div,_Wid,_Out,Q,_Len,K⟩ :=
    mountedToomFlatReciprocalFirst A parked 7 mu divisor ruler outWidth parkOK rfl ⟨[],[]⟩ Output
  let entry' : FlatReciprocalFirstState 2 :=
    ⟨.first,⟨.seed .left,Sum.elim admitted.scan.bank parked,admitted.scan.stack,admitted.scan.depth⟩,
      admitted.count,admitted.output⟩
  have E' : flatRootReciprocalFirstEnter admitted parked=some entry' := by
    simp only [flatRootReciprocalFirstEnter,A.mode,A.phase,entry']
  have SameEntry : entry=entry' := Option.some.inj (E.symm.trans E')
  subst entry
  have Pad : paddedWindow ruler.length bits = bits++[false,false] := by decide
  have V : flatBaseMixedProduct (paddedWindow ruler.length bits) mu=canonicalBits 80 331176200820412122 := by decide
  have P := R.schoolbook.product
  rw [V] at P
  have X := R.schoolbook.left
  rw [Pad] at X
  refine ⟨done,track,admitted,entry',exit,Product,Probe,Run,E',Block,R.steps,R.phase,P,X,R.schoolbook.right,Q,K _,O,
    ?_,?_,?_⟩
  · rw [R.count]
    exact Count
  · rw [R.schoolbook.stack]
    exact Stack
  · rw [R.schoolbook.depth]
    exact Depth

end ToomFlatRootReciprocalFixture
