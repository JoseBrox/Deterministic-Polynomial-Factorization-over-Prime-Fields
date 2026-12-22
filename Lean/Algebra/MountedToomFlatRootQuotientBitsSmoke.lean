import FactorizationAlgebra.MountedToomFlatRootQuotientBits
import MountedToomFlatRootDecodeBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootQuotientFixture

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
private def z := canonicalBits 80 331176200820412122
private def q := canonicalBits 40 301202
private def parked (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => mu | 1 => divisor | 2 => ruler | 3 => outWidth | _ => []⟩

private theorem parkOK : FlatReciprocalFirstParked parked 7 mu divisor ruler outWidth := by
  refine ⟨wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact (canonicalReciprocalCertificate (by decide : 1<7) 40).2

/-- The actual width-19 root's admitted block produces its first
reciprocal product. The quotient comes from those same 80 product
cells, not host arithmetic. Both 40-bit halves genuinely exist; the
full product is still physically present left of the cursor. -/
theorem realRootFirstReciprocalQuotient :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) (entry first : FlatReciprocalFirstState 2)
      (out : FlatAttachedRadixState 2 (FlatRootReciprocalLane 2)),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (start root track)=(admitted,[]) ∧
      flatRootReciprocalFirstEnter admitted parked=some entry ∧
      FlatReciprocalFirstReceipt entry first (paddedWindow 40 bits) mu ∧
      WordBitView (first.schoolbook.bank (.inr 4)) ⟨[],z⟩ ∧
      (z.drop 40).length=40 ∧
      represented id (z.take 40)=1099511025370 ∧
      FlatReciprocalQuotientReceipt first out z ruler ∧
      ChargedSegment flatReciprocalQuotientTick (.shift ⟨.skip,first⟩) (.copy out first.count first.output) [] 247 ∧
      WordBitView (out.bank (.inr 5)) ⟨[],q⟩ ∧
      WordBitView (out.bank (.inr 4)) ⟨z.reverse,[]⟩ ∧
      out.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      WordBitView first.output ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] := by
  obtain ⟨done,track,_w,admitted,Product,_Probe,_Watch,Run,_Mode,_Land,_Count,_Occ,_Bit,Output,_Block,_Source,Stack,Depth⟩ :=
    ToomFlatRootDecodeFixture.realRootFirstReducerAdmission
  let s := start done track
  let b := flatRootRadixRole a
  obtain ⟨u,A⟩ := mountedToomFlatDecodeAdmit b s ruler bits [] [false] rfl (wordBitMount_view _)
    Product (wordBitMount_view _) (wordBitMount_view _)
  have AR : execute (flatDecodeAdmissionTick b) 125 s=(u,[]) := A.physical
  have Run' : execute (flatDecodeAdmissionTick b) 125 s=(admitted,[]) := Run
  have Same : u=admitted := congrArg Prod.fst (AR.symm.trans Run')
  subst u
  obtain ⟨entry,first,E,R,_Ref,O,_Div,W,_Out,Q,_Len,K⟩ :=
    mountedToomFlatReciprocalFirst A parked 7 mu divisor ruler outWidth parkOK rfl ⟨[],[]⟩ Output
  let entry' : FlatReciprocalFirstState 2 :=
    ⟨.first,⟨.seed .left,Sum.elim admitted.scan.bank parked,admitted.scan.stack,admitted.scan.depth⟩,
      admitted.count,admitted.output⟩
  have E' : flatRootReciprocalFirstEnter admitted parked=some entry' := by
    simp only [flatRootReciprocalFirstEnter,A.mode,A.phase,entry']
  have SameEntry : entry=entry' := Option.some.inj (E.symm.trans E')
  subst entry
  have V : flatBaseMixedProduct (paddedWindow ruler.length bits) mu=z := by decide
  have X := R.schoolbook.product
  rw [V] at X
  obtain ⟨out,S⟩ := mountedToomFlatReciprocalQuotient z ruler R.phase X W Q (by decide)
  have Quot := S.quotient
  rw [show paddedWindow ruler.length (z.drop ruler.length)=q by decide] at Quot
  have Old : out.bank (.inl (.inl (a (.inl 2))))=first.schoolbook.bank (.inl (.inl (a (.inl 2)))) := by
    apply S.other
    intro i H
    fin_cases i <;> cases H
  refine ⟨done,track,admitted,entry',first,out,Product,Run,E',R,X,by decide,by decide,S,S.steps,Quot,S.product,
     Old.trans (K _),O,?_,?_⟩
  · rw [S.stack,R.schoolbook.stack]
    exact Stack
  · rw [S.depth,R.schoolbook.depth]
    exact Depth

end ToomFlatRootQuotientFixture
