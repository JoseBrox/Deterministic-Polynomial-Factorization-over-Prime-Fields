import FactorizationAlgebra.MountedToomFlatActiveNonleafPopBits
import MountedToomFlatBasePrefixBitsSmoke

namespace ToomFlatActiveNonleafPopFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

set_option maxHeartbeats 900000 in
/-- The current real arity-three nonleaf does have the correct quotient
on its returned raw output, but only a singleton older stack. Running
the frame reader on that image, without a depth pop, actually rejects;
its raw quotient pair is untouched and there is no parent choice. -/
theorem realArityThreeSingletonFrameReaderRejects :
    ∃ (a : ToomRoleLayout 3) (q : ToomPhysicalPorts 3) (ready : FlatMountedNormalizeState 3)
      (done : ToomBaseSixParentBoard 3) (bad : ToomBaseSixPopFrame 3),
      FlatActiveReclaimReceipt (by decide : 0<3) () [()] a q [.data false] (List.replicate 76 false)
        (canonicalBits 76 27025446726049794) (flatActiveReclaimCap a q (List.replicate 76 false)) ready.board done ∧
      ContinuationBitView (toomContinuationCodec 3) done.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec done.depth [()] ∧
      execute (wordFrameBitTick (toomContinuationCodec 3) (toomFrameBitSelect done.layout)) 5
        ⟨.main (.popChoose (Fin.last _)),done.bank,done.stack⟩=(bad,[]) ∧
      bad.phase=.main .bad ∧
      bad.bank (done.layout (.inl 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (bad.bank (done.layout (.inl 2))) ⟨[],canonicalBits 76 27025446726049794⟩ := by
  obtain ⟨a,_ports,_p,q,_done,_d,_f,_start,_u,_seek,_first,done,ready,_P,_R,_rest,_Prev,_Trace,_E,
    _Complete,_Entry,Reclaim,_Raw,Output,Blank,_Operands,_Stack,_Depth,S,D,_NotCaller⟩ :=
    ToomFlatBasePrefixFixture.sameBankArity3RealReclaimedReturn
  obtain ⟨bad,T,Phase,Keep⟩ := flatActiveNonleafRejectSingleton done Blank S
  refine ⟨a,q,ready,done,bad,Reclaim,S,D,T,Phase,Keep 2,?_⟩
  rw [Keep]
  exact Output

end ToomFlatActiveNonleafPopFixture
