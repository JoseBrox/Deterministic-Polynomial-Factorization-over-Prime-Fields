import FactorizationAlgebra.MountedToomFlatResumePorts
import MountedToomFlatResumeDispatchBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatResumePortsFixture

private def site2 : Fin (toomPointCount 3) := ⟨2,by decide⟩
private def sample (j : Fin (toomPointCount 3)) := (![2,30,204,782,2166] : Fin 5 → Nat) j
private def diagramLayout : ToomRoleLayout 3 := Equiv.swap (.inl 0) (.inl 1)

private theorem portsSegment {k : Nat} (s t : FlatResumeDispatch k) (B : Nat)
    (Q : ChargedSegment flatResumeDispatchTick s t [] B) : ChargedSegment flatResumePortTick s t [] B := by
  obtain ⟨n,C,E⟩ := Q
  exact ⟨n,C,(flatResumePortExecute_eq n s).trans E⟩

/-- The actual terminal port-table run has the old clock and the same
five ordered samples, with no stack or unary-depth side effect. -/
theorem actual_terminal_ports :
    ∃ (s : ToomBaseSixParentBoard 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3),
      execute flatResumePortTick 5 (.resume (.readTag d f))=(.readback ⟨.interpolate,s⟩,[]) ∧
      (∀ j, WordBitView (s.bank (s.layout (toomRolePoint j 2))) ⟨[],canonicalBits 62 (sample j)⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) s.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec s.depth [()] := by
  obtain ⟨s,d,f,E,V,Z,D⟩ := ToomFlatResumeDispatchFixture.actual_terminal_five_ticks
  exact ⟨s,d,f,(flatResumePortExecute_eq 5 _).trans E,V,Z,D⟩

/-- The original authenticated site-one return yields the real next
base cutoff with distinct occupied words 17 and 12 on original ports. -/
theorem actual_base_ports :
    ∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (a : ToomRoleLayout 3) (p : ToomPhysicalPorts 3) (t : FlatRoutedChildTrace 3),
      ChargedSegment flatResumePortTick (.resume (.readTag d f)) (.cutoff t.out) []
        (2+(flatRoutedChildPhysicalBudget a site2 p+3)) ∧
      t.out.phase=.issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 31 17⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 31 12⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      ContinuationBitView toomDepthBitCodec t.out.depth [(),()] := by
  obtain ⟨_,d,f,a,p,t,E,_,B,X,Y,V,_,_,D⟩ := ToomFlatResumeDispatchFixture.actual_live_base_issue
  exact ⟨d,f,a,p,t,portsSegment _ _ _ E,B,X,Y,V,D⟩

/-- The genuine width-59 parent and its original restored first result
still produce the distinct above-cutoff branch for words 9 and 11. -/
theorem actual_nonleaf_ports :
    ∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3) (t : FlatRoutedChildTrace 3) (B : Nat),
      ChargedSegment flatResumePortTick (.resume (.readTag d f)) (.cutoff t.out) [] B ∧
      t.out.phase=.issued false ∧ toomBaseSixFromCutoff t.out=none ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 38 9⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 38 11⟩ ∧
      ContinuationBitView toomDepthBitCodec t.out.depth [()] := by
  obtain ⟨_,_,d,f,t,E,_,N,R,L,W,_,D⟩ := ToomFlatResumeDispatchFixture.actual_live_nonleaf_issue
  exact ⟨d,f,t,_,portsSegment _ _ _ E,N,R,L,W,D⟩

/-- A nonidentity selected role has digit false in both cases. The
occupied zero moves both bit heads; blank does not issue a move. -/
theorem occupied_zero_is_not_blank :
    let a := diagramLayout
    let j := flatCutoffSource a
    let ph : FlatResumeControl 3 := .cutoff a (.scan ⟨0,by decide⟩)
    let blank : FlatResumeLane 3 → Bool := fun _ => false
    let zeroDigit : FlatResumeLane 3 → Bool := fun | .inl (v,false) => decide (v=j) | _ => false
    let P := flatResumePlan blank ph
    let Q := flatResumePlan zeroDigit ph
    P.next=.cutoff a (.rewind true) ∧
    Q.next=.cutoff a (.scan ⟨1,by decide⟩) ∧
    flatResumePortInstruction P blank (.inl (j,false))=none ∧
    flatResumePortInstruction Q zeroDigit (.inl (j,false))=some (true,.right) ∧
    flatResumePortInstruction Q zeroDigit (.inl (j,true))=some (false,.right) ∧
    (∀ i, flatResumePortInstruction Q zeroDigit (.inr (.inl i))=none) ∧
    flatResumePortInstruction Q zeroDigit (.inr (.inr ()))=none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl⟩

/-- The request adoption writes one unary marker and does not touch
any ordinary pair or the already saved stack column. -/
theorem depth_request_port :
    let a := diagramLayout
    let tag : ToomRoleTag 3 := ⟨a,site2⟩
    let read : FlatResumeLane 3 → Bool := fun _ => false
    let p := flatResumePlan read (.gates tag .request a)
    p.next=.cutoff a (.scan ⟨0,by decide⟩) ∧
    (∀ j b, flatResumePortInstruction p read (.inl (j,b))=none) ∧
    (∀ j, flatResumePortInstruction p read (.inr (.inl j))=none) ∧
    flatResumePortInstruction p read (.inr (.inr ()))=some (true,.right) := by
  exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,rfl⟩

end ToomFlatResumePortsFixture
