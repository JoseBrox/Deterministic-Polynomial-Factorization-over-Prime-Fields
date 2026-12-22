import FactorizationAlgebra.MountedToomFlatRootRadixBits
import MountedToomFlatRootWidth19BitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootRadixFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false

/-- Only the caller's independent two rails are mounted here; the product
is the earlier theorem's actual occupied/data pair. -/
private def caller (i : Fin 2) : Bool → ContinuationBitTape :=
  if i=0 then wordBitMount ⟨[],ruler⟩ else wordBitMount ⟨[],[]⟩

private theorem padded : paddedWindow 40 bits = bits++[false,false] := by decide

private theorem blankHighBits (s : Bool → ContinuationBitTape)
    (V : WordBitView s ⟨[],bits++[false,false]⟩) :
    (s false).right[38]? = some true ∧ (s true).right[38]? = some false := by
  obtain ⟨w,W,_⟩ := V.right false
  obtain ⟨d,D,_⟩ := V.right true
  rw [W,D]
  rw [List.getElem?_append_left (by decide),List.getElem?_append_left (by decide)]
  constructor <;> decide

/-- The nonidentity root run computes 1029*2049 on its original 38
occupied product cells. The first 40-cell consumer block takes those
same cells, sees the actual blank high end, and makes two occupied
zero pad cells without moving the product head beyond the blank. -/
theorem realRootFirstRadixWindow :
    ∃ (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (out : FlatAttachedRadixState 2 (FlatRootRadixLane 2)),
      WordBitView (done.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      execute (flatAttachedRadixTick (flatRootRadixRole a)) 123 (flatRootRadixEnter done track caller)=(out,[]) ∧
      out.phase = .windowReady ∧
      WordBitView (out.bank (.inl (a (.inl 2)))) ⟨bits.reverse,[]⟩ ∧
      WordBitView (out.bank (.inr 0)) ⟨[],ruler⟩ ∧
      WordBitView (out.bank (.inr 1)) ⟨[],bits++[false,false]⟩ ∧
      (out.bank (.inl (a (.inl 2))) false).current=false ∧
      (out.bank (.inr 1) false).right[38]? = some true ∧
      (out.bank (.inr 1) true).right[38]? = some false ∧
      out.bank (.inl (a (.inl 0)))=done.bank (a (.inl 0)) ∧
      out.bank (.inl (a (.inl 1)))=done.bank (a (.inl 1)) ∧
      ContinuationBitView (toomContinuationCodec 2) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] := by
  obtain ⟨_m,_cut,_prep,_l,_r,_s1,_s2,_term,_seek,_first,done,_b0,_b1,_b2,
    _t0,_t1,_t2,_q0,_q1,_q2,_d0,_d1,_d,_f0,_f1,_f,_bit,_tail,_out,track,
    _Run,_Prep,_L,_R,_A0,_A1,_A2,_V0,_V1,_V2,_Last,_Archive,N,_Num,E,Probe,Stack,_Depth,Product,_Raw,_Leave⟩ :=
    ToomFlatRootWidth19Fixture.realEmptyRootWidth19Product
  have Depth : ContinuationBitView toomDepthBitCodec done.depth [] := by
    rw [E.depth]
    exact N.depth
  obtain ⟨next,out,Next,_Ret,Receipt,S,D,Keep⟩ :=
    mountedToomFlatRootRadixWindow E Stack Depth caller ruler
      (wordBitMount_view _) (wordBitMount_view _)
  have Same : next=track := by
    rw [Probe] at Next
    cases Next
    rfl
  subst next
  have X : WordBitView (out.bank (.inl (a (.inl 2)))) ⟨bits.reverse,[]⟩ := by
    have H := Receipt.product
    change WordBitView (out.bank (.inl (a (.inl 2)))) ⟨(bits.take 40).reverse,bits.drop 40⟩ at H
    simpa only [show bits.take 40=bits by decide,show bits.drop 40=[] by decide] using H
  have W : WordBitView (out.bank (.inr 1)) ⟨[],bits++[false,false]⟩ := by
    have H := Receipt.window
    change WordBitView (out.bank (.inr 1)) ⟨[],paddedWindow 40 bits⟩ at H
    rwa [padded] at H
  obtain ⟨O,Z⟩ := blankHighBits _ W
  exact ⟨done,track,out,Product,Probe,Receipt.physical,Receipt.phase,X,Receipt.rulerRestored,W,
    X.current false,O,Z,Keep _ (by decide),Keep _ (by decide),S,D⟩

end ToomFlatRootRadixFixture
