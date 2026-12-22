import FactorizationAlgebra.MountedToomFlatPortRootReturn
import MountedToomFlatPortShallowPrefixSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatPortRootReturnFixture

private theorem hk : 0 < (3 : Nat) := by decide
private theorem H : 1 < (3 : Nat) := by decide
private def i : Fin (toomPointCount 3) := flatOperandFirstPoint hk
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl 0) (.inl 1)).trans
    ((Equiv.swap (.inr (flatFanLoan (.left i))) (toomRolePark 0)).trans
      (Equiv.swap (.inr (flatOperandScratchSlot 3)) (toomRolePark 1)))
private def rootX : List Bool := canonicalBits 20 3 ++ canonicalBits 20 5 ++ canonicalBits 19 1
private def rootY : List Bool := canonicalBits 20 2 ++ canonicalBits 20 7 ++ canonicalBits 19 2
private def rootRuler : List Bool := List.replicate 20 false
private def rootExtent : WordHead := ⟨[],List.replicate (rootX.length+rootY.length) false⟩
private def rootHold : ToomCutoffHold Unit 3 :=
  ⟨((),toomRoleBlankLoans 3),⟨[],rootY⟩,⟨[],[]⟩,layout,[]⟩
private def rootPorts (a : ToomRoleLayout 3) : ToomPhysicalPorts 3 :=
  flatNodeReadyPorts a rootHold rootRuler rootX rootY rootExtent
set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
/-- The original width-59/arity-three terminal board, with its five
distinct actual sibling products, now executes interpolation, division,
physical reclaim and the true empty-root probe. No child is re-issued. -/
theorem actual_arity3_root_egress :
    ∃ (rootReady : FlatOperandBitState 3) (terminal seek first done : ToomBaseSixParentBoard 3)
      (e track : Unit → ContinuationBitTape) (g : ToomBaseSixPopFrame 3)
      (q : ToomPhysicalPorts 3) (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState 3),
      let a := rootReady.layout
      FlatPortFreshRootResult hk () a q 20 rootX rootY e g terminal seek first bit tail out done track ∧
      represented id (bit::tail)=16634246016479234460609006916337664 ∧
      WordBitView (done.bank (a (.inl 2))) ⟨[],canonicalBits 118 2417871238942115698311174⟩ ∧
      WordBitView (done.bank (a (.inl 0))) ⟨[],rootX⟩ ∧
      WordBitView (done.bank (a (.inl 1))) ⟨[],rootY⟩ ∧
      (∀ j, WordBitView (done.bank (a (.inr j))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) done.stack [] ∧
      ContinuationBitView toomDepthBitCodec track [] := by
  obtain ⟨rootReady,parent,terminal,d,e,f,g,q,C,F,_,_,_,_,_,_,_,_,_,_⟩ :=
    ToomFlatPortShallowPrefixFixture.actual_arity3_port_prefix_terminal
  let a := rootReady.layout
  let p₀ := rootPorts a
  let p := flatBasePrefixUpdate a p₀ i
  have P : FlatPortShallowPrefixResult hk H () [] a [] 13 1 4 (by decide) p q d e f g parent terminal C := F
  have Eq : flatNodeReadyPorts a rootHold (List.replicate 20 false) rootX rootY
      (flatFreshNestedExtent rootX rootY)=p₀ := rfl
  have Keep (x : ToomGlobalRole 3) (N : ∀ j : Fin (toomPointCount 3), j.val<1 → x≠flatBasePrefixSlot a j 2) :
      p x=p₀ x := by
    change flatBasePrefixUpdate a p₀ i x=p₀ x
    rw [flatBasePrefixUpdate,ite_eq_right (N i (by decide))]
  have Prior (j : Fin (toomPointCount 3)) (J : j.val<1) :
      p (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p₀ j := by
    have I : j=i := Fin.ext (by change j.val=0;omega)
    subst j
    change flatBasePrefixUpdate a p₀ i _=_
    rw [flatBasePrefixUpdate,ite_eq_left rfl]
  -- The sibling's measured limb width thirteen is not the root's
  -- original width twenty. The produced archive is independent of it.
  have X : rootX.length≤3*20 := by simp [rootX,canonicalBits_length]
  have Y : rootY.length≤3*20 := by simp [rootY,canonicalBits_length]
  obtain ⟨seek,first,bit,tail,out,done,track,R⟩ :=
    mountedToomFlatPortShallowRootReturn rootHold a 20 rootX rootY P
      (by decide) X Y rfl Keep Prior
  have Num := R.numeratorValue
  have ValX : represented id rootX=1099516870659 := rfl
  have ValY : represented id rootY=2199030595586 := rfl
  rw [ValX,ValY] at Num
  have Product : flatBaseMixedProduct rootX rootY=canonicalBits 118 2417871238942115698311174 := rfl
  exact ⟨rootReady,terminal,seek,first,done,e,track,g,q,bit,tail,out,R,Num,Product ▸ R.output,
    R.left,R.right,R.backend.reclaim.blank,R.backend.stack,R.backend.depth⟩

end ToomFlatPortRootReturnFixture
