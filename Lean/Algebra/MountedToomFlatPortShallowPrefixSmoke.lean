import FactorizationAlgebra.MountedToomFlatPortShallowPrefix
import MountedToomFlatNestedFinishBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatPortShallowPrefixFixture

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
private def site1 : Fin (toomPointCount 3) := ⟨1,by decide⟩
private def studyValue (j : Fin (toomPointCount 3)) := (![6,99,408,1107,2418] : Fin 5 → Nat) j

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
/-- The actual width-59 parent resumes after its width-38 site zero,
uses its genuine site-one operands 9 and 11, and finishes the four
distinct remaining shallow children, preserving slot zero and the
original raw operands. Its received final tag goes into the original
interpolation controller without any extra call or remount. -/
theorem actual_arity3_port_prefix_terminal :
    ∃ (rootReady : FlatOperandBitState 3) (parent final : ToomBaseSixParentBoard 3)
      (d e : Unit → ContinuationBitTape) (f g : ToomBaseSixPopFrame 3)
      (q : ToomPhysicalPorts 3) (C : Nat),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (rootPorts a) i
      FlatPortShallowPrefixResult hk H () [] a [] 13 1 4 (by decide) p q d e f g parent final C ∧
      WordBitView (parent.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 76 6⟩ ∧
      WordBitView (parent.bank (flatBasePrefixSlot a site1 0)) ⟨[],canonicalBits 38 9⟩ ∧
      WordBitView (parent.bank (flatBasePrefixSlot a site1 1)) ⟨[],canonicalBits 38 11⟩ ∧
      (∀ j, WordBitView (final.bank (flatBasePrefixSlot a j 2)) ⟨[],canonicalBits 76 (studyValue j)⟩) ∧
      WordBitView (final.bank (a (.inl 0))) ⟨[],rootX⟩ ∧
      WordBitView (final.bank (a (.inl 1))) ⟨[],rootY⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) final.stack [] ∧
      ContinuationBitView toomDepthBitCodec final.depth [] ∧
      execute flatResumePortTick 5 (.resume (.readTag e g))=(.readback ⟨.interpolate,final⟩,[]) ∧
      FlatBaseReadbackReceipt hk () [] a q [] final := by
  obtain ⟨rootReady,_,_,_,_,_,_,_,d,f,parent,_,R,_,_,_,Tag,Old,_,_,_⟩ :=
    ToomFlatNestedFinishFixture.actual_arity3_normalize_and_outer_return
  let a := rootReady.layout
  let p₀ := rootPorts a
  let p := flatBasePrefixUpdate a p₀ i
  have Same (j : Fin (toomPointCount 3)) (r : Fin 3) (Export : j≠i ∨ r≠2) :
      p (flatBasePrefixSlot a j r)=p₀ (flatBasePrefixSlot a j r) := by
    change flatBasePrefixUpdate a p₀ i _ = _
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i r 2 Export)]
  have Points (j : Fin (toomPointCount 3)) :
      p₀ (flatBasePrefixSlot a j 0)=flatNodeLeftPoints 3 rootRuler rootX j ∧
      p₀ (flatBasePrefixSlot a j 1)=flatLastRightPoints 3 rootRuler rootY j ∧
      p₀ (flatBasePrefixSlot a j 2)=⟨[],[]⟩ :=
    flatFreshNestedSiteWords rootHold a rootRuler rootX rootY rootExtent j
  have Ap (j : Fin (toomPointCount 3)) (J : 1≤j.val) (_ : j.val < 1+4) : flatPortShallowReady a p j 38 := by
    have N : j≠i := by intro E; rw [E] at J; exact (by decide : ¬ (1 ≤ i.val)) J
    obtain ⟨U,V,W⟩ := Points j
    unfold flatPortShallowReady
    rw [Same j 0 (.inl N),Same j 1 (.inl N),Same j 2 (.inl N),U,V,W]
    simp [flatNodeLeftPoints,flatLastRightPoints,flatLaterPointBank,canonicalBits_length,rootRuler,toomPointWidth,toomSlack]
  have Fix : FlatBasePrefixOwned a p [] [] parent := R.outer
  obtain ⟨q,e,g,final,C,F⟩ :=
    mountedToomFlatPortShallowPrefix hk H () [] a [] 13 38 1 4 (by decide) p d f parent Tag Fix Ap
      (by decide) (by decide) (by decide) (by decide)
  have Term := F.terminal (by decide)
  have Lw := Fix.words (flatBasePrefixSlot a site1 0)
  rw [Same site1 0 (.inr (by decide)),(Points site1).1] at Lw
  have Rw := Fix.words (flatBasePrefixSlot a site1 1)
  rw [Same site1 1 (.inr (by decide)),(Points site1).2.1] at Rw
  have Calc (j : Fin (toomPointCount 3)) : flatBasePrefixProduct a p₀ j=⟨[],canonicalBits 76 (studyValue j)⟩ := by
    unfold flatBasePrefixProduct
    rw [(Points j).1,(Points j).2.1]
    fin_cases j <;> rfl
  have Samples (j : Fin (toomPointCount 3)) :
      WordBitView (final.bank (flatBasePrefixSlot a j 2)) ⟨[],canonicalBits 76 (studyValue j)⟩ := by
    have W := F.owner.words (flatBasePrefixSlot a j 2)
    by_cases J : j=i
    · subst j
      have Keep : q (flatBasePrefixSlot a i 2)=p (flatBasePrefixSlot a i 2) := by
        apply F.stable
        intro j L N
        exact flatBasePrefixSlotApart a i j 2 2 (.inl (fun E => by
          rw [← E] at L
          exact (by decide : ¬ (1 ≤ i.val)) L))
      have P0 : p (flatBasePrefixSlot a i 2)=flatBasePrefixProduct a p₀ i := by
        change flatBasePrefixUpdate a p₀ i _=_
        rw [flatBasePrefixUpdate,ite_eq_left rfl]
      rwa [Keep,P0,Calc] at W
    · have J' : 1≤j.val := by
        by_contra N
        exact J (Fin.ext (by change j.val=0;omega))
      have K : j.val < 1+4 := j.isLt
      have Product : flatBasePrefixProduct a p j=flatBasePrefixProduct a p₀ j := by
        unfold flatBasePrefixProduct
        rw [Same j 0 (.inr (by decide)),Same j 1 (.inr (by decide))]
      rwa [F.products j J' K,Product,Calc] at W
  have Raw (r : Fin 3) (j : Fin (toomPointCount 3)) : a (.inl r)≠flatBasePrefixSlot a j 2 := by
    intro E
    cases a.injective E
  have Initial := flatFreshNestedReadbackPorts hk a rootHold rootRuler rootX rootY rootExtent
  have X₀ : p₀ (a (.inl 0))=⟨[],rootX⟩ := Initial.1
  have Y₀ : p₀ (a (.inl 1))=⟨[],rootY⟩ := Initial.2.1
  have RootX := F.owner.words (a (.inl 0))
  have RootY := F.owner.words (a (.inl 1))
  rw [F.stable _ (fun j _ _ => Raw 0 j)] at RootX
  rw [F.stable _ (fun j _ _ => Raw 1 j)] at RootY
  change WordBitView _ (flatBasePrefixUpdate a p₀ i (a (.inl 0))) at RootX
  change WordBitView _ (flatBasePrefixUpdate a p₀ i (a (.inl 1))) at RootY
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 0 i),X₀] at RootX
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 1 i),Y₀] at RootY
  exact ⟨rootReady,parent,final,d,e,f,g,q,C,F,Old,Lw,Rw,Samples,RootX,RootY,
    F.owner.stack,F.owner.depth,Term⟩

end ToomFlatPortShallowPrefixFixture
