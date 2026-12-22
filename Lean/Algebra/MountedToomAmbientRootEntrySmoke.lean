import FactorizationAlgebra.MountedToomAmbientRootEntry

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomAmbientRootEntryFixture

private abbrev Lane := Fin 2 ⊕ ToomGlobalRole 3

private def wires : ToomAmbientWires 3 Lane :=
  ⟨⟨Sum.inr,fun _ _ H => Sum.inr.inj H⟩,Sum.elim (fun _ => none) some,fun _ => rfl,by
    intro j i H
    cases j with
    | inl => contradiction
    | inr j => exact congrArg Sum.inr (Option.some.inj H)⟩

private def a : ToomRoleLayout 3 := Equiv.swap (.inl 0) (.inl 2)

private def callers (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[true,false],[false,true]⟩ else wordBitMount ⟨[false],[true,false,false]⟩

private def seedBank (x y : List Bool) (j : ToomGlobalRole 3) : BaseBitPair :=
  match a.symm j with
  | .inl r => wordBitMount ⟨[],(![x,y,[]] : Fin 3 → List Bool) r⟩
  | .inr _ => wordBitMount ⟨[],[]⟩

private def seed (x y : List Bool) : ToomAmbientRootState 3 Lane :=
  ⟨.enter,a,Sum.elim callers (seedBank x y),
    continuationBitMount (toomContinuationCodec 3) [],continuationBitMount toomDepthBitCodec []⟩

private theorem seedInput (x y : List Bool) : ToomAmbientRootInput wires (seed x y) x y := by
  refine ⟨rfl,?_,?_,?_,?_,continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  · change WordBitView (seedBank x y (a (.inl 0))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · change WordBitView (seedBank x y (a (.inl 1))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · change WordBitView (seedBank x y (a (.inl 2))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · intro j
    change WordBitView (seedBank x y (a (.inr j))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _

private def x : List Bool := canonicalBits 59 1099516870659
private def y : List Bool := canonicalBits 7 18

set_option maxHeartbeats 1300000 in
/-- Unequal occupied widths enter the real nonleaf fan, on a
nonidentity role layout with caller data attached to the same bank.
The new width ruler counts the original 59-bit long operand; the
result-extent ruler accounts for both original inputs (66 cells). -/
theorem actual_ambient_59_by_7_fan :
    ∃ out, ToomAmbientFanIngress (by decide : 0<3) wires (seed x y) out x y 20 ∧
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) (seed x y) out [] 368 ∧
      toomAmbientRootFan wires out=some ⟨.scan,a,(toomAmbientRootRead wires out).bank,
        (seed x y).stack,(seed x y).depth⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawLimbRole a))) ⟨[],List.replicate 20 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨w,out,R,E⟩ := mountedToomAmbientRootFanIngress (by decide : 0<3) (seedInput x y) (by decide)
  have L := R.lo
  have H := R.hi
  rw [show x.length=59 by exact canonicalBits_length 59 _] at L H
  have W : w=20 := by omega
  subst w
  have C : toomAmbientRootFanBudget 3 x.length y.length=368 := by decide
  exact ⟨out,R,C ▸ R.physical,E,R.raw 0,R.raw 1,R.raw 2,R.raw 3,
    R.held _ (by intro i; fin_cases i <;> decide),fun j => R.other (.inl j) (fun _ H => by cases H)⟩

/-- Occupied internal zeros in the short input are measured as
digits, with a true base seed on the same physical pair selection. -/
theorem actual_ambient_short_base :
    let a₀ := canonicalBits 5 19
    let a₁ := canonicalBits 3 5
    ∃ out, ToomAmbientBaseIngress (by decide : 0<3) wires (seed a₀ a₁) out a₀ a₁ ∧
      (toomAmbientRootBase wires out).isSome=true ∧
      out.bank (wires.wire (a (.inl 1)))=(seed a₀ a₁).bank (wires.wire (a (.inl 1))) ∧
      out.bank (Sum.inl 1)=(seed a₀ a₁).bank (Sum.inl 1) := by
  intro a₀ a₁
  obtain ⟨out,B,Q⟩ := mountedToomAmbientRootBaseIngress (by decide : 0<3) (seedInput a₀ a₁) (by decide)
  exact ⟨out,B,by rw [Q]; rfl,B.held _ (by decide),B.other _ (fun _ H => by cases H)⟩

end ToomAmbientRootEntryFixture
