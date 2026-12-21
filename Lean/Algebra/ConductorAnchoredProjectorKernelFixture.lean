import FactorizationAlgebra.ConductorAnchoredProjector
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

namespace ConductorAnchoredProjectorKernelFixture

open PrimeFieldFactorization ConductorAnchoredProjector CyclotomicReferenceInput
open ConductorInputSite ConductorAdmissibleClass ConductorPrimaryFinish
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private def p : Packet 17 := ⟨2,#v[1,1],#v[0,1],2,32,.higher⟩
private theorem hp : construct 17 3 = some p := by
  have ht : period 17 3 = some 2 := by decide +kernel
  have hf : chooseFactor 17 3 2 = some #v[1,1] := by decide +kernel
  have hpr : Nat.Prime 17 ∧ Nat.Prime 3 ∧ (17 : Nat) ≠ 3 := by decide +kernel
  unfold construct
  have hpm : Nat.maxPowDvdDiv 3 (17^2-1) = (2,32) := by decide +kernel
  have hm : NativeFrobenius.reducedX 2 (monicRead (#v[1,1] : Vector (ZMod 17) 2)) =
      #v[0,1] := by decide +kernel
  rw [ite_eq_left hpr,ht,Option.bind_some,hf,Option.bind_some]
  dsimp only
  rw [hpm,hm]
  rfl
private theorem H : Authentic 3 p := construct_sound 17 3 p hp

private def scalarWord (x : ZMod 17) : Word p := #v[x,0]
private def cls1 : ConductorClassCharacter.Ix 83 := ⟨1,by decide +kernel⟩
private def cls2 : ConductorClassCharacter.Ix 83 := ⟨2,by decide +kernel⟩
private def chiWord : ConductorClassCharacter.Word 83 3 :=
  Vector.cast (by decide +kernel : 3 = ConductorClassCharacter.count 83) #v[0,2,1]

/-- Synthetic Hilbert cubic J³+3J²+1 over F17, using the real chosen
site of discriminant -83 only for the actual class/character indices.
Rows are the literal images J, J^(17²), J^17 in that quotient. -/
private def d : Input p :=
  ⟨83,6,2,![1,0,3],fun b j =>
    scalarWord (if b.val=0 then (![0,1,0] : Fin 3 → ZMod 17) j else
      if b.val=1 then (![11,2,8] : Fin 3 → ZMod 17) j else
      (![3,14,9] : Fin 3 → ZMod 17) j)⟩

theorem actual_site_and_relative_index :
    chooseRoot 83 17 = some 6 ∧ chooseRoute 83 17 6 3 = some .maximalOrder ∧
    ConductorClassCharacter.fromSite 83 17 6 3 = some (cls2,chiWord) ∧
    powerIndex 83 cls2.val p.degree = some cls1.val := by
  decide +kernel

theorem literal_relative_acceptance : relativeFlag H d cls1 = true := by
  decide +kernel

open ConductorClassProjector
open ExactMonic
private def t := hilbertTail H d
private abbrev clsList := List.finRange (ConductorClassCharacter.count d.a)

private def evidence (O : Output p H d) : Nat × Nat × Nat × List (List Nat) × List Nat × List Nat :=
  (O.selected.val,O.relative.val,O.monomial,
    (List.finRange 3).map (fun i => (O.eigenword i).word.toList.map ZMod.val),
    O.scalar.toList.map ZMod.val,O.generator.toList.map ZMod.val)

private def vword : ConductorClassProjector.Word (K p H) 2 :=
  ![⟨#v[14,8]⟩,⟨#v[4,5]⟩,⟨#v[8,16]⟩]

private def cword : K p H := ⟨#v[9,14]⟩
private def out : ConductorPrimaryFinish.Word p := #v[6,15]
private def receipt : Output p H d := ⟨cls2,cls1,chiWord,1,vword,cword.word,out⟩

private theorem projector_zero :
    project t clsList (weights H d chiWord) (actionWords H d) 0 = (ops t).zero := by
  funext j
  fin_cases j <;> decide +kernel

private theorem projector_one :
    project t clsList (weights H d chiWord) (actionWords H d) 1 = vword := by
  funext j
  fin_cases j <;> decide +kernel

private theorem literal_cube_word : wordPow t vword 3 = constantVec (baseOps (K p H)) 3 cword := by
  funext j
  fin_cases j <;> decide +kernel

private theorem accepted_one : checkWord t vword 3 = some cword := by
  apply (checkWord_exact t _ 3 cword).mpr
  refine ⟨?_,literal_cube_word⟩
  intro hv
  have he : vword = (ops t).zero :=
    read_injective t (hv.trans (model t).zero_spec.symm)
  have he0 := congrArg (fun (v : ConductorClassProjector.Word (K p H) 2) => v 0) he
  exact (by decide +kernel : vword 0 ≠ (ops t).zero 0) he0

private theorem full_projection :
    solve t clsList (weights H d chiWord) (actionWords H d) 3 =
      some (1,vword,cword) := by
  have h0 : attempt t clsList (weights H d chiWord) (actionWords H d) 3 0 = none := by
    have hz : (ops t).eq (ops t).zero (ops t).zero = true :=
      ((model t).eq_spec _ _).mpr rfl
    simp [attempt,projector_zero,checkWord,hz]
  have h1 : attempt t clsList (weights H d chiWord) (actionWords H d) 3 1 =
      some (1,vword,cword) := by
    change (checkWord t (project t clsList (weights H d chiWord) (actionWords H d) 1) 3).map
      (fun b => (1,project t clsList (weights H d chiWord) (actionWords H d) 1,b)) = _
    rw [projector_one,accepted_one]
    rfl
  change ([0,1,2].findSome? (attempt t clsList (weights H d chiWord) (actionWords H d) 3)) = _
  simp only [List.findSome?_cons,h0,h1]
  rfl

private theorem finished_result : finish 3 p false cword.word = some out := by
  decide +kernel

theorem literal_word_and_anchor :
    (atSite H d).map evidence = some (2,1,1,[[14,8],[4,5],[8,16]],[9,14],[6,15]) := by
  have hh : atSite H d = some receipt := by
    apply (atSite_exact H d receipt).mpr
    exact ⟨rfl,by decide,actual_site_and_relative_index.2.2.1,actual_site_and_relative_index.2.2.2,
      literal_relative_acceptance,cword,full_projection,rfl,finished_result⟩
  rw [hh]
  rfl

#check actual_site_and_relative_index
#check literal_relative_acceptance
#check literal_word_and_anchor
end ConductorAnchoredProjectorKernelFixture
