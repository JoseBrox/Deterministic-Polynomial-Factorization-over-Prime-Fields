import FactorizationAlgebra.ConductorHilbertCaller
import Mathlib.Tactic.NormNum.Prime

namespace ConductorHilbertCallerKernelFixture
open PrimeFieldFactorization
open ConductorHilbertCaller CyclotomicReferenceInput ConductorInputSite

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private instance : Fact (Nat.Prime 13859) := ⟨by norm_num⟩

private def p : Packet 13859 := ⟨2,#v[1,1],#v[0,1],2,21341320,.higher⟩

/-- Literal cubic J³ + 2J² + 1 in the base field.
It tests the actual route and arithmetic, not H₀ provenance. -/
private def input : HilbertInput 13859 := ⟨23,5223,2,![1,0,2],false⟩

/-- Avoid reducing a many-thousand-step search in the kernel: the
two roots of the actual input equation are exactly 5223 and 8637. -/
private theorem least : chooseRoot 23 13859 = some 5223 := by
  apply (chooseRoot_first _ _ _).mpr
  refine ⟨by decide +kernel,?_⟩
  intro v hv
  cases h : rootFlag 23 13859 v with
  | false => rfl
  | true =>
    exfalso
    rw [rootFlag,decide_eq_true_eq] at h
    obtain ⟨hvp,hq,_⟩ := h
    change (v : ZMod 13859)^2 + (-(1 : ZMod 13859)*v+6) = 0 at hq
    have hAdd : (5223 : ZMod 13859)+8637 = 1 := by decide
    have hMul : (5223 : ZMod 13859)*8637 = 6 := by decide
    have hf : ((v : ZMod 13859)-5223)*((v : ZMod 13859)-8637) = 0 := by
      calc
        _ = (v : ZMod 13859)^2 - ((5223 : ZMod 13859)+8637)*v +
              (5223 : ZMod 13859)*8637 := by ring
        _ = 0 := by rw [hAdd,hMul]; linear_combination hq
    rcases mul_eq_zero.mp hf with h | h
    · have he := congrArg ZMod.val (sub_eq_zero.mp h)
      have he0 : (5223 : ZMod 13859).val = 5223 := by decide
      have hh : v = 5223 := by simpa [ZMod.val_natCast_of_lt hvp,he0] using he
      omega
    · have he := congrArg ZMod.val (sub_eq_zero.mp h)
      have he0 : (8637 : ZMod 13859).val = 8637 := by decide
      have hh : v = 8637 := by simpa [ZMod.val_natCast_of_lt hvp,he0] using he
      omega

private theorem scan23 :
    SharedCMWitness.search ConductorFixedScan.primeFlag 13859 23 = some 23 := by decide +kernel

theorem actual_shared_site : sharedSite 13859 23 = some ⟨23,5223⟩ := by
  simp [sharedSite,scan23,least]

/-- The actual selected class really takes the maximal-order path. -/
theorem actual_maximal_class :
    ConductorPrimaryFinish.chooseRoute 23 13859 5223 3 = some .maximalOrder := by
  decide +kernel

/-- Literal higher-route activation from the actual common site. The
word is the output of the real first-accepting Fourier loop, not an
assumed response, constant, or replacement kernel evaluator. -/
theorem actual_caller_handoff :
    run 23 3 p input =
      ((List.range 3).findSome? (fun n =>
        (ConductorHilbertMoment.attempt p input.tail 3 false n).map (fun out => (n,out)))).map
      (fun xy => ⟨⟨23,5223⟩,xy.1,xy.2⟩) := by
  have h : atSite ⟨23,5223⟩ 3 p input =
      (List.range 3).findSome? (fun n =>
        (ConductorHilbertMoment.attempt p input.tail 3 false n).map (fun out => (n,out))) := by
    unfold atSite
    rw [ite_eq_left (show input.a = 23 ∧ input.u = 5223 from ⟨rfl,rfl⟩)]
    unfold ConductorHilbertMoment.maximalGenerator
    rw [ite_eq_left (show p.branch = .higher ∧ 0 < input.degreePred ∧
      ConductorPrimaryFinish.chooseRoute 23 13859 5223 3 = some .maximalOrder from
        ⟨rfl,by decide,actual_maximal_class⟩)]
    rfl
  unfold run
  rw [actual_shared_site,Option.bind_some,h]

theorem exhausted_before_shared_prime : (run 22 3 p input).isNone = true := by
  decide +kernel

theorem conjugate_tag_rejected :
    (run 23 3 p { input with u := 8637 }).isNone = true := by
  simp [run,actual_shared_site,atSite,input]

#check actual_shared_site
#check actual_maximal_class
#check actual_caller_handoff
#check exhausted_before_shared_prime
#check conjugate_tag_rejected
end ConductorHilbertCallerKernelFixture
