import FactorizationAlgebra.ConductorRayDenominator
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayDenominatorKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct

set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 8192

/-- Literal p17/r3 original mark with e=2 and primary valuation two. -/
def packet : Packet 17 := ⟨2,#v[1,1],#v[0,1],2,32,.higher⟩

private instance prime17RayDenominator : Fact (Nat.Prime 17) := ⟨by norm_num⟩

theorem authentic_packet : Authentic 3 packet := by
  apply construct_sound 17 3 packet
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

#check authentic_packet

open Polynomial ExactMonic ConductorRayDenominator

private def flat : CoeffOps (ZMod 17) := baseOps (ZMod 17)
private def Q : Fin 3 → ZMod 17 := ![1,0,3]
private def D : Fin 7 → ZMod 17 := ![1,0,6,2,9,6,1]
private def E : Fin 7 → ZMod 17 := ![2,0,6,2,9,6,1]

/-- Synthetic degree-three ray of the ℓ=7 degree, not a CM ray.
    Recover the literal monic tail of Y³+3Y²+1, in ascending order. -/
theorem flat_recovered_tail :
    (recover flat 9 D).map (fun c => (List.finRange 3).map fun i => (c i).val) =
      some [1,0,3] := by decide +kernel

/-- Only the constant coefficient changes. Reconstruction sees identical
    high data, but the complete square check rejects the alteration. -/
theorem flat_low_rejected :
    (List.finRange 3).map (fun i => (candidate flat 9 E i).val) = [1,0,3] ∧
    (recover flat 9 (n := 3) E).isNone = true := by decide +kernel

private def Htail : Fin 1 → ZMod 17 := ![0]
private abbrev K := AdjoinRoot packet.modulus
private abbrev B := AdjoinRoot (hilbertPoly packet authentic_packet Htail)
private instance cycloIrredDenominator : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩
private instance hilbertNontrivialDenominator : Nontrivial B := by
  have hm := tailPoly_monic (cycloModel packet authentic_packet) (hilbertTail packet Htail)
  have hd := tailPoly_degree (cycloModel packet authentic_packet) (hilbertTail packet Htail)
  apply AdjoinRoot.nontrivial
  change (tailPoly (cycloModel packet authentic_packet) (hilbertTail packet Htail)).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  decide

private def o := hilbertOps packet Htail
private noncomputable def model : CoeffModel (R := B) o :=
  hilbertModel packet authentic_packet Htail

private def liftCoeff (c : ZMod 17) : Hilbert 17 packet.degree 1 :=
  constantVec (cycloOps packet) 1 (constantVec flat packet.degree c)

private noncomputable def ground : ZMod 17 →+* B :=
  (AdjoinRoot.of (hilbertPoly packet authentic_packet Htail)).comp (AdjoinRoot.of packet.modulus)

private theorem read_liftCoeff (c : ZMod 17) : model.read (liftCoeff c) = ground c := by
  let C := cycloModel packet authentic_packet
  have hC : C.read (constantVec flat packet.degree c) = AdjoinRoot.of packet.modulus c :=
    sizedModel_constant (baseModel (ZMod 17)) packet.modulus (monicPoly_monic packet.tail) packet.degree
      (monicPoly_degree packet.tail) authentic_packet.positive _
        (fun i => (monicPoly_coeff packet.tail i).symm) c
  have h := tailModel_constant C (by decide : 0 < 1) (hilbertTail packet Htail)
    (constantVec flat packet.degree c)
  rw [hC] at h
  exact h

private theorem read_liftVector {n : Nat} (v : Fin n → ZMod 17) :
    readVector model (fun j => liftCoeff (v j)) = (readVector (baseModel (ZMod 17)) v).map ground := by
  ext i
  rw [coeff_map,coeff_readVector,coeff_readVector]
  by_cases hi : i < n <;> simp [hi,read_liftCoeff,baseModel]

private theorem read_liftTail {n : Nat} (v : Fin n → ZMod 17) :
    tailPoly model (fun j => liftCoeff (v j)) = (tailPoly (baseModel (ZMod 17)) v).map ground := by
  rw [tailPoly,tailPoly,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,read_liftVector]

private def seed (a : Fin 7 → ZMod 17) : DenominatorSeed 17 packet.degree 1 :=
  ⟨2,(fun j => liftCoeff (a j)),
    (fun j => if j.val=1 then o.one else o.zero),
    (fun j => if j.val=0 then o.one else o.zero),
    (fun j => if j.val=0 then o.one else o.zero)⟩

private def expected : ConductorRayComplement.Seed 17 packet.degree 1 :=
  ⟨2,(fun j => liftCoeff (Q j)),(seed D).image,(seed D).eigenunit,(seed D).inverse⟩

private theorem actual_square :
    readVector model (seed D).denominator =
      tailPoly model expected.tail * tailPoly model expected.tail := by
  have h := (squareFlag_exact (baseModel (ZMod 17)) (n := 3) D Q).mp
    (by decide +kernel : squareFlag (baseOps (ZMod 17)) (n := 3) D Q = true)
  change readVector model (fun j => liftCoeff (D j)) =
    tailPoly model (fun j => liftCoeff (Q j)) * tailPoly model (fun j => liftCoeff (Q j))
  rw [read_liftVector,read_liftTail,← Polynomial.map_mul,h]

/-- This is the actual compact nested ingress to the existing complement
    producer. The caller did not provide the torsion tail a second time. -/
theorem literal_nested_seed : recoverSeed packet Htail (seed D) = some expected :=
  recoverSeed_of_square packet authentic_packet Htail (by decide +kernel) (seed D)
    expected.tail actual_square

private theorem hupper : ∀ i ≤ 3, upper o (seed D).denominator i = upper o (seed E).denominator i := by
  intro i hi
  have ht : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases ht with rfl|rfl|rfl|rfl <;> rfl

private theorem hdiff : readVector model (seed E).denominator ≠ readVector model (seed D).denominator := by
  intro he
  have h := congrArg (fun q : B[X] => q.coeff 0) he
  have h' : model.read (liftCoeff 2) = model.read (liftCoeff 1) := by
    rw [coeff_readVector,coeff_readVector] at h
    exact h
  rw [read_liftCoeff,read_liftCoeff,map_ofNat,map_one,← one_add_one_eq_two] at h'
  exact (one_ne_zero : (1 : B) ≠ 0) (add_right_cancel (h'.trans (zero_add _).symm))

theorem literal_nested_low_rejected : recoverSeed packet Htail (seed E) = none := by
  have h : recover (hilbertOps packet Htail) (halfWord packet) (seed E).denominator = none :=
    reject_same_upper model (hilbertModel_injective packet authentic_packet Htail)
      (halfWord packet) (halfWord_exact packet authentic_packet Htail (by decide +kernel))
      (seed D).denominator (seed E).denominator expected.tail actual_square hdiff hupper
  rw [recoverSeed,h]
  rfl

theorem literal_handoff :
    ConductorRayDenominator.produceProjected packet Htail 3 1 0 (seed D) =
    ConductorRayComplement.produceProjected packet Htail 3 1 0 expected := by
  rw [ConductorRayDenominator.produceProjected,literal_nested_seed,Option.bind_some]

#check authentic_packet
#check flat_recovered_tail
#check flat_low_rejected
#check literal_nested_seed
#check literal_nested_low_rejected
#check literal_handoff

end ConductorRayDenominatorKernelFixture
