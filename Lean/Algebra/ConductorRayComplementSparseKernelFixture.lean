import FactorizationAlgebra.ConductorRayComplement
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayComplementSparseKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct

set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 8192

/-- Literal p17/r3 original mark with e=2 and primary valuation two. -/
def packet : Packet 17 := ⟨2,#v[1,1],#v[0,1],2,32,.higher⟩

private instance prime17RayComplement : Fact (Nat.Prime 17) := ⟨by norm_num⟩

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

open Polynomial ExactMonic Function

private def t : Fin 1 → ZMod 17 := ![0]
private abbrev B := AdjoinRoot (hilbertPoly packet authentic_packet t)
private def o := hilbertOps packet t
private noncomputable def b : CoeffModel (R := B) o := hilbertModel packet authentic_packet t

private instance cycloIrredRay : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩

private instance hilbertNontrivialRay : Nontrivial B := by
  have hm := tailPoly_monic (cycloModel packet authentic_packet) (hilbertTail packet t)
  have hd := tailPoly_degree (cycloModel packet authentic_packet) (hilbertTail packet t)
  apply AdjoinRoot.nontrivial
  change (tailPoly (cycloModel packet authentic_packet) (hilbertTail packet t)).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  decide

#check hilbertNontrivialRay

private def z := constantVec (cycloOps packet) 1 (fun j => packet.mark[j.val])

private def mono (j : Fin 6) (c : Hilbert 17 packet.degree 1) : Fin 6 → Hilbert 17 packet.degree 1 :=
  fun i => if i = j then c else o.zero

private theorem readMono (j : Fin 6) (c : Hilbert 17 packet.degree 1) :
    readVector b (mono j c) = C (b.read c)*X^j.val := by
  ext n
  rw [coeff_readVector,coeff_C_mul,coeff_X_pow]
  by_cases hn : n < 6
  · by_cases he : n=j.val
    · simp [mono,he]
    · have hJ : (⟨n,hn⟩ : Fin 6) ≠ j := fun hh => he (congrArg Fin.val hh)
      simp [hn,mono,hJ,he,b.zero_spec]
  · have he : n ≠ j.val := by omega
    simp [hn,he]

#check readMono

private def f := mono 0 (o.sub o.zero o.one)
private def d := mono 1 (o.sub o.zero z)
private def u := mono 1 o.one
private def inv := mono 5 o.one
private def v := mono 4 o.one

private noncomputable def Q := tailPoly b f
private abbrev S := AdjoinRoot Q
private noncomputable def Y : S := AdjoinRoot.root Q
private noncomputable def Z : S := AdjoinRoot.of Q (b.read z)
private noncomputable def M : CoeffModel (R := S) (tailOps o f) := tailModel b (by decide) f

private theorem readMonoQ (j : Fin 6) (c : Hilbert 17 packet.degree 1) :
    M.read (mono j c) = AdjoinRoot.of Q (b.read c)*Y^j.val := by
  have h : M.read (mono j c) = AdjoinRoot.mk Q (readVector b (mono j c)) :=
    tailModel_read b (by decide : 0 < 6) f (mono j c)
  rw [h,readMono,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rfl

#check readMonoQ

private theorem Q_eq : Q = X^6 - 1 := by
  rw [Q,tailPoly,f,readMono,b.sub_spec,b.zero_spec,b.one_spec]
  norm_num [sub_eq_add_neg]

private theorem evalQ (x : S) : Q.eval₂ (AdjoinRoot.of Q) x = x^6 - 1 := by
  let e := eval₂RingHom (AdjoinRoot.of Q) x
  change e Q = _
  calc
    e Q = e (X^6-1) := congrArg e Q_eq
    _ = _ := by
      rw [map_sub,map_pow,map_one]
      simp only [e,coe_eval₂RingHom,eval₂_X]

private theorem Y6 : Y^6 = 1 :=
  sub_eq_zero.mp ((evalQ Y).symm.trans (AdjoinRoot.eval₂_root Q))

#check Y6

private theorem Z3 : Z^3 = 1 := by
  let C := cycloModel packet authentic_packet
  have hC : C.read (fun j => packet.mark[j.val]) ^ 3 = 1 := by
    rw [cycloModel_word]
    simpa using authentic_packet.primitive.pow_eq_one
  have hz : b.read z = AdjoinRoot.of (hilbertPoly packet authentic_packet t)
      (C.read fun j => packet.mark[j.val]) := by
    exact tailModel_constant C (by decide : 0 < 1) (hilbertTail packet t) _
  rw [Z,hz,← map_pow,← map_pow,hC,map_one,map_one]

#check Z3

private theorem readD : M.read d = -Z*Y := by
  rw [d,readMonoQ,b.sub_spec,b.zero_spec,zero_sub,map_neg]
  change -Z*Y^1 = _
  rw [pow_one]

private theorem readU : M.read u = Y := by
  rw [u,readMonoQ,b.one_spec,map_one,one_mul]
  change Y^1 = _
  rw [pow_one]

private theorem readInv : M.read inv = Y^5 := by
  rw [inv,readMonoQ,b.one_spec,map_one,one_mul]
  rfl

private theorem readV : M.read v = Y^4 := by
  rw [v,readMonoQ,b.one_spec,map_one,one_mul]
  rfl

private theorem eta6 : (-Z)^6 = 1 := by
  rw [(show Even (6 : Nat) from ⟨3,rfl⟩).neg_pow]
  change Z^(3*2) = 1
  rw [pow_mul,Z3,one_pow]

private theorem eta3 : (-Z)^3 = -1 := by
  rw [(show Odd (3 : Nat) from ⟨1,rfl⟩).neg_pow,Z3]

#check eta3

private theorem action_guard : actionFlag o f d = true := by
  apply (actionFlag_exact b (by decide) f d).mpr
  change Q.eval₂ (AdjoinRoot.of Q) (M.read d) = 0
  rw [evalQ,readD,mul_pow,eta6,Y6,one_mul,sub_self]

private noncomputable def sigma : S →+* S := action b (by decide) f d action_guard

private theorem sigmaY : sigma Y = -Z*Y := by
  exact (AdjoinRoot.lift_root ((actionFlag_exact b (by decide) f d).mp action_guard)).trans readD

private theorem sigmaZ : sigma Z = Z :=
  AdjoinRoot.lift_of ((actionFlag_exact b (by decide : 0 < 6) f d).mp action_guard)

private theorem sigmaY_iter (j : Nat) : sigma^[j] Y = (-Z)^j*Y := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',ih,map_mul,map_pow,map_neg,sigmaZ,sigmaY,pow_succ]
    ac_rfl

#check sigmaY_iter

private theorem z_guard : (tailOps o f).eq
    (powerOps (tailOps o f) (constantVec o 6 z) 3) (tailOps o f).one = true := by
  apply (M.eq_spec _ _).mpr
  rw [powerOps_read M,M.one_spec]
  rw [show M.read (constantVec o 6 z) = Z from tailModel_constant b (by decide) f z,Z3]

private theorem hIter (j : Nat) : M.read ((evalAt o f d)^[j] u) = sigma^[j] (M.read u) :=
  read_iterate b (by decide : 0 < 6) f d u action_guard j

private theorem seed_guards :
    clockFlag o f d u inv (constantVec o 6 z) 3 2 1 = true := by
  unfold clockFlag
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply (M.eq_spec _ _).mpr
    rw [hIter,readU]
    change sigma^[6] Y = Y
    rw [sigmaY_iter,eta6,one_mul]
  · apply (M.eq_spec _ _).mpr
    rw [hIter,M.mul_spec,powerOps_read M,readU,
      show M.read (constantVec o 6 z) = Z from tailModel_constant b (by decide) f z]
    rw [sigmaY_iter,(show Even (2 : Nat) from ⟨1,rfl⟩).neg_pow]
  · apply (M.eq_spec _ _).mpr
    rw [M.mul_spec,M.one_spec,readU,readInv,← pow_succ',Y6]

#check seed_guards

private theorem exact_norm :
    M.read (complementNorm (tailOps o f) (evalAt o f d) 3 2 u) = -(Y^2) := by
  have h : M.read (complementNorm (tailOps o f) (evalAt o f d) 3 2 u) =
      ∏ j ∈ Finset.range 2, sigma^[3*j] (M.read u) :=
    read_norm b (by decide : 0 < 6) f d u action_guard 3 2
  rw [h,readU,Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_zero]
  change (1 * sigma^[0] Y) * sigma^[3] Y = _
  rw [iterate_zero_apply,one_mul,sigmaY_iter,eta3,neg_one_mul,mul_neg,pow_two]

#check exact_norm

private theorem correction_is_two : correction 3 2 = some 2 := by decide +kernel

/-- Kernel proof of the actual compiler result, using the checked guards
    and the represented norm's composite readback; no degree-six replay. -/
theorem compiled_is_Y4 : compile o f d u inv z 3 2 1 = some v := by
  have hp : powerOps (tailOps o f) (complementNorm (tailOps o f) (evalAt o f d) 3 2 u) 2 = v := by
    apply tailModel_injective b (by decide : 0 < 6) f (hilbertModel_injective packet authentic_packet t)
    change M.read _ = M.read _
    rw [powerOps_read M,exact_norm,readV,(show Even (2 : Nat) from ⟨1,rfl⟩).neg_pow,← pow_mul]
  have hshape : decide (0 < 2 ∧ 6 = 3*2 ∧ 1 < 3) = true := by decide +kernel
  have hguards : (decide (0 < 2 ∧ 6 = 3*2 ∧ 1 < 3) &&
      actionFlag o f d && (tailOps o f).eq
        (powerOps (tailOps o f) (constantVec o 6 z) 3) (tailOps o f).one) = true := by
    rw [action_guard,z_guard,hshape]
    rfl
  change (if (decide (0 < 2 ∧ 6 = 3*2 ∧ 1 < 3) &&
      actionFlag o f d && (tailOps o f).eq (powerOps (tailOps o f) (constantVec o 6 z) 3)
      (tailOps o f).one) = true then
    if (1 : Nat) = 0 then _
    else if clockFlag o f d u inv (constantVec o 6 z) 3 2 1 = true then _
    else none
    else none) = some v
  rw [ite_eq_left hguards,ite_eq_right Nat.one_ne_zero,ite_eq_left seed_guards,correction_is_two,
    Option.map_some,hp]

private def seed : Seed 17 packet.degree 1 := ⟨5,f,d,u,inv⟩
private def ray : RayInput 17 packet.degree 1 := ⟨5,f,v⟩

theorem actual_ray_is_Y4 : produceRay packet t 3 2 1 seed = some ray := by
  have h : (compile o f d u inv z 3 2 1).map
      (fun ans => (⟨5,f,ans⟩ : RayInput 17 packet.degree 1)) = some ray := by
    rw [compiled_is_Y4]
    rfl
  simpa only [produceRay,seed,o,z] using h

theorem actual_y4_projects_one : projectRay packet t 3 ray = some o.one := by
  have h : (M.read v)^3 = AdjoinRoot.of Q (b.read o.one) := by
    rw [readV,← pow_mul,b.one_spec,map_one]
    change Y^(6*2) = 1
    rw [pow_mul,Y6,one_pow]
  exact (projectRay_exact packet authentic_packet t ray o.one).mpr h

theorem actual_composed_return : produceProjected packet t 3 2 1 seed = some (ray,o.one) :=
  (produceProjected_exact packet authentic_packet t 2 1 seed ray o.one).mpr
    ⟨actual_ray_is_Y4,(projectRay_exact packet authentic_packet t ray o.one).mp actual_y4_projects_one⟩

#check authentic_packet
#check action_guard
#check z_guard
#check seed_guards
#check exact_norm
#check compiled_is_Y4
#check actual_ray_is_Y4
#check actual_y4_projects_one
#check actual_composed_return

end ConductorRayComplementSparseKernelFixture
