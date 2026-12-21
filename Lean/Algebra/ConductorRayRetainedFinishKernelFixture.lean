import FactorizationAlgebra.ConductorRayRetainedFinish
import ConductorRayCrossKernelFixture
import ConductorRetainedSitesKernelFixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayRetainedFinishKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement
open ConductorPrimaryProduct ConductorPrimaryFinish ConductorHilbertCaller ExactMonic Polynomial
open ConductorRayRetainedFinish
open ConductorRayCrossRowKernelFixture (packet authentic_packet)

set_option maxHeartbeats 150000
set_option Elab.async false
set_option maxRecDepth 8192

private instance retainedFinishPrime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance retainedFinishIrred : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩

private structure Data where
  t : Fin 2 → ZMod 17
  c : ConductorRayCrossKernel.Case 17 packet.degree 2
  e : ConductorRayCrossKernel.Entry 17 packet.degree 2
  v : Hilbert 17 packet.degree 2
  exact_word : ConductorRayCrossKernel.run packet t 3 [c] = some ([e],v)

private def d : Data := ⟨_,_,_,_,ConductorRayCrossKernelFixture.actual_caller⟩
private abbrev O := hilbertOps packet d.t
private def Ck := cycloOps packet
private noncomputable def C := cycloModel packet authentic_packet
private noncomputable def M := hilbertModel packet authentic_packet d.t
private noncomputable def G := hilbertPoly packet authentic_packet d.t
private noncomputable def J := AdjoinRoot.root G
private noncomputable def E := AdjoinRoot.of G
private def jw : Hilbert 17 packet.degree 2 := ![Ck.zero,Ck.one]

private theorem read_jw : M.read jw = J := by
  have he : readVector C jw = X := by
    ext k
    rw [coeff_readVector,coeff_X]
    have hi (i : Fin 2) : C.read (jw i) = if i.val=1 then 1 else 0 := by
      fin_cases i
      · exact C.zero_spec
      · exact C.one_spec
    by_cases hk : k < 2
    · simp [hk,hi]
    · have hne : k ≠ 1 := by omega
      simp [hk,hne]
  change (tailModel C (by decide : 0 < 2) (hilbertTail packet d.t)).read jw = J
  rw [tailModel_read,he,AdjoinRoot.mk_X]
  rfl

private theorem read_v : M.read d.v = J := by
  have he : d.v = jw := by
    funext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  rw [he,read_jw]

private theorem read_B : M.read d.e.2.denominator = J := by
  have he : d.e.2.denominator = jw := by
    funext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  rw [he,read_jw]

private theorem G_eq : G = X^2 - 1 := by
  have htail : hilbertTail packet d.t = ![Ck.sub Ck.zero Ck.one,Ck.zero] := by
    funext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  have hc : readVector C (![Ck.sub Ck.zero Ck.one,Ck.zero] : Hilbert 17 packet.degree 2) = -1 := by
    ext k
    rw [coeff_readVector,coeff_neg,coeff_one]
    have he (i : Fin 2) :
        C.read ((![Ck.sub Ck.zero Ck.one,Ck.zero] : Hilbert 17 packet.degree 2) i) =
          if i.val=0 then -1 else 0 := by
      fin_cases i
      · change C.read (Ck.sub Ck.zero Ck.one) = -1
        have h0 : C.read Ck.zero = 0 := C.zero_spec
        have h1 : C.read Ck.one = 1 := C.one_spec
        exact (C.sub_spec _ _).trans (by rw [h0,h1,zero_sub])
      · exact C.zero_spec
    by_cases hk : k < 2
    · rw [dite_eq_left hk,he]
      by_cases hz : k=0 <;> simp [hz]
    · have hne : k ≠ 0 := by omega
      simp [hk,hne]
  change X^2 + readVector C (hilbertTail packet d.t) = _
  rw [htail,hc,sub_eq_add_neg]

private theorem J2 : J^2=1 := by
  let ev := eval₂RingHom E J
  have h : ev G = 0 := AdjoinRoot.eval₂_root G
  have he : ev (X^2-1) = 0 := (congrArg ev G_eq).symm.trans h
  rw [map_sub,map_pow,map_one] at he
  have hX : ev X = J := by simp [ev]
  rw [hX] at he
  exact sub_eq_zero.mp he

private def q := assembled packet d.t 3 d.v d.e.2.denominator
private def one : Word packet := #v[1,0]

/-- Literal retained v and B both read J. The full quotient product is
    J^4=1, not a row sampled at one root of the Hilbert polynomial. -/
theorem actual_scalar : scalarAt packet q = some one := by
  have hm : G.Monic := tailPoly_monic C (hilbertTail packet d.t)
  have hd : G.natDegree = 2 := tailPoly_degree C (hilbertTail packet d.t)
  apply (scalarAt_iff_quotient packet authentic_packet G hm hd q one).mpr
  change hilbertValue packet (hilbertPoly packet authentic_packet d.t) q = E (packet.value one)
  rw [q,assembled_read packet authentic_packet d.t d.v d.e.2.denominator]
  change M.read d.v^3 * M.read d.e.2.denominator = E (packet.value one)
  rw [read_v,read_B]
  have hw : packet.value one = 1 := by
    have ho : Vector.ofFn Ck.one = one := by decide +kernel
    rw [← ho,← cycloModel_word packet authentic_packet Ck.one]
    exact C.one_spec
  have hJJ : J^3*J = (1 : AdjoinRoot G) := by
    calc
      _ = J^((2 : Nat)*2) := (pow_succ J 3).symm
      _ = _ := by rw [pow_mul,J2,one_pow]
  exact hJJ.trans (by rw [hw,map_one])

/-- Independent tiny check in k, not evaluation of the nested ray loop. -/
theorem unchanged_anchor_rejects : finish 3 packet false one = none := by
  decide +kernel

theorem computed_product_rejected :
    finishComputed packet d.t 3 false [d.e] d.v = none := by
  have hB : O.eq d.e.2.denominator d.e.2.denominator = true := (M.eq_spec _ _).mpr rfl
  change (if (O.eq d.e.2.denominator d.e.2.denominator && true) = true then
    (scalarAt packet q).bind fun w => (finish 3 packet false w).map
      (fun x => (⟨[d.e],d.v,q,w,x⟩ : Output (h := 1) packet))
    else none) = none
  rw [hB,ite_eq_left (show (true && true) = true from rfl),actual_scalar,Option.bind_some,unchanged_anchor_rejects,Option.map_none]

private def site : SharedSite := ⟨13,2⟩

theorem actual_shared_site : sharedSite 17 59 = some site :=
  ConductorRetainedSitesKernelFixture.first_shared.1

theorem actual_horizontal_route : chooseRoute 13 17 2 3 = some .horizontal := by
  decide +kernel

/-- This final negative case really reaches the scalar/anchor gate: the
    original bounded site and class route pass, and the same earlier
    CrossKernel solve successfully returns J before unchanged rejection. -/
theorem actual_first_site_rejected :
    run packet d.t 59 3 false 13 2 [d.c] = none := by
  change ((sharedSite 17 59).bind fun s =>
    if s.a=13 ∧ s.u=2 then (atSite packet d.t 3 false s [d.c]).map (fun x => (s,x))
    else none) = none
  rw [actual_shared_site,Option.bind_some]
  change (atSite packet d.t 3 false site [d.c]).map _ = none
  have hh : packet.branch = .higher ∧ chooseRoute site.a 17 site.u 3 =
      some .horizontal := ⟨rfl,actual_horizontal_route⟩
  rw [ConductorRayRetainedFinish.atSite,ite_eq_left hh,d.exact_word,Option.bind_some,computed_product_rejected,Option.map_none]

#check actual_scalar
#check unchanged_anchor_rejects
#check computed_product_rejected
#check actual_shared_site
#check actual_horizontal_route
#check actual_first_site_rejected

end ConductorRayRetainedFinishKernelFixture
