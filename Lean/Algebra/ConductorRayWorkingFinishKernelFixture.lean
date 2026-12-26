import FactorizationAlgebra.ConductorRayWorkingFinish
import ConductorRayCrossRowKernelFixture
import ConductorRayRetainedFinishKernelFixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayWorkingFinishKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct
open ConductorRayCrossRowKernelFixture (packet authentic_packet)

set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 8192

private instance acceptedWorkingPrime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

open Polynomial ExactMonic Function ConductorRayComplement ConductorRayCrossRow

private def mono {A : Type*} (o : CoeffOps A) {n : Nat} (j : Fin n) (c : A) : Fin n → A :=
  fun i => if i = j then c else o.zero

private theorem readMono {A R : Type*} [CommRing R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (j : Fin n) (c : A) :
    readVector b (mono o j c) = C (b.read c)*X^j.val := by
  ext i
  rw [coeff_readVector,coeff_C_mul,coeff_X_pow]
  by_cases hi : i < n
  · by_cases he : i=j.val
    · simp [mono,he]
    · have hJ : (⟨i,hi⟩ : Fin n) ≠ j := fun hh => he (congrArg Fin.val hh)
      simp [hi,mono,hJ,he,b.zero_spec]
  · have he : i ≠ j.val := by omega
    simp [hi,he]

private theorem readMonoRoot {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A) (j : Fin n) (c : A) :
    (tailModel b hn f).read (mono o j c) =
      AdjoinRoot.of (tailPoly b f) (b.read c) * (AdjoinRoot.root (tailPoly b f))^j.val := by
  rw [tailModel_read,readMono,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

private instance acceptedWorkingIrred17 : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩
private abbrev K := AdjoinRoot packet.modulus
private noncomputable def Ck := cycloModel packet authentic_packet
private def ok := cycloOps packet
private def t : Fin 2 → ZMod 17 := ![-1,0]
private def g := hilbertTail packet t
private noncomputable def G : K[X] := tailPoly Ck g
private abbrev B := AdjoinRoot G
private def o := hilbertOps packet t
private noncomputable def Hm : CoeffModel (R := B) o := hilbertModel packet authentic_packet t
private noncomputable def J : B := AdjoinRoot.root G
private def jw := mono ok (1 : Fin 2) ok.one
private def jImage := mono ok (1 : Fin 2) (ok.sub ok.zero ok.one)
private def zk : Base 17 packet.degree := fun j => packet.mark[j.val]
private def zw := constantVec ok 2 zk
private noncomputable def zB : B := AdjoinRoot.of G (Ck.read zk)

private theorem g_eq :
    g = mono ok (0 : Fin 2) (constantVec (baseOps (ZMod 17)) packet.degree (-1)) := by
  funext i j
  fin_cases i <;> simp [g,hilbertTail,t,mono,constantVec,ok,cycloOps,packedOps,
    quotientOps,baseOps]

private theorem scalarRead (a : ZMod 17) :
    Ck.read (constantVec (baseOps (ZMod 17)) packet.degree a) = AdjoinRoot.of packet.modulus a :=
  sizedModel_constant (baseModel (ZMod 17)) packet.modulus (monicPoly_monic packet.tail) packet.degree
    (monicPoly_degree packet.tail) authentic_packet.positive _
    (fun i => (monicPoly_coeff packet.tail i).symm) a

private theorem G_eq : G = X^2-1 := by
  have h : readVector Ck (mono ok (0 : Fin 2)
      (constantVec (baseOps (ZMod 17)) packet.degree (-1))) =
      C (Ck.read (constantVec (baseOps (ZMod 17)) packet.degree (-1))) * X^(0:Nat) :=
    readMono Ck (0 : Fin 2) _
  rw [G,tailPoly,g_eq,h,scalarRead,map_neg,map_one]
  norm_num [sub_eq_add_neg]

private theorem evalG (x : B) : G.eval₂ (AdjoinRoot.of G) x = x^2-1 := by
  let e := eval₂RingHom (AdjoinRoot.of G) x
  change e G = _
  calc
    _ = e (X^2-1) := congrArg e G_eq
    _ = _ := by
      rw [map_sub,map_pow,map_one]
      simp only [e,coe_eval₂RingHom,eval₂_X]

private theorem J2 : J^2=1 := sub_eq_zero.mp ((evalG J).symm.trans (AdjoinRoot.eval₂_root G))

private theorem readJ : Hm.read jw = J := by
  have hh : Hm.read jw = AdjoinRoot.of G (Ck.read ok.one) * J^(1 : Nat) :=
    readMonoRoot Ck (by decide : 0<2) g 1 ok.one
  have ho : Ck.read ok.one = 1 := Ck.one_spec
  rw [hh,ho,map_one,one_mul,pow_one]

private theorem readJImage : Hm.read jImage = -J := by
  have hh : Hm.read jImage = AdjoinRoot.of G (Ck.read (ok.sub ok.zero ok.one))*J^(1 : Nat) :=
    readMonoRoot Ck (by decide : 0<2) g 1 _
  have hs : Ck.read (ok.sub ok.zero ok.one) = -1 := by
    change Ck.read ((cycloOps packet).sub (cycloOps packet).zero (cycloOps packet).one) = _
    rw [Ck.sub_spec,Ck.zero_spec,Ck.one_spec,zero_sub]
  rw [hh,hs,map_neg,map_one,pow_one,neg_one_mul]

private theorem baseGuard : actionFlag ok g jImage = true := by
  apply (actionFlag_exact Ck (by decide : 0<2) g jImage).mpr
  change G.eval₂ (AdjoinRoot.of G) (Hm.read jImage) = 0
  rw [evalG,readJImage,(show Even (2 : Nat) from ⟨1,rfl⟩).neg_pow,J2,sub_self]

private def base := evalAt ok g jImage
private noncomputable def σ : B →+* B := action Ck (by decide : 0<2) g jImage baseGuard
private theorem baseRead (a : Hilbert 17 packet.degree 2) : Hm.read (base a) = σ (Hm.read a) :=
  read_action Ck (by decide : 0<2) g jImage a baseGuard
private theorem sigmaJ : σ J = -J :=
  (AdjoinRoot.lift_root ((actionFlag_exact Ck (by decide : 0<2) g jImage).mp baseGuard)).trans readJImage
private theorem sigmaZ : σ zB = zB :=
  AdjoinRoot.lift_of ((actionFlag_exact Ck (by decide : 0<2) g jImage).mp baseGuard)

private instance acceptedWorkingHilbertNontrivial : Nontrivial B := by
  have hm := tailPoly_monic Ck g
  have hd := tailPoly_degree Ck g
  apply AdjoinRoot.nontrivial
  change (tailPoly Ck g).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  decide

private def bw : Hilbert 17 packet.degree 2 := ![![16,6],![7,9]]
private def tw : Hilbert 17 packet.degree 2 := ![![13,0],![7,0]]
private def iw : Hilbert 17 packet.degree 2 := ![![1,13],![7,6]]
private def sol : Hilbert 17 packet.degree 2 := ![![2,0],![1,0]]
private def f := mono o (0 : Fin 3) (o.sub o.zero bw)
private def d := mono o (1 : Fin 3) zw
private def x := mono o (1 : Fin 3) tw
private def u := mono o (1 : Fin 3) o.one
private noncomputable abbrev Q : B[X] := tailPoly Hm f
private abbrev S := AdjoinRoot Q
private noncomputable def Y : S := AdjoinRoot.root Q
private noncomputable def bS : S := AdjoinRoot.of Q (Hm.read bw)
private noncomputable def iS : S := AdjoinRoot.of Q (Hm.read iw)
private noncomputable def tS : S := AdjoinRoot.of Q (Hm.read tw)
private noncomputable def zS : S := AdjoinRoot.of Q zB
private noncomputable def M : CoeffModel (R := S) (tailOps o f) := tailModel Hm (by decide) f

private theorem Q_eq : Q = X^3-Polynomial.C (Hm.read bw) := by
  rw [Q,tailPoly,f,readMono,Hm.sub_spec,Hm.zero_spec,zero_sub,map_neg]
  simp [sub_eq_add_neg]

private theorem evalQ (i : B →+* S) (s : S) : Q.eval₂ i s = s^3-i (Hm.read bw) := by
  let e := eval₂RingHom i s
  change e Q = _
  calc
    e Q = e (X^3-Polynomial.C (Hm.read bw)) := congrArg e Q_eq
    _ = _ := by rw [map_sub,map_pow]; simp only [e,coe_eval₂RingHom,eval₂_X,eval₂_C]

private theorem Y3 : Y^3=bS :=
  sub_eq_zero.mp ((evalQ _ Y).symm.trans (AdjoinRoot.eval₂_root Q))

private theorem zB3 : zB^3=1 := by
  have hz : Ck.read zk ^ 3 = 1 := by
    change (cycloModel packet authentic_packet).read zk ^ 3 = 1
    rw [cycloModel_word]
    have hh : Vector.ofFn zk = packet.mark := by
      ext j
      simp [zk]
    rw [hh]
    exact authentic_packet.primitive.pow_eq_one
  rw [zB,← map_pow,hz,map_one]

private theorem zS3 : zS^3=1 := by rw [zS,← map_pow,zB3,map_one]

private theorem readZW : Hm.read zw = zB := tailModel_constant Ck (by decide : 0<2) g zk

private theorem readD : M.read d = zS*Y := by
  have h : M.read d = AdjoinRoot.of Q (Hm.read zw)*Y^(1:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 1 zw
  rw [h,readZW,pow_one]
  rfl

private theorem readX : M.read x = tS*Y := by
  have hh : M.read x = AdjoinRoot.of Q (Hm.read tw)*Y^(1:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 1 _
  rw [hh,pow_one]
  rfl

private theorem readU : M.read u = Y := by
  have h : M.read u = AdjoinRoot.of Q (Hm.read o.one)*Y^(1:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 1 o.one
  rw [h,Hm.one_spec,map_one,pow_one,one_mul]

private theorem deltaGuard : actionFlag o f d = true := by
  apply (actionFlag_exact Hm (by decide : 0<3) f d).mpr
  change Q.eval₂ (AdjoinRoot.of Q) (M.read d) = 0
  rw [evalQ,readD,mul_pow,zS3,Y3,one_mul]
  exact sub_self _

private theorem twist_cube_raw : o.mul (powerOps o tw 3) bw = base bw := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem twist_cube : Hm.read tw^3 * Hm.read bw = σ (Hm.read bw) := by
  have hh := congrArg Hm.read twist_cube_raw
  rw [Hm.mul_spec,powerOps_read Hm,baseRead] at hh
  exact hh

private theorem commonGuard : liftFlag o f base x = true := by
  apply (liftFlag_exact Hm (by decide : 0<3) f base σ baseRead x).mpr
  change Q.eval₂ ((AdjoinRoot.of Q).comp σ) (M.read x) = 0
  rw [evalQ,readX,mul_pow,Y3,RingHom.comp_apply]
  change ((AdjoinRoot.of Q) (Hm.read tw))^3 * (AdjoinRoot.of Q) (Hm.read bw) -
    (AdjoinRoot.of Q) (σ (Hm.read bw)) = 0
  rw [← map_pow,← map_mul,twist_cube,sub_self]

private noncomputable def δ : S →+* S := action Hm (by decide : 0<3) f d deltaGuard
private noncomputable def ρ : S →+* S := rayLift Hm (by decide : 0<3) f base σ baseRead x commonGuard

private theorem δY : δ Y = zS*Y :=
  (AdjoinRoot.lift_root ((actionFlag_exact Hm (by decide : 0<3) f d).mp deltaGuard)).trans readD

private theorem ρY : ρ Y = tS*Y :=
  (AdjoinRoot.lift_root ((liftFlag_exact Hm (by decide : 0<3) f base σ baseRead x).mp commonGuard)).trans readX

private theorem ρZ : ρ zS = zS := by
  have h : ρ zS = AdjoinRoot.of Q (σ zB) :=
    AdjoinRoot.lift_of ((liftFlag_exact Hm (by decide : 0<3) f base σ baseRead x).mp commonGuard)
  rw [h,sigmaZ]
  rfl

private theorem commuteGuard : commuteFlag o f base d x = true := by
  apply (M.eq_spec _ _).mpr
  have h1 : M.read (semi o f base x d) = ρ (M.read d) :=
    read_rayLift Hm (by decide : 0<3) f base σ baseRead x d commonGuard
  have h2 : M.read (evalAt o f d x) = δ (M.read x) :=
    read_action Hm (by decide : 0<3) f d x deltaGuard
  change M.read (semi o f base x d) = M.read (evalAt o f d x)
  have ht : δ tS = tS :=
    AdjoinRoot.lift_of ((actionFlag_exact Hm (by decide : 0<3) f d).mp deltaGuard)
  rw [h1,h2,readD,readX,map_mul,ρY,ρZ,map_mul,ht,δY]
  ac_rfl

private def a : Hilbert 17 packet.degree 2 := ![![2,5],![16,6]]
private theorem a_calc : o.mul tw bw = a := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Literal A=dB produced from the same semilinear lift. -/
theorem literal_cross_numerator : crossRead o f base d x u 3 = some a := by
  apply (crossRead_exact Hm (hilbertModel_injective packet authentic_packet t)
    f base σ baseRead d x u 3 a).mpr
  refine ⟨deltaGuard,commonGuard,commuteGuard,?_⟩
  have ha : Hm.read a = Hm.read tw * Hm.read bw := by
    rw [← a_calc,Hm.mul_spec]
  change ρ (M.read u) * (M.read u)^(3-1) = AdjoinRoot.of Q (Hm.read a)
  rw [readU,ρY,ha,map_mul,mul_assoc]
  change tS * (Y*Y^2) = tS * bS
  rw [← pow_succ',Y3]

private def input : RayInput 17 packet.degree 2 := ⟨2,f,u⟩

theorem literal_projected_denominator : projectRay packet t 3 input = some bw := by
  apply (projectRay_exact packet authentic_packet t input bw).mpr
  exact (congrArg (fun y : S => y^3) readU).trans Y3

private def seedInverse := mono o (2 : Fin 3) iw

private theorem readSeedInverse : M.read seedInverse = iS * Y^2 := by
  exact readMonoRoot Hm (by decide : 0<3) f 2 iw

private theorem inv_mul_raw : o.mul iw bw = o.one := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem ray_inv : iS * bS = 1 := by
  have hm := congrArg Hm.read inv_mul_raw
  rw [Hm.mul_spec,Hm.one_spec] at hm
  change (AdjoinRoot.of Q) (Hm.read iw) * (AdjoinRoot.of Q) (Hm.read bw) = 1
  rw [← map_mul,hm,map_one]

private theorem δZ : δ zS = zS :=
  AdjoinRoot.lift_of ((actionFlag_exact Hm (by decide : 0<3) f d).mp deltaGuard)

private theorem localIter (j : Nat) :
    M.read ((evalAt o f d)^[j] u) = zS^j*Y := by
  have h : M.read ((evalAt o f d)^[j] u) = δ^[j] (M.read u) :=
    read_iterate Hm (by decide : 0<3) f d u deltaGuard j
  rw [h,readU]
  have hs : δ^[1] zS = zS := δZ
  have hy : δ^[1] Y = zS*Y := δY
  simpa only [one_mul] using orbit_eigen hs hy j

private theorem localSeed_checked :
    clockFlag o f d u seedInverse (constantVec o 3 zw) 3 1 1 = true := by
  have hz : M.read (constantVec o 3 zw) = zS := by
    have h : M.read (constantVec o 3 zw) = AdjoinRoot.of Q (Hm.read zw) :=
      tailModel_constant Hm (by decide : 0<3) f zw
    rw [h,readZW]
    rfl
  unfold clockFlag
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply (M.eq_spec _ _).mpr
    rw [localIter,readU]
    change zS^3*Y=Y
    rw [zS3,one_mul]
  · apply (M.eq_spec _ _).mpr
    rw [localIter,M.mul_spec,powerOps_read M,hz,readU]
  · apply (M.eq_spec _ _).mpr
    rw [M.mul_spec,M.one_spec,readU,readSeedInverse]
    calc
      _ = iS * (Y*Y^2) := by ac_rfl
      _ = 1 := by rw [← pow_succ',Y3,ray_inv]

private theorem localMark_checked : (tailOps o f).eq
    (powerOps (tailOps o f) (constantVec o 3 zw) 3) (tailOps o f).one = true := by
  apply (M.eq_spec _ _).mpr
  rw [powerOps_read M,M.one_spec]
  have h : M.read (constantVec o 3 zw) = AdjoinRoot.of Q (Hm.read zw) :=
    tailModel_constant Hm (by decide : 0<3) f zw
  rw [h,readZW]
  exact zS3

private theorem localCompiled : compile o f d u seedInverse zw 3 1 1 = some u := by
  have h : powerOps (tailOps o f) (complementNorm (tailOps o f) (evalAt o f d) 3 1 u) 1 = u := by
    apply tailModel_injective Hm (by decide : 0<3) f (hilbertModel_injective packet authentic_packet t)
    have hN : M.read (complementNorm (tailOps o f) (evalAt o f d) 3 1 u) =
      ∏ j ∈ Finset.range 1, δ^[3*j] (M.read u) :=
      read_norm Hm (by decide : 0<3) f d u deltaGuard 3 1
    change M.read _ = M.read _
    rw [powerOps_read M,hN,pow_one,Finset.prod_range_one,mul_zero,iterate_zero_apply]
  have hshape : (decide (0 < 1 ∧ 3 = 3*1 ∧ 1 < 3) &&
    actionFlag o f d && (tailOps o f).eq
      (powerOps (tailOps o f) (constantVec o 3 zw) 3) (tailOps o f).one) = true := by
    rw [deltaGuard,localMark_checked]
    decide +kernel
  have hc : correction 3 1 = some 1 := by decide +kernel
  change (if (decide (0 < 1 ∧ 3 = 3*1 ∧ 1 < 3) && actionFlag o f d &&
    (tailOps o f).eq (powerOps (tailOps o f) (constantVec o 3 zw) 3) (tailOps o f).one) = true then
    if (1 : Nat)=0 then _ else
    if clockFlag o f d u seedInverse (constantVec o 3 zw) 3 1 1 = true then _ else none
    else none) = some u
  rw [ite_eq_left hshape,ite_eq_right Nat.one_ne_zero,ite_eq_left localSeed_checked,hc,
    Option.map_some,h]

private def den : Fin 7 → Hilbert 17 packet.degree 2 :=
  fun i => convolution o (ConductorRayDenominator.fullMonic o f)
    (ConductorRayDenominator.fullMonic o f) i.val
private def selected : ConductorRayDenominator.DenominatorSeed 17 packet.degree 2 :=
  ⟨2,den,d,u,seedInverse⟩
private def liftSource : LiftRay 17 packet.degree 2 := ⟨selected,1,1,x⟩

private theorem denSquare : readVector Hm den = tailPoly Hm f * tailPoly Hm f := by
  apply (ConductorRayDenominator.squareFlag_exact Hm den f).mp
  simp only [ConductorRayDenominator.squareFlag,List.all_eq_true,List.mem_finRange,true_implies]
  intro j
  exact (Hm.eq_spec _ _).mpr rfl

/-- The selected denominator actually produces the very ray whose local
    unit is compiled above. No prior RayInput or projected value is an input. -/
theorem composed_selected_ray :
    ConductorRayDenominator.produceProjected packet t 3 1 1 selected = some (input,bw) := by
  apply (ConductorRayDenominator.produceProjected_exact packet authentic_packet t
    (by decide +kernel) 1 1 selected input bw).mpr
  refine ⟨f,denSquare,?_⟩
  have h : ConductorRayComplement.produceRay packet t 3 1 1 ⟨2,f,d,u,seedInverse⟩ =
      some input := by
    have he : (compile o f d u seedInverse zw 3 1 1).map
        (fun v => (⟨2,f,v⟩ : RayInput 17 packet.degree 2)) = some input := by
      rw [localCompiled]
      rfl
    have hz : constantVec (cycloOps packet) (1+1)
        (fun j : Fin packet.degree => packet.mark[j.val]) = zw := rfl
    simpa only [ConductorRayComplement.produceRay,o,hz] using he
  rw [ConductorRayComplement.produceProjected]
  simp only [selected]
  rw [h,Option.bind_some,literal_projected_denominator]
  rfl

/-- The actual outer row caller, bound to the returned selected ray,
    emits the checked nonzero first column and zero second column. -/
theorem actual_selected_row :
    run packet t 3 0 jImage [liftSource] = some (emit packet t base a bw o.one) := by
  have hF := fromRay_exact_of_projected packet t 3 base liftSource input a bw
    composed_selected_ray rfl literal_cross_numerator
  have ho (y : Hilbert 17 packet.degree 2) : o.mul y o.one=y := by
    apply (hilbertModel_injective packet authentic_packet t)
    change Hm.read (o.mul y o.one) = Hm.read y
    rw [Hm.mul_spec,Hm.one_spec,mul_one]
  apply (run_exact packet t 3 0 jImage [liftSource] _).mpr
  refine ⟨by decide,baseGuard,(a,bw),?_,?_⟩
  · change products packet t 3 base [liftSource] = _
    rw [products,hF,Option.bind_some,products,Option.map_some]
    change some (o.mul a o.one,o.mul bw o.one) = some (a,bw)
    rw [ho a,ho bw]
  · have hOne : powerOps o zw 0 = o.one := by
      apply hilbertModel_injective packet authentic_packet t
      change Hm.read (powerOps o zw 0) = Hm.read o.one
      rw [powerOps_read Hm,pow_zero,Hm.one_spec]
    change emit packet t base a bw o.one = emit packet t base a bw (powerOps o zw 0)
    rw [hOne]

open NativeKernel
open ConductorRayCrossKernel (Case Entry Width)
open ConductorPrimaryFinish

private def c : Case 17 packet.degree 2 := ⟨0,jImage,[liftSource]⟩
private def row := emit packet t base a bw o.one
private def e : Entry 17 packet.degree 2 := (c,row)
private def es : List (Entry 17 packet.degree 2) := [e]

private theorem gathered : ConductorRayCrossKernel.gather packet t 3 [c] = some es := by
  change (ConductorRayCrossRow.run packet t 3 0 jImage [liftSource]).bind _ = some es
  rw [actual_selected_row]
  rfl

private def c0 : Hilbert 17 packet.degree 2 := ![![3,16],![9,14]]
private def c1 : Hilbert 17 packet.degree 2 := ![![11,2],![16,6]]

private theorem rawcols (j : Fin 2) : row.columns j = ![c0,c1] j := by
  funext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> decide +kernel

private def compact : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  Matrix.of ![![3,1,11,15],![16,4,2,9],![9,3,16,11],![14,12,6,10]]

/-- Actual emitted columns, expanded in the original prime-field order. -/
theorem native_matrix : ConductorRayCrossKernel.matrix packet es = compact := by
  change ConductorRayCrossKernel.matrix packet [(c,row)] = compact
  have er : row = ⟨a,bw,![c0,c1]⟩ :=
    congrArg (fun z => Row.mk a bw z) (funext rawcols)
  rw [er]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Only the 4-by-4 prime-field matrix is reduced by the kernel's
    decision procedure. The surrounding callbacks are composed symbolically. -/
theorem first_native_column :
    ((buildFirstPassKernel compact (by decide : 0 < 4)).bind fun out =>
      if hn : 0 < 4 - out.pivots then some (out.nativeColumn ⟨0,hn⟩) else none) =
      some (![2,0,1,0] : Fin 4 → ZMod 17) := by
  decide +kernel

private theorem residual_zero : residual o base a bw o.one sol = o.zero := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem passes_sol : ConductorRayCrossKernel.passes packet t es sol = true := by
  have hn : o.eq sol o.zero = false := by decide +kernel
  change (!o.eq sol o.zero && (o.eq (residual o base a bw o.one sol) o.zero && true)) = true
  rw [hn,residual_zero,show o.eq o.zero o.zero = true from (Hm.eq_spec _ _).mpr rfl]
  rfl

private theorem finRange_zero {n : Nat} (hn : 0 < n) :
    ∃ rest, List.finRange n = (⟨0,hn⟩ : Fin n) :: rest := by
  cases n with
  | zero => omega
  | succ k => exact ⟨_,List.finRange_succ⟩

private def expected : Fin (Width 2 packet.degree es.length) → ZMod 17 := ![2,0,1,0]

theorem solved_word : ConductorRayCrossKernel.solve packet t es = some sol := by
  have hx := first_native_column
  rw [← native_matrix] at hx
  change ((buildFirstPassKernel (ConductorRayCrossKernel.matrix packet es)
    (ConductorRayCrossKernel.width_pos _ _ _)).bind fun out =>
      if hn : 0 < Width 2 packet.degree es.length - out.pivots
      then some (out.nativeColumn ⟨0,hn⟩) else none) = some expected at hx
  cases ho : buildFirstPassKernel (ConductorRayCrossKernel.matrix packet es)
      (ConductorRayCrossKernel.width_pos _ _ _) with
  | none => rw [ho] at hx; contradiction
  | some out =>
    rw [ho,Option.bind_some] at hx
    by_cases hh : 0 < Width 2 packet.degree es.length - out.pivots
    · rw [dite_eq_left hh,Option.some.injEq] at hx
      let i : Fin (Width 2 packet.degree es.length - out.pivots) := ⟨0,hh⟩
      have hw : ConductorRayCrossKernel.word (rows := es.length) (out.nativeColumn i) = sol := by
        change ConductorRayCrossKernel.word (rows := es.length) (out.nativeColumn ⟨0,hh⟩) = sol
        rw [hx]
        funext a b
        fin_cases a <;> fin_cases b <;> decide +kernel
      have hi : firstCertifiedTest
          (fun j => ConductorRayCrossKernel.passes packet t es
            (ConductorRayCrossKernel.word (rows := es.length) (out.nativeColumn j)) = true)
          (List.finRange _) = some i := by
        obtain ⟨rest,hrest⟩ := finRange_zero hh
        rw [hrest,firstCertifiedTest,ite_eq_left (hw.symm ▸ passes_sol)]
      exact (ConductorRayCrossKernel.solve_exact packet t es sol).mpr ⟨out,i,ho,hi,hw.symm⟩
    · rw [dite_eq_right hh] at hx
      contradiction

theorem actual_caller : ConductorRayCrossKernel.run packet t 3 [c] = some (es,sol) :=
  (ConductorRayCrossKernel.run_exact packet t 3 [c] es sol).mpr ⟨gathered,solved_word⟩

private def scalarCoeff : Base 17 packet.degree := ![9,14]
private def scalar : Word packet := #v[9,14]
private def outWord : Word packet := #v[6,15]
private def combined := ConductorRayRetainedFinish.assembled packet t 3 sol bw

private theorem raw_scalar :
    o.mul (powerOps o sol 3) bw = constantVec ok 2 scalarCoeff := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Exact scalar readback on the actual solved word and retained B. -/
theorem actual_scalar : scalarAt packet combined = some scalar := by
  change scalarAt packet (toHilbertRows packet (o.mul (powerOps o sol 3) bw)) = some scalar
  rw [raw_scalar]
  decide +kernel

theorem unchanged_anchor_accepts : finish 3 packet false scalar = some outWord := by
  decide +kernel

private def site : ConductorHilbertCaller.SharedSite := ⟨13,2⟩
private def horizontal : ConductorRayRetainedFinish.Output (h := 1) packet :=
  ⟨es,sol,combined,scalar,outWord⟩

/-- Exact accepted output of the unchanged horizontal caller on the
    original selected p17 site. Ray and Hilbert data are synthetic. -/
theorem actual_first_site_accepted :
    ConductorRayRetainedFinish.run packet t 59 3 false 13 2 [c] = some (site,horizontal) := by
  apply (ConductorRayRetainedFinish.run_exact packet t 59 3 false 13 2 [c] site horizontal).mpr
  refine ⟨ConductorRayRetainedFinishKernelFixture.actual_shared_site,rfl,rfl,?_⟩
  apply (ConductorRayRetainedFinish.atSite_exact packet t 3 false site [c] horizontal).mpr
  refine ⟨rfl,ConductorRayRetainedFinishKernelFixture.actual_horizontal_route,
    es,sol,actual_caller,?_⟩
  apply (ConductorRayRetainedFinish.finishComputed_exact packet t 3 false es sol horizontal).mpr
  have hB : o.eq bw bw = true := (Hm.eq_spec _ _).mpr rfl
  refine ⟨e,scalar,outWord,rfl,?_,actual_scalar,unchanged_anchor_accepts,rfl⟩
  change (o.eq bw bw && true) = true
  rw [hB]
  rfl

private def receipt : ConductorRayWorkingFinish.Receipt (h := 1) packet := ⟨site,horizontal⟩

theorem actual_working_result :
    ConductorRayWorkingFinish.run packet t 59 3 false 13 2 [c] = some receipt :=
  (ConductorRayWorkingFinish.run_exact packet t 59 3 false 13 2 [c] receipt).mpr
    actual_first_site_accepted

/-- Reuse the accepted generator in its literal original working-field
    representation; the power read reproduces the original [0,1] mark. -/
theorem actual_working_power :
    (ConductorRayWorkingFinish.generator packet authentic_packet receipt).word = #v[6,15] ∧
    ((ConductorRayWorkingFinish.generator packet authentic_packet receipt)^3).word = #v[0,1] ∧
    orderOf (ConductorRayWorkingFinish.generator packet authentic_packet receipt) = 9 := by
  have h := ConductorRayWorkingFinish.run_working_anchor packet authentic_packet t 59 false 13 2
    [c] receipt actual_working_result
  exact ⟨rfl,congrArg (fun x => x.word) h.2.2.2.2.1,h.2.2.2.2.2⟩

open scoped BigOperators

noncomputable def actualPrimaryPacket : RiemannRoch.PrimaryPacket.Packet 17 3 :=
  ConductorRayWorkingFinish.primaryPacketOfRun packet authentic_packet t 59 false 13 2
    [c] receipt actual_working_result

theorem actual_primary_words :
    actualPrimaryPacket.modulus = packet.modulus ∧
    actualPrimaryPacket.deckWord = ExactMonic.poly packet.degree (NativeFrobenius.read packet.mark) ∧
    actualPrimaryPacket.omegaWord = ExactMonic.poly packet.degree
      (NativeFrobenius.read (#v[6,15] : Word packet)) := ⟨rfl,rfl,rfl⟩

private def originalLabels17 : Fin 3 → ZMod 17 := ![0,1,2]
private noncomputable def originalSource17 : (ZMod 17)[X] := ∏ j, (X - C (originalLabels17 j))

noncomputable def actualPrimaryFirst : RiemannRoch.PrimaryFirstWindow.Input 17 2 1
    (RiemannRoch.PrimaryPacket.Base actualPrimaryPacket) := by
  refine ConductorRayWorkingFinish.firstInputOfRun (n := 2) (d := 1)
    packet authentic_packet t 59 false 13 2 [c] receipt actual_working_result
    originalSource17 (monic_prod_X_sub_C originalLabels17 Finset.univ)
    (separable_prod_X_sub_C_iff.mpr (by decide :
      ∀ i j : Fin 3, originalLabels17 i = originalLabels17 j → i=j))
    (Splits.prod (fun _ _ => Splits.X_sub_C _)) ?_ (by decide) 0 ?_
  · unfold originalSource17
    rw [natDegree_prod_of_monic Finset.univ _ (fun i _ => monic_X_sub_C (originalLabels17 i))]
    simp
  · change originalSource17.eval 0 = 0
    rw [originalSource17,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp [originalLabels17])

theorem actual_primary_first_omega :
    actualPrimaryFirst.omega = packet.value (#v[6,15] : Word packet) ∧
    actualPrimaryFirst.original.source = originalSource17 ∧
    actualPrimaryFirst.original.mark = algebraMap (ZMod 17) (RiemannRoch.PrimaryPacket.Base actualPrimaryPacket) 0 :=
  ⟨rfl,rfl,rfl⟩

#check literal_cross_numerator
#check literal_projected_denominator
#check composed_selected_ray
#check actual_selected_row
#check native_matrix
#check first_native_column
#check solved_word
#check actual_caller
#check actual_scalar
#check unchanged_anchor_accepts
#check actual_first_site_accepted
#check actual_working_result
#check actual_working_power

end ConductorRayWorkingFinishKernelFixture
