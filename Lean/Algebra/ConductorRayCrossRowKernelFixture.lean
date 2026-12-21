import FactorizationAlgebra.ConductorRayCrossRow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayCrossRowKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct

set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 8192

/-- Literal p17/r3 original mark with e=2 and primary valuation two. -/
def packet : Packet 17 := ⟨2,#v[1,1],#v[0,1],2,32,.higher⟩

private instance prime17RayCross : Fact (Nat.Prime 17) := ⟨by norm_num⟩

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

private instance cycloIrredCross : Fact (Irreducible packet.modulus) :=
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

private instance hilbertNontrivialCross : Nontrivial B := by
  have hm := tailPoly_monic Ck g
  have hd := tailPoly_degree Ck g
  apply AdjoinRoot.nontrivial
  change (tailPoly Ck g).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  decide

private def f := mono o (0 : Fin 3) (o.sub o.zero jw)
private def d := mono o (1 : Fin 3) zw
private def x := mono o (1 : Fin 3) (o.sub o.zero o.one)
private def u := mono o (1 : Fin 3) o.one
private noncomputable def Q : B[X] := tailPoly Hm f
private abbrev S := AdjoinRoot Q
private noncomputable def Y : S := AdjoinRoot.root Q
private noncomputable def jS : S := AdjoinRoot.of Q J
private noncomputable def zS : S := AdjoinRoot.of Q zB
private noncomputable def M : CoeffModel (R := S) (tailOps o f) := tailModel Hm (by decide) f

private theorem Q_eq : Q = X^3-C J := by
  rw [Q,tailPoly,f,readMono,Hm.sub_spec,Hm.zero_spec,zero_sub,readJ,map_neg]
  simp [sub_eq_add_neg]

private theorem evalQ (i : B →+* S) (s : S) : Q.eval₂ i s = s^3-i J := by
  let e := eval₂RingHom i s
  change e Q = _
  calc
    e Q = e (X^3-C J) := congrArg e Q_eq
    _ = _ := by rw [map_sub,map_pow]; simp only [e,coe_eval₂RingHom,eval₂_X,eval₂_C]

private theorem Y3 : Y^3=jS :=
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

private theorem readX : M.read x = -Y := by
  have h : M.read x = AdjoinRoot.of Q (Hm.read (o.sub o.zero o.one))*Y^(1:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 1 _
  rw [h,Hm.sub_spec,Hm.zero_spec,Hm.one_spec,zero_sub,map_neg,map_one,pow_one,neg_one_mul]

private theorem readU : M.read u = Y := by
  have h : M.read u = AdjoinRoot.of Q (Hm.read o.one)*Y^(1:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 1 o.one
  rw [h,Hm.one_spec,map_one,pow_one,one_mul]

private theorem deltaGuard : actionFlag o f d = true := by
  apply (actionFlag_exact Hm (by decide : 0<3) f d).mpr
  change Q.eval₂ (AdjoinRoot.of Q) (M.read d) = 0
  rw [evalQ,readD,mul_pow,zS3,Y3,one_mul]
  exact sub_self _

private theorem commonGuard : liftFlag o f base x = true := by
  apply (liftFlag_exact Hm (by decide : 0<3) f base σ baseRead x).mpr
  change Q.eval₂ ((AdjoinRoot.of Q).comp σ) (M.read x) = 0
  rw [evalQ,readX,(show Odd (3:Nat) from ⟨1,rfl⟩).neg_pow,Y3,RingHom.comp_apply,sigmaJ,map_neg]
  exact sub_self _

private noncomputable def δ : S →+* S := action Hm (by decide : 0<3) f d deltaGuard
private noncomputable def ρ : S →+* S := rayLift Hm (by decide : 0<3) f base σ baseRead x commonGuard

private theorem δY : δ Y = zS*Y :=
  (AdjoinRoot.lift_root ((actionFlag_exact Hm (by decide : 0<3) f d).mp deltaGuard)).trans readD

private theorem ρY : ρ Y = -Y :=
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
  rw [h1,h2,readD,readX,map_mul,ρY,ρZ,map_neg,δY,mul_neg]

private def a := o.sub o.zero jw

/-- Literal A·v cross-row numerator is produced by semilinear action on
    the represented ray word.  In this synthetic fixture A=−J. -/
theorem literal_cross_numerator : crossRead o f base d x u 3 = some a := by
  apply (crossRead_exact Hm (hilbertModel_injective packet authentic_packet t)
    f base σ baseRead d x u 3 a).mpr
  refine ⟨deltaGuard,commonGuard,commuteGuard,?_⟩
  have h : ρ (M.read u) * (M.read u)^(3-1) = AdjoinRoot.of Q (Hm.read a) := by
    have ha : Hm.read a = -J := by rw [a,Hm.sub_spec,Hm.zero_spec,zero_sub,readJ]
    rw [readU,ρY,ha,map_neg,neg_mul]
    change -(Y*Y^2) = -jS
    rw [← pow_succ',Y3]
  exact h

private def input : RayInput 17 packet.degree 2 := ⟨2,f,u⟩

theorem literal_projected_denominator : projectRay packet t 3 input = some jw := by
  have h : (M.read u)^3 = AdjoinRoot.of Q (Hm.read jw) := by
    rw [readU,Y3,readJ]
    rfl
  exact (projectRay_exact packet authentic_packet t input jw).mpr h

private def emitted : Option (Row 17 packet.degree 2) :=
  (projectRay packet t 3 input).bind fun b =>
    (crossRead o f base d x u 3).map fun a => emit packet t base a b o.one

theorem exact_emitted_row : emitted = some (emit packet t base a jw o.one) := by
  rw [emitted,literal_projected_denominator,Option.bind_some,literal_cross_numerator,Option.map_some]

theorem literal_columns :
    Hm.read ((emit packet t base a jw o.one).columns 0) = -(2*J) ∧
    Hm.read ((emit packet t base a jw o.one).columns 1) = 0 := by
  have ha : Hm.read a = -J := by rw [a,Hm.sub_spec,Hm.zero_spec,zero_sub,readJ]
  have h0 : (fun i : Fin 2 => if i=0 then ok.one else ok.zero) = o.one := by
    funext j
    fin_cases j <;> rfl
  have h1 : (fun i : Fin 2 => if i=1 then ok.one else ok.zero) = jw := rfl
  constructor
  · change Hm.read (residual o base a jw o.one
      (fun i : Fin 2 => if i=0 then ok.one else ok.zero)) = _
    rw [h0,residual_read Hm base σ baseRead,ha,Hm.one_spec,readJ,map_one,mul_one,one_mul,mul_one]
    rw [sub_eq_add_neg,← neg_add,two_mul]
  · change Hm.read (residual o base a jw o.one
      (fun i : Fin 2 => if i=1 then ok.one else ok.zero)) = _
    rw [h1,residual_read Hm base σ baseRead,ha,Hm.one_spec,readJ,sigmaJ,one_mul,neg_mul_neg,sub_self]

private def seedInverse := mono o (2 : Fin 3) jw

private theorem readSeedInverse : M.read seedInverse = jS * Y^2 := by
  have hh : M.read seedInverse = AdjoinRoot.of Q (Hm.read jw)*Y^(2:Nat) :=
    readMonoRoot Hm (by decide : 0<3) f 2 jw
  rw [hh,readJ]
  rfl

private theorem jS2 : jS^2 = 1 := by rw [jS,← map_pow,J2,map_one]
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
      _ = jS * (Y*Y^2) := by ac_rfl
      _ = 1 := by rw [← pow_succ',Y3,← pow_two,jS2]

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
    ConductorRayDenominator.produceProjected packet t 3 1 1 selected = some (input,jw) := by
  apply (ConductorRayDenominator.produceProjected_exact packet authentic_packet t
    (by decide +kernel) 1 1 selected input jw).mpr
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
    run packet t 3 0 jImage [liftSource] = some (emit packet t base a jw o.one) := by
  have hF := fromRay_exact_of_projected packet t 3 base liftSource input a jw
    composed_selected_ray rfl literal_cross_numerator
  have ho (y : Hilbert 17 packet.degree 2) : o.mul y o.one=y := by
    apply (hilbertModel_injective packet authentic_packet t)
    change Hm.read (o.mul y o.one) = Hm.read y
    rw [Hm.mul_spec,Hm.one_spec,mul_one]
  apply (run_exact packet t 3 0 jImage [liftSource] _).mpr
  refine ⟨by decide,baseGuard,(a,jw),?_,?_⟩
  · change products packet t 3 base [liftSource] = _
    rw [products,hF,Option.bind_some,products,Option.map_some]
    change some (o.mul a o.one,o.mul jw o.one) = some (a,jw)
    rw [ho a,ho jw]
  · have hOne : powerOps o zw 0 = o.one := by
      apply hilbertModel_injective packet authentic_packet t
      change Hm.read (powerOps o zw 0) = Hm.read o.one
      rw [powerOps_read Hm,pow_zero,Hm.one_spec]
    change emit packet t base a jw o.one = emit packet t base a jw (powerOps o zw 0)
    rw [hOne]

#check authentic_packet
#check baseGuard
#check deltaGuard
#check commonGuard
#check commuteGuard
#check literal_cross_numerator
#check literal_projected_denominator
#check exact_emitted_row
#check literal_columns
#check composed_selected_ray
#check actual_selected_row

end ConductorRayCrossRowKernelFixture
