module
public import FactorizationAlgebra.CanonicalPrimaryDigit

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

def PrimaryData.digits (S : PrimaryData p) : ℕ := S.k+1

theorem PrimaryData.period_eq_pow (S : PrimaryData p) : S.period = 2^S.digits := by
  simp [PrimaryData.period,PrimaryData.half,PrimaryData.digits,pow_succ,Nat.mul_comm]

def inverseLadder (u : F p) : (m : ℕ) → Vector (F p) (m+1)
  | 0 => #v[u⁻¹]
  | m+1 =>
      let v := inverseLadder u m
      v.push (v[m]^2)

private theorem inverseLadder_correct (u : F p) (m j : ℕ) (hj : j < m+1) :
    (inverseLadder u m)[j]'hj = (u^(2^j))⁻¹ := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    simp [inverseLadder]
  | succ m ih =>
    rw [inverseLadder]
    by_cases h : j < m+1
    · rw [Vector.getElem_push_lt h]
      exact ih j h
    · have h' : j=m+1 := by omega
      subst j
      rw [Vector.getElem_push_eq,ih m (by omega),show 2^(m+1)=2^m*2 by rw [pow_succ],pow_mul,inv_pow]

def inverseLookup (S : PrimaryData p) : ℕ → F p :=
  let v := inverseLadder S.u S.k
  fun j => if hj : j < S.digits then v[j] else 0

private theorem inverseLookup_correct (S : PrimaryData p) (j : ℕ) (hj : j < S.digits) :
    inverseLookup S j = (S.u^(2^j))⁻¹ := by
  simpa [inverseLookup,hj] using inverseLadder_correct S.u S.k j hj

noncomputable def tensorMul (h : (F p)[X]) (x y : Bi p) : Bi p :=
  reduceTensor h (x*y)

private theorem at_mul {h : (F p)[X]} {x y : F p} (hx : h.IsRoot x) (hy : h.IsRoot y)
    (A B : Bi p) : atPair (tensorMul h A B) x y = atPair A x y * atPair B x y := by
  rw [tensorMul,reduceTensor_preserves_pair _ hx hy]
  exact map_mul (pairHom x y) _ _

noncomputable def squareRounds (h : (F p)[X]) (z : Bi p) : ℕ → Bi p
  | 0 => z
  | n+1 =>
      let w := squareRounds h z n
      tensorMul h w w

private theorem squareRounds_eval {h : (F p)[X]} {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) (z : Bi p) (n : ℕ) :
    atPair (squareRounds h z n) x y = (atPair z x y)^(2^n) := by
  induction n with
  | zero => simp [squareRounds]
  | succ n ih => rw [squareRounds,at_mul hx hy,ih,pow_succ,pow_mul,pow_two]

noncomputable def correcting (h : (F p)[X]) (inv : ℕ → F p) (e : Bi p) :
    ℕ → List (Bi p) → Bi p
  | _, [] => e
  | a,d::ds => tensorMul h (e+scalarLift (inv a-1)*d) (correcting h inv e (a+1) ds)

/-- Manuscript binary109, on the actual original tensor quotient.  The
list of instructions is evaluated in the fixed chart; only the final
high bit leaves this internal controller. -/
noncomputable def digitRounds (h : (F p)[X]) (inv : ℕ → F p) (e : Bi p) :
    ℕ → ℕ → ℕ → Bi p → List (Bi p)
  | 0,_,_,_ => []
  | _+1,_,0,_ => []
  | _+1,_,1,z => [reduceTensor h (scalarLift ((2 : F p)⁻¹)*(e-z))]
  | fuel+1,a,m+2,z =>
      let b := (m+2)/2
      let c := m+2-b
      let low := digitRounds h inv e fuel (a+c) b (squareRounds h z c)
      let high := digitRounds h inv e fuel (a+b) c (tensorMul h z (correcting h inv e a low))
      low++high

private def bitVal (x : F p) : ℕ := if x=1 then 1 else 0

private def wordVal : List (F p) → ℕ
  | [] => 0
  | x::xs => bitVal x+2*wordVal xs

private theorem wordVal_append (xs ys : List (F p)) :
    wordVal (xs++ys) = wordVal xs+2^xs.length*wordVal ys := by
  induction xs with
  | nil => simp [wordVal]
  | cons x xs ih =>
    simp only [List.cons_append,wordVal,ih,List.length_cons,pow_succ]
    ring

private theorem wordVal_lt (xs : List (F p)) : wordVal xs < 2^xs.length := by
  induction xs with
  | nil => simp [wordVal]
  | cons x xs ih =>
    have H : bitVal x ≤ 1 := by unfold bitVal; split <;> decide
    simp only [wordVal,List.length_cons,pow_succ]
    omega

private theorem correcting_eval {h : (F p)[X]} {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) (S : PrimaryData p) (e : Bi p)
    (he : atPair e x y = 1) (a : ℕ) (ds : List (Bi p))
    (hcap : a+ds.length ≤ S.digits)
    (hb : ∀ d ∈ ds, atPair d x y = 0 ∨ atPair d x y = 1) :
    atPair (correcting h (inverseLookup S) e a ds) x y =
      (S.u^(2^a * wordVal (ds.map (fun d => atPair d x y))))⁻¹ := by
  induction ds generalizing a with
  | nil => simp [correcting,he,wordVal]
  | cons d ds ih =>
    simp only [List.length_cons] at hcap
    have ha : a < S.digits := by omega
    have hc : a+1+ds.length ≤ S.digits := by omega
    have hw := ih (a+1) hc (fun d hd => hb d (List.mem_cons_of_mem _ hd))
    rw [correcting,at_mul hx hy,hw]
    change pairHom x y (e + scalarLift (inverseLookup S a-1)*d) * _ = _
    rw [map_add,map_mul,pairHom_scalar,inverseLookup_correct S a ha]
    change (atPair e x y + ((S.u^(2^a))⁻¹-1)*atPair d x y) * _ = _
    rw [he]
    have hexp : 2^a*wordVal ((d::ds).map (fun d => atPair d x y)) =
        2^a*bitVal (atPair d x y) + 2^(a+1)*wordVal (ds.map (fun d => atPair d x y)) := by
      simp only [List.map_cons,wordVal,pow_succ]
      ring
    rw [hexp,pow_add S.u,mul_inv_rev]
    rcases hb d List.mem_cons_self with h | h
    · simp [h,bitVal]
    · simp [h,bitVal]
      ring

private theorem primary_ne_zero (S : PrimaryData p) : S.u ≠ 0 := by
  intro H
  have E := S.pow_period
  rw [H,zero_pow (Nat.ne_of_gt S.period_pos)] at E
  exact zero_ne_one E

private theorem low_exponent (S : PrimaryData p) (a b c i : ℕ) (H : a+b+c=S.digits) :
    (S.u^(2^a*i))^(2^c) = S.u^(2^(a+c)*(i%2^b)) := by
  have hpow : 2^(a+c)*2^b = 2^S.digits := by
    rw [← pow_add,show a+c+b=S.digits by omega]
  have hi : i = i%2^b + 2^b*(i/2^b) := (Nat.mod_add_div i (2^b)).symm
  calc
    _ = S.u^(2^(a+c)*i) := by
      rw [← pow_mul,pow_add]
      congr 1
      ring
    _ = S.u^(2^(a+c)*(i%2^b)+2^S.digits*(i/2^b)) := by
      congr 1
      calc
        _ = 2^(a+c)*(i%2^b+2^b*(i/2^b)) := congrArg (fun q => 2^(a+c)*q) hi
        _ = _ := by rw [← hpow]; ring
    _ = _ := by rw [pow_add S.u,← S.period_eq_pow,pow_mul S.u S.period,S.pow_period,one_pow,mul_one]

private theorem high_exponent (S : PrimaryData p) (a b i : ℕ) :
    S.u^(2^a*i)*(S.u^(2^a*(i%2^b)))⁻¹ = S.u^(2^(a+b)*(i/2^b)) := by
  have hi : i = i%2^b + 2^b*(i/2^b) := (Nat.mod_add_div i (2^b)).symm
  have H : 2^a*i = 2^a*(i%2^b)+2^(a+b)*(i/2^b) := by
    calc
      _ = 2^a*(i%2^b + 2^b*(i/2^b)) := congrArg (fun q => 2^a*q) hi
      _ = _ := by rw [pow_add]; ring
  rw [H,pow_add S.u,mul_comm (S.u^(2^a*(i%2^b))),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (primary_ne_zero S)),mul_one]

private theorem digitRounds_live {h : (F p)[X]} {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) (S : PrimaryData p) (htwo : (2 : F p) ≠ 0)
    (e : Bi p) (he : atPair e x y = 1) (fuel a m i : ℕ) (z : Bi p)
    (hm : 0 < m) (hcap : m ≤ fuel) (ha : a+m=S.digits) (hi : i<2^m)
    (hz : atPair z x y = S.u^(2^a*i)) :
    let ds := digitRounds h (inverseLookup S) e fuel a m z
    ds.length = m ∧ wordVal (ds.map (fun d => atPair d x y)) = i ∧
      ∀ d ∈ ds, atPair d x y = 0 ∨ atPair d x y = 1 := by
  induction fuel generalizing a m i z with
  | zero => omega
  | succ fuel ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hak : a = S.k := by unfold PrimaryData.digits at ha; omega
        have hI : i=0 ∨ i=1 := by norm_num at hi; omega
        have H : atPair (reduceTensor h (scalarLift ((2 : F p)⁻¹)*(e-z))) x y =
            (2 : F p)⁻¹*(1-S.u^(2^a*i)) := by
          rw [reduceTensor_preserves_pair _ hx hy]
          change pairHom x y (scalarLift ((2 : F p)⁻¹)*(e-z)) = _
          rw [map_mul,map_sub,pairHom_scalar]
          exact congrArg ((2 : F p)⁻¹ * ·) (congrArg₂ (· - ·) he hz)
        rcases hI with rfl | rfl
        · have hb : atPair (reduceTensor h (scalarLift ((2 : F p)⁻¹)*(e-z))) x y = 0 := by
            rw [H,mul_zero,pow_zero,sub_self,mul_zero]
          simp [digitRounds,hb,wordVal,bitVal]
        · have hb : atPair (reduceTensor h (scalarLift ((2 : F p)⁻¹)*(e-z))) x y = 1 := by
            rw [H,mul_one,hak,show 2^S.k = S.half from rfl,S.half_pow]
            rw [show (1 : F p) - (-1) = 2 by ring,inv_mul_cancel₀ htwo]
          simp [digitRounds,hb,wordVal,bitVal]
      | succ m =>
        let M := m+2
        let b := M/2
        let c := M-b
        have hl : 0 < b := by dsimp [b,M]; omega
        have hr : 0 < c := by dsimp [c,b,M]; omega
        have hsum : b+c = M := by dsimp [c,b,M]; omega
        have hbcap : b ≤ fuel := by omega
        have hccap : c ≤ fuel := by omega
        let l := i%2^b
        let r := i/2^b
        have hl' : l < 2^b := Nat.mod_lt _ (by positivity)
        have hr' : r < 2^c := by
          apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).mpr
          rw [← pow_add,show c+b=M by omega]
          exact hi
        let ds := digitRounds h (inverseLookup S) e fuel (a+c) b (squareRounds h z c)
        have hds := ih (a+c) b l (squareRounds h z c) hl hbcap (by omega) hl' (by
          rw [squareRounds_eval hx hy,hz,low_exponent S a b c i (by omega)])
        obtain ⟨hlength,hval,hbit⟩ := hds
        change ds.length = b at hlength
        change wordVal (ds.map fun d => atPair d x y) = l at hval
        change ∀ d ∈ ds, atPair d x y = 0 ∨ atPair d x y = 1 at hbit
        let z' := tensorMul h z (correcting h (inverseLookup S) e a ds)
        have hz' : atPair z' x y = S.u^(2^(a+b)*r) := by
          change atPair (tensorMul h z (correcting h (inverseLookup S) e a ds)) x y = _
          rw [at_mul hx hy,hz,correcting_eval hx hy S e he a ds (by omega) hbit,hval]
          exact high_exponent S a b i
        let es := digitRounds h (inverseLookup S) e fuel (a+b) c z'
        obtain ⟨hrlen,hrval,hrbit⟩ := ih (a+b) c r z' hr hccap (by omega) hr' hz'
        change es.length = c at hrlen
        change wordVal (es.map fun d => atPair d x y) = r at hrval
        change ∀ d ∈ es, atPair d x y = 0 ∨ atPair d x y = 1 at hrbit
        change (ds++es).length = M ∧ wordVal ((ds++es).map (fun d => atPair d x y)) = i ∧ _
        refine ⟨by rw [List.length_append,hlength,hrlen,hsum],?_,?_⟩
        · rw [List.map_append,wordVal_append,hval,hrval,List.length_map,hlength]
          exact Nat.mod_add_div i (2^b)
        · intro d hd
          exact (List.mem_append.mp hd).elim (hbit d) (hrbit d)

private theorem digitRounds_zero {h : (F p)[X]} {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) (inv : ℕ → F p) (e : Bi p)
    (he : atPair e x y = 0) (fuel a m : ℕ) (z : Bi p) (hz : atPair z x y = 0) :
    ∀ d ∈ digitRounds h inv e fuel a m z, atPair d x y = 0 := by
  induction fuel generalizing a m z with
  | zero => simp [digitRounds]
  | succ fuel ih =>
    cases m with
    | zero => simp [digitRounds]
    | succ m =>
      cases m with
      | zero =>
        intro d hd
        have E : d = reduceTensor h (scalarLift ((2 : F p)⁻¹)*(e-z)) := by
          simpa [digitRounds] using hd
        rw [E,reduceTensor_preserves_pair _ hx hy]
        change pairHom x y (scalarLift ((2 : F p)⁻¹)*(e-z)) = _
        rw [map_mul,map_sub,pairHom_scalar]
        change (2 : F p)⁻¹*(atPair e x y-atPair z x y) = _
        rw [he,hz,sub_self,mul_zero]
      | succ m =>
        let b := (m+2)/2
        let c := m+2-b
        let ds := digitRounds h inv e fuel (a+c) b (squareRounds h z c)
        let z' := tensorMul h z (correcting h inv e a ds)
        let es := digitRounds h inv e fuel (a+b) c z'
        have hd0 : atPair (squareRounds h z c) x y = 0 := by
          rw [squareRounds_eval hx hy,hz,zero_pow (by positivity)]
        have he0 : atPair z' x y = 0 := by
          change atPair (tensorMul h z (correcting h inv e a ds)) x y = _
          rw [at_mul hx hy,hz,zero_mul]
        intro d hd
        change d ∈ ds++es at hd
        exact (List.mem_append.mp hd).elim (ih _ _ _ hd0 d) (ih _ _ _ he0 d)

private theorem wordVal_last (xs : List (F p)) :
    bitVal (xs.getLastD 0) = wordVal xs / 2^(xs.length-1) := by
  induction xs using List.reverseRecOn with
  | nil => simp [wordVal,bitVal]
  | append_singleton xs x _ =>
    rw [List.getLastD_concat,List.length_append, List.length_singleton,Nat.add_sub_cancel,
      wordVal_append]
    simp only [wordVal,mul_zero,add_zero]
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (wordVal_lt xs),zero_add]

private theorem last_value_of_all {A : Type*} (q : A → Prop) (xs : List A) (z : A)
    (hz : q z) (H : ∀ a ∈ xs, q a) : q (xs.getLastD z) := by
  induction xs using List.reverseRecOn with
  | nil => exact hz
  | append_singleton xs a _ =>
    rw [List.getLastD_concat]
    exact H a (List.mem_append.mpr (Or.inr List.mem_cons_self))

noncomputable def initialMask (h : (F p)[X]) : Bi p :=
  reduceTensor h (unitMask p)

noncomputable def initialState (S : PrimaryData p) (h : (F p)[X]) : Bi p :=
  reduceTensor h ((delta p)^S.t)

private theorem initialState_eval (S : PrimaryData p) {h : (F p)[X]} {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) :
    atPair (initialState S h) x y = (x-y)^S.t := by
  rw [initialState,reduceTensor_preserves_pair _ hx hy]
  change pairHom x y ((delta p)^S.t) = _
  rw [map_pow]
  exact congrArg (· ^ S.t) (atPair_delta x y)

/-- Only the highest digit of the existing binary109 tensor loop is exported.
All operations remain in the original normalized tensor coordinates. -/
noncomputable def binaryPrimaryDigit (S : PrimaryData p) (h : (F p)[X]) : Bi p :=
  let inv := inverseLookup S
  let e := initialMask h
  let z := initialState S h
  reduceTensor h ((digitRounds h inv e S.digits 0 S.digits z).getLastD 0)

theorem binaryPrimaryDigit_authentic (S : PrimaryData p) (h : (F p)[X]) (htwo : (2 : F p) ≠ 0) :
    AuthenticDigit S h (binaryPrimaryDigit S h) := by
  let e := initialMask h
  let z := initialState S h
  let ds := digitRounds h (inverseLookup S) e S.digits 0 S.digits z
  have E {x y : F p} (hx : h.IsRoot x) (hy : h.IsRoot y) :
      atPair (binaryPrimaryDigit S h) x y = atPair (ds.getLastD 0) x y :=
    reduceTensor_preserves_pair _ hx hy
  have hE {x y : F p} (hx : h.IsRoot x) (hy : h.IsRoot y) :
      atPair e x y = if x=y then 0 else 1 := by
    change atPair (reduceTensor h (unitMask p)) x y = _
    rw [reduceTensor_preserves_pair _ hx hy,atPair_mask]
  have hzero (x y : F p) : atPair (0 : Bi p) x y = 0 := map_zero (pairHom x y)
  constructor
  · intro x hx
    rw [E hx hx]
    have hm : atPair e x x = 0 := by rw [hE hx hx,ite_eq_left rfl]
    have hz : atPair z x x = 0 := by
      rw [show atPair z x x = _ from initialState_eval S hx hx,sub_self,
        zero_pow (Nat.ne_of_gt S.odd_t.pos)]
    exact last_value_of_all (fun d => atPair d x x = 0) ds 0 (hzero x x)
      (digitRounds_zero hx hx _ e hm _ _ _ z hz)
  · intro x hx y hy hne
    obtain ⟨i,hi,hu⟩ := S.power_cover (S.projected_power (sub_ne_zero.mpr hne))
    have hm : atPair e x y = 1 := by rw [hE hx hy,ite_eq_right hne]
    have hz : atPair z x y = S.u^(2^0*i) := by
      rw [show atPair z x y = _ from initialState_eval S hx hy,pow_zero,one_mul,hu]
    have H := digitRounds_live hx hy S htwo e hm S.digits 0 S.digits i z
      (by unfold PrimaryData.digits; omega) le_rfl (zero_add _) (S.period_eq_pow ▸ hi) hz
    obtain ⟨hLen,hVal,hbits⟩ := H
    change ds.length = S.digits at hLen
    change wordVal (ds.map fun d => atPair d x y) = i at hVal
    change ∀ d ∈ ds, atPair d x y = 0 ∨ atPair d x y = 1 at hbits
    have H := wordVal_last (ds.map fun d => atPair d x y)
    rw [List.length_map,hLen,hVal,show 2^(S.digits-1)=S.half by
      simp [PrimaryData.digits,PrimaryData.half]] at H
    have hlast : (ds.map (fun d => atPair d x y)).getLastD 0 =
        atPair (ds.getLastD 0) x y := by
      rw [← hzero x y,List.getLastD_map]
    rw [hlast] at H
    have hb := last_value_of_all (fun d => atPair d x y = 0 ∨ atPair d x y = 1)
      ds 0 (Or.inl (hzero x y)) hbits
    refine ⟨i,hi,hu,?_⟩
    rw [E hx hy]
    by_cases h : i < S.half
    · rw [ite_eq_left h]
      rcases hb with E' | E'
      · exact E'
      · rw [E',bitVal,ite_eq_left rfl,Nat.div_eq_of_lt h] at H
        omega
    · rw [ite_eq_right h]
      rcases hb with E' | E'
      · have P : 1 ≤ i/S.half := (Nat.le_div_iff_mul_le S.half_pos).mpr
          (by simpa using Nat.le_of_not_gt h)
        rw [E'] at H
        simp [bitVal] at H
        omega
      · exact E'

theorem binaryPrimaryDigit_canonical (S : PrimaryData p) (h : (F p)[X])
    (G : BalancedRootRecursion.SplitDomain h) (hp : 0 < h.natDegree) (htwo : (2 : F p) ≠ 0) :
    binaryPrimaryDigit S h = (initialDigit S h).repr := by
  apply tensor_bound_ext G hp
  · exact reduceTensor_bound G.monic _
  · exact initialDigit_bound S G.monic
  have H := binaryPrimaryDigit_authentic S h htwo
  have K := initialDigit_authentic S h
  intro x y hx hy
  by_cases E : x=y
  · subst y
    rw [H.diagonal x hx,K.diagonal x hx]
  · obtain ⟨i,hi,hu,hd⟩ := H.offDiagonal x hx y hy E
    obtain ⟨j,hj,hv,he⟩ := K.offDiagonal x hx y hy E
    have hji : j=i := S.pow_inj hj hi (hv.trans hu.symm)
    rw [hd,he,hji]
    rfl

section Callback
open BalancedRootRecursion
variable {Context : Type*}

theorem binary109_two_ne_zero_of_odd (hp : Odd p) : (2 : F p) ≠ 0 := by
  intro H
  have E : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp H
  have W := Nat.le_of_dvd (by decide : 0 < 2) E
  obtain ⟨k,hk⟩ := hp
  have hpone := (Fact.out : p.Prime).one_lt
  omega

noncomputable def SharedPrimaryBackend.binaryReference (W : SharedPrimaryBackend p Context) :
    RootedBackend p Context where
  ready := W.ready
  init c h := ⟨W.primary c,binaryPrimaryDigit (W.primary c) h⟩
  proper := W.proper
  authentic c h _ _ ho _ _ := binaryPrimaryDigit_authentic (W.primary c) h (binary109_two_ne_zero_of_odd ho)
  proper_exact := W.proper_exact

noncomputable def SharedPrimaryBackend.binaryPort (W : SharedPrimaryBackend p Context) :
    NativeBerlekampCaller.BalancedSplitPort p Context :=
  rootedBalancedPort W.binaryReference

theorem SharedPrimaryBackend.binaryPort_exact (W : SharedPrimaryBackend p Context)
    (c : Context) (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hn : 1 < h.natDegree) (hp : h.natDegree < p) :
    ∃ xs, W.binaryPort.run c h = some xs ∧ rootProduct xs = h ∧
      (xs : Multiset (F p)) = h.roots ∧ xs.Nodup ∧
      (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree :=
  rootedBalancedPort_exact W.binaryReference c h G hr ho hn hp

end Callback

section F41Control
private instance : Fact (Nat.Prime 41) := ⟨by decide⟩
private abbrev K41 := F 41

private def primary41 : PrimaryData 41 :=
  PrimaryData.ofHalfCheck 38 2 5 (by decide) ⟨2,rfl⟩ (by decide) (by decide)

private noncomputable def h41 : K41[X] := X*(X-C 1)

private theorem from_index41 {x y : K41} (hx : h41.IsRoot x) (hy : h41.IsRoot y)
    (hne : x ≠ y) (i : ℕ) (hi : i < primary41.period)
    (hval : primary41.u^i = (x-y)^primary41.t) :
    atPair (binaryPrimaryDigit primary41 h41) x y = if i < primary41.half then 0 else 1 := by
  obtain ⟨k,hk,hz,hbit⟩ := (binaryPrimaryDigit_authentic primary41 h41 (by decide)).offDiagonal x hx y hy hne
  have E : k = i := primary41.pow_inj hk hi (hz.trans hval.symm)
  simpa only [E] using hbit

-- The real uneven split b=1, c=2 at length 3; common order-8 scalar,
-- genuine input polynomial, opposite ordered pair, and diagonal.
example : atPair (binaryPrimaryDigit primary41 h41) 0 1 = (1:K41) ∧
    atPair (binaryPrimaryDigit primary41 h41) 1 0 = 0 ∧
    atPair (binaryPrimaryDigit primary41 h41) 1 1 = 0 := by
  have h0 : h41.IsRoot 0 := by simp [h41,IsRoot.def]
  have h1 : h41.IsRoot 1 := by simp [h41,IsRoot.def]
  have fwd := from_index41 h0 h1 (by decide) 4 (by decide) (by decide)
  have rev := from_index41 h1 h0 (by decide) 0 (by decide) (by decide)
  exact ⟨fwd.trans (by decide),rev.trans (by decide),
    (binaryPrimaryDigit_authentic primary41 h41 (by decide)).diagonal 1 h1⟩

end F41Control


end PrimeFieldFactorization.NativePrimaryTournament
