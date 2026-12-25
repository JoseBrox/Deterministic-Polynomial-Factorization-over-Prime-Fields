module

public import FactorizationAlgebra.RetainedFirstPairJets
public import FactorizationAlgebra.RetainedQuotientBranchFrame
public import FactorizationAlgebra.RetainedRootFreeBranchTemplate

/-! On the first ramified edge for ord_q(p)>1, the local source
values are native. The ordinary Bézout inverse exponent is computed
on integers and used on the same pair of bounded mark coordinates.
The checked first jets are reweighted without another Hasse read. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstNativePhase

open ExactMonic QuotientBranchResidues

/-- This inverse is in the public exponent modulus; ZMod.inv there
uses the integer extended Euclidean algorithm. If the residue is
zero, write the positive representative p−1 instead. -/
def exponent (p q : ℕ) : ℕ :=
  let v := ((q : ZMod (p-1))⁻¹).val
  if v = 0 then p-1 else v

theorem exponent_pos {p q : ℕ} (hp : 1 < p) : 0 < exponent p q := by
  unfold exponent
  dsimp only
  split <;> omega

theorem exponent_mul {p q : ℕ} (hp : 1 < p) (h : Nat.Coprime q (p-1)) :
    q * exponent p q ≡ 1 [MOD p-1] := by
  let : NeZero (p-1) := ⟨by omega⟩
  let a := (q : ZMod (p-1))⁻¹
  have H := ZMod.natCast_zmod_val a
  change (q * (if a.val = 0 then p-1 else a.val)) ≡ 1 [MOD p-1]
  by_cases hv : a.val = 0
  · rw [ite_eq_left hv,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_self,mul_zero,Nat.cast_one]
    rw [hv,Nat.cast_zero] at H
    calc
      0 = (q : ZMod (p-1)) * a := by rw [← H,mul_zero]
      _ = 1 := ZMod.coe_mul_inv_eq_one q h
  · rw [ite_eq_right hv,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,H,Nat.cast_one]
    exact ZMod.coe_mul_inv_eq_one q h

theorem coprime_of_order {p q : ℕ} (hp : 1 < p) (hq : q.Prime)
    (hE : 1 < orderOf (p : ZMod q)) : Nat.Coprime q (p-1) := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have H : ((p-1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p-1) q).mpr hd
  have hp1 : (p : ZMod q) = 1 := by
    have H' := congrArg (fun x : ℕ => (x : ZMod q)) (show (p-1)+1 = p by omega)
    rw [Nat.cast_add,H,zero_add,Nat.cast_one] at H'
    exact H'.symm
  rw [hp1,orderOf_one] at hE
  exact (Nat.lt_irrefl _ hE)

variable {K : Type} [Field K]

theorem power_of_fixed {p q : ℕ} (hp : 1 < p) (hq : 0 < q)
    (h : Nat.Coprime q (p-1)) (v : K) (hv : v^p = v) :
    (v^exponent p q)^q = v := by
  by_cases hz : v = 0
  · rw [hz,zero_pow (exponent_pos (q := q) hp).ne',zero_pow hq.ne']
  have H : v ^ (p-1) = 1 := by
    have H' : (v ^ (p-1))*v = 1*v := by
      rw [← pow_succ,show p-1+1 = p by omega,hv,one_mul]
    exact mul_right_cancel₀ hz H'
  rw [← pow_mul,Nat.mul_comm (exponent p q),pow_eq_pow_of_modEq (exponent_mul hp h) H,pow_one]

section ScalarPolicy
variable [DecidableEq K]

/-- Comparison with the old scalar port is only for this policy.
Outside native fixed scalars it preserves the supplied fallback. -/
def nativePolicy {p q : ℕ} (hp : 1 < p) (hq : 0 < q)
    (h : Nat.Coprime q (p-1)) (fallback : RetainedScalarRootPort K q) :
    RetainedScalarRootPort K q where
  run a := if a^p = a then some (a^exponent p q) else fallback.run a
  sound a γ hr := by
    split at hr
    · have hγ := Option.some.inj hr
      rw [← hγ]
      exact power_of_fixed hp hq h a ‹a^p = a›
    · exact fallback.sound _ _ hr
  complete a ha hx := by
    by_cases H : a^p = a
    · refine ⟨a^exponent p q, ?_⟩
      simp only [ite_eq_left H]
    · simpa only [ite_eq_right H] using fallback.complete a ha hx

theorem nativePolicy_fixed {p q : ℕ} (hp : 1 < p) (hq : 0 < q)
    (h : Nat.Coprime q (p-1)) (fallback : RetainedScalarRootPort K q)
    (a : K) (ha : a^p = a) :
    (nativePolicy hp hq h fallback).run a = some (a^exponent p q) := by
  simp [nativePolicy,ha]

end ScalarPolicy

section Arithmetic

variable {A : Type} (O : CoeffOps A)

/-- Retain the same selected diagonal and difference used by the
first pole reader. No root testing or enumeration is performed. -/
def source (c : FirstPairJets.Common A) (derivT : A) : A :=
  O.add c.diagonal (O.mul (O.mul (O.sub O.one c.diagonal) derivT) c.difference)

def reweight (grade : A) (J₀ : Packet A) : Packet A :=
  ⟨J₀.ok,O.mul grade J₀.value⟩

theorem reweight_exact [DecidableEq K] (R : FibreRead O K) (grade : A) (J₀ : Packet A) :
    specialize O R (reweight O grade J₀) =
      (specialize O R J₀).map (fun c => R.eval grade * c) := by
  unfold specialize reweight
  dsimp only
  rw [R.mul]
  split <;> rfl

end Arithmetic

section Mount
variable [DecidableEq K] {n s : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J

structure Prepared (A : Type) (q : ℕ) where
  scalar : A
  rho : A
  jets : (Fin q × Fin q) → Fin q → Packet A
  finite : (Fin q × Fin q) → Fin q → Packet A

/-- The optional grade-zero prefill bypasses the selected slot scan
while sharing the original phase, inverse, and all nonzero grades. -/
def mountWithAdmission (prefill checkLower checkShared : Bool) (f : DenseMaskRow K s)
    (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    Prepared (FirstPairJets.Word K d₀ e₀) Q :=
  let O := FirstPairJets.ops f d₀ e₀
  let C₀ := FirstPairJets.scalar f d₀ e₀
  let U := FirstPairJets.inner f d₀ e₀
  let T := FirstPairJets.outer f d₀ e₀
  let c := FirstPairJets.sharedWithCheck O cardK checkShared (O.sub U T) (hasse O C₀ U f 1)
  let a := source O c (hasse O C₀ T f 1)
  let ρ := power O a (exponent p Q)
  let grades := QuotientBranchFrame.grades O ρ
  let entries := Vector.ofFn fun b : J => Vector.ofFn fun s₀ : J => Vector.ofFn fun i : J =>
    if prefill && decide (b = 0) then
      ⟨O.one, if s₀.val+i.val=n then O.one else O.zero⟩
    else FirstPairJets.slotWithLowerGuard O cardK C₀ U f checkLower c d ζ s₀ b i
  let jets := fun sb i => entries[sb.2.val][sb.1.val][i.val]
  ⟨a,ρ,jets,fun sb i => reweight O (grades sb.2) (jets sb i)⟩


def mountWithChecks (prefill checkLower : Bool) (f : DenseMaskRow K s)
    (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    Prepared (FirstPairJets.Word K d₀ e₀) Q :=
  mountWithAdmission prefill checkLower true f p cardK d₀ e₀ d ζ

theorem mountWithAdmission_eq (prefill checkLower : Bool) (f : DenseMaskRow K s)
    (p cardK d₀ e₀ d : ℕ) (ζ : K)
    (hValid :
      let O := FirstPairJets.ops f d₀ e₀
      let C₀ := FirstPairJets.scalar f d₀ e₀
      let U := FirstPairJets.inner f d₀ e₀
      let T := FirstPairJets.outer f d₀ e₀
      (FirstPairJets.shared O cardK (O.sub U T) (hasse O C₀ U f 1)).valid = O.one) :
    mountWithAdmission (n := n) prefill checkLower false f p cardK d₀ e₀ d ζ =
      mountWithChecks prefill checkLower f p cardK d₀ e₀ d ζ := by
  simp only [mountWithChecks,mountWithAdmission,FirstPairJets.sharedWithCheck_eq _ _ _ _ hValid]
  rfl

/-- The previously exposed entry still checks lower Hasse probes. -/
def mountWithGradeZero (prefill : Bool) (f : DenseMaskRow K s)
    (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    Prepared (FirstPairJets.Word K d₀ e₀) Q :=
  mountWithChecks prefill true f p cardK d₀ e₀ d ζ

/-- Preserve grading, checks and output of the unchecked original mount. -/
def mount (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    Prepared (FirstPairJets.Word K d₀ e₀) Q :=
  mountWithGradeZero false f p cardK d₀ e₀ d ζ

/-- Literal equality of the whole prepared packet if grade-zero words
are already authenticated. This preserves the receiver's pivot order. -/
theorem mountWithChecks_eq (checkLower : Bool) (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K)
    (hfill : ∀ s₀ i : J, FirstPairJets.mount f cardK d₀ e₀ d ζ (s₀,0) i =
      ⟨(FirstPairJets.ops f d₀ e₀).one,
        if s₀.val+i.val=n then (FirstPairJets.ops f d₀ e₀).one
        else (FirstPairJets.ops f d₀ e₀).zero⟩)
    (hSame : ∀ (s₀ b i : J), b ≠ 0 →
      FirstPairJets.mountWithLowerGuard f checkLower cardK d₀ e₀ d ζ (s₀,b) i =
        FirstPairJets.mount f cardK d₀ e₀ d ζ (s₀,b) i) :
    mountWithChecks true checkLower f p cardK d₀ e₀ d ζ =
      mount (n := n) f p cardK d₀ e₀ d ζ := by
  let O := FirstPairJets.ops f d₀ e₀
  let C₀ := FirstPairJets.scalar f d₀ e₀
  let U := FirstPairJets.inner f d₀ e₀
  let T := FirstPairJets.outer f d₀ e₀
  let c := FirstPairJets.shared O cardK (O.sub U T) (hasse O C₀ U f 1)
  have he (b s₀ i : J) :
      (if b = 0 then ⟨O.one, if s₀.val+i.val=n then O.one else O.zero⟩
       else FirstPairJets.slotWithLowerGuard O cardK C₀ U f checkLower c d ζ s₀ b i) =
      FirstPairJets.slotWithLowerGuard O cardK C₀ U f true c d ζ s₀ b i := by
    by_cases h : b = 0
    · subst b
      rw [ite_eq_left rfl]
      exact (hfill s₀ i).symm
    · rw [ite_eq_right h]
      exact hSame s₀ b i h
  dsimp [O,C₀,U,T,c,FirstPairJets.shared] at he
  simp only [mount,mountWithGradeZero,mountWithChecks,mountWithAdmission,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_false,decide_eq_true_eq,he]


theorem mountWithGradeZero_eq (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K)
    (hfill : ∀ s₀ i : J, FirstPairJets.mount f cardK d₀ e₀ d ζ (s₀,0) i =
      ⟨(FirstPairJets.ops f d₀ e₀).one,
        if s₀.val+i.val=n then (FirstPairJets.ops f d₀ e₀).one
        else (FirstPairJets.ops f d₀ e₀).zero⟩) :
    mountWithGradeZero true f p cardK d₀ e₀ d ζ =
      mount (n := n) f p cardK d₀ e₀ d ζ :=
  mountWithChecks_eq true f p cardK d₀ e₀ d ζ hfill (fun _ _ _ _ => rfl)

theorem mount_jets (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) (sb : Ix) (i : J) :
    (mount f p cardK d₀ e₀ d ζ).jets sb i = FirstPairJets.mount f cardK d₀ e₀ d ζ sb i := by
  simp [mount,mountWithGradeZero,mountWithChecks,mountWithAdmission,FirstPairJets.mount,FirstPairJets.mountWithLowerGuard,FirstPairJets.shared]

theorem mount_rho (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    (mount (n := n) f p cardK d₀ e₀ d ζ).rho =
      power (FirstPairJets.ops f d₀ e₀) (mount (n := n) f p cardK d₀ e₀ d ζ).scalar
        (exponent p Q) := rfl

theorem mount_finite (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) (sb : Ix) (i : J) :
    let out := mount f p cardK d₀ e₀ d ζ
    out.finite sb i = reweight (FirstPairJets.ops f d₀ e₀)
      (QuotientBranchFrame.grades (FirstPairJets.ops f d₀ e₀) out.rho sb.2) (out.jets sb i) := rfl

/-- Actual grade-pack request: do not touch the retained same-grade
packet for an off-grade zero. -/
def solverRead {A : Type} (O : CoeffOps A) (out : Prepared A Q) (sb ij : Ix) : Packet A :=
  if ij.1 = sb.2 then out.finite sb ij.2 else ⟨O.one,O.zero⟩

end Mount

section NativeSource
variable {p : ℕ} [Fact p.Prime]
variable (ι : ZMod p →+* K) {G : (ZMod p)[X]} {F : K[X]} (hF : G.map ι = F)

include hF in
/-- Proof-only certification that the original split chart introduces
no off-native roots. No root enumeration is an input to the mount. -/
theorem original_root (hs : G.Splits) (hm : F.Monic) (t : K) (ht : F.IsRoot t) :
    ∃ a : ZMod p, G.IsRoot a ∧ ι a = t := by
  have H := (mem_roots hm.ne_zero).mpr ht
  rw [← hF, hs.roots_map_of_injective ι.injective] at H
  obtain ⟨a,ha,ha'⟩ := Multiset.mem_map.mp H
  have hn : G ≠ 0 := by
    intro hz
    exact hm.ne_zero (by rw [← hF,hz,Polynomial.map_zero])
  exact ⟨a,(mem_roots hn).mp ha,ha'⟩

theorem native_factor (v : ZMod p) : (ι v)^p = ι v := by
  rw [← map_pow,ZMod.pow_card]

variable [DecidableEq K]

include hF in
theorem native_residue (a b : ZMod p) :
    firstMarkBranchResidue F (ι a) (ι b) =
      ι (if b = a then 1 else G.derivative.eval a * (b-a)) := by
  rw [← hF,firstMarkBranchResidue,derivative_map,eval_map_apply]
  by_cases h : b = a
  · subst b
    simp
  · have H : ι b ≠ ι a := fun e => h (ι.injective e)
    simp [h,H,map_sub]

include hF in
theorem first_residue_fixed (hs : G.Splits) (hm : F.Monic) (t u : K)
    (ht : F.IsRoot t) (hu : F.IsRoot u) : (firstMarkBranchResidue F t u)^p = firstMarkBranchResidue F t u := by
  obtain ⟨a,_,rfl⟩ := original_root ι hF hs hm t ht
  obtain ⟨b,_,rfl⟩ := original_root ι hF hs hm u hu
  rw [native_residue ι hF]
  exact native_factor ι _

end NativeSource

section Exact

variable [DecidableEq K] [Fintype K] {n s : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
variable (hm : F.Monic) (hd : 1 < F.natDegree)
variable (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)
variable (cardK : ℕ) (hcard : cardK = Fintype.card K)
local notation "F₁" => (F.map (AdjoinRoot.of F))

noncomputable def fibre :
    FibreRead (FirstPairJets.ops f F.natDegree (F₁).natDegree) K :=
  FirstPairJets.model f hf hm hd (by rw [FirstPairJets.second_degree hm hd]; exact hd) t u ht hu

include hcard in
/-- Both words use the original prepared pair, including the actual
derivative at T, not the derivative at the evaluation mark U. -/
theorem mount_values (p d : ℕ) (ζ : K) :
    let R := fibre f hf hm hd t u ht hu
    let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
    R.eval out.scalar = firstMarkBranchResidue F t u ∧
    R.eval out.rho = (firstMarkBranchResidue F t u)^exponent p Q := by
  dsimp only
  let he : 1 < (F₁).natDegree := by rw [FirstPairJets.second_degree hm hd]; exact hd
  let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
  let R := fibre f hf hm hd t u ht hu
  let C₀ := FirstPairJets.scalar f F.natDegree (F₁).natDegree
  let U := FirstPairJets.inner f F.natDegree (F₁).natDegree
  let T := FirstPairJets.outer f F.natDegree (F₁).natDegree
  have hC (a : K) : R.eval (C₀ a) = a := FirstPairJets.model_scalar f hf hm hd he t u ht hu a
  have hU : R.eval U = u := FirstPairJets.model_inner f hf hm hd he t u ht hu
  have hT : R.eval T = t := FirstPairJets.model_outer f hf hm hd he t u ht hu
  have hDiff : R.eval (O.sub U T) = u-t := by rw [R.sub,hU,hT]
  have hD : R.eval (hasse O C₀ T f 1) = F.derivative.eval t := by
    rw [hasse_eval O R C₀ T t hC hT,denseMarkedHasse_exact,hf,taylor_coeff_one]
  let c := FirstPairJets.shared O cardK (O.sub U T) (hasse O C₀ U f 1)
  have hδ : R.eval c.diagonal = if u = t then 1 else 0 := by
    change R.eval (zeroBit O cardK (O.sub U T)) = _
    simp only [zeroBit_eval O cardK R hcard,hDiff,sub_eq_zero]
  have hS : R.eval (mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ).scalar =
     firstMarkBranchResidue F t u := by
    change R.eval (source O c (hasse O C₀ T f 1)) = _
    change R.eval (O.add c.diagonal (O.mul
      (O.mul (O.sub O.one c.diagonal) (hasse O C₀ T f 1)) (O.sub U T))) = _
    rw [R.add,R.mul,R.mul,R.sub,R.one]
    rw [hδ,hD,hDiff,firstMarkBranchResidue]
    by_cases H : u = t <;> simp [H]
  refine ⟨hS,?_⟩
  rw [mount_rho,power_eval O R,hS]

variable {p : ℕ} [Fact p.Prime] (ι : ZMod p →+* K) {G : (ZMod p)[X]}
variable (hF : G.map ι = F) (hG : G.Splits) (hs : F.Separable)

include hcard hF hG hs in
/-- A nonzero root of the native residue is returned on every original
pair. The qth power check is not an acquisition oracle. -/
theorem mount_native (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod Q)) (d : ℕ) (ζ : K) :
    let R := fibre f hf hm hd t u ht hu
    let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
    ∃ a : ZMod p, R.eval out.scalar = ι a ∧ a ≠ 0 ∧
      R.eval out.rho = ι (a^exponent p Q) ∧ (R.eval out.rho)^Q = R.eval out.scalar := by
  dsimp only
  obtain ⟨a,_,ha⟩ := original_root ι hF hG hm t ht
  obtain ⟨b,_,hb⟩ := original_root ι hF hG hm u hu
  let v : ZMod p := if b = a then 1 else G.derivative.eval a * (b-a)
  obtain ⟨h1,h2⟩ := mount_values (n := n) f hf hm hd t u ht hu cardK hcard p d ζ
  have hV : firstMarkBranchResidue F t u = ι v := by rw [← ha,← hb,native_residue ι hF]
  have hne : v ≠ 0 := by
    intro hz
    exact firstMarkBranchResidue_ne_zero hs t ht u (by rw [hV,hz,map_zero])
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨v,h1.trans hV,hne,?_,?_⟩
  · rw [h2,hV,map_pow]
  · rw [h2,h1,hV]
    exact power_of_fixed hp hq.pos (coprime_of_order hp hq hE) _ (native_factor ι v)

include hcard hF hG in
theorem same_old_policy (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort K Q) (d : ℕ) (ζ : K) :
    let hp := (Fact.out : p.Prime).one_lt
    let R := fibre f hf hm hd t u ht hu
    let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
    runFirstMarkBranchRoot (nativePolicy hp hq.pos (coprime_of_order hp hq hE) fallback)
      (F.derivative.eval t) t u = some (R.eval out.rho) := by
  dsimp only
  have H := (mount_values (n := n) f hf hm hd t u ht hu cardK hcard p d ζ).2
  rw [H]
  have fixed := first_residue_fixed ι hF hG hm t u ht hu
  unfold runFirstMarkBranchRoot
  by_cases Ht : u = t
  · simp [Ht,firstMarkBranchResidue]
  · simp only [firstMarkBranchResidue,Ht,ite_false] at *
    exact nativePolicy_fixed _ _ _ _ _ fixed

include hcard hF hG in
/-- In the reference ordered reader the same configured policy really
admits the whole table. The indexed observations here are proof-only;
the new bounded computation does not build that list. -/
theorem old_root_table (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort K Q) (d : ℕ) (ζ : K)
    {m : ℕ} (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) :
    let hp := (Fact.out : p.Prime).one_lt
    let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
    ∃ xs : Vector K m,
      runRoundedBranchRootTable (nativePolicy hp hq.pos (coprime_of_order hp hq hE) fallback)
        (firstMarkNormTargetRow f t) t tp = some xs ∧
      ∀ j : Fin m, xs[j.val] = (fibre f hf hm hd t (tp j) ht
        (firstMark_root_in_product tp hprod j)).eval out.rho := by
  dsimp only
  let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
  let a := fun j : Fin m =>
    (fibre f hf hm hd t (tp j) ht (firstMark_root_in_product tp hprod j)).eval out.rho
  refine ⟨Vector.ofFn a, ?_, fun _ => Vector.getElem_ofFn _⟩
  rw [MountedFirstFrame.rootTable_exact _ f hf]
  apply (firstMarkRootTable_exact _ _ _ _ _).mpr
  intro j
  rw [Vector.getElem_ofFn]
  exact same_old_policy (n := n) f hf hm hd t (tp j) ht (firstMark_root_in_product tp hprod j)
    cardK hcard ι hF hG hq hE fallback d ζ

include hcard hs in
/-- An unchanged finite slot at the old selected phase. In particular
a refused slot is not recoded as the legitimate value zero. -/
theorem finite_exact (hn : 1 < Q) (p d : ℕ) (ζ : K) (sb : Ix) (i : J) :
    let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
    let R := fibre f hf hm hd t u ht hu
    let out := mount f p cardK F.natDegree (F₁).natDegree d ζ
    specialize O R (out.finite sb i) =
      denseBranchColumnResidue ((MountedFirstFrame.rows hn f d ζ t i sb.2).1)
        u (firstMarkBranchWeight t u) ζ (R.eval out.rho) (denseMarkedHasse f u 1) sb.1 sb.2 := by
  dsimp only
  let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
  let R := fibre f hf hm hd t u ht hu
  let out := mount f p cardK F.natDegree (F₁).natDegree d ζ (n := n)
  change specialize O R (out.finite sb i) = _
  rw [mount_finite,reweight_exact O R,QuotientBranchFrame.grades_eval, mount_jets]
  have H : specialize O R (FirstPairJets.mount f cardK F.natDegree (F₁).natDegree d ζ sb i) = _ :=
    FirstPairJets.mount_exact f hf hm hd hs t u ht hu cardK hcard hn d ζ sb i
  rw [H]
  exact (denseBranchColumnResidue_reweight ((MountedFirstFrame.rows hn f d ζ t i sb.2).1)
    u (firstMarkBranchWeight t u) ζ (R.eval out.rho) (denseMarkedHasse f u 1) sb.1 sb.2).symm


include hcard hF hG hs in
/-- The actual old finite assembler's numerical input, slot for slot.
Only this comparison uses the old owner list. Same-grade slots use
the same policy-chosen phase, and the off-grade zero remains valid. -/
theorem solverRead_exact (hn : 1 < Q) (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort K Q) (d : ℕ) (ζ : K)
    {m : ℕ} (tp : Fin m → K) (j : Fin m) (hj : tp j = u)
    (xs : Vector K m)
    (hxs : runFirstMarkRootTable
      (nativePolicy (Fact.out : p.Prime).one_lt hq.pos
        (coprime_of_order (Fact.out : p.Prime).one_lt hq hE) fallback)
      (F.derivative.eval t) t tp = some xs) (sb ij : Ix) :
    let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
    let R := fibre f hf hm hd t u ht hu
    let out := mount f p cardK F.natDegree (F₁).natDegree d ζ
    specialize O R (solverRead O out sb ij) =
      roundedBranchReweighted xs
        (DenseReducedN4Frame.frozenTable f tp (fun l => firstMarkBranchWeight t (tp l)) ζ
          (MountedFirstFrame.rows hn f d ζ t)) j sb ij := by
  dsimp only
  let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
  let R := fibre f hf hm hd t u ht hu
  let out := mount (n := n) f p cardK F.natDegree (F₁).natDegree d ζ
  change specialize O R (solverRead O out sb ij) = _
  rw [solverRead,roundedBranchReweighted]
  by_cases H : ij.1 = sb.2
  · rw [ite_eq_left H,ite_eq_left H]
    have hroot := (firstMarkRootTable_exact _ _ _ _ _).mp hxs j
    rw [hj] at hroot
    have hSame := same_old_policy (n := n) f hf hm hd t u ht hu cardK hcard
      ι hF hG hq hE fallback d ζ
    have hρ : R.eval out.rho = xs[j.val] := Option.some.inj (hSame.symm.trans hroot)
    have hFin : specialize O R (out.finite sb ij.2) = _ :=
      finite_exact f hf hm hd t u ht hu cardK hcard hs hn p d ζ sb ij.2
    rw [hFin, hρ,DenseReducedN4Frame.frozenTable_exact]
    unfold denseRootFreeBranchResidues denseBranchSourceResidues
    simp only [hj]
    exact denseBranchColumnResidue_reweight ((MountedFirstFrame.rows hn f d ζ t ij.2 sb.2).1)
      u (firstMarkBranchWeight t u) ζ xs[j.val] (denseMarkedHasse f u 1) sb.1 sb.2
  · rw [ite_eq_right H,ite_eq_right H]
    change (if R.eval O.one = 1 then some (R.eval O.zero) else none) = some 0
    rw [R.one,R.zero,ite_eq_left rfl]

end Exact

end PrimeFieldFactorization.RiemannRoch.FirstNativePhase
