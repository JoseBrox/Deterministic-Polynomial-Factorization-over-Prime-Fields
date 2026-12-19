module
public import FactorizationAlgebra.BlockedPrimaryRecursion
public import FactorizationAlgebra.Binary109TensorDigit
public import FactorizationAlgebra.PublicDispatcher
public import FactorizationAlgebra.RationalNonsquare
@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open RationalNonsquare
open Polynomial
open scoped BigOperators

/-- Strip only the factors 2; no integer factorization is used. -/
def twoPart (n : ℕ) : ℕ × ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then
    let r := twoPart (n / 2)
    (r.1+1,r.2)
  else (0,n)
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem twoPart_exact (n : ℕ) (hn : 0 < n) :
    n = 2^(twoPart n).1 * (twoPart n).2 ∧ Odd (twoPart n).2 := by
  rw [twoPart]
  split
  next h =>
    have hp : 0 < n/2 := by omega
    obtain ⟨eq,od⟩ := twoPart_exact (n/2) hp
    dsimp only
    refine ⟨?_,od⟩
    rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, ← eq]
    omega
  next h =>
    simp only [pow_zero, one_mul, true_and]
    exact Nat.odd_iff.mpr (by omega)
termination_by n
decreasing_by exact Nat.div_lt_self hn (by decide)

variable {p : ℕ} [Fact p.Prime]

theorem halfCheck_of_eligible {a k t : ℕ} (e : RationalNonsquare.eligible p a)
    (decomp : p-1 = (2 * 2^k) * t) :
    (((modPowCount p a t).1 : ℕ) : ZMod p) ^ (2^k : ℕ) = -1 := by
  rw [modPowCount_correct, ← pow_mul]
  have ha := e.2.1
  have hp := e.1
  have hom := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  rw [Nat.odd_iff] at hom
  have he : p / 2 = t * 2^k := by
    have hx : (2 * 2^k) * t = 2 * (t * 2^k) := by ac_rfl
    rw [hx] at decomp
    omega
  have hno : (a : ZMod p)^(p/2) ≠ 1 := by
    intro heq
    apply e.2.2
    have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    apply (FiniteField.isSquare_iff hc ha).mpr
    simpa only [ZMod.card] using heq
  have hs : ((a : ZMod p)^(p/2))*((a : ZMod p)^(p/2)) = (1 : ZMod p)*(1 : ZMod p) := by
    rw [← pow_add, mul_one]
    rw [show p/2+p/2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  have ho := (mul_self_eq_mul_self_iff.mp hs).resolve_left hno
  exact he ▸ ho

theorem scan_selected {bound a : ℕ} (hit : (scan p bound).hit = some a) :
    2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a := by
  have h := (run_spec p 2 (bound-1)).1
  change (run p 2 (bound-1)).hit = some a at hit
  rw [hit] at h
  obtain ⟨hl,hu,ok,_,_⟩ := h
  exact ⟨hl,by omega,(test_correct p a).mp ok⟩

/-- Actual selected integer, projected scalar, and receipts for both traversals. -/
structure BinarySetupCache (p : ℕ) [Fact p.Prime] where
  witness : ℕ
  scanReceipt : RationalNonsquare.Result
  projectedMuls : ℕ
  primary : PrimaryData p

def cacheFromHit (bound a : ℕ) (r : RationalNonsquare.Result)
    (hr : r = scan p bound) (found : r.hit = some a) :
    BinarySetupCache p := by
  have found' : (scan p bound).hit = some a := hr ▸ found
  have good := (scan_selected found').2.2
  have hp := good.1
  let z := twoPart ((p-1)/2)
  have ex := twoPart_exact ((p-1)/2) (by omega)
  have ho := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  rw [Nat.odd_iff] at ho
  have decomp : p-1 = (2 * 2^z.1) * z.2 := by
    rw [mul_assoc, ← ex.1]
    omega
  have htwo := binary109_two_ne_zero_of_odd (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega))
  let v := modPowCount p a z.2
  exact ⟨a,r,v.2,PrimaryData.ofHalfCheck (v.1 : ZMod p) z.1 z.2 htwo ex.2
    decomp (halfCheck_of_eligible good decomp)⟩

def cacheFromScan (bound : ℕ) : Option (BinarySetupCache p) :=
  let r := scan p bound
  match h : r.hit with
  | none => none
  | some a => some (cacheFromHit bound a r rfl h)

theorem cacheFromScan_none_iff (bound : ℕ) :
    cacheFromScan (p := p) bound = none ↔ (scan p bound).hit = none := by
  unfold cacheFromScan
  dsimp only
  split <;> simp_all

theorem cacheFromScan_two (bound : ℕ) :
    cacheFromScan (p := 2) bound = none :=
  (cacheFromScan_none_iff bound).mpr (by rw [scan_two])

theorem cacheFromScan_exact {bound : ℕ} {S : BinarySetupCache p}
    (found : cacheFromScan (p := p) bound = some S) :
    (scan p bound).hit = some S.witness ∧ 2 ≤ S.witness ∧ S.witness ≤ bound ∧
      RationalNonsquare.eligible p S.witness ∧ S.scanReceipt = scan p bound ∧
      (S.primary.k,S.primary.t) = twoPart ((p-1)/2) ∧
      ((S.primary.u : ZMod p),S.projectedMuls) =
        (((modPowCount p S.witness S.primary.t).1 : ZMod p), (modPowCount p S.witness S.primary.t).2) := by
  unfold cacheFromScan at found
  dsimp only at found
  split at found
  · contradiction
  next a eq =>
    cases Option.some.inj found
    have H := scan_selected eq
    exact ⟨eq,H.1,H.2.1,H.2.2,rfl,Prod.eta _,rfl⟩

theorem cacheFromScan_exists (bound : ℕ)
    (w : ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a) :
    ∃ S, cacheFromScan (p := p) bound = some S := by
  obtain ⟨a,hit,_,_,_,_,_,_⟩ := witness_tariff p bound 0 0 0 0 0 w
  cases h : cacheFromScan (p := p) bound with
  | none => rw [(cacheFromScan_none_iff bound).mp h] at hit; contradiction
  | some S => exact ⟨S,rfl⟩

open BalancedRootRecursion NativeBerlekampCaller
open PublicDispatcher ArrayLeverrier

/-- Only geometric setup and proper-divisor correctness remain supplied.
The bound may depend on the input prime but not on an unknown split root. -/
structure GeometricPreparation (p : ℕ) [Fact p.Prime] (Context : Type*) (C₀ : ℕ) where
  setup : (ZMod p)[X] → Context
  ready : Context → ℕ → Prop
  proper : Context → (ZMod p)[X] → (ZMod p)[X] → (ZMod p)[X]
  proper_exact : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    ProperDivisorSpecBelow h (proper c h) h.natDegree
  setup_ready : ∀ (h : (ZMod p)[X]) (hm : h.Monic), 2 ≤ h.natDegree →
    small C₀ p h.natDegree = false →
    ∀ i : Fin (jobs h hm).length,
      let b := (canonicalFactors ((jobs h hm).get i).h).length
      1 < b → ready (setup h) b

variable {Context : Type*} {C₀ : ℕ}

noncomputable def cachedBackend (G : GeometricPreparation p Context C₀) :
    SharedPrimaryBackend p (Context × BinarySetupCache p) where
  primary c := c.2.primary
  ready c b := G.ready c.1 b
  proper c := G.proper c.1
  proper_exact c := G.proper_exact c.1

/-- Failed setup does not masquerade as an empty list of roots. -/
def allowMissingContext (P : BalancedSplitPort p (Context × BinarySetupCache p)) :
    BalancedSplitPort p (Option (Context × BinarySetupCache p)) where
  ready c b := match c with
    | none => False
    | some c => P.ready c b
  run c h := c.bind (fun c => P.run c h)
  on_reached c h hr ho hn hp hm hs hsep := by
    cases c with
    | none => exact False.elim hr
    | some c => exact P.on_reached c h hr ho hn hp hm hs hsep

noncomputable def cachedBlockedPort (G : GeometricPreparation p Context C₀)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b)) :
    BalancedSplitPort p (Option (Context × BinarySetupCache p)) :=
  allowMissingContext ((cachedBackend G).binaryReference.blockedPort mul ok)


theorem cachedBlockedPort_missing (G : GeometricPreparation p Context C₀)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    (h : (ZMod p)[X]) :
    (cachedBlockedPort G mul ok).run none h = none := rfl

theorem cachedBlockedPort_reuses (G : GeometricPreparation p Context C₀)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    (c : Context) (S : BinarySetupCache p) (h : (ZMod p)[X]) :
    (cachedBlockedPort G mul ok).run (some (c,S)) h =
      some (rootedRetainedRootsUsing (blockedThresholdPort mul ok) (cachedBackend G).binaryReference
        (c,S) h) := rfl

def prepareCache (G : GeometricPreparation p Context C₀) (bound : ℕ) (h : (ZMod p)[X]) :
    Option (Context × BinarySetupCache p) :=
  (cacheFromScan bound).map (fun c => (G.setup h,c))

theorem prepareCache_exact (G : GeometricPreparation p Context C₀)
    {bound : ℕ} {h : (ZMod p)[X]} {z : Context × BinarySetupCache p} :
    prepareCache G bound h = some z ↔ z.1 = G.setup h ∧ cacheFromScan bound = some z.2 := by
  rcases z with ⟨c,S⟩
  unfold prepareCache
  cases eq : cacheFromScan (p := p) bound <;> simp_all [eq_comm,and_comm]

/-- Short witness existence is the only arithmetic readiness premise added here.
The underlying solveMonic creates this context outside its per-job map. -/
noncomputable def cachedPreparation (G : GeometricPreparation p Context C₀)
    (hC : 1 ≤ C₀) (bound : ℕ)
    (w : 2 < p → ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b)) :
    LargePreparation p _ (cachedBlockedPort G mul ok) C₀ where
  setup := prepareCache G bound
  ready h hm hn hl i hb := by
    have ht : 2 < p := by
      have hp := (Fact.out : p.Prime).two_le
      by_contra hn
      have he : p = 2 := by omega
      have hB : 2 ≤ sizeB p h.natDegree := by unfold sizeB; omega
      have hPow : 2 ≤ (sizeB p h.natDegree)^4 := hB.trans
        (by simpa using Nat.pow_le_pow_right (by omega : 0 < sizeB p h.natDegree) (i := 1) (j := 4) (by decide))
      have hc : 2 ≤ C₀*(sizeB p h.natDegree)^4 := hPow.trans
        (by simpa using Nat.mul_le_mul_right ((sizeB p h.natDegree)^4) hC)
      rw [small, decide_eq_false_iff_not] at hl
      exact hl (he ▸ hc)
    obtain ⟨S,hs⟩ := cacheFromScan_exists bound (w ht)
    change (match prepareCache G bound h with
      | none => False
      | some c => G.ready c.1 (canonicalFactors ((jobs h hm).get i).h).length)
    rw [show prepareCache G bound h = some (G.setup h,S) from (prepareCache_exact G).mpr ⟨rfl,hs⟩]
    exact G.setup_ready h hm hn hl i hb

noncomputable def factorWithBinarySetup (G : GeometricPreparation p Context C₀)
    (hC : 1 ≤ C₀) (bound : ℕ)
    (w : 2 < p → ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    (f : (ZMod p)[X]) :=
  PublicDispatcher.factor (cachedBlockedPort G mul ok) C₀ hC
    (cachedPreparation G hC bound w mul ok) f

theorem factorWithBinarySetup_zero (G : GeometricPreparation p Context C₀)
    (hC : 1 ≤ C₀) (bound : ℕ)
    (w : 2 < p → ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    (f : (ZMod p)[X]) :
    factorWithBinarySetup G hC bound w mul ok f = none ↔ f = 0 :=
  (factor_correct _ C₀ hC _ f).1

theorem factorWithBinarySetup_multiplicity (G : GeometricPreparation p Context C₀)
    (hC : 1 ≤ C₀) (bound : ℕ)
    (w : 2 < p → ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    {f : (ZMod p)[X]} {o : PublicNonzeroOutput (ZMod p)}
    (hh : factorWithBinarySetup G hC bound w mul ok f = some o) (q : (ZMod p)[X]) :
    o.multiplicity q = (UniqueFactorizationMonoid.normalizedFactors f).count q :=
  factor_exact_multiplicity _ C₀ hC _ hh q


/-- The nonzero factor records, not just normalized multiplicity. -/
theorem factorWithBinarySetup_correct (G : GeometricPreparation p Context C₀)
    (hC : 1 ≤ C₀) (bound : ℕ)
    (w : 2 < p → ∃ a, 2 ≤ a ∧ a ≤ bound ∧ RationalNonsquare.eligible p a)
    (mul : (b : ℕ) → ProductExec (ZMod p) b) (ok : ∀ b, ProductCorrect (mul b))
    (f : (ZMod p)[X]) :
    (factorWithBinarySetup G hC bound w mul ok f = none ↔ f = 0) ∧
    ∀ o, factorWithBinarySetup G hC bound w mul ok f = some o →
      o.leading = f.leadingCoeff ∧ o.leading ≠ 0 ∧
      (∀ g, g ∈ o.factors ↔ 0 < o.multiplicity g) ∧
      (∀ g, g ∈ o.factors → g.Monic ∧ Irreducible g) ∧
      C o.leading * ∏ g ∈ o.factors, g ^ o.multiplicity g = f :=
  factor_correct _ C₀ hC _ f

section Controls
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

example : twoPart 20 = (2,5) := by decide +kernel
example : (cacheFromScan (p := 7) 2).isNone = true := by decide +kernel
example : ((cacheFromScan (p := 7) 3).map (fun c =>
    (c.witness,c.primary.k,c.primary.t,c.primary.u.val,c.scanReceipt.probes,c.projectedMuls))) =
    some (3,0,3,6,2,2) := by decide +kernel
example : ((cacheFromScan (p := 41) 6).map (fun c =>
    (c.witness,c.primary.k,c.primary.t,c.primary.u.val,c.scanReceipt.probes,c.projectedMuls))) =
    some (3,2,5,38,2,3) := by decide +kernel
end Controls
end PrimeFieldFactorization.NativePrimaryTournament
