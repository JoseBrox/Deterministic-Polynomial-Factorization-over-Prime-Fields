import FactorizationAlgebra.ConductorHilbertMoment

namespace PrimeFieldFactorization.ConductorHilbertCaller
open Polynomial CyclotomicReferenceInput ConductorPrimaryFinish ConductorHilbertMoment
open ConductorInputSite ConductorCMOrder ConductorPrincipalWords
open scoped NumberField nonZeroDivisors

structure SharedSite where
  a : Nat
  u : Nat
  deriving DecidableEq

/-- The actual bounded shared scan, on the input characteristic p (not
on the selected auxiliary conductor prime). Orient it once by the
existing least-root selector; many prime indices can reuse this site. -/
def sharedSite (p bound : Nat) : Option SharedSite := do
  let a ← SharedCMWitness.search ConductorFixedScan.primeFlag p bound
  let u ← chooseRoot a p
  pure ⟨a,u⟩

private theorem sharedProbe_iff (p a : Nat) [Fact p.Prime] :
    (SharedCMWitness.probe ConductorFixedScan.primeFlag p (SharedCMWitness.target p) a).1 = true
      ↔ SharedCMWitness.eligible p a :=
  SharedCMWitness.probe_correct _ p a (fun _ => by simp [ConductorFixedScan.primeFlag])

/-- The actual returned prime and least CM root, not a prime which
merely satisfies the existential witness bound. -/
theorem sharedSite_sound (p bound : Nat) [Fact p.Prime] (s : SharedSite)
    (hs : sharedSite p bound = some s) :
    4 ≤ s.a ∧ s.a ≤ bound ∧ SharedCMWitness.eligible p s.a ∧
    (∀ a, 4 ≤ a → a < s.a → ¬ SharedCMWitness.eligible p a) ∧
    rootFlag s.a p s.u = true ∧ ∀ u < s.u, rootFlag s.a p u = false := by
  obtain ⟨a,ha,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨u,hu,hs⟩ := Option.bind_eq_some_iff.mp hs
  have hEq : (⟨a,u⟩ : SharedSite) = s := Option.some.inj hs
  subst s
  change (List.range' 4 (bound-3)).find?
    (fun z => (SharedCMWitness.probe ConductorFixedScan.primeFlag p (SharedCMWitness.target p) z).1)
    = some a at ha
  obtain ⟨ht,hm,hfirst⟩ := List.find?_range'_eq_some.mp ha
  have hmem := (SharedCMWitness.mem_candidates bound a).mp hm
  obtain ⟨hr,hrMin⟩ := (chooseRoot_first a p u).mp hu
  refine ⟨hmem.1,hmem.2,(sharedProbe_iff p a).mp ht,?_,hr,hrMin⟩
  intro b hb hba heB
  have hbtrue := (sharedProbe_iff p b).mpr heB
  simpa [hbtrue] using hfirst b hb hba

/-- A split nonzero discriminant actually gives an input to the
least-root routine (rather than assuming successful site selection). -/
theorem chooseRoot_of_eligible (p a : Nat) [Fact p.Prime]
    (he : SharedCMWitness.eligible p a) :
    ∃ u, chooseRoot a p = some u := by
  obtain ⟨hNZ, x, hx⟩ := SharedCMWitness.simultaneous_square p a
    (SharedCMWitness.discriminantSize a) he (SharedCMWitness.discriminantSize_choice a)
  have hx' : x^2 = -(SharedCMWitness.discriminantSize a : ZMod p) := by
    simpa [pow_two] using hx.symm
  have hx0 : x ≠ 0 := by
    intro hz
    apply hNZ
    simpa [hz] using hx'.symm
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (by have hp := he.1; omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hh)
  have hpar : (wT a : ZMod p)^2 + (SharedCMWitness.discriminantSize a : ZMod p) =
      4*(wN a : ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : Nat => (n : ZMod p)) (parity_parameters a)
  let y : ZMod p := ((wT a : ZMod p)+x)/2
  have hy : 2*y = (wT a : ZMod p)+x := by
    dsimp [y]
    rw [mul_comm,div_mul_cancel₀ _ htwo]
  have hneq : 2*y ≠ (wT a : ZMod p) := by
    rw [hy]
    exact fun h => hx0 (add_right_injective (wT a : ZMod p) (h.trans (add_zero _).symm))
  have hyRoot : y^2+(-(wT a : ZMod p)*y+wN a) = 0 := by
    have hc : (2*y-(wT a : ZMod p))^2 = x^2 := by rw [hy,add_sub_cancel_left]
    have h4 : 4*(y^2+(-(wT a : ZMod p)*y+wN a)) = 0 := by
      linear_combination hc + hx' - hpar
    exact (mul_eq_zero.mp h4).resolve_left (by
      rw [show (4 : ZMod p)=2*2 by norm_num]; exact mul_ne_zero htwo htwo)
  have hf : rootFlag a p y.val = true := by
    unfold rootFlag
    rw [decide_eq_true_eq,ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt _,hyRoot,hneq⟩
  cases h : chooseRoot a p with
  | none => exact ((List.find?_eq_none.mp h y.val (List.mem_range.mpr (ZMod.val_lt _))) hf).elim
  | some u => exact ⟨u,rfl⟩

theorem sharedSite_complete (p bound : Nat) [Fact p.Prime]
    (h : ∃ a, 4 ≤ a ∧ a ≤ bound ∧ SharedCMWitness.eligible p a) :
    ∃ s, sharedSite p bound = some s := by
  obtain ⟨a,ha,_,_,he,_⟩ := SharedCMWitness.search_exists
    ConductorFixedScan.primeFlag p bound (fun _ _ _ => by simp [ConductorFixedScan.primeFlag]) h
  obtain ⟨u,hu⟩ := chooseRoot_of_eligible p a he
  exact ⟨⟨a,u⟩,by simp [sharedSite,ha,hu]⟩

/-- Integer provenance of the selected H₀ is not established by its
runtime tags. These are literal prime-field coefficients, not a
supplied eigenword, Artin action, comparison result, or generator. -/
structure HilbertInput (p : Nat) where
  a : Nat
  u : Nat
  degreePred : Nat
  tail : Fin (degreePred+1) → ZMod p
  inverse : Bool

/-- The selected common context can be reused across primes r. H₀
tagged for a different oriented site is rejected before quotient work. -/
def atSite {p : Nat} (s : SharedSite) (r : Nat) (P : Packet p) (M : HilbertInput p) :
    Option (Nat × Word P) :=
  if M.a = s.a ∧ M.u = s.u then
    maximalGenerator s.a s.u r P M.tail M.inverse
  else none

theorem atSite_exact {p : Nat} (s : SharedSite) (r : Nat) (P : Packet p) (M : HilbertInput p)
    (n : Nat) (out : Word P) :
    atSite s r P M = some (n,out) ↔ M.a = s.a ∧ M.u = s.u ∧
      maximalGenerator s.a s.u r P M.tail M.inverse = some (n,out) := by
  unfold atSite
  split <;> simp_all

structure Receipt {p : Nat} (P : Packet p) where
  site : SharedSite
  momentIndex : Nat
  word : Word P

/-- Observable reference caller. It neither rechooses the original
cyclotomic packet nor accepts a supplied finish result. -/
def run {p : Nat} (bound r : Nat) (P : Packet p) (M : HilbertInput p) : Option (Receipt P) :=
  (sharedSite p bound).bind fun s =>
    (atSite s r P M).map fun x => ⟨s,x.1,x.2⟩

theorem run_exact {p : Nat} (bound r : Nat) (P : Packet p) (M : HilbertInput p)
    (R : Receipt P) :
    run bound r P M = some R ↔
      sharedSite p bound = some R.site ∧ M.a = R.site.a ∧ M.u = R.site.u ∧
      maximalGenerator R.site.a R.site.u r P M.tail M.inverse =
        some (R.momentIndex,R.word) := by
  constructor
  · intro h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n,out⟩,hw,he⟩ := Option.map_eq_some_iff.mp h
    have he' : (⟨s,n,out⟩ : Receipt P) = R := he
    subst R
    exact ⟨hs,(atSite_exact s r P M n out).mp hw⟩
  · rintro ⟨hs,ha,hu,hw⟩
    cases R
    simp [run,hs,(atSite_exact _ _ _ _ _ _).mpr ⟨ha,hu,hw⟩]

/-- Every successful path uses the genuine chosen prime class, in the
maximal-order case, and the same literal mark and returned word.
The proof does not identify supplied H₀ coefficients with global CM. -/
theorem run_sound {p : Nat} [Fact p.Prime] (bound r : Nat) (P : Packet p) (H : Authentic r P)
    (M : HilbertInput p) (R : Receipt P) (h : run bound r P M = some R) :
    let a := R.site.a
    let u := R.site.u
    4 ≤ a ∧ a ≤ bound ∧ SharedCMWitness.eligible p a ∧
    (∀ b, 4 ≤ b → b < a → ¬ SharedCMWitness.eligible p b) ∧
    M.a = a ∧ M.u = u ∧
    P.branch = .higher ∧ R.momentIndex < r ∧
    attempt P M.tail r M.inverse R.momentIndex=some R.word ∧
    (P.value R.word)^(r^(P.height-1))=AdjoinRoot.root P.modulus ∧
    orderOf (P.value R.word)=r^P.height ∧
    ∃ (hA : 3 < a) (hp : a.Prime) (hu : rootFlag a p u = true),
      (∀ v < u, rootFlag a p v = false) ∧
      let _ : Fact a.Prime := ⟨hp⟩
      ∃ I : (Ideal (𝓞 (RawCM a)))⁰,
        I.1 = cmSiteIdeal hA (orientedSite hu) ∧
        ¬ ∃ c : ClassGroup (𝓞 (RawCM a)), c^r=ClassGroup.mk0 I := by
  obtain ⟨hs,ha,hu,hHit⟩ := (run_exact bound r P M R).mp h
  obtain ⟨hlo,hhi,hel,hfst,hroot,hrootMin⟩ := sharedSite_sound p bound R.site hs
  obtain ⟨hbr,_,hRoute,hn,hAtt⟩ :=
    maximalGenerator_sound R.site.a R.site.u r P M.tail M.inverse R.momentIndex R.word hHit
  obtain ⟨_,_,hMark,hOrder⟩ :=
    attempt_sound P H M.tail M.inverse R.momentIndex R.word hAtt
  let _ : Fact R.site.a.Prime := ⟨hel.2.2.1⟩
  have hA : 3 < R.site.a := by omega
  obtain ⟨hI,he⟩ := chooseRoute_exact hA hroot r
  exact ⟨hlo,hhi,hel,hfst,ha,hu,hbr,hn,hAtt,hMark.trans H.root_word,hOrder,hA,hel.2.2.1,hroot,hrootMin,
    ⟨_,hI⟩,rfl,he.2.mp hRoute⟩

/-- Full reference call, if the caller needs to construct the cyclotomic
packet too. Failed higher-route production remains failure, with no
exhaustive-generator substitution. -/
def fromPrime (p bound r : Nat) (M : HilbertInput p) :
    Option ((P : Packet p) × Receipt P) :=
  (construct p r).bind fun P =>
    (run bound r P M).map (fun R => ⟨P,R⟩)

theorem fromPrime_exact (p bound r : Nat) (M : HilbertInput p) (P : Packet p) (R : Receipt P) :
    fromPrime p bound r M = some ⟨P,R⟩ ↔
      construct p r = some P ∧ run bound r P M = some R := by
  constructor
  · intro h
    obtain ⟨Q,hQ,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S,hS,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨hQ,hS⟩
  · rintro ⟨hp,hr⟩
    simp [fromPrime,hp,hr]

end PrimeFieldFactorization.ConductorHilbertCaller
