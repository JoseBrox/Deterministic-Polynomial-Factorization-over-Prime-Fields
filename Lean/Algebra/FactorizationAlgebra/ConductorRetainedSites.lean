import FactorizationAlgebra.ConductorHilbertCaller
import FactorizationAlgebra.ConductorLocalizedRatio
import FactorizationAlgebra.ConductorCompactSupport

namespace PrimeFieldFactorization.ConductorRetainedSites

open ConductorCMOrder ConductorPrincipalWords ConductorInputSite ConductorSplitSite
  ConductorResidueIdeal ConductorFixedAssembly ConductorWitnessTransfer ConductorFinalSeparator
  ConductorBetaFirst ConductorObservations ConductorAffineOffsets ConductorAdaptiveCalibration
  ConductorAffineRadicand ConductorLocalizedRatio ConductorHilbertCaller ConductorCompactSupport
  ConductorIdealTrace ConductorLocalQuotient QuadraticConductorBatch
open scoped NumberField

/-- An ordered pair of literal addresses, not just an unordered split flag. -/
structure PairCode where
  q : Nat
  plus : Nat
  minus : Nat
  deriving DecidableEq, Repr

def pair (a q u : Nat) : PairCode := ⟨q,u,((wT a : ZMod q)-u).val⟩

def PairCode.plusWords (c : PairCode) : Two := siteWords c.q c.plus
def PairCode.minusWords (c : PairCode) : Two := siteWords c.q c.minus

theorem pair_left (a q u : Nat) (h : rootFlag a q u = true) :
    ((pair a q u).plus : ZMod q) = (orientedSite h).left := rfl

theorem pair_right (a q u : Nat) [NeZero q] (h : rootFlag a q u = true) :
    ((pair a q u).minus : ZMod q) = (orientedSite h).right := by
  exact ZMod.natCast_zmod_val _

theorem opposite_root {a q u : Nat} [Fact q.Prime] (h : rootFlag a q u = true) :
    rootFlag a q (pair a q u).minus = true := by
  let s := orientedSite h
  have hc := pair_right a q u h
  have ht := s.trace_eq
  have hn := s.norm_eq
  have hd := s.distinct
  apply (rootFlag_iff _ _ _).mpr
  refine ⟨ZMod.val_lt _, ?_, ?_⟩
  · rw [hc]
    change (QuadraticConductorSymbol.poly q (wT a) (wN a)).IsRoot s.right
    rw [s.factor]
    simp [Polynomial.IsRoot]
  · rw [hc]
    intro he
    apply hd
    linear_combination ht - he

theorem opposite_site {a q u : Nat} [Fact q.Prime] (h : rootFlag a q u = true) :
    orientedSite (opposite_root h) = opposite (orientedSite h) := by
  have hl : (orientedSite (opposite_root h)).left = (opposite (orientedSite h)).left :=
    pair_right a q u h
  have hr : (orientedSite (opposite_root h)).right = (opposite (orientedSite h)).right := by
    have h₁ := (orientedSite (opposite_root h)).trace_eq
    have h₂ := (opposite (orientedSite h)).trace_eq
    linear_combination h₁ - h₂ - hl
  cases h₁ : orientedSite (opposite_root h)
  cases h₂ : opposite (orientedSite h)
  simp_all

variable {a q u : Nat} [Fact a.Prime] [Fact q.Prime]

theorem pair_ideals (ha : 3 < a) (h : rootFlag a q u = true) :
    genIdeal ha (words (pair a q u).plusWords) = cmSiteIdeal ha (orientedSite h) ∧
    genIdeal ha (words (pair a q u).minusWords) = cmSiteIdeal ha (opposite (orientedSite h)) := by
  refine ⟨siteWords_ideal ha h, ?_⟩
  change genIdeal ha (words (siteWords q (pair a q u).minus)) = _
  rw [siteWords_ideal ha (opposite_root h), opposite_site h]

omit [Fact q.Prime] in
theorem reduction_surjective (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    Function.Surjective (reduceCMAt ha s) := by
  intro x
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨n,map_intCast _ _⟩

theorem site_norm (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    (cmSiteIdeal ha s).absNorm = q := by
  let _ : Infinite (𝓞 (RawCM a)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  rw [Ideal.absNorm_eq_natCard]
  let e := (Ideal.quotEquivOfEq (cmSiteIdeal_eq_kernel ha s)).trans
    ((reduceCMAt ha s).quotientKerEquivOfSurjective (reduction_surjective ha s))
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]

/-- The two retained normalized ideals really factor the rational ideal.
    In particular the pair cannot be two copies of one split site. -/
theorem pair_factor (ha : 3 < a) (h : rootFlag a q u = true) :
    genIdeal ha (words (pair a q u).plusWords) *
      genIdeal ha (words (pair a q u).minusWords) = rationalIdeal a q := by
  let s := orientedSite h
  obtain ⟨hl,hr⟩ := pair_ideals ha h
  rw [hl,hr]
  change cmSiteIdeal ha s * cmSiteIdeal ha (opposite s) = _
  rw [cmSiteIdeal_eq_kernel,cmSiteIdeal_eq_kernel]
  let P := RingHom.ker (reduceCMAt ha s)
  let Q := RingHom.ker (reduceCMAt ha (opposite s))
  change P*Q = _
  have hM : P.IsMaximal := (reduceCMAt ha s).ker_isMaximal_of_surjective (reduction_surjective ha s)
  have hN : Q.IsMaximal :=
    (reduceCMAt ha (opposite s)).ker_isMaximal_of_surjective (reduction_surjective ha (opposite s))
  have hne : P ≠ Q := by
    obtain ⟨z,hz⟩ := reductions_surjective ha s (0,1)
    have hL : z ∈ P := RingHom.mem_ker.mpr (congrArg Prod.fst hz)
    intro he
    have hR : z ∈ Q := he ▸ hL
    exact (one_ne_zero : (1 : ZMod q) ≠ 0)
      ((congrArg Prod.snd hz).symm.trans (RingHom.mem_ker.mp hR))
  have hTop : P ⊔ Q = ⊤ := by
    by_contra hb
    exact hne ((hM.eq_of_le hb le_sup_left).trans (hN.eq_of_le hb le_sup_right).symm)
  rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hTop),← reductions_ker ha s]
  ext z
  change (z ∈ P ∧ z ∈ Q) ↔ z ∈ RingHom.ker (reductions ha s)
  simp only [P,Q,RingHom.mem_ker, reductions, RingHom.prod_apply,Prod.mk_eq_zero]

/-- Retain the two nonzero evaluations of the shared signed numerator and
    the two reductions of the resulting global fraction, in the same order. -/
structure PairedReduction where
  addr : PairCode
  numerators : Nat × Nat
  betaValues : Nat × Nat
  deriving DecidableEq, Repr

def reducePair (a q u : Nat) (xs : Fixed) : PairedReduction :=
  let c := pair a q u
  let x := evalFixed q (wT a) (c.plus : ZMod q) xs
  let y := evalFixed q (wT a) (c.minus : ZMod q) xs
  ⟨c,(x.val,y.val),((x*y⁻¹).val,(y*x⁻¹).val)⟩

def checkedReduction (a q u : Nat) (xs : Fixed) : Option PairedReduction :=
  if rootFlag a q u && wordSupportFlag a xs q then some (reducePair a q u xs)
  else none

theorem checkedReduction_exact (a q u : Nat) (xs : Fixed) (z : PairedReduction) :
    checkedReduction a q u xs = some z ↔ rootFlag a q u = true ∧
      OffSupports (wT a) (wN a) xs q ∧ z = reducePair a q u xs := by
  by_cases h : rootFlag a q u = true <;>
    by_cases hw : wordSupportFlag a xs q = true <;>
    simp [checkedReduction,h,hw,← wordSupportFlag_iff,eq_comm]

variable (ha : 3 < a)

theorem numerators_exact (h : rootFlag a q u = true) (xs : Fixed) :
    let s := orientedSite h
    let z := reducePair a q u xs
    (z.numerators.1 : ZMod q) = reduceCMAt ha s (numerator ha xs) ∧
    (z.numerators.2 : ZMod q) = reduceCMAt ha (opposite s) (numerator ha xs) := by
  dsimp only
  constructor
  · rw [numerator_reduce]
    change ((evalFixed q (wT a) (pair a q u).plus xs).val : ZMod q) = _
    rw [ZMod.natCast_zmod_val, pair_left a q u h]
  · rw [numerator_reduce]
    change ((evalFixed q (wT a) (pair a q u).minus xs).val : ZMod q) = _
    rw [ZMod.natCast_zmod_val, pair_right a q u h]
    rfl

theorem betaValues_exact (h : rootFlag a q u = true) (xs : Fixed)
    (hw : OffSupports (wT a) (wN a) xs q) :
    let s := orientedSite h
    let z := reducePair a q u xs
    (z.betaValues.1 : ZMod q) = localReduce ha s (localizedBeta ha s xs hw) ∧
    (z.betaValues.2 : ZMod q) =
      localReduce ha (opposite s) (localizedBeta ha (opposite s) xs hw) := by
  dsimp only
  rw [localized_beta_ratio,localized_beta_ratio]
  have hl := pair_left a q u h
  have hr := pair_right a q u h
  simp only [reducePair,ZMod.natCast_zmod_val]
  rw [hl,hr]
  simp [div_eq_mul_inv,opposite]

omit [Fact a.Prime] in
theorem betaValues_symbol (h : rootFlag a q u = true) (xs : Fixed) (r : Nat) :
    ((reducePair a q u xs).betaValues.1 : ZMod q)^((q-1)/r) =
      literalSymbol (orientedSite h) r xs := by
  simp only [reducePair,ZMod.natCast_zmod_val]
  rw [pair_left a q u h,pair_right a q u h]
  rfl

/-- The nonunit input prime is deliberately only assigned two ideal
    addresses. Both values are produced only at supported conductor sites. -/
structure Receipt where
  candidate : SharedSite
  inputPair : PairCode
  controller : Result
  calibration : List PairedReduction
  separator : PairedReduction

def scanData (p a r : Nat) (avoid : List Nat) : ConductorScan.Data :=
  ⟨r,p,SharedCMWitness.discriminantSize a,avoid⟩

def atSite (p r : Nat) (avoid : List Nat) (calBound finalBound : Nat) (s : SharedSite) :
    Option Receipt :=
  (controller s.a (scanData p s.a r avoid) s.u calBound finalBound).bind fun out =>
    let xs := out.solution.fixed
    (out.cal.rows.mapM fun t => checkedReduction s.a t.prime t.root xs).bind fun old =>
      (checkedReduction s.a out.separator.prime out.separator.root xs).bind fun fresh =>
        some ⟨s,pair s.a p s.u,out,old,fresh⟩

/-- Select once, then use exactly that p, discriminant and root everywhere. -/
def run (p sharedBound r : Nat) (avoid : List Nat) (calBound finalBound : Nat) :
    Option Receipt :=
  (sharedSite p sharedBound).bind (atSite p r avoid calBound finalBound)

theorem run_exact (p sharedBound r : Nat) (avoid : List Nat) (calBound finalBound : Nat)
    (z : Receipt) :
    run p sharedBound r avoid calBound finalBound = some z ↔
      ∃ s, sharedSite p sharedBound = some s ∧ atSite p r avoid calBound finalBound s = some z := by
  exact Option.bind_eq_some_iff

theorem atSite_exact (p r : Nat) (avoid : List Nat) (calBound finalBound : Nat)
    (s : SharedSite) (z : Receipt) :
    atSite p r avoid calBound finalBound s = some z ↔
      z.candidate = s ∧ z.inputPair = pair s.a p s.u ∧
      controller s.a (scanData p s.a r avoid) s.u calBound finalBound = some z.controller ∧
      (z.controller.cal.rows.mapM (fun t =>
        checkedReduction s.a t.prime t.root z.controller.solution.fixed)) = some z.calibration ∧
      checkedReduction s.a z.controller.separator.prime z.controller.separator.root
        z.controller.solution.fixed = some z.separator := by
  simp only [atSite, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨out,hOut,old,hOld,fresh,hFresh,hz⟩
    subst z
    exact ⟨rfl,rfl,hOut,hOld,hFresh⟩
  · rintro ⟨hs,hp,hOut,hOld,hFresh⟩
    exact ⟨z.controller,hOut,z.calibration,hOld,z.separator,hFresh,by cases z; simp_all⟩

/-- Every corrected ratio uses only the original protected β₀ and basis words. -/
theorem controller_fixed_word {a : Nat} (d : ConductorScan.Data) (u calBound finalBound : Nat)
    (out : Result) (hout : controller a d u calBound finalBound = some out) :
    ∀ x ∈ out.solution.fixed, x.1 ∈ actualWords out.beta out.basis := by
  obtain ⟨f,st,hb,he,hCal,hSol,hSep⟩ :=
    (controller_success_iff a d u calBound finalBound out).mp hout
  change (offsetsAt a d.r out.cal.rows out.beta).bind (fun ns =>
    if h : ns.length = out.cal.rows.length then
      (ConductorCalibrationDimension.affineSolve d.r out.basis.length out.cal
        (fun i => ns.get (Fin.cast h.symm i))).bind
          (fun v => some ⟨f,ns,v,(out.beta,1)::packet out.basis v⟩)
    else none) = some out.solution at hSol
  rw [Option.bind_eq_some_iff] at hSol
  obtain ⟨ns,hns,hr⟩ := hSol
  split at hr
  · obtain ⟨v,hv,heq⟩ := Option.bind_eq_some_iff.mp hr
    have hf := congrArg Solution.fixed (Option.some.inj heq)
    rw [← hf]
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · simp [hx,actualWords]
    · exact List.mem_cons_of_mem _ (packet_words _ _ _ hx)
  · contradiction

/-- Old rows are reduced under the original protected support, and at the
    fresh row the same fixed words have passed the original scan guard. -/
theorem controller_old_supported {a : Nat} (d : ConductorScan.Data)
    (hD : d.D = SharedCMWitness.discriminantSize a) (hr : 2 ≤ d.r)
    (u calBound finalBound : Nat) (out : Result)
    (hout : controller a d u calBound finalBound = some out) :
    ∀ t ∈ out.cal.rows, OffSupports (wT a) (wN a) out.solution.fixed t.prime := by
  obtain ⟨f,st,hb,he,hCal,hSol,hSep⟩ :=
    (controller_success_iff a d u calBound finalBound out).mp hout
  intro t ht x hx
  exact calibration_protected_rows a calBound _ d out.basis hD hr out.cal hCal t ht _
    (controller_fixed_word d u calBound finalBound out hout x hx)

omit [Fact a.Prime] [Fact q.Prime] in
theorem mapM_supported {a : Nat} (old : List Selected) (xs : Fixed)
    (hs : ∀ t ∈ old, rootFlag a t.prime t.root = true ∧ OffSupports (wT a) (wN a) xs t.prime) :
    old.mapM (fun t => checkedReduction a t.prime t.root xs) =
      some (old.map (fun t => reducePair a t.prime t.root xs)) := by
  induction old with
  | nil => rfl
  | cons t ts ih =>
    have ht := hs t (by simp)
    have hred := (checkedReduction_exact a t.prime t.root xs _).mpr ⟨ht.1,ht.2,rfl⟩
    simp [List.mapM_cons,hred,ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]

/-- Attaching the real addresses and reductions introduces no extra
    successful-candidate premise; the original successful call suffices. -/
theorem atSite_complete {p r : Nat} [Fact p.Prime] [Fact r.Prime] (hr : 2 ≤ r)
    (avoid : List Nat) (calBound finalBound : Nat) (s : SharedSite)
    [Fact s.a.Prime] (ha : 3 < s.a) (hs : rootFlag s.a p s.u = true)
    (out : Result) (hout : controller s.a (scanData p s.a r avoid) s.u calBound finalBound = some out) :
    atSite p r avoid calBound finalBound s =
      some ⟨s,pair s.a p s.u,out,
        out.cal.rows.map (fun t => reducePair s.a t.prime t.root out.solution.fixed),
        reducePair s.a out.separator.prime out.separator.root out.solution.fixed⟩ := by
  let d := scanData p s.a r avoid
  let _ : Fact d.p.Prime := ‹Fact p.Prime›
  let _ : Fact d.r.Prime := ‹Fact r.Prime›
  obtain ⟨_,hFresh,hOld⟩ := controller_sound ha d s.u calBound finalBound rfl hr hs out hout
  have hmap := mapM_supported (a := s.a) out.cal.rows out.solution.fixed
    (fun t ht => ⟨(hOld t ht).choose.root,
      controller_old_supported d rfl hr s.u calBound finalBound out hout t ht⟩)
  have hnew := (checkedReduction_exact s.a out.separator.prime out.separator.root
    out.solution.fixed _).mpr ⟨hFresh.site.root,hFresh.eligible.2.1,rfl⟩
  exact (atSite_exact p r avoid calBound finalBound s _).mpr ⟨rfl,rfl,hout,hmap,hnew⟩

/-- The original shared candidate remains visible, and the oriented pair
    over p is constructed from that exact returned root. -/
theorem run_selected {p r sharedBound calBound finalBound : Nat} [Fact p.Prime]
    (avoid : List Nat) (z : Receipt)
    (hz : run p sharedBound r avoid calBound finalBound = some z) :
    sharedSite p sharedBound = some z.candidate ∧
    SharedCMWitness.eligible p z.candidate.a ∧
    rootFlag z.candidate.a p z.candidate.u = true ∧
    z.inputPair = pair z.candidate.a p z.candidate.u ∧
    controller z.candidate.a (scanData p z.candidate.a r avoid) z.candidate.u calBound finalBound =
      some z.controller := by
  obtain ⟨s,hS,hA⟩ := (run_exact p sharedBound r avoid calBound finalBound z).mp hz
  obtain ⟨hEq,hP,hC,_,_⟩ := (atSite_exact p r avoid calBound finalBound s z).mp hA
  obtain ⟨_,_,hE,_,hRoot,_⟩ := sharedSite_sound p sharedBound s hS
  rw [hEq]
  exact ⟨hS,hE,hRoot,hP,hC⟩

/-- On the exact returned list of retained reductions, the old symbols
    are one and the final symbol is the unchanged nontrivial scan value. -/
theorem atSite_symbols {p r : Nat} [Fact p.Prime] [Fact r.Prime] (hr : 2 ≤ r)
    (avoid : List Nat) (calBound finalBound : Nat) (s : SharedSite)
    [Fact s.a.Prime] (ha : 3 < s.a) (hs : rootFlag s.a p s.u = true)
    (z : Receipt) (hz : atSite p r avoid calBound finalBound s = some z) :
    z.calibration = z.controller.cal.rows.map (fun t =>
      reducePair s.a t.prime t.root z.controller.solution.fixed) ∧
    z.separator = reducePair s.a z.controller.separator.prime z.controller.separator.root
      z.controller.solution.fixed ∧
    (∀ (t : Selected) (_ht : t ∈ z.controller.cal.rows),
      ∃ (hSite : RecordedSite s.a r t),
        let _ : Fact t.prime.Prime := ⟨hSite.prime⟩
        OffSupports (wT s.a) (wN s.a) z.controller.solution.fixed t.prime ∧
        ((reducePair s.a t.prime t.root z.controller.solution.fixed).betaValues.1 :
          ZMod t.prime)^((t.prime-1)/r) = 1) ∧
    ∃ hp : z.controller.separator.prime.Prime,
      let _ : Fact z.controller.separator.prime.Prime := ⟨hp⟩
      ((z.separator.betaValues.1 : ZMod z.controller.separator.prime)^
        ((z.controller.separator.prime-1)/r) =
          (z.controller.separator.symbol : ZMod z.controller.separator.prime)) ∧
      (z.controller.separator.symbol : ZMod z.controller.separator.prime) ≠ 1 := by
  obtain ⟨_,_,hC,_,_⟩ := (atSite_exact p r avoid calBound finalBound s z).mp hz
  have hh := Option.some.inj (hz.symm.trans (atSite_complete hr avoid calBound finalBound s ha hs _ hC))
  have hold := congrArg Receipt.calibration hh
  have hfresh := congrArg Receipt.separator hh
  let d := scanData p s.a r avoid
  let _ : Fact d.p.Prime := ‹Fact p.Prime›
  let _ : Fact d.r.Prime := ‹Fact r.Prime›
  obtain ⟨_,hFresh,hOld⟩ := controller_sound ha d s.u calBound finalBound rfl hr hs z.controller hC
  refine ⟨hold,hfresh,?_,hFresh.site.prime,?_⟩
  · intro t ht
    obtain ⟨hSite,hVal⟩ := hOld t ht
    let _ : Fact t.prime.Prime := ⟨hSite.prime⟩
    exact ⟨hSite, controller_old_supported d rfl hr s.u calBound finalBound z.controller hC t ht,
      (betaValues_symbol hSite.root _ _).trans hVal⟩
  · let _ : Fact z.controller.separator.prime.Prime := ⟨hFresh.site.prime⟩
    exact ⟨by rw [hfresh,betaValues_symbol hFresh.site.root]; exact hFresh.value.2.1.symm,
      hFresh.value.2.2.1⟩

end PrimeFieldFactorization.ConductorRetainedSites
