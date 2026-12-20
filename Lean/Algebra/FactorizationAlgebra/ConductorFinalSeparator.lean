import FactorizationAlgebra.ConductorAffineOffsets

namespace PrimeFieldFactorization.ConductorFinalSeparator
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer ConductorInputSite ConductorTorsionPackets
  ConductorObservations ConductorTorsionBasis ConductorAdaptiveCalibration
  ConductorAdmissibleClass ConductorAffineOffsets ConductorReducedForm QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- All literal words in the packet, including zero-exponent positions,
are subject to the same explicit support guard. -/
def wordSupportFlag (a : Nat) (xs : Fixed) (q : Nat) : Bool :=
  xs.all fun x => decide (¬ (q : Int) ∣ normZ (wT a) (wN a) x.1)

theorem wordSupportFlag_iff (a : Nat) (xs : Fixed) (q : Nat) :
    wordSupportFlag a xs q = true ↔ OffSupports (wT a) (wN a) xs q := by
  simp [wordSupportFlag,OffSupports,List.all_eq_true]

/-- At the final step the genuine packed test is used on the actual
corrected packet, and every previously observed conductor is excluded. -/
def finalTest (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed) (q : Nat) : Bool :=
  wordSupportFlag a xs q &&
    ConductorFixedScan.test (nextData d s) (wT a) (wN a) xs q

def literalSymbol {a q : Nat} [Fact q.Prime] (s : Site q (wT a) (wN a))
    (r : Nat) (xs : Fixed) : ZMod q :=
  (evalFixed q (wT a) s.left xs / evalFixed q (wT a) s.right xs)^((q-1)/r)

private theorem supported_right {a q : Nat} [Fact q.Prime] (s : Site q (wT a) (wN a))
    (xs : Fixed) (hS : OffSupports (wT a) (wN a) xs q) :
    evalFixed q (wT a) s.right xs ≠ 0 := by
  have hu := assembly_unit_of_offSupports q (wT a) (wN a) xs hS
  have hL := hu.map s.atLeft
  have he := s.conjugate_coordinate
    (QuadraticConductorSymbol.image q (wT a) (wN a) (assemble q (wT a) (wN a) xs).1)
  rw [← assemble_conjugate q (wT a) (wN a) xs] at he
  rw [he] at hL
  have hR : (QuadraticConductorSymbol.poly q (wT a) (wN a)).IsRoot s.right := by
    rw [s.factor]
    simp [Polynomial.IsRoot]
  change IsUnit (Site.atRoot s.right hR
    (QuadraticConductorSymbol.image q (wT a) (wN a) (assemble q (wT a) (wN a) xs).1)) at hL
  rw [assemble_eval q _ _ _ hR] at hL
  exact hL.ne_zero

theorem supported_nonzero {a q : Nat} [Fact q.Prime] (s : Site q (wT a) (wN a))
    (xs : Fixed) (hS : OffSupports (wT a) (wN a) xs q) :
    evalFixed q (wT a) s.left xs ≠ 0 ∧ evalFixed q (wT a) s.right xs ≠ 0 :=
  ⟨supported_right (opposite s) xs hS,supported_right s xs hS⟩

private theorem literal_nontrivial {a q : Nat} [Fact q.Prime]
    (s : Site q (wT a) (wN a)) (r : Nat) (xs : Fixed) (hS : OffSupports (wT a) (wN a) xs q) :
    literalSymbol s r xs ≠ 1 ↔ evalFixed q (wT a) s.left xs^((q-1)/r) ≠
      evalFixed q (wT a) s.right xs^((q-1)/r) := by
  rw [literalSymbol,div_pow,ne_eq,div_eq_one_iff_eq (pow_ne_zero _ (supported_nonzero s xs hS).2)]

theorem literal_root_of_unity {a q : Nat} [Fact q.Prime]
    (s : Site q (wT a) (wN a)) (r : Nat) (xs : Fixed) (hS : OffSupports (wT a) (wN a) xs q)
    (hR : r ∣ q-1) : literalSymbol s r xs ^ r = 1 := by
  obtain ⟨hl,hr⟩ := supported_nonzero s xs hS
  rw [literalSymbol,← pow_mul,Nat.div_mul_cancel hR]
  exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hl hr)

/-- Exact pointwise acceptance specification for a new eligible site.
Both its orientation and its literal two-site ratio are mathematical
objects, not user-supplied test flags. -/
def Eligible (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed) (q : Nat) : Prop :=
  ConductorScan.arithmeticGate (nextData d s) q ∧ OffSupports (wT a) (wN a) xs q ∧
    ∃ hp : q.Prime,
      let _ : Fact q.Prime := ⟨hp⟩
      ∃ site : Site q (wT a) (wN a), literalSymbol site d.r xs ≠ 1

theorem finalTest_iff (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (q : Nat) :
    finalTest a d s xs q = true ↔ Eligible a d s xs q := by
  have hTN : wT a^2+(nextData d s).D = 4*wN a := hD.symm ▸ parity_parameters a
  rw [finalTest,Bool.and_eq_true_iff,wordSupportFlag_iff,
    ConductorFixedScan.test_correct (nextData d s) (wT a) (wN a) xs hr hTN q]
  constructor
  · rintro ⟨hS,hG,hp,site,_,hn⟩
    let _ : Fact q.Prime := ⟨hp⟩
    exact ⟨hG,hS,hp,site,(literal_nontrivial site d.r xs hS).mpr hn⟩
  · rintro ⟨hG,hS,hp,site,hn⟩
    let _ : Fact q.Prime := ⟨hp⟩
    exact ⟨hS,hG,hp,site,assembly_unit_of_offSupports q _ _ xs hS,
      (literal_nontrivial site d.r xs hS).mp hn⟩

/-- Selecting the least root later cannot change a qualifying hit into
a trivial symbol: the same orientation-independent packed predicate
implies the inequality at either of the actual split sites. -/
theorem eligible_at_site {a q : Nat} [Fact q.Prime] (d : ConductorScan.Data)
    (s : CalState) (xs : Fixed) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (h : Eligible a d s xs q) (site : Site q (wT a) (wN a)) :
    literalSymbol site d.r xs ≠ 1 := by
  have ht := (finalTest_iff a d s xs hD hr q).mpr h
  have hT := (Bool.and_eq_true_iff.mp ht).2
  have hg := h.1
  have hp := (Fact.out : Nat.Prime q)
  have hTN : wT a^2+(nextData d s).D = 4*wN a := hD.symm ▸ parity_parameters a
  have hq := ConductorFixedScan.gate_odd (nextData d s) hr q hg
  have hSplit : ConductorFixedScan.splitFlag (nextData d s).D q = true :=
    (ConductorFixedScan.splitFlag_iff_discriminant _ _ hq).mpr
      ((ConductorFixedScan.discriminant_iff_site _ _ _ _ hq hTN).mpr ⟨site⟩)
  have hFlag : ConductorFixedScan.symbolFlag d.r (wT a) (wN a) xs q ((q-1)/d.r) = true := by
    simp only [ConductorFixedScan.test,ConductorScan.test,hg,ite_true,
      ConductorFixedScan.primeFlag,hp,decide_true,hSplit] at hT
    simpa only [nextData] using hT
  exact (literal_nontrivial site d.r xs h.2.1).mpr
    ((probe_iff_fixed q d.r (wT a) (wN a) site xs).mp hFlag).2

def finalScan (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed) (bound : Nat) :
    Option Nat × Nat :=
  WitnessScan.scan (finalTest a d s xs) (ConductorScan.candidates bound)

theorem finalScan_first (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (bound q : Nat) :
    (finalScan a d s xs bound).1 = some q ↔
      Eligible a d s xs q ∧ (2 ≤ q ∧ q ≤ bound) ∧
        ∀ j, 2 ≤ j → j < q → ¬ Eligible a d s xs j := by
  simp only [finalScan,WitnessScan.scan_first]
  have h := @List.find?_range'_eq_some 2 (bound-1) q (finalTest a d s xs)
  change (ConductorScan.candidates bound).find? (finalTest a d s xs) = some q ↔ _
  change (ConductorScan.candidates bound).find? (finalTest a d s xs) = some q ↔
    finalTest a d s xs q = true ∧ q ∈ ConductorScan.candidates bound ∧
      ∀ j, 2 ≤ j → j < q → (!finalTest a d s xs j) = true at h
  simpa only [ConductorScan.mem_candidates,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,finalTest_iff a d s xs hD hr] using h

/-- These are numbers of distinct candidate calls, not per-call bit costs. -/
theorem finalScan_counts (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed) (bound : Nat) :
    (finalScan a d s xs bound).2 ≤ bound-1 ∧
      ∀ q, (finalScan a d s xs bound).1 = some q →
        (finalScan a d s xs bound).2 = q-1 :=
  ⟨ConductorScan.call_bound _ _,fun q h => ConductorScan.hit_count _ _ q h⟩

structure FinalHit where
  prime : Nat
  root : Nat
  symbol : Nat
  deriving Repr

/-- This finishing step computes the symbol at the least oriented root
only after the packed first-hit scan has selected the prime. -/
def finalAt (a r q : Nat) (xs : Fixed) : Option FinalHit :=
  if hp : q.Prime then
    letI : Fact q.Prime := ⟨hp⟩
    do
      let u ← chooseRoot a q
      let L := evalFixed q (wT a) (u : ZMod q) xs
      let R := evalFixed q (wT a) ((wT a : ZMod q)-u) xs
      if L ≠ 0 ∧ R ≠ 0 then some ⟨q,u,((L/R)^((q-1)/r)).val⟩ else none
  else none

/-- The selected word is the canonical representative of a nontrivial
rth root of one, at the exact least oriented site. -/
structure HitSpec (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed)
    (bound : Nat) (out : FinalHit) : Prop where
  eligible : Eligible a d s xs out.prime
  bounds : 2 ≤ out.prime ∧ out.prime ≤ bound
  earlier : ∀ j, 2 ≤ j → j < out.prime → ¬ Eligible a d s xs j
  fresh : out.prime ∉ s.rows.map Selected.prime
  valuationOne : d.r ∣ out.prime-1 ∧ ¬ d.r*d.r ∣ out.prime-1
  site : RecordedSite a d.r ⟨out.prime,out.root,[]⟩
  leastRoot : ∀ j < out.root, rootFlag a out.prime j = false
  value :
    let _ : Fact out.prime.Prime := ⟨site.prime⟩
    let site := orientedSite site.root
    out.symbol < out.prime ∧ (out.symbol : ZMod out.prime) = literalSymbol site d.r xs ∧
      (out.symbol : ZMod out.prime) ≠ 1 ∧ (out.symbol : ZMod out.prime)^d.r = 1

def finalSeparator (a : Nat) (d : ConductorScan.Data) (s : CalState) (xs : Fixed)
    (bound : Nat) : Option FinalHit := do
  let q ← (finalScan a d s xs bound).1
  finalAt a d.r q xs

theorem finalSeparator_of_hit (a : Nat) (d : ConductorScan.Data) (s : CalState)
    (xs : Fixed) (bound : Nat) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (q : Nat) (h : (finalScan a d s xs bound).1 = some q) :
    ∃ out, finalSeparator a d s xs bound = some out ∧ out.prime = q ∧
      HitSpec a d s xs bound out := by
  obtain ⟨hE,hB,hFirst⟩ := (finalScan_first a d s xs hD hr bound q).mp h
  have hg := hE.1
  obtain ⟨_,hS,hp,site,_⟩ := hE
  have hEligible : Eligible a d s xs q := (finalScan_first a d s xs hD hr bound q).mp h |>.1
  let _ : Fact q.Prime := ⟨hp⟩
  have hRoot : chooseRoot a q ≠ none := fun h => ((chooseRoot_none_iff a q).mp h) ⟨site⟩
  have hV := ConductorScan.arithmeticGate_valuationOne (nextData d s) q hr hg
  have hFresh : q ∉ s.rows.map Selected.prime := fun hm =>
    hg.2.2.2.2.1 (List.mem_append.mpr (Or.inl hm))
  cases hR : chooseRoot a q with
  | none => exact (hRoot hR).elim
  | some u =>
    obtain ⟨hs,hmin⟩ := (chooseRoot_first a q u).mp hR
    have hz := supported_nonzero (orientedSite hs) xs hS
    let z := literalSymbol (orientedSite hs) d.r xs
    let out : FinalHit := ⟨q,u,z.val⟩
    have hZ : z ≠ 1 := eligible_at_site d s xs hD hr hEligible (orientedSite hs)
    have hPow : z^d.r=1 := literal_root_of_unity (orientedSite hs) d.r xs hS hV.1
    refine ⟨out,?_,rfl,⟨hEligible,hB,hFirst,hFresh,hV,⟨hp,hs,hV.1⟩,hmin,?_⟩⟩
    · have hG : evalFixed q (wT a) (u : ZMod q) xs ≠ 0 ∧
          evalFixed q (wT a) ((wT a : ZMod q)-u) xs ≠ 0 := hz
      simp only [finalSeparator,h,bind,Option.bind,finalAt,hp,dite_eq_left,hR,ite_eq_left hG]
      rfl
    · exact ⟨ZMod.val_lt _,ZMod.natCast_zmod_val z,
        by change (z.val : ZMod q) ≠ 1; rwa [ZMod.natCast_zmod_val],
        by change (z.val : ZMod q)^d.r = 1; rwa [ZMod.natCast_zmod_val]⟩

theorem finalSeparator_sound (a : Nat) (d : ConductorScan.Data) (s : CalState)
    (xs : Fixed) (bound : Nat) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (out : FinalHit) (h : finalSeparator a d s xs bound = some out) :
    HitSpec a d s xs bound out := by
  cases hQ : (finalScan a d s xs bound).1 with
  | none => simp [finalSeparator,hQ] at h
  | some q =>
    obtain ⟨t,ht,_,hS⟩ := finalSeparator_of_hit a d s xs bound hD hr q hQ
    have he : t=out := Option.some.inj (ht.symm.trans h)
    exact he ▸ hS

theorem finalSeparator_of_bounded_eligible (a : Nat) (d : ConductorScan.Data) (s : CalState)
    (xs : Fixed) (bound : Nat) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (h : ∃ q, 2 ≤ q ∧ q ≤ bound ∧ Eligible a d s xs q) :
    ∃ out, finalSeparator a d s xs bound = some out ∧ HitSpec a d s xs bound out := by
  cases hQ : (finalScan a d s xs bound).1 with
  | none =>
    obtain ⟨q,hl,hh,hq⟩ := h
    have hFalse := WitnessScan.scan_none _ _ hQ q ((ConductorScan.mem_candidates bound q).mpr ⟨hl,hh⟩)
    exact (Bool.noConfusion (hFalse.symm.trans ((finalTest_iff a d s xs hD hr q).mpr hq)))
  | some q =>
    obtain ⟨t,ht,_,hS⟩ := finalSeparator_of_hit a d s xs bound hD hr q hQ
    exact ⟨t,ht,hS⟩

/-- Compute the genuine corrected packet before the new bounded scan. -/
def finish (a : Nat) (d : ConductorScan.Data) (u : Nat) (es : List Entry) (s : CalState)
    (bound : Nat) : Option (Solution × FinalHit) := do
  let solution ← solveOnRows a d u es s
  let hit ← finalSeparator a d s solution.fixed bound
  return (solution,hit)

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

include ha in
/-- Soundness of the complete final call: the returned fixed packet is
nontrivial at the fresh final site, and that exact same literal packet
still has symbol one at every previously recorded oriented site. -/
theorem finish_sound (d : ConductorScan.Data) (calBound bound u : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime] [Fact d.p.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a d es calBound = some s)
    (hs : rootFlag a d.p u = true) (f : Form) (w : IntPair)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (hAway : ∀ t ∈ s.rows, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w)
    (sol : Solution) (out : FinalHit) (h : finish a d u es s bound = some (sol,out)) :
    HitSpec a d s sol.fixed bound out ∧
      ∀ (t : Selected) (_ht : t ∈ s.rows),
        ∃ (hSite : RecordedSite a d.r t),
          let _ : Fact t.prime.Prime := ⟨hSite.prime⟩
          let site := orientedSite hSite.root
          literalSymbol site d.r sol.fixed = 1 := by
  obtain ⟨ns,v,_,_,hS,_,_,_,_,hOld⟩ :=
    solveOnRows_complete ha d calBound u hD hr st es he s hCal hs f w hb hAway
  let sol' : Solution := ⟨f,ns,v,(w,1)::packet es v⟩
  have hS' : solveOnRows a d u es s = some sol' := hS
  unfold finish at h
  rw [hS'] at h
  cases hF : finalSeparator a d s sol'.fixed bound with
  | none => simp [hF] at h
  | some t =>
    have hh : sol'=sol ∧ t=out := by simpa [hF] using h
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨finalSeparator_sound a d s _ bound hD hr _ hF,hOld⟩

/-- Once a corrected packet has actually been produced, the sole extra
existence input for the final call is an eligible prime within the
supplied bound. This theorem does not seek such a bound. -/
theorem finish_of_witness (a : Nat) (d : ConductorScan.Data) (s : CalState)
    (u : Nat) (es : List Entry) (bound : Nat) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (sol : Solution) (hSol : solveOnRows a d u es s = some sol)
    (h : ∃ q, 2 ≤ q ∧ q ≤ bound ∧ Eligible a d s sol.fixed q) :
    ∃ out, finish a d u es s bound = some (sol,out) ∧ HitSpec a d s sol.fixed bound out := by
  obtain ⟨out,hSep,hS⟩ := finalSeparator_of_bounded_eligible a d s sol.fixed bound hD hr h
  exact ⟨out,by simp [finish,hSol,hSep],hS⟩

end PrimeFieldFactorization.ConductorFinalSeparator
