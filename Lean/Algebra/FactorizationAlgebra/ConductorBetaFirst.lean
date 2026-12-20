import FactorizationAlgebra.ConductorLocalQuotient

namespace PrimeFieldFactorization.ConductorBetaFirst
open ConductorCMOrder ConductorPrincipalWords ConductorInputSite ConductorTorsionPackets
  ConductorTorsionBasis ConductorObservations ConductorAdaptiveCalibration
  ConductorWitnessTransfer ConductorAdmissibleClass ConductorAffineOffsets
  ConductorFinalSeparator ConductorReducedForm QuadraticConductorBatch
open ConductorCalibrationDimension (affineSolve run_reachable)
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- Finite reference exclusion prepass. It tests literal norm divisibility
on the bounded candidate addresses; it neither factors the norms nor
makes a bit-cost promise. -/
def normExclusions (a bound : Nat) (ws : List IntPair) : List Nat :=
  (ConductorScan.candidates bound).filter fun q =>
    ws.any (fun w => decide ((q : Int) ∣ normZ (wT a) (wN a) w))

theorem mem_normExclusions (a bound : Nat) (ws : List IntPair) (q : Nat) :
    q ∈ normExclusions a bound ws ↔
      (2 ≤ q ∧ q ≤ bound) ∧ ∃ w ∈ ws, (q : Int) ∣ normZ (wT a) (wN a) w := by
  simp [normExclusions,List.any_eq_true,ConductorScan.mem_candidates]

def protectedData (a bound : Nat) (ws : List IntPair) (d : ConductorScan.Data) : ConductorScan.Data :=
  { d with avoid := normExclusions a bound ws ++ d.avoid }

def actualWords (w : IntPair) (es : List Entry) : List IntPair :=
  w::es.map Entry.generator

theorem protected_gate_avoids (a bound : Nat) (ws : List IntPair) (d : ConductorScan.Data)
    (s : CalState) (q : Nat) (hb : 2 ≤ q ∧ q ≤ bound)
    (hg : ConductorScan.arithmeticGate (nextData (protectedData a bound ws d) s) q) :
    ∀ w ∈ ws, ¬ (q : Int) ∣ normZ (wT a) (wN a) w := by
  intro w hw hdiv
  have he := (mem_normExclusions a bound ws q).mpr ⟨hb,w,hw,hdiv⟩
  apply hg.2.2.2.2.1
  change q ∈ s.rows.map Selected.prime ++ (normExclusions a bound ws++d.avoid)
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl he)))

/-- Every actual recorded row was selected inside the protected
interval; therefore every pre-excluded literal norm is genuinely
off support there. No output support premise is needed. -/
theorem reachable_protected_rows (a bound : Nat) (ws : List IntPair) (d : ConductorScan.Data)
    (es : List Entry) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (s : CalState) (hR : Reachable a (protectedData a bound ws d) es bound s) :
    ∀ t ∈ s.rows, ∀ w ∈ ws, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w := by
  let d' := protectedData a bound ws d
  induction hR with
  | start => simp [initial]
  | @next old out _ hStep ih =>
    obtain ⟨v,t,_,hGather,_,_,hRows,_⟩ := advance_step a d' es bound old out hStep
    have hh := gathered_prime a (nextData d' old) (packet es v) bound es t hGather
    have hTN : wT a^2+(nextData d' old).D = 4*wN a := hD.symm ▸ parity_parameters a
    obtain ⟨hE,hB,_⟩ :=
      (ConductorFixedScan.search_first_iff (nextData d' old) _ _ (packet es v) hr hTN bound t.prime).mp hh
    intro u hu
    rw [hRows] at hu
    rcases List.mem_cons.mp hu with he | hu
    · subst u
      exact protected_gate_avoids a bound ws d old t.prime hB hE.1
    · exact ih u hu

theorem calibration_protected_rows (a bound : Nat) (ws : List IntPair) (d : ConductorScan.Data)
    (es : List Entry) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (s : CalState) (h : calibrate a (protectedData a bound ws d) es bound = some s) :
    ∀ t ∈ s.rows, ∀ w ∈ ws, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w :=
  reachable_protected_rows a bound ws d es hD hr s
    (run_reachable a (protectedData a bound ws d) es bound _ _ _ .start h)

/-- The remaining calibration premise asks only for an eligible prime
inside the supplied protected interval at each reached nonterminal
state. It is not a conclusion of this module. -/
def Available (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat) : Prop :=
  ∀ s, Reachable a d es bound s → ∀ v, nextVector es.length s = some v →
    ∃ q, 2 ≤ q ∧ q ≤ bound ∧
      ConductorFixedScan.Eligible (nextData d s) (wT a) (wN a) (packet es v) q

theorem protected_bounded_hits (a bound : Nat) (w : IntPair) (d : ConductorScan.Data)
    (es : List Entry) (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r)
    (h : Available a (protectedData a bound (actualWords w es) d) es bound) :
    BoundedHits a (protectedData a bound (actualWords w es) d) es bound := by
  let d' := protectedData a bound (actualWords w es) d
  intro s hs v hv
  have hTN : wT a^2+(nextData d' s).D = 4*wN a := hD.symm ▸ parity_parameters a
  obtain ⟨q,hHit,hE,hBound⟩ :=
    ConductorFixedScan.search_of_bounded_witness (nextData d' s) _ _ (packet es v)
      hr hTN bound (h s hs v hv)
  refine ⟨q,hHit,?_⟩
  intro e he
  exact protected_gate_avoids a bound (actualWords w es) d s q hBound hE.1 _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))

def baseWord (a p u r : Nat) : Option (Form × IntPair) := do
  let (f,ws) ← admissibleBeta a p u r
  match ws with
  | [x] => if x.2 = 1 then some (f,x.1) else none
  | _ => none

theorem baseWord_iff (a p u r : Nat) (f : Form) (w : IntPair) :
    baseWord a p u r = some (f,w) ↔ admissibleBeta a p u r = some (f,[(w,1)]) := by
  constructor
  · intro h
    cases hb : admissibleBeta a p u r with
    | none => simp [baseWord,hb] at h
    | some b =>
      obtain ⟨g,ws⟩ := b
      cases ws with
      | nil => simp [baseWord,hb] at h
      | cons x xs =>
        obtain ⟨z,k⟩ := x
        cases xs with
        | cons y ys => simp [baseWord,hb] at h
        | nil =>
          by_cases hk : k=1
          · subst k
            have he : g=f ∧ z=w := by simpa [baseWord,hb] using h
            simp [he.1,he.2]
          · simp [baseWord,hb,hk] at h
  · intro h
    simp [baseWord,h]

/-- Reuse the precomputed word; do not run the reference principal
generator search for a second time after calibration. -/
def solvePrepared (a r : Nat) (es : List Entry) (s : CalState) (f : Form) (w : IntPair) :
    Option Solution := do
  let ns ← offsetsAt a r s.rows w
  if h : ns.length = s.rows.length then
    let v ← affineSolve r es.length s (fun i => ns.get (Fin.cast h.symm i))
    pure ⟨f,ns,v,(w,1)::packet es v⟩
  else none

theorem solvePrepared_eq (a : Nat) (d : ConductorScan.Data) (u : Nat) (es : List Entry)
    (s : CalState) (f : Form) (w : IntPair)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)])) :
    solveOnRows a d u es s = solvePrepared a d.r es s f w := by
  simp [solveOnRows,solvePrepared,hb]

structure Result where
  beta : IntPair
  basis : List Entry
  cal : CalState
  solution : Solution
  separator : FinalHit

/-- The β₀-first reference controller. A genuine affine base word
must exist before the basis scan; the integer norm supports of that
same word and all basis words are installed before calibration. -/
def controller (a : Nat) (d : ConductorScan.Data) (u calBound finalBound : Nat) : Option Result :=
  (baseWord a d.p u d.r).bind fun b =>
    (basisPackets a d.r).bind fun e =>
      let dp := protectedData a calBound (actualWords b.2 e.2) d
      (calibrate a dp e.2 calBound).bind fun s =>
        (solvePrepared a d.r e.2 s b.1 b.2).bind fun sol =>
          (finalSeparator a dp s sol.fixed finalBound).bind fun t =>
            some ⟨b.2,e.2,s,sol,t⟩

/-- Literal option semantics, including the exact prepared computation
used after the guarded calibration, with no independent α oracle. -/
theorem controller_success_iff (a : Nat) (d : ConductorScan.Data) (u calBound finalBound : Nat)
    (out : Result) :
    controller a d u calBound finalBound = some out ↔
      ∃ (f : Form) (st : State a),
        admissibleBeta a d.p u d.r = some (f,[(out.beta,1)]) ∧
        basisPackets a d.r = some (st,out.basis) ∧
        let dp := protectedData a calBound (actualWords out.beta out.basis) d
        calibrate a dp out.basis calBound = some out.cal ∧
        solvePrepared a d.r out.basis out.cal f out.beta = some out.solution ∧
        finalSeparator a dp out.cal out.solution.fixed finalBound = some out.separator := by
  unfold controller
  constructor
  · intro h
    obtain ⟨⟨f,w⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨st,es⟩,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sol,hSol,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hit,hHit,h⟩ := Option.bind_eq_some_iff.mp h
    have ho : (⟨w,es,s,sol,hit⟩ : Result) = out := Option.some.inj h
    subst out
    exact ⟨f,st,(baseWord_iff _ _ _ _ _ _).mp hb,he,hs,hSol,hHit⟩
  · rintro ⟨f,st,hb,he,hs,hSol,hHit⟩
    exact Option.bind_eq_some_iff.mpr ⟨(f,out.beta),(baseWord_iff _ _ _ _ _ _).mpr hb,
      Option.bind_eq_some_iff.mpr ⟨(st,out.basis),he,
      Option.bind_eq_some_iff.mpr ⟨out.cal,hs,
      Option.bind_eq_some_iff.mpr ⟨out.solution,hSol,
      Option.bind_eq_some_iff.mpr ⟨out.separator,hHit,rfl⟩⟩⟩⟩⟩

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

include ha in
/-- Genuine successful old-row guards and the fresh separator with the
same literal packet. No hypothesis about the β₀ word at old sites is
supplied: its chosen support is excluded by the controller itself. -/
theorem controller_sound (d : ConductorScan.Data) (u calBound finalBound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime] [Fact d.p.Prime]
    (hs : rootFlag a d.p u = true) (out : Result)
    (h : controller a d u calBound finalBound = some out) :
    let dp := protectedData a calBound (actualWords out.beta out.basis) d
    (∀ t ∈ out.cal.rows, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) out.beta) ∧
    HitSpec a dp out.cal out.solution.fixed finalBound out.separator ∧
    ∀ (t : Selected) (_ht : t ∈ out.cal.rows),
      ∃ hSite : RecordedSite a d.r t,
        let _ : Fact t.prime.Prime := ⟨hSite.prime⟩
        let site := orientedSite hSite.root
        literalSymbol site d.r out.solution.fixed = 1 := by
  obtain ⟨f,st,hb,he,hCal,hSol,hSep⟩ := (controller_success_iff a d u calBound finalBound out).mp h
  let dp := protectedData a calBound (actualWords out.beta out.basis) d
  have hAway (t : Selected) (ht : t ∈ out.cal.rows) :
      ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) out.beta :=
    calibration_protected_rows a calBound (actualWords out.beta out.basis) d out.basis hD hr
      out.cal hCal t ht _ (by simp [actualWords])
  let _ : Fact dp.r.Prime := ‹Fact d.r.Prime›
  let _ : Fact dp.p.Prime := ‹Fact d.p.Prime›
  have hBeta : admissibleBeta a dp.p u dp.r = some (f,[(out.beta,1)]) := hb
  have hS : solveOnRows a dp u out.basis out.cal = some out.solution :=
    (solvePrepared_eq a dp u out.basis out.cal f out.beta hBeta).trans hSol
  have hSep' : finalSeparator a dp out.cal out.solution.fixed finalBound = some out.separator := hSep
  have hF : finish a dp u out.basis out.cal finalBound = some (out.solution,out.separator) := by
    simp [finish,hS,hSep']
  exact ⟨hAway,finish_sound ha dp calBound finalBound u hD hr st out.basis he
    out.cal hCal hs f out.beta hBeta hAway out.solution out.separator hF⟩

include ha in
/-- Full conditional controller termination. The two bounded eligible
witness inputs remain explicit; neither presupposes a support theorem
about the already chosen β₀ at the recorded calibration sites. -/
theorem controller_of_witnesses (d : ConductorScan.Data) (u calBound finalBound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime] [Fact d.p.Prime]
    (hs : rootFlag a d.p u = true)
    (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (hCal : Available a (protectedData a calBound (actualWords w es) d) es calBound)
    (hFinal : ∀ s sol,
      calibrate a (protectedData a calBound (actualWords w es) d) es calBound = some s →
      solvePrepared a d.r es s f w = some sol →
      ∃ q, 2 ≤ q ∧ q ≤ finalBound ∧
        Eligible a (protectedData a calBound (actualWords w es) d) s sol.fixed q) :
    ∃ out, controller a d u calBound finalBound = some out := by
  let dp := protectedData a calBound (actualWords w es) d
  let _ : Fact dp.p.Prime := ‹Fact d.p.Prime›
  let _ : Fact dp.r.Prime := ‹Fact d.r.Prime›
  obtain ⟨s,hS,_,_⟩ := calibrate_complete ha dp calBound hD hr st es he
    (protected_bounded_hits a calBound w d es hD hr hCal)
  have hAway (t : Selected) (ht : t ∈ s.rows) :
      ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w :=
    calibration_protected_rows a calBound (actualWords w es) d es hD hr s hS t ht _ (by simp [actualWords])
  obtain ⟨ns,v,_,_,hSol,_,_,_,_,_⟩ :=
    solveOnRows_complete ha dp calBound u hD hr st es he s hS hs f w hb hAway
  let sol : Solution := ⟨f,ns,v,(w,1)::packet es v⟩
  have hP : solvePrepared a d.r es s f w = some sol :=
    (solvePrepared_eq a dp u es s f w hb).symm.trans hSol
  obtain ⟨t,ht,_⟩ := finalSeparator_of_bounded_eligible a dp s sol.fixed finalBound hD hr
    (hFinal s sol hS hP)
  refine ⟨⟨w,es,s,sol,t⟩,(controller_success_iff a d u calBound finalBound _).mpr ?_⟩
  exact ⟨f,st,hb,he,hS,hP,ht⟩

end PrimeFieldFactorization.ConductorBetaFirst
