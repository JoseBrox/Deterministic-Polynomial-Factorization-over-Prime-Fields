import FactorizationAlgebra.ConductorObservations

namespace PrimeFieldFactorization.ConductorAdaptiveCalibration
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer ConductorInputSite ConductorTorsionPackets
  ConductorTorsionBasis ConductorObservations QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField

abbrev Vector := List Nat

/-- All reduced exponent tuples for the actual independent basis, in
deterministic order. This finite reference search uses no cyclic logs. -/
def grid (r : Nat) : Nat → List Vector
  | 0 => [[]]
  | d+1 => (List.range r).flatMap fun j => (grid r d).map (List.cons j)

theorem mem_grid (r d : Nat) (v : Vector) :
    v ∈ grid r d ↔ v.length=d ∧ ∀ j ∈ v, j<r := by
  induction d generalizing v with
  | zero => cases v <;> simp [grid]
  | succ d ih =>
    cases v with
    | nil => simp [grid]
    | cons j v =>
      simp only [grid,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.mem_cons]
      constructor
      · rintro ⟨k,hk,y,hy,rfl,rfl⟩
        obtain ⟨hl,hh⟩ := (ih _).mp hy
        exact ⟨hl,fun x hx => hx.elim (fun h => h.symm ▸ hk) (hh x)⟩
      · rintro ⟨hl,hh⟩
        exact ⟨j,hh j (Or.inl rfl),v,(ih v).mpr ⟨hl,fun x hx => hh x (Or.inr hx)⟩,rfl,rfl⟩

theorem grid_nodup (r d : Nat) : (grid r d).Nodup := by
  induction d with
  | zero => simp [grid]
  | succ d ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => ih.map List.cons_injective,?_⟩
    apply (List.nodup_range : (List.range r).Nodup).imp
    intro i j hne
    apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hi
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hj
    exact hne (List.cons.inj (hx.trans hy.symm)).1

def zeroVector (d : Nat) : Vector := List.replicate d 0

def rowValue (t : Selected) (v : Vector) : ZMod t.prime :=
  (List.zipWith (fun (a n : Nat) => (a : ZMod t.prime)^n) t.values v).prod

def keeps (t : Selected) (v : Vector) : Bool := decide (rowValue t v = 1)

theorem keeps_zero (t : Selected) (d : Nat) : keeps t (zeroVector d) = true := by
  have hh (xs : List Nat) (n : Nat) :
      (List.zipWith (fun (a k : Nat) => (a : ZMod t.prime)^k) xs (List.replicate n 0)).prod = 1 := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n => simp [List.replicate_succ,ih]
  exact decide_eq_true (hh t.values d)

def packet (es : List Entry) (v : Vector) : Fixed :=
  List.zipWith Prod.mk (es.map Entry.generator) (v.map Int.ofNat)

structure CalState where
  rows : List Selected
  live : List Vector
  deriving Repr

def initial (r width : Nat) : CalState := ⟨[],grid r width⟩

def nextVector (width : Nat) (s : CalState) : Option Vector :=
  s.live.find? (fun v => decide (v ≠ zeroVector width))

def nextData (d : ConductorScan.Data) (s : CalState) : ConductorScan.Data :=
  { d with avoid := s.rows.map Selected.prime ++ d.avoid }

def supportGuard (a q : Nat) (es : List Entry) : Bool :=
  es.all fun e => decide (¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator)

theorem supportGuard_iff (a q : Nat) (es : List Entry) :
    supportGuard a q es = true ↔ ∀ e ∈ es, ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator := by
  simp [supportGuard,List.all_eq_true]

/-- At each step select one nonzero surviving direction. After a
genuine bounded scan hit, collect its real observations and filter the
exact multiplicative kernel. A guard forbids an empty-progress step. -/
def advance (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (s : CalState) : Option CalState := do
  let v ← nextVector es.length s
  let t ← gatherSelected a (nextData d s) (packet es v) bound es
  if supportGuard a t.prime es && !keeps t v then
    some ⟨t::s.rows,s.live.filter (keeps t)⟩
  else none

theorem advance_step (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (s out : CalState) (h : advance a d es bound s = some out) :
    ∃ (v : Vector) (t : Selected),
      nextVector es.length s = some v ∧
      gatherSelected a (nextData d s) (packet es v) bound es = some t ∧
      supportGuard a t.prime es = true ∧ keeps t v = false ∧
      out.rows = t::s.rows ∧ out.live = s.live.filter (keeps t) := by
  cases hV : nextVector es.length s with
  | none => simp [advance,hV] at h
  | some v =>
    cases hT : gatherSelected a (nextData d s) (packet es v) bound es with
    | none => simp [advance,hV,hT] at h
    | some t =>
      simp only [advance,hV,hT,bind,Option.bind] at h
      split at h
      · rename_i hGood
        have hEq : (⟨t::s.rows,s.live.filter (keeps t)⟩ : CalState) = out := Option.some.inj h
        obtain ⟨hS,hN⟩ := Bool.and_eq_true_iff.mp hGood
        exact ⟨v,t,rfl,hT,hS,by simpa using hN,
          (congrArg CalState.rows hEq).symm,(congrArg CalState.live hEq).symm⟩
      · cases h

theorem advance_strict (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (s out : CalState) (h : advance a d es bound s = some out) :
    out.live.length < s.live.length := by
  obtain ⟨v,t,hV,_,_,hNot,_,hl⟩ := advance_step a d es bound s out h
  have hv : v ∈ s.live := List.mem_of_find?_eq_some hV
  rw [hl]
  have hle := List.length_filter_le (keeps t) s.live
  by_contra! h
  have he := (List.length_filter_eq_length_iff.mp (Nat.le_antisymm hle h)) v hv
  simp [hNot] at he

/-- Exact specification of the finite common kernel, with no row
dimension or probability assumption. -/
def Accounts (r width : Nat) (s : CalState) : Prop :=
  ∀ v, v ∈ s.live ↔ v ∈ grid r width ∧ ∀ t ∈ s.rows, keeps t v = true

theorem advance_accounts (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (s out : CalState) (hS : Accounts d.r es.length s) (h : advance a d es bound s = some out) :
    Accounts d.r es.length out := by
  obtain ⟨_,t,_,_,_,_,hr,hl⟩ := advance_step a d es bound s out h
  intro v
  rw [hr,hl,List.mem_filter,hS]
  constructor
  · rintro ⟨⟨hv,hs⟩,ht⟩
    refine ⟨hv,fun row hrow => ?_⟩
    rcases List.mem_cons.mp hrow with rfl | hh
    · exact ht
    · exact hs row hh
  · rintro ⟨hv,ht⟩
    exact ⟨⟨hv,fun row hrow => ht row (List.mem_cons_of_mem _ hrow)⟩,ht t List.mem_cons_self⟩

def run (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat) :
    Nat → CalState → Option CalState
  | 0, s => if (nextVector es.length s).isNone then some s else none
  | fuel+1, s => if (nextVector es.length s).isNone then some s else do
      let out ← advance a d es bound s
      run a d es bound fuel out

theorem run_sound (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound fuel : Nat)
    (s out : CalState) (hS : Accounts d.r es.length s) (hN : s.live.Nodup)
    (h : run a d es bound fuel s = some out) :
    Accounts d.r es.length out ∧ out.live.Nodup ∧ nextVector es.length out = none := by
  induction fuel generalizing s with
  | zero =>
    cases hv : nextVector es.length s with
    | none =>
      have he : s=out := by simpa [run,hv] using h
      exact he ▸ ⟨hS,hN,hv⟩
    | some v => simp [run,hv] at h
  | succ n ih =>
    cases hv : nextVector es.length s with
    | none =>
      have he : s=out := by simpa [run,hv] using h
      exact he ▸ ⟨hS,hN,hv⟩
    | some v =>
      cases hA : advance a d es bound s with
      | none => simp [run,hv,hA] at h
      | some mid =>
        have hm : run a d es bound n mid = some out := by simpa [run,hv,hA] using h
        obtain ⟨_,t,_,_,_,_,_,hl⟩ := advance_step a d es bound s mid hA
        exact ih mid (advance_accounts a d es bound s mid hS hA)
          (hl.symm ▸ (hN.filter (keeps t))) hm

/-- The initial finite search budget is enough for any sequence of
successful strictly shrinking calibration steps. -/
def calibrate (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat) :
    Option CalState :=
  let s := initial d.r es.length
  run a d es bound s.live.length s

theorem calibrate_sound (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (hr : 0 < d.r) (out : CalState) (h : calibrate a d es bound = some out) :
    Accounts d.r es.length out ∧ out.live = [zeroVector es.length] := by
  have hi : Accounts d.r es.length (initial d.r es.length) := by simp [Accounts,initial]
  have hn : (initial d.r es.length).live.Nodup := grid_nodup _ _
  obtain ⟨hA,hN,hV⟩ := run_sound a d es bound _ _ out hi hn h
  let z := zeroVector es.length
  have hz : z ∈ out.live := (hA z).mpr ⟨(mem_grid d.r es.length z).mpr
    ⟨by simp [z,zeroVector],by simp [z,zeroVector,hr]⟩,fun t _ => keeps_zero t es.length⟩
  have he (v : Vector) (hv : v ∈ out.live) : v=z := by
    have hh := List.find?_eq_none.mp hV v hv
    exact not_not.mp (fun h => hh (decide_eq_true h))
  refine ⟨hA,?_⟩
  cases hl : out.live with
  | nil => simp [hl] at hz
  | cons v vs =>
    have hv := he v (by simp [hl])
    subst v
    have hh := (List.nodup_cons.mp (hl ▸ hN)).1
    cases hv : vs with
    | nil => rfl
    | cons y ys =>
      have hy := he y (by simp [hl,hv])
      exact (hh (by simp [hv,hy])).elim


private theorem rowValue_cast (q u : Nat) [Fact q.Prime] (vs : List (ZMod q)) (v : Vector) :
    rowValue ⟨q,u,vs.map ZMod.val⟩ v =
      (List.zipWith (fun z k => z^k) vs (v.map Int.ofNat)).prod := by
  induction vs generalizing v with
  | nil => simp [rowValue]
  | cons z vs ih =>
    cases v with
    | nil => simp [rowValue]
    | cons k v =>
      change (List.zipWith (fun (a n : Nat) => (a : ZMod q)^n)
          ((z::vs).map ZMod.val) (k::v)).prod =
        (List.zipWith (fun (z : ZMod q) (k : Int) => z^k) (z::vs) ((k::v).map Int.ofNat)).prod
      simp only [List.map_cons,List.zipWith_cons_cons,List.prod_cons,
        ZMod.natCast_zmod_val]
      rw [show z ^ Int.ofNat k = z^k from zpow_natCast z k]
      exact congrArg (fun x => z^k*x) (ih v)

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

include ha in
/-- The chosen-site row from an actual bounded hit rejects the very
vector sent to the packed scan, rather than merely carrying a detached
Boolean. Support avoidance for the full basis remains explicit. -/
theorem selected_packet_progress (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (v : Vector) (hv : v.length = es.length) (q : Nat)
    (hHit : (ConductorFixedScan.search d (wT a) (wN a) (packet es v) bound).1 = some q)
    (hAway : ∀ e ∈ es, ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator) :
    ∃ t : Selected, gatherSelected a d (packet es v) bound es = some t ∧
      t.prime = q ∧ keeps t v = false := by
  have hTN : wT a^2+d.D = 4*wN a := hD.symm ▸ parity_parameters a
  have hE := ((ConductorFixedScan.search_first_iff d _ _ (packet es v) hr hTN bound q).mp hHit).1
  have hPass := (ConductorFixedScan.test_correct d _ _ (packet es v) hr hTN q).mpr hE
  obtain ⟨hg,hp,site,_,_⟩ := hE
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨u,hs,vs,hGather,_,_,_,hRel,_⟩ :=
    gatherSelected_of_hit ha d _ bound hD hr st es he hHit hAway
  let t : Selected := ⟨q,u,vs.map ZMod.val⟩
  refine ⟨t,hGather,rfl,?_⟩
  have hObs : List.Forall₂ (fun e v' => observeWord a q d.r u e.generator = some v') es vs := by
    apply hRel.imp
    intro e z h
    apply (observeWord_iff hs _ _).mpr
    simp only [reduceCMAt_decode,opposite] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hMap : List.Forall₂ (fun w z => observeWord a q d.r u w = some z)
      (es.map Entry.generator) vs := (List.forall₂_map_left_iff (f := Entry.generator)).mpr hObs
  have hSigned := observed_signed_packet hs _ _ hMap (v.map Int.ofNat) (by simp [hv])
  have hSplit : ConductorFixedScan.splitFlag d.D q = true :=
    (ConductorFixedScan.splitFlag_iff_discriminant _ _ (ConductorFixedScan.gate_odd d hr q hg)).mpr
      ((ConductorFixedScan.discriminant_iff_site _ _ _ _
        (ConductorFixedScan.gate_odd d hr q hg) hTN).mpr ⟨site⟩)
  have hFlag : ConductorFixedScan.symbolFlag d.r (wT a) (wN a) (packet es v) q ((q-1)/d.r) = true := by
    simpa [ConductorFixedScan.test,ConductorScan.test,hg,ConductorFixedScan.primeFlag,hp,hSplit] using hPass
  have hNZ := ((probe_iff_fixed q d.r (wT a) (wN a) (orientedSite hs) (packet es v)).mp hFlag).2
  apply Bool.eq_false_iff.mpr
  intro hk
  have hh : rowValue t v = 1 := of_decide_eq_true hk
  rw [rowValue_cast] at hh
  have hv1 :
      (evalFixed q (wT a) (orientedSite hs).left (packet es v) /
        evalFixed q (wT a) (orientedSite hs).right (packet es v))^((q-1)/d.r) = 1 :=
    hSigned.trans hh
  rw [div_pow] at hv1
  by_cases hh0 : evalFixed q (wT a) (orientedSite hs).right (packet es v)^((q-1)/d.r) = 0
  · simp [hh0] at hv1
  · exact hNZ ((div_eq_one_iff_eq hh0).mp hv1)

include ha in
theorem advance_of_hit (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hS : Accounts d.r es.length s)
    (v : Vector) (hv : nextVector es.length s = some v) (q : Nat)
    (hHit : (ConductorFixedScan.search (nextData d s) (wT a) (wN a) (packet es v) bound).1 = some q)
    (hAway : ∀ e ∈ es, ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator) :
    ∃ out, advance a d es bound s = some out := by
  have hvLen := ((mem_grid d.r es.length v).mp
    ((hS v).mp (List.mem_of_find?_eq_some hv)).1).1
  let _ : Fact (nextData d s).r.Prime := ‹Fact d.r.Prime›
  obtain ⟨t,ht,hq,hKeep⟩ :=
    selected_packet_progress ha (nextData d s) bound hD hr st es he v hvLen q hHit hAway
  have hG := (supportGuard_iff a q es).mpr hAway
  exact ⟨⟨t::s.rows,s.live.filter (keeps t)⟩,by simp [advance,hv,ht,hq,hKeep,hG]⟩

/-- Precisely states the still-external condition: at every entered
nonterminal state, the actual bounded search has a support-avoiding
hit for the selected surviving vector. It does not assert ERH. -/
inductive Reachable (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat) :
    CalState → Prop
  | start : Reachable a d es bound (initial d.r es.length)
  | next {s out : CalState} : Reachable a d es bound s →
      advance a d es bound s = some out → Reachable a d es bound out

def BoundedHits (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat) : Prop :=
  ∀ s, Reachable a d es bound s → ∀ v, nextVector es.length s = some v →
    ∃ q, (ConductorFixedScan.search (nextData d s) (wT a) (wN a) (packet es v) bound).1 = some q ∧
      ∀ e ∈ es, ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator

theorem reachable_accounts (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (s : CalState) (h : Reachable a d es bound s) : Accounts d.r es.length s := by
  induction h with
  | start => simp [Accounts,initial]
  | next _ hA hI => exact advance_accounts a d es bound _ _ hI hA

include ha in
theorem calibrate_complete (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (hB : BoundedHits a d es bound) :
    ∃ out, calibrate a d es bound = some out ∧
      Accounts d.r es.length out ∧ out.live = [zeroVector es.length] := by
  have go (fuel : Nat) (s : CalState) (hS : Reachable a d es bound s)
      (hlen : s.live.length ≤ fuel) : ∃ out, run a d es bound fuel s = some out := by
    induction fuel generalizing s with
    | zero =>
      cases hV : nextVector es.length s with
      | none => exact ⟨s,by simp [run,hV]⟩
      | some v =>
        have hv : v ∈ s.live := List.mem_of_find?_eq_some hV
        have hn : s.live = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
        simp [hn] at hv
    | succ fuel ih =>
      cases hV : nextVector es.length s with
      | none => exact ⟨s,by simp [run,hV]⟩
      | some v =>
        obtain ⟨q,hHit,hAway⟩ := hB s hS v hV
        obtain ⟨mid,hMid⟩ := advance_of_hit ha d bound hD hr st es he s
          (reachable_accounts a d es bound s hS) v hV q hHit hAway
        have hSmall := advance_strict a d es bound s mid hMid
        obtain ⟨out,hOut⟩ := ih mid (.next hS hMid) (by omega)
        exact ⟨out,by simp [run,hV,hMid,hOut]⟩
  obtain ⟨out,hOut⟩ := go _ _ .start le_rfl
  have hCal : calibrate a d es bound = some out := hOut
  exact ⟨out,hCal,calibrate_sound a d es bound (by omega) out hCal⟩


theorem gathered_prime (a : Nat) (d : ConductorScan.Data) (xs : Fixed) (bound : Nat)
    (es : List Entry) (t : Selected) (h : gatherSelected a d xs bound es = some t) :
    (ConductorFixedScan.search d (wT a) (wN a) xs bound).1 = some t.prime := by
  cases hR : (ConductorFixedScan.search d (wT a) (wN a) xs bound).1 with
  | none => simp [gatherSelected,hR] at h
  | some q =>
    by_cases hq : q.Prime
    · let _ : Fact q.Prime := ⟨hq⟩
      have hA : gatherAt a q d.r es = some t := by simpa [gatherSelected,hR,hq] using h
      cases hU : chooseRoot a q with
      | none => simp [gatherAt,hU] at hA
      | some u =>
        cases hW : observeWords a q d.r u (es.map Entry.generator) with
        | none => simp [gatherAt,hU,hW] at hA
        | some vs =>
          have he : (⟨q,u,vs.map ZMod.val⟩ : Selected) = t := by simpa [gatherAt,hU,hW] using hA
          exact congrArg (fun t : Selected => some t.prime) he
    · simp [gatherSelected,hR,hq] at h

theorem advance_fresh (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (s out : CalState)
    (hs : (s.rows.map Selected.prime).Nodup) (h : advance a d es bound s = some out) :
    (out.rows.map Selected.prime).Nodup := by
  obtain ⟨v,t,_,ht,_,_,hrows,_⟩ := advance_step a d es bound s out h
  have hHit := gathered_prime a (nextData d s) (packet es v) bound es t ht
  have hTN : wT a^2+(nextData d s).D = 4*wN a := hD.symm ▸ parity_parameters a
  have hGate := ((ConductorFixedScan.search_first_iff (nextData d s)
    (wT a) (wN a) (packet es v) hr hTN bound t.prime).mp hHit).1.1
  have hn := hGate.2.2.2.2.1
  rw [hrows,List.map_cons,List.nodup_cons]
  exact ⟨fun hm => hn (List.mem_append.mpr (Or.inl hm)),hs⟩

/-- End-to-end reference entry point on the genuine basis packets. -/
def calibrateBasis (a : Nat) (d : ConductorScan.Data) (bound : Nat) :
    Option (State a × CalState) := do
  let (st,es) ← basisPackets a d.r
  let out ← calibrate a d es bound
  pure (st,out)

end PrimeFieldFactorization.ConductorAdaptiveCalibration
