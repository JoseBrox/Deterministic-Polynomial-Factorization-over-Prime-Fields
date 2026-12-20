import FactorizationAlgebra.ConductorCalibrationDimension

namespace PrimeFieldFactorization.ConductorAffineOffsets
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer ConductorInputSite ConductorTorsionPackets
  ConductorTorsionBasis ConductorObservations ConductorAdaptiveCalibration
  ConductorAdmissibleClass ConductorGaussReduce ConductorReducedForm QuadraticConductorBatch
open ConductorCalibrationDimension (affineSolve affineSolve_exact affineChecks calibration_rows run_reachable)
open SharedCMWitness (discriminantSize)
open scoped NumberField

structure RecordedSite (a r : Nat) (t : Selected) : Prop where
  prime : t.prime.Prime
  root : rootFlag a t.prime t.root = true
  divides : r ∣ t.prime-1

/-- The arithmetic row records the orientation and the actual basis-word
observations, not just unidentified residues of the correct order. -/
structure CalibratedRow (a r : Nat) (es : List Entry) (t : Selected) : Prop where
  site : RecordedSite a r t
  observed :
    let _ : Fact t.prime.Prime := ⟨site.prime⟩
    ∃ vs : List (ZMod t.prime), t.values = vs.map ZMod.val ∧
      List.Forall₂ (fun e z => observeWord a t.prime r t.root e.generator = some z) es vs

/-- Reuse the literal stored root. Both sides of the affine ratio are
checked, with an explicit exclusion of the actual integral support. -/
def offsetAt (a r : Nat) (t : Selected) (w : IntPair) : Option Nat :=
  if hp : t.prime.Prime then
    letI : Fact t.prime.Prime := ⟨hp⟩
    if rootFlag a t.prime t.root = true ∧ r ∣ t.prime-1 ∧
        ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w then
      (observeWord a t.prime r t.root w).map ZMod.val
    else none
  else none

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

/-- Exact offset certificate at the two actual primes of the stored
split fibre. The integer output is the canonical residue. -/
structure OffsetSpec (r : Nat) (t : Selected) (w : IntPair) (n : Nat) : Prop where
  site : RecordedSite a r t
  support : ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w
  value :
    let _ : Fact t.prime.Prime := ⟨site.prime⟩
    let s := orientedSite site.root
    let x := reduceCMAt ha s (decode a ha w)
    let y := reduceCMAt ha (opposite s) (decode a ha w)
    n < t.prime ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (n : ZMod t.prime) = (x/y)^((t.prime-1)/r) ∧ (n : ZMod t.prime)^r = 1

theorem offsetAt_sound (r : Nat) (t : Selected) (w : IntPair) (n : Nat)
    (h : offsetAt a r t w = some n) : OffsetSpec ha r t w n := by
  by_cases hp : t.prime.Prime
  · let _ : Fact t.prime.Prime := ⟨hp⟩
    by_cases hG : rootFlag a t.prime t.root = true ∧ r ∣ t.prime-1 ∧
        ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w
    · have hO : (observeWord a t.prime r t.root w).map ZMod.val = some n := by
        simpa [offsetAt,hp,hG] using h
      cases hN : observeWord a t.prime r t.root w with
      | none => simp [hN] at hO
      | some z =>
        have hz : z.val = n := by simpa [hN] using hO
        have hActual := observation_actual ha hG.1 hG.2.1 w z hN
        refine ⟨⟨hp,hG.1,hG.2.1⟩,hG.2.2,?_⟩
        subst n
        exact ⟨ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val] using hActual⟩
    · simp [offsetAt,hp,hG] at h
  · simp [offsetAt,hp] at h

omit ha [Fact a.Prime] in
theorem offsetAt_total (r : Nat) (t : Selected) (w : IntPair)
    (hS : RecordedSite a r t) (hW : ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w) :
    ∃ n, offsetAt a r t w = some n := by
  let _ : Fact t.prime.Prime := ⟨hS.prime⟩
  let s := orientedSite hS.root
  have hn : evalWord t.prime s.left w * evalWord t.prime s.right w =
      (normZ (wT a) (wN a) w : ZMod t.prime) := by
    simp only [evalWord,normZ,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [← s.trace_eq,← s.norm_eq]
    ring
  have hxy : evalWord t.prime s.left w ≠ 0 ∧ evalWord t.prime s.right w ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [hn]
    intro h
    exact hW ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  let z := (evalWord t.prime s.left w / evalWord t.prime s.right w)^((t.prime-1)/r)
  have he := (observeWord_iff hS.root w z).mpr ⟨hxy.1,hxy.2,rfl⟩
  have hG := And.intro hS.root (And.intro hS.divides hW)
  exact ⟨z.val,by simp [offsetAt,hS.prime,hG,he]⟩

def offsetsAt (a r : Nat) (ts : List Selected) (w : IntPair) : Option (List Nat) :=
  ts.mapM (fun t => offsetAt a r t w)

theorem offsetsAt_total (r : Nat) (ts : List Selected) (w : IntPair)
    (hs : ∀ t ∈ ts, RecordedSite a r t)
    (hW : ∀ t ∈ ts, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w) :
    ∃ ns, offsetsAt a r ts w = some ns ∧
      List.Forall₂ (fun t n => OffsetSpec ha r t w n) ts ns := by
  induction ts with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons t ts ih =>
    obtain ⟨n,hn⟩ := offsetAt_total r t w (hs t (by simp)) (hW t (by simp))
    obtain ⟨ns,hns,hRel⟩ := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
      (fun t ht => hW t (List.mem_cons_of_mem _ ht))
    exact ⟨n::ns,by simp [offsetsAt,List.mapM_cons,hn,show ts.mapM _ = _ from hns],
      .cons (offsetAt_sound ha r t w n hn) hRel⟩

include ha in
theorem advanced_row_is_calibrated (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s out : CalState) (h : advance a d es bound s = some out) :
    ∃ t, out.rows = t::s.rows ∧ CalibratedRow a d.r es t := by
  obtain ⟨v,t,_,ht,hGuard,_,hRows,_⟩ := advance_step a d es bound s out h
  have hHit := gathered_prime a (nextData d s) (packet es v) bound es t ht
  have hTN : wT a^2+(nextData d s).D = 4*wN a := hD.symm ▸ parity_parameters a
  have hE := ((ConductorFixedScan.search_first_iff (nextData d s) _ _
    (packet es v) hr hTN bound t.prime).mp hHit).1
  let _ : Fact t.prime.Prime := ⟨hE.2.1⟩
  let _ : Fact (nextData d s).r.Prime := ‹Fact d.r.Prime›
  obtain ⟨u,hs,vs,hGather,_,_,_,hRel,_⟩ := gatherSelected_of_hit ha (nextData d s) _ bound
    hD hr st es he hHit ((supportGuard_iff a t.prime es).mp hGuard)
  have hq : d.r ∣ t.prime-1 := (ConductorScan.arithmeticGate_valuationOne (nextData d s) t.prime hr hE.1).1
  have hRel' : List.Forall₂ (fun e z => observeWord a t.prime d.r u e.generator = some z) es vs := by
    apply hRel.imp
    intro e z h
    apply (observeWord_iff hs _ _).mpr
    simp only [reduceCMAt_decode,opposite] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hMat : CalibratedRow a d.r es ⟨t.prime,u,vs.map ZMod.val⟩ :=
    ⟨⟨hE.2.1,hs,hq⟩,⟨vs,rfl,hRel'⟩⟩
  have heq : t = ⟨t.prime,u,vs.map ZMod.val⟩ := Option.some.inj (ht.symm.trans hGather)
  exact ⟨t,hRows,heq.symm ▸ hMat⟩

include ha in
theorem reachable_rows_calibrated (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hR : Reachable a d es bound s) :
    ∀ t ∈ s.rows, CalibratedRow a d.r es t := by
  induction hR with
  | start => simp [initial]
  | next _ hA ih =>
    obtain ⟨t,ht,hC⟩ := advanced_row_is_calibrated ha d bound hD hr st es he _ _ hA
    intro u hu
    rw [ht] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hC
    · exact ih u hu

/-- Offset equation for exactly the literal fixed scan packet: evaluate
the actual affine generator first and then the signed correction on
the same two oriented residue sites. -/
theorem affine_packet_value (r : Nat) (es : List Entry) (t : Selected)
    (hC : CalibratedRow a r es t) (w : IntPair) (n : Nat) (ho : OffsetSpec ha r t w n)
    (v : Vector) (hv : v.length = es.length) :
    let _ : Fact t.prime.Prime := ⟨hC.site.prime⟩
    let s := orientedSite hC.site.root
    let xs := (w,(1 : Int))::packet es v
    (evalFixed t.prime (wT a) s.left xs / evalFixed t.prime (wT a) s.right xs)^((t.prime-1)/r) =
      (n : ZMod t.prime) * rowValue t v := by
  let _ : Fact t.prime.Prime := ⟨hC.site.prime⟩
  let s := orientedSite hC.site.root
  obtain ⟨vs,hvs,hRel⟩ := hC.observed
  have hmap : List.Forall₂ (fun w z => observeWord a t.prime r t.root w = some z)
      (es.map Entry.generator) vs := (List.forall₂_map_left_iff (f := Entry.generator)).mpr hRel
  have hCorr := observed_signed_packet hC.site.root _ _ hmap (v.map Int.ofNat) (by simp [hv])
  have hRow :
      (List.zipWith (fun z k => z^k) vs (v.map Int.ofNat)).prod = rowValue t v := by
    unfold rowValue
    rw [hvs]
    clear hCorr hmap hRel hvs hv
    induction vs generalizing v with
    | nil => simp
    | cons z zs ih =>
      cases v with
      | nil => simp
      | cons k ks =>
        simp only [List.map_cons,List.zipWith_cons_cons,List.prod_cons,ZMod.natCast_zmod_val]
        rw [show z ^ Int.ofNat k = z^k from zpow_natCast z k]
        exact congrArg (fun x => z^k*x) (ih ks)
  have hOff :
      (n : ZMod t.prime) = (evalWord t.prime s.left w / evalWord t.prime s.right w)^((t.prime-1)/r) := by
    have hh := ho.value.2.2.2.1
    simpa only [reduceCMAt_decode,opposite,evalWord] using hh
  change (evalFixed t.prime (wT a) s.left ((w,1)::packet es v) /
    evalFixed t.prime (wT a) s.right ((w,1)::packet es v))^((t.prime-1)/r) = _
  have hL : evalFixed t.prime (wT a) s.left ((w,1)::packet es v) =
      evalWord t.prime s.left w * evalFixed t.prime (wT a) s.left (packet es v) := by
    simp [evalFixed,factorWords,evalWord]
  have hR : evalFixed t.prime (wT a) s.right ((w,1)::packet es v) =
      evalWord t.prime s.right w * evalFixed t.prime (wT a) s.right (packet es v) := by
    simp [evalFixed,factorWords,evalWord]
  rw [hL,hR,← div_mul_div_comm,mul_pow,← hOff]
  exact congrArg (fun z => (n : ZMod t.prime)*z) (hCorr.trans hRow)

/-- Actual end-to-end fixed packet for the unique affine zero on these
recorded rows. Offset arity is checked before invoking the verified
reference solve. -/
structure Solution where
  form : Form
  offsets : List Nat
  coordinates : Vector
  fixed : Fixed

def solveOnRows (a : Nat) (d : ConductorScan.Data) (u : Nat) (es : List Entry)
    (s : CalState) : Option Solution := do
  let (f,base) ← admissibleBeta a d.p u d.r
  match base with
  | [(w,1)] =>
    let ns ← offsetsAt a d.r s.rows w
    if h : ns.length = s.rows.length then
      let v ← affineSolve d.r es.length s (fun i => ns.get (Fin.cast h.symm i))
      pure ⟨f,ns,v,(w,1)::packet es v⟩
    else none
  | _ => none

include ha in
/-- Given the literal β₀ produced by the admissible-class procedure and
its support avoidance at the completed calibration sites, compute all
offsets and the unique compatible reduced vector, and authenticate the
vanishing of the literal output packet at each old oriented prime. -/
theorem solveOnRows_complete (d : ConductorScan.Data) (bound u : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime] [Fact d.p.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a d es bound = some s)
    (hs : rootFlag a d.p u = true) (f : Form) (w : IntPair)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (hAway : ∀ t ∈ s.rows, ¬ (t.prime : Int) ∣ normZ (wT a) (wN a) w) :
    ∃ (ns : List Nat) (v : Vector) (hn : ns.length = s.rows.length)
      (_hf : Reduced (discriminantSize a) f),
      solveOnRows a d u es s = some ⟨f,ns,v,(w,1)::packet es v⟩ ∧
      Ideal.span {decode a ha w} = cmSiteIdeal ha (orientedSite hs) *
        ((formIdeal ha f).map (conjIntegers a).toRingHom)^d.r ∧
      v ∈ grid d.r es.length ∧
      List.Forall₂ (fun t n => OffsetSpec ha d.r t w n) s.rows ns ∧
      (∀ y ∈ grid d.r es.length,
        affineChecks s (fun i => ns.get (Fin.cast hn.symm i)) y = true ↔ y=v) ∧
      ∀ (t : Selected) (_ht : t ∈ s.rows),
        ∃ (hSite : RecordedSite a d.r t),
          let _ : Fact t.prime.Prime := ⟨hSite.prime⟩
          let site := orientedSite hSite.root
          let xs := (w,(1 : Int))::packet es v
          (evalFixed t.prime (wT a) site.left xs/evalFixed t.prime (wT a) site.right xs)^
            ((t.prime-1)/d.r) = 1 := by
  have hReach : Reachable a d es bound s := run_reachable a d es bound _ _ _ .start hCal
  have hC := reachable_rows_calibrated ha d bound hD hr st es he s hReach
  obtain ⟨hA,hZero⟩ := calibrate_sound a d es bound (by omega) s hCal
  obtain ⟨hrows,hValid⟩ := calibration_rows ha d bound hD hr st es he s hCal
  obtain ⟨ns,hns,hRel⟩ := offsetsAt_total ha d.r s.rows w (fun t ht => (hC t ht).site) hAway
  have hn := hRel.length_eq.symm
  let o (i : Fin s.rows.length) := ns.get (Fin.cast hn.symm i)
  have hOffset (i : Fin s.rows.length) : OffsetSpec ha d.r (s.rows.get i) w (o i) :=
    hRel.get i.isLt ((Fin.cast hn.symm i).isLt)
  have hOff (i : Fin s.rows.length) : (o i : ZMod (s.rows.get i).prime)^d.r=1 :=
    (hOffset i).value.2.2.2.2
  obtain ⟨v,hv,hGrid,hUnique⟩ := affineSolve_exact d.r es.length s hA hValid hrows hZero o hOff
  have hChecks := (hUnique v hGrid).mpr rfl
  have hvLen := ((mem_grid _ _ _).mp hGrid).1
  obtain ⟨hf,_,_,alpha,hGen,hW⟩ := admissibleBeta_sound ha hs d.r f [(w,1)] hb
  have hEq : w = alpha := by simpa [prepare,affineWord,encode_decode] using hW
  refine ⟨ns,v,hn,hf,?_,hEq.symm ▸ hGen,hGrid,hRel,hUnique,?_⟩
  · simp only [solveOnRows,hb,bind,Option.bind,hns,dite_eq_left hn]
    change (affineSolve d.r es.length s o).bind
      (fun x => some (Solution.mk f ns x ((w,1)::packet es x))) = _
    rw [hv,Option.bind_some]
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    let ht := hC (s.rows.get i) (List.get_mem ..)
    refine ⟨ht.site,?_⟩
    have hVal := affine_packet_value ha d.r es _ ht w (o i) (hOffset i) v hvLen
    have hi := (List.all_eq_true.mp hChecks i (by simp))
    exact Eq.trans hVal (of_decide_eq_true hi)

end PrimeFieldFactorization.ConductorAffineOffsets
