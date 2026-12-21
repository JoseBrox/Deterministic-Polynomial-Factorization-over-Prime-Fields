import FactorizationAlgebra.ConductorCompactSupport

namespace PrimeFieldFactorization.ConductorCalibrationWitness

open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorGaussReduce
  ConductorAdmissibleClass ConductorInputSite ConductorSplitSite
  ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations
  ConductorCalibrationDimension ConductorCompactSupport QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField BigOperators

/-- The order and exponents are those of the literal scan, and the ideal
factors retain the corresponding selected reduced basis entries. -/
structure AuthenticPacket {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (r : Nat) (es : List Entry) (v : Vector) (rows : List (PrincipalWord a)) : Prop where
  encoded : prepare a rows = packet es v
  ideals : rows.map PrincipalWord.idealFactors =
    List.zipWith (fun e (_ : Nat) => [(formIdeal ha e.form,r)]) es v

private theorem basis_receipts {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (r : Nat) (es : List Entry) (v : Vector)
    (hC : ∀ e ∈ es, Certified ha r e) :
    ∃ rows : List (PrincipalWord a), AuthenticPacket ha r es v rows := by
  induction es generalizing v with
  | nil => exact ⟨[],⟨by simp [prepare,packet], by simp⟩⟩
  | cons e es ih =>
    cases v with
    | nil => exact ⟨[],⟨by simp [prepare,packet], by simp⟩⟩
    | cons j v =>
      obtain ⟨_,_,_,_,hgen⟩ := hC e (by simp)
      obtain ⟨rows, hrows, hFactors⟩ := ih v (fun t ht => hC t (by simp [ht]))
      let row := basisWord (formIdeal ha e.form) r (decode a ha e.generator) hgen (j : Int)
      refine ⟨row :: rows, ?_, ?_⟩
      · change (encode a row.generator, row.exponent) :: prepare a rows =
          (e.generator, (j : Int)) :: packet es v
        simp only [row, basisWord, encode_decode, hrows]
      · simp only [List.map_cons, List.zipWith_cons_cons, row, basisWord, hFactors]

/-- Every actual next vector in the homogeneous loop is a nonzero reduced
tuple, and its literal word sequence comes from the certified principal
power of each corresponding returned basis ideal. -/
theorem reachable_packet {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (d : ConductorScan.Data) [Fact d.r.Prime] (es : List Entry) (st : State a)
    (he : basisPackets a d.r = some (st,es)) (bound : Nat)
    (s : CalState) (reach : Reachable a d es bound s) (v : Vector)
    (hv : nextVector es.length s = some v) :
    v ∈ grid d.r es.length ∧ v ≠ zeroVector es.length ∧
      ∃ rows : List (PrincipalWord a), AuthenticPacket ha d.r es v rows := by
  have hm := List.mem_of_find?_eq_some hv
  have hFlag : decide (v ≠ zeroVector es.length) = true := List.find?_some (p := fun j : Vector => decide (j ≠ zeroVector es.length)) hv
  have hn := of_decide_eq_true hFlag
  obtain ⟨st',_,es',he',_,_,_,_,_,_,hC⟩ := basisPackets_spec ha d.r
  have eEq : es' = es := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
  refine ⟨((reachable_accounts a d es bound s reach v).mp hm).1,hn,?_⟩
  exact basis_receipts ha d.r es v (fun e h => hC e (eEq.symm ▸ h))

/-- The arithmetic product of previously accepted reference conductors.
The absence of repeated accepted primes is certified below, rather than assumed. -/
def seenProduct : List Selected → Nat
  | [] => 1
  | t :: ts => t.prime * seenProduct ts

theorem seenProduct_eq (ts : List Selected) :
    seenProduct ts = (ts.map Selected.prime).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [seenProduct,List.map_cons,List.prod_cons,ih]

/-- The arithmetic charge owned by this controller, excluding the input
prime and the original caller avoid list. -/
def mixedProduct (f : Form) (es : List Entry) (s : CalState) : Nat :=
  compactProduct f es * seenProduct s.rows

/-- Bounded, pairwise distinct genuine past primes and their exact product
envelope. No arbitrary list is substituted for the controller's rows. -/
theorem reachable_seen {a : Nat} [Fact a.Prime] (d : ConductorScan.Data)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (es : List Entry)
    (bound : Nat) (s : CalState) (reach : Reachable a d es bound s) :
    (s.rows.map Selected.prime).Nodup ∧ (∀ t ∈ s.rows, t.prime.Prime ∧ t.prime ≤ bound) ∧
      0 < seenProduct s.rows ∧ seenProduct s.rows ≤ bound ^ s.rows.length := by
  induction reach with
  | start => simp [initial, seenProduct]
  | @next old out reach hStep ih =>
    obtain ⟨hDistinct, hOld, hPos,hLe⟩ := ih
    obtain ⟨v,t,_,hGather,_,_,hRows,_⟩ := advance_step a d es bound old out hStep
    have hHit := gathered_prime a (nextData d old) (packet es v) bound es t hGather
    have hTN : wT a^2+(nextData d old).D=4*wN a := hD.symm ▸ parity_parameters a
    obtain ⟨hE,hB,_⟩ := (ConductorFixedScan.search_first_iff (nextData d old)
      (wT a) (wN a) (packet es v) hr hTN bound t.prime).mp hHit
    refine ⟨advance_fresh a d es bound hD hr old out hDistinct hStep, ?_, ?_, ?_⟩
    · rw [hRows]
      intro row hm
      rcases List.mem_cons.mp hm with h | h
      · exact h.symm ▸ ⟨hE.2.1,hB.2⟩
      · exact hOld row h
    · rw [hRows]
      exact Nat.mul_pos hE.2.1.pos hPos
    · rw [hRows,List.length_cons,pow_succ',seenProduct]
      exact Nat.mul_le_mul hB.2 hLe

theorem reachable_mixed_bound {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (d : ConductorScan.Data) [Fact d.p.Prime] [Fact d.r.Prime]
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (bound u : Nat)
    (hs : rootFlag a d.p u = true) (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (s : CalState) (reach : Reachable a (protectedData a bound (actualWords w es) d) es bound s) :
    0 < mixedProduct f es s ∧ mixedProduct f es s ≤
      ((d.D/3).sqrt)^(es.length+1) * (max 1 bound)^es.length := by
  let dp := protectedData a bound (actualWords w es) d
  let _ : Fact dp.r.Prime := ‹Fact d.r.Prime›
  obtain ⟨hM,hSize⟩ := compact_product_bound ha hs f w st es hb he
  obtain ⟨_,_,hSeen,hBound⟩ := reachable_seen dp hD hr es bound s reach
  obtain ⟨_,_,hCount⟩ := reachable_count ha dp bound hD hr st es he s reach
  have hz : zeroVector es.length ∈ s.live := (reachable_accounts a dp es bound s reach _).mpr
    ⟨(mem_grid _ _ _).mpr (by
        constructor
        · simp [zeroVector]
        · intro i hi
          have hi0 : i = 0 := List.eq_of_mem_replicate hi
          change i < d.r
          rw [hi0]
          omega),
      fun t _ => keeps_zero t _⟩
  have hL : 0 < s.live.length := List.length_pos_of_mem hz
  have hPow : d.r ^ s.rows.length ≤ d.r ^ es.length := by
    calc
      d.r^s.rows.length = 1*(d.r^s.rows.length) := (Nat.one_mul _).symm
      _ ≤ s.live.length*d.r^s.rows.length := Nat.mul_le_mul_right _ (show 1 ≤ s.live.length from hL)
      _ = d.r^es.length := hCount
  have hN : s.rows.length ≤ es.length := (Nat.pow_le_pow_iff_right (by omega)).mp hPow
  have hB : seenProduct s.rows ≤ (max 1 bound) ^ es.length := by
    exact hBound.trans ((Nat.pow_le_pow_left (Nat.le_max_right _ _) _).trans
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)) hN))
  exact ⟨Nat.mul_pos hM hSeen, Nat.mul_le_mul (by simpa [hD] using hSize) hB⟩

private theorem seen_dvd (s : CalState) {q : Nat} (hq : q ∈ s.rows.map Selected.prime) :
    q ∣ seenProduct s.rows := by
  rw [seenProduct_eq]
  exact List.dvd_prod hq

/-- Exact rational split-prime support of the owned mixed exclusions:
the original caller avoid list and distinguished p are charged
separately. No bounds are asserted for arbitrary initial exclusions. -/
theorem mixed_prime_dvd {a q : Nat} [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)
    (d : ConductorScan.Data) [Fact d.p.Prime] [Fact d.r.Prime] {u : Nat}
    (hs : rootFlag a d.p u = true) (site : Site q (wT a) (wN a))
    (f : Form) (w : IntPair) (st : State a) (es : List Entry) (bound : Nat) (s : CalState)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (hp : q ≠ d.p) (h0 : q ∉ d.avoid)
    (hBad : q ∈ (nextData (protectedData a bound (actualWords w es) d) s).avoid ∨
      ∃ x ∈ actualWords w es, (q : Int) ∣ normZ (wT a) (wN a) x) :
    q ∣ mixedProduct f es s := by
  refine Or.elim hBad ?_ ?_
  · intro hn
    rcases next_avoid_prime_support ha d hs site f w st es bound s hb he hn with h | h | h | h
    · exact (seen_dvd s h).trans (dvd_mul_left _ _)
    · exact (h0 h).elim
    · exact (hp h).elim
    · exact h.trans (dvd_mul_right _ _)
  · rintro ⟨x,hx,hd⟩
    have hm : q ∣ compactProduct f es := by
      by_contra h
      exact actual_words_away ha hs site f w st es hb he hp h x hx hd
    exact hm.trans (dvd_mul_right _ _)

/-- All distinct bad rational split primes owned by the controller have
radical dividing the compact mixed charge. The finite set can include
actual word-norm divisors beyond the calibration-prepass cutoff. -/
theorem mixed_radical_dvd {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (d : ConductorScan.Data) [Fact d.p.Prime] [Fact d.r.Prime] {u : Nat}
    (hs : rootFlag a d.p u = true) (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (bound : Nat) (s : CalState)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (hPos : 0 < mixedProduct f es s) (Q : Finset Nat)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ d.p ∧ q ∉ d.avoid ∧
      Nonempty (Site q (wT a) (wN a)) ∧
      (q ∈ (nextData (protectedData a bound (actualWords w es) d) s).avoid ∨
        ∃ x ∈ actualWords w es, (q : Int) ∣ normZ (wT a) (wN a) x)) :
    (∏ q ∈ Q, q) ∣ mixedProduct f es s := by
  refine (Finset.prod_dvd_prod_of_subset Q (mixedProduct f es s).primeFactors id ?_).trans
    (Nat.prod_primeFactors_dvd _)
  intro q hq
  obtain ⟨hP,hp,h0,⟨site⟩,hBad⟩ := hQ q hq
  let _ : Fact q.Prime := ⟨hP⟩
  exact Nat.mem_primeFactors.mpr
    ⟨hP,mixed_prime_dvd ha d hs site f w st es bound s hb he hp h0 hBad,hPos.ne'⟩

private theorem calibration_ne_input {q : Nat} (hp : 0 < q)
    (d : ConductorScan.Data) (hr : 2 ≤ d.r) (hInput : d.p % d.r ≠ 1)
    (hVal : d.r ∣ q-1) : q ≠ d.p := by
  have he : q-1+1 = q := by omega
  have hMod : q % d.r = 1 := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hVal,zero_add]
    simp [Nat.mod_eq_of_lt (by omega : 1 < d.r)]
  intro h
  exact hInput (h ▸ hMod)

/-- The only remaining input is an actual prime in the analytic window
with valuation one and genuine principal-ratio nontriviality. The
prepared-word support and every previously observed or norm-excluded
prime are discharged from the compact mixed exclusion. The original
caller avoid list is still explicit. -/
theorem available_of_principal {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (d : ConductorScan.Data) [Fact d.p.Prime] [Fact d.r.Prime]
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) (C bound u : Nat)
    (hB : cutoff .calibration C d.r d.D d.p ≤ bound)
    (hInput : d.p % d.r ≠ 1)
    (hs : rootFlag a d.p u = true) (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (hSeed : ∀ s, Reachable a (protectedData a bound (actualWords w es) d) es bound s →
      ∀ v, nextVector es.length s = some v →
      ∀ rows : List (PrincipalWord a), AuthenticPacket ha d.r es v rows →
      ∃ q : Nat, ∃ hP : q.Prime, let _ : Fact q.Prime := ⟨hP⟩
        q ≤ cutoff .calibration C d.r d.D d.p ∧
        d.r ∣ q-1 ∧ ¬ d.r*d.r ∣ q-1 ∧ q ∉ d.avoid ∧ ¬ q ∣ mixedProduct f es s ∧
        ∃ site : Site q (wT a) (wN a), (actualRatio ha site rows)^((q-1)/d.r) ≠ 1) :
    Available a (protectedData a bound (actualWords w es) d) es bound := by
  let dp := protectedData a bound (actualWords w es) d
  let _ : Fact dp.r.Prime := ‹Fact d.r.Prime›
  intro s hReach v hNext
  obtain ⟨_,_,rows,hRows⟩ := reachable_packet ha dp es st he bound s hReach v hNext
  obtain ⟨q,hP,hq,hV,hV2,h0,hM,site,hSym⟩ := hSeed s hReach v hNext rows hRows
  let _ : Fact q.Prime := ⟨hP⟩
  have hp := calibration_ne_input hP.pos d hr hInput hV
  have hAvoid : q ∉ (nextData dp s).avoid := fun h =>
    hM (mixed_prime_dvd ha d hs site f w st es bound s hb he hp h0 (Or.inl h))
  have hOff : OffSupports (wT a) (wN a) (packet es v) q := by
    intro x hx hd
    have hWord : x.1 ∈ actualWords w es :=
      List.mem_cons_of_mem _ (packet_words es v x hx)
    exact hM (mixed_prime_dvd ha d hs site f w st es bound s hb he hp h0
      (Or.inr ⟨x.1,hWord,hd⟩))
  have hWitness : CMWitness .calibration C (nextData dp s) (wT a) (wN a) (packet es v) q := by
    refine ⟨hP,hq,hV,hV2,hAvoid,hInput,hOff,site,?_⟩
    unfold RatioNontrivial
    rw [← hRows.encoded, actualRatio_eq_prepared ha site rows]
    exact hSym
  have hTN : wT a^2+(nextData dp s).D = 4*wN a := hD.symm ▸ parity_parameters a
  obtain ⟨hLower,hUpper,hEligible⟩ :=
    candidate_of_cmWitness .calibration C (nextData dp s) (wT a) (wN a) (packet es v) hr hTN q hWitness
  exact ⟨q,hLower,hUpper.trans hB,hEligible⟩

end PrimeFieldFactorization.ConductorCalibrationWitness
