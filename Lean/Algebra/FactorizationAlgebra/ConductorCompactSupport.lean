import FactorizationAlgebra.ConductorBetaFirst

namespace PrimeFieldFactorization.ConductorCompactSupport

open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorGaussReduce
  ConductorAdmissibleClass ConductorInputSite ConductorSplitSite ConductorResidueIdeal
  ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- Only the reduced scalar for the true affine class and one for each
actual selected independent basis entry. The input prime is separate. -/
def compactScalars (f : Form) (es : List Entry) : List Nat :=
  f.A :: es.map (fun e => e.form.A)

private def multiplyScalars : List Nat → Nat
  | [] => 1
  | k :: ks => k * multiplyScalars ks

private theorem multiplyScalars_eq_prod (ks : List Nat) : multiplyScalars ks = ks.prod := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [multiplyScalars, List.prod_cons, ih]

/-- Compact arithmetic product, with no factor contributed by the exponents. -/
def compactProduct (f : Form) (es : List Entry) : Nat :=
  multiplyScalars (compactScalars f es)

theorem compactProduct_eq_prod (f : Form) (es : List Entry) :
    compactProduct f es = f.A * (es.map (fun e => e.form.A)).prod := by
  rw [compactProduct, multiplyScalars_eq_prod]
  rfl

private theorem basis_certified {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (r : Nat) [Fact r.Prime] (st : State a) (es : List Entry)
    (he : basisPackets a r = some (st,es)) (e : Entry) (hm : e ∈ es) :
    Certified ha r e := by
  obtain ⟨st',u,es',he',_,_,_,_,_,_,hc⟩ := basisPackets_spec ha r
  have E : es'=es := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
  exact hc e (E.symm ▸ hm)

private theorem certified_reduced {a : Nat} [Fact a.Prime] (ha : 3 < a)
    (r : Nat) (e : Entry) (h : Certified ha r e) :
    Reduced (discriminantSize a) e.form := by
  obtain ⟨i,_,hform,_,_⟩ := h
  rw [← hform]
  exact (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)

private theorem nat_not_in_site {a q k : Nat} [Fact a.Prime] [Fact q.Prime]
    (ha : 3 < a) (site : Site q (wT a) (wN a)) (H : ¬ q ∣ k) :
    (k : 𝓞 (RawCM a)) ∉ cmSiteIdeal ha site := by
  intro hk
  rw [cmSiteIdeal_eq_kernel] at hk
  have hz : (k : ZMod q)=0 := by
    simpa only [map_natCast] using RingHom.mem_ker.mp hk
  exact H ((ZMod.natCast_eq_zero_iff k q).mp hz)

/-- If either conjugate factor were contained in the actual residue
prime, its product with the other factor, the principal ideal (A),
would be contained there. The site kernel then says q divides A. -/
private theorem form_both_away {a q : Nat} [Fact a.Prime] [Fact q.Prime]
    (ha : 3 < a) (s : Site q (wT a) (wN a)) (f : Form)
    (hf : Reduced (discriminantSize a) f) (hA : ¬ q ∣ f.A) :
    ¬ formIdeal ha f ≤ cmSiteIdeal ha s ∧
      ¬ (formIdeal ha f).map (conjIntegers a).toRingHom ≤ cmSiteIdeal ha s := by
  have hn := nat_not_in_site ha s hA
  have M := ideal_mul_conjugate ha f hf
  constructor
  · intro j
    have H : Ideal.span {(f.A : 𝓞 (RawCM a))} ≤ cmSiteIdeal ha s := by
      rw [← M]
      exact Ideal.mul_le_left.trans j
    exact hn (H (Ideal.subset_span (by simp)))
  · intro j
    have H : Ideal.span {(f.A : 𝓞 (RawCM a))} ≤ cmSiteIdeal ha s := by
      rw [← M]
      exact Ideal.mul_le_right.trans j
    exact hn (H (Ideal.subset_span (by simp)))

private theorem input_away {a p q : Nat} [Fact a.Prime] [Fact p.Prime] [Fact q.Prime]
    (ha : 3 < a) (s₀ : Site p (wT a) (wN a)) (s : Site q (wT a) (wN a)) (hpq : q ≠ p) :
    ¬ cmSiteIdeal ha s₀ ≤ cmSiteIdeal ha s := by
  have hp : (p : 𝓞 (RawCM a)) ∈ cmSiteIdeal ha s₀ := by
    rw [cmSiteIdeal_eq_kernel]
    apply RingHom.mem_ker.mpr
    rw [map_natCast, ZMod.natCast_self]
  have hnd : ¬ q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with hh | hh
    · exact (Fact.out : Nat.Prime q).ne_one hh
    · exact hpq hh
  exact fun H => nat_not_in_site ha s hnd (H hp)

private theorem one_basis_norm {a q r : Nat} [Fact a.Prime] [Fact q.Prime]
    (ha : 3 < a) (s : Site q (wT a) (wN a)) (e : Entry)
    (hC : Certified ha r e) (hq : ¬ q ∣ e.form.A) :
    ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator := by
  have hf := certified_reduced ha r e hC
  obtain ⟨_,_,_,_,hgen⟩ := hC
  let row := basisWord (formIdeal ha e.form) r (decode a ha e.generator) hgen 1
  have away (s' : Site q (wT a) (wN a)) : Away (cmSiteIdeal ha s') row.idealFactors := by
    intro pair hpair _
    have E : pair=(formIdeal ha e.form,r) := by simpa [row,basisWord] using hpair
    rw [E]
    exact (form_both_away ha s' e.form hf hq).1
  have O : OffSupports (wT a) (wN a) (prepare a [row]) q :=
    prepare_offSupports ha s [row] (by
      intro entry hentry
      have E : entry=row := List.mem_singleton.mp hentry
      subst entry
      exact ⟨away s,away (opposite s)⟩)
  have OW : prepare a [row]=[(e.generator,(1 : Int))] := by
    simp [prepare,row,basisWord,encode_decode]
  rw [OW] at O
  exact O (e.generator,1) (by simp)

private theorem base_norm {a p q u r : Nat} [Fact a.Prime] [Fact p.Prime] [Fact q.Prime]
    (ha : 3 < a) (hs : rootFlag a p u=true) (s : Site q (wT a) (wN a))
    (f : Form) (w : IntPair) (hb : admissibleBeta a p u r = some (f,[(w,1)]))
    (hpq : q ≠ p) (hA : ¬ q ∣ f.A) :
    ¬ (q : Int) ∣ normZ (wT a) (wN a) w := by
  obtain ⟨hf,_,_,alpha,hgen,hw⟩ := admissibleBeta_sound ha hs r f [(w,1)] hb
  let P := cmSiteIdeal ha (orientedSite hs)
  let A := (formIdeal ha f).map (conjIntegers a).toRingHom
  let row := affineWord P A r (decode a ha alpha) hgen
  have away (s' : Site q (wT a) (wN a)) : Away (cmSiteIdeal ha s') row.idealFactors := by
    intro pair hpair _
    change pair ∈ [(P,1),(A,r)] at hpair
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hpair
    rcases hpair with rfl | rfl
    · exact input_away ha (orientedSite hs) s' hpq
    · exact (form_both_away ha s' f hf hA).2
  have O : OffSupports (wT a) (wN a) (prepare a [row]) q :=
    prepare_offSupports ha s [row] (by
      intro entry hentry
      have E : entry=row := List.mem_singleton.mp hentry
      subst entry
      exact ⟨away s,away (opposite s)⟩)
  change [(w,(1 : Int))]=prepare a [row] at hw
  rw [← hw] at O
  exact O (w,1) (by simp)

/-- The entire actual norm-exclusion input, not just a chosen packet
support and not just the nonzero exponent positions. The degree-one
analytic search only needs this for rational primes admitting a
genuine split site. -/
theorem actual_words_away {a p q u r : Nat}
    [Fact a.Prime] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (ha : 3 < a) (hs : rootFlag a p u=true) (s : Site q (wT a) (wN a))
    (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a p u r = some (f,[(w,1)]))
    (he : basisPackets a r = some (st,es))
    (hpq : q ≠ p) (hM : ¬ q ∣ compactProduct f es) :
    ∀ x ∈ actualWords w es, ¬ (q : Int) ∣ normZ (wT a) (wN a) x := by
  rw [compactProduct, multiplyScalars_eq_prod] at hM
  have hAf : f.A ∈ compactScalars f es := by simp [compactScalars]
  have hA : ¬ q ∣ f.A := fun H => hM (H.trans (List.dvd_prod hAf))
  intro x hx
  change x ∈ w::es.map Entry.generator at hx
  rcases List.mem_cons.mp hx with hx | hx
  · rw [hx]
    exact base_norm ha hs s f w hb hpq hA
  · obtain ⟨e,heE,rfl⟩ := List.mem_map.mp hx
    have hAe : e.form.A ∈ compactScalars f es := by
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,heE,rfl⟩)
    have hne : ¬ q ∣ e.form.A := fun H => hM (H.trans (List.dvd_prod hAe))
    exact one_basis_norm ha s e (basis_certified ha r st es he e heE) hne

/-- The arithmetic prepass may list composites. Only rational
split-prime members enter the analytic exclusion estimate; every
such member divides a compact scalar or is the distinguished p. -/
theorem norm_exclusion_prime_support {a p q u r : Nat}
    [Fact a.Prime] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (ha : 3 < a) (hs : rootFlag a p u=true) (s : Site q (wT a) (wN a))
    (f : Form) (w : IntPair) (st : State a) (es : List Entry) (bound : Nat)
    (hb : admissibleBeta a p u r = some (f,[(w,1)]))
    (he : basisPackets a r = some (st,es))
    (hq : q ∈ normExclusions a bound (actualWords w es)) :
    q=p ∨ q ∣ compactProduct f es := by
  by_cases hp : q=p
  · exact Or.inl hp
  · refine Or.inr ?_
    by_contra hn
    obtain ⟨_,x,hx,hd⟩ := (mem_normExclusions _ _ _ _).mp hq
    exact (actual_words_away ha hs s f w st es hb he hp hn x hx) hd

theorem next_avoid_prime_support {a q u : Nat}
    [Fact a.Prime] [Fact q.Prime]
    (ha : 3 < a) (d : ConductorScan.Data) [Fact d.p.Prime] [Fact d.r.Prime]
    (hs : rootFlag a d.p u=true) (s : Site q (wT a) (wN a))
    (f : Form) (w : IntPair) (st : State a) (es : List Entry) (bound : Nat) (cal : CalState)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (hq : q ∈ (nextData (protectedData a bound (actualWords w es) d) cal).avoid) :
    q ∈ cal.rows.map Selected.prime ∨ q ∈ d.avoid ∨ q=d.p ∨ q ∣ compactProduct f es := by
  change q ∈ cal.rows.map Selected.prime ++ (normExclusions a bound (actualWords w es)++d.avoid) at hq
  rcases List.mem_append.mp hq with hsel | hq
  · exact Or.inl hsel
  · rcases List.mem_append.mp hq with hn | hex
    · exact Or.inr (Or.inr (norm_exclusion_prime_support ha hs s f w st es bound hb he hn))
    · exact Or.inr (Or.inl hex)

private theorem coefficient_bound {D : Nat} {f : Form} (hf : Reduced D f) :
    0 < f.A ∧ f.A ≤ (D/3).sqrt := by
  refine ⟨hf.1,?_⟩
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using reduced_norm_bound D f hf

private theorem prod_pos_and_bound {C : Nat} (xs : List Nat)
    (H : ∀ i ∈ xs, 0 < i ∧ i ≤ C) :
    0 < xs.prod ∧ xs.prod ≤ C^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxl⟩ := H x (by simp)
    obtain ⟨ht,htl⟩ := ih (fun i hi => H i (by simp [hi]))
    refine ⟨Nat.mul_pos hx ht,?_⟩
    rw [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm (C^xs.length) C]
    exact Nat.mul_le_mul hxl htl

/-- Concrete scalar-product size, not an unexplained log bound on
large generator norms or on the arbitrary initial caller exclusions. -/
theorem compact_product_bound {a p u r : Nat}
    [Fact a.Prime] [Fact p.Prime] [Fact r.Prime]
    (ha : 3 < a) (hs : rootFlag a p u=true)
    (f : Form) (w : IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a p u r = some (f,[(w,1)]))
    (he : basisPackets a r = some (st,es)) :
    0 < compactProduct f es ∧
      compactProduct f es ≤ (((discriminantSize a)/3).sqrt)^(es.length+1) := by
  obtain ⟨hf,_,_,_,_,_⟩ := admissibleBeta_sound ha hs r f [(w,1)] hb
  have H (k : Nat) (hk : k ∈ compactScalars f es) :
      0 < k ∧ k ≤ (((discriminantSize a)/3).sqrt) := by
    change k ∈ f.A :: es.map (fun e => e.form.A) at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact coefficient_bound hf
    · obtain ⟨e,heE,rfl⟩ := List.mem_map.mp hk
      exact coefficient_bound (certified_reduced ha r e (basis_certified ha r st es he e heE))
  simpa only [compactProduct,multiplyScalars_eq_prod,compactScalars,List.length_cons,List.length_map] using
    prod_pos_and_bound (compactScalars f es) H

/-- A fixed calibration vector cannot introduce a literal generator
outside the certified basis. The final solution's constructive
payload has the same packet with the actual base word prepended. -/
theorem packet_words (es : List Entry) (v : Vector) (x : IntPair × Int)
    (h : x ∈ packet es v) : x.1 ∈ es.map Entry.generator := by
  induction es generalizing v with
  | nil => simp [packet] at h
  | cons e es ih =>
    cases v with
    | nil => simp [packet] at h
    | cons n v =>
      change x ∈ (e.generator,(n : Int))::packet es v at h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih _ h)

end PrimeFieldFactorization.ConductorCompactSupport
