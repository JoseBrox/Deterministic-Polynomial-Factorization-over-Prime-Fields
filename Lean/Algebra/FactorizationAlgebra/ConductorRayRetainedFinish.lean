import FactorizationAlgebra.ConductorRayCrossKernel
import FactorizationAlgebra.ConductorHilbertCaller

namespace PrimeFieldFactorization.ConductorRayRetainedFinish

open CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct
open ConductorPrimaryFinish ConductorHilbertCaller ExactMonic
open Polynomial

theorem projected_read {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (s : ConductorRayCrossRow.LiftRay p P.degree (h+1))
    (q : RayInput p P.degree (h+1) × Hilbert p P.degree (h+1))
    (hq : ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data =
      some q) : projectRay P t r q.1 = some q.2 := by
  unfold ConductorRayDenominator.produceProjected ConductorRayComplement.produceProjected at hq
  obtain ⟨_,_,hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨R,_,hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hq
  exact hb

theorem fromRay_projected {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1))
    (s : ConductorRayCrossRow.LiftRay p P.degree (h+1))
    (a b : Hilbert p P.degree (h+1))
    (he : ConductorRayCrossRow.fromRay P t r base s = some (a,b)) :
    ∃ R, ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data =
      some (R,b) := by
  obtain ⟨q,hq,hc⟩ := Option.bind_eq_some_iff.mp he
  split at hc
  · obtain ⟨u,_,hu⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨q.1,hq.trans (congrArg (fun z => some (q.1,z)) (congrArg Prod.snd hu))⟩
  · contradiction

/-- Proof-only view of the literal retained product as the existing
    PrimaryProduct assembly on the very rays produced from this catalog. -/
theorem products_catalog {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1))
    (ss : List (ConductorRayCrossRow.LiftRay p P.degree (h+1)))
    (a b : Hilbert p P.degree (h+1))
    (he : ConductorRayCrossRow.products P t r base ss = some (a,b)) :
    ∃ cat : List (RayInput p P.degree (h+1) × Hilbert p P.degree (h+1)),
      List.Forall₂ (fun s q =>
        ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data =
          some q) ss cat ∧ rayProduct P t r (cat.map Prod.fst) = some b := by
  induction ss generalizing a b with
  | nil =>
    have e : (hilbertOps P t).one = b := congrArg Prod.snd (Option.some.inj he)
    exact ⟨[],.nil,congrArg some e⟩
  | cons s ss ih =>
    obtain ⟨⟨a₀,b₀⟩,hh,ht⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨a₁,b₁⟩,ht,hb⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨R,hR⟩ := fromRay_projected P t r base s a₀ b₀ hh
    obtain ⟨last,hL,hP⟩ := ih a₁ b₁ ht
    refine ⟨(R,b₀)::last,.cons hR hL,?_⟩
    rw [List.map_cons,rayProduct,projected_read P t r s (R,b₀) hR,Option.bind_some,hP,
      Option.map_some,Option.some.injEq]
    exact congrArg Prod.snd hb

theorem emitted_catalog {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (e : ConductorRayCrossKernel.Entry p P.degree (h+1))
    (he : ConductorRayCrossRow.run P t r e.1.exponent e.1.image e.1.rays = some e.2) :
    ∃ cat : List (RayInput p P.degree (h+1) × Hilbert p P.degree (h+1)),
      List.Forall₂ (fun s q =>
        ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data =
          some q) e.1.rays cat ∧
        rayProduct P t r (cat.map Prod.fst) = some e.2.denominator := by
  obtain ⟨_,_,⟨a,b⟩,hb,hrow⟩ :=
    (ConductorRayCrossRow.run_exact P t r e.1.exponent e.1.image e.1.rays e.2).mp he
  rw [hrow]
  exact products_catalog P t r _ _ a b hb

/-- The selected denominator is already the literal product of projected
    ray units. Do not replay a projection or recompute any ray here. -/
def assembled {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (v B : Hilbert p P.degree (h+1)) : HilbertRows P h :=
  let o := hilbertOps P t
  toHilbertRows P (o.mul (powerOps o v r) B)

theorem assembled_agrees {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (v B : Hilbert p P.degree (h+1)) (rs : List (RayInput p P.degree (h+1)))
    (hB : rayProduct P t r rs = some B) :
    assemble P t r v rs = some (assembled P t r v B) := by
  rw [assemble,hB,Option.map_some,assembled]

theorem assembled_read {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (v B : Hilbert p P.degree (h+1)) :
    hilbertValue P (hilbertPoly P H t) (assembled P t r v B) =
      (hilbertModel P H t).read v^r * (hilbertModel P H t).read B := by
  rw [assembled,← hilbertModel_rows P H t,(hilbertModel P H t).mul_spec,powerOps_read]

structure Output {p h : Nat} (P : Packet p) where
  rows : List (ConductorRayCrossKernel.Entry p P.degree (h+1))
  v : Hilbert p P.degree (h+1)
  quotient : HilbertRows P h
  scalar : Word P
  generator : Word P

/-- Explicitly a nonempty-catalog-entry continuation. Equality of
    retained denominators is checked, not assumed, across all cases.
    Their actual joint geometric origin is still an upstream condition. -/
def finishComputed {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool)
    (es : List (ConductorRayCrossKernel.Entry p P.degree (h+1)))
    (v : Hilbert p P.degree (h+1)) : Option (Output (h := h) P) :=
  es.head?.bind fun e =>
    let B := e.2.denominator
    if es.all (fun e => (hilbertOps P t).eq e.2.denominator B) then
      let a := assembled P t r v B
      (scalarAt P a).bind fun w => (finish r P inverse w).map fun x => ⟨es,v,a,w,x⟩
    else none

theorem finishComputed_exact {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (es : List (ConductorRayCrossKernel.Entry p P.degree (h+1)))
    (v : Hilbert p P.degree (h+1)) (out : Output (h := h) P) :
    finishComputed P t r inverse es v = some out ↔
      ∃ e w x, es.head? = some e ∧
        es.all (fun f => (hilbertOps P t).eq f.2.denominator e.2.denominator) = true ∧
        scalarAt P (assembled P t r v e.2.denominator) = some w ∧
        finish r P inverse w = some x ∧
        out = ⟨es,v,assembled P t r v e.2.denominator,w,x⟩ := by
  change (es.head?.bind fun e =>
    if es.all (fun f => (hilbertOps P t).eq f.2.denominator e.2.denominator) then
      (scalarAt P (assembled P t r v e.2.denominator)).bind fun w =>
        (finish r P inverse w).map fun x => ⟨es,v,assembled P t r v e.2.denominator,w,x⟩
    else none) = some out ↔ _
  constructor
  · intro h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i ht
      obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,ho⟩ := Option.map_eq_some_iff.mp h
      exact ⟨e,w,x,he,ht,hw,hx,ho.symm⟩
    · contradiction
  · rintro ⟨e,w,x,he,ht,hw,hx,rfl⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨e,he,?_⟩
    rw [ite_eq_left ht,hw,Option.bind_some,hx,Option.map_some]

/-- Nothing on an unselected route is tried, and the original P is not
    replaced by a packet with a new primitive mark. -/
def atSite {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (s : SharedSite)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) :
    Option (Output (h := h) P) :=
  if P.branch = .higher ∧ chooseRoute s.a p s.u r = some .horizontal then
    (ConductorRayCrossKernel.run P t r cs).bind fun q => finishComputed P t r inverse q.1 q.2
  else none

theorem atSite_exact {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (s : SharedSite)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (out : Output (h := h) P) :
    atSite P t r inverse s cs = some out ↔ P.branch = .higher ∧
      chooseRoute s.a p s.u r = some .horizontal ∧
      ∃ es v, ConductorRayCrossKernel.run P t r cs = some (es,v) ∧
        finishComputed P t r inverse es v = some out := by
  unfold atSite
  split
  · rename_i ht
    simp [ht.1,ht.2,Option.bind_eq_some_iff,Prod.exists]
  · aesop

def run {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (bound r : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) :
    Option (SharedSite × Output (h := h) P) := do
  let s ← sharedSite p bound
  if s.a = a ∧ s.u = u then
    (atSite P t r inverse s cs).map fun out => (s,out)
  else none

theorem run_exact {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (bound r : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1)))
    (s : SharedSite) (out : Output (h := h) P) :
    run P t bound r inverse a u cs = some (s,out) ↔
      sharedSite p bound = some s ∧ s.a = a ∧ s.u = u ∧
        atSite P t r inverse s cs = some out := by
  unfold run
  simp only [bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    split at h
    · rename_i ht
      obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨hq,ht.1,ht.2,hy⟩
    · contradiction
  · rintro ⟨hs,ha,hu,ho⟩
    refine ⟨s,hs,?_⟩
    rw [ite_eq_left ⟨ha,hu⟩,ho,Option.map_some]

theorem accepted_scalar_unit {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (inverse : Bool) (v B : Hilbert p P.degree (h+1))
    (w x : Word P) (hw : scalarAt P (assembled P t r v B) = some w)
    (hx : finish r P inverse w = some x) :
    IsUnit ((hilbertModel P H t).read v) ∧ IsUnit ((hilbertModel P H t).read B) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  have hh := (witnessFlag_iff P H inverse w).mp ((finish_exact P H inverse w x).mp hx).1
  obtain ⟨hk0,hk⟩ := signDegree_bounds P H inverse
  have hNZ : P.value w ≠ 0 := by
    intro hz
    rw [hz] at hh
    by_cases hn : (p^P.degree-1)/r = 0
    · rw [hn,pow_zero] at hh
      have hd := H.primitive.dvd_of_pow_eq_one _ hh.symm
      exact (not_le_of_gt hk) (Nat.le_of_dvd hk0 hd)
    · rw [zero_pow hn] at hh
      exact (pow_ne_zero _ (H.primitive.ne_zero H.rPrime.ne_zero)) hh.symm
  let Q := hilbertPoly P H t
  have hm : Q.Monic := tailPoly_monic (cycloModel P H) (hilbertTail P t)
  have hd : Q.natDegree = h+1 := tailPoly_degree (cycloModel P H) (hilbertTail P t)
  have he := (scalarAt_iff_quotient P H Q hm hd _ w).mp hw
  change hilbertValue P (hilbertPoly P H t) (assembled P t r v B) = _ at he
  rw [assembled_read P H t v B] at he
  have hu : IsUnit (((hilbertModel P H t).read v)^r * (hilbertModel P H t).read B) := by
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hNZ).map (AdjoinRoot.of Q)
  exact ⟨(isUnit_pow_iff H.rPrime.ne_zero).mp (isUnit_of_mul_isUnit_left hu),
    isUnit_of_mul_isUnit_right hu⟩

theorem atSite_retained_sound {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (inverse : Bool) (s : SharedSite)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (out : Output (h := h) P)
    (ht : atSite P t r inverse s cs = some out) :
    ConductorRayCrossKernel.run P t r cs = some (out.rows,out.v) ∧
    IsUnit ((hilbertModel P H t).read out.v) ∧
    (P.value out.generator)^(r^(P.height-1))=P.value P.mark ∧
    orderOf (P.value out.generator)=r^P.height ∧
    ∃ e cat, out.rows.head? = some e ∧
      List.Forall₂ (fun s q =>
        ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data = some q)
        e.1.rays cat ∧
      rayProduct P t r (cat.map Prod.fst) = some e.2.denominator ∧
      assemble P t r out.v (cat.map Prod.fst) = some out.quotient ∧
      finishPresentation s.a s.u r P inverse none (some ⟨t,out.v,cat.map Prod.fst⟩) =
        some (.horizontal,out.generator) := by
  obtain ⟨hP,hS,es,v,hv,hfinish⟩ := (atSite_exact P t r inverse s cs out).mp ht
  obtain ⟨e,w,x,he,_,hw,hx,rfl⟩ := (finishComputed_exact P t r inverse es v out).mp hfinish
  have hmem : e ∈ es := List.mem_of_head? he
  obtain ⟨hg,_⟩ := (ConductorRayCrossKernel.run_exact P t r cs es v).mp hv
  obtain ⟨_,hrows⟩ := ConductorRayCrossKernel.gather_sound P t r cs es hg
  obtain ⟨cat,hcat,hB⟩ := emitted_catalog P t r e (hrows e hmem)
  have hA := assembled_agrees P t r v e.2.denominator _ hB
  have hF : finishQuotient r P inverse (assembled P t r v e.2.denominator) = some x := by
    rw [finishQuotient,hw,Option.bind_some,hx]
  refine ⟨hv,(accepted_scalar_unit P H t inverse v e.2.denominator w x hw hx).1,
    (finish_sound P H inverse w x hx).1,(finish_sound P H inverse w x hx).2,
    e,cat,he,hcat,hB,hA,?_⟩
  apply (finishPresentation_exact s.a s.u r P inverse _ _ _ _).mpr
  exact ⟨hP,hS,⟨t,v,cat.map Prod.fst⟩,assembled P t r v e.2.denominator,rfl,by simpa using hA,hF⟩

end PrimeFieldFactorization.ConductorRayRetainedFinish
