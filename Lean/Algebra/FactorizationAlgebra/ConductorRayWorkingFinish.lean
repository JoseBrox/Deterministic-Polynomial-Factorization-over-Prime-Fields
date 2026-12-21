import FactorizationAlgebra.ConductorRayRetainedFinish
import FactorizationAlgebra.ConductorAnchoredProjector

namespace PrimeFieldFactorization.ConductorRayWorkingFinish

open CyclotomicReferenceInput ConductorHilbertCaller ConductorPrimaryFinish
open ConductorAnchoredProjector

/-- Only the accepted retained word is packaged in the existing dense
    working-field dictionary for this authentic original modulus. -/
structure Receipt {p h : Nat} (P : Packet p) where
  site : SharedSite
  horizontal : ConductorRayRetainedFinish.Output (h := h) P

def generator {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (R : Receipt (h := h) P) : K P H :=
  ⟨R.horizontal.generator⟩

def run {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (bound r : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) :
    Option (Receipt (h := h) P) :=
  (ConductorRayRetainedFinish.run P t bound r inverse a u cs).map fun q => ⟨q.1,q.2⟩

theorem run_exact {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (bound r : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (R : Receipt (h := h) P) :
    run P t bound r inverse a u cs = some R ↔
      ConductorRayRetainedFinish.run P t bound r inverse a u cs =
        some (R.site,R.horizontal) := by
  unfold run
  constructor
  · intro h
    obtain ⟨⟨s,o⟩,ho,e⟩ := Option.map_eq_some_iff.mp h
    subst R
    exact ho
  · intro h
    cases R
    rw [h,Option.map_some]

theorem generator_originalRead {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (R : Receipt (h := h) P) :
    originalRead P H (generator P H R) = P.value R.horizontal.generator :=
  originalRead_word P H (generator P H R)

/-- An actual accepted horizontal return gives the very same anchor
    and full primary order as a reusable executable field element. -/
theorem run_working_anchor {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (t : Fin (h+1) → ZMod p) (bound : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1)))
    (R : Receipt (h := h) P) (hh : run P t bound r inverse a u cs = some R) :
    sharedSite p bound = some R.site ∧ R.site.a = a ∧ R.site.u = u ∧
    chooseRoute R.site.a p R.site.u r = some .horizontal ∧
    (generator P H R)^(r^(P.height-1)) = mark P H ∧
    orderOf (generator P H R) = r^P.height := by
  obtain ⟨hs,ha,hu,ho⟩ :=
    (ConductorRayRetainedFinish.run_exact P t bound r inverse a u cs R.site R.horizontal).mp
      ((run_exact P t bound r inverse a u cs R).mp hh)
  obtain ⟨_,hr,_⟩ := (ConductorRayRetainedFinish.atSite_exact P t r inverse R.site cs R.horizontal).mp ho
  obtain ⟨_,_,hAnchor,hOrder,_⟩ :=
    ConductorRayRetainedFinish.atSite_retained_sound P H t inverse R.site cs R.horizontal ho
  refine ⟨hs,ha,hu,hr,?_,?_⟩
  · apply (originalRead P H).injective
    rw [map_pow,generator_originalRead,originalRead_word]
    exact hAnchor
  · rw [← orderOf_injective (originalRead P H).toMonoidHom (originalRead P H).injective]
    change orderOf (originalRead P H (generator P H R)) = _
    rw [generator_originalRead]
    exact hOrder

end PrimeFieldFactorization.ConductorRayWorkingFinish
