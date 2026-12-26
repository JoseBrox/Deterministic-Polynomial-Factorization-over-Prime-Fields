import FactorizationAlgebra.ConductorRayRetainedFinish
import FactorizationAlgebra.ConductorAnchoredProjector
import FactorizationAlgebra.RetainedPrimaryPacket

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

private theorem atSite_of_workingRun {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (t : Fin (h+1) → ZMod p) (bound : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (R : Receipt (h := h) P)
    (hh : run P t bound r inverse a u cs = some R) :
    ConductorRayRetainedFinish.atSite P t r inverse R.site cs = some R.horizontal :=
  ((ConductorRayRetainedFinish.run_exact P t bound r inverse a u cs R.site R.horizontal).mp
    ((run_exact P t bound r inverse a u cs R).mp hh)).2.2.2

/-- One packet constructor for a literal lift in the accepted field. -/
private noncomputable def primaryPacketOfAnchor {p r : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (x : Word P)
    (hl : (P.value x)^(r^(P.height-1)) = AdjoinRoot.root P.modulus) :
    RiemannRoch.PrimaryPacket.Packet p r where
  modulus := P.modulus
  monic := monicPoly_monic P.tail
  irreducible := H.irreducible
  factor := H.divides
  tame := by
    intro hz
    rcases (Nat.dvd_prime H.rPrime).mp ((ZMod.natCast_eq_zero_iff r p).mp hz) with hp | he
    · exact (Fact.out : Nat.Prime p).ne_one hp
    · exact H.distinct he
  deckWord := ExactMonic.poly P.degree (NativeFrobenius.read P.mark)
  omegaWord := ExactMonic.poly P.degree (NativeFrobenius.read x)
  deck_exact := H.root_word
  lift_exact := by
    change (P.value x) ^ (r ^ ((Nat.card (AdjoinRoot P.modulus) - 1).factorization r - 1))
      = P.value P.mark
    have hc : Nat.card (AdjoinRoot P.modulus) = p^P.degree := by
      rw [CyclotomicPrimary.card_quotient p _ (monicPoly_monic P.tail),monicPoly_degree]
    rw [hc, ← Nat.multiplicity_eq_factorization H.rPrime, ← H.height_exact]
    exact hl.trans H.root_word.symm

/-- Package the accepted generator in its original quotient. The proof uses
the stored lift in that quotient, not a second generator search. -/
noncomputable def primaryPacketOfRun {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (t : Fin (h+1) → ZMod p) (bound : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (R : Receipt (h := h) P)
    (hh : run P t bound r inverse a u cs = some R) : RiemannRoch.PrimaryPacket.Packet p r := by
  have ho := atSite_of_workingRun P t bound inverse a u cs R hh
  have hl := (ConductorRayRetainedFinish.atSite_retained_sound
    P H t inverse R.site cs R.horizontal ho).2.2.1
  exact primaryPacketOfAnchor P H R.horizontal.generator (hl.trans H.root_word)

/-- The window inherits the actual odd branch and the exact returned
generator. The original cover and selected root remain supplied inputs. -/
noncomputable def firstInputOfRun {p n h d : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic (n+1) P) (t : Fin (h+1) → ZMod p) (bound : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (R : Receipt (h := h) P)
    (hh : run P t bound (n+1) inverse a u cs = some R)
    (F : Polynomial (ZMod p)) (hm : F.Monic) (hs : F.Separable) (hsp : F.Splits)
    (hdeg : F.natDegree = (n+1)*d) (hd : 0 < d) (x : ZMod p) (hx : F.IsRoot x) :
    RiemannRoch.PrimaryFirstWindow.Input p n d
      (RiemannRoch.PrimaryPacket.Base (primaryPacketOfRun P H t bound inverse a u cs R hh)) := by
  letI : Fact (n+1).Prime := ⟨H.rPrime⟩
  have ho := atSite_of_workingRun P t bound inverse a u cs R hh
  have hb := ((ConductorRayRetainedFinish.atSite_exact P t (n+1) inverse R.site cs R.horizontal).mp ho).1
  rw [H.branch_exact] at hb
  have hn := ((dispatch_higher_iff _ _ _ H.positive H.height_pos).mp hb).1
  exact RiemannRoch.PrimaryPacket.firstInput (primaryPacketOfRun P H t bound inverse a u cs R hh)
    (H.rPrime.odd_of_ne_two hn) F hm hs hsp hdeg hd x hx

theorem firstInputOfRun_omega {p n h d : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic (n+1) P) (t : Fin (h+1) → ZMod p) (bound : Nat) (inverse : Bool) (a u : Nat)
    (cs : List (ConductorRayCrossKernel.Case p P.degree (h+1))) (R : Receipt (h := h) P)
    (hh : run P t bound (n+1) inverse a u cs = some R)
    (F : Polynomial (ZMod p)) (hm : F.Monic) (hs : F.Separable) (hsp : F.Splits)
    (hdeg : F.natDegree = (n+1)*d) (hd : 0 < d) (x : ZMod p) (hx : F.IsRoot x) :
    (firstInputOfRun P H t bound inverse a u cs R hh F hm hs hsp hdeg hd x hx).omega =
      P.value R.horizontal.generator := rfl

/-- A successful native maximal projector supplies the original quotient
word. No generator is searched for or chosen again. -/
noncomputable def primaryPacketOfProjectorRun {p r : Nat} [Fact p.Prime]
    (P : Packet p) (H : Authentic r P) (bound : Nat)
    (D : ConductorAnchoredProjector.Input P) (O : ConductorAnchoredProjector.Output P H D)
    (hr : ConductorAnchoredProjector.run H bound D = some O) :
    RiemannRoch.PrimaryPacket.Packet p r :=
  primaryPacketOfAnchor P H O.generator
    (ConductorAnchoredProjector.atSite_anchor H D O
      ((ConductorAnchoredProjector.run_exact H bound D O).mp hr).2).1

/-- The selected maximal route enters the same first window with the
returned generator; the original split cover remains caller supplied. -/
noncomputable def firstInputOfProjectorRun {p n d : Nat} [Fact p.Prime]
    (P : Packet p) (H : Authentic (n+1) P) (bound : Nat)
    (D : ConductorAnchoredProjector.Input P) (O : ConductorAnchoredProjector.Output P H D)
    (hr : ConductorAnchoredProjector.run H bound D = some O)
    (F : Polynomial (ZMod p)) (hm : F.Monic) (hs : F.Separable) (hsp : F.Splits)
    (hdeg : F.natDegree = (n+1)*d) (hd : 0 < d) (x : ZMod p) (hx : F.IsRoot x) :
    RiemannRoch.PrimaryFirstWindow.Input p n d
      (RiemannRoch.PrimaryPacket.Base (primaryPacketOfProjectorRun P H bound D O hr)) := by
  letI : Fact (n+1).Prime := ⟨H.rPrime⟩
  have ho := ((ConductorAnchoredProjector.run_exact H bound D O).mp hr).2
  have hb := ((ConductorAnchoredProjector.atSite_exact H D O).mp ho).1
  rw [H.branch_exact] at hb
  have hn := ((dispatch_higher_iff _ _ _ H.positive H.height_pos).mp hb).1
  exact RiemannRoch.PrimaryPacket.firstInput
    (primaryPacketOfProjectorRun P H bound D O hr) (H.rPrime.odd_of_ne_two hn)
    F hm hs hsp hdeg hd x hx

theorem firstInputOfProjectorRun_omega {p n d : Nat} [Fact p.Prime]
    (P : Packet p) (H : Authentic (n+1) P) (bound : Nat)
    (D : ConductorAnchoredProjector.Input P) (O : ConductorAnchoredProjector.Output P H D)
    (hr : ConductorAnchoredProjector.run H bound D = some O)
    (F : Polynomial (ZMod p)) (hm : F.Monic) (hs : F.Separable) (hsp : F.Splits)
    (hdeg : F.natDegree = (n+1)*d) (hd : 0 < d) (x : ZMod p) (hx : F.IsRoot x) :
    (firstInputOfProjectorRun P H bound D O hr F hm hs hsp hdeg hd x hx).omega =
      P.value O.generator := rfl

end PrimeFieldFactorization.ConductorRayWorkingFinish
