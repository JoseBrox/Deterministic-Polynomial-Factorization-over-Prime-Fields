module

public import FactorizationAlgebra.RetainedMarkedPostFirstStep

/-! Keep the actual early branch and both labels when its original modulus is split over the prime field. -/
@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]

def postFirstMarkedEarlyPayload {V L : Type} :
    PostFirstMarkedReply K V L → Option (K[X] × K[X] × K[X])
  | .rank _ _ a g c _ => some (a,g,c)
  | .homogenizer _ a g c _ => some (a,g,c)
  | .next _ _ _ => none

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]

def readMarkedPostFirstEarly {V L : Type} (R : PrimeFieldScalarReader (K := K) p)
    (out : Option (PostFirstMarkedReply K V L)) : Option ((ZMod p)[X] × (ZMod p)[X]) :=
  (out.bind postFirstMarkedEarlyPayload).map fun w =>
    (readPrimeFieldPolynomial p R w.2.1, readPrimeFieldPolynomial p R w.2.2)

variable [DecidableEq K]

theorem readMarkedEarlyPayload_exact {V L : Type} (R : PrimeFieldScalarReader (K := K) p)
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) {a g c : K[X]}
    (H : MarkedOriginalSplit (h.map (algebraMap (ZMod p) K)) a g c)
    (out : Option (PostFirstMarkedReply K V L))
    (hread : out.bind postFirstMarkedEarlyPayload = some (a,g,c)) :
    ∃ g₀ : (ZMod p)[X], ProperSplit h g₀ (h /ₘ g₀) ∧
      readMarkedPostFirstEarly p R out = some (g₀,h /ₘ g₀) ∧
      (∀ x : ZMod p, h.eval x = 0 →
        (g₀.eval x = 0 ↔ a.eval (algebraMap (ZMod p) K x) = 0)) := by
  obtain ⟨g₀,hproper,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g c H.2.2.1
  refine ⟨g₀,hproper,?_,?_⟩
  · rw [readMarkedPostFirstEarly,hread,Option.map_some,← hg,← hc]
    simp
  · intro x hx
    have Hx : (h.map (algebraMap (ZMod p) K)).eval (algebraMap (ZMod p) K x) = 0 := by
      rw [eval_map,eval₂_at_apply,hx,map_zero]
    have G := H.2.2.2.1 _ Hx
    rw [← hg, eval_map, eval₂_at_apply, map_eq_zero] at G
    exact G

theorem markedEarlyPayload_labels {a g c : K[X]} (h : (ZMod p)[X])
    (hm : h.Monic) (hs : h.Splits)
    (H : MarkedOriginalSplit (h.map (algebraMap (ZMod p) K)) a g c) :
    ∃ g₀ : (ZMod p)[X], ProperSplit h g₀ (h /ₘ g₀) ∧
      g₀.map (algebraMap (ZMod p) K) = g ∧ (h /ₘ g₀).map (algebraMap (ZMod p) K) = c ∧
      (∀ x : ZMod p, h.eval x = 0 →
        (g₀.eval x = 0 ↔ a.eval (algebraMap (ZMod p) K x) = 0) ∧
        ((h /ₘ g₀).eval x = 0 ↔ a.eval (algebraMap (ZMod p) K x) ≠ 0)) ∧
      (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (algebraMap (ZMod p) K x) = 0) ∧
      (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (algebraMap (ZMod p) K x) ≠ 0) := by
  let φ := algebraMap (ZMod p) K
  obtain ⟨_,_,hproper,hleft,hright,hzero,hnonzero⟩ := H
  obtain ⟨g₀,hp,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g c hproper
  have eval' (f : (ZMod p)[X]) (x : ZMod p) : (f.map φ).eval (φ x) = φ (f.eval x) := by
    rw [eval_map,eval₂_at_apply]
  refine ⟨g₀,hp,hg,hc,?_,?_,?_⟩
  · intro x hx
    have HX : (h.map φ).eval (φ x) = 0 := by rw [eval',hx,map_zero]
    have Hl := hleft _ HX
    have Hr := hright _ HX
    rw [← hg,eval',map_eq_zero] at Hl
    rw [← hc,eval',map_eq_zero] at Hr
    exact ⟨Hl,Hr⟩
  · obtain ⟨x,hx,hw⟩ := hzero
    obtain ⟨y,rfl⟩ := hs.mem_range_of_isRoot hm.ne_zero hx
    rw [eval',map_eq_zero] at hx
    exact ⟨y,hx,hw⟩
  · obtain ⟨x,hx,hw⟩ := hnonzero
    obtain ⟨y,rfl⟩ := hs.mem_range_of_isRoot hm.ne_zero hx
    rw [eval',map_eq_zero] at hx
    exact ⟨y,hx,hw⟩

section Routed

open FactorizationAlgebra.CyclicCoverMarks
variable {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)
variable (U : F.roots.toFinset → SplitCoverDivisor F (n+1))
variable (fr : PostFirstMarkedFrames D hs tp hp U)

theorem runMarkedPostFirstStep_earlyPayload_exact
    (hn : F ≠ 1) (hsp : F.Splits)
    (i : F.roots.toFinset) {a g c : K[X]}
    (hread : (runMarkedPostFirstStep D hs hq tp hp U fr i).bind postFirstMarkedEarlyPayload =
      some (a,g,c)) : MarkedOriginalSplit F a g c := by
  have E := runMarkedBoundedNormalize_exact fr.width F D.monic hn hsp hs
    fr.finite (fun r j => C (n2KernelCols D.zeta r j)) fr.leading
    (fun s => C (normLeadingTarget s))
  change MarkedBoundedExact fr.width F _ _ _ _ (runPostFirstMarkedNormalize D hs tp hp U fr) at E
  cases h : runPostFirstMarkedNormalize D hs tp hp U fr with
  | rank r j a' g' c' t =>
      rw [h] at E
      rw [runMarkedPostFirstStep,h] at hread
      change some (a',g',c') = some (a,g,c) at hread
      cases Option.some.inj hread
      exact E.2
  | homogenizer j a' g' c' t =>
      rw [h] at E
      rw [runMarkedPostFirstStep,h] at hread
      change some (a',g',c') = some (a,g,c) at hread
      cases Option.some.inj hread
      exact E.2
  | empty t => simp [runMarkedPostFirstStep,h] at hread
  | selected j v t =>
      rw [runMarkedPostFirstStep,h] at hread
      let ty := postFirstMarkedReadbackAt D hs tp hp U fr v i
      let step := consumePostFirstReceivedStep D hs hq tp (fr.row i) i ty.1
      change (step.map (fun p => .next j p.1 p.2)).bind postFirstMarkedEarlyPayload = _ at hread
      cases h' : step <;> simp [h',postFirstMarkedEarlyPayload] at hread

/-- Same actual early output, not a second factor computation. Both native
labels require splitting over the original prime field. -/
theorem readMarkedPostFirstEarly_routed_exact
    (hn : F ≠ 1) (hsp : F.Splits) (i : F.roots.toFinset)
    (R : PrimeFieldScalarReader (K := K) p) (h : (ZMod p)[X]) (hm : h.Monic) (hsplit : h.Splits)
    (hF : h.map (algebraMap (ZMod p) K) = F) {a g c : K[X]}
    (hread : (runMarkedPostFirstStep D hs hq tp hp U fr i).bind postFirstMarkedEarlyPayload =
      some (a,g,c)) :
    ∃ b : (ZMod p)[X], ProperSplit h b (h /ₘ b) ∧
      readMarkedPostFirstEarly p R (runMarkedPostFirstStep D hs hq tp hp U fr i) = some (b,h /ₘ b) ∧
      (∀ x : ZMod p, h.eval x = 0 →
        (b.eval x = 0 ↔ a.eval (algebraMap (ZMod p) K x) = 0) ∧
        ((h /ₘ b).eval x = 0 ↔ a.eval (algebraMap (ZMod p) K x) ≠ 0)) ∧
      (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (algebraMap (ZMod p) K x) = 0) ∧
      (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (algebraMap (ZMod p) K x) ≠ 0) := by
  have H := runMarkedPostFirstStep_earlyPayload_exact D hs hq tp hp U fr hn hsp i hread
  rw [← hF] at H
  obtain ⟨b,hP,hg,hc,hlabels,h0,h1⟩ := markedEarlyPayload_labels p h hm hsplit H
  refine ⟨b,hP,?_,hlabels,h0,h1⟩
  rw [readMarkedPostFirstEarly,hread,Option.map_some,← hg,← hc]
  simp

end Routed

end
end PrimeFieldFactorization.RiemannRoch
