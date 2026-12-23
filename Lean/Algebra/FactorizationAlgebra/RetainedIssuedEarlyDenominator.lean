module

public import FactorizationAlgebra.RetainedIssuedOuterNative
public import FactorizationAlgebra.RetainedEarlyDenominator

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator
open PrimeFieldFactorization.RiemannRoch.RetainedEarlyDenominator

namespace PrimeFieldFactorization.RiemannRoch.IssuedEarlyDenominator

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "q" => (n+1)
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "J" => Fin q
variable (D : SplitKummerInfinityData F (n+1) d) (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map φ)

abbrev IssuedReply (F : K[X]) (p r : ℕ) [Fact (Irreducible (coverKummerPolynomial F r))] :=
  PreparedOuterFiniteRows F r × (CoverFunctionField F r)ˣ ×
    Option (ℕ × AffineSupportFractionPacket K r × Option (NativeReply K p r))

/-- The issued outer search and winning-vector search still occur just once.
The actual returned level supplies the original quotient masks; only the
mixed reply gains its literal stopping denominator and strip count. -/
def run (hmap : HF = F) (basis : PreparedOuterBases D) (m : ℕ) (A : V)
    (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    Option (IssuedReply F p q) :=
  (runPreparedMergedOuterS2 D hq hF basis m A b f last).map fun (out,g,res) =>
    (out,g,res.map fun (s,a) => (s,a,consumeQuotient h (Fintype.card K) D.zeta
      (hmap.symm ▸ hmF) port R (issuedOuterS2Levels out m last s) a))

/-- The three original levels of optional failure remain distinct. -/
def erase (reply : IssuedReply F p q) :
    PreparedOuterFiniteRows F q × Lˣ × Option
      (ℕ × AffineSupportFractionPacket K q × Option (PreparedPrimeFieldReply K p q)) :=
  let (out,g,res) := reply
  (out,g,res.map fun (s,a,r) => (s,a,r.map eraseNative))

omit [CharP K p] in
theorem run_selected_iff (hmap : HF = F) (basis : PreparedOuterBases D) (m : ℕ) (A : V)
    (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    {r : Option (NativeReply K p q)} :
    run D hq hF p h hmap basis m A b f last hmF port R = some (out,g,some (s,a,r)) ↔
      runPreparedMergedOuterS2 D hq hF basis m A b f last = some (out,g,some (s,a)) ∧
        consumeQuotient h (Fintype.card K) D.zeta (hmap.symm ▸ hmF) port R
          (issuedOuterS2Levels out m last s) a = r := by
  constructor
  · intro he
    obtain ⟨⟨o,u,res⟩, hOld, hp⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨ho,hrest⟩ := Prod.mk.inj hp
    obtain ⟨hu,hm⟩ := Prod.mk.inj hrest
    subst o u
    obtain ⟨⟨j,a'⟩, hs, hd⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨hj,hrem⟩ := Prod.mk.inj hd
    obtain ⟨ha,he⟩ := Prod.mk.inj hrem
    subst j a'
    exact ⟨hs ▸ hOld,he⟩
  · rintro ⟨he,hr⟩
    simp only [run, he, Option.map_some, hr]

theorem run_erase (hmap : HF = F) (basis : PreparedOuterBases D) (m : ℕ) (A : V)
    (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    (run D hq hF p h hmap basis m A b f last hmF port R).map (erase (p := p)) =
      runPreparedMergedOuterQuotientNative D hq hF p h basis m A b f last hmF port R := by
  subst F
  unfold run runPreparedMergedOuterQuotientNative
  cases runPreparedMergedOuterS2 D hq hF basis m A b f last with
  | none => rfl
  | some out =>
    obtain ⟨o,g,res⟩ := out
    cases res with
    | none => rfl
    | some res =>
      obtain ⟨s,a⟩ := res
      simp only [Option.map_some, erase, consume_quotient_erase]

/-- Pull either old tag into the enriched run at the very same old
outer and selected records, without a separate evaluation of either. -/
theorem run_lift (hmap : HF = F) (basis : PreparedOuterBases D) (m : ℕ) (A : V)
    (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) (hmF : F.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    {r : PreparedPrimeFieldReply K p q}
    (he : runPreparedMergedOuterQuotientNative D hq hF p h basis m A b f last hmF port R =
      some (out,g,some (s,a,some r))) :
    ∃ r', run D hq hF p h hmap basis m A b f last hmF port R =
      some (out,g,some (s,a,some r')) ∧ eraseNative r' = r := by
  rw [← run_erase D hq hF p h hmap basis m A b f last hmF port R] at he
  obtain ⟨⟨o,u,rr⟩, hr, hp⟩ := Option.map_eq_some_iff.mp he
  change (o,u,(rr.map fun (i,c,v) => (i,c,v.map eraseNative))) =
    (out,g,some (s,a,some r)) at hp
  obtain ⟨ho, hrest⟩ := Prod.mk.inj hp
  obtain ⟨hu, hm⟩ := Prod.mk.inj hrest
  subst o u
  obtain ⟨⟨j,c,z⟩, hj, hz⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨hs,hrem⟩ := Prod.mk.inj hz
  obtain ⟨ha,hmapReply⟩ := Prod.mk.inj hrem
  subst j c
  obtain ⟨r', hzr, herr⟩ := Option.map_eq_some_iff.mp hmapReply
  exact ⟨r', by rwa [hj, hzr] at hr, herr⟩

/-- On the reached issued early case the labels refer to the original
chart, and the strip history starts at this very winning packet. -/
theorem run_mixed_labels (hmap : HF = F) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (basis : PreparedOuterBases D) (m : ℕ) (A : V) (b : PreparedMergeBasis A) (f : Fin v → K)
    (last : J → ℤ) (hmF : F.Monic) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    {k : ℕ} {B : K[X][X]} {g₀ c₀ : (ZMod p)[X]}
    (he : run D hq hF p h hmap basis m A b f last hmF port R =
      some (out,g,some (s,a,some (.inl (k,B,g₀,c₀))))) :
    runPreparedMergedOuterS2 D hq hF basis m A b f last = some (out,g,some (s,a)) ∧
      Hit F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den k B (g₀.map φ) (c₀.map φ) ∧
      c₀ = h /ₘ g₀ ∧ ProperSplit h g₀ c₀ ∧
      ∀ x, h.IsRoot x →
        (g₀.IsRoot x ↔ (B.coeff 0).eval (φ x) = 0) ∧
        (c₀.IsRoot x ↔ (B.coeff 0).eval (φ x) ≠ 0) := by
  obtain ⟨hOld,hr⟩ := (run_selected_iff D hq hF p h hmap basis m A b f last hmF port R).mp he
  refine ⟨hOld,?_⟩
  subst F
  exact consume_native_labels h hm hs hsep hr

section Terminal
variable [Fact (Nat.Prime (n+1))]
local notation "m" => ((q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "last" => Vector.get (RetainedTerminalSheetPacket.sheets (buildRetainedTerminalSheetPacket q F.natDegree))

/-- The canonical terminal call still finishes on the genuine selected
packet. The early alternative now states its exact original-mark labels;
the regular one keeps the same original scalar, index, gcd and quotient. -/
theorem run_terminal (hmap : HF = F) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (basis : PreparedOuterBases D) (A : V) (b : PreparedMergeBasis A) (f : Fin v → K)
    (hf : denseCertificatePolynomial f = F) (hmF : F.Monic) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p)
    {out : PreparedOuterFiniteRows F q} {g : Lˣ} {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runPreparedMergedOuterS2 D hq (show Squarefree F from hmap ▸ (hsep.map (f := φ)).squarefree)
      basis m A b f last = some (out,g,some (s,a)))
    (hDegree : splitCoverDivisorDegree (out.rows.Div m) = 0) :
    let hsF : Squarefree F := hmap ▸ (hsep.map (f := φ)).squarefree
    let issued := run D hq hsF p h hmap basis m A b f last hmF port R
    let scalar := consumeFactorFreeQuotientScalar (Fintype.card K) D.zeta hmF port
      (issuedOuterS2Levels out m last s) a
    (∃ (k : ℕ) (B : K[X][X]) (gn c : (ZMod p)[X]),
      issued = some (out,g,some (s,a,some (.inl (k,B,gn,c)))) ∧
      scalar = some (.inl (gn.map φ,c.map φ)) ∧
      Hit F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den k B (gn.map φ) (c.map φ) ∧
      c = h /ₘ gn ∧ ProperSplit h gn c ∧
      ∀ x, h.IsRoot x →
        (gn.IsRoot x ↔ (B.coeff 0).eval (φ x) = 0) ∧
        (c.IsRoot x ↔ (B.coeff 0).eval (φ x) ≠ 0)) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra F) (j : Fin q) (gn : (ZMod p)[X]),
      issued = some (out,g,some (s,a,some (.inr (γ,j,gn,h /ₘ gn)))) ∧
      scalar = some (.inr (γ,M)) ∧ selectPreparedMaskGcd F hmF M = some (j,gn.map φ) ∧
      (h /ₘ gn).map φ = F /ₘ (gn.map φ) ∧ ProperSplit h gn (h /ₘ gn)) := by
  dsimp only
  let hsF : Squarefree F := hmap ▸ (hsep.map (f := φ)).squarefree
  obtain ⟨hOuter,hS2⟩ := runPreparedMergedOuterS2_unpack D hq hsF basis m A b f last hout
  have hd : splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) last) = 0 := by
    rw [retainedTerminalPacket_divisor _ Fact.out]
    exact terminalInfinityDivisor_degree_zero _
  have seen := (issuedOuterS2_run_exact D hq hsF basis m A b hOuter f hf last hd).2 s a hS2
  rcases runPreparedMergedOuterQuotientNative_terminal D hq p h hmap hm hmF hs hsep hne
      basis A b f port R hout hDegree seen with
      ⟨gn,c,hS,hN,_⟩ | ⟨γ,M,j,gn,hS,hJ,hC,hN,hP⟩
  · obtain ⟨r,hr,he⟩ := run_lift D hq hsF p h hmap basis m A b f last hmF port R hN
    cases r with
    | inr _ => contradiction
    | inl v =>
      obtain ⟨k,B,g',c'⟩ := v
      change Sum.inl (g',c') = Sum.inl (gn,c) at he
      cases he
      exact .inl ⟨k,B,_,_,hr,hS,
        (run_mixed_labels D hq hsF p h hmap hm hs hsep basis m A b f last hmF port R hr).2⟩
  · obtain ⟨r,hr,he⟩ := run_lift D hq hsF p h hmap basis m A b f last hmF port R hN
    cases r with
    | inl v => obtain ⟨_,_,_,_⟩ := v; contradiction
    | inr v =>
      change Sum.inr v = Sum.inr (γ,j,gn,h /ₘ gn) at he
      cases he
      exact .inr ⟨γ,M,j,gn,hr,hS,hJ,hC,hP⟩

end Terminal
end
end PrimeFieldFactorization.RiemannRoch.IssuedEarlyDenominator
