module

public import FactorizationAlgebra.RetainedIssuedQuotientConsume

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]
variable (F : K[X]) (q : ℕ)

inductive Reply (K : Type*) [Field K]
  | regular (N D : K[X][X])
  | mixed (strips : ℕ) (D : K[X][X]) (g c : K[X])

def Reply.erase : Reply K → BranchRegularOrSplitOutput K
  | .regular N D => .regular N D
  | .mixed _ _ g c => .split g c

def Reply.afterStrip : Reply K → Reply K
  | .regular N D => .regular N D
  | .mixed k D g c => .mixed (k+1) D g c

/-- Run the original guards once, retaining the reached denominator only
on the early split tag. No gcd is evaluated to recover it after the run. -/
def run : ℕ → K[X][X] → K[X][X] → Option (Reply K)
  | 0, N, D =>
    let g := branchDenomGcd F D
    if g = 1 then some (.regular N D)
    else if g = F then none
    else some (.mixed 0 D g (F /ₘ g))
  | fuel + 1, N, D =>
    let g := branchDenomGcd F D
    if g = 1 then some (.regular N D)
    else if g = F then
      if N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0 then
        (run fuel (stripBranchY F q N) (stripBranchY F q D)).map Reply.afterStrip
      else none
    else some (.mixed 0 D g (F /ₘ g))

omit [DecidableEq K] in
@[simp]
theorem Reply.erase_afterStrip (r : Reply K) :
    r.afterStrip.erase = r.erase := by cases r <;> rfl

theorem run_erase (fuel : ℕ) (N D : K[X][X]) :
    (run F q fuel N D).map Reply.erase = branchRegularOrSplit F q fuel N D := by
  induction fuel generalizing N D with
  | zero =>
    by_cases h₁ : branchDenomGcd F D = 1
    · simp [run, branchRegularOrSplit, h₁, Reply.erase]
    · by_cases hF : branchDenomGcd F D = F <;>
        simp [run, branchRegularOrSplit, h₁, hF, Reply.erase]
  | succ fuel ih =>
    by_cases h₁ : branchDenomGcd F D = 1
    · simp [run, branchRegularOrSplit, h₁, Reply.erase]
    · by_cases hF : branchDenomGcd F D = F
      · by_cases hg : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
        · rw [run, branchRegularOrSplit, ite_eq_right h₁, ite_eq_left hF, ite_eq_left hg,
            ite_eq_right h₁, ite_eq_left hF, ite_eq_left hg, Option.map_map]
          have he : Reply.erase ∘ Reply.afterStrip = (Reply.erase : Reply K → _) :=
            funext Reply.erase_afterStrip
          rw [he]
          exact ih _ _
        · rw [run, branchRegularOrSplit, ite_eq_right h₁, ite_eq_left hF, ite_eq_right hg,
            ite_eq_right h₁, ite_eq_left hF, ite_eq_right hg]
          rfl
      · simp [run, branchRegularOrSplit, h₁, hF, Reply.erase]

/-- Every intervening step used all three original guards. The reached
denominator is not an unrelated word with the same specialization. -/
structure Hit (fuel : ℕ) (N D : K[X][X]) (k : ℕ) (D' : K[X][X]) (g c : K[X]) : Prop where
  within : k ≤ fuel
  reached : D' = (stripBranchY F q)^[k] D
  prior : ∀ i < k, let A := (stripBranchY F q)^[i] N
    let B := (stripBranchY F q)^[i] D
    branchDenomGcd F B ≠ 1 ∧ branchDenomGcd F B = F ∧
      A.coeff 0 %ₘ F = 0 ∧ B.coeff 0 %ₘ F = 0
  notUnit : branchDenomGcd F D' ≠ 1
  notFull : branchDenomGcd F D' ≠ F
  gcd_eq : g = branchDenomGcd F D'
  complement : c = F /ₘ g

theorem run_mixed_exact {fuel : ℕ} {N D : K[X][X]} {k : ℕ} {D' : K[X][X]}
    {g c : K[X]} (hr : run F q fuel N D = some (.mixed k D' g c)) :
    Hit F q fuel N D k D' g c := by
  have immediate (N D : K[X][X]) (fuel k : ℕ) (D' : K[X][X]) (g c : K[X])
      (hh : Reply.mixed 0 D (branchDenomGcd F D)
        (F /ₘ branchDenomGcd F D) = .mixed k D' g c)
      (h₁ : branchDenomGcd F D ≠ 1) (hF : branchDenomGcd F D ≠ F) :
      Hit F q fuel N D k D' g c := by
    cases hh
    exact ⟨Nat.zero_le _, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim, h₁, hF, rfl, rfl⟩
  induction fuel generalizing N D k D' g c with
  | zero =>
    by_cases h₁ : branchDenomGcd F D = 1
    · simp [run, h₁] at hr
    · by_cases hF : branchDenomGcd F D = F
      · simp [run, hF] at hr
      · exact immediate _ _ 0 _ _ _ _ (Option.some.inj (by simpa only [run, ite_eq_right h₁, ite_eq_right hF] using hr)) h₁ hF
  | succ fuel ih =>
    by_cases h₁ : branchDenomGcd F D = 1
    · simp [run, h₁] at hr
    · by_cases hF : branchDenomGcd F D = F
      · by_cases hg : N.coeff 0 %ₘ F = 0 ∧ D.coeff 0 %ₘ F = 0
        · rw [run, ite_eq_right h₁, ite_eq_left hF, ite_eq_left hg] at hr
          obtain ⟨a, ha, hp⟩ := Option.map_eq_some_iff.mp hr
          cases a with
          | regular A B => contradiction
          | mixed j B g₀ c₀ =>
            change Reply.mixed (j+1) B g₀ c₀ = .mixed k D' g c at hp
            cases hp
            obtain ⟨hj, hB, hprior, hn1, hnF, heG, heC⟩ := ih ha
            refine ⟨Nat.succ_le_succ hj, ?_, ?_, hn1, hnF, heG, heC⟩
            · simpa only [Function.iterate_succ_apply] using hB
            · intro i hi
              cases i with
              | zero => exact ⟨h₁,hF,hg.1,hg.2⟩
              | succ i =>
                simpa only [Function.iterate_succ_apply] using hprior i (Nat.lt_of_succ_lt_succ hi)
        · simp [run, hF, hg] at hr
      · exact immediate _ _ _ _ _ _ _ (Option.some.inj (by simpa only [run, ite_eq_right h₁, ite_eq_right hF] using hr)) h₁ hF

theorem Hit.first_mixed {fuel fuel' : ℕ} {N D : K[X][X]} {k k' : ℕ}
    {B B' : K[X][X]} {g c g' c' : K[X]} (a : Hit F q fuel N D k B g c)
    (b : Hit F q fuel' N D k' B' g' c') :
    k = k' ∧ B = B' ∧ g = g' ∧ c = c' := by
  have hk : k = k' := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => b.notFull (b.reached ▸ (a.prior k' h).2.1))
    · exact le_of_not_gt (fun h => a.notFull (a.reached ▸ (b.prior k h).2.1))
  have hB := a.reached.trans (hk.symm ▸ b.reached).symm
  have hg := a.gcd_eq.trans (hB.symm ▸ b.gcd_eq).symm
  exact ⟨hk, hB, hg, a.complement.trans (hg.symm ▸ b.complement).symm⟩

end
end FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator

namespace PrimeFieldFactorization.RiemannRoch.RetainedEarlyDenominator

open FactorizationAlgebra.CyclicCoverMarks
open FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {p q : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) K] [NeZero q]
variable (h : (ZMod p)[X])

local notation "φ" => (algebraMap (ZMod p) K)
local notation "F" => (h.map φ)

abbrev NativeReply (K : Type) [Field K] (p q : ℕ) :=
  (ℕ × K[X][X] × ((ZMod p)[X] × (ZMod p)[X])) ⊕
    (K × Fin q × (ZMod p)[X] × (ZMod p)[X])

def eraseNative : NativeReply K p q → PreparedPrimeFieldReply K p q
  | .inl (_,_,g,c) => .inl (g,c)
  | .inr out => .inr out

/-- The selected packet consumer, with the early denominator transported
alongside its native factors. The regular scalar/mask path is unchanged. -/
def consume (hm : (F).Monic) (port : RetainedScalarRootPort K q) (ζ : K)
    (masks : Fin q → MarkAlgebra F) (R : PrimeFieldScalarReader (K := K) p)
    (a : AffineSupportFractionPacket K q) : Option (NativeReply K p q) :=
  let n := a.rows.num
  let d := a.rows.den
  if n ≠ 0 ∧ d ≠ 0 then
    (run F q (branchRowWeight q d) n d).bind fun
      | .mixed k d' g c => some (.inl (k,d',readPrimeFieldPolynomial p R g,
          readPrimeFieldPolynomial p R c))
      | .regular A B => ((port.run (retainedNormFromRegularRows F q hm A B)).bind fun γ =>
          let M := ramificationLabelTest masks (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B))
          (selectPreparedMaskGcd F hm M).map (fun (j,g) => .inr (γ,j,
            readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R (F /ₘ g))))
  else none

theorem consume_erase (hm : (F).Monic) (port : RetainedScalarRootPort K q) (ζ : K)
    (masks : Fin q → MarkAlgebra F) (R : PrimeFieldScalarReader (K := K) p)
    (a : AffineSupportFractionPacket K q) :
    (consume h hm port ζ masks R a).map eraseNative =
      ((callFactorFreeCorrection hm port ζ masks a).bind (finishPreparedScalarS2 hm)).map
        (readPreparedPrimeFieldReply p h R) := by
  unfold consume callFactorFreeCorrection callFactorFreeCorrectionAtCard branchWeightedRegularOrSplit
  dsimp only
  split_ifs with ha
  · rw [← run_erase]
    cases hw : run F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den with
    | none => rfl
    | some w =>
      cases w with
      | mixed k B g c => rfl
      | regular A B =>
        dsimp only [Option.bind_some, Option.map_some, Reply.erase]
        simp only [retainedNormFromRegularRows]
        cases hs : port.run (retainedNormFromRegularRowsAtCard F q (Fintype.card K) hm A B) with
        | none => rfl
        | some γ =>
          simp only [Option.bind_some, Option.map_some, finishPreparedScalarS2]
          let P := branchS2PhaseMaskAtCard F q (Fintype.card K) ζ
            (branchS2NormalizedAtCard F (Fintype.card K) γ A B)
          have hP : branchS2PhaseMask F q ζ (branchS2Normalized F γ A B) = P := rfl
          rw [hP]
          cases hj : selectPreparedMaskGcd F hm (ramificationLabelTest masks P) with
          | none => rfl
          | some jg => obtain ⟨j,g⟩ := jg; rfl
  · rfl

theorem consume_mixed {hm : (F).Monic} {port : RetainedScalarRootPort K q} {ζ : K}
    {masks : Fin q → MarkAlgebra F} {R : PrimeFieldScalarReader (K := K) p}
    {a : AffineSupportFractionPacket K q} {k : ℕ} {D : K[X][X]} {g₀ c₀ : (ZMod p)[X]}
    (he : consume h hm port ζ masks R a = some (.inl (k,D,g₀,c₀))) :
    ∃ g c, Hit F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den k D g c ∧
      g₀ = readPrimeFieldPolynomial p R g ∧ c₀ = readPrimeFieldPolynomial p R c := by
  unfold consume at he
  dsimp only at he
  split at he
  · obtain ⟨w, hw, hret⟩ := Option.bind_eq_some_iff.mp he
    cases w with
    | mixed j B g c =>
      change some (Sum.inl (j,B,readPrimeFieldPolynomial p R g,
        readPrimeFieldPolynomial p R c)) = _ at hret
      cases hret
      exact ⟨g,c,run_mixed_exact F q hw,rfl,rfl⟩
    | regular A B =>
      obtain ⟨γ, _, hret⟩ := Option.bind_eq_some_iff.mp hret
      obtain ⟨⟨j,g⟩, _, he⟩ := Option.map_eq_some_iff.mp hret
      contradiction
  · contradiction

/-- Both marks are read from the original native polynomial; their
labels depend on the very denominator retained by this run. -/
theorem consume_native_labels [CharP K p] (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    {port : RetainedScalarRootPort K q} {ζ : K} {masks : Fin q → MarkAlgebra F}
    {R : PrimeFieldScalarReader (K := K) p} {a : AffineSupportFractionPacket K q}
    {k : ℕ} {D : K[X][X]} {g₀ c₀ : (ZMod p)[X]}
    (he : consume h (hm.map φ) port ζ masks R a = some (.inl (k,D,g₀,c₀))) :
    Hit F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den k D (g₀.map φ) (c₀.map φ) ∧
      c₀ = h /ₘ g₀ ∧ ProperSplit h g₀ c₀ ∧
      ∀ x, h.IsRoot x →
        (g₀.IsRoot x ↔ (D.coeff 0).eval (φ x) = 0) ∧
        (c₀.IsRoot x ↔ (D.coeff 0).eval (φ x) ≠ 0) := by
  obtain ⟨g,c,H,hg₀,hc₀⟩ := consume_mixed h he
  have hp : ProperSplit F g c := by
    rw [H.complement, H.gcd_eq]
    exact branchDenomGcd_proper F (hm.map φ) (hsep.map (f := φ)) D H.notUnit H.notFull
  obtain ⟨b,hb,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g c hp
  have eg : g₀ = b := by rw [hg₀, ← hg, readPrimeFieldPolynomial_map]
  have ec : c₀ = h /ₘ b := by rw [hc₀, ← hc, readPrimeFieldPolynomial_map]
  rw [eg,ec]
  refine ⟨by rwa [hg,hc],rfl,hb,?_⟩
  intro x hx
  have hxF : (F).eval (φ x) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show h.eval x = 0 from hx, map_zero]
  have label := split_test_monic_gcd F (D.coeff 0) (hm.map φ) (hsep.map (f := φ))
  change _ ∧ _ ∧ _ ∧ _ ∧
    (∀ y : K, (F).eval y = 0 → ((branchDenomGcd F D).eval y = 0 ↔ (D.coeff 0).eval y = 0)) ∧
    (∀ y : K, (F).eval y = 0 → ((F /ₘ branchDenomGcd F D).eval y = 0 ↔
      (D.coeff 0).eval y ≠ 0)) at label
  have roots (b' : (ZMod p)[X]) : b'.IsRoot x ↔ (b'.map φ).eval (φ x) = 0 := by
    change b'.eval x = 0 ↔ _
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, ← map_zero φ, (φ).injective.eq_iff]
  constructor
  · rw [roots, hg, H.gcd_eq]
    exact label.2.2.2.2.1 _ hxF
  · rw [roots, hc, H.complement, H.gcd_eq]
    exact label.2.2.2.2.2 _ hxF

/-- The selected quotient level supplies its original masks to the
same retained native continuation. -/
def consumeQuotient (cardK : ℕ) (ζ : K) (hm : (F).Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (level : RetainedFactorFreeLevel K q) (a : AffineSupportFractionPacket K q) :
    Option (NativeReply K p q) :=
  consume h hm port ζ (quotientOrderMask F cardK level.affine.finiteBasis) R a

theorem consume_quotient_erase [CharP K p] (cardK : ℕ) (ζ : K) (hm : (F).Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (level : RetainedFactorFreeLevel K q) (a : AffineSupportFractionPacket K q) :
    (consumeQuotient h cardK ζ hm port R level a).map eraseNative =
      consumeFactorFreeQuotientNative p h cardK ζ hm port R level a :=
  consume_erase h hm port ζ _ R a

/-- An early hit on the actual rows never invokes the scalar port or
reads a mask. In particular it works for every valid port. -/
theorem consume_of_run_mixed (hm : (F).Monic) (port : RetainedScalarRootPort K q) (ζ : K)
    (masks : Fin q → MarkAlgebra F) (R : PrimeFieldScalarReader (K := K) p)
    (a : AffineSupportFractionPacket K q) (hn : a.rows.num ≠ 0) (hd : a.rows.den ≠ 0)
    {k : ℕ} {D : K[X][X]} {g c : K[X]}
    (he : run F q (branchRowWeight q a.rows.den) a.rows.num a.rows.den = some (.mixed k D g c)) :
    consume h hm port ζ masks R a =
      some (.inl (k,D,readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R c)) := by
  simp only [consume, ite_eq_left (And.intro hn hd), he, Option.bind_some]

end
end PrimeFieldFactorization.RiemannRoch.RetainedEarlyDenominator
