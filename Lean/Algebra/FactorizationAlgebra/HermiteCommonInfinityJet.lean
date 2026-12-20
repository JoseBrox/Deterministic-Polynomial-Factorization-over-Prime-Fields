module

public import FactorizationAlgebra.FiniteInfinityNumeratorJet
public import FactorizationAlgebra.HermiteMeetProducer

@[expose] public section

open scoped BigOperators Polynomial LaurentSeries
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K]
variable {m q : ℕ}

/-- Executable ports for the polynomial coefficient tables and integer
shifts of the supplied Hermite columns. Authentication is separate; no
formal series is a field of this structure. -/
structure HermiteJetTables (K : Type*) (m q : ℕ) where
  radicand : ℕ → K
  colRev : Fin m → Fin q → ℕ → K
  height : Fin m → ℕ
  weight : Fin m → Fin q → ℕ
  phase : Fin q → K

/-- All columns share the shift H. A monomial X^e in column i consumes
exactly height(i)+e of that shift. Zero-width columns have no indices. -/
def hermiteCommonJet (T : HermiteJetTables K m q) (H : ℕ)
    (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (a : CoeffIndex width) : K :=
  let extra := H - (T.height a.1 + a.2.val)
  if extra ≤ r.2.val then
    finiteInfinityJetRow T.radicand (T.colRev a.1)
      (fun i => T.height a.1 - T.weight a.1 i) (T.phase r.1) (r.2.val - extra)
  else 0

def hermiteCommonOrders (req : Fin q → ℤ) (H cDegree : ℕ) : Fin q → ℕ :=
  fun j => numeratorJetLength (req j) H cDegree

def solveHermiteCommonJet [DecidableEq K] (T : HermiteJetTables K m q) (H cDegree : ℕ)
    (width : Fin m → ℕ) (req : Fin q → ℤ) : Option (CoeffIndex width → K) :=
  solveHermiteMeet width (hermiteCommonOrders req H cDegree) (hermiteCommonJet T H width _)

variable {F : K[X]} {d : ℕ}

def HermiteJetTables.Authentic (T : HermiteJetTables K m q)
    (D : SplitKummerInfinityData F q d) (B : Fin m → Fin q → K[X]) : Prop :=
  T.radicand = (fun t => F.reverse.coeff t) ∧
  T.colRev = (fun j i t => (B j i).reverse.coeff t) ∧
  T.height = (fun j => infinityHeight d (B j)) ∧
  T.weight = (fun j => infinityWeight d (B j)) ∧ T.phase = D.alpha

/-- A common cap derived from the supplied columns; the empty multiplier
box has cap zero. Zero-width columns contribute zero, not their height. -/
def hermiteJetCap (T : HermiteJetTables K m q) (width : Fin m → ℕ) : ℕ :=
  Finset.univ.sup fun i => if width i = 0 then 0 else T.height i + (width i - 1)

theorem hermiteJetCap_covers (T : HermiteJetTables K m q)
    (D : SplitKummerInfinityData F q d) (B : Fin m → Fin q → K[X]) (hT : T.Authentic D B)
    (width : Fin m → ℕ) (a : CoeffIndex width) :
    infinityHeight d (B a.1) + a.2.val ≤ hermiteJetCap T width := by
  have hn : width a.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.2.isLt)
  have he : a.2.val ≤ width a.1 - 1 := by have := a.2.isLt; omega
  have h := Finset.le_sup (f := fun i =>
    if width i = 0 then 0 else T.height i + (width i - 1)) (Finset.mem_univ a.1)
  unfold hermiteJetCap
  rw [ite_eq_right hn] at h
  rw [← congrFun hT.2.2.1 a.1]
  exact (Nat.add_le_add_left he _).trans h

noncomputable section

/-- A common shifted series built by linear combination of the individual
shifted numerator columns. -/
def hermiteCommonSeries (D : SplitKummerInfinityData F q d) (B : Fin m → Fin q → K[X])
    (H : ℕ) (width : Fin m → ℕ) (j : Fin q) (u : CoeffIndex width → K) : PowerSeries K :=
  ∑ a, PowerSeries.C (u a) * (PowerSeries.X ^ (H - (infinityHeight d (B a.1) + a.2.val)) *
    poleClearedNumerator d (B a.1) (infinitySheet D.S D.alpha j))

/-- The actual section expands the bounded multipliers in the cover field;
each supplied column's numerator is divided by the same denominator. -/
def hermiteCommonSection [Fact (Irreducible (coverKummerPolynomial F q))]
    (B : Fin m → Fin q → K[X]) (c : K[X]) (width : Fin m → ℕ)
    (u : CoeffIndex width → K) : CoverFunctionField F q :=
  ∑ a, coverPolynomial F q (C (u a) * X ^ a.2.val) *
    (coverNumerator F q (B a.1) / coverPolynomial F q c)

/-- The abstract finite meet's sectionValue at X is exactly the same
field element when its basis is formed from these supplied columns. -/
theorem hermiteCommonSection_eq_sectionValue [Fact (Irreducible (coverKummerPolynomial F q))]
    (B : Fin m → Fin q → K[X]) (c : K[X]) (width : Fin m → ℕ)
    (u : CoeffIndex width → K) :
    hermiteCommonSection (F := F) B c width u =
      sectionValue (coverPolynomial F q X)
        (fun i => coverNumerator F q (B i) / coverPolynomial F q c) width u := by
  let f : K[X] →+* CoverFunctionField F q :=
    (AdjoinRoot.of (coverKummerPolynomial F q)).comp (algebraMap K[X] (RatFunc K))
  have hf : (aeval (coverPolynomial F q X)).toRingHom = f := by
    apply Polynomial.ringHom_ext
    · intro k
      change (aeval (coverPolynomial F q X)) (C k) = f (C k)
      exact aeval_C _ _
    · change (aeval (coverPolynomial F q X)) X = f X
      exact aeval_X _
  unfold hermiteCommonSection sectionValue hermiteEval multipliers
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (aeval (coverPolynomial F q X)) (∑ e : Fin (width i), monomial e.val (u ⟨i,e⟩)) =
      f (∑ e : Fin (width i), monomial e.val (u ⟨i,e⟩)) from DFunLike.congr_fun hf _]
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [C_mul_X_pow_eq_monomial]
  rfl

theorem hermiteCommonJet_coeff (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (T : HermiteJetTables K m q) (B : Fin m → Fin q → K[X]) (hT : T.Authentic D B)
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (u : CoeffIndex width → K) :
    jetMatrix width order (hermiteCommonJet T H width order) u r =
      PowerSeries.coeff r.2 (hermiteCommonSeries D B H width r.1 u) := by
  obtain ⟨ha,hb,hh,hw,hp⟩ := hT
  unfold jetMatrix hermiteCommonSeries
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [PowerSeries.coeff_C_mul, mul_comm, PowerSeries.coeff_X_pow_mul']
  unfold hermiteCommonJet
  dsimp only
  rw [ha,hb,hh,hw,hp]
  split_ifs
  · exact congrArg (u a * ·) (kummerNumeratorRow_eq_coeff D hq (B a.1) r.1 _)
  · simp

private theorem infinityPoly_C (v : K) :
    infinityPolynomialMap (C v) = infinityConst v := eval₂_C _ _

private theorem infinityPoly_Xpow (e : ℕ) :
    infinityPolynomialMap (X ^ e : K[X]) = (infinityMonomial (-(e : ℤ)) : LaurentSeries K) := by
  rw [map_pow, show infinityPolynomialMap (X : K[X]) = (infinityZ : LaurentSeries K)⁻¹
    from eval₂_X _ _, inv_pow, ← zpow_natCast, ← zpow_neg, ← RatFunc.single_zpow]

private theorem infinityPS_Xpow (e : ℕ) :
    infinityPS ((PowerSeries.X : PowerSeries K) ^ e) =
      (infinityMonomial (e : ℤ) : LaurentSeries K) := by
  exact HahnSeries.ofPowerSeries_X_pow e

/-- The common shifted chart is authenticated against the actual Laurent
embedding of the same field value, not just against its input tables. -/
theorem hermiteCommonSeries_laurent [Fact (Irreducible (coverKummerPolynomial F q))]
    (D : SplitKummerInfinityData F q d)
    (B : Fin m → Fin q → K[X]) (c : K[X]) (hc : c ≠ 0) (H : ℕ) (width : Fin m → ℕ)
    (hH : ∀ a : CoeffIndex width, infinityHeight d (B a.1) + a.2.val ≤ H)
    (j : Fin q) (u : CoeffIndex width → K) :
    infinityPS (hermiteCommonSeries D B H width j u) =
      infinityMonomial (H : ℤ) * infinityPolynomialMap c *
        coverInfinityMap D j (hermiteCommonSection (F := F) B c width u) := by
  unfold hermiteCommonSeries hermiteCommonSection
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc' : infinityPolynomialMap c ≠ 0 :=
    (map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc
  let A := poleClearedNumerator d (B a.1) (infinitySheet D.S D.alpha j)
  have ha := coverInfinityMap_poleCleared D j (B a.1)
  change infinityMonomial (infinityHeight d (B a.1) : ℤ) *
    coverInfinityMap D j (coverNumerator F q (B a.1)) = infinityPS A at ha
  have he : (↑(H - (infinityHeight d (B a.1) + a.2.val)) : ℤ) +
      (infinityHeight d (B a.1) : ℤ) = (H : ℤ) - a.2.val := by
    rw [Nat.cast_sub (hH a),Nat.cast_add]
    omega
  simp only [map_mul, map_div₀, coverInfinityMap_of, infinityRatFuncMap_ofPolynomial,
    infinityPoly_C, infinityPoly_Xpow, infinityPS_Xpow]
  change infinityPS (PowerSeries.C (u a)) *
      (infinityMonomial (↑(H - (infinityHeight d (B a.1) + a.2.val))) * infinityPS A) = _
  rw [← ha, ← mul_assoc (infinityMonomial _) (infinityMonomial _),
    infinityMonomial_mul, he, sub_eq_add_neg, ← infinityMonomial_mul]
  field_simp [hc']
  unfold infinityConst
  simp only [RingHom.comp_apply]
  ring

/-- The exact signed order test, including genuinely empty row sets,
on a common-cleared nonzero Hermite section. -/
theorem hermiteCommonJet_kernel_iff [Fact (Irreducible (coverKummerPolynomial F q))]
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (T : HermiteJetTables K m q) (B : Fin m → Fin q → K[X]) (hT : T.Authentic D B)
    (c : K[X]) (hc : c ≠ 0) (H : ℕ) (width : Fin m → ℕ)
    (hH : ∀ a : CoeffIndex width, infinityHeight d (B a.1) + a.2.val ≤ H)
    (req : Fin q → ℤ) (u : CoeffIndex width → K)
    (hu : hermiteCommonSection (F := F) B c width u ≠ 0) :
    (∀ r, jetMatrix width (hermiteCommonOrders req H c.natDegree)
      (hermiteCommonJet T H width _) u r = 0) ↔
      ∀ j, req j ≤ coverInfinityOrder D j (hermiteCommonSection (F := F) B c width u) := by
  let g := hermiteCommonSection (F := F) B c width u
  let o := hermiteCommonOrders req H c.natDegree
  have hpair (j : Fin q) : hermiteCommonSeries D B H width j u ≠ 0 ∧
      (↑(hermiteCommonSeries D B H width j u).order.toNat : ℤ) =
        H - c.natDegree + coverInfinityOrder D j g := by
    have e := hermiteCommonSeries_laurent D B c hc H width hH j u
    have h₁ := (map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc
    have h₂ := (map_ne_zero_iff _ (coverInfinityMap_injective D j)).mpr hu
    have hn : hermiteCommonSeries D B H width j u ≠ 0 := by
      intro hz
      rw [hz, map_zero] at e
      exact (mul_ne_zero (mul_ne_zero (infinityMonomial_ne_zero _) h₁) h₂) e.symm
    refine ⟨hn, ?_⟩
    have hv := congrArg HahnSeries.order e
    simpa only [laurent_order_of_powerSeries _ hn,
      HahnSeries.order_mul (mul_ne_zero (infinityMonomial_ne_zero _) h₁) h₂,
      HahnSeries.order_mul (infinityMonomial_ne_zero _) h₁,
      HahnSeries.order_single one_ne_zero, infinityPolynomialMap_order c hc, sub_eq_add_neg,
      coverInfinityOrder, g] using hv
  constructor
  · intro hz j
    obtain ⟨hn,hval⟩ := hpair j
    have hv : (o j : ℕ∞) ≤ (hermiteCommonSeries D B H width j u).order :=
      PowerSeries.nat_le_order _ _ (fun k hk =>
        (hermiteCommonJet_coeff D hq T B hT H width o ⟨j,⟨k,hk⟩⟩ u).symm.trans (hz _))
    rw [← ENat.natCast_toNat (mt PowerSeries.order_eq_top.mp hn),Nat.cast_le] at hv
    have ho : o j = (req j + (H : ℤ) - c.natDegree).toNat := rfl
    change req j ≤ coverInfinityOrder D j g
    omega
  · intro hv r
    rw [hermiteCommonJet_coeff D hq T B hT]
    apply PowerSeries.coeff_of_lt_order_toNat
    obtain ⟨_,hval⟩ := hpair r.1
    have hk : r.2.val < (req r.1 + (H : ℤ) - c.natDegree).toNat := r.2.isLt
    have hh : req r.1 ≤ coverInfinityOrder D r.1 g := hv r.1
    omega

/-- Executed Gaussian meet soundness and completeness for supplied Hermite
columns, restricted to the certified multiplier box. A nonzero vector
must represent a nonzero section (the usual independent-basis certificate). -/
theorem solveHermiteCommonJet_exact [DecidableEq K]
    [Fact (Irreducible (coverKummerPolynomial F q))]
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (T : HermiteJetTables K m q) (B : Fin m → Fin q → K[X]) (hT : T.Authentic D B)
    (c : K[X]) (hc : c ≠ 0) (H : ℕ) (width : Fin m → ℕ)
    (hH : ∀ a : CoeffIndex width, infinityHeight d (B a.1) + a.2.val ≤ H)
    (req : Fin q → ℤ)
    (hfree : ∀ u, u ≠ 0 → hermiteCommonSection (F := F) B c width u ≠ 0) :
    (∀ u, solveHermiteCommonJet T H c.natDegree width req = some u →
      hermiteCommonSection (F := F) B c width u ≠ 0 ∧
        ∀ j, req j ≤ coverInfinityOrder D j (hermiteCommonSection (F := F) B c width u)) ∧
    (solveHermiteCommonJet T H c.natDegree width req = none ↔
      ¬ ∃ u, u ≠ 0 ∧ ∀ j,
        req j ≤ coverInfinityOrder D j (hermiteCommonSection (F := F) B c width u)) := by
  let o := hermiteCommonOrders req H c.natDegree
  let jet := hermiteCommonJet T H width o
  have hs u (ok : solveHermiteCommonJet T H c.natDegree width req = some u) :=
    solveHermiteMeet_sound width o jet u ok
  have hk u hu := hermiteCommonJet_kernel_iff D hq T B hT c hc H width hH req u (hfree u hu)
  refine ⟨fun u ok => ⟨hfree u (hs u ok).1, (hk u (hs u ok).1).mp (hs u ok).2⟩, ?_⟩
  constructor
  · rintro hn ⟨u,hu,h⟩
    obtain ⟨v,hv⟩ := solveHermiteMeet_complete width o jet u hu ((hk u hu).mpr h)
    change solveHermiteMeet width o jet = none at hn
    simp [hn] at hv
  · intro hn
    cases ok : solveHermiteCommonJet T H c.natDegree width req with
    | none => rfl
    | some u =>
      have ⟨hu,h⟩ := hs u ok
      exact (hn ⟨u, hu, (hk u hu).mp h⟩).elim

end
end PrimeFieldFactorization.RiemannRoch
