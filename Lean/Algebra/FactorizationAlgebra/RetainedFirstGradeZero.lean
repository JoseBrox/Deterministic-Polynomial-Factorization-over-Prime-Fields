module

public import FactorizationAlgebra.RetainedFirstPairAssembly

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

/-- At the first edge, grade zero needs no sampled root. Its finite read
is a single matching row, including a checked zero on all other rows. -/
theorem firstGradeZeroResidue {K : Type} [Field K] [DecidableEq K]
    {n v : ℕ} (hn : 1 < n+1) (f : DenseMaskRow K v)
    {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hs : F.Separable) (d : ℕ) (ζ t u ρ : K) (hu : F.IsRoot u)
    (s i : Fin (n+1)) :
    denseBranchColumnResidue (DenseN4Wrap.firstFraction hn f d ζ t 0 i)
      u (firstMarkBranchWeight t u) ζ ρ (F.derivative.eval u) s 0 =
      some (if s.val + i.val = n then 1 else 0) := by
  let A := DenseN4Wrap.firstFraction hn f d ζ t 0 i
  let D := F.derivative.eval u
  let w := firstMarkBranchWeight t u
  let m : ℕ := (if u = t then 1 else 0) + 1
  let l : Fin (n+1) := if h : s = 0 then 0 else ⟨n+1-s.val, by
    have H := s.isLt
    have hz : s.val ≠ 0 := by
      intro E
      exact h (Fin.ext (by simpa using E))
    omega⟩
  let e : ℤ := if s = 0 then 0 else 1
  have hlval (h : s ≠ 0) : l.val = n+1-s.val := by simp [l,h]
  have hlpos (h : s ≠ 0) : 0 < l.val := by
    rw [hlval h]
    have H := s.isLt
    omega
  have hlzero : l.val = 0 ↔ s = 0 := by
    by_cases h : s = 0
    · simp [l,h]
    · have h' := (hlpos h).ne'
      simp [h,h']
  have hidx : l = (denseBranchRowExponent w s 0).1 ∧
      e = (denseBranchRowExponent w s 0).2 := by
    apply (denseBranchRowExponent_exact w s 0).2 l e
    by_cases h : s = 0
    · simp [l,e,h]
    · have hsum : l.val + s.val = n+1 := by
        rw [hlval h]
        have H := s.isLt
        omega
      have H : (l.val : ℤ) + (s.val : ℤ) = ((n+1 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      simpa [e,h] using H
  have hpre : (FirstPairJets.rowPreimage l).val + s.val = n := by
    by_cases h : s = 0
    · simp [l,h,FirstPairJets.rowPreimage]
    · rw [FirstPairJets.rowPreimage, dite_eq_left (hlpos h)]
      change l.val - 1 + s.val = n
      rw [hlval h]
      have H := s.isLt
      omega
  have hmatch : FirstPairJets.rowPreimage l = i ↔ s.val+i.val=n := by
    constructor
    · intro h
      rw [h] at hpre
      omega
    · intro h
      apply Fin.ext
      omega
  have hphase (j : Fin (n+1)) :
      firstMarkPhaseCoeff ζ (0 : Fin (n+1)) j i = (if j=i then 1 else 0) := by
    rw [firstMarkPhaseCoeff_value]
    by_cases hj : j=i
    · subst j
      simp [firstMarkPhasePolynomial,firstMarkPhasePacket_value,coeff_X_pow]
    · have heq : j.val ≠ i.val := fun H => hj (Fin.ext H)
      simp [firstMarkPhasePolynomial,firstMarkPhasePacket_value,coeff_X_pow,heq,hj]
  have hlin : FirstPairJets.rowLinear (0 : Fin (n+1)) l = true := by
    simp [FirstPairJets.rowLinear,(FirstPairJets.rowPreimage l).isLt]
  have hnum : denseCertificatePolynomial (A.num l) =
      if s.val+i.val=n then (if s=0 then (X-C t)*F else X-C t) else 0 := by
    change denseCertificatePolynomial ((DenseN4Wrap.firstFraction hn f d ζ t 0 i).num l) = _
    rw [FirstPairJets.literal_column]
    by_cases h : FirstPairJets.rowPreimage l = i
    · have hsi := hmatch.mp h
      rw [ite_eq_left hsi]
      by_cases h0 : s = 0 <;>
        simp [FirstPairJets.rowScalar,hphase,h,FirstPairJets.rowShift,
          firstMarkInfinityShift,hlin,hf,hlzero,h0]
    · have hsi := mt hmatch.mpr h
      simp [FirstPairJets.rowScalar,hphase,h,hsi]
  have hDen : denseCertificatePolynomial A.den = (X-C t)*F := by
    change denseCertificatePolynomial (DenseN4Wrap.firstCentralDen f t) = _
    rw [DenseN4Wrap.firstCentralDen_exact,hf]
  have hm : denseBranchFirstHasse A.den u = some m ∧
      denseMarkedHasse A.den u m = D * (if u=t then 1 else u-t) := by
    simpa only [A,m,D] using
      FirstPairJets.first_denominator f t u hf hu hs hn d ζ (0 : Fin (n+1)) i
  have hDN : D ≠ 0 := stripRootDerivative F hs u hu
  have atHasse (k : ℕ) (hk : (m : ℤ)-e = (k : ℤ))
      (h0 : ∀ j < k, denseMarkedHasse (A.num l) u j = 0) :
      denseBranchResidue (A.num l) A.den u e 1 ρ D 0 =
        some (D^e * denseMarkedHasse (A.num l) u k /
          denseMarkedHasse A.den u m) := by
    have hb := (denseBranchBelowZero_exact (A.num l) u k).mpr h0
    have hk' : ¬ (m : ℤ) < e := by omega
    unfold denseBranchResidue
    rw [hm.1]
    simp [hk,hk',hb]
  change denseBranchResidue (A.num (denseBranchRowExponent w s 0).1) A.den u
    (denseBranchRowExponent w s 0).2
    (ζ ^ (w * ((Nat.choose 0 2 : ℕ) : ℤ))) ρ D 0 = _
  rw [← hidx.1, ← hidx.2, show Nat.choose 0 2 = 0 by decide]
  simp only [Nat.cast_zero,mul_zero,zpow_zero]
  by_cases hsi : s.val+i.val=n
  · by_cases h0 : s = 0
    · have he : e = 0 := by simp [e,h0]
      have hpPoly := hnum
      rw [ite_eq_left hsi, ite_eq_left h0] at hpPoly
      have hp (j : ℕ) : denseMarkedHasse (A.num l) u j = denseMarkedHasse A.den u j := by
        simp only [denseMarkedHasse_exact,hpPoly,hDen]
      have H := (denseBranchFirstHasse_some A.den u m).mp hm.1
      rw [atHasse m (by simp [he]) (fun j hj => (hp j).trans (H.2.2 j hj)), hp m, he]
      simp [hsi,H.1]
    · have he : e = 1 := by simp [e,h0]
      have hp : denseCertificatePolynomial (A.num l) = X-C t := by rw [hnum,ite_eq_left hsi,ite_eq_right h0]
      by_cases ht : u=t
      · have hk : (m : ℤ)-e = ((1 : ℕ) : ℤ) := by norm_num [m,ht,he]
        have hz : denseMarkedHasse (A.num l) u 0 = 0 := by
          rw [denseMarkedHasse_exact,hp,taylor_coeff_zero]
          simp [ht]
        have h1 : denseMarkedHasse (A.num l) u 1 = 1 := by
          rw [denseMarkedHasse_exact,hp,ht,taylor_X_sub_C]; simp [coeff_X]
        have hd : denseMarkedHasse A.den u m = D := by simpa [ht] using hm.2
        rw [atHasse 1 hk (by
          intro j hj
          have hj' : j=0 := by omega
          simpa [hj'] using hz), h1, hd, he]
        simp [hsi,hDN]
      · have hk : (m : ℤ)-e = ((0 : ℕ) : ℤ) := by norm_num [m,ht,he]
        have hz : denseMarkedHasse (A.num l) u 0 = u-t := by
          rw [denseMarkedHasse_exact,hp,taylor_coeff_zero,eval_sub,eval_X,eval_C]
        have hd : denseMarkedHasse A.den u m = D*(u-t) := by simpa [ht] using hm.2
        rw [atHasse 0 hk (by intro j hj; omega), hz, hd, he]
        simp [hsi,mul_ne_zero hDN (sub_ne_zero.mpr ht)]
  · have hz (j : ℕ) : denseMarkedHasse (A.num l) u j = 0 := by
      rw [denseMarkedHasse_exact,hnum,ite_eq_right hsi,map_zero,coeff_zero]
    have hK : 0 ≤ (m : ℤ)-e := by
      by_cases ht : u=t <;> by_cases h0 : s=0 <;> norm_num [m,e,ht,h0]
    let k := ((m : ℤ)-e).toNat
    have hk : (m : ℤ)-e = (k : ℤ) := (Int.toNat_of_nonneg hK).symm
    rw [atHasse k hk (fun j _ => hz j), hz k]
    simp [hsi]


section LiteralPacket

open QuotientBranchResidues
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n v : ℕ}
variable {F : K[X]} (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
variable (hm : F.Monic) (hd : 1 < F.natDegree) (hs : F.Splits) (hsep : F.Separable)
local notation "F₁" => (F.map (AdjoinRoot.of F))
local notation "W" => FirstPairJets.Word K F.natDegree (Polynomial.natDegree F₁)
local notation "O" => FirstPairJets.ops f F.natDegree (Polynomial.natDegree F₁)

omit [Fintype K] in
include hs hsep in
private theorem firstGradeZeroWord_ext {a b : W}
    (h : ∀ t u (ht : F.IsRoot t) (hu : F.IsRoot u),
      (FirstNativePhase.fibre f hf hm hd t u ht hu).eval a =
      (FirstNativePhase.fibre f hf hm hd t u ht hu).eval b) : a = b := by
  apply FirstPairAssembly.decode_injective
  have he := FirstPairJets.second_degree hm hd
  have hd0 := Nat.zero_lt_one.trans hd
  have he0 : 0 < (Polynomial.natDegree F₁) := he.symm ▸ hd0
  apply FirstPairAssembly.pair_unique hs hsep
    ((FirstPairAssembly.decode_degree a he0).trans_le he.le)
    ((FirstPairAssembly.decode_degree b he0).trans_le he.le)
    (FirstPairAssembly.decode_coeff_degree a hd0)
    (FirstPairAssembly.decode_coeff_degree b hd0)
  intro t u ht hu
  rw [FirstPairAssembly.decode_eval f hf hm hd t u ht hu a,
    FirstPairAssembly.decode_eval f hf hm hd t u ht hu b]
  exact h t u ht hu

include hf hm hd hs hsep in
/-- Literal bounded pair packet. It depends only on the two index values,
not on either owner, an inverse query, or the sampled phase. -/
theorem firstGradeZeroPacket (hn : 1 < n+1) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (d : ℕ) (ζ : K) (s i : Fin (n+1)) :
    FirstPairJets.mount f cardK F.natDegree (Polynomial.natDegree F₁) d ζ (s,0) i =
      ⟨(O).one, if s.val+i.val=n then (O).one else (O).zero⟩ := by
  let P := FirstPairJets.mount f cardK F.natDegree (Polynomial.natDegree F₁) d ζ (s,0) i
  have H (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u) :
      let R := FirstNativePhase.fibre f hf hm hd t u ht hu
      R.eval P.ok = 1 ∧ R.eval P.value = (if s.val+i.val=n then 1 else 0) := by
    let R := FirstNativePhase.fibre f hf hm hd t u ht hu
    have H := FirstPairJets.mount_exact f hf hm hd hsep t u ht hu cardK hcard hn d ζ (s,0) i
    dsimp only at H
    rw [MountedFirstFrame.rows_exact,denseMarkedHasse_exact,hf,taylor_coeff_one,
      firstGradeZeroResidue hn f hf hsep d ζ t u 1 hu s i] at H
    change specialize O R P = some _ at H
    unfold specialize at H
    by_cases h : R.eval P.ok = 1
    · rw [ite_eq_left h,Option.some.injEq] at H
      exact ⟨h,H⟩
    · rw [ite_eq_right h] at H
      contradiction
  have hOk : P.ok = (O).one := by
    apply firstGradeZeroWord_ext f hf hm hd hs hsep
    intro t u ht hu
    exact (H t u ht hu).1.trans (FirstNativePhase.fibre f hf hm hd t u ht hu).one.symm
  have hValue : P.value = (if s.val+i.val=n then (O).one else (O).zero) := by
    apply firstGradeZeroWord_ext f hf hm hd hs hsep
    intro t u ht hu
    let R := FirstNativePhase.fibre f hf hm hd t u ht hu
    change R.eval P.value = _
    rw [(H t u ht hu).2]
    split_ifs
    · exact R.one.symm
    · exact R.zero.symm
  change (⟨P.ok,P.value⟩ : Packet W) = _
  rw [hOk,hValue]

end LiteralPacket


/-- The nonzero grade never refuses its finite residue. In the only
case needing a lower Hasse check, the literal numerator has a factor
vanishing at the evaluation mark. -/
theorem firstPositiveResidue_isSome {K : Type} [Field K] [DecidableEq K]
    {n v : ℕ} (hn : 1 < n+1) (f : DenseMaskRow K v)
    {F : K[X]} (hf : denseCertificatePolynomial f = F) (hs : F.Separable)
    (d : ℕ) (ζ t u ρ : K) (hu : F.IsRoot u) (s b i : Fin (n+1)) (hb : b ≠ 0) :
    ∃ c, denseBranchColumnResidue (DenseN4Wrap.firstFraction hn f d ζ t b i)
      u (firstMarkBranchWeight t u) ζ ρ (F.derivative.eval u) s b = some c := by
  let A := DenseN4Wrap.firstFraction hn f d ζ t b i
  let w := firstMarkBranchWeight t u
  let data := denseBranchRowExponent w s b
  let l := data.1
  let e := data.2
  let m : ℕ := (if u=t then 1 else 0)+1
  have hm : denseBranchFirstHasse A.den u = some m :=
    (FirstPairJets.first_denominator f t u hf hu hs hn d ζ b i).1
  have H : (l.val : ℤ) + w*(b.val : ℤ)+(s.val : ℤ) = ((n+1 : ℕ) : ℤ)*e :=
    (denseBranchRowExponent_exact w s b).1
  have hq : (0 : ℤ) < ((n+1 : ℕ) : ℤ) := by positivity
  have hb₀ : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb (Fin.ext h))
  have he : w ≤ e := by
    rcases eq_or_ne u t with h | h
    · have hW : w = 1 := by simp [w,firstMarkBranchWeight,h]
      rw [hW] at H ⊢
      by_contra! hneg
      have hnon := mul_nonpos_of_nonneg_of_nonpos hq.le (show e ≤ 0 by omega)
      omega
    · have hW : w = 0 := by simp [w,firstMarkBranchWeight,h]
      rw [hW] at H ⊢
      by_contra! hneg
      have hnon := mul_neg_of_pos_of_neg hq hneg
      omega
  have hmW : (m : ℤ) = w+1 := by
    by_cases h : u=t <;> simp [m,w,firstMarkBranchWeight,h]
  have hk : (m : ℤ)-e ≤ 1 := by omega
  have H0 (hK : (m : ℤ)-e = 1) : denseMarkedHasse (A.num l) u 0 = 0 := by
    have hEW : e = w := by omega
    by_cases hL : l.val = 0
    · have hu₀ : F.eval u = 0 := hu
      rw [denseMarkedHasse_exact,taylor_coeff_zero]
      change (denseCertificatePolynomial ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l)).eval u = _
      rw [FirstPairJets.literal_column,ite_eq_left hL,hf,eval_mul,hu₀,mul_zero]
    · have hh : u = t := by
        by_contra h
        have hW : w = 0 := by simp [w,firstMarkBranchWeight,h]
        rw [hEW,hW] at H
        omega
      have hW : w = 1 := by simp [w,firstMarkBranchWeight,hh]
      rw [hEW,hW] at H
      have hLpos : 0 < l.val := Nat.pos_of_ne_zero hL
      have hR : FirstPairJets.rowLinear b l = true := by
        unfold FirstPairJets.rowLinear
        rw [FirstPairJets.rowPreimage,dite_eq_left hLpos,decide_eq_true_eq]
        change l.val-1 < n+1-b.val
        have hbnd := b.isLt
        omega
      rw [denseMarkedHasse_exact,taylor_coeff_zero]
      change (denseCertificatePolynomial ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l)).eval u = _
      rw [FirstPairJets.literal_column,ite_eq_left hR,ite_eq_right hL]
      simp [hh]
  change ∃ c, denseBranchResidue (A.num l) A.den u e _ ρ (F.derivative.eval u) b.val = some c
  unfold denseBranchResidue
  rw [hm]
  by_cases hn' : (m : ℤ)-e < 0
  · have HN : (m : ℤ) < e := by omega
    simp [HN]
  · have hz : denseBranchBelowZero (A.num l) u ((m : ℤ)-e).toNat = true := by
      apply (denseBranchBelowZero_exact _ _ _).mpr
      intro j hj
      have Hnat := Int.toNat_of_nonneg (show 0 ≤ (m : ℤ)-e by omega)
      have h₀ : j=0 := by omega
      have h₁ : (m : ℤ)-e=1 := by omega
      simpa only [h₀] using H0 h₁
    have hN : ¬ (m : ℤ) < e := by omega
    simp [hN,hz]


/-- The positive-grade proof certifies the exact active lower predicate. -/
theorem firstPositiveLowerOK {K : Type} [Field K] [DecidableEq K]
    {n v : ℕ} (hn : 1 < n+1) (f : DenseMaskRow K v)
    {F : K[X]} (hf : denseCertificatePolynomial f = F) (hs : F.Separable)
    (d : ℕ) (ζ t u : K) (hu : F.IsRoot u) (s b i : Fin (n+1)) (hb : b ≠ 0) :
    FirstPairJets.ActiveLowerOK hn f d ζ t u s b i := by
  let w : ℕ := if u=t then 1 else 0
  let r := denseBranchRowExponent (w : ℤ) s b
  let A := DenseN4Wrap.firstFraction hn f d ζ t b i
  have hw : firstMarkBranchWeight t u = (w : ℤ) := by
    by_cases h : u=t <;> simp [firstMarkBranchWeight,w,h]
  have hm : denseBranchFirstHasse A.den u = some (w+1) :=
    (FirstPairJets.first_denominator f t u hf hu hs hn d ζ b i).1
  obtain ⟨z,hz⟩ := firstPositiveResidue_isSome hn f hf hs d ζ t u (1 : K) hu s b i hb
  rw [hw] at hz
  change denseBranchResidue (A.num r.1) A.den u r.2 _ 1 (F.derivative.eval u) b.val = some z at hz
  unfold denseBranchResidue at hz
  rw [hm] at hz
  let k := ((w+1 : ℕ) : ℤ)-r.2
  change ¬ k < 0 → denseBranchBelowZero (A.num r.1) u k.toNat = true
  intro hk
  change (if k < 0 then some 0 else
    if denseBranchBelowZero (A.num r.1) u k.toNat then some _ else none) = some z at hz
  rw [ite_eq_right hk] at hz
  by_contra hp
  simp [hp] at hz


section LiteralOk

open QuotientBranchResidues
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n v : ℕ}
variable {F : K[X]} (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
variable (hm : F.Monic) (hd : 1 < F.natDegree) (hs : F.Splits) (hsep : F.Separable)
local notation "F₁" => (F.map (AdjoinRoot.of F))
local notation "O" => (FirstPairJets.ops f F.natDegree (Polynomial.natDegree F₁))

include hf hm hd hs hsep in
/-- Every checked finite packet has the canonical success word. -/
theorem firstJet_literal_ok (hn : 1 < n+1) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (d : ℕ) (ζ : K) (sb : Fin (n+1) × Fin (n+1)) (i : Fin (n+1)) :
    (FirstPairJets.mount f cardK F.natDegree (F₁).natDegree d ζ sb i).ok = (O).one := by
  rcases sb with ⟨s₀,b⟩
  by_cases hb : b = 0
  · subst b
    rw [firstGradeZeroPacket f hf hm hd hs hsep hn cardK hcard d ζ s₀ i]
  · apply firstGradeZeroWord_ext f hf hm hd hs hsep
    intro t u ht hu
    let R := FirstNativePhase.fibre f hf hm hd t u ht hu
    let P := FirstPairJets.mount f cardK F.natDegree (F₁).natDegree d ζ (s₀,b) i
    obtain ⟨z,hz⟩ := firstPositiveResidue_isSome hn f hf hsep d ζ t u 1 hu s₀ b i hb
    have H := FirstPairJets.mount_exact f hf hm hd hsep t u ht hu cardK hcard hn d ζ (s₀,b) i
    dsimp only at H
    rw [MountedFirstFrame.rows_exact,denseMarkedHasse_exact,hf,taylor_coeff_one,hz] at H
    change specialize O R P = some z at H
    have hOk : R.eval P.ok = 1 := by
      by_contra hp
      simp [specialize,hp] at H
    exact hOk.trans R.one.symm

include hf hm hd hs hsep in
/-- While keeping the same shared inverse and selected value probe,
the merged literal packet need not perform the lower-Hasse validity
computation at a certified positive grade. -/
theorem firstPositivePacket_skip_eq (hn : 1 < n+1) (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (d : ℕ) (ζ : K) (sb : Fin (n+1) × Fin (n+1)) (i : Fin (n+1)) (hb : sb.2 ≠ 0) :
    FirstPairJets.mountWithLowerGuard f false cardK F.natDegree (F₁).natDegree d ζ sb i =
      FirstPairJets.mount f cardK F.natDegree (F₁).natDegree d ζ sb i := by
  let P := FirstPairJets.mountWithLowerGuard f false cardK F.natDegree (F₁).natDegree d ζ sb i
  let P₀ := FirstPairJets.mount f cardK F.natDegree (F₁).natDegree d ζ sb i
  have H (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u) :
      let R := FirstNativePhase.fibre f hf hm hd t u ht hu
      R.eval P.ok = R.eval P₀.ok ∧ R.eval P.value = R.eval P₀.value := by
    let R := FirstNativePhase.fibre f hf hm hd t u ht hu
    have hLower := firstPositiveLowerOK hn f hf hsep d ζ t u hu sb.1 sb.2 i hb
    obtain ⟨z,hz⟩ := firstPositiveResidue_isSome hn f hf hsep d ζ t u (1 : K) hu sb.1 sb.2 i hb
    have h₁ := FirstPairJets.mountWithLowerGuard_exact f hf hm hd hsep t u ht hu cardK hcard
      hn d ζ sb i false (fun _ => hLower)
    have h₀ := FirstPairJets.mount_exact f hf hm hd hsep t u ht hu cardK hcard hn d ζ sb i
    dsimp only at h₁ h₀
    rw [MountedFirstFrame.rows_exact,denseMarkedHasse_exact,hf,taylor_coeff_one,hz] at h₁ h₀
    have elim (B : Packet (FirstPairJets.Word K F.natDegree (F₁).natDegree))
        (h : specialize O R B = some z) : R.eval B.ok = 1 ∧ R.eval B.value = z := by
      unfold specialize at h
      by_cases hO : R.eval B.ok = 1
      · rw [ite_eq_left hO,Option.some.injEq] at h
        exact ⟨hO,h⟩
      · rw [ite_eq_right hO] at h
        contradiction
    exact ⟨(elim P h₁).1.trans (elim P₀ h₀).1.symm,(elim P h₁).2.trans (elim P₀ h₀).2.symm⟩
  have ha : P.ok = P₀.ok := firstGradeZeroWord_ext f hf hm hd hs hsep
    (fun t u ht hu => (H t u ht hu).1)
  have hv : P.value = P₀.value := firstGradeZeroWord_ext f hf hm hd hs hsep
    (fun t u ht hu => (H t u ht hu).2)
  change (⟨P.ok,P.value⟩ : Packet _) = ⟨P₀.ok,P₀.value⟩
  rw [ha,hv]


include hf hm hd hs hsep in
/-- Nonvanishing of the shared denominator at every certified mark
pair identifies its stored validity word with literal one. -/
theorem firstCommon_valid_literal (cardK : ℕ) (hcard : cardK = Fintype.card K) :
    let C₀ := FirstPairJets.scalar f F.natDegree (F₁).natDegree
    let U := FirstPairJets.inner f F.natDegree (F₁).natDegree
    let T := FirstPairJets.outer f F.natDegree (F₁).natDegree
    (FirstPairJets.shared O cardK ((O).sub U T) (hasse O C₀ U f 1)).valid = (O).one := by
  dsimp only
  apply firstGradeZeroWord_ext f hf hm hd hs hsep
  intro t u ht hu
  exact (FirstPairJets.shared_valid_at_mark f hf hm hd hsep t u ht hu cardK hcard).trans
    (FirstNativePhase.fibre f hf hm hd t u ht hu).one.symm

end LiteralOk

end PrimeFieldFactorization.RiemannRoch
