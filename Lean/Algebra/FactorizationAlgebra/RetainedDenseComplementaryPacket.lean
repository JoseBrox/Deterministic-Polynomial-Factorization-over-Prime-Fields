module

public import FactorizationAlgebra.RetainedDenseOrbitSlot
public import FactorizationAlgebra.RetainedComplementaryReducedWidth
public import FactorizationAlgebra.RetainedRootFreeBranchFits

/-! Common fractions directly from the actual complementary prefix
bank. Preserve the unreduced common denominator Q F g so an original
mark may be a zero of this polynomial. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseComplementaryPacket

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v u r : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q

def commonDen (f : Fin s → K) (g : Fin v → K) (q : ℕ) : Fin (s+v) → K :=
  denseMaskFreeze fun j => (q : K) * denseAffineConvolution f g j.val

def numerator (hn : 1 < Q) (f : Fin s → K) (ζ : K) (b : J)
    (a : DensePivotCancel.Rows K Q r) : DensePivotCancel.Rows K Q (r+s) :=
  denseAffineFoldColumn f (DenseOrbitStage.deckRows (ζ^b.val) a) ⟨1,hn⟩

def packet (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (t : DensePivotRun.State K Q r) (b i : J) : DenseMarkedBranchColumn K Q :=
  ⟨r+s,v,numerator hn f ζ b (DensePivotRun.unpack t.bank[i]),den⟩

omit [DecidableEq K] in
theorem commonDen_exact (f : Fin s → K) (g : Fin v → K) (q : ℕ) :
    denseCertificatePolynomial (commonDen f g q) =
      C (q : K) * (denseCertificatePolynomial f * denseCertificatePolynomial g) := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C_mul,coeff_mul]
  simp only [denseCertificatePolynomial_coeff,commonDen,denseAffineConvolution]
  by_cases hj : j < s+v
  · simp [denseCertificateRead,hj]
  · have H : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
        denseCertificateRead f ij.1 * denseCertificateRead g ij.2) = 0 := by
      apply Finset.sum_eq_zero
      intro ij hij
      have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h : ij.1 < s
      · have h' : ¬ ij.2 < v := by omega
        simp [denseCertificateRead,h']
      · simp [denseCertificateRead,h]
    rw [H,mul_zero]
    simp [denseCertificateRead,hj]

def grade (b : J) : ℕ := n-b.val

theorem grade_succ (b : J) : grade b+1 = Q-b.val := by
  have H := b.isLt
  unfold grade
  omega

/-- Actual selected bank, not a basis chosen by the span proof. -/
def gradePackets (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ) (b : J) :
    Option (Vector (DenseMarkedBranchColumn K Q) Q) :=
  match DenseOrbitSlot.runPrefix f ζ a w maxShift (grade b) with
  | .halted _ => none
  | .done t _ => some (Vector.ofFn (packet hn f ζ den t b))

/-- The shared denominator and each actual grade are mounted once. -/
def collect {q : ℕ} (get : Fin q → Option (Vector (DenseMarkedBranchColumn K q) q)) :
    Option (Fin q → Fin q → DenseMarkedBranchColumn K q) :=
  let v := Vector.ofFn get
  if h : ∀ b : Fin q, (v[b]).isSome then some (fun i b => ((v[b]).get (h b))[i])
  else none

def build (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ) :
    Option (J → J → DenseMarkedBranchColumn K Q) :=
  let den := commonDen f g Q
  collect (gradePackets hn f ζ den a w maxShift)

omit [Field K] [DecidableEq K] in
theorem collect_exact {q : ℕ} (get : Fin q → Option (Vector (DenseMarkedBranchColumn K q) q))
    (p : Fin q → Vector (DenseMarkedBranchColumn K q) q) (h : ∀ b, get b = some (p b)) :
    collect get = some (fun i b => (p b)[i]) := by
  have H : (Vector.ofFn get) = Vector.ofFn (fun b => some (p b)) :=
    congrArg Vector.ofFn (funext h)
  unfold collect
  dsimp only
  rw [H]
  simp

/-- A mounted packet table is shared by the actual finite Hasse
consumer. Failure to acquire a grade does not authorize a read. -/
def buildTable {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    Option (T → J × J → J → Option K) :=
  (build hn f g ζ a w maxShift).map (denseRootFreeBranchResidues f tp wt ζ)


noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "aval" => affinePresentationValue D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "emb" => (algebraMap B L)
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ
local notation "Y" => coverBranchCoordinate (F := F) (q := Q)
local notation "WType" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "ord" => coverAffinePrincipalCoeff F Q
local instance compPacketDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem deck_power_value (b : ℕ) (a : DensePivotCancel.Rows K (n+1) r) :
    emb ((β).equivFun.symm (DensePivotCancel.reveal (DenseOrbitStage.deckRows (D.zeta^b) a))) =
      (σ^b) (emb ((β).equivFun.symm (DensePivotCancel.reveal a))) := by
  induction b with
  | zero =>
    have H : DenseOrbitStage.deckRows (D.zeta^0) a = a := by
      funext i j
      simp [DenseOrbitStage.deckRows]
    rw [H,pow_zero,AlgEquiv.one_apply]
  | succ b ih =>
    have H : DenseOrbitStage.deckRows (D.zeta^(b+1)) a =
        DenseOrbitStage.deckRows D.zeta (DenseOrbitStage.deckRows (D.zeta^b) a) := by
      funext i j
      simp [DenseOrbitStage.deckRows,pow_succ',mul_pow,mul_assoc]
    rw [H,DenseOrbitStage.deck_value D hs hq,algebraMap_galRestrict_apply A,ih,
      pow_succ',AlgEquiv.mul_apply]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem fold_value (hn : 1 < n+1) (f : Fin s → K)
    (hf : denseCertificatePolynomial f = F) (b : Fin (n+1)) (a : DensePivotCancel.Rows K (n+1) r) :
    (β).equivFun.symm (DensePivotCancel.reveal (numerator hn f D.zeta b a)) =
      (β) ⟨1,hn⟩ * ((β).equivFun.symm
        (DensePivotCancel.reveal (DenseOrbitStage.deckRows (D.zeta^b.val) a))) := by
  apply (β).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change denseCertificatePolynomial (denseAffineFoldColumn f
    (DenseOrbitStage.deckRows (D.zeta^b.val) a) ⟨1,hn⟩ j) = _
  rw [denseAffineFoldColumn_repr D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,
    ← DenseOrbitStage.read_value D hs hq]
  rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
set_option maxHeartbeats 1500000 in
/-- Numeric common fractions use QFg, not polynomial division or
a new denominator chosen for each column. -/
theorem packet_value (hn : 1 < Q) (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K)
    (t : DensePivotRun.State K Q r) (b i : J) :
    denseMarkedBranchValue (F := F) (packet hn f D.zeta (commonDen f g Q) t b i) =
      complementaryNormColumn D (denseCertificatePolynomial g) b
        ((β).equivFun.symm (DensePivotIdeal.bankColumn t i)) := by
  let a := DensePivotRun.unpack t.bank[i]
  have read : DensePivotIdeal.bankColumn t i = DensePivotCancel.reveal a := rfl
  have H := fold_value D hs hq hn f hf b a
  have he : coverNumerator F Q (DensePivotCancel.reveal (numerator hn f D.zeta b a)) =
      emb ((β).equivFun.symm (DensePivotCancel.reveal (numerator hn f D.zeta b a))) := by
    rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree]
    exact congrArg (coverNumerator F Q) ((β).equivFun.apply_symm_apply _).symm
  have hv : emb ((β) (⟨1,hn⟩ : J)) = Y := by
    rw [affineMonomialBasis_value]
    simp
    rfl
  have hd : coverPolynomial F Q (denseCertificatePolynomial (commonDen f g Q)) =
      Y * complementaryNormDen (F := F) (n := n) (denseCertificatePolynomial g) := by
    rw [commonDen_exact,hf]
    let m : A →+* L := (AdjoinRoot.of (coverKummerPolynomial F Q)).comp (algebraMap A (RatFunc K))
    change m (C (((n+1 : ℕ) : K)) * (F * denseCertificatePolynomial g)) = _
    rw [map_mul m,map_mul m,
      show m F = Y^(n+1) from (coverBranchCoordinate_pow (F := F) (q := (n+1))).symm,
      complementaryNormDen,issuedMergeDifferent]
    have hc : m (C (((n+1 : ℕ) : K))) = algebraMap K L (((n+1 : ℕ) : K)) := by
      change algebraMap A L (C (((n+1 : ℕ) : K))) = _
      exact (IsScalarTower.algebraMap_apply K A L (((n+1 : ℕ) : K))).symm
    rw [hc,pow_succ,show m (denseCertificatePolynomial g) = coverPolynomial F Q (denseCertificatePolynomial g) from rfl]
    ring
  have hY := coverBranchCoordinate_ne_zero (q := Q) D.monic
  change coverNumerator F Q (DensePivotCancel.reveal (numerator hn f D.zeta b a)) /
    coverPolynomial F Q (denseCertificatePolynomial (commonDen f g Q)) = _
  rw [he,H,map_mul emb,hv,deck_power_value D hs hq,hd,read,complementaryNormColumn]
  rw [mul_div_mul_left _ _ hY]

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
    [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
include hq in
theorem packet_den_nonzero (hn : 1 < Q) (f : Fin s → K)
    (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K) (hg : denseCertificatePolynomial g ≠ 0)
    (t : DensePivotRun.State K Q r) (b i : J) :
    denseCertificatePolynomial (packet hn f D.zeta (commonDen f g Q) t b i).den ≠ 0 := by
  change denseCertificatePolynomial (commonDen f g Q) ≠ 0
  rw [commonDen_exact,hf]
  exact mul_ne_zero ((_root_.map_ne_zero C).mpr hq) (mul_ne_zero D.monic.ne_zero hg)

set_option maxHeartbeats 1500000 in
/-- Every acquired packet uses the exact carried grade; its signed
finite order fits follow from its actual prefix membership, even
for the original seed where no pivot ordering is needed. -/
theorem build_exact (hn : 1 < Q) (hsplit : F.Splits)
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K) (hg : denseCertificatePolynomial g ≠ 0)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (hw : ∀ i, w i ≤ maxShift) (I : Ideal B) (W : WType)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (denseCertificatePolynomial g)) (basePolynomial_map_ne_zero hg)))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) :
    ∃ cols, build hn f g D.zeta a w maxShift = some cols ∧
      (∀ i b, denseCertificatePolynomial (cols i b).den =
        C (((n+1 : ℕ) : K)) * (F * denseCertificatePolynomial g)) ∧
      (∀ i b, denseCertificatePolynomial (cols i b).den ≠ 0) ∧
      (∀ i b, denseMarkedBranchValue (F := F) (cols i b) = 0 ∨
        ∀ p : P, normFiniteRequirement D W hs b.val p ≤
          ord (denseMarkedBranchValue (F := F) (cols i b)) p) := by
  classical
  have H (b : J) : ∃ t spare, DenseOrbitSlot.runPrefix f D.zeta a w maxShift (grade b) = .done t spare ∧
      DenseOrbitPrefix.bankSpan D hs hq t = (carriedNormPrefixIdeal D I (Q-b.val)).restrictScalars A := by
    obtain ⟨t,spare,ht,hspan,_⟩ := DenseOrbitPrefix.run_exact D hs hq f hf a w maxShift hw I W hI hW ha (grade b)
    refine ⟨t,spare,?_,?_⟩
    · rw [DenseOrbitSlot.prefix_exact,DenseOrbitCursor.prefix_exact (by omega),ht]
    · rwa [grade_succ b] at hspan
  choose t spare ht hb using H
  let den := commonDen f g Q
  let p (b : J) := Vector.ofFn (packet hn f D.zeta den (t b) b)
  have Hp (b : J) : gradePackets hn f D.zeta den a w maxShift b = some (p b) := by
    unfold gradePackets
    rw [ht]
  let cols := fun (i b : J) => packet hn f D.zeta den (t b) b i
  have Hbuild : build hn f g D.zeta a w maxShift = some cols := by
    unfold build
    rw [collect_exact _ p Hp]
    congr 1
    funext i b
    simp [p,cols]
  refine ⟨cols,Hbuild,?_,?_,?_⟩
  · intro i b
    change denseCertificatePolynomial (commonDen f g Q) = _
    rw [commonDen_exact,hf]
  · intro i b
    exact packet_den_nonzero D hq hn f hf g hg (t b) b i
  · intro i b
    let x := (β).equivFun.symm (DensePivotIdeal.bankColumn (t b) i)
    have hx : x ∈ (carriedNormPrefixIdeal D I (Q-b.val)).restrictScalars A := by
      rw [← hb b]
      exact Submodule.subset_span (Set.mem_range_self i)
    apply (complementaryNormFinite_exact D hs hq hsplit I W hI hW
      _ hg hgDiv b _).mpr
    exact ⟨x,hx,packet_value D hs hq hn f hf g (t b) b i⟩

set_option maxHeartbeats 1600000 in
theorem buildTable_exact {T : Type} (hn : 1 < Q) (hsplit : F.Splits)
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K) (hg : denseCertificatePolynomial g ≠ 0)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (hw : ∀ i, w i ≤ maxShift) (I : Ideal B) (W : WType)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (denseCertificatePolynomial g)) (basePolynomial_map_ne_zero hg)))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (hp : (n+1).Prime) (ho : Odd Q) (tp : T → K) (ht : ∀ j, F.IsRoot (tp j))
    (wt : T → ℤ) (hwt : ∀ j, wt j = W (.inl (markedAffineCenter hs (tp j) (ht j)))) :
    ∃ cols, build hn f g D.zeta a w maxShift = some cols ∧
      buildTable hn f g D.zeta a w maxShift tp wt = some (denseRootFreeBranchResidues f tp wt D.zeta cols) ∧
      ∀ j sb i,
        let _ : Fact (Irreducible (branchLocalEquation F Q (tp j))) :=
          ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
        let Ymark := AdjoinRoot.root (branchLocalEquation F Q (tp j))
        denseRootFreeBranchResidues f tp wt D.zeta cols j sb i =
          some ((branchNormalizedCoeff F Q (tp j) D.zeta D.zeta_pow_eq_one
            (Ymark^(wt j)) (fun b => denseMarkedBranchValue (F := F) (cols i b)) sb.1 sb.2).coeff 0) := by
  obtain ⟨cols,hcols,_,hden,hfit⟩ := build_exact D hs hq hn hsplit f hf g hg a w maxShift hw I W hI hW hgDiv ha
  refine ⟨cols,hcols,?_,?_⟩
  · simp [buildTable,hcols]
  · intro j sb i
    dsimp only
    rw [funext hwt]
    exact denseRootFreeBranchResidues_auth D hs f hf W hp ho tp ht
      (fun i b => denseMarkedBranchValue (F := F) (cols i b)) cols
      (fun _ _ => rfl) hden hfit j sb i

end
end PrimeFieldFactorization.RiemannRoch.DenseComplementaryPacket
