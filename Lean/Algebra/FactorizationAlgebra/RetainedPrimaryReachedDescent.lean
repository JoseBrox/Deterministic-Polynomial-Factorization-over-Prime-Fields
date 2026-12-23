module

public import FactorizationAlgebra.RetainedPrimaryReachedDrive
public import FactorizationAlgebra.RetainedReachedWindowNorm
public import FactorizationAlgebra.RetainedReachedFixedDividend
public import FactorizationAlgebra.RetainedReachedOrbitFromFinite
public import FactorizationAlgebra.RetainedScalarInfinityTransfer
public import FactorizationAlgebra.RetainedCoprimeAuxNorm

/-! Supply the norm field of a reached-owner receipt by descending
the same literal normalized target from a compatible auxiliary field.
The auxiliary dividend, its fixed/live proof, and its orbit identity
remain explicit. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedDescent
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar)
open FinishedFieldHandoff (Finished mapWord)
open PrimaryReachedDrive (Issued Returned)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} [Fact p.Prime] [Algebra (ZMod p) K₀]
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local notation "Kb" => RatFunc K
local notation "φ" => denseCertificatePolynomial

local instance primaryDescentNextDecEq : DecidableEq K := Classical.decEq _
local instance primaryDescentFintype : Fintype K :=
  let : Finite K := Nat.finite_of_card_ne_zero (by
    change Nat.card (PrimaryCoefficientHandoff.Window p Q (ell+1) T.omega) ≠ 0
    rw [PrimaryBinomialField.card_at T.prime]
    exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne')
  Fintype.ofFinite K

variable {E : Type} [Field E] [Finite E] [DecidableEq E]
variable [Algebra (ZMod p) E] [Algebra (Next T) E] [IsScalarTower (ZMod p) (Next T) E]
variable {F : (Next T)[X]} {d u s m : ℕ}
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F Q
local notation "L'" => CoverFunctionField F' Q
local notation "V'" => SplitCoverDivisor F' Q

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (Next T) E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))]

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)
variable (D' : SplitKummerInfinityData (F.map (algebraMap (Next T) E)) (n+1) d)
variable (hq' : ((n+1 : ℕ) : E) ≠ 0)
local notation "divisor'" => coverPrincipalFinsupp D'
local notation "lam'" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D'))
local notation "sigma'" => coverKummerGenerator F' Q D'.zeta D'.zeta_pow_eq_one
local notation "G'" target => algebraMap E[X] (RatFunc E) (φ (mapWord e target))

omit [Fact (Nat.Prime p)] [Algebra (ZMod p) K₀] [Field E] [Finite E] [DecidableEq E]
  [Algebra (ZMod p) E] [Algebra (Next T) E] [IsScalarTower (ZMod p) (Next T) E]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (Next T) E)) (n+1)))]
  [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))]
  [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))] in
/-- The selected formula and its nonvanishing cofactor come from
one literal issued receipt, for both auxiliary existence and descent. -/
theorem issued_shape (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp) :
    let t := scalar T b.selected
    let j := I.geom.map (scalar T)
    j.eval t ≠ 0 ∧ φ I.target = C (F.derivative.eval t ^ b.r / j.eval t) * j * (X-C t)^b.r := by
  refine ⟨?_,ReachedScalarAuth.issued_formula T b hf I.geom I.target I.normalizedTarget⟩
  rw [eval_map_apply]
  exact (_root_.map_ne_zero (scalar T)).mpr I.geometry.offmark

omit [Fact (Nat.Prime p)] [Algebra (ZMod p) K₀] [Finite E] [DecidableEq E]
  [Algebra (ZMod p) E] [IsScalarTower (ZMod p) (Next T) E]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (Next T) E)) (n+1)))]
  [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))]
  [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))] in
/-- The selected regular residue for the actual issued target and the
same coefficient inclusion, derived before any descent call. -/
theorem issued_regular (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp) :
    let N := branchNormUnitPart (F') (G' I.target) (b.r : ℤ)
    N.denom.eval (e (scalar T b.selected)) ≠ 0 ∧
      N.num.eval (e (scalar T b.selected)) / N.denom.eval (e (scalar T b.selected)) = 1 := by
  obtain ⟨hj,hTarget⟩ := issued_shape T D hs hq b hf W tp I
  exact ReachedWindowNorm.mapped_formula_regular e I.target hs (scalar T b.selected) ht b.r
    (I.geom.map (scalar T)) hj hTarget

omit [Fact (Nat.Prime p)] [Algebra (ZMod p) K₀] [Field E] [Finite E] [DecidableEq E]
  [Algebra (ZMod p) E] [Algebra (Next T) E] [IsScalarTower (ZMod p) (Next T) E]
  [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (Next T) E)) (n+1)))]
  [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))]
  [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (Next T) E)) (n+1))] in
/-- A proof-side auxiliary witness for the actual emitted target
and physical selected mark. It uses the literal coefficient field
and the image of the same deck scalar. In particular no second
read, new target word, or new choice of marked label is required. -/
theorem exists_issued_aux (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp) :
    ReachedWindowNorm.NormalizedAux F Q d D.zeta I.out.ready.selected I.target b.r := by
  rw [I.selected]
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  obtain ⟨hj,hTarget⟩ := issued_shape T D hs hq b hf W tp I
  exact ReachedWindowNorm.exists_normalized_formula D.monic hs D.degree_eq T.odd D.zeta
    (splitInfinity_primitive D) (scalar T b.selected) ht I.target b.r (I.geom.map (scalar T)) hj hTarget

/-- The literal next-level receipt gets precisely its missing norm
field. The corrected norm word is for the issued target itself;
all other fields of the receipt are the old issued fields. -/
theorem returned_of_descent (hd : 0 < d) (hell : 2 ≤ ell+1)
    (hRank : Module.finrank (ZMod p) K₀ = orderOf ((p : ℕ) : ZMod Q))
    (P : (ZMod p)[X]) (hBase : P.map (algebraMap (ZMod p) K) = F) (hsp : P.Splits)
    (hz : e D.zeta = D'.zeta)
    (b : Finished (Old T) Q u s) (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp)
    (U : V') (hU : DivisorFrobenius.action D' hq' (Separable.squarefree hs.map) U = U)
    (hLive : MountedOwnerLive.LiveAt D' (terminalInfinitySeed D') (ell+1-2) U)
    (a auxOrbit : L'ˣ)
    (ha : Algebra.norm (RatFunc E) (a : L') = (G' I.target))
    (hb : (auxOrbit : L') = algebraMap (RatFunc E) L' (G' I.target))
    (hOrbit : postNormPrefix D' U Q = divisor' auxOrbit) :
    ∃ (R : Returned T D hs hq b W tp) (x : IssuedLevelPair.numerator D' (ell+1)) (v : L'ˣ) (aK : Lˣ),
      R.toIssued = I ∧
      U = lam' x.val.1 + divisor' a ∧
      FixedCoverCoordinates.coverMap (E := E) F Q (aK : L) = (a : L') * (v : L') / sigma' (v : L') ∧
      Algebra.norm Kb (aK : L) = algebraMap K[X] Kb (φ R.target) := by
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  have hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q (ell+1) :=
    PrimaryBinomialField.window_finrank hRank (ell+1) T.omega
  have hReg := issued_regular (E := E) T D hs hq b hf ht W tp I
  obtain ⟨x,v,aK,hEdge,hCorrect,hNorm⟩ :=
    ReachedWindowNorm.descend_normalized D' P hBase hsp D.zeta hz hs (scalar T b.selected) ht hq'
      hd T.odd (ell+1) hell hsize I.target b.r hReg U hU hLive a auxOrbit ha hb hOrbit
  exact ⟨⟨I,⟨aK,hNorm⟩⟩,x,v,aK,rfl,hEdge,hCorrect,hNorm⟩

/-- Use the authenticated finite ideal of the actual auxiliary
dividend rather than taking an independent Frobenius fixedness input.
The same issued target, compatible live witness and orbit word are
consumed by the unchanged descent. -/
theorem returned_of_mapped_dividend (hd : 0 < d) (hell : 2 ≤ ell+1)
    (hRank : Module.finrank (ZMod p) K₀ = orderOf ((p : ℕ) : ZMod Q))
    (P : (ZMod p)[X]) (hBase : P.map (algebraMap (ZMod p) K) = F) (hsp : P.Splits)
    (hz : e D.zeta = D'.zeta)
    (b : Finished (Old T) Q u s) (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp)
    (U : V') (hEff : ∀ a : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F' Q), 0 ≤ U (.inl a))
    (hMapped : effectiveAffineIdeal (roundedOrbitExponents U) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).map
        (AffineFieldExtension.affineMap e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
          D'.zeta (splitInfinity_primitive D') hq' hs.map.squarefree))
    (hLive : MountedOwnerLive.LiveAt D' (terminalInfinitySeed D') (ell+1-2) U)
    (a auxOrbit : L'ˣ)
    (ha : Algebra.norm (RatFunc E) (a : L') = (G' I.target))
    (hb : (auxOrbit : L') = algebraMap (RatFunc E) L' (G' I.target))
    (hOrbit : postNormPrefix D' U Q = divisor' auxOrbit) :
    ∃ (R : Returned T D hs hq b W tp), R.toIssued = I := by
  have hU := ReachedFixedDividend.of_mapped_ideal D' hs.map hq' D hs hq hz
    (effectiveAffineIdeal (roundedOrbitExponents W)) U hEff hMapped
  obtain ⟨R,_,_,_,hI,_,_,_⟩ := returned_of_descent T D hs hq D' hq' hd hell hRank
    P hBase hsp hz b hf ht W tp I U hU hLive a auxOrbit ha hb hOrbit
  exact ⟨R,hI⟩

/-- The actual descent now needs only the supplied finite orbit
identity of the same degree-zero auxiliary dividend. The base unit
is the very issued normalized polynomial, not a second choice. -/
theorem returned_of_finite_orbit (hd : 0 < d) (hell : 2 ≤ ell+1)
    (hRank : Module.finrank (ZMod p) K₀ = orderOf ((p : ℕ) : ZMod Q))
    (P : (ZMod p)[X]) (hBase : P.map (algebraMap (ZMod p) K) = F) (hsp : P.Splits)
    (hz : e D.zeta = D'.zeta)
    (b : Finished (Old T) Q u s) (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp)
    (U : V') (hDegree : splitCoverDivisorDegree U = 0)
    (hEff : ∀ a : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F' Q), 0 ≤ U (.inl a))
    (hMapped : effectiveAffineIdeal (roundedOrbitExponents U) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).map
        (AffineFieldExtension.affineMap e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
          D'.zeta (splitInfinity_primitive D') hq' hs.map.squarefree))
    (hLive : MountedOwnerLive.LiveAt D' (terminalInfinitySeed D') (ell+1-2) U)
    (a : L'ˣ)
    (ha : Algebra.norm (RatFunc E) (a : L') = (G' I.target))
    (hFinite : ∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F' Q),
      postNormPrefix D' U Q (.inl p) =
        coverAffinePrincipalCoeff F' Q (coverPolynomial F' Q (φ (mapWord e I.target))) p) :
    ∃ (R : Returned T D hs hq b W tp), R.toIssued = I := by
  let g := φ (mapWord e I.target)
  have hg : g ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr a.ne_zero) (by rw [ha,show φ (mapWord e I.target) = g from rfl,h,map_zero])
  let auxOrbit := Units.mk0 (coverPolynomial F' Q g) (basePolynomial_map_ne_zero hg)
  have hOrbit : postNormPrefix D' U Q = divisor' auxOrbit :=
    ReachedOrbitFromFinite.of_finite D' U hDegree g hg hFinite
  exact returned_of_mapped_dividend T D hs hq D' hq' hd hell hRank
    P hBase hsp hz b hf ht W tp I U hEff hMapped hLive a auxOrbit ha rfl hOrbit

section Canonical

open ReachedWindowNorm (AuxChart)

/-- Geometry for this particular auxiliary chart and the same old
live unit. The finite divisor of its coefficient image is supplied,
not a new auxiliary LiveAt witness. -/
def AuxiliaryGeometry {w : ℕ} (W : SplitCoverDivisor F Q) (target : DenseMaskRow K w)
    (oldLiveUnit : Lˣ) (A : AuxChart F Q d D.zeta) : Prop := by
  let _ := A.irreducibleFact
  let _ := A.coverFiniteDim
  let _ := A.coverGalois
  let f := algebraMap K A.E
  let g := φ (mapWord f target)
  let lamAux := principalLambda (coverPrincipalFinsuppDeck A.data).toAddMonoidHom
  let c := Units.map (FixedCoverCoordinates.coverMap (E := A.E) F Q).toMonoidHom oldLiveUnit
  exact ∃ U : SplitCoverDivisor A.polynomial Q, splitCoverDivisorDegree U = 0 ∧
    (∀ a : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral A.polynomial Q), 0 ≤ U (.inl a)) ∧
    effectiveAffineIdeal (roundedOrbitExponents U) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).map
        (AffineFieldExtension.affineMap f F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
          A.data.zeta (splitInfinity_primitive A.data) A.tame hs.map.squarefree) ∧
    (∃ shift : ℤ, ∀ i : Fin Q, U (.inr i) = W (.inr i) + shift) ∧
    (∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral A.polynomial Q),
      coverPrincipalFinsupp A.data c (.inl p) =
        (lamAux^[((ell+1-2)+1)] U - terminalInfinitySeed A.data) (.inl p)) ∧
    (∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral A.polynomial Q),
      postNormPrefix A.data U Q (.inl p) =
        coverAffinePrincipalCoeff A.polynomial Q (coverPolynomial A.polynomial Q g) p)

/-- The chart that can be supplied with geometry is selected once
from the actual issued normalized target and physical mark. -/
def issuedAuxChart (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp) :
    AuxChart F Q d D.zeta :=
  AuxChart.choose (exists_issued_aux T D hs hq b hf ht W tp I)

set_option maxHeartbeats 1500000 in
/-- The issued chart receives the original live unit and its actual
finite divisor equality after coefficient extension. Matched signed
sheets complete its LiveAt equality, while the independent normalized
norm proof and the one exact issued target are unchanged. -/
theorem returned_of_canonical_aux (hd : 0 < d) (hell : 2 ≤ ell+1)
    (hRank : Module.finrank (ZMod p) K₀ = orderOf ((p : ℕ) : ZMod Q))
    (P : (ZMod p)[X]) (hBase : P.map (algebraMap (ZMod p) K) = F) (hsp : P.Splits)
    (b : Finished (Old T) Q u s) (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp)
    (oldLiveUnit : Lˣ)
    (hOld : coverPrincipalFinsupp D oldLiveUnit =
      (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[((ell+1-2)+1)] W -
        terminalInfinitySeed D)
    (hGeom : AuxiliaryGeometry T D hs hq W I.target oldLiveUnit (issuedAuxChart T D hs hq b hf ht W tp I)) :
    ∃ (R : Returned T D hs hq b W tp), R.toIssued = I := by
  classical
  let A := issuedAuxChart T D hs hq b hf ht W tp I
  let _ : FiniteDimensional K A.E := A.finiteDim
  let _ : Finite A.E := Module.finite_of_finite (R := K)
  let _ : Algebra (ZMod p) A.E := ZMod.algebraOfModule p A.E
  let _ : IsScalarTower (ZMod p) K A.E := ZMod.instIsScalarTower p K A.E
  let _ := A.irreducibleFact
  let _ := A.coverFiniteDim
  let _ := A.coverGalois
  have hn : A.HasNorm I.out.ready.selected I.target b.r :=
    AuxChart.choose_hasNorm (exists_issued_aux T D hs hq b hf ht W tp I)
  obtain ⟨_,a,_,ha,_,_,_,_,_⟩ := hn
  obtain ⟨U,hDeg,hEff,hMap,⟨shift,hSheets⟩,hLiveFinite,hFinite⟩ := hGeom
  have hLive : MountedOwnerLive.LiveAt A.data (terminalInfinitySeed A.data) (ell+1-2) U :=
    ⟨Units.map (FixedCoverCoordinates.coverMap (E := A.E) F Q).toMonoidHom oldLiveUnit,
      ScalarInfinityTransfer.live_divisor_of_finite D A.data A.tame A.deckScalar.symm
        (ell+1-2) W U oldLiveUnit hOld
        (ScalarInfinityTransfer.shifted_sheet_iterates D A.data W U shift hSheets (ell+1-2))
        hLiveFinite⟩
  exact returned_of_finite_orbit (E := A.E) T D hs hq A.data A.tame hd hell hRank
    P hBase hsp A.deckScalar.symm b hf ht W tp I U hDeg hEff hMap hLive a ha hFinite

omit [Fact (Nat.Prime p)] [Algebra (ZMod p) K₀] in
/-- If the exact chosen auxiliary field has coefficient degree
coprime to the cover degree, no auxiliary geometry receipt is
needed. The coprimality is explicitly tested by this proof hypothesis;
the generic auxiliary existence theorem does not ensure it. -/
theorem returned_of_coprime_aux
    (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → K) (I : Issued T D hs hq b W tp)
    (hCoprime : (Module.finrank K (issuedAuxChart T D hs hq b hf ht W tp I).E).Coprime Q) :
    ∃ (R : Returned T D hs hq b W tp), R.toIssued = I := by
  let A := issuedAuxChart T D hs hq b hf ht W tp I
  let _ : FiniteDimensional K A.E := A.finiteDim
  let _ : Finite A.E := Module.finite_of_finite (R := K)
  let _ := A.irreducibleFact
  have hn : A.HasNorm I.out.ready.selected I.target b.r :=
    AuxChart.choose_hasNorm (exists_issued_aux T D hs hq b hf ht W tp I)
  obtain ⟨_,a,_,ha,_,_,_,_,_⟩ := hn
  let g := φ I.target
  have ha' : Algebra.norm (RatFunc A.E) (a : CoverFunctionField A.polynomial Q) =
      algebraMap A.E[X] (RatFunc A.E) (g.map (algebraMap K A.E)) := by
    exact ha.trans (congrArg (algebraMap A.E[X] (RatFunc A.E))
      (FinishedFieldHandoff.word_polynomial (algebraMap K A.E) I.target))
  obtain ⟨v,hv⟩ := CoprimeAuxNorm.norm_of_coprime D.zeta (splitInfinity_primitive D) g a ha' hCoprime
  exact ⟨⟨I,⟨v,hv⟩⟩,rfl⟩

end Canonical

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedDescent
