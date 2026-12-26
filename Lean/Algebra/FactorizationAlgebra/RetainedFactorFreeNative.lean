module

public import FactorizationAlgebra.RetainedFactorFreeSelected
public import FactorizationAlgebra.RetainedPreparedPrimeField

/-! Continue the actual factor-free selected dense fraction: regularize
once, use precisely those rows for the scalar and phase, and reuse the
existing native splitter for both tags. The dense selected packet is
executable upstream; this continuation uses the existing noncomputable
Mathlib sparse-polynomial operations, and makes no execution-cost claim. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {F : K[X]} {q d v : ℕ}

section Runtime
variable [NeZero q]

/-- No second retained solve or correction circuit: take the literal dense
selected packet directly to weighted regularization. Early splits skip the
scalar and the label convolution. -/
noncomputable def callFactorFreeCorrectionAtCard (cardK : ℕ) (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (masks : Fin q → MarkAlgebra F) (a : AffineSupportFractionPacket K q) :
    Option (PreparedScalarS2Reply F q) :=
  let p := a.rows
  if p.num ≠ 0 ∧ p.den ≠ 0 then
    (branchWeightedRegularOrSplit F q p.num p.den).bind fun
      | .split g c => some (.inl (g,c))
      | .regular A B => (port.run (retainedNormFromRegularRowsAtCard F q cardK hm A B)).map fun γ =>
        .inr (γ, ramificationLabelTest masks
          (branchS2PhaseMaskAtCard F q cardK ζ (branchS2NormalizedAtCard F cardK γ A B)))
  else none

noncomputable def callFactorFreeCorrection (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (masks : Fin q → MarkAlgebra F) (a : AffineSupportFractionPacket K q) :
    Option (PreparedScalarS2Reply F q) :=
  callFactorFreeCorrectionAtCard (Fintype.card K) hm port ζ masks a

/-- Keep the selected index and original returned rows, even when the
unverified downstream data causes no scalar reply. -/
noncomputable def callFactorFreeRetainedScalar (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : F.Monic)
    (port : RetainedScalarRootPort K q) (masks : ℕ → Fin q → MarkAlgebra F) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedScalarS2Reply F q)) :=
  (runFactorFreeRetainedCorrection d ζ f A N).map fun (t,a) =>
    (t,a,callFactorFreeCorrection hm port ζ (masks t) a)

end Runtime

noncomputable section

variable [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "V" => SplitCoverDivisor F q

/-- Used only in proofs: the checked circuit law accepts an already assembled
fraction by putting 1 in both unused slots. -/
private def rowsAsCorrection (a : AffineSupportFractionPacket K q) :
    RetainedCorrectionRows K := ⟨a.rows,⟨1,1⟩,⟨1,1⟩⟩

omit [Fintype K] [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rowsAsCorrection_rows (a : AffineSupportFractionPacket K q) :
    retainedCircuitRows F q (rowsAsCorrection a) = a.rows := by
  have fixed (p : K[X][X]) (hp : p.natDegree < q) : correctionReduce F q p = p := by
    apply (modByMonic_eq_self_iff (monic_X_pow_sub_C _ (NeZero.ne q))).mpr
    apply degree_lt_degree
    rw [show (equation F q).natDegree = q from natDegree_X_pow_sub_C F]
    exact hp
  have h1 : correctionReduce F q (1 : K[X][X]) = 1 :=
    fixed 1 (by simpa only [natDegree_one] using NeZero.pos q)
  have hn := fixed a.rows.num (denseAffineRawPolynomial_natDegree_lt a.num (NeZero.pos q))
  have hd := fixed a.rows.den (denseAffineRawPolynomial_natDegree_lt a.den (NeZero.pos q))
  simpa only [retainedCircuitRows,rowsAsCorrection,one_mul,h1,mul_one] using
    (show (⟨correctionReduce F q a.rows.num,correctionReduce F q a.rows.den⟩ :
      CorrectionRows K) = a.rows from by rw [hn,hd])

omit [Fintype K] [DecidableEq K] [NeZero q]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem rowsAsCorrection_value (a : AffineSupportFractionPacket K q) :
    retainedCorrectionValue F q (rowsAsCorrection a) = correctionRowValue F q a.rows := by
  have h1 : branchCoverMk F q (1 : K[X][X]) = 1 :=
    map_one ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q)))
  simp [retainedCorrectionValue,rowsAsCorrection,correctionRowValue,h1]

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem factorFreeCorrection_join (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (masks : Fin q → MarkAlgebra F) (a : AffineSupportFractionPacket K q) :
    match prepareRetainedNormRoot F q hm port (rowsAsCorrection a) with
    | none => callFactorFreeCorrection hm port ζ masks a = none
    | some (.inl x) => callFactorFreeCorrection hm port ζ masks a = some (.inl x)
    | some (.inr (_,γ)) => callFactorFreeCorrection hm port ζ masks a =
        (callRetainedCircuitS2 F q ζ γ masks (some (rowsAsCorrection a))).map
          (Sum.map id (fun M => (γ,M))) := by
  unfold prepareRetainedNormRoot callFactorFreeCorrection callFactorFreeCorrectionAtCard
  rw [rowsAsCorrection_rows]
  by_cases hg : a.rows.num ≠ 0 ∧ a.rows.den ≠ 0
  · rw [ite_eq_left hg, ite_eq_left hg]
    have go (x : K) : callRetainedCircuitS2 F q ζ x masks (some (rowsAsCorrection a)) =
        callBranchS2 F q ζ x masks a.rows.num a.rows.den := by
      unfold callRetainedCircuitS2
      rw [Option.bind_some, rowsAsCorrection_rows, ite_eq_left hg]
    cases hout : branchWeightedRegularOrSplit F q a.rows.num a.rows.den with
    | none => rfl
    | some out =>
      cases out with
      | split g c => rfl
      | regular A B =>
        simp only [retainedNormFromRegularRows]
        cases hγ : port.run (retainedNormFromRegularRowsAtCard F q (Fintype.card K) hm A B) with
        | none => simp only [Option.bind_some,hγ,Option.map_none]
        | some γ =>
          simp only [Option.bind_some,hγ,Option.map_some,go,callBranchS2,hout,Sum.map_inr]
          rfl
  · simp only [ite_eq_right hg]

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

omit [Fintype K] [DecidableEq K] in
private theorem factorFreeFinite_of_divisor (Div W : V) (a : Lˣ)
    (hdiv : coverPrincipalFinsupp D a = lamD Div - W) (p : P) :
    coverAffinePrincipalCoeff F q (a : L) p =
      Div (.inl p) - Div (.inl (coverGaloisPlacePullback (A := K[X])
        (coverKummerGenerator F q D.zeta hz.pow_eq_one) p)) - W (.inl p) := by
  have H := congrArg (fun z : V => z (.inl p)) hdiv
  change coverAffinePrincipalCoeff F q (a : L) p = (lamD Div - W) (.inl p) at H
  rw [H, sub_apply, principalLambda, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_apply]
  change Div (.inl p) - (coverPrincipalFinsuppDeck D) Div (.inl p) - W (.inl p) = _
  rw [coverPrincipalFinsuppDeck_apply]
  rfl

include hz in
set_option maxHeartbeats 1500000 in
/-- Authenticate the scalar from the literal returned packet. The unit
embedding in the old circuit is proof-only, with both returned rows
literally unchanged, and the divisor is used to prove existence of a
root rather than supplied as a root certificate. -/
theorem callFactorFreeCorrection_norm
    (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (port : RetainedScalarRootPort K q) (masks : Fin q → MarkAlgebra F)
    (Div W : V) (hW : ∀ p : P, Sum.inl p ∉ W.support)
    (a : AffineSupportFractionPacket K q)
    (hn : branchCoverMk F q a.rows.num ≠ 0) (hd : branchCoverMk F q a.rows.den ≠ 0)
    (u : Lˣ) (hu : correctionRowValue F q a.rows = (u : L))
    (hdiv : coverPrincipalFinsupp D u = lamD Div - W) :
    (∃ g c, callFactorFreeCorrection D.monic port D.zeta masks a = some (.inl (g,c)) ∧
      ProperSplit F g c) ∨
    (∃ γ : K, γ ≠ 0 ∧ Algebra.norm (RatFunc K) (correctionRowValue F q a.rows) =
        coverConstant (γ ^ q) ∧
      callFactorFreeCorrection D.monic port D.zeta masks a =
        (callBranchS2 F q D.zeta γ masks a.rows.num a.rows.den).map
          (Sum.map id (fun M => (γ,M)))) := by
  let r := rowsAsCorrection a
  have hn' : (retainedCircuitRows F q r).num ≠ 0 := by
    rw [rowsAsCorrection_rows]
    intro h
    exact hn (by rw [h]; exact map_zero ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))))
  have hd' : (retainedCircuitRows F q r).den ≠ 0 := by
    rw [rowsAsCorrection_rows]
    intro h
    exact hd (by rw [h]; exact map_zero ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))))
  let Wred := W + coverPrincipalFinsupp D u
  have hWred (p : P) : Wred (.inl p) = W (.inl p) +
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p := by
    change W (.inl p) + coverAffinePrincipalCoeff F q (u : L) p = _
    change _ = _ + coverAffinePrincipalCoeff F q (correctionRowValue F q a.rows) p
    rw [hu]
  have hOne : correctionRowValue F q (⟨1,1⟩ : CorrectionRows K) = 1 := by
    have E : branchCoverMk F q (1 : K[X][X]) = 1 :=
      map_one ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q)))
    simp [correctionRowValue,E]
  have hOneCoeff (p : P) : coverAffinePrincipalCoeff F q (1 : L) p = 0 := by
    have H := congrArg (fun z : V => z (.inl p))
      (show coverPrincipalFinsupp D (1 : Lˣ) = 0 from
        congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D)))
    exact H
  have hZred (p : P) : (0 : V) (.inl p) = Div (.inl p) -
      Div (.inl (coverGaloisPlacePullback (A := K[X])
        (coverKummerGenerator F q D.zeta hz.pow_eq_one) p)) - Wred (.inl p) +
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p := by
    change (0 : V) (.inl p) = _ - _ - (W (.inl p) + coverAffinePrincipalCoeff F q (u : L) p) +
      coverAffinePrincipalCoeff F q (correctionRowValue F q (⟨1,1⟩ : CorrectionRows K)) p
    rw [hOne,hOneCoeff,factorFreeFinite_of_divisor D hz Div W u hdiv,zero_apply]
    abel
  have hSection (p : P) : coverAffinePrincipalCoeff F q
      (correctionRowValue F q r.sectionFunction) p = -(0 : V) (.inl p) := by
    change coverAffinePrincipalCoeff F q (correctionRowValue F q (⟨1,1⟩ : CorrectionRows K)) p = _
    rw [hOne,hOneCoeff,zero_apply,neg_zero]
  have H := prepareRetainedNormRoot_exact F q D.monic hs hsep hpos D.zeta hz
    port r hn' hd' Div W Wred 0 hW hWred hZred hSection
  have J := factorFreeCorrection_join D.monic port D.zeta masks a
  rcases H with ⟨g,c,hOut,hP⟩ | ⟨c,γ,hOut,_,hγ,_,hN,_⟩
  · change prepareRetainedNormRoot F q D.monic port (rowsAsCorrection a) =
      some (.inl (g,c)) at hOut
    rw [hOut] at J
    exact .inl ⟨g,c,J,hP⟩
  · change prepareRetainedNormRoot F q D.monic port (rowsAsCorrection a) =
      some (.inr (c,γ)) at hOut
    rw [hOut] at J
    rw [rowsAsCorrection_value] at hN
    change callFactorFreeCorrection D.monic port D.zeta masks a =
      (callRetainedCircuitS2 F q D.zeta γ masks (some r)).map _ at J
    rw [callRetainedCircuitS2,Option.bind_some,ite_eq_left (And.intro hn' hd'),
      rowsAsCorrection_rows] at J
    exact .inr ⟨γ,hγ,hN,J⟩

section Mixed
variable [Fact (Nat.Prime q)]

local notation "cnt" => F.natDegree
local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "Wt" => terminalInfinityDivisor (F := F) (q := q) cnt

/-- The facts used by native continuation, already established for the
same correction by the successful S2 observation. -/
structure RetainedCorrectionWitness (N : ℕ) (Div : ℕ → V) (Wlast : V)
    (s : ℕ) (a : AffineSupportFractionPacket K q) : Prop where
  legal : s < N
  original : ∃ b : Lˣ, correctionRowValue F q a.rows = (b : L) ∧
    coverPrincipalFinsupp D b = retainedPrincipalTarget D N Div Wlast s
  maximal : ∀ t, s < t → t < N → ¬ ∃ g : Lˣ,
    coverPrincipalFinsupp D g = retainedPrincipalTarget D N Div Wlast t

set_option maxHeartbeats 1500000 in
include hz in
/-- The selected factor-free row packet is returned with its scalar/masks.
If not early, at least one of its actual masks is mixed, using the
already checked terminal exclusion and absence of a later witness. -/
theorem callFactorFreeRetainedScalar_mixed_or_early
    (hq : (q : K) ≠ 0) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (port : RetainedScalarRootPort K q)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hchain : ∀ t, t+1 < cap → Div t = lamD (Div (t+1)) + coverPrincipalFinsupp D (reduce t))
    (hDegLast : splitCoverDivisorDegree (Div (cap-1)) = 0)
    (masks : ℕ → Fin q → MarkAlgebra F)
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A cap = some (s,a))
    (seen : RetainedCorrectionWitness D cap Div Wt s a)
    (hV : ∀ t (ht : F.IsRoot t) (j : Fin q),
      markSpecialization F t ht (masks s j) =
        if j.val = (branchS2DivisorCoeff F q hsep (Div s) t ht : ZMod q).val then 1 else 0) :
    let run := callFactorFreeRetainedScalar d D.zeta f A cap D.monic port masks
    (∃ g c, run = some (s,a,some (.inl (g,c))) ∧ ProperSplit F g c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra F) (k : Fin q) (t u : K)
        (ht : F.IsRoot t) (hu : F.IsRoot u),
      run = some (s,a,some (.inr (γ,M))) ∧ γ ≠ 0 ∧
      Algebra.norm (RatFunc K) (correctionRowValue F q a.rows) = coverConstant (γ ^ q) ∧
      markSpecialization F t ht (M k) = 1 ∧ markSpecialization F u hu (M k) = 0) := by
  dsimp only
  unfold callFactorFreeRetainedScalar
  rw [hout, Option.map_some]
  dsimp only
  obtain ⟨b,hb,hbdiv⟩ := seen.original
  have hn : branchCoverMk F q a.rows.num ≠ 0 := by
    intro H
    exact b.ne_zero (by rw [← hb,correctionRowValue,H,zero_div])
  have hd : branchCoverMk F q a.rows.den ≠ 0 := by
    intro H
    exact b.ne_zero (by rw [← hb,correctionRowValue,H,div_zero])
  let W := retainedInfinityAt D cnt s
  have hw : ∀ p : P, Sum.inl p ∉ W.support :=
    (retainedInfinityAntecedent_exact D cnt s).2.2.1
  have hdiv : coverPrincipalFinsupp D b = lamD (Div s) - W := hbdiv
  have hDeg : splitCoverDivisorDegree (Div s) = 0 := by
    by_cases hlt' : s+1 < cap
    · rw [hchain s hlt',map_add,splitCoverDegree_lambda,splitCoverDegree_principal,add_zero]
    · have hlast : s = cap-1 := by have := seen.legal; omega
      exact hlast ▸ hDegLast
  rcases callFactorFreeCorrection_norm D hz hs hsep hpos port (masks s)
      (Div s) W hw a hn hd b hb hdiv with ⟨g,c,hOut,hP⟩ | ⟨γ,hγ,hnorm,hjoin⟩
  · exact .inl ⟨g,c,by rw [hOut],hP⟩
  let r := rowsAsCorrection a
  have hn' : (retainedCircuitRows F q r).num ≠ 0 := by
    rw [rowsAsCorrection_rows]
    intro h
    exact hn (by rw [h]; exact map_zero ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))))
  have hd' : (retainedCircuitRows F q r).den ≠ 0 := by
    rw [rowsAsCorrection_rows]
    intro h
    exact hd (by rw [h]; exact map_zero ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))))
  have hcall : callRetainedCircuitS2 F q D.zeta γ (masks s) (some r) =
      callBranchS2 F q D.zeta γ (masks s) a.rows.num a.rows.den := by
    rw [callRetainedCircuitS2,Option.bind_some,ite_eq_left (And.intro hn' hd'),
      rowsAsCorrection_rows]
  have H := callRetainedCircuitS2_terminal_invariant D cnt s D.monic hs hsep hpos γ hz r hn' hd'
    (Div s) ⟨b,(rowsAsCorrection_value a).trans hb,hdiv⟩ hDeg
    (by change Algebra.norm (RatFunc K) (retainedCorrectionValue F q (rowsAsCorrection a)) = _
        rw [rowsAsCorrection_value]; exact hnorm) (masks s) hV
  rcases H with ⟨g,c,hOut,hP⟩ | ⟨M,u,hOut,_,_,hE,_,hlabel⟩
  · rw [hcall] at hOut
    refine .inl ⟨g,c,?_,hP⟩
    rw [hjoin,hOut]
    rfl
  · let E := Div s - coverPrincipalFinsupp D u - retainedInfinityAntecedent D cnt s
    let marks := {t : K // F.IsRoot t}
    let label (i : marks) : ZMod q := E (.inl (markedAffineCenter hsep i.val i.property))
    have hne : ∃ i j : marks, label i ≠ label j := by
      by_contra! h
      have Hn := retainedLast_uniform_impossible D hq hs hsep hpos Div reduce s seen.legal
        hchain hDeg seen.maximal u hE
      by_cases hp : Nonempty marks
      · obtain ⟨i⟩ := hp
        exact Hn (label i) (fun t ht => h ⟨t,ht⟩ i)
      · exact Hn 0 (fun t ht => (hp ⟨⟨t,ht⟩⟩).elim)
    obtain ⟨i,j,hij⟩ := hne
    let k : Fin q := ⟨(label i).val,ZMod.val_lt _⟩
    have hi : markSpecialization F i.val i.property (M k) = 1 := by
      rw [hlabel]
      exact ite_eq_left rfl
    have hj : markSpecialization F j.val j.property (M k) = 0 := by
      rw [hlabel]
      apply ite_eq_right
      exact fun he => hij (ZMod.val_injective q he)
    rw [hcall] at hOut
    refine .inr ⟨γ,M,k,i.val,j.val,i.property,j.property,?_,hγ,hnorm,hi,hj⟩
    rw [hjoin,hOut]
    rfl

end Mixed

end

section PrimeField
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) [NeZero q]
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "L" => CoverFunctionField HF q
local notation "V" => SplitCoverDivisor HF q

/-- Apply the existing mask splitter and both-tag native reader to the
same scalar reply, retaining the original selected index and packet.
There is no second regularization, solver, mask scan, gcd or quotient. -/
noncomputable def callFactorFreeRetainedPrimeField (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : h.Monic)
    (port : RetainedScalarRootPort K q) (masks : ℕ → Fin q → MarkAlgebra HF)
    (R : PrimeFieldScalarReader (K := K) p) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedPrimeFieldReply K p q)) :=
  (callFactorFreeRetainedScalar d ζ f A N (hm.map φ) port masks).map fun (t,a,reply) =>
    (t,a,(reply.bind (finishPreparedScalarS2 (hm.map φ))).map (readPreparedPrimeFieldReply p h R))

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [Fact (Nat.Prime q)]

local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree HF) q)
local notation "Wt" => terminalInfinityDivisor (F := HF) (q := q) (Polynomial.natDegree HF)

set_option maxHeartbeats 1500000 in
/-- Both tags yield a literal native proper split from the same
factor-free selected row packet. In the regular tag the scalar, first
passing index, gcd and exact quotient are those of the actual returned
masks; the pair is not recomputed after native coefficient recovery. -/
theorem callFactorFreeRetainedPrimeField_exact
    (D : SplitKummerInfinityData HF q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hchain : ∀ t, t+1 < cap → Div t =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) (Div (t+1)) +
        coverPrincipalFinsupp D (reduce t))
    (hDegLast : splitCoverDivisorDegree (Div (cap-1)) = 0)
    (masks : ℕ → Fin q → MarkAlgebra HF)
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A cap = some (s,a))
    (seen : RetainedCorrectionWitness D cap Div Wt s a)
    (hV : ∀ t (ht : (HF).IsRoot t) (j : Fin q),
      markSpecialization HF t ht (masks s j) =
        if j.val = (branchS2DivisorCoeff HF q (hsep.map (f := φ)) (Div s) t ht : ZMod q).val then 1 else 0) :
    let run := callFactorFreeRetainedPrimeField p h d D.zeta f A cap hm port masks R
    let scalar := callFactorFreeRetainedScalar d D.zeta f A cap (hm.map φ) port masks
    (∃ g c : (ZMod p)[X],
      scalar = some (s,a,some (.inl (g.map φ,c.map φ))) ∧
      run = some (s,a,some (.inl (g,c))) ∧ ProperSplit h g c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra HF) (j : Fin q) (g : (ZMod p)[X]),
      scalar = some (s,a,some (.inr (γ,M))) ∧
      selectPreparedMaskGcd HF (hm.map φ) M = some (j,g.map φ) ∧
      (h /ₘ g).map φ = HF /ₘ (g.map φ) ∧
      run = some (s,a,some (.inr (γ,j,g,h /ₘ g))) ∧ ProperSplit h g (h /ₘ g)) := by
  dsimp only
  have hpos : 0 < (HF).natDegree := by
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero (fun he => hne (hm.natDegree_eq_zero.mp he))
  have H := callFactorFreeRetainedScalar_mixed_or_early D hz hq (hs.map φ)
    (hsep.map (f := φ)) hpos f A port Div reduce hchain hDegLast masks hout seen hV
  dsimp only at H
  rcases H with ⟨g,c,hS,hProper⟩ | ⟨γ,M,k,t,u,ht,hu,hS,_,_,h1,h0⟩
  · obtain ⟨g₀,hP,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g c hProper
    rw [← hg,← hc] at hS
    refine .inl ⟨g₀,h /ₘ g₀,hS,?_,hP⟩
    rw [callFactorFreeRetainedPrimeField,hS]
    simp only [Option.map_some,Option.bind_some,finishPreparedScalarS2,
      readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]
  · obtain ⟨j,g,hSel⟩ := selectPreparedMaskGcd_some_of_mixed (hm.map φ) M k t u ht hu h1 h0
    have hProper := selectPreparedMaskGcd_proper (hm.map φ) M j g hSel
    obtain ⟨g₀,hP,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g (HF /ₘ g) hProper
    rw [← hg] at hSel hc
    refine .inr ⟨γ,M,j,g₀,hS,hSel,hc,?_,hP⟩
    rw [callFactorFreeRetainedPrimeField,hS]
    simp only [Option.map_some,Option.bind_some,finishPreparedScalarS2]
    change some (s,a,((selectPreparedMaskGcd HF (hm.map φ) M).map _).map _) = _
    rw [hSel,Option.map_some,Option.map_some,← hc]
    simp only [readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]

end PrimeField

end PrimeFieldFactorization.RiemannRoch
