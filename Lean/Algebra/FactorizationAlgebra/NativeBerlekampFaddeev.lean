module
public import FactorizationAlgebra.NativeBerlekampCaller
public import FactorizationAlgebra.FaddeevLeverrier

@[expose] public section

namespace PrimeFieldFactorization.NativeBerlekampCaller
open Polynomial
open scoped BigOperators
open NativeFrobenius NativeKernel

variable {p : ℕ} [Fact p.Prime]

/-- At each visited candidate, evaluate F(t) once and retain the accepted
polynomial in the returned pair. The rejected polynomial is discarded. -/
noncomputable def firstComputedSplit (F : ℕ → (ZMod p)[X]) :
    List ℕ → Option (ℕ × (ZMod p)[X])
  | [] => none
  | t::rest =>
    let P := F t
    if normalize (EuclideanDomain.gcd P P.derivative) = 1 then
      some (t,P)
    else firstComputedSplit F rest

theorem firstComputedSplit_eq (F : ℕ → (ZMod p)[X]) (tests : List ℕ)
    (D : DecidablePred (fun t => normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1)) :
    firstComputedSplit F tests =
      (@firstCertifiedTest ℕ (fun t => normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1)
        D tests).map (fun t => (t,F t)) := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1
    · simp [firstComputedSplit, firstCertifiedTest, h]
    · simp [firstComputedSplit, firstCertifiedTest, h, ih]

/-- Coefficients come from the actual Faddeev–LeVerrier recurrence,
not a semantic characteristic-polynomial backend. -/
def numericMomentCoeffs {b : ℕ} (T : BerlekampCachedTables (ZMod p) b) (t : ℕ) :
    ℕ → ZMod p :=
  let coeff := (faddeev (evalBerlekampMomentTables T (t : ZMod p)) b).2
  fun i => if i ≤ b then coeff (b-i) else 0

noncomputable def numericMoment {b : ℕ} (T : BerlekampCachedTables (ZMod p) b) (t : ℕ) :
    (ZMod p)[X] :=
  ExactMonic.poly (b+1) (numericMomentCoeffs T t)

noncomputable def runOnTablesFL {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X]) {b : ℕ}
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) b) : Option (Result p) :=
  if b = 0 then none
  else if b = 1 then some ⟨[h],none⟩
  else do
    let (t,F) ← firstComputedSplit (numericMoment T) (List.range (b^3+1))
    let v := berlekampNativeMomentLabel h A (t : ZMod p)
    let xs ← splitter.run c F
    pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩

theorem firstComputedSplit_eq_firstParameter {b : ℕ}
    (T : BerlekampCachedTables (ZMod p) b)
    (hF : ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly) :
    firstComputedSplit (numericMoment T) (List.range (b^3+1)) =
      (firstParameter semanticCharpoly (fun t => evalBerlekampMomentTables T (t : ZMod p))).map
        (fun (t : ℕ) => (t,(evalBerlekampMomentTables T (t : ZMod p)).charpoly)) := by
  rw [funext hF]
  simp only [firstParameter, semanticCharpoly]
  apply firstComputedSplit_eq

theorem runOnTablesFL_eq {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X]) {b : ℕ}
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) b)
    (hF : ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly) :
    runOnTablesFL splitter c h A T = runOnTables semanticCharpoly splitter c h A T := by
  unfold runOnTablesFL runOnTables
  by_cases h0 : b = 0
  · simp [h0]
  by_cases h1 : b = 1
  · simp [h1]
  simp only [h0, h1, ↓reduceIte, firstComputedSplit_eq_firstParameter T hF]
  cases firstParameter semanticCharpoly (fun t => evalBerlekampMomentTables T (t : ZMod p)) <;> rfl

/-- Only the square-free Berlekamp moment family is certified here. The
quotient coordinates and its characteristic representation are proof-only. -/
theorem numericMoment_of_firstPass (h : (ZMod p)[X]) (hm : h.Monic)
    (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p)
    (o : FirstPassKernel (ZMod p) h.natDegree)
    (ok : buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o) :
    let T := buildBerlekampMomentTables h.coeff (firstPassMatrix o) (firstPassMinor o) 1
    ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly := by
  let _ := berlekampQuotientCharP p h hm hp
  let L := canonicalFactors h
  let b := h.natDegree-o.pivots
  let f := L.get
  have H : L.prod = h ∧ L.Nodup ∧ ∀ g, g ∈ L ↔ Irreducible g ∧ g.Monic ∧ g ∣ h :=
    canonicalFactors_spec h hm hs
  have hLprod : (∏ j, f j) = h := by rw [← List.prod_ofFn, List.ofFn_get, H.1]
  have hLm (j : Fin L.length) : (f j).Monic :=
    ((H.2.2 _).mp (List.get_mem L j)).2.1
  have hLi (j : Fin L.length) : Irreducible (f j) :=
    ((H.2.2 _).mp (List.get_mem L j)).1
  have hLdist : Function.Injective f := H.2.1.injective_get
  obtain ⟨N,hbind,hρ⟩ := firstPass_basis h hm hp o ok
  have hcount : b = L.length := by
    have HN := Module.finrank_eq_card_basis N
    rw [berlekampActualKernel_finrank p h hm hp f hLprod
      (berlekamp_pairwise_coprime_of_distinct_monic p f hLm hLi hLdist) hLi,
      Fintype.card_fin,Fintype.card_fin] at HN
    exact HN.symm
  have hbp : b < p := by
    by_cases h0 : b = 0
    · exact h0 ▸ (Fact.out : p.Prime).pos
    · apply dimension_lt_prime (Nat.pos_of_ne_zero h0)
      exact hcount ▸ hsmall
  let e : Fin b ≃ Fin L.length := finCongr hcount
  let g := f ∘ e
  have hgprod : (∏ j, g j) = h := (e.prod_comp f).trans hLprod
  have hgmonic (j : Fin b) : (g j).Monic := hLm (e j)
  have hgirr (j : Fin b) : Irreducible (g j) := hLi (e j)
  have hgdist : Function.Injective g := hLdist.comp e.injective
  let hc := berlekamp_pairwise_coprime_of_distinct_monic p g hgmonic hgirr hgdist
  let _ (i : Fin b) : Fact (Irreducible (g i)) := ⟨hgirr i⟩
  let _ (i : Fin b) : CharP (AdjoinRoot (g i)) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (g i)) p (Fact.out : p.Prime).ne_zero
  let S := berlekampFixed (A := AdjoinRoot h) p
  let B := berlekampMomentFixedBasis p h hm hp N
  let crt := berlekampCrt h g hgprod hc
  let E : S ≃ₐ[ZMod p] (Fin b → ZMod p) := (berlekampKernelProduct p crt).symm
  have hJ : (1 : Matrix _ _ (ZMod p)) * pivotMinor (firstPassMatrix o) (firstPassMinor o) = 1 := by
    rw [one_mul,hρ]
  dsimp only
  intro t
  exact faddeev_charpoly_representedMoment hbp h hm (firstPassMatrix o) (firstPassMinor o)
    1 hJ S B hbind E (t : ZMod p)

noncomputable def runFirstPassFL {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hp : 0 < h.natDegree) : Option (Result p) := do
  let o ← buildFirstPassKernel (matrix h.natDegree h.coeff p) hp
  let A := firstPassMatrix o
  let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
  runOnTablesFL splitter c h A T

theorem runFirstPassFL_eq {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p) :
    runFirstPassFL splitter c h hp = runFirstPass semanticCharpoly splitter c h hp := by
  obtain ⟨o,ok⟩ := buildFirstPassKernel_total (matrix h.natDegree h.coeff p) hp
  simp only [runFirstPassFL, runFirstPass, ok]
  exact runOnTablesFL_eq splitter c h _ _ (numericMoment_of_firstPass h hm hs hp hsmall o ok)

/-- End-to-end P11 mathematical caller. No *characteristic polynomial*
port or discovery-success packet is needed from the caller. The complete
balanced roots of the selected split polynomial remain a named P12+
interface with explicit valid primary setup. -/
theorem runFirstPassFL_correct {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p)
    (hready : 1 < (canonicalFactors h).length → splitter.ready c (canonicalFactors h).length) :
    ∃ r, runFirstPassFL splitter c h hp = some r ∧
      ValidIssue splitter c (canonicalFactors h).length h r ∧
      r.factors.Perm (canonicalFactors h) ∧ r.factors.prod = h ∧ r.factors.Nodup ∧
      (∀ g, g ∈ r.factors ↔ Irreducible g ∧ g.Monic ∧ g ∣ h) ∧
      ∃ (o : FirstPassKernel (ZMod p) h.natDegree),
        buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o ∧
        ∀ i, r.issue = some i →
          let A := firstPassMatrix o
          let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
          firstComputedSplit (numericMoment T)
            (List.range ((h.natDegree-o.pivots)^3+1)) = some (i.t,i.F) ∧
            i.label = berlekampNativeMomentLabel h A (i.t : ZMod p) := by
  obtain ⟨r,hr,hguard,hperm,hprod,hnd,hmem,o,ok,htrace⟩ :=
    runFirstPass_correct semanticCharpoly splitter c h hm hs hp hsmall hready
  refine ⟨r,(runFirstPassFL_eq splitter c h hm hs hp hsmall).trans hr,hguard,
    hperm,hprod,hnd,hmem,o,ok,?_⟩
  intro i hi
  obtain ⟨hfirst,hF,hv⟩ := htrace i hi
  refine ⟨?_,hv⟩
  rw [firstComputedSplit_eq_firstParameter _ (numericMoment_of_firstPass h hm hs hp hsmall o ok),
    hfirst, Option.map_some, hF]
  rfl

example {Context : Type*} (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (A : Matrix (Fin h.natDegree) (Fin 1) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) 1) :
    runOnTablesFL splitter c h A T = some ⟨[h],none⟩ := by simp [runOnTablesFL]

example {Context : Type*} (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (A : Matrix (Fin h.natDegree) (Fin 0) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) 0) :
    runOnTablesFL splitter c h A T = none := by simp [runOnTablesFL]

section NumericControl
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F11 := ZMod 11

private def coeff11 (i : ℕ) : F11 :=
  if i = 0 then 1 else if i = 2 then 3 else if i = 4 then 1 else 0

private def compiled11 (o : FirstPassKernel F11 4) : List F11 × List F11 :=
  let T := buildBerlekampMomentTables coeff11 (firstPassMatrix o) (firstPassMinor o) 1
  let c0 := numericMomentCoeffs T 0
  let c1 := numericMomentCoeffs T 1
  ((List.range (4-o.pivots+1)).map c0, (List.range (4-o.pivots+1)).map c1)

-- Actual coefficient input, native first-pass basis, cached moment matrices,
-- then numeric recurrence: (Y-1)^2 vs (Y-3)(Y-7), ascending coefficients.
set_option maxRecDepth 16384 in
example :
    (buildFirstPassKernel (matrix 4 coeff11 11) (by decide)).map compiled11 =
      some ([1,9,1],[10,1,1]) := by decide +kernel

end NumericControl


end PrimeFieldFactorization.NativeBerlekampCaller
