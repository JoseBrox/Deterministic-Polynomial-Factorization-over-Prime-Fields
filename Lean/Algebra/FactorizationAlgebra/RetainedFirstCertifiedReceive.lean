module

public import FactorizationAlgebra.RetainedFirstPairReceive
public import FactorizationAlgebra.RetainedFirstGradeZero

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FirstPairReceive

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n s a : ℕ}

/-- The proof-only data available at the checked first chart. No change
to the unchecked receiver or to its behavior on malformed words. -/
structure GradeZeroIngress (c : MountedOwnerLoop.Chart K n s a) (cardK d₀ : ℕ) : Prop where
  cover : denseCertificatePolynomial c.cover = c.F
  monic : c.F.Monic
  splits : c.F.Splits
  separable : c.F.Separable
  degree : 1 < c.F.natDegree
  width : d₀ = c.F.natDegree
  card : cardK = Fintype.card K

/-- Prefill grade zero, omitting the certified lower-probe and table
checks. The same frozen values, dispatch and seal are retained. -/
noncomputable def runGradeZeroAtDegree (c : MountedOwnerLoop.Chart K n s a) (p cardK d₀ : ℕ)
    (_ : GradeZeroIngress c cardK d₀) : Option (MountedOwnerLoop.Reply K n s a) :=
  let prepared := FirstNativePhase.mountWithAdmission true false false c.cover p cardK d₀ d₀ c.d c.zeta
  let read := FirstPairAssembly.readPairsOfMount c.cover d₀ d₀ prepared
  let finite := some fun sb ij => (read sb ij).value
  let assembled := FirstPairLeading.assembleFrom c.cover d₀ c.d c.zeta c.order c.alpha finite
  runObserved c (FirstPairLeading.runAssembled c.F c.d c.zeta assembled)

/-- This is literal reply equality, including refusal and the exact
stored owner banks, not just equality of finite solution sets. -/
theorem runGradeZeroAtDegree_eq (c : MountedOwnerLoop.Chart K n s a) (p cardK d₀ : ℕ)
    (cert : GradeZeroIngress c cardK d₀) :
    runGradeZeroAtDegree c p cardK d₀ cert = runAtDegree c p cardK d₀ := by
  have H : FirstNativePhase.mountWithAdmission true false false c.cover p cardK d₀ d₀ c.d c.zeta =
      FirstNativePhase.mount (n := n) c.cover p cardK d₀ d₀ c.d c.zeta := by
    have hV :
        let O := FirstPairJets.ops c.cover d₀ d₀
        let C₀ := FirstPairJets.scalar c.cover d₀ d₀
        let U := FirstPairJets.inner c.cover d₀ d₀
        let T := FirstPairJets.outer c.cover d₀ d₀
        (FirstPairJets.shared O cardK (O.sub U T) (QuotientBranchResidues.hasse O C₀ U c.cover 1)).valid = O.one := by
      rw [cert.width]
      have E := firstCommon_valid_literal c.cover cert.cover cert.monic cert.degree
        cert.splits cert.separable cardK cert.card
      generalize he : (c.F.map (AdjoinRoot.of c.F)).natDegree = e at E
      have H := he.symm.trans (FirstPairJets.second_degree cert.monic cert.degree)
      clear he
      subst e
      exact E
    rw [FirstNativePhase.mountWithAdmission_eq true false c.cover p cardK d₀ d₀ c.d c.zeta hV]
    apply FirstNativePhase.mountWithChecks_eq
    · intro s₀ i
      rw [cert.width]
      have E := firstGradeZeroPacket c.cover cert.cover cert.monic cert.degree cert.splits cert.separable
        c.order cardK cert.card c.d c.zeta s₀ i
      generalize hb : (c.F.map (AdjoinRoot.of c.F)).natDegree = b at E
      have H := hb.symm.trans (FirstPairJets.second_degree cert.monic cert.degree)
      clear hb
      subst b
      exact E
    · intro s₀ b i hb
      rw [cert.width]
      have E := firstPositivePacket_skip_eq c.cover cert.cover cert.monic cert.degree
        cert.splits cert.separable c.order cardK cert.card c.d c.zeta (s₀,b) i hb
      generalize he : (c.F.map (AdjoinRoot.of c.F)).natDegree = e at E
      have H := he.symm.trans (FirstPairJets.second_degree cert.monic cert.degree)
      clear he
      subst e
      exact E
  let O := FirstPairJets.ops c.cover d₀ d₀
  let old := FirstNativePhase.mount (n := n) c.cover p cardK d₀ d₀ c.d c.zeta
  have Hchecked (sb : Fin (n+1) × Fin (n+1)) (i : Fin (n+1)) :
      (old.finite sb i).ok = O.one := by
    change ((FirstNativePhase.mount (n := n) c.cover p cardK d₀ d₀ c.d c.zeta).finite sb i).ok = _
    rw [FirstNativePhase.mount_finite,FirstNativePhase.reweight]
    change ((FirstNativePhase.mount (n := n) c.cover p cardK d₀ d₀ c.d c.zeta).jets sb i).ok = _
    rw [FirstNativePhase.mount_jets]
    change (FirstPairJets.mount c.cover cardK d₀ d₀ c.d c.zeta sb i).ok = (FirstPairJets.ops c.cover d₀ d₀).one
    rw [cert.width]
    have E := firstJet_literal_ok c.cover cert.cover cert.monic cert.degree cert.splits cert.separable
      c.order cardK cert.card c.d c.zeta sb i
    generalize hb : (c.F.map (AdjoinRoot.of c.F)).natDegree = b at E
    have H := hb.symm.trans (FirstPairJets.second_degree cert.monic cert.degree)
    clear hb
    subst b
    exact E
  have Hall (sb ij : Fin (n+1) × Fin (n+1)) :
      O.eq (FirstPairAssembly.readPairsOfMount c.cover d₀ d₀ old sb ij).ok O.one = true := by
    change (FirstPairJets.ops c.cover d₀ d₀).eq _ _ = _
    rw [FirstPairAssembly.eq_words]
    simp only [FirstPairAssembly.readPairsOfMount,Vector.getElem_ofFn]
    rcases sb with ⟨s₀,b⟩
    rcases ij with ⟨g,i⟩
    change (FirstNativePhase.solverRead O old (s₀,b) (g,i)).ok = O.one
    unfold FirstNativePhase.solverRead
    split
    · exact Hchecked (s₀,b) i
    · rfl
  change runObserved c (FirstPairLeading.runAssembled c.F c.d c.zeta
    (FirstPairLeading.assembleFrom c.cover d₀ c.d c.zeta c.order c.alpha
      (some fun sb ij => (FirstPairAssembly.readPairsOfMount c.cover d₀ d₀
        (FirstNativePhase.mountWithAdmission true false false c.cover p cardK d₀ d₀ c.d c.zeta) sb ij).value))) =
    runAtDegree c p cardK d₀
  rw [H]
  simp only [runAtDegree,FirstPairLeading.runAtDegree,FirstPairLeading.assemble,
    FirstPairAssembly.finiteWords,FirstPairAssembly.finiteWordsOfMount,ite_eq_left Hall,old,O]

end PrimeFieldFactorization.RiemannRoch.FirstPairReceive
