import FactorizationAlgebra.RetainedFirstPairReceive
import FactorizationAlgebra.RetainedFirstGradeZero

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

/-- Fill grade-zero packets directly, then use the original finite
test, leading assembly, normalizer, dispatch, and seal. -/
noncomputable def runGradeZeroAtDegree (c : MountedOwnerLoop.Chart K n s a) (p cardK d₀ : ℕ)
    (_ : GradeZeroIngress c cardK d₀) : Option (MountedOwnerLoop.Reply K n s a) :=
  let prepared := FirstNativePhase.mountWithGradeZero true c.cover p cardK d₀ d₀ c.d c.zeta
  let finite := FirstPairAssembly.finiteWordsOfMount c.cover d₀ d₀ prepared
  let assembled := FirstPairLeading.assembleFrom c.cover d₀ c.d c.zeta c.order c.alpha finite
  runObserved c (FirstPairLeading.runAssembled c.F c.d c.zeta assembled)

/-- This is literal reply equality, including refusal and the exact
stored owner banks, not just equality of finite solution sets. -/
theorem runGradeZeroAtDegree_eq (c : MountedOwnerLoop.Chart K n s a) (p cardK d₀ : ℕ)
    (cert : GradeZeroIngress c cardK d₀) :
    runGradeZeroAtDegree c p cardK d₀ cert = runAtDegree c p cardK d₀ := by
  have H : FirstNativePhase.mountWithGradeZero true c.cover p cardK d₀ d₀ c.d c.zeta =
      FirstNativePhase.mount (n := n) c.cover p cardK d₀ d₀ c.d c.zeta := by
    apply FirstNativePhase.mountWithGradeZero_eq
    intro s₀ i
    rw [cert.width]
    have E := firstGradeZeroPacket c.cover cert.cover cert.monic cert.degree cert.splits cert.separable
      c.order cardK cert.card c.d c.zeta s₀ i
    generalize hb : (c.F.map (AdjoinRoot.of c.F)).natDegree = b at E
    have H := hb.symm.trans (FirstPairJets.second_degree cert.monic cert.degree)
    clear hb
    subst b
    exact E
  simp only [runGradeZeroAtDegree,H,runAtDegree,FirstPairLeading.runAtDegree,
    FirstPairLeading.assemble,FirstPairAssembly.finiteWords]

end PrimeFieldFactorization.RiemannRoch.FirstPairReceive
