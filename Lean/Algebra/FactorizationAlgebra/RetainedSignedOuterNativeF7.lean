module

public import FactorizationAlgebra.RetainedSignedOuterNativeJoin
public import FactorizationAlgebra.RetainedSignedOuterDescentF7
public import FactorizationAlgebra.RetainedMarkedNativeTowerF5

/-! The genuine F7 terminal component tests the level actually read by
the one-pass caller. It is not the all-mark lifted sum. A separate
actual F5 mixed rank run tests the preserved upstream tag. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterNativeF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterDescent (Seed Trace AuthenticTrace)
open SignedOuterNative

local instance signedOuterNativeF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterNativeF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterNativeF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterNativeF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2400000 in
/-- The selected caller reads the actual level-zero bank and signed
sheets of the same two-edge run; degree three is read from the original
F7 polynomial word. No principality or split is asserted for it. -/
theorem actual_first_component_ingress :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3) (seed : Seed k (2+1))
      (trace : Trace k (2+1) 2) (Div : ℕ → V) (reduce : ℕ → Lfˣ) (R : V),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      SignedOuterDescent.descend fRows 1 ζ weights 2 seed = some trace ∧
      AuthenticTrace D hsep h3 fRows weights 2 seed R trace Div reduce ∧
      denseMaskDegree fRows = 3 ∧
      levels trace (denseMaskDegree fRows) 0 =
        SignedOuterDescent.s2Level trace 0 (buildRetainedTerminalSheetPacket (2+1) F.natDegree) ∧
      RetainedFactorFreeLevel.Authentic D (splitInfinity_primitive D) h3 hsep.squarefree
        (levels trace (denseMaskDegree fRows) 0) (Div 0)
        (-retainedPrincipalTarget D 3 Div (terminalInfinityDivisor F.natDegree) 0) := by
  obtain ⟨first,_,_,R,_,initial,_,trace,Div,reduce,hr,hroots,_,_,_,_,_,_,hTrace,H,_,_,hLevel⟩ :=
    SignedOuterDescentF7.actual_terminal_zero_and_two
  have hd : denseMaskDegree fRows = F.natDegree := (denseMaskDegree_exact fRows).trans (congrArg natDegree fRows_exact)
  have he : levels trace (denseMaskDegree fRows) 0 =
      SignedOuterDescent.s2Level trace 0 (buildRetainedTerminalSheetPacket (2+1) F.natDegree) := by
    rw [hd]
    rfl
  exact ⟨first,⟨_,initial⟩,trace,Div,reduce,R,hr,hroots,hTrace,H,by decide +kernel,he,he.symm ▸ hLevel⟩

namespace Early

local instance signedOuterNativeF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "K₅" => ZMod 5
local notation "H" => (routedRankFixtureMarks : K₅[X])

def port : RetainedScalarRootPort K₅ 3 :=
  ⟨fun c => some (c^3),fun c γ h => by
    obtain rfl := Option.some.inj h
    rw [← pow_mul,show (3 : ℕ)*3 = 5+4 by decide,pow_add,ZMod.pow_card,mul_comm,← pow_succ]
    exact ZMod.pow_card c,fun c _ _ => ⟨c^3,rfl⟩⟩

noncomputable def seen : Option ((ℕ × NativeMarkedTowerEarly K₅ 5) ⊕ Trace K₅ 3 2) :=
  (runNativeMarkedTowerCore 5 markedNativeTowerF5Step (fun _ => ()) 3).bind fun
    | .inl e => some (.inl e)
    | .inr _ => none

theorem markedChart_monic : Polynomial.Monic H := (monic_X (R := K₅)).mul (monic_X_sub_C 1)

/-- This tag comes from the actual F5 pivot caller. The regular route
does not run, and the original native (X,X−1) pair is unchanged. -/
theorem actual_marked_early :
    route 5 H markedChart_monic (![0,4,1] : Fin 3 → K₅) 1 1 port markedNativeTowerF5Reader seen =
      some (.inl (0,.rank 0 0 X X (X-C 1) 1)) := by
  rw [seen,markedNativeTowerF5_actual_early,Option.bind_some]
  rfl

end Early
end PrimeFieldFactorization.RiemannRoch.SignedOuterNativeF7
