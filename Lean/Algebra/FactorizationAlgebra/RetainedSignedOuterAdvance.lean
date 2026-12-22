module

public import FactorizationAlgebra.RetainedSignedOuterReturnSheets

/-! A signed outer round from the actual previous return. The carried
finite bank and named sheet vector generate both orbit requests and then
the original nonuniform Hermite selection, once. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterAdvance

variable {K : Type} [Field K] [DecidableEq K] {n a s : ℕ}
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

/-- Keep the issued dense correction as well as the next finite and
signed-infinity seed. The next widths depend on the observed input. -/
structure Issued (K : Type) (q : ℕ) where
  numWidth : ℕ
  denWidth : ℕ
  bankWidth : ℕ
  correction : SignedOuterDenseNumerator.Packet K q numWidth denWidth
  next : SignedOuterReturnSheets.Next K q bankWidth

def issueRound (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (shift : J → ℕ)
    (left : J → DensePivotCancel.Rows K (n+1) a) (old : J → ℤ) :
    Option (Issued K (n+1)) :=
  let ci := SignedOuterDenominatorCursor.cache f ζ left shift
  let cs := SignedOuterCursor.run f ζ left shift
  match ci with
  | .halted _ => none
  | .done cache _ =>
    (SignedOuterReducedMerge.consume f ζ left shift ci cs).bind fun prep =>
    (SignedOuterDenominatorCursor.consume f ζ left ci cs).bind fun den =>
    (SignedOuterDenseNumerator.run f d ζ old prep den.denominator).bind fun pkt =>
    (SignedOuterReturnSheets.consume f d ζ old pkt den.wordI left cache shift).map
      fun next => ⟨_,_,_,pkt,next⟩

/-- Compute the two orbit requests once from the same previous bank.
The common original cache is used again in the returned-ideal step,
not recomputed. The new numerator comes from the unchanged selector. -/
def advance (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (shift : J → ℕ)
    (seed : SignedOuterReturnSheets.Next K (n+1) a) : Option (Issued K (n+1)) :=
  issueRound f d ζ shift (SignedOuterSeed.rows seed.bank)
    (fun j : J => seed.sheets[j.val])

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [DecidableEq K] in
/-- Proof-only interpretation of the actual finite bank and signed vector;
there is no independently supplied next quotient or infinity bound. -/
structure Authentic (W : V) (seed : SignedOuterReturnSheets.Next K (n+1) a) : Prop where
  finite_effective : ∀ p : P, 0 ≤ W (.inl p)
  sheets : ∀ j : J, seed.sheets[j.val] = W (.inr j)
  span : Submodule.span A (Set.range fun j => SignedOuterReturnBank.readColumn D hs hq
    (SignedOuterSeed.rows seed.bank j)) = (IOf W).restrictScalars A

/-- Extract the prerequisites for the next edge from the same
issued reference pair, not from a guessed sheet normalization. -/
theorem merge_geometry (W R : V) (g : Lˣ) (b : PreparedMergeBasis (W-deck W))
    (hr : runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b =
      some (R,g)) :
    (∀ p : P, 0 ≤ R (.inl p)) ∧ splitCoverDivisorDegree R = 0 := by
  obtain ⟨R',g',hr',_,_,hfin,_,hdeg⟩ :=
    runPreparedMerge_exact D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b
  have E := Option.some.inj (hr'.symm.trans hr)
  have ER : R' = R := congrArg Prod.fst E
  rw [← ER]
  exact ⟨hfin,hdeg.trans (splitCoverDegree_lambda D W)⟩

set_option maxHeartbeats 2600000 in
/-- An authentic finite-and-infinite return starts one further complete
signed round. No new section, quotient bank, orbit reply, or witnessed
target is an input. The reference readout uses exactly the basis made
from this round's quotient, not an arbitrary alternative basis. -/
theorem advance_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (shift : J → ℕ)
    (W : V) (seed : SignedOuterReturnSheets.Next K (n+1) a)
    (hseed : Authentic D hs hq W seed) :
    ∃ (out : Issued K (n+1)) (R : V) (g : Lˣ)
      (b : PreparedMergeBasis (W-deck W)),
      advance f d D.zeta shift seed = some out ∧
      SignedOuterDenseNumerator.value F out.correction = (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b =
        some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧
      splitCoverDivisorDegree R = 0 ∧
      Authentic D hs hq R out.next ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out.next.bank j) j) := by
  let left := SignedOuterSeed.rows seed.bank
  let ci := SignedOuterDenominatorCursor.cache f D.zeta left shift
  let cs := SignedOuterCursor.run f D.zeta left shift
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,res,hcache,hprep,hden,hpkt,_,hv,hmerge,hR,hr,hsheets,
      hpiv,hspan⟩ := SignedOuterReturnSheets.received_exact D hs hq prime hsp (IOf W) W rfl
        hseed.finite_effective left hseed.span shift f hf ci rfl cs rfl
  have hold : (fun j : J => seed.sheets[j.val]) = SignedOuterInfinityMerge.sheets W :=
    funext hseed.sheets
  have hgo : advance f d D.zeta shift seed = some ⟨_,_,_,pkt,res⟩ := by
    rw [hcache] at hprep hden
    rw [advance,hold]
    simp only [issueRound,show SignedOuterSeed.rows seed.bank = left from rfl,
      show SignedOuterDenominatorCursor.cache f D.zeta left shift = ci from rfl,
      show SignedOuterCursor.run f D.zeta left shift = cs from rfl,
      hcache,hprep,hden,Option.bind_some,hpkt,hr,Option.map_some]
  have geom := merge_geometry D hs hq W R g bas hmerge
  refine ⟨⟨_,_,_,pkt,res⟩,R,g,bas,hgo,hv,hmerge,hR,geom.2,⟨geom.1,?_,hspan⟩,hpiv⟩
  intro j
  simp only [hsheets,Vector.getElem_ofFn,SignedOuterInfinityMerge.sheets]

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterAdvance
