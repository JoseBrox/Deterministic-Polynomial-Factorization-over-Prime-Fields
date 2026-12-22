module

public import FactorizationAlgebra.RetainedDenseN4Central
public import FactorizationAlgebra.RetainedDenseRefreshKernel

/-! Feed the two literal centralized words, including the actual
central row, to the unchanged retained refresh kernel. The carried
grade packets and their geometric qualifications remain inputs. -/

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Central
open DenseN4Wrap (Block Fraction)

variable {K : Type} [Field K] [DecidableEq K] {n s l : ℕ}
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

abbrev refreshWidth (n s l v : ℕ) :=
  s+(l+DenseRefreshMod.orbitWidth (width v v s n) s (n+1))

/-- The denominator occupies only its authentic central slot. The
existing refresh routine, rather than a new arithmetic solver,
consumes exactly that slot and the same new numerator word. -/
def runRefresh (hn : 1 < n+1) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (a : Fraction K (n+1)) (rows : Ix → Ix → DenseReducedGrades.Entry K (n+1)) :
    Option (DenseRefreshKernel.Output K n (refreshWidth n s l a.den.width)) :=
  let p := clear f ζ a
  DenseRefreshKernel.run hn f g ζ p.num (scalarRows p.den) rows

noncomputable section

variable {F : K[X]} {d r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)
local notation "divisor" => coverPrincipalFinsupp D

set_option maxHeartbeats 2600000 in
/-- The unchanged refresh kernel consumes exactly the common-base
representation of the same issued affine wrap and spans its true
pre-padding ideal, provided the genuine preceding grade bank was
available on the same chart. No norm solve or pad selection occurs here. -/
theorem runRefresh_exact (hn : 1 < n+1) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0) (t : F.roots.toFinset)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W (n+1) = divisor
      (Units.mk0 (coverPolynomial F (n+1) (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : Ix → DensePivotCancel.Rows K (n+1) r) (maxShift : ℕ)
    (rows : Ix → Ix → DenseReducedGrades.Entry K (n+1)) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (rows,stages))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : Fraction K (n+1)) (h : Lˣ) (hb : read a.den ≠ 0)
    (he : read a.num = (h : L) * read a.den) :
    ∃ k, runRefresh hn f g D.zeta a rows = some k ∧
      Submodule.span A (Set.range fun i : k.Generator => dec (k.words i)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  let p := clear f D.zeta a
  obtain ⟨_,_,_,_,hDen,hCross,_⟩ := clear_exact D hs hq f hf a h hb he
  let o : DenseN4Refresh.Output B L V :=
    ⟨dec p.num,dec (scalarRows p.den),h,
      postNormLift D hq (splitInfinity_primitive D) hs t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) W h⟩
  obtain ⟨k,hk⟩ := DenseRefreshKernel.run_total hn f g D.zeta p.num (scalarRows p.den) rows
  refine ⟨k,hk,?_⟩
  exact DenseRefreshKernel.returned_words_span D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    d₀ m seed maxShift rows stages hbuild hRows p.num (scalarRows p.den) o rfl rfl hDen hCross k hk

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Central
