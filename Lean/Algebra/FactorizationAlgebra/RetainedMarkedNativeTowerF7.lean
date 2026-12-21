module

public import FactorizationAlgebra.RetainedMarkedNativeTowerTrace
public import FactorizationAlgebra.RetainedFirstMarkPostNorm
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The genuine F7 first lift enters the same marked tower at depth
zero. This is the N=2 boundary, not a claim that the next compact
marked frame can be prepared or that a depth-one N4 solve succeeds. -/

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch
open PrimeFieldFactorization.FirstMarkPositiveF7 FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.MarkedNativeTowerF7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def fi₀ : F.roots.toFinset :=
  ⟨0,Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩

def reader : PrimeFieldScalarReader (K := k) 7 := ⟨id,by simp⟩
def noPrepare : NativeMarkedPrepare D hsep tp hp := fun _ _ => none

/-- At the original mark the actual first post-norm divisor and
function have the real signed identity; the common tagged tower
retains that exact divisor rather than supplying a second start. -/
theorem genuine_first_boundary :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3) (W : V),
      runFirstMarkPostNorm D hsep h3 port tp F_prod hp fi₀ = some (out,W) ∧
      let start : F.roots.toFinset → V :=
        fun i => if i = fi₀ then W else firstMarkReferenceDividend D hsep i
      (∃ tr, runPostFirstMarkedNativeTower 7 D hsep h3 tp hp reader noPrepare start 0 =
          some (.inr tr) ∧ tr.level 0 fi₀ = W) ∧
      E = principalLambda (AddEquiv.toAddMonoidHom deckD) W + divD out.unit := by
  have H0 : FirstMarkNormPromise D hsep fi₀ := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨out,W,_,hOut,_,_,_,_,hE,_,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 port tp F_prod hp fi₀
      (by decide) (by decide) hsplit H0
  let start : F.roots.toFinset → V :=
    fun i => if i = fi₀ then W else firstMarkReferenceDividend D hsep i
  exact ⟨out,W,hOut,⟨⟨fun _ => start,fun _ _ => 1,fun _ => 0⟩,rfl,by simp [start]⟩,hE⟩

end
end PrimeFieldFactorization.MarkedNativeTowerF7
