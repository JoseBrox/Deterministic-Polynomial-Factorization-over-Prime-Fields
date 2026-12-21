module

import FactorizationAlgebra.RetainedFirstMarkPostNorm
import FactorizationAlgebra.RetainedFirstMarkPositiveF7

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch
open PrimeFieldFactorization.FirstMarkPositiveF7
open FactorizationAlgebra.CyclicCoverMarks

namespace FirstMarkPostNormF7Smoke
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

private def i₀ : F.roots.toFinset :=
  ⟨0, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩

private theorem promiseZero : FirstMarkNormPromise D hsep i₀ := ⟨E₀,a,a_N0,a_norm⟩

-- N=2 runs the actual first marked edge and the exact zero-step
-- regular continuation. This port cannot manufacture any later frame.
private def noLater (_ : ℕ) (U : V) : Option (PostFirstNormRows D hsep tp U) := none

example : ∃ out : RootedPostFirstNormOutput F 2 3,
    runRootedPostFirstNormTower D hsep h3 port tp F_prod hp 2 i₀ noLater = some out ∧
    runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp = some out.packet ∧
    out.packet.roots = #v[1,3,2] ∧
    Algebra.norm Kb (out.packet.unit : Lf) = -algebraMap k[X] Kb X ∧
    out.trace.level 0 = out.start ∧ PostFirstUniform out.start ∧
    E = principalLambda (AddEquiv.toAddMonoidHom deckD) out.start + divD out.packet.unit ∧
    postFirstNormCorrections (fun _ => out.packet.unit) (fun _ => out.trace) i₀ 0 = out.packet.unit := by
  obtain ⟨p,W,_,hr,hr0,_,_,_,hE,hU,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 port tp F_prod hp i₀
      (by decide) (by decide) hsplit promiseZero
  obtain ⟨p',_,_,hp',hroots,_,_,_,hnorm,_,_,_,_⟩ := composed_success
  have he : p = p' := Option.some.inj (hr0.symm.trans hp')
  rw [← he] at hroots hnorm
  let out : RootedPostFirstNormOutput F 2 3 := ⟨p,W,⟨fun _ => W,fun _ => 1⟩⟩
  have hRun : runRootedPostFirstNormTower D hsep h3 port tp F_prod hp 2 i₀ noLater = some out := by
    rw [runRootedPostFirstNormTower,hr]
    rfl
  exact ⟨out,hRun,hr0,hroots,hnorm,rfl,hU,hE,rfl⟩

end
end FirstMarkPostNormF7Smoke
