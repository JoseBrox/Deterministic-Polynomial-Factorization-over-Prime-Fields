module

import FactorizationAlgebra.RetainedFirstMarkPositiveF7

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch
open PrimeFieldFactorization.FirstMarkPositiveF7
open FactorizationAlgebra.CyclicCoverMarks

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

-- The certificate is replayed from the compiled proof module: no
-- externally supplied N0, output unit, or source-table certificate.
example : ∃ out : FirstMarkRootedN4Result k Lf 2 3,
    runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
    out.roots = #v[1,3,2] ∧
    Algebra.norm Kb (out.unit : Lf) = -algebraMap k[X] Kb X := by
  obtain ⟨out,hroot,A₁,hr,htab,_,_,_,hn,_,_,_,_⟩ := composed_success
  exact ⟨out,hr,htab,hn⟩
