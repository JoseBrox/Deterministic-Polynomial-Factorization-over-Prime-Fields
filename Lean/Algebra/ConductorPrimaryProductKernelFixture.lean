import FactorizationAlgebra.ConductorPrimaryProduct

namespace ConductorProductKernelFixture
open PrimeFieldFactorization
open PrimeFieldFactorization.CyclotomicReferenceInput
open PrimeFieldFactorization.ConductorPrimaryFinish
open PrimeFieldFactorization.ConductorPrimaryProduct

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Literal p17/r3 cyclotomic packet: X²+X+1, the X mark,
primary valuation two, and cofactor 32. -/
def packet : Packet 17 := ⟨2,#v[1,1],#v[0,1],2,32,.higher⟩

def word (a b : ZMod 17) : Base 17 packet.degree :=
  fun i => if i.val=0 then a else b

/-- Ray quotient Y³-(6+7X), over the Hilbert quotient J=0.
The two inputs represent the actual nonconstant polynomials Y and 1+Y. -/
def ray (bad : Bool) : RayInput 17 packet.degree 1 :=
  let w := fun (_ : Fin 1) => word (-6) (-7)
  let zero := fun (_ : Fin 1) => word 0 0
  let one := fun (_ : Fin 1) => word 1 0
  ⟨2,![w,zero,zero],![if bad then one else zero,one,zero]⟩

def actualProduct (bad : Bool) : Option (HilbertRows packet 0) :=
  assemble packet ![0] 3 (fun _ => word 1 0) [ray bad]

/-- The actual materialized product is 6+7X after descent of Y³,
with no assumed scalar or replacement implementation. -/
theorem accepts_nonconstant_ray :
    (actualProduct false).map (fun h => h.toList.map (fun x => x.toList.map ZMod.val)) =
      some [[6,7]] := by
  decide +kernel

/-- The same modulus rejects (1+Y)³, which retains its Y and Y² terms. -/
theorem rejects_nonconstant_cube : (actualProduct true).isNone = true := by
  decide +kernel

#check accepts_nonconstant_ray
#check rejects_nonconstant_cube
end ConductorProductKernelFixture
