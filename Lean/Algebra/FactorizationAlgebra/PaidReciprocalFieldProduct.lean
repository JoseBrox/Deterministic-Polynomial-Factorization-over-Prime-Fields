import FactorizationAlgebra.PaidPackedFieldProduct
import PrimeFieldFactorization.MountedReciprocalReducer

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The actual packed field product with the implemented reciprocal
decoder. There is no supplied residue kernel. The three remaining exact
multiplication contracts cover one large packed product and two products
per output coefficient on a single reused small workspace. Rulers and
the reciprocal are independently supplied mounted inputs. -/
theorem paidReciprocalFieldProduct {T B S : Type}
    (P : MountedIntegerProduct T) (small : ReusableMountedProduct B S) (bank : B)
    {p : Nat} [NeZero p] (f g : Polynomial (ZMod p))
    (m D E M A C : Nat)
    (rawX rawY width pad readWidth seed divisor reduceWidth outWidth : List Bool)
    (hm : 0 < m) (hp : p ≤ 2^m) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E)
    (hx : rawX = rawDenseWords m (ascCoeff f 0 (D+1)))
    (hy : rawY = rawDenseWords m (ascCoeff g 0 (E+1)))
    (hw : width.length = m) (hpad : width.length+pad.length = convolutionWidth m D E)
    (hread : readWidth.length = convolutionWidth m D E)
    (hreduce : reduceWidth.length = convolutionWidth m D E) (hout : outWidth.length = m)
    (hs : seed.length = reduceWidth.length) (hDivLen : divisor.length = outWidth.length+1)
    (hd : represented id divisor = p)
    (cert : ReciprocalCertificate p reduceWidth.length (represented id seed))
    (IP : MountedIntegerBound P (convolutionWidth m D E*(D+1)) (convolutionWidth m D E*(E+1)) M)
    (X : ReusableMountedProductBound small bank (convolutionWidth m D E) (convolutionWidth m D E) A)
    (Y : ReusableMountedProductBound small bank (convolutionWidth m D E) (m+1) C) :
    let w := convolutionWidth m D E
    let out := rawDenseWords m (ascCoeff (f*g) 0 (D+E+1))
    let R := mountedReciprocalKernel small (mountedReciprocalHardware bank seed divisor reduceWidth outWidth)
    ∃ (steps : Nat) (prod trace : List Bool),
      steps ≤ (3*w+5)*(D+E+2)+(A+C+14*w+3*m+27)*(D+E+1)+M+9 ∧
      execute (radixMultiplyTick P R) steps
        (radixMultiplyInput rawX rawY width pad readWidth (List.replicate (D+E+1) true)) =
      (.decode (.ready ⟨⟨(prod.take (w*(D+E+1))).reverse,prod.drop (w*(D+E+1))⟩,⟨[],readWidth⟩,
          ⟨List.replicate (D+E+1) true,[]⟩⟩ ⟨[],[]⟩ ⟨[],out⟩)
          ⟨⟨rawX.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩
          ⟨⟨rawY.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩,trace) := by
  let w := convolutionWidth m D E
  let R := mountedReciprocalKernel small (mountedReciprocalHardware bank seed divisor reduceWidth outWidth)
  have wm : outWidth.length+1 ≤ reduceWidth.length := by
    rw [hout,hreduce,convolutionWidth]
    omega
  have RR : MountedResidueBound R p m w (mountedReciprocalBudget A C w m) := by
    have H := mountedReciprocalResidueBound small bank seed divisor reduceWidth outWidth hs hDivLen
      wm (Nat.pos_of_ne_zero (NeZero.ne p)) (hout.symm ▸ hp) hd cert
      (by simpa only [hreduce] using X) (by simpa only [hreduce,hout] using Y)
    rw [hreduce,hout] at H
    exact H
  obtain ⟨steps,prod,trace,K,run⟩ := paidPackedFieldProduct P R f g m D E M
    (mountedReciprocalBudget A C w m) rawX rawY width pad readWidth hm hp hf hg hx hy
    hw hpad hread IP RR
  refine ⟨steps,prod,trace,?_,run⟩
  have cost : 2*w+mountedReciprocalBudget A C w m+m+5 = A+C+14*w+3*m+27 := by
    unfold mountedReciprocalBudget
    omega
  change steps ≤ (3*w+5)*(D+E+2)+(2*w+mountedReciprocalBudget A C w m+m+5)*(D+E+1)+M+9 at K
  rwa [cost] at K

end PrimeFieldTapeLedger.ReducedAddTape
