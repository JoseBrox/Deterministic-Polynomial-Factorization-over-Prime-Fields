import FactorizationAlgebra.ConductorScalarSymbolReply
import PrimeFieldFactorization.ConductorQuotientExponentTape

namespace PrimeFieldFactorization.ConductorQuotientExponentTape
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldFactorization.ConductorReferenceClock (Input)
open ConductorSplitSite (Site)
open ConductorFixedAssembly (Fixed evalFixed)
open ConductorFixedScan (symbolFlag)
open ConductorScan (arithmeticGate arithmeticGate_valuationOne)
open ConductorScalarSymbolReply (scalarFlag)

/-- The actual symbol's exponent is no longer an input on this reference
path. An authenticated mounted q and r enter the divider; the physical
q/r digits on its two output tapes are precisely (q−1)/r and drive the
two scalar powers without re-encoding. Authentic split-site coordinates
and initial arithmetic mounts are still explicit premises. No fast
setup tariff or reuse of the earlier gate's division is claimed. -/
theorem mounted_fixed_symbol_values (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (xs : Fixed)
    (hg : arithmeticGate clock.d clock.q)
    (u v : ConductorScalarSymbolTape.Mount) (tail : List Cell) :
    let w := clock.w
    let q := clock.q
    let m := clock.d.r
    let x := (evalFixed q T s.left xs).val
    let y := (evalFixed q T s.right xs).val
    let b := symbolFlag m T N xs q ((q-1)/m)
    ∃ (out : List Bool) (rows : List Digit) (sa sb : ConductorScalarSymbolTape.Snap),
      out.length=w ∧ exponentFold out 0=(q-1)/m ∧
      sa.word.rest = [] ∧ sb.word.rest = [] ∧
      sa.consumedValue w = x^((q-1)/m)%q ∧
      sb.consumedValue w = y^((q-1)/m)%q ∧
      ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
        (ReducedAddTape.ConductorQuotientExponentTape.mounted u v w w q m x y tail)
        (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩
          (.done b sa sb))
        out (ReducedAddTape.ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out) := by
  let q := clock.q
  let w := clock.w
  let m := clock.d.r
  let x := (evalFixed q T s.left xs).val
  let y := (evalFixed q T s.right xs).val
  have hq := (Fact.out : q.Prime).one_lt
  let _ : NeZero q := ⟨by omega⟩
  have hx : x<q := ZMod.val_lt _
  have hy : y<q := ZMod.val_lt _
  have rbig : 1<m := by have := fit.rBig; dsimp [m]; omega
  have mpos : 0<m := by omega
  have hm : q%m=1 := hg.2.2.2.2.2.1
  have rdvd := (arithmeticGate_valuationOne clock.d q fit.rBig hg).1
  have B := scalarFlag q m T N s xs rbig rdvd
  obtain ⟨out,rows,sa,sb,L,E,ea,eb,VA,VB,H⟩ := ReducedAddTape.ConductorQuotientExponentTape.prepared_scalar_symbol_values
    u v w w q m x y tail fit.qFit fit.rFit mpos hq hx hy hm
  refine ⟨out,rows,sa,sb,L,E,ea,eb,VA,VB,?_⟩
  change ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
    (ReducedAddTape.ConductorQuotientExponentTape.mounted u v w w q m x y tail)
    (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩
      (.done (symbolFlag m T N xs q ((q-1)/m)) sa sb))
    out (ReducedAddTape.ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out)
  rw [B]
  exact H

theorem mounted_fixed_symbol (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (xs : Fixed)
    (hg : arithmeticGate clock.d clock.q)
    (u v : ConductorScalarSymbolTape.Mount) (tail : List Cell) :
    let w := clock.w
    let q := clock.q
    let m := clock.d.r
    let x := (evalFixed q T s.left xs).val
    let y := (evalFixed q T s.right xs).val
    let b := symbolFlag m T N xs q ((q-1)/m)
    ∃ (out : List Bool) (rows : List Digit) (sa sb : ConductorScalarSymbolTape.Snap),
      out.length=w ∧ exponentFold out 0=(q-1)/m ∧
      ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
        (ReducedAddTape.ConductorQuotientExponentTape.mounted u v w w q m x y tail)
        (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩
          (.done b sa sb))
        out (ReducedAddTape.ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out) := by
  obtain ⟨out,rows,sa,sb,L,E,_,_,_,_,H⟩ :=
    mounted_fixed_symbol_values clock fit s xs hg u v tail
  exact ⟨out,rows,sa,sb,L,E,H⟩

end PrimeFieldFactorization.ConductorQuotientExponentTape
