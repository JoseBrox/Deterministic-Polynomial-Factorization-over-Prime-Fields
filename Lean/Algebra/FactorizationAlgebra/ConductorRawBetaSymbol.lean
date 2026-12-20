import FactorizationAlgebra.ConductorComputedBetaSymbol
import PrimeFieldFactorization.SetupRawBetaSymbol

namespace PrimeFieldFactorization.ConductorRawBetaSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.RawBetaSymbol
open PrimeFieldSetupLedger.ComputedBetaSymbol (Archive ports)
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained)
open PrimeFieldSetupLedger.ScalarSymbolReply (framedAt readyAt Frozen)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.GateReply (Query Event GateState)
open PrimeFieldFactorization.ConductorReferenceClock (Input Ending)
open PrimeFieldFactorization.ConductorComputedBetaSymbol (singleton_reference_symbol)
open ConductorSplitSite (Site)
open QuadraticConductorBatch (IntPair reduceInt reduceInt_cast reduceInt_lt)
open QuadraticConductorSymbol (negN negN_cast)
open ConductorFixedScan (symbolFlag)
open ConductorScan (arithmeticGate)
open ConductorFixedScalarTape (Lane coefficientPorts attach_is_mounted)
open ConductorScalarSymbolTape (Mount)
open ConductorFlagTape (In)

private theorem negative_word (q x : Nat) (qp : 0<q) :
    ConductorSignedCoefficientTape.value q x true = negN q x := by
  by_cases h : x%q=0
  · simp [ConductorSignedCoefficientTape.value,negN,h]
  · have L : q-x%q<q := by omega
    simp [ConductorSignedCoefficientTape.value,negN,h,Nat.mod_eq_of_lt L]

/-- The actual signed tape operation gives the canonical Euclidean
reduction of the original integer, including a zero residue for negative
multiples. Sign/magnitude representation is the external input format. -/
theorem signed_value (q : Nat) (qp : 0<q) (a : Int) :
    ConductorSignedCoefficientTape.value q a.natAbs (decide (a<0))=reduceInt q a := by
  let v := ConductorSignedCoefficientTape.value q a.natAbs (decide (a<0))
  have C : (v : ZMod q)=(a : ZMod q) := by
    by_cases h : a<0
    · have R := congrArg (fun z : Int => (z : ZMod q)) (Int.eq_neg_natAbs_of_nonpos (by omega : a≤0))
      rw [Int.cast_neg,Int.cast_natCast] at R
      simpa only [v,h,decide_true,negative_word q _ qp,negN_cast q _ qp] using R.symm
    · have R := congrArg (fun z : Int => (z : ZMod q)) (Int.ofNat_natAbs_of_nonneg (by omega : 0≤a))
      rw [Int.cast_natCast] at R
      simpa only [v,h,decide_false,ConductorSignedCoefficientTape.value,Bool.false_and,
        Bool.false_eq_true,↓reduceIte,ZMod.natCast_mod] using R
  have V : v<q := by
    dsimp [v,ConductorSignedCoefficientTape.value]
    split
    · rename_i h
      have N : a.natAbs%q≠0 := by
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact h.2
      omega
    · exact Nat.mod_lt _ qp
  have K : (v : ZMod q)=(reduceInt q a : ZMod q) := C.trans (reduceInt_cast q qp a).symm
  have E := congrArg ZMod.val K
  rwa [ZMod.val_natCast_of_lt V,ZMod.val_natCast_of_lt (reduceInt_lt q qp a)] at E

structure Encoding where
  width : Nat
  tail : List Cell
  signPast : List Bool
  signRest : List Bool

def Encoding.mounted (enc : Encoding) (w q : Nat) (a : Int) (lp rp : List Bool) : Coeff :=
  ConductorSignedCoefficientTape.mounted w enc.width q a.natAbs (decide (a<0))
    enc.tail enc.signPast enc.signRest lp rp

theorem mounted_integer (enc : Encoding) (w q : Nat) (a : Int) (lp rp : List Bool)
    (qfit : q<2^w) (fit : a.natAbs<2^enc.width) (qp : 0<q) :
    ∃ src : ConductorSignedCoefficientTape.Retained,
      src.sign=⟨decide (a<0)::enc.signPast,enc.signRest⟩ ∧
      src.divider.qPast=canonicalBits enc.width a.natAbs ∧
      ChargedSegment ConductorSignedCoefficientTape.tick (enc.mounted w q a lp rp)
        (.done src ⟨lp,canonicalBits w (reduceInt q a)⟩ ⟨rp,canonicalBits w (reduceInt q a)⟩)
        [] (ConductorSignedCoefficientTape.cost w enc.width) := by
  obtain ⟨out,rows,_,_,_,_,R⟩ := ConductorSignedCoefficientTape.mounted_signed
    w enc.width q a.natAbs (decide (a<0)) enc.tail enc.signPast enc.signRest lp rp qfit fit qp
  rw [signed_value q qp a] at R
  exact ⟨_,rfl,rfl,R⟩

/-- Active symbol from one original raw signed beta word. Neither
reduced coefficient nor evaluated scalar nor conductor exponent nor
symbol bit is a mounted input. The original signed magnitude bits and
split-root heads, absolute exponent bits of this beta word, and initial
workspaces are mounted premises. This is a fixed-width reference
continuation of the exact old typed symbol request; general-list
workspace reloading and site discovery are separate. -/
theorem raw_singleton_symbol (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (a : IntPair) (k : Int)
    (first second : Encoding) (bs : List Bool) (l r : Lane) (u v : Mount) (tail : List Cell)
    (hg : arithmeticGate clock.d clock.q) (absBits : exponentFold bs 0=k.natAbs)
    (firstFit : a.1.natAbs<2^first.width) (secondFit : a.2.natAbs<2^second.width)
    (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead) :
    let q := clock.q
    let w := clock.w
    let b := symbolFlag clock.d.r T N [(a,k)] q ((q-1)/clock.d.r)
    let old := Ending.controller clock (.split g trial true cycle base exp)
    let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    let final := if b then readyAt g clock.p clock.raw clock.external else framedAt g clock.p clock.raw clock.external false
    ∃ (sources : Sources) (archive : Archive) (retained : Retained)
      (sa sb : ConductorScalarSymbolTape.Snap) (out : List Bool),
      out.length=w ∧ exponentFold out 0=(q-1)/clock.d.r ∧
      ChargedSegment PrimeFieldSetupLedger.RawBetaSymbol.tick
        (.entry old (first.mounted w q a.1 l.accPast r.accPast) (second.mounted w q a.2 l.coeffPast r.coeffPast)
          ⟨coefficientPorts l r w q s.left.val s.right.val (decide (k<0)) bs,ports u v w w q clock.d.r tail⟩)
        (.continuing (.continuing (.reply (.returned final f (.done b sa sb) ⟨[(.symbol,b)],[]⟩) retained) archive) sources)
        [.raw (.reply .symbol) b]
        (1+(ConductorSignedCoefficientTape.cost w first.width+1)+(ConductorSignedCoefficientTape.cost w second.width+1)+
          (1+(ConductorFixedScalarTape.cost w bs+1)+
            (1+(ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out+1)+3+
              if b then clock.p.length+6 else 0))) := by
  let q := clock.q
  let w := clock.w
  have qp := (Fact.out : q.Prime).pos
  obtain ⟨src₀,_,_,H₀⟩ := mounted_integer first w q a.1 l.accPast r.accPast fit.qFit firstFit qp
  obtain ⟨src₁,_,_,H₁⟩ := mounted_integer second w q a.2 l.coeffPast r.coeffPast fit.qFit secondFit qp
  obtain ⟨archive,ret,sa,sb,out,OL,OE,R⟩ :=
    singleton_reference_symbol clock fit s a k bs l r u v tail hg absBits g trial cycle base exp
  let a₀ := reduceInt q a.1
  let a₁ := reduceInt q a.2
  let p := coefficientPorts l r w q s.left.val s.right.val (decide (k<0)) bs
  let u₀ : First := ⟨src₀,⟨l.accPast,canonicalBits w a₀⟩,⟨r.accPast,canonicalBits w a₀⟩⟩
  let u₁ : First := ⟨src₁,⟨l.coeffPast,canonicalBits w a₁⟩,⟨r.coeffPast,canonicalBits w a₁⟩⟩
  let symbolPorts := ports u v w w q clock.d.r tail
  have K : p.attach u₀.aL u₀.aR u₁.aL u₁.aR =
      ConductorFixedScalarTape.mounted l r w q a₀ a₁ s.left.val s.right.val (decide (k<0)) bs :=
    attach_is_mounted _ _ _ _ _ _ _ _ _ _
  let old := Ending.controller clock (.split g trial true cycle base exp)
  change ChargedSegment PrimeFieldSetupLedger.ComputedBetaSymbol.tick
    (.entry old (ConductorFixedScalarTape.mounted l r w q a₀ a₁ s.left.val s.right.val (decide (k<0)) bs)
      symbolPorts) _ _ _ at R
  rw [← K] at R
  have S := raw_to_reply g clock.p clock.raw clock.external cycle base exp trial ⟨[(.prime,true)],[]⟩
    ⟨p,symbolPorts⟩ u₀ u₁ _ _ H₀ H₁ R
  exact ⟨⟨src₀,src₁⟩,archive,ret,sa,sb,out,OL,OE,S⟩

end PrimeFieldFactorization.ConductorRawBetaSymbol
