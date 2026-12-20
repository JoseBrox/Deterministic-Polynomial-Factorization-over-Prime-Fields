import FactorizationAlgebra.ConductorQuotientExponentTape
import PrimeFieldFactorization.SetupComputedBetaSymbol

namespace PrimeFieldFactorization.ConductorComputedBetaSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.ComputedBetaSymbol
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained prepared_to_reply)
open PrimeFieldSetupLedger.ScalarSymbolReply (framedAt readyAt)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.GateReply (Query Event GateState)
open PrimeFieldFactorization.ConductorReferenceClock (Input Ending)
open ConductorSplitSite (Site)
open ConductorFixedAssembly (evalFixed factorWords conjugateWord)
open QuadraticConductorBatch (IntPair reduceInt reduceInt_cast reduceInt_lt)
open ConductorFixedScan (symbolFlag)
open ConductorScan (arithmeticGate)
open ConductorFixedScalarTape (Lane)
open ConductorScalarSymbolTape (Mount)

private theorem eval_single (q T : Nat) [Fact q.Prime] (s t : ZMod q) (trace : s+t=T)
    (a : IntPair) (k : Int) :
    let l := reduceInt q a.1
    let r := reduceInt q a.2
    let x := if k<0 then t.val else s.val
    ((l+x*r)%q)^k.natAbs%q = (evalFixed q T s [(a,k)]).val := by
  let l := reduceInt q a.1
  let r := reduceInt q a.2
  let x := if k<0 then t.val else s.val
  let z := if k<0 then t else s
  have hp := (Fact.out : q.Prime).pos
  let _ : NeZero q := ⟨Nat.ne_of_gt hp⟩
  have Z : (x : ZMod q)=z := by
    by_cases h : k<0 <;> simp [x,z,h]
  have F : (((l+x*r)%q : Nat) : ZMod q) = (a.1 : ZMod q)+(a.2 : ZMod q)*z := by
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Z]
    simp [l,r,reduceInt_cast q hp,mul_comm]
  have E : evalFixed q T s [(a,k)] = ((a.1 : ZMod q)+(a.2 : ZMod q)*z)^k.natAbs := by
    by_cases h : k<0
    · have C : ((a.1+(T : Int)*a.2 : Int) : ZMod q) + ((-a.2 : Int) : ZMod q)*s =
          (a.1 : ZMod q)+(a.2 : ZMod q)*t := by
        push_cast
        linear_combination (a.2 : ZMod q) * trace.symm
      simp only [evalFixed,factorWords,h,↓reduceIte,conjugateWord,z,mul_one,C]
    · simp [evalFixed,factorWords,h,z]
  have K : (((((l+x*r)%q)^k.natAbs%q : Nat)) : ZMod q) = evalFixed q T s [(a,k)] := by
    rw [ZMod.natCast_mod,Nat.cast_pow,F,E]
  exact (ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)).symm.trans (congrArg ZMod.val K)

/-- Conjugation of an integral beta word can select the opposite raw
root head before affine evaluation. The original signed coefficients
are reduced and mounted, not their already evaluated scalars. This
kernel supports one arbitrary signed-power packet, including zero and
negative exponents. -/
theorem signed_site_packet (q T N w : Nat) [Fact q.Prime] (s : Site q T N)
    (a : IntPair) (k : Int) (bs : List Bool) (l r : Lane)
    (fit : q<2^w) (absBits : exponentFold bs 0=k.natAbs) :
    ∃ (sav : ConductorFixedScalarTape.Saved) (x y : ConductorScalarSymbolTape.Snap),
      x.word.rest=canonicalBits w (evalFixed q T s.left [(a,k)]).val ∧
      y.word.rest=canonicalBits w (evalFixed q T s.right [(a,k)]).val ∧
      ChargedSegment ConductorFixedScalarTape.tick
        (ConductorFixedScalarTape.mounted l r w q (reduceInt q a.1) (reduceInt q a.2)
          s.left.val s.right.val (decide (k<0)) bs)
        (.done sav x y) [] (ConductorFixedScalarTape.cost w bs) := by
  have hp := (Fact.out : q.Prime).pos
  have hq := (Fact.out : q.Prime).one_lt
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨sav,x,y,X,Y,H⟩ := ConductorFixedScalarTape.signed_packet l r w q (reduceInt q a.1)
    (reduceInt q a.2) s.left.val s.right.val (decide (k<0)) bs fit hq
    (reduceInt_lt q hp a.1) (reduceInt_lt q hp a.2) (ZMod.val_lt _) (ZMod.val_lt _)
  have Le := eval_single q T s.left s.right s.trace_eq a k
  have Re := eval_single q T s.right s.left (by rw [add_comm,s.trace_eq]) a k
  refine ⟨sav,x,y,?_,?_,H⟩
  · rw [X,absBits]
    congr 1
    simpa only [decide_eq_true_eq] using Le
  · rw [Y,absBits]
    congr 1
    simpa only [decide_eq_true_eq] using Re

/-- At the prior clock's actual live symbol request, compute both
coordinates of a genuine singleton fixed list, move their sole live
heads into the paid exponent/symbol controller, and finish the typed
reply and possible parser rewind. The authenticated split roots,
reduced original coefficients, sign, and absolute exponent bits are
mounted inputs. No evaluated coordinate or symbol decision is supplied.
Concatenating general lists, signed reduction, and site discovery are
separate. -/
theorem singleton_reference_symbol (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N)
    (a : IntPair) (k : Int) (bs : List Bool) (l r : Lane) (u v : Mount) (tail : List Cell)
    (hg : arithmeticGate clock.d clock.q) (absBits : exponentFold bs 0=k.natAbs)
    (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead) :
    let q := clock.q
    let w := clock.w
    let b := symbolFlag clock.d.r T N [(a,k)] q ((q-1)/clock.d.r)
    let old := Ending.controller clock (.split g trial true cycle base exp)
    let f : PrimeFieldSetupLedger.ScalarSymbolReply.Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    let final := if b then readyAt g clock.p clock.raw clock.external else framedAt g clock.p clock.raw clock.external false
    ∃ (archive : Archive) (retained : Retained) (sa sb : ConductorScalarSymbolTape.Snap) (out : List Bool),
      out.length=w ∧ exponentFold out 0=(q-1)/clock.d.r ∧
      ChargedSegment PrimeFieldSetupLedger.ComputedBetaSymbol.tick
        (.entry old (ConductorFixedScalarTape.mounted l r w q (reduceInt q a.1) (reduceInt q a.2)
          s.left.val s.right.val (decide (k<0)) bs) (ports u v w w q clock.d.r tail))
        (.continuing (.reply (.returned final f (.done b sa sb) ⟨[(.symbol,b)],[]⟩) retained) archive)
        [.raw (.reply .symbol) b]
        (1+(ConductorFixedScalarTape.cost w bs+1)+
          (1+(ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out+1)+3+
            if b then clock.p.length+6 else 0)) := by
  let q := clock.q
  let w := clock.w
  let b := symbolFlag clock.d.r T N [(a,k)] q ((q-1)/clock.d.r)
  obtain ⟨sav,x,y,X,Y,H⟩ := signed_site_packet q T N w s a k bs l r fit.qFit absBits
  let uu := {u with bp := x.word.past}
  let vv := {v with bp := y.word.past}
  obtain ⟨out,rows,sa,sb,OL,OE,M⟩ :=
    ConductorQuotientExponentTape.mounted_fixed_symbol clock fit s [(a,k)] hg uu vv tail
  let retained : Retained := ⟨⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩,
    ⟨[],(canonicalBits w q).reverse⟩⟩
  let p := ports u v w w q clock.d.r tail
  have source := armed_is_mounted u v w w q clock.d.r _ _ tail x.word y.word X Y
  have M' : ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick (p.arm x.word y.word)
      (.running retained.divider retained.q (.done b sa sb)) out
      (ReducedAddTape.ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out) := by
    change ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
      ((ports u v w w q clock.d.r tail).arm x.word y.word) _ _ _
    rw [source]
    exact M
  have R := prepared_to_reply b g clock.p clock.raw clock.external cycle base exp trial ⟨[(.prime,true)],[]⟩ retained sa sb M'
  have F := computed_packet_to_reply g clock.p clock.raw clock.external cycle base exp trial ⟨[(.prime,true)],[]⟩ p _ _ H R
  exact ⟨freeze sav x y,retained,sa,sb,out,OL,OE,F⟩

end PrimeFieldFactorization.ConductorComputedBetaSymbol
