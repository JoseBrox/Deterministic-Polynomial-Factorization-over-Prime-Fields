import FactorizationAlgebra.ConductorComputedBetaSymbol
import PrimeFieldFactorization.SetupComputedBetaListSymbol

namespace PrimeFieldFactorization.ConductorComputedBetaListSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.ComputedBetaListSymbol
open PrimeFieldSetupLedger.ComputedBetaSymbol (ports armed_is_mounted)
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained prepared_to_reply)
open PrimeFieldSetupLedger.ScalarSymbolReply (framedAt readyAt Frozen)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.GateReply (Query Event GateState ReplyHead)
open PrimeFieldFactorization.ConductorReferenceClock (Input Ending)
open PrimeFieldFactorization.ConductorComputedBetaSymbol (signed_site_packet)
open ConductorSplitSite (Site)
open ConductorFixedAssembly (Fixed evalFixed)
open QuadraticConductorBatch (IntPair reduceInt)
open ConductorFixedScan (symbolFlag)
open ConductorScan (arithmeticGate)
open ConductorFixedScalarTape (Lane productShell)
open ConductorScalarSymbolTape (Mount)
open ConductorBetaListTape (Command Packet Receipt packetCost)
open ConductorFlagTape (In)

/-- One genuine signed word and its pre-mounted packet/work banks. The
absolute exponent proof authenticates its literal bit word. No affine
result, power result, or accumulated coordinate is an input. -/
structure SignedPacket where
  word : IntPair
  exponent : Int
  bits : List Bool
  authentic : exponentFold bits 0=exponent.natAbs
  (evalL evalR productL productR : Lane)

def SignedPacket.fixed (d : SignedPacket) : IntPair × Int := (d.word,d.exponent)

def fixedList (ds : List SignedPacket) : Fixed := ds.map SignedPacket.fixed

def SignedPacket.mounted (d : SignedPacket) (q w x y : Nat) : Packet :=
  ⟨ConductorFixedScalarTape.mounted d.evalL d.evalR w q (reduceInt q d.word.1) (reduceInt q d.word.2)
    x y (decide (d.exponent<0)) d.bits,productShell d.productL w q,productShell d.productR w q⟩

def bankList (ds : List SignedPacket) (q w x y : Nat) : List Packet := ds.map (·.mounted q w x y)

def listCost (w : Nat) : List SignedPacket → Nat
  | [] => 1
  | d::ds => packetCost w (ConductorFixedScalarTape.cost w d.bits)+listCost w ds

private theorem value_append (q T : Nat) [Fact q.Prime] (u : ZMod q)
    (d : IntPair × Int) (ds : Fixed) (a : Nat) :
    ((a*(evalFixed q T u [d]).val)%q*(evalFixed q T u ds).val)%q =
      (a*(evalFixed q T u (d::ds)).val)%q := by
  have hp := (Fact.out : q.Prime).pos
  let _ : NeZero q := ⟨Nat.ne_of_gt hp⟩
  have F : evalFixed q T u [d] * evalFixed q T u ds = evalFixed q T u (d::ds) := by simp [evalFixed]
  have E : (((((a*(evalFixed q T u [d]).val)%q*(evalFixed q T u ds).val)%q):Nat):ZMod q) =
      ((((a*(evalFixed q T u (d::ds)).val)%q):Nat):ZMod q) := by
    simp only [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc,F]
  have V := congrArg ZMod.val E
  simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] using V

private theorem value_nil (q T : Nat) [Fact q.Prime] (u : ZMod q) (a : Nat) (ha : a<q) :
    (a*(evalFixed q T u []).val)%q=a := by
  have O : (evalFixed q T u []).val=1 := by
    simpa [evalFixed] using (ZMod.val_natCast_of_lt (Fact.out : q.Prime).one_lt : ((1 : Nat) : ZMod q).val=1)
  rw [O,Nat.mul_one,Nat.mod_eq_of_lt ha]

/-- Every step of the general signed list performs the real two scalar
evaluations and both real products on the selected finite banks. The
initial accumulators can be genuine earlier live heads. Receipts retain
the consumed input cursors, and the unopened descriptor and bank
suffixes are exactly the original ones. -/
theorem fold_mounted (q T N w : Nat) [Fact q.Prime] (s : Site q T N) (ds : List SignedPacket)
    (fit : q<2^w) (acc : ConductorBetaListTape.Heads) (a b : Nat) (ha : a<q) (hb : b<q)
    (A : acc.left.rest=canonicalBits w a) (B : acc.right.rest=canonicalBits w b)
    (past rest : List Command) (unused : List Packet) (old : List Receipt) :
    ∃ (r : ConductorBetaListTape.Heads) (receipts : List Receipt), receipts.length=ds.length+old.length ∧
      r.left.rest=canonicalBits w ((a*(evalFixed q T s.left (fixedList ds)).val)%q) ∧
      r.right.rest=canonicalBits w ((b*(evalFixed q T s.right (fixedList ds)).val)%q) ∧
      ChargedSegment ConductorBetaListTape.tick
        (.scan acc ⟨⟨past,List.replicate ds.length .next++ .stop::rest⟩,
          bankList ds q w s.left.val s.right.val++unused,old⟩)
        (.done r ⟨⟨.stop::(List.replicate ds.length .next++past),rest⟩,unused,receipts⟩)
        [] (listCost w ds) := by
  have hp := (Fact.out : q.Prime).pos
  let _ : NeZero q := ⟨Nat.ne_of_gt hp⟩
  induction ds generalizing acc a b past old with
  | nil =>
    exact ⟨acc,old,by simp,by simpa only [fixedList,List.map_nil,value_nil q T s.left a ha] using A,
      by simpa only [fixedList,List.map_nil,value_nil q T s.right b hb] using B,
      ConductorBetaListTape.stop acc past rest unused old⟩
  | cons d ds ih =>
    obtain ⟨save,u,v,X,Y,E⟩ := signed_site_packet q T N w s d.word d.exponent d.bits d.evalL d.evalR fit d.authentic
    let x := (evalFixed q T s.left [d.fixed]).val
    let y := (evalFixed q T s.right [d.fixed]).val
    let r := List.replicate ds.length Command.next++ .stop::rest
    let tail := bankList ds q w s.left.val s.right.val++unused
    obtain ⟨l',r',L,R,_,_,Q⟩ := ConductorBetaListTape.accumulate d.productL d.productR
      w q a b x y acc old past r tail fit ha hb (ZMod.val_lt _) (ZMod.val_lt _) A B X Y E
    let acc' : ConductorBetaListTape.Heads := ⟨ConductorFixedScalarTape.affineSlot l',ConductorFixedScalarTape.affineSlot r'⟩
    let receipt : Receipt := ⟨PrimeFieldSetupLedger.ComputedBetaSymbol.freeze save u v,
      ConductorFixedScalarTape.clearAffine l',ConductorFixedScalarTape.clearAffine r'⟩
    obtain ⟨z,receipts,Len,LV,RV,Step⟩ := ih acc' ((a*x)%q) ((b*y)%q)
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) L R (.next::past) (receipt::old)
    refine ⟨z,receipts,by simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Len,?_,?_,?_⟩
    · simpa only [x,fixedList,List.map_cons,value_append q T s.left] using LV
    · simpa only [y,fixedList,List.map_cons,value_append q T s.right] using RV
    · simp only [r,tail] at Q
      have E := Q.join Step
      change ChargedSegment ConductorBetaListTape.tick
        (.scan acc ⟨⟨past,List.replicate (ds.length+1) .next++ .stop::rest⟩,
          d.mounted q w s.left.val s.right.val::tail,old⟩)
        (.done z ⟨⟨.stop::(List.replicate (ds.length+1) .next++past),rest⟩,unused,receipts⟩)
        [] (listCost w (d::ds))
      have c₀ : List.replicate (ds.length+1) Command.next++ .stop::rest = .next::r := by
        simp [r,List.replicate_succ]
      have c₁ : List.replicate (ds.length+1) Command.next++past = List.replicate ds.length .next++ .next::past := by
        simp [List.replicate_succ',List.append_assoc]
      rw [c₀,c₁]
      exact E

def seed (w : Nat) (lp rp : List Bool) : ConductorBetaListTape.Heads := ⟨⟨lp,canonicalBits w 1⟩,⟨rp,canonicalBits w 1⟩⟩

def mounted_list (ds : List SignedPacket) (q w x y : Nat) (lp rp : List Bool)
    (past rest : List Command) (unused : List Packet) (old : List Receipt) : Fold :=
  .scan (seed w lp rp) ⟨⟨past,List.replicate ds.length .next++ .stop::rest⟩,
    bankList ds q w x y++unused,old⟩

/-- The measured beta-list fold starts with literal ones, and the two
actual final heads contain exactly the old fixed-coordinate evaluation. -/
theorem reference_fold (q T N w : Nat) [Fact q.Prime] (s : Site q T N) (ds : List SignedPacket)
    (fit : q<2^w) (lp rp : List Bool) (past rest : List Command) (unused : List Packet) (old : List Receipt) :
    ∃ (r : ConductorBetaListTape.Heads) (receipts : List Receipt), receipts.length=ds.length+old.length ∧
      r.left.rest=canonicalBits w (evalFixed q T s.left (fixedList ds)).val ∧
      r.right.rest=canonicalBits w (evalFixed q T s.right (fixedList ds)).val ∧
      ChargedSegment ConductorBetaListTape.tick
        (mounted_list ds q w s.left.val s.right.val lp rp past rest unused old)
        (.done r ⟨⟨.stop::(List.replicate ds.length .next++past),rest⟩,unused,receipts⟩) [] (listCost w ds) := by
  have hq := (Fact.out : q.Prime).one_lt
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨r,R,L,X,Y,H⟩ := fold_mounted q T N w s ds fit (seed w lp rp) 1 1 hq hq rfl rfl past rest unused old
  refine ⟨r,R,L,?_,?_,H⟩
  · simpa only [Nat.one_mul,Nat.mod_eq_of_lt (ZMod.val_lt _)] using X
  · simpa only [Nat.one_mul,Nat.mod_eq_of_lt (ZMod.val_lt _)] using Y

/-- General signed beta-list evaluation at the live split-success
request, followed by literal exponent formation, scalar powers, typed
symbol read/write, and successful predicate-parser rewind. The folded
coordinates are the actual given tape heads and are never supplied as
answers. This reference theorem assumes genuine site and pre-mounted
reduced coefficient/absolute exponent packets and finite work banks. -/
theorem list_reference_symbol_values (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (ds : List SignedPacket)
    (u v : Mount) (tail : List Cell) (hg : arithmeticGate clock.d clock.q)
    (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (lp rp : List Bool) (past rest : List Command) (unused : List Packet) (old : List Receipt) :
    let q := clock.q
    let w := clock.w
    let b := symbolFlag clock.d.r T N (fixedList ds) q ((q-1)/clock.d.r)
    let request := Ending.controller clock (.split g trial true cycle base exp)
    let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    let final := if b then readyAt g clock.p clock.raw clock.external else framedAt g clock.p clock.raw clock.external false
    ∃ (receipts : List Receipt) (retained : Retained) (sa sb : ConductorScalarSymbolTape.Snap) (out : List Bool),
      receipts.length=ds.length+old.length ∧ out.length=w ∧ exponentFold out 0=(q-1)/clock.d.r ∧
      sa.word.rest = [] ∧ sb.word.rest = [] ∧
      sa.consumedValue w = (evalFixed q T s.left (fixedList ds)).val^((q-1)/clock.d.r)%q ∧
      sb.consumedValue w = (evalFixed q T s.right (fixedList ds)).val^((q-1)/clock.d.r)%q ∧
      ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
        (.entry request (mounted_list ds q w s.left.val s.right.val lp rp past rest unused old)
          (ports u v w w q clock.d.r tail))
        (.continuing (.reply (.returned final f (.done b sa sb) ⟨[(.symbol,b)],[]⟩) retained)
          ⟨⟨.stop::(List.replicate ds.length .next++past),rest⟩,unused,receipts⟩)
        [.raw (.reply .symbol) b]
        (1+(listCost w ds+1)+(1+(ConductorQuotientExponentTape.prepareCost w w+
          ConductorScalarSymbolTape.cost w out+1)+3+if b then clock.p.length+6 else 0)) := by
  let q := clock.q
  let w := clock.w
  let b := symbolFlag clock.d.r T N (fixedList ds) q ((q-1)/clock.d.r)
  obtain ⟨acc,receipts,C,X,Y,H⟩ := reference_fold q T N w s ds fit.qFit lp rp past rest unused old
  let uu := {u with bp := acc.left.past}
  let vv := {v with bp := acc.right.past}
  obtain ⟨out,rows,sa,sb,OL,OE,ea,eb,VA,VB,M⟩ :=
    ConductorQuotientExponentTape.mounted_fixed_symbol_values clock fit s (fixedList ds) hg uu vv tail
  let retained : Retained := ⟨⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩,
    ⟨[],(canonicalBits w q).reverse⟩⟩
  let p := ports u v w w q clock.d.r tail
  have source := armed_is_mounted u v w w q clock.d.r _ _ tail acc.left acc.right X Y
  have M' : ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick (p.arm acc.left acc.right)
      (.running retained.divider retained.q (.done b sa sb)) out
      (ReducedAddTape.ConductorQuotientExponentTape.prepareCost w w+ConductorScalarSymbolTape.cost w out) := by
    change ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
      ((ports u v w w q clock.d.r tail).arm acc.left acc.right) _ _ _
    rw [source]
    exact M
  have R := prepared_to_reply b g clock.p clock.raw clock.external cycle base exp trial ⟨[(.prime,true)],[]⟩ retained sa sb M'
  have F := computed_list_to_reply g clock.p clock.raw clock.external cycle base exp trial ⟨[(.prime,true)],[]⟩ p _ _ H R
  exact ⟨receipts,retained,sa,sb,out,C,OL,OE,ea,eb,VA,VB,F⟩

theorem list_reference_symbol (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (ds : List SignedPacket)
    (u v : Mount) (tail : List Cell) (hg : arithmeticGate clock.d clock.q)
    (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (lp rp : List Bool) (past rest : List Command) (unused : List Packet) (old : List Receipt) :
    let q := clock.q
    let w := clock.w
    let b := symbolFlag clock.d.r T N (fixedList ds) q ((q-1)/clock.d.r)
    let request := Ending.controller clock (.split g trial true cycle base exp)
    let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    let final := if b then readyAt g clock.p clock.raw clock.external else framedAt g clock.p clock.raw clock.external false
    ∃ (receipts : List Receipt) (retained : Retained) (sa sb : ConductorScalarSymbolTape.Snap) (out : List Bool),
      receipts.length=ds.length+old.length ∧ out.length=w ∧ exponentFold out 0=(q-1)/clock.d.r ∧
      ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
        (.entry request (mounted_list ds q w s.left.val s.right.val lp rp past rest unused old)
          (ports u v w w q clock.d.r tail))
        (.continuing (.reply (.returned final f (.done b sa sb) ⟨[(.symbol,b)],[]⟩) retained)
          ⟨⟨.stop::(List.replicate ds.length .next++past),rest⟩,unused,receipts⟩)
        [.raw (.reply .symbol) b]
        (1+(listCost w ds+1)+(1+(ConductorQuotientExponentTape.prepareCost w w+
          ConductorScalarSymbolTape.cost w out+1)+3+if b then clock.p.length+6 else 0)) := by
  obtain ⟨recs,ret,sa,sb,out,C,L,E,_,_,_,_,H⟩ :=
    list_reference_symbol_values clock fit s ds u v tail hg g trial cycle base exp lp rp past rest unused old
  exact ⟨recs,ret,sa,sb,out,C,L,E,H⟩

end PrimeFieldFactorization.ConductorComputedBetaListSymbol
