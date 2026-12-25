import FactorizationAlgebra.PublicSerialIngress
import FactorizationAlgebra.PublicHigherStride
import FactorizationAlgebra.PublicSquarefreeFirst
import FactorizationAlgebra.SquarefreeResidual

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidual

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialIngress (FramedState serialFramedTick)
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (bank)
open PublicRemainderSettle (Wipe wipeCost)
set_option autoImplicit false
variable {C k : ℕ}

private def residualWiped (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

open PublicHigherStride (Copier)
open PublicHigherDerivativeGuard (loan)
open PublicHigherNormalizeRows (Row packets)

/-- Park exactly the heads not owned by the stride scan. The restored
row of the scan still owns the residual C; original F is here instead. -/
structure ResidualKeep where
  original : PackedHead
  b : WordHead
  spare : PackedHead
  w : PackedHead
  tags : PackedHead
  block : PackedHead
  count : WordHead

def residualKeep (v : PublicSquarefreeLayerFrame.Result) : ResidualKeep :=
  ⟨v.keep.row.output,v.keep.b,v.keep.spare,v.z,v.tags,v.block,v.count⟩

def residualSource (v : PublicSquarefreeLayerFrame.Result) : Row :=
  {v.keep.row with output := v.keep.nextC}

inductive ResidualState (C k : ℕ) where
  | prior (s : FramedState C k)
  | wipe (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (r : Row) (y : Wipe PackedCell)
  | stride (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (s : PublicHigherStride.State)

def retiredGuard (v : PublicSquarefreeLayerFrame.Result) : Bool :=
  v.keep.y.past.isEmpty && !v.keep.y.rest.isEmpty && v.keep.nextC.past.isEmpty

/-- The actual old unit lane is used for the root packet, not an anonymous blank. -/
def retiredWipe (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (v : PublicSquarefreeLayerFrame.Result) : ResidualState C k :=
  .wipe wire flag d w z (residualKeep v) (residualSource v)
    ⟨.begin,v.keep.y.past,v.keep.y.rest⟩

private def residualInlet : FramedState C k → Option (ResidualState C k)
  | .frame wire flag d w z true _ (.ready v) =>
    if retiredGuard v then some (retiredWipe wire flag d w z v) else none
  | _ => none

private def strideInlet (r : Row) (s : Wipe PackedCell) : PublicHigherStride.State :=
  if s.past.isEmpty && s.rest.isEmpty then
    .copying ⟨(loan r).1,true,[]⟩ (loan r).2
  else .invalid r ⟨s.past,s.rest⟩

def serialResidualTick (live : Lanes) : ResidualState C k → ResidualState C k × List Bool
  | .prior s =>
    match residualInlet s with
    | some v => (v,[])
    | none => let v := serialFramedTick live s; (.prior v.1,v.2)
  | .wipe wire flag d w z h r y =>
    if residualWiped y then (.stride wire flag d w z h (strideInlet r y),[])
    else let v := PublicRemainderSettle.wipeTick y; (.wipe wire flag d w z h r v.1,v.2)
  | .stride wire flag d w z h s =>
    let v := PublicHigherStride.tick s; (.stride wire flag d w z h v.1,v.2)

private theorem ready_residual (live : Lanes) (s : FramedState C k)
    (H : (residualInlet s).isSome = true) : serialFramedTick live s = (s,[]) := by
  cases s with
  | prior _ => simp [residualInlet] at H
  | unitWipe _ _ _ _ _ _ _ => simp [residualInlet] at H
  | frame wire flag d w z fromUnit keepPad f =>
    cases fromUnit <;> cases f <;> first | rfl | simp [residualInlet] at H

private theorem residual_wipe (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (h : ResidualKeep) (r : Row) (ys : List PackedCell) :
    ChargedSegment (serialResidualTick (C := C) live)
      (.wipe wire flag d w z h r ⟨.begin,[],ys⟩)
      (.stride wire flag d w z h (.copying ⟨(loan r).1,true,[]⟩ (loan r).2))
      [] (wipeCost ys.length+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick residualWiped
    (ResidualState.wipe (C := C) wire flag d w z h r) (fun y => ResidualState.stride (C := C) wire flag d w z h (strideInlet r y)) ?_ ?_ ?_
    _ _ ⟨.done,[],[]⟩ [] (PublicRemainderSettle.wipe_exact ys) rfl
  · intro y hy
    simp only [serialResidualTick,hy,Bool.false_eq_true,ite_false]
  · intro y hy
    simp only [serialResidualTick,hy,ite_true]
  · rintro ⟨m,ps,rs⟩ hy
    cases m <;> first | rfl | cases hy

private theorem on_residual_stride (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
    (s : PublicHigherStride.State) (t : ℕ) :
    execute (serialResidualTick (C := C) live) t (.stride wire flag d w z h s) =
      let q := execute PublicHigherStride.tick t s
      (.stride wire flag d w z h q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,serialResidualTick,ih]

def retiredStrideBudget (p degree : ℕ) (source root : PackedHead) : ℕ :=
  let n := PublicNonmonicPowerIngress.mountedWidth p
  (wipeCost (n+1)+1) + (PublicHigherDerivativeGuard.guardCost n source.rest.length (degree+1)+1+(root.rest.length+1))

/-- Shared post-admission wipe and stride; all heads are the ones in the
already accepted retired-unit and residual roles. -/
theorem stride_from_retired_wipe {p : ℕ} [Fact p.Prime] (live : Lanes)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (v : PublicSquarefreeLayerFrame.Result)
    (cs : List (ZMod p)) (cpos : cs ≠ []) (hz : (ofDense (cs++[1])).derivative=0)
    (Y : v.keep.y=bank ([1] : List (ZMod p))) (Cs : v.keep.nextC=bank (cs++[1]))
    (M : v.keep.row.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (B : (selectRoles v.keep.row.frame.roles v.keep.row.frame.tapes).t2.rest=[]) :
    let ys := denseCoefficientStride p (cs++[1])
    ChargedSegment (serialResidualTick (C := C) live) (retiredWipe wire flag d w z v)
      (.stride wire flag d w z (residualKeep v) (.done (residualSource v) (bank ys))) []
      (retiredStrideBudget p cs.length v.keep.nextC (bank ys)) ∧
    readPadded (bank ys).rest = some (ys.length-1,ofDense ys) ∧
      (ofDense (cs++[1])=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense (cs++[1])).natDegree) := by
  dsimp only
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let ys := denseCoefficientStride p (cs++[1])
  let r := residualSource v
  let h := residualKeep v
  have L : (paddedCoefficients [(1 : ZMod p)]).length=n+1 := by
    rw [PublicRemainderFinite.paddedSpan]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
    rfl
  have clean := residual_wipe (C := C) live wire flag d w z h r (paddedCoefficients [(1 : ZMod p)])
  rw [L] at clean
  have pk : r.output=⟨[],packets n ((cs++[1]).map ZMod.val)⟩ := by
    rw [show r.output=v.keep.nextC from rfl, Cs]
    rw [PublicHigherStride.mountedPackets]
    rfl
  have Hlen : 1<(cs++[1]).length := by simpa using List.length_pos_iff.mpr cpos
  have top : (cs++[1])[(cs++[1]).length-1]?.getD 0 = 1 := by
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel]
    rw [List.getElem?_append_right (Nat.le_refl cs.length)]
    simp
  obtain ⟨E,parse,power⟩ := PublicHigherStride.selected_packet_semantics (cs++[1]) Hlen top hz
  have vals : ∀ a ∈ (cs++[1]).map ZMod.val, a<p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt b
  have Run := PublicHigherStride.copy_from_loan r n p _ (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) vals pk M B
  dsimp only at Run
  rw [E] at Run
  obtain ⟨a,ha,A⟩ := Run
  have tail : ChargedSegment (serialResidualTick live)
      (.stride wire flag d w z h (.copying ⟨(loan r).1,true,[]⟩ (loan r).2))
      (.stride wire flag d w z h (.done r ⟨[],paddedCoefficients ys⟩)) []
      (PublicHigherDerivativeGuard.guardCost n v.keep.nextC.rest.length (cs.length+1)+1+
        ((paddedCoefficients ys).length+1)) :=
    ⟨a,by simpa only [r,residualSource,ys,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using ha,
      by rw [on_residual_stride (C := C) live wire flag d w z h _ a,A]⟩
  exact ⟨by simpa only [retiredStrideBudget,retiredWipe,Y,bank,List.nil_append] using clean.join tail,parse,power⟩

/-- Consume the actual returned residual C, replacing only the retired
unit-y lane by the canonical rewind-ready pth root. -/
theorem serial_unit_residual {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FramedState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (v : PublicSquarefreeLayerFrame.Result)
    (cs : List (ZMod p)) (cpos : cs ≠ []) (hz : (ofDense (cs++[1])).derivative=0)
    (Y : v.keep.y=bank ([1] : List (ZMod p))) (Cs : v.keep.nextC=bank (cs++[1]))
    (M : v.keep.row.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (B : (selectRoles v.keep.row.frame.roles v.keep.row.frame.tapes).t2.rest=[])
    (out : List Bool) (t : ℕ) {keepPad : Bool}
    (H : ChargedSegment (serialFramedTick live) s (.frame wire flag d w z true keepPad (.ready v)) out t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let ys := denseCoefficientStride p (cs++[1])
    let pkt := paddedCoefficients ys
    ChargedSegment (serialResidualTick live) (.prior s)
      (.stride wire flag d w z (residualKeep v) (.done (residualSource v) ⟨[],pkt⟩)) out
      (t+1+(wipeCost (n+1)+1)+
        (PublicHigherDerivativeGuard.guardCost n v.keep.nextC.rest.length (cs.length+1)+1+(pkt.length+1))) ∧
    readPadded pkt = some (ys.length-1,ofDense ys) ∧
      (ofDense (cs++[1])=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense (cs++[1])).natDegree) := by
  dsimp only
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let stop : FramedState C k := .frame wire flag d w z true keepPad (.ready v)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,M'⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (residualInlet s).isSome) (serialFramedTick live) (serialResidualTick live)
    ResidualState.prior (ready_residual live) (fun s hs => by cases D : residualInlet s with
      | none => simp [serialResidualTick,D]
      | some v => simp [D] at hs) j s stop out J
  have front : ChargedSegment (serialResidualTick live) (.prior s) (.prior stop) out t :=
    ⟨m,hm.trans hj,M'⟩
  have L : (paddedCoefficients [(1 : ZMod p)]).length=n+1 := by
    rw [PublicRemainderFinite.paddedSpan]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
    rfl
  have ne : paddedCoefficients [(1 : ZMod p)] ≠ [] := by
    intro N
    rw [N,List.length_nil] at L
    omega
  have gate : ChargedSegment (serialResidualTick live) (.prior stop)
      (retiredWipe wire flag d w z v) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,serialResidualTick,residualInlet,retiredGuard,stop,Y,Cs,bank,ne]
  obtain ⟨run,parse,power⟩ := stride_from_retired_wipe (C := C) live wire flag d w z v cs cpos hz Y Cs M B
  exact ⟨by simpa only [retiredStrideBudget,Nat.add_assoc,List.append_nil,bank] using (front.join gate).join run,
    parse,power⟩

private theorem derivative_of_initial_unit {p : ℕ} [Fact p.Prime] {F : (ZMod p)[X]}
    (hf : F.Monic) (s : SquarefreeInitialization p F) (positive : s.w ≠ 1)
    (unit : normalize (EuclideanDomain.gcd s.w s.c)=1) : s.c.derivative=0 := by
  let R := squarefreeInner s.w s.c 1 s.w_monic s.c_monic
  have residual_of_one (w c : (ZMod p)[X]) (hw : w.Monic) (hc : c.Monic) (h : w=1) :
      (squarefreeInner w c 2 hw hc).residual=c := by
    rw [squarefreeInner.eq_def]
    simp [h]
  obtain ⟨hy,hc,J⟩ := PublicSquarefreeFirst.first_inner_data s.w s.c s.w_monic s.c_monic positive
  have Q := congrArg Prod.snd J
  dsimp only at Q
  rw [residual_of_one _ _ hy hc unit,unit,divByMonic_one] at Q
  exact Q ▸ squarefreeResidual_derivative_zero p hf s R

/-- For the actual admitted initializer, an inner unit gcd emits W at
tag one and immediately contracts C on its original lane. The original
normalized input and the emitted frame are kept during contraction. -/
theorem serial_unit_first_and_residual {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (O : PublicQuotientComplete.Ports)
    (ws cs : List (ZMod p)) (wpos : ws ≠ []) (cpos : cs ≠ [])
    {F : (ZMod p)[X]} (hf : F.Monic) (init : SquarefreeInitialization p F)
    (iw : init.w=ofDense (ws++[1])) (ic : init.c=ofDense (cs++[1]))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (unit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let ys := denseCoefficientStride p (cs++[1])
    let pkt := paddedCoefficients ys
    ∃ (v : PublicSquarefreeLayerFrame.Result),
      ChargedSegment (serialResidualTick live) (.prior (.prior s))
        (.stride wire flag d w z (residualKeep v) (.done (residualSource v) ⟨[],pkt⟩)) out
        (t+(E.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          (wipeCost (PublicEuclidMonic.mountedWidth p+1)+1)+
          (PublicSquarefreeDisposition.tagCost true+1+
            PublicSquarefreeLayerFrame.frameBudgetMode (decide (p=2)) (PublicSquarefreeBlockCodec.words (ws++[1])))+
          1+(wipeCost (n+1)+1)+
          (PublicHigherDerivativeGuard.guardCost n (bank (cs++[1])).rest.length (cs.length+1)+1+
            (pkt.length+1))) ∧
      (∀ tail, readFactors 1 ((residualKeep v).block.rest++tail)=some ([(ofDense (ws++[1]),1)],tail)) ∧
      v.keep.y=bank ([1] : List (ZMod p)) ∧ v.count=⟨[],[]⟩ ∧
      (residualKeep v).original=O.normalized ∧ (residualSource v).output=bank (cs++[1]) ∧
      readPadded pkt = some (ys.length-1,ofDense ys) ∧
      (ofDense (cs++[1])=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense (cs++[1])).natDegree) ∧
      (residualSource v).frame.modulus=⟨[],canonicalBits n p⟩ ∧
      (selectRoles (residualSource v).frame.roles (residualSource v).frame.tapes).t2.rest=[] ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (i : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) O l i := by
  dsimp only
  obtain ⟨v,T,deg,_,Y,Cs,F₀,_,M,B,parse,count,_,layout⟩ :=
    PublicSerialIngress.serial_unit_inner_layer live s wire flag d w z O ws cs wpos E same unit out t H
  have pos : init.w ≠ 1 := by
    intro W
    have D := deg
    rw [← iw,W,natDegree_one] at D
    exact (Nat.lt_irrefl _ D)
  have hz := derivative_of_initial_unit hf init pos (by rwa [iw,ic])
  rw [ic] at hz
  obtain ⟨U,read,D⟩ := serial_unit_residual live (.prior s) wire flag d w z v cs cpos hz Y Cs M B out _ T
  rw [Cs] at U
  exact ⟨v,U,parse,Y,count,F₀,Cs,read,D,M,B,layout⟩

def restartRow (r : Row) (next : PackedHead) : Row := {r with output := next}

inductive RestartState (C k : ℕ) where
  | prior (s : ResidualState C k)
  | guard (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
      (previous : PackedHead) (s : PublicHigherDerivativeGuard.State)

private def restartInlet : ResidualState C k → Option (RestartState C k)
  | .stride wire flag d w z h (.done r next) =>
    let a := PublicHigherDerivativeGuard.loan (restartRow r next)
    some (.guard wire flag d w z h r.output (.scanning a.1 a.2))
  | _ => none

def restartTick (live : Lanes) : RestartState C k → RestartState C k × List Bool
  | .prior s =>
    match restartInlet s with
    | some a => (a,[])
    | none => let a := serialResidualTick live s; (.prior a.1,a.2)
  | .guard wire flag d w z h previous s =>
    let a := PublicHigherDerivativeGuard.tick s
    (.guard wire flag d w z h previous a.1,a.2)

private theorem restart_idle (live : Lanes) (s : ResidualState C k)
    (H : (restartInlet s).isSome = true) : serialResidualTick live s = (s,[]) := by
  cases s with
  | prior _ => simp [restartInlet] at H
  | wipe _ _ _ _ _ _ _ _ => simp [restartInlet] at H
  | stride wire flag d w z h a => cases a <;> first | rfl | simp [restartInlet] at H

private theorem on_restart_guard (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
    (previous : PackedHead) (s : PublicHigherDerivativeGuard.State) (t : ℕ) :
    execute (restartTick (C := C) live) t (.guard wire flag d w z h previous s)=
      let q := execute PublicHigherDerivativeGuard.tick t s
      (.guard wire flag d w z h previous q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,restartTick,ih]

/-- At the literal completion of a contraction, recheck the derivative
on its returned packet. The old residual, serial input, and emitted
block remain parked. No old flag, remount, or unearned workspace is used. -/
theorem restart_from_contracted {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : ResidualState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (r : Row)
    (ys : List (ZMod p)) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialResidualTick live) s
      (.stride wire flag d w z h (.done r (bank ys))) out t)
    (M : r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩)
    (B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[]) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let row := restartRow r (bank ys)
    let zero := !PublicHigherDerivativeGuard.derivativeSeen p 0 (ys.map ZMod.val)
    ChargedSegment (restartTick live) (.prior s)
      (.guard wire flag d w z h r.output (.ready zero row)) out
      (t+1+(PublicHigherDerivativeGuard.guardCost n row.output.rest.length ys.length+1)) ∧
    (zero=true ↔ (ofDense ys).derivative=0) := by
  dsimp only
  let row := restartRow r (bank ys)
  let stop : ResidualState C k := .stride wire flag d w z h (.done r (bank ys))
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let zero := !PublicHigherDerivativeGuard.derivativeSeen p 0 (ys.map ZMod.val)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (restartInlet s).isSome) (serialResidualTick live) (restartTick live)
    RestartState.prior (restart_idle live) (fun s hs => by cases D : restartInlet s with
      | none => simp [restartTick,D]
      | some v => simp [D] at hs) j s stop out J
  have front : ChargedSegment (restartTick live) (.prior s) (.prior stop) out t :=
    ⟨m,hm.trans hj,K⟩
  let a := PublicHigherDerivativeGuard.loan row
  have gate : ChargedSegment (restartTick (C := C) live) (.prior stop)
      (.guard wire flag d w z h r.output (.scanning a.1 a.2)) [] 1 :=
    ⟨1,by decide,rfl⟩
  have pk : row.output=⟨[],packets n (ys.map ZMod.val)⟩ := by
    rw [PublicHigherStride.mountedPackets]
    rfl
  have vals : ∀ a ∈ ys.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt b
  obtain ⟨q,hq,Q⟩ := PublicHigherDerivativeGuard.scanning_exact row n p _ (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) vals pk M B
  have tail : ChargedSegment (restartTick (C := C) live)
      (.guard wire flag d w z h r.output (.scanning a.1 a.2))
      (.guard wire flag d w z h r.output (.ready zero row)) []
      (PublicHigherDerivativeGuard.guardCost n row.output.rest.length ys.length+1) :=
    ⟨q,by simpa only [List.length_map] using hq,by rw [on_restart_guard,Q]⟩
  refine ⟨by simpa only [List.append_nil] using (front.join gate).join tail,?_⟩
  cases hit : PublicHigherDerivativeGuard.derivativeSeen p 0 (ys.map ZMod.val) <;>
    simpa [hit] using PublicHigherDerivativeGuard.derivative_zero ys

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidual
