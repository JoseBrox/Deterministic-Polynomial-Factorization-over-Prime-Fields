import FactorizationAlgebra.PublicHigherCutoffRoute

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeRoute

open Polynomial
open PrimeFieldFactorization.PublicDispatcher (small sizeB)
open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense readCanonicalBits)
open PrimeFieldFactorization.PublicFactorInputCodec (rawWord paddedCoefficients)
open PublicHigherDerivativeGuard (normalizedCoeffs derivativeSeen guardCost)
open PublicHigherNormalizeRows (Row packetResult fixedRaw rowBudget packets)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffBase (baseBits)
open PublicHigherCutoffFourth (fourthBits before_switch fourthBudget)
open PublicHigherCutoffScale (thresholdWire constantWord scaleBudget)
open PublicHigherCutoffOrder (compareCost)
open ConductorLiveAccumulation (Layout)
open UnaryIndexTape (start ready value)
open ResultReissue (exponentFold)

section Origin

variable {p : ℕ} [Fact p.Prime]

def originRow (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool)
    (l : Layout) (last : ℕ) (master : WordHead) : Row :=
  ⟨l.frame (PublicNonmonicPowerIngress.mountedWidth p) p last [],master,
    ⟨[],framedWords (PublicHigherLeadingCapture.words pre lead)⟩,
    ⟨[],packetResult pre lead⟩,fixedRaw pre lead e⟩

/-- Only proof evidence: the row is the original normalization
witness, not a second run with equal coefficient values. -/
def Origin (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (r : Row) : Prop :=
  ∃ (l : Layout) (last : ℕ) (master : WordHead),
    r = originRow pre lead e l last master ∧
    exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
    master.rest = canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (lead⁻¹).val

private theorem packet_values (ys : List (ZMod p)) :
    packets (PublicNonmonicPowerIngress.mountedWidth p) (ys.map ZMod.val) = paddedCoefficients ys := by
  induction ys with
  | nil => rfl
  | cons c cs ih =>
      change packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val) ++
        packets (PublicNonmonicPowerIngress.mountedWidth p) (cs.map ZMod.val) =
        packet (rawWord c++[false])++paddedCoefficients cs
      rw [← PublicNonmonicPowerIngress.padded_word c,ih]

theorem origin_reads (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (r : Row)
    (H : Origin pre lead e r) :
    r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
    r.output = ⟨[],packets (PublicNonmonicPowerIngress.mountedWidth p)
      ((normalizedCoeffs pre lead).map ZMod.val)⟩ ∧
    (selectRoles r.frame.roles r.frame.tapes).t2.rest = [] := by
  obtain ⟨l,last,master,rfl,_,_,_⟩ := H
  refine ⟨PublicNonmonicNormalizedLower.liveModulus l _ p last [],?_,?_⟩
  · rw [packet_values]
    rfl
  · simp [originRow,Layout.frame,cycleFrameAt,select_issue]

def routeBudget (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (C : ℕ) (xs ys : List Bool) : ℕ :=
  let bits := baseBits (flatBaseMixedProduct xs ys)
  let threshold := flatBaseMixedProduct (fourthBits bits) (constantWord C)
  rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
    +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
    +(2*(flatBaseMixedProduct xs ys).length+14)
    +fourthBudget xs.length ys.length bits
    +scaleBudget C (flatBaseMixedProduct bits bits).length (flatBaseMixedProduct bits bits).length
      (fourthBits bits).length
    +1+compareCost (PublicNonmonicPowerIngress.mountedWidth p) threshold.length+1

/-- Assemble the already checked cutoff stages while retaining the
normalizer's actual layout witness and the short modulus ruler returned
by the original width counter. The normalizer appears once. -/
theorem raw_cutoff_origin_short {k : ℕ} (C : ℕ) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      Origin pre lead e r ∧
      ChargedSegment PublicHigherCutoffRoute.tick
        (PublicHigherCutoffRoute.fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (PublicHigherCutoffRoute.route (small C p pre.length) ⟨[],[]⟩ r (ready [] xs) (ready [] ys) z)
        out (routeBudget pre lead e C xs ys) ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      (value ys = PublicNonmonicPowerIngress.mountedWidth p ∧
        PublicNonmonicPowerIngress.mountedWidth p < 2^ys.length ∧
        2^ys.length ≤ 2*PublicNonmonicPowerIngress.mountedWidth p) := by
  let m := PublicNonmonicPowerIngress.mountedWidth p
  let n₀ := pre.length-1
  have hn : n₀+1 = pre.length := by dsimp [n₀]; omega
  have hm : 2 ≤ m := by
    change 2 ≤ Nat.clog 2 p + 1
    have H := Nat.clog_pos (b := 2) (by decide) (Fact.out : Nat.Prime p).one_lt
    omega
  let word := canonicalBits m p
  have hlen : word.length = m := canonicalBits_length _ _
  obtain ⟨e,l,last,master,out,hExp,hEL,hM,H⟩ := PublicHigherNormalizeRows.raw_normalized pre lead h hl
  let r := originRow pre lead e l last master
  have hOrg : Origin pre lead e r := ⟨l,last,master,rfl,hExp,hEL,hM⟩
  have hMod : r.frame.modulus = ⟨[],word⟩ := (origin_reads pre lead e r hOrg).1
  have hd : r.fixed.degree = ⟨[],List.replicate (n₀+1) true⟩ := by rw [hn]; rfl
  obtain ⟨xs,hx,dExtent,deg⟩ :=
    PublicHigherCutoffDegree.from_normalized_extent _ r out _ n₀ H hd
  change value xs = (n₀+1)+1 at hx
  change xs.length ≤ (n₀+1)+1 at dExtent
  rw [hn] at hx dExtent deg
  obtain ⟨ys,hy,_,short,width⟩ :=
    PublicHigherCutoffWidth.from_degree_extent_short _ r (ready [] xs) out _ word
      (hlen.symm ▸ hm) deg hMod
  rw [hlen] at hy short width
  obtain ⟨seed,ph,hX,hY,hB,_,_,load⟩ := PublicHigherCutoffOperands.sized_to_schoolbook_seed _
    r xs ys out a b w _ width X Y B
  obtain ⟨u,T,HM⟩ := PublicHigherCutoffProduct.from_operands _ _ r xs ys out seed load ph hX hY hB
  have hVal := T.value
  rw [PublicHigherCutoffProduct.represented_counter xs,PublicHigherCutoffProduct.represented_counter ys,hx,hy] at hVal
  obtain ⟨v,hV,hOff,hPhase,_,_,HBase⟩ := PublicHigherCutoffBase.from_product _ _ r
    (ready [] xs) (ready [] ys) u _ out T.phase T.product HM
  let bits := baseBits (flatBaseMixedProduct xs ys)
  have hBase : represented id bits = sizeB p pre.length := by
    change represented id (baseBits (flatBaseMixedProduct xs ys)) = 20 + (pre.length+1)*m
    rw [PublicHigherCutoffBase.baseBits_value,hVal,Nat.add_comm]
  have X' : WordBitView (v.bank 0) ⟨[],xs⟩ := by rw [hOff 0 (by decide)]; exact T.left
  have Y' : WordBitView (v.bank 1) ⟨[],ys⟩ := by rw [hOff 1 (by decide)]; exact T.right
  have B' (j : Fin 3) : WordBitView (v.bank (Fin.natAdd 3 j)) ⟨[],[]⟩ := by
    have E : Fin.natAdd 3 j ≠ (2 : Fin 6) := by
      intro q
      have z := congrArg Fin.val q
      change 3+j.val = 2 at z
      omega
    rw [hOff _ E]
    exact T.clean j
  obtain ⟨q,R,hPower,_,_,HFourth⟩ := PublicHigherCutoffFourth.from_base_ready _ _ r
    (ready [] xs) (ready [] ys) v xs ys bits out X' Y' hV (B' 0) (B' 1) (B' 2) HBase
  rw [hBase] at hPower
  obtain ⟨z,hPhase,hThreshold,hScale,_,_,HScale,views⟩ :=
    PublicHigherCutoffScale.from_fourth_with_views C _ r
    (ready [] xs) (ready [] ys) q bits out _ R HFourth
  rw [hPower] at hScale
  obtain ⟨z',hZ,hOff,_,_,HOrder⟩ := PublicHigherCutoffOrder.from_threshold _ _ r
    (ready [] xs) (ready [] ys) z word _ out hPhase hMod hThreshold HScale
  rw [show represented id word = p from
    readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p),hScale,hlen] at HOrder
  have tag' : PublicHigherCutoffScale.TagPairBlank z' := by
    change WordBitView (z'.bank (thresholdWire 3)) ⟨[],[]⟩
    rw [hOff _ (by decide : thresholdWire 3 ≠ thresholdWire 2)]
    exact views (thresholdWire 3)
  have L (as bs : List Bool) : (flatBaseMixedProduct as bs).length=as.length+bs.length := by
    simp [flatBaseMixedProduct,canonicalBits_length]
  have extent : (fourthBits bits).length ≤ 4*(pre.length+m+6) := by
    have H₄ : (fourthBits bits).length=4*bits.length := by
      simp only [fourthBits,L]
      omega
    rw [H₄]
    dsimp only [bits]
    rw [PublicHigherCutoffBase.baseBits_length,L]
    omega
  have retained := PublicHigherCutoffScale.ScaleViews.retainWithinAfterCompare
    (valid := fun bits => bits.length ≤ 4*(pre.length+m+6)) views hZ hOff extent
  exact ⟨e,r,out,xs,ys,z',hOrg,
    PublicHigherCutoffRoute.from_comparison _ _ r (ready [] xs) (ready [] ys) z'
      (small C p pre.length) ⟨[],[]⟩ out HOrder,tag',retained,⟨hy,short⟩⟩

/-- The legacy origin receipt forgets only the counted modulus-width facts. -/
theorem raw_cutoff_origin {k : ℕ} (C : ℕ) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      Origin pre lead e r ∧
      ChargedSegment PublicHigherCutoffRoute.tick
        (PublicHigherCutoffRoute.fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (PublicHigherCutoffRoute.route (small C p pre.length) ⟨[],[]⟩ r (ready [] xs) (ready [] ys) z)
        out (routeBudget pre lead e C xs ys) ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) := by
  obtain ⟨e,r,out,xs,ys,z,H,R,T,V,_⟩ := raw_cutoff_origin_short C pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,H,R,T,V⟩

end Origin

inductive State (C k : ℕ) where
  | prior (s : PublicHigherCutoffRoute.State C k)
  | small (s : PublicHigherDerivativeGuard.State) (blank : PackedHead)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
  | large (s : PublicHigherStride.State)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match s with
      | .smallPending a out d w z => (.small a out d w z,[])
      | .largeRegular a d w z => (.large a d w z,[])
      | _ =>
          let a := PublicHigherCutoffRoute.tick s
          (.prior a.1,a.2)
  | .small s out d w z =>
      let a := PublicHigherDerivativeGuard.tick s
      (.small a.1 out d w z,a.2)
  | s@(.large _ _ _ _) => (s,[])

private def routed {C k : ℕ} : PublicHigherCutoffRoute.State C k → Bool
  | .smallPending _ _ _ _ _ | .largeRegular _ _ _ _ => true
  | _ => false

private theorem routed_idle {C k : ℕ} (s : PublicHigherCutoffRoute.State C k) (h : routed s = true) :
    PublicHigherCutoffRoute.tick s = (s,[]) := by cases s <;> simp_all [routed,PublicHigherCutoffRoute.tick]

private theorem routed_go {C k : ℕ} (s : PublicHigherCutoffRoute.State C k) (h : routed s = false) :
    tick (.prior s) = (.prior (PublicHigherCutoffRoute.tick s).1,(PublicHigherCutoffRoute.tick s).2) := by
  cases s <;> first | rfl | simp [routed] at h

private theorem small_lift {C k : ℕ} (t : ℕ) (s : PublicHigherDerivativeGuard.State)
    (out : PackedHead) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) :
    execute (tick (C := C)) t (.small s out d w z) =
      let a := execute PublicHigherDerivativeGuard.tick t s
      (.small a.1 out d w z,a.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

def scanBudget (n : ℕ) (r : Row) (xs : List Nat) := 1+(guardCost n r.output.rest.length xs.length+1)

def reached {C k : ℕ} (flag zero : Bool) (r : Row) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) : State C k :=
  if flag then .small (.ready zero r) ⟨[],[]⟩ d w z
  else .large (.regular r ⟨[],[]⟩) d w z

/-- Process the selected preprocessor. The small arm scans the same
normalized row; the large arm has no scan or normalization replay. -/
theorem from_routed {C k : ℕ} (s : PublicHigherCutoffRoute.State C k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (flag : Bool) (out : List Bool) (n p : ℕ) (xs : List Nat)
    (hp : 0 < p) (fit : p < 2^n) (ha : ∀ a ∈ xs, a < p)
    (pk : r.output = ⟨[],packets n xs⟩) (hm : r.frame.modulus = ⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest = [])
    (H : ChargedSegment PublicHigherCutoffRoute.tick s
      (PublicHigherCutoffRoute.route flag ⟨[],[]⟩ r d w z) out t) :
    ChargedSegment tick (.prior s) (reached flag (!derivativeSeen p 0 xs) r d w z) out
      (t+1+(if flag then scanBudget n r xs else 0)) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch routed PublicHigherCutoffRoute.tick tick State.prior
    routed_idle routed_go _ _ _ _ hI
  cases flag with
  | false =>
      have gate : execute tick 1 (.prior (PublicHigherCutoffRoute.route false ⟨[],[]⟩ r d w z : PublicHigherCutoffRoute.State C k)) =
          (.large (.regular r ⟨[],[]⟩) d w z,[]) := rfl
      refine ⟨j+1,by simp; omega,?_⟩
      simp only [execute_add,hJ,gate,List.append_nil]
      rfl
  | true =>
      let s₀ : PublicHigherNormalizeRows.State := .ready r
      have start : ChargedSegment PublicHigherNormalizeRows.tick s₀ (.ready r) [] 0 := ⟨0,by decide,rfl⟩
      obtain ⟨a,haT,hA⟩ := PublicHigherDerivativeGuard.ready_exact s₀ r [] 0 start n p xs hp fit ha pk hm blank
      have gate : execute tick 1 (.prior (PublicHigherCutoffRoute.route true ⟨[],[]⟩ r d w z : PublicHigherCutoffRoute.State C k)) =
          (.small (.prior s₀) ⟨[],[]⟩ d w z,[]) := rfl
      refine ⟨j+1+a,by simp only [ite_true,scanBudget,Nat.zero_add] at haT ⊢; omega,?_⟩
      simp only [execute_add,hJ,gate,small_lift,hA,List.append_nil,reached,ite_true]

section Raw

variable {p k : ℕ} [Fact p.Prime]

def fromRaw (C p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State C k :=
  .prior (PublicHigherCutoffRoute.fromRaw C p src a b w)

/-- Keep the measured modulus ruler from raw input through the selected
derivative branch, with the original emissions and charge. -/
theorem raw_derivative_route_short (C : ℕ) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let ys' := (normalizedCoeffs pre lead).map ZMod.val
      let flag := small C p pre.length
      let zero := !derivativeSeen p 0 ys'
      Origin pre lead e r ∧
      (zero = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0) ∧
      (flag = false → zero = false) ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (reached flag zero r (ready [] xs) (ready [] ys) z) out
        (routeBudget pre lead e C xs ys+1+
          (if flag then scanBudget (PublicNonmonicPowerIngress.mountedWidth p) r ys' else 0)) ∧
      PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      (value ys = PublicNonmonicPowerIngress.mountedWidth p ∧
        PublicNonmonicPowerIngress.mountedWidth p < 2^ys.length ∧
        2^ys.length ≤ 2*PublicNonmonicPowerIngress.mountedWidth p) := by
  let ys' := (normalizedCoeffs pre lead).map ZMod.val
  obtain ⟨e,r,out,xs,ys,z,H,R,T,V,short⟩ := raw_cutoff_origin_short C pre lead h hl a b w X Y B
  obtain ⟨hMod,hP,hBlank⟩ := origin_reads pre lead e r H
  have fit := PublicNonmonicPowerIngress.mountedWidth_fits p
  have ha : ∀ a ∈ ys', a < p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt b
  have hZero : (!derivativeSeen p 0 ys') = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0 := by
    rw [Bool.not_eq_true']
    exact PublicHigherDerivativeGuard.derivative_zero _
  refine ⟨e,r,out,xs,ys,z,H,hZero,?_,
    from_routed _ _ r (ready [] xs) (ready [] ys) z (small C p pre.length) out
      (PublicNonmonicPowerIngress.mountedWidth p) p ys' (Fact.out : p.Prime).pos fit ha hP hMod hBlank R,T,V,short⟩
  intro F
  apply Bool.eq_false_iff.mpr
  intro Z
  exact PublicHigherCutoffRoute.large_normalized_derivative_ne_zero C hC pre lead h hl F (hZero.mp Z)

/-- The legacy derivative-route receipt forgets only the measured-width facts. -/
theorem raw_derivative_route (C : ℕ) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let ys' := (normalizedCoeffs pre lead).map ZMod.val
      let flag := small C p pre.length
      let zero := !derivativeSeen p 0 ys'
      Origin pre lead e r ∧
      (zero = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0) ∧
      (flag = false → zero = false) ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (reached flag zero r (ready [] xs) (ready [] ys) z) out
        (routeBudget pre lead e C xs ys+1+
          (if flag then scanBudget (PublicNonmonicPowerIngress.mountedWidth p) r ys' else 0)) ∧
      PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) := by
  obtain ⟨e,r,out,xs,ys,z,H,Z,N,R,T,V,_⟩ :=
    raw_derivative_route_short C hC pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,H,Z,N,R,T,V⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeRoute
