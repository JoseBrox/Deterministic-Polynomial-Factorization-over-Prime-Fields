import FactorizationAlgebra.PublicQuotientFresh

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientRaw

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed fixedRaw packetResult)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (Ports bank bankRow)
open PublicRemainderSecond (blank)
open PublicRemainderDecision (zeroCostTotal finishCost)
open PublicHigherDerivativeRows (derivativePacket)
open PublicRemainderCancel (crossCoeffs)
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly)
set_option maxHeartbeats 1500000

abbrev Chain := PublicEuclidChain.State
abbrev Cycle := PublicRemainderCycle.State
abbrev Settle := PublicRemainderSettle.State
abbrev width := PublicQuotientFresh.mountedWidth

private theorem next {S : Type} {step : S → S × List Bool} {s z t : S} {a b : List Bool}
    (T : step s=(z,a)) (n : Nat) (E : execute step n z=(t,b)) :
    execute step (n+1) s=(t,a++b) := by simp only [execute.eq_2,T,E]

/-- A measured original cycle with a still-active endpoint cannot
have crossed a stable done state early. Lift its real ticks without
inserting the Euclidean terminal/rotation switch. -/
theorem lift_active_cycle {s z : Cycle} {ev : List Bool} {n : Nat}
    (H : execute PublicRemainderCycle.tick n s=(z,ev))
    (K : PublicEuclidChain.afterRemainder z=none) :
    execute PublicEuclidChain.tick n (.remainder s)=(.remainder z,ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    have W : PublicEuclidChain.afterRemainder s=none := by
      cases E : PublicEuclidChain.afterRemainder s with
      | none => rfl
      | some v =>
        have I : PublicRemainderCycle.tick s=(s,[]) := by
          cases s <;> first | rfl | simp [PublicEuclidChain.afterRemainder] at E
        have idle : ∀ k, execute PublicRemainderCycle.tick k s=(s,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k h => exact next I k h
        have J : s=z := congrArg Prod.fst ((idle (n+1)).symm.trans H)
        rw [J,K] at E
        contradiction
    have X : (execute PublicRemainderCycle.tick n (PublicRemainderCycle.tick s).1).1=z :=
      congrArg Prod.fst H
    have Y : (PublicRemainderCycle.tick s).2++
        (execute PublicRemainderCycle.tick n (PublicRemainderCycle.tick s).1).2=ev :=
      congrArg Prod.snd H
    have A : PublicEuclidChain.tick (.remainder s)=
        (.remainder (PublicRemainderCycle.tick s).1,(PublicRemainderCycle.tick s).2) := by
      simp only [PublicEuclidChain.tick,W]
    rw [← Y]
    exact next A n (ih (Prod.ext X rfl))

section Field
variable {p : Nat} [Fact p.Prime]

noncomputable def normalized (pre : List (ZMod p)) (a : ZMod p) : (ZMod p)[X] := ofDense (pre++[a])*C a⁻¹
def normPrefix (pre : List (ZMod p)) (a : ZMod p) : List (ZMod p) := pre.map (· * a⁻¹)

theorem normalized_rows (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    normalizedCoeffs pre a=normPrefix pre a++[1] := by simp [normalizedCoeffs,normPrefix,ha]

noncomputable def pseudo₁ (F : (ZMod p)[X]) : (ZMod p)[X] :=
  let G := F.derivative
  F*C G.leadingCoeff-X^(F.natDegree-G.natDegree)*G

noncomputable def wantGcd (F : (ZMod p)[X]) : (ZMod p)[X] := normalize (EuclideanDomain.gcd F F.derivative)

/-- Exact positive-degree stop, preserving the original row and
the real divisor, leading word, and fully reclaimed work lanes. -/
def divisorStop (O : Ports) (l : Layout) (i : Nat) (gs : List (ZMod p)) (b : ZMod p) :
    PublicEuclidChain.Stop :=
  .divisor (bankRow (p := p) O l i) (bank (gs++[b])) ⟨[],[]⟩ ⟨[],canonicalBits (width p) b.val⟩ blank

def StopRun (O : Ports) (target : (ZMod p)[X]) (s : Chain) (ev : List Bool) : Prop :=
  ∃ (l : Layout) (i : Nat) (gs : List (ZMod p)) (b : ZMod p) (t : Nat),
    gs≠[] ∧ b≠0 ∧ normalize (ofDense (gs++[b]))=target ∧
    execute PublicEuclidChain.tick t s=(.done (divisorStop O l i gs b),ev)

theorem StopRun.prepend {O : Ports} {T : (ZMod p)[X]} {s z : Chain}
    {a b : List Bool} {n : Nat} (H : execute PublicEuclidChain.tick n s=(z,a))
    (R : StopRun O T z b) : StopRun O T s (a++b) := by
  obtain ⟨l,i,gs,c,t,ne,nc,e,A⟩ := R
  exact ⟨l,i,gs,c,n+t,ne,nc,e,by simp only [execute_add,H,A]⟩

private theorem degree_top (xs : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (xs++[a])).natDegree=xs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs a ha)]
  simp

/-- The actual raw continuation can finish at either supported
Euclidean stop, with its precise physical interpretation preserved. -/
def PhysicalRun (O : Ports) (target : (ZMod p)[X]) (s : Chain) (ev : List Bool) : Prop :=
  ∃ (z : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (t : Nat),
    execute PublicEuclidChain.tick t s=(.done z,ev) ∧
    PublicEuclidChain.Physical O.word O.fixed O.original O.normalized z P ∧ normalize P=target

theorem PhysicalRun.prepend {O : Ports} {T : (ZMod p)[X]} {s z : Chain}
    {a b : List Bool} {n : Nat} (H : execute PublicEuclidChain.tick n s=(z,a))
    (R : PhysicalRun O T z b) : PhysicalRun O T s (a++b) := by
  obtain ⟨stop,P,t,E,phys,K⟩ := R
  exact ⟨stop,P,n+t,by simp only [execute_add,H,E],phys,K⟩

private theorem from_receipt {O : Ports} {T F G : (ZMod p)[X]} {s : Chain} {d : Nat}
    (H : PublicEuclidChain.Receipt d s O.word O.fixed O.original O.normalized F G)
    (E : normalize (EuclideanDomain.gcd F G)=T) : PhysicalRun O T s [] :=
  ⟨H.stop,H.value,H.budget,H.at_budget,H.physical,H.gcd.trans E⟩

theorem PhysicalRun.as_divisor {O : Ports} {T : (ZMod p)[X]} {s : Chain} {ev : List Bool}
    (H : PhysicalRun O T s ev) (N : T≠1) : StopRun O T s ev := by
  obtain ⟨stop,P,t,E,phys,K⟩ := H
  cases phys with
  | divisor l old gs b ne hb => exact ⟨l,old,gs,b,t,ne,hb,K,E⟩
  | unit l old g b a ha =>
    have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
    exact (N (K.symm.trans (normalize_eq_one.mpr U))).elim

def unitStop (O : Ports) (l : Layout) (i : Nat) (oldG : List PackedCell)
    (b : WordHead) (a : ZMod p) : PublicEuclidChain.Stop :=
  .unit (bankRow (p := p) O l i) ⟨[],oldG⟩ (bank [a]) b blank

/-- A normalized unit comes from the actual scalar stop. The retired
G is a real rewound owned lane, not an arbitrary supplied head. -/
theorem PhysicalRun.as_unit {O : Ports} {s : Chain} {ev : List Bool}
    (H : PhysicalRun O (1 : (ZMod p)[X]) s ev) :
    ∃ (l : Layout) (i : Nat) (oldG : List PackedCell) (b : WordHead) (a : ZMod p) (t : Nat),
      a≠0 ∧ execute PublicEuclidChain.tick t s=(.done (unitStop O l i oldG b a),ev) := by
  obtain ⟨stop,P,t,E,phys,K⟩ := H
  cases phys with
  | divisor l old gs b ne hb =>
    have U : IsUnit (ofDense (gs++[b])) := normalize_eq_one.mp K
    have D := Polynomial.isUnit_iff_degree_eq_zero.mp U
    rw [degree_eq_natDegree U.ne_zero,degree_top _ _ hb] at D
    exact (ne (List.length_eq_zero_iff.mp (WithBot.coe_eq_coe.mp D))).elim
  | unit l old g b a ha => exact ⟨l,old,g,b,a,t,ha,E⟩

private theorem singleton_poly (a : ZMod p) : ofDense [a]=C a := by
  ext i
  change ([a] : List (ZMod p))[i]?.getD 0=(C a).coeff i
  rw [coeff_C]
  cases i <;> simp

private theorem constant_gcd (G : (ZMod p)[X]) (a : ZMod p) (ha : a≠0) :
    normalize (EuclideanDomain.gcd G (C a))=1 := by
  have V : normalize (EuclideanDomain.gcd G (C a))=normalize (C a) := by
    apply normalize_eq_normalize
    · exact EuclideanDomain.gcd_dvd_right _ _
    · refine ⟨C a⁻¹*EuclideanDomain.gcd G (C a),?_⟩
      rw [← mul_assoc,← C_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
  exact V.trans (normalize_eq_one.mpr U)

private theorem norm_gcd_comm (R G : (ZMod p)[X]) :
    normalize (EuclideanDomain.gcd R G)=normalize (EuclideanDomain.gcd G R) := by
  apply normalize_eq_normalize
  · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)

private theorem paid_weaken {S : Type} {tick : S→S×List Bool} {s z : S}
    {ev : List Bool} {n N : Nat} (C : ChargedSegment tick s z ev n) (h : n≤N) :
    ChargedSegment tick s z ev N := by
  obtain ⟨t,k,E⟩ := C
  exact ⟨t,k.trans h,E⟩

/-- The selected Euclidean stop and physical ownership with a
proof-clock cap on the actual underlying run, not extra execution. -/
def BoundedPhysicalRun (bound : Nat) (O : Ports) (target : (ZMod p)[X]) (s : Chain)
    (ev : List Bool) : Prop :=
  ∃ (z : PublicEuclidChain.Stop) (P : (ZMod p)[X]),
    ChargedSegment PublicEuclidChain.tick s (.done z) ev bound ∧
    PublicEuclidChain.Physical O.word O.fixed O.original O.normalized z P ∧ normalize P=target

theorem BoundedPhysicalRun.forget {bound : Nat} {O : Ports} {T : (ZMod p)[X]}
    {s : Chain} {ev : List Bool} (R : BoundedPhysicalRun bound O T s ev) : PhysicalRun O T s ev := by
  obtain ⟨z,P,⟨t,_,E⟩,A,K⟩ := R
  exact ⟨z,P,t,E,A,K⟩

theorem BoundedPhysicalRun.weaken {n N : Nat} {O : Ports} {T : (ZMod p)[X]}
    {s : Chain} {ev : List Bool} (R : BoundedPhysicalRun n O T s ev) (h : n≤N) :
    BoundedPhysicalRun N O T s ev := by
  obtain ⟨z,P,A,B,C⟩ := R
  exact ⟨z,P,paid_weaken A h,B,C⟩

theorem BoundedPhysicalRun.prepend {n N : Nat} {O : Ports} {T : (ZMod p)[X]}
    {s z : Chain} {a b : List Bool} (A : ChargedSegment PublicEuclidChain.tick s z a n)
    (R : BoundedPhysicalRun N O T z b) : BoundedPhysicalRun (n+N) O T s (a++b) := by
  obtain ⟨stop,P,B,C,D⟩ := R
  exact ⟨stop,P,A.join B,C,D⟩

def rotationBound (p N : Nat) : Nat :=
  PublicEuclidRotation.rotateCost (width p) (N*(width p+1))+2

private theorem packCap (xs : List (ZMod p)) {N : Nat} (size : xs.length≤N) :
    (paddedCoefficients xs).length≤N*(width p+1) := by
  rw [PublicRemainderFinite.paddedSpan]
  exact Nat.mul_le_mul_right _ size

private theorem rotate_le {p N l : Nat} (h : l≤N*(width p+1)) :
    0+PublicEuclidRotation.rotateCost (width p) l+1+1≤rotationBound p N := by
  unfold rotationBound PublicEuclidRotation.rotateCost PublicHigherLeadingCapture.cost
  omega

private theorem from_live_again (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hg : gs≠[]) (hb : b≠0) (ha : a≠0)
    (eligible : (ofDense (gs++[b])).natDegree≤(ofDense (pre++[a])).natDegree)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) (N : Nat) (span : (pre++[a]).length≤N) :
    BoundedPhysicalRun (PublicEuclidChain.spanBudget p N) O T (.remainder (.running (PublicRemainderCycle.body (bankRow (p := p) O l i)
      (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (width p) b.val⟩ blank))) [] := by
  obtain ⟨lo,hi,split,align⟩ := PublicRemainderCycle.nextSplit pre gs a b ha hb (not_lt.mpr eligible)
  let q : PublicRemainderFinite.Front p := ⟨l,i,lo,hi,a⟩
  have row : q.rows=pre++[a] := by simp only [q,PublicRemainderFinite.Front.rows,split,List.append_assoc]
  have qSpan : q.rows.length≤N := by rwa [row]
  obtain ⟨R,hR,dR⟩ := PublicEuclidChain.from_admitted_bounded .launched O.word O.fixed O.original O.normalized
    hist spent gs b hg hb q align ha N qSpan
  have h : normalize (EuclideanDomain.gcd (ofDense q.rows) (ofDense (gs++[b])))=T := by
    rw [row,norm_gcd_comm]
    exact target
  have out : BoundedPhysicalRun (PublicEuclidChain.spanBudget p N) O T
      (.remainder (PublicEuclidChain.seed .launched q O.word O.fixed O.original O.normalized
        (bank (gs++[b])) b)) [] :=
    ⟨R.stop,R.value,paid_weaken R.trace.execute_joined (hR.trans dR),R.physical,R.gcd.trans h⟩
  have W : PublicEuclidChain.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
  simpa only [PublicEuclidChain.seed,row,bank,bankRow,q,W,width,PublicQuotientFresh.mountedWidth] using out

private theorem from_live_smaller (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hb : b≠0) (ha : a≠0)
    (smaller : (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) (N : Nat)
    (divSpan : (gs++[b]).length≤N) (smallSpan : (pre++[a]).length≤N) :
    BoundedPhysicalRun (rotationBound p N+PublicEuclidChain.spanBudget p N) O T (.rotation (.prior (.done (.ready .smaller (bankRow (p := p) O l i)
      (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (width p) b.val⟩ blank)))) [] := by
  by_cases hp : pre=[]
  · subst pre
    let r := bankRow (p := p) O l i
    let g := bank (gs++[b])
    let x := bank [a]
    let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
    let s : Cycle := .done (.ready .smaller r g x bh blank)
    have lift := PublicEuclidRotation.singleton_intact s r g a bh blank [] 0 ⟨0,Nat.le_refl _,rfl⟩
    have E := PublicEuclidChain.throughRotation _ _
      (.done (unitStop O l i (paddedCoefficients (gs++[b])) bh a)) [] _ lift rfl
    have T1 : T=1 := by
      rw [List.nil_append,singleton_poly,constant_gcd _ _ ha] at target
      exact target.symm
    have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
    have cap : 0+1+(PublicEuclidRotation.shapeCost (width p)+1)+1≤
        rotationBound p N+PublicEuclidChain.spanBudget p N := by
      unfold rotationBound PublicEuclidRotation.rotateCost
      omega
    exact ⟨_,C a,paid_weaken E cap,.unit l i (paddedCoefficients (gs++[b])) bh a ha,
      (normalize_eq_one.mpr U).trans T1.symm⟩
  ·
    let r := bankRow (p := p) O l i
    let g := bank (gs++[b])
    let x := bank (pre++[a])
    let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
    let ah : WordHead := ⟨[],canonicalBits (width p) a.val⟩
    let s : Cycle := .done (.ready .smaller r g x bh blank)
    let z : Cycle := .running (PublicRemainderCycle.body r x g ah blank)
    have old := PublicEuclidRotation.rotate_launch s r g pre b a hp [] 0 ⟨0,Nat.le_refl _,rfl⟩
    have Q : ChargedSegment PublicEuclidRotation.tick (.prior s) (.started z) [] _ := old
    have J := PublicEuclidChain.throughRotation _ _ (.remainder z) [] _ Q rfl
    have R := from_live_again O l i pre gs a b hp ha hb (Nat.le_of_lt smaller) hist spent T
      ((norm_gcd_comm _ _).trans target) N divSpan
    have size : pre.length≤N := by
      simp only [List.length_append,List.length_cons,List.length_nil] at smallSpan
      omega
    have C := packCap pre size
    have cap : 0+PublicEuclidRotation.rotateCost (width p) (paddedCoefficients pre).length+1+1≤
        rotationBound p N := by
      exact rotate_le C
    simpa only [List.nil_append] using (BoundedPhysicalRun.prepend (paid_weaken J cap) R)

/-- After the raw second cancellation actually classifies its own
residue, dispatch by its real mode. Positive-degree gcd excludes
only the genuine unit endpoint, never a malformed/guard failure. -/
theorem continue_classified_bounded {s : Settle} (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hg : gs≠[]) (hb : b≠0) (ha : a≠0)
    {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.ready (if (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree then .smaller else .again)
        (bankRow (p := p) O l i) (bank (gs++[b])) (bank (pre++[a]))
        ⟨[],canonicalBits (width p) b.val⟩ blank) ev n)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) (N : Nat)
    (divSpan : (gs++[b]).length≤N) (remSpan : (pre++[a]).length≤N) :
    BoundedPhysicalRun (n+2+(rotationBound p N+PublicEuclidChain.spanBudget p N))
      O T (.remainder (.upstream s)) ev := by
  let r := bankRow (p := p) O l i
  let g := bank (gs++[b])
  let x := bank (pre++[a])
  let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
  by_cases L : (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree
  · rw [ite_eq_left L] at H
    let z : Cycle := .done (.ready .smaller r g x bh blank)
    have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
    have J := PublicEuclidChain.throughRemainder _ _ (.rotation (.prior z)) ev _ A rfl
    simpa only [List.append_nil] using BoundedPhysicalRun.prepend J
      (from_live_smaller O l i gs pre b a hb ha L hist spent T target N divSpan remSpan)
  · rw [ite_eq_right L] at H
    let z : Cycle := .running (PublicRemainderCycle.body r g x bh blank)
    have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
    obtain ⟨j,hj,J⟩ := A
    have Q : ChargedSegment PublicEuclidChain.tick (.remainder (.upstream s)) (.remainder z) ev (n+2) :=
      ⟨j,by omega,lift_active_cycle J rfl⟩
    have R := from_live_again O l i gs pre b a hg hb ha (Nat.le_of_not_gt L) hist spent T target N remSpan
    have W := R.weaken (Nat.le_add_left (PublicEuclidChain.spanBudget p N) (rotationBound p N))
    simpa only [List.append_nil] using BoundedPhysicalRun.prepend Q W

/-- After the raw second cancellation actually classifies its own
residue, dispatch by its real mode. Positive-degree gcd excludes
only the genuine unit endpoint, never a malformed/guard failure. -/
theorem continue_classified_physical {s : Settle} (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hg : gs≠[]) (hb : b≠0) (ha : a≠0)
    {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.ready (if (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree then .smaller else .again)
        (bankRow (p := p) O l i) (bank (gs++[b])) (bank (pre++[a]))
        ⟨[],canonicalBits (width p) b.val⟩ blank) ev n)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) :
    PhysicalRun O T (.remainder (.upstream s)) ev := by
  let N := max (gs++[b]).length (pre++[a]).length
  exact (continue_classified_bounded O l i gs pre b a hg hb ha H hist spent T target N
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)).forget

/-- The earlier nonunit consumer is the corresponding projection
of the same physical stop, not a second run. -/
theorem continue_classified {s : Settle} (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hg : gs≠[]) (hb : b≠0) (ha : a≠0)
    {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.ready (if (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree then .smaller else .again)
        (bankRow (p := p) O l i) (bank (gs++[b])) (bank (pre++[a]))
        ⟨[],canonicalBits (width p) b.val⟩ blank) ev n)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) (N : T≠1) :
    StopRun O T (.remainder (.upstream s)) ev := by
  exact (continue_classified_physical O l i gs pre b a hg hb ha H hist spent T target).as_divisor N

private theorem classified_zero_bounded {s : Settle} (O : Ports) (l : Layout) (i : Nat)
    (gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.zero (bankRow (p := p) O l i) (bank (gs++[b])) ⟨[],[]⟩
        ⟨[],canonicalBits (width p) b.val⟩ blank) ev n)
    (T : (ZMod p)[X]) (E : normalize (ofDense (gs++[b]))=T) :
    BoundedPhysicalRun (n+2) O T (.remainder (.upstream s)) ev := by
  let z : Cycle := .done (.zero (bankRow (p := p) O l i) (bank (gs++[b])) ⟨[],[]⟩
    ⟨[],canonicalBits (width p) b.val⟩ blank)
  have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
  have J := PublicEuclidChain.throughRemainder _ _ (.done (divisorStop O l i gs b)) ev _ A rfl
  exact ⟨_,ofDense (gs++[b]),J,.divisor l i gs b hg hb,E⟩

def rawPorts (pre : List (ZMod p)) (a : ZMod p) (e : List Bool) (m : WordHead) : Ports :=
  ⟨m,PublicRemainderCancel.original pre a,⟨[],packetResult pre a⟩,fixedRaw pre a e⟩

def raw (pre : List (ZMod p)) (a : ZMod p) : List Bool :=
  (PublicHigherLeadingCapture.words pre a).flatten

omit [Fact (Nat.Prime p)] in
private theorem bank_nonempty (xs : List (ZMod p)) (a : ZMod p) :
    paddedCoefficients (xs++[a])≠[] := by
  simp [paddedCoefficients,framedWords,packet]

omit [Fact (Nat.Prime p)] in
private theorem factor_nonempty (b : ZMod p) : canonicalBits (width p) b.val≠[] := by
  intro E
  have H := congrArg List.length E
  rw [canonicalBits_length,List.length_nil] at H
  change rawWidth p+1=0 at H
  omega

/-- The raw upstream wrapper still records its actual bypass before
Euclid selects it. No scratch pass or result is invented here. -/
theorem through_first_bypass {s z : PublicRemainderDecision.State} {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderDecision.tick s z ev n)
    (Q : PublicRemainderSecond.enter z blank=some (.other z blank)) :
    ChargedSegment PublicRemainderCycle.tick (.upstream (.prior (.prior s blank)))
      (.done (.bypass z blank)) ev (n+3) := by
  have A := PublicRemainderSecond.throughPrior s z blank (.other z blank) ev n H Q
  have B := PublicRemainderSettle.bypass_actual _ z blank ev (n+1) A
  exact PublicRemainderCycle.throughUpstream _ _ _ _ _ B rfl

def decisionBound (p N : Nat) : Nat :=
  let L := N*(width p+1)
  max (zeroCostTotal p N) (finishCost p N L N L L)

private theorem keptDecisionCap (cs pref : List (ZMod p)) (a : ZMod p) (k : Nat)
    (gs : List (ZMod p)) {N : Nat} (hcs : cs.length≤N) (hg : gs.length≤N)
    (rows : cs=(pref++[a])++List.replicate k 0) :
    finishCost p cs.length (paddedCoefficients pref).length k
      (paddedCoefficients (pref++[a])).length (paddedCoefficients gs).length≤decisionBound p N := by
  have W : cs.length=(pref++[a]).length+k := by
    rw [rows,List.length_append,List.length_replicate]
  have next : (pref++[a]).length≤N := by omega
  have W' : pref.length≤N := by simp only [List.length_append,List.length_cons,List.length_nil] at next; omega
  exact PublicRemainderFinite.finish_cost_le_span p _ _ _ _ _ N _
    hcs (packCap _ W') (by omega) (packCap _ next) (packCap _ hg)

private theorem power_cap (w : Nat) (e : List Bool) :
    ResultReissue.powerBudget w e≤ResultReissue.powerBudget w (List.replicate e.length true) := by
  induction e with
  | nil => exact Nat.le_refl _
  | cons b e ih =>
    rw [List.length_cons,List.replicate_succ,ResultReissue.powerBudget,ResultReissue.powerBudget]
    exact Nat.add_le_add (by cases b <;> simp [ResultReissue.roundBudget]) ih

private theorem row_raw_cap (pre : List (ZMod p)) (a : ZMod p) (e : List Bool) (h : e.length=width p) :
    PublicHigherDerivativeRows.rawBudget pre a e≤
      PublicHigherDerivativeRows.rawBudget pre a (List.replicate (width p) true) := by
  have H := power_cap (width p) e
  rw [h] at H
  unfold PublicHigherDerivativeRows.rawBudget PublicHigherDerivativeGuard.budget PublicHigherNormalizeRows.rowBudget
  dsimp only
  gcongr
  exact H

private theorem trim_le {p x y k L N : Nat} (hx : x≤L) (hy : y≤L) (hk : k≤N) :
    PublicHigherDerivativeTrim.extraBudget p x y k≤PublicHigherDerivativeTrim.extraBudget p L L N := by
  unfold PublicHigherDerivativeTrim.extraBudget PublicHigherDerivativeTrim.trimCost
  gcongr

private theorem cancel_le {n x g a b early L N : Nat}
    (hx : x≤L) (hg : g≤L) (ha : a≤N) (hb : b≤N) (he : early≤L) :
    PublicRemainderCancel.callCost n x g a b early≤PublicRemainderCancel.callCost n L L N N L := by
  unfold PublicRemainderCancel.callCost PublicHigherLeadingCapture.cost PublicRemainderCancel.cancelCost
    PublicRemainderCancel.alignCost
  gcongr

def rawCrossBudget (pre : List (ZMod p)) (a : ZMod p) : Nat :=
  let N := pre.length+1
  let L := N*(width p+1)
  PublicHigherDerivativeRows.rawBudget pre a (List.replicate (width p) true)+
    PublicHigherDerivativeTrim.extraBudget p L L N+PublicRemainderCancel.callCost (width p) L L N N L

/-- Raw normalization and trim, the true first classification,
an allowance for the original optional second cut and selector,
then the genuine rotation and telescoping Euclidean service. -/
def rawStopBudget (pre : List (ZMod p)) (a : ZMod p) : Nat :=
  let N := pre.length+1
  rawCrossBudget pre a+decisionBound p N+
    (PublicRemainderFinite.passBudget p N+4)+(rotationBound p N+PublicEuclidChain.spanBudget p N)

/-- Literal raw route for an admitted positive-degree derivative.
The original classifier decides zero, strict-smaller or again.
The first two clean returns use the existing Euclidean selector;
only again executes a second cancellation in the upstream wrapper. -/
theorem raw_physical_stop_bounded (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree) :
    ∃ (e : List Bool) (m : WordHead) (ev : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=width p ∧
      BoundedPhysicalRun (rawStopBudget pre a) (rawPorts pre a e m) (wantGcd (normalized pre a))
        (PublicEuclidChain.fromRaw p (raw pre a)) ev := by
  let F := normalized pre a
  let G := F.derivative
  let T := wantGcd F
  obtain ⟨e,l,i,m,ev,lo,hi,gs,b,k,power,len,_,hb,_,⟨_,_,gcd1⟩,gValue,srcSpan,hiSpan,dSpan,cross⟩ :=
    PublicRemainderCancel.raw_cross_frame_spans pre a ha hn deriv
  let O := rawPorts pre a e m
  let r := bankRow (p := p) O l i
  let dow := PublicRemainderCancel.fromRaw p (raw pre a)
  let init := PublicRemainderDecision.fromRaw p (raw pre a)
  let g := bank (gs++[b])
  let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
  let cs := crossCoeffs lo hi (gs++[b]) b
  let P := ofDense cs
  change ofDense (gs++[b])=G at gValue
  change normalize (EuclideanDomain.gcd G P)=T at gcd1
  have gPos : gs≠[] := by
    have L : G.natDegree=gs.length := (congrArg Polynomial.natDegree gValue).symm.trans (degree_top gs b hb)
    intro N
    change 0<G.natDegree at deriv
    rw [L,N,List.length_nil] at deriv
    omega
  have can := PublicHigherDerivativeTrim.canonical_kept gs b hb
  let N := pre.length+1
  let cells := N*(width p+1)
  let A := rawCrossBudget pre a
  let J := decisionBound p N
  let D := A+J
  let Pcap := PublicRemainderFinite.passBudget p N
  let Rcap := rotationBound p N+PublicEuclidChain.spanBudget p N
  have dsSpan : (gs++[b]).length≤N := by omega
  have preSpan : gs.length≤N := by
    simp only [List.length_append,List.length_cons,List.length_nil] at dsSpan
    omega
  have csSpan : cs.length=N := by
    change (crossCoeffs lo hi (gs++[b]) b).length=N
    simp only [crossCoeffs,List.length_append,List.length_zipWith,List.length_map,hiSpan,Nat.min_self]
    simpa only [List.length_append,hiSpan] using srcSpan
  have csN : cs≠[] := by intro I; rw [I,List.length_nil] at csSpan; dsimp [N] at csSpan; omega
  have dpack : (derivativePacket pre a).length≤cells := by
    exact packCap (PublicHigherDerivativeRows.derivativeCoeffs pre a)
      (by rw [PublicRemainderCancel.derivative_rows_length]; exact Nat.le_succ _)
  have oldCrossCap :
      PublicHigherDerivativeRows.rawBudget pre a e+
        PublicHigherDerivativeTrim.extraBudget p (derivativePacket pre a).length (paddedCoefficients gs).length k+
        PublicRemainderCancel.callCost (width p) (paddedCoefficients (lo++hi)).length
          (paddedCoefficients (gs++[b])).length (lo++hi).length (gs++[b]).length
          (paddedCoefficients gs).length≤A := by
    have H := row_raw_cap pre a e len
    have trim := trim_le (p := p) dpack (packCap gs preSpan) (show k≤N by omega)
    have call := cancel_le (n := width p) (packCap (lo++hi) srcSpan.le) (packCap (gs++[b]) dsSpan)
      srcSpan.le dsSpan (packCap gs preSpan)
    exact Nat.add_le_add (Nat.add_le_add H trim) call
  have Dzero : zeroCostTotal p cs.length≤J := PublicRemainderFinite.zero_cost_le_span p _ _ _ csSpan.le
  have total : rawStopBudget pre a=D+(Pcap+4)+Rcap := rfl
  have M := PublicNonmonicNormalizedLower.liveModulus l (width p) p i []
  have cross' : ChargedSegment PublicRemainderCancel.callTick dow (.ready r g (bank cs) bh) ev A :=
    paid_weaken cross oldCrossCap
  have first := PublicRemainderDecision.finish_classification dow r bh cs (gs++[b]) csN can ev _ M cross'
  have spent : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  rcases first with ⟨zero,ready⟩ | ⟨_,pref,c,j,hc,rows,ready,_⟩
  · have K := gcd1
    change P=0 at zero
    rw [zero,EuclideanDomain.gcd_zero_right,← gValue] at K
    have B := through_first_bypass (paid_weaken ready (Nat.add_le_add_left Dzero A)) rfl
    have Q := PublicEuclidChain.after_clean_first_zero r (paddedCoefficients (gs++[b]))
      (canonicalBits (width p) b.val) (bank_nonempty gs b) (factor_nonempty b)
    have E := PublicEuclidChain.throughRemainder _ _ _ ev _ B Q
    have cap : D+3+1≤rawStopBudget pre a := by rw [total]; omega
    exact ⟨e,m,ev,power,len,_,ofDense (gs++[b]),paid_weaken E cap,.divisor l i gs b gPos hb,K⟩
  · have cap := keptDecisionCap cs pref c j (gs++[b]) csSpan.le dsSpan rows
    have ps : (pref++[c]).length≤N := by
      have W : cs.length=(pref++[c]).length+j := by rw [rows,List.length_append,List.length_replicate]
      omega
    have ready := paid_weaken ready (Nat.add_le_add_left cap A)
    have V : P=ofDense (pref++[c]) := by
      change ofDense cs=_
      rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
    by_cases small : P.natDegree<G.natDegree
    · have LT : (ofDense cs).natDegree<(ofDense (gs++[b])).natDegree := by rwa [gValue]
      rw [ite_eq_left LT] at ready
      have B := through_first_bypass ready rfl
      have Q := PublicEuclidChain.after_clean_first_smaller r (paddedCoefficients (gs++[b]))
        (paddedCoefficients (pref++[c])) (canonicalBits (width p) b.val)
        (bank_nonempty gs b) (bank_nonempty pref c) (factor_nonempty b)
      have E := PublicEuclidChain.throughRemainder _ _ _ ev _ B Q
      have K := gcd1
      rw [← gValue,V] at K
      rw [← gValue,V] at small
      refine ⟨e,m,ev,power,len,?_⟩
      have result := BoundedPhysicalRun.prepend E
        (from_live_smaller O l i gs pref b c hb hc small e.reverse spent T K N dsSpan ps)
      rw [List.append_nil] at result
      apply result.weaken
      change D+3+1+Rcap≤_
      rw [total]
      omega
    have L : (ofDense (gs++[b])).natDegree≤(ofDense (pref++[c])).natDegree := by
      rw [gValue,← V]
      exact Nat.le_of_not_gt small
    rw [ite_eq_right (not_lt.mpr (by rw [gValue]; exact Nat.le_of_not_gt small))] at ready
    obtain ⟨low,high,split,span⟩ := PublicRemainderCycle.nextSplit pref gs c b hc hb (not_lt.mpr L)
    let cutP := PublicRemainderSecond.secondCoeffs low (high++[c]) (gs++[b]) b c
    let P2 := ofDense cutP
    have splitR : low++(high++[c])=pref++[c] := by rw [← List.append_assoc,← split]
    rw [← splitR] at ready
    have xSpan : (low++(high++[c])).length≤N := splitR ▸ ps
    have erSpan : (low++high).length≤N := by
      simp only [List.length_append,List.length_cons,List.length_nil] at xSpan ⊢
      omega
    let second := PublicRemainderSecond.secondCost (width p) (paddedCoefficients (low++(high++[c]))).length
      (paddedCoefficients (gs++[b])).length (low++(high++[c])).length (gs++[b]).length
      (paddedCoefficients (low++high)).length
    let temp := paddedCoefficients ((gs++[b]).map (· * c))
    let coefficient := canonicalBits (width p) c.val
    let clean := PublicRemainderSettle.cleanupCost temp.length coefficient.length
    have oldCap : second+clean+J≤Pcap := by
      have tempSpan : ((gs++[b]).map (· * c)).length≤N := by simpa only [List.length_map] using dsSpan
      have qLen : coefficient.length≤width p := by simp only [coefficient,canonicalBits_length,Nat.le_refl]
      have HH := PublicRemainderFinite.cut_cost_le_span (width p) _ _ _ _ _ _ _ cells N
        (packCap _ xSpan) (packCap _ dsSpan) xSpan dsSpan (packCap _ erSpan) (packCap _ tempSpan) qLen
      have S : second+clean≤PublicRemainderCycle.cutCost (width p) cells cells N N cells cells (width p) := by
        change 1+second+clean+1≤_ at HH
        omega
      exact Nat.add_le_add_right S J
    obtain ⟨u,last,S⟩ := PublicRemainderSecond.mounted_second init l i O.word O.fixed O.original O.normalized
      e.reverse low high gs b c gPos span spent ev D ready
    have len2 : cutP.length=low.length+gs.length+1 := by
      simp only [cutP,PublicRemainderSecond.secondCoeffs,PublicRemainderCancel.crossCoeffs,
        List.length_append,List.length_zipWith,List.length_map,List.length_cons,List.length_nil,
        span,Nat.min_self]
      omega
    have nz2 : cutP≠[] := by intro Z; simp [Z] at len2
    have cutSpan : cutP.length≤N := by
      simp only [List.length_append,List.length_cons,List.length_nil,span] at xSpan
      omega
    have M2 := PublicNonmonicNormalizedLower.liveModulus u (width p) p last []
    have E := PublicRemainderSettle.classify_actual (.prior init blank)
      (bankRow (p := p) O u last) bh cutP (gs++[b]) nz2 can
      temp coefficient ev (D+second) M2 S
    have gSem := (PublicRemainderSecond.second_semantics low high gs b c hb hc gPos span).2.2
    have goalGcd : normalize (EuclideanDomain.gcd G P2)=T := by
      change normalize (EuclideanDomain.gcd G (ofDense cutP))=_
      change normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cutP))=
        normalize (EuclideanDomain.gcd (ofDense (low++(high++[c]))) (ofDense (gs++[b]))) at gSem
      rw [gValue,splitR,← V,norm_gcd_comm P G] at gSem
      exact gSem.trans gcd1
    refine ⟨e,m,ev,power,len,?_⟩
    rcases E with ⟨Z,A⟩ | ⟨_,newPre,y,drop,hy,B,A,_⟩
    · have K := goalGcd
      change P2=0 at Z
      rw [Z,EuclideanDomain.gcd_zero_right,← gValue] at K
      have Zcap : zeroCostTotal p cutP.length≤J :=
        PublicRemainderFinite.zero_cost_le_span p cutP.length N cells cutSpan
      have W : D+second+clean+zeroCostTotal p cutP.length≤D+Pcap := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left ((Nat.add_le_add_left Zcap (second+clean)).trans oldCap) D
      have R := classified_zero_bounded O u last gs b gPos hb (paid_weaken A W) T K
      exact R.weaken (by rw [total]; omega)
    · have P2rows : P2=ofDense (newPre++[y]) := by
        change ofDense cutP=_
        rw [B,PublicHigherDerivativeTrim.trailing_zeros]
      have K := goalGcd
      rw [P2rows,← gValue] at K
      have tags : (if (ofDense cutP).natDegree<(ofDense (gs++[b])).natDegree
          then PublicRemainderDecision.Tag.smaller else .again) =
          (if (ofDense (newPre++[y])).natDegree<(ofDense (gs++[b])).natDegree then .smaller else .again) := by
        change (if P2.natDegree<(ofDense (gs++[b])).natDegree then PublicRemainderDecision.Tag.smaller else PublicRemainderDecision.Tag.again)=_
        rw [P2rows]
      rw [tags] at A
      have C := keptDecisionCap cutP newPre y drop (gs++[b]) cutSpan dsSpan B
      change _≤J at C
      have nextSpan : (newPre++[y]).length≤N := by
        have J : cutP.length=(newPre++[y]).length+drop := by
          rw [B,List.length_append,List.length_replicate]
        omega
      have cap : D+second+clean+finishCost p cutP.length (paddedCoefficients newPre).length drop
          (paddedCoefficients (newPre++[y])).length (paddedCoefficients (gs++[b])).length≤D+Pcap := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left ((Nat.add_le_add_left C (second+clean)).trans oldCap) D
      have R := continue_classified_bounded O u last gs newPre b y gPos hb hy
        (paid_weaken A cap) e.reverse spent T K N dsSpan nextSpan
      exact R.weaken (by rw [total]; omega)


/-- Literal raw route for an admitted positive-degree derivative.
The original classifier decides zero, strict-smaller or again.
The first two clean returns use the existing Euclidean selector;
only again executes a second cancellation in the upstream wrapper. -/
theorem raw_physical_stop (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree) :
    ∃ (e : List Bool) (m : WordHead) (ev : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=width p ∧
      PhysicalRun (rawPorts pre a e m) (wantGcd (normalized pre a))
        (PublicEuclidChain.fromRaw p (raw pre a)) ev := by
  obtain ⟨e,m,ev,power,len,R⟩ := raw_physical_stop_bounded pre a ha hn deriv
  exact ⟨e,m,ev,power,len,R.forget⟩

/-- Preserve the existing positive-degree endpoint as a projection
from the actual shared raw stop. -/
theorem raw_divisor_stop (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    ∃ (e : List Bool) (m : WordHead) (ev : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=width p ∧
      StopRun (rawPorts pre a e m) (wantGcd (normalized pre a))
        (PublicEuclidChain.fromRaw p (raw pre a)) ev := by
  obtain ⟨e,m,ev,power,len,E⟩ := raw_physical_stop pre a ha hn deriv
  exact ⟨e,m,ev,power,len,E.as_divisor nonunit⟩

private theorem BoundedPhysicalRun.divisor {bound : Nat} {O : Ports} {T : (ZMod p)[X]}
    {s : Chain} {ev : List Bool} (E : BoundedPhysicalRun bound O T s ev) (nonunit : T≠1) :
    ∃ (l : Layout) (i : Nat) (gs : List (ZMod p)) (b : ZMod p),
      gs≠[] ∧ b≠0 ∧ normalize (ofDense (gs++[b]))=T ∧
      ChargedSegment PublicEuclidChain.tick s (.done (divisorStop O l i gs b)) ev bound := by
  obtain ⟨z,P,R,phys,K⟩ := E
  cases phys with
  | divisor l i gs b ne hb => exact ⟨l,i,gs,b,ne,hb,K,R⟩
  | unit l i oldG b a ha =>
    have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
    exact (nonunit (K.symm.trans (normalize_eq_one.mpr U))).elim

private def monicActive : PublicEuclidMonic.State → Bool
  | .ready _ | .unsupported _ => false
  | _ => true

/-- While the original Euclid-monic wrapper still has an active
endpoint, the outer fresh recorder cannot start either the quotient
watch or the singleton route. Its extra q lane remains blank. -/
theorem lift_active_monic {s z : PublicEuclidMonic.State} {n : Nat} {ev : List Bool}
    (H : execute PublicEuclidMonic.tick n s=(z,ev)) (K : monicActive z=true) :
    execute PublicQuotientLoop.tick n (PublicQuotientFresh.fresh (.prior s))=
      (PublicQuotientFresh.fresh (.prior z),ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    have W : monicActive s=true := by
      cases U : monicActive s with
      | true => rfl
      | false =>
        have I : PublicEuclidMonic.tick s=(s,[]) := by
          cases s <;> first | rfl | simp [monicActive] at U
        have idle : ∀ k, execute PublicEuclidMonic.tick k s=(s,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k h => exact next I k h
        have E : s=z := congrArg Prod.fst ((idle (n+1)).symm.trans H)
        rw [E,K] at U
        contradiction
    have X : (execute PublicEuclidMonic.tick n (PublicEuclidMonic.tick s).1).1=z := congrArg Prod.fst H
    have Y : (PublicEuclidMonic.tick s).2++(execute PublicEuclidMonic.tick n (PublicEuclidMonic.tick s).1).2=ev :=
      congrArg Prod.snd H
    have A : PublicQuotientLoop.tick (PublicQuotientFresh.fresh (.prior s))=
        (PublicQuotientFresh.fresh (.prior (PublicEuclidMonic.tick s).1),(PublicEuclidMonic.tick s).2) := by
      cases s <;> first | rfl | simp [monicActive] at W
    rw [← Y]
    exact next A n (ih (Prod.ext X rfl))

/-- Actual raw stop, old-to-monic switch, and the owned first-recording
plus resident completion budget. The exponent allowance is the
worst case for the actual authenticated fixed width, not a supplied
exponent or a measured trace length. -/
def rawEmitBudget (pre : List (ZMod p)) (a : ZMod p) : Nat :=
  rawStopBudget pre a+1+
    PublicQuotientFresh.divisorToEmitBudget p (pre.length+1) (pre.length+1)
      (List.replicate (width p) true)

private theorem words_frame_length (xs : List (ZMod p)) (a : ZMod p) :
    (framedWords (xs.map rawWord++[rawWord a])).length=(xs.length+1)*(width p+1) := by
  have E : (xs++[a]).map rawWord=xs.map rawWord++[rawWord a] := by
    simp only [List.map_append,List.map_cons,List.map_nil]
  rw [← E]
  change (paddedCoefficients (xs++[a])).length=_
  rw [PublicRemainderFinite.paddedSpan]
  simp only [List.length_append,List.length_cons,List.length_nil]
  rfl

omit [Fact (Nat.Prime p)] in
private theorem higher_probes (xs : List (ZMod p)) (a : ZMod p) (h : 2≤xs.length) :
    PublicFirstBranchTape.probeSteps (xs.map rawWord++[rawWord a])=3 := by
  cases xs with
  | nil => simp at h
  | cons c cs => cases cs <;> rfl

/-- On the admitted higher route the entire numerical envelope
depends only on the modulus and dense input span, not its coefficients. -/
theorem rawEmitBudget_eq_of_length (xs ys : List (ZMod p)) (a b : ZMod p)
    (size : xs.length=ys.length) (h : 2≤xs.length) :
    rawEmitBudget xs a=rawEmitBudget ys b := by
  have H : 2≤ys.length := size ▸ h
  have px (cs : List (ZMod p)) (c : ZMod p) :
      (packetResult cs c).length=(cs.length+1)*(width p+1) := by
    rw [packetResult,PublicRemainderFinite.paddedSpan]
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil]
    rfl
  have dx (cs : List (ZMod p)) (c : ZMod p) :
      (derivativePacket cs c).length=cs.length*(width p+1) := by
    rw [derivativePacket,PublicRemainderFinite.paddedSpan,PublicRemainderCancel.derivative_rows_length]
    rfl
  have F (cs : List (ZMod p)) :
      (framedWords (cs.map rawWord)).length=cs.length*(width p+1) := PublicRemainderFinite.paddedSpan cs
  unfold rawEmitBudget rawStopBudget rawCrossBudget PublicHigherDerivativeRows.rawBudget
    PublicHigherDerivativeGuard.budget PublicHigherNormalizeRows.rowBudget PublicHigherLeadingInverse.readyBudget
    PublicHigherLeadingCapture.budget PublicFirstBranchTape.budget PublicHigherLeadingCapture.words
  dsimp only
  rw [higher_probes xs a h,higher_probes ys b H,words_frame_length xs a,words_frame_length ys b,
    F xs,F ys,px xs a,px ys b,dx xs a,dx ys b]
  simp [rawWord,size,canonicalBits_length]

omit [Fact (Nat.Prime p)] in
private theorem divisor_emit_le {N d : Nat} {e : List Bool} (span : d≤N) (len : e.length=width p) :
    PublicQuotientFresh.divisorToEmitBudget p N d e≤
      PublicQuotientFresh.divisorToEmitBudget p N N (List.replicate (width p) true) := by
  have H := power_cap (width p) e
  rw [len] at H
  unfold PublicQuotientFresh.divisorToEmitBudget PublicEuclidMonic.divisorCost PublicEuclidMonic.Prep.cost
    PublicSquarefreeDivision.prepCost PublicSquarefreeDivision.guardBudget PublicEuclidRotation.rotateCost
    PublicHigherLeadingCapture.cost PublicRemainderSettle.wipeCost
  dsimp only
  gcongr <;> first | exact H | simp only [List.length_replicate,len,Nat.le_refl]

private theorem emitted_idle (o : PublicQuotientTerminal.Saved) (q : PackedHead) (n : Nat) :
    execute PublicQuotientLoop.tick n (.emit (.ready o q))=(.emit (.ready o q),[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have J : PublicQuotientLoop.tick (.emit (.ready o q))=(.emit (.ready o q),[]) := rfl
    simp only [execute.eq_2,J,ih,List.nil_append]

/-- The selected regular nonunit branch now starts at the real
original raw bits, obtains its positive-degree gcd, and physically
emits the exact squarefree initializer quotient. Neither an
upstream Euclid receipt nor the output polynomial is an input. -/
theorem from_raw_bounded (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let fs := normPrefix pre a
    let F := ofDense (fs++[1])
    ∃ (e : List Bool) (m : WordHead) (gs : List (ZMod p)) (z : PublicQuotientComplete.Terminal p)
      (cs : List (ZMod p)) (ev : List Bool) (t : Nat),
      let O := rawPorts pre a e m
      t≤rawEmitBudget pre a ∧
      execute PublicQuotientLoop.tick t (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),ev) ∧
      execute PublicQuotientLoop.tick (rawEmitBudget pre a) (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),ev) ∧
      (PublicQuotientComplete.saved O gs z).row.output=bank (fs++[1]) ∧
      ofDense (gs++[1])=(squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)).c ∧
      CanonicalDense cs ∧ readCoeffsAt (width p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=(squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)).w := by
  dsimp only
  let fs := normPrefix pre a
  let F := ofDense (fs++[1])
  obtain ⟨e,m,ev,power,eLen,trace⟩ := raw_physical_stop_bounded pre a ha hn deriv
  obtain ⟨l,i,oldGs,b,hgs,hb,gcd,stop⟩ := trace.divisor nonunit
  let O := rawPorts pre a e m
  let u := divisorStop O l i oldGs b
  let v := PublicEuclidMonic.admit u
  let gs := oldGs.map (· * b⁻¹)
  have spent : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have hout : O.normalized=bank (fs++[1]) := congrArg bank (normalized_rows pre a ha)
  have eqF : F=normalized pre a := by
    change ofDense (fs++[1])=_
    rw [← normalized_rows pre a ha]
    exact normalized_poly pre a
  have Gcd : normalize (ofDense (oldGs++[b]))=normalize (EuclideanDomain.gcd F F.derivative) := by
    rw [eqF]
    exact gcd
  have preTrace : ChargedSegment PublicEuclidMonic.tick (PublicEuclidMonic.fromRaw p (raw pre a))
      v ev (rawStopBudget pre a+1) :=
    PublicEuclidMonic.throughChain stop
  obtain ⟨j,jCap,J⟩ := preTrace
  have Q : execute PublicQuotientLoop.tick j (PublicQuotientLoop.fromRaw p (raw pre a))=
      (PublicQuotientFresh.fresh (.prior v),ev) := lift_active_monic J rfl
  have g : ofDense (gs++[1])=normalize (ofDense (oldGs++[b])) := by
    simpa only [gs,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
      PublicEuclidMonic.normalized_dense oldGs b hb
  have FM : F.Monic := PublicSquarefreeDivision.monic_dense fs
  have same := PublicSquarefreeDivision.initializer_inputs F (ofDense (gs++[1])) FM (g.trans Gcd)
  have dvd : ofDense (gs++[1]) ∣ F :=
    (modByMonic_eq_zero_iff_dvd (PublicSquarefreeDivision.monic_dense _)).mp same.2.2.1
  obtain ⟨after,E⟩ := PublicQuotientFresh.from_euclid_divisor_bounded
    O l i fs oldGs b hgs hb e spent power hout dvd
  obtain ⟨z,cs,k,kCap,A,D,R,W,_,_⟩ := E
  have leDeg := (PublicSquarefreeDivision.monic_dense gs).natDegree_le_of_dvd FM.ne_zero dvd
  have degG : (ofDense (gs++[1])).natDegree=oldGs.length := by
    rw [degree_top _ _ one_ne_zero]; simp only [gs,List.length_map]
  have degF : F.natDegree=pre.length := by
    change (ofDense (fs++[1])).natDegree=_
    rw [degree_top _ _ one_ne_zero]; simp only [fs,normPrefix,List.length_map]
  have dSpan : oldGs.length+1≤pre.length+1 := by rw [degG,degF] at leDeg; omega
  have cap : j+k≤rawEmitBudget pre a := by
    have size : fs.length=pre.length := by simp only [fs,normPrefix,List.length_map]
    rw [size] at kCap
    exact Nat.add_le_add jCap (kCap.trans (divisor_emit_le dSpan eLen))
  have A' : execute PublicQuotientLoop.tick k (PublicQuotientFresh.fresh (.prior v))=
      (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),after) := A
  have elapsed : execute PublicQuotientLoop.tick (j+k) (PublicQuotientLoop.fromRaw p (raw pre a))=
      (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),ev++after) := by
    simp only [execute_add,Q,A',O]
  have fixedBudget : execute PublicQuotientLoop.tick (rawEmitBudget pre a) (PublicQuotientLoop.fromRaw p (raw pre a))=
      (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),ev++after) := by
    conv_lhs => rw [← Nat.add_sub_of_le cap]
    simp only [execute_add,elapsed,emitted_idle,List.append_nil]
  exact ⟨e,m,gs,z,cs,ev++after,j+k,cap,elapsed,fixedBudget,hout,g.trans Gcd,D,R,W.trans same.2.1.symm⟩
/-- The selected regular nonunit branch now starts at the real
original raw bits, obtains its positive-degree gcd, and physically
emits the exact squarefree initializer quotient. Neither an
upstream Euclid receipt nor the output polynomial is an input. -/
theorem from_raw (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let fs := normPrefix pre a
    let F := ofDense (fs++[1])
    ∃ (e : List Bool) (m : WordHead) (gs : List (ZMod p)) (z : PublicQuotientComplete.Terminal p)
      (cs : List (ZMod p)) (ev : List Bool) (t : Nat),
      let O := rawPorts pre a e m
      execute PublicQuotientLoop.tick t (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),ev) ∧
      (PublicQuotientComplete.saved O gs z).row.output=bank (fs++[1]) ∧
      ofDense (gs++[1])=(squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)).c ∧
      CanonicalDense cs ∧ readCoeffsAt (width p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=(squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)).w := by
  dsimp only
  obtain ⟨e,m,gs,z,cs,ev,t,_,E,_,H,K,D,Q,R⟩ := from_raw_bounded pre a ha hn deriv nonunit
  exact ⟨e,m,gs,z,cs,ev,t,E,H,K,D,Q,R⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientRaw
