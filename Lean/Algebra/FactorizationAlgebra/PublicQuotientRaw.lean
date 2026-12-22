import FactorizationAlgebra.PublicQuotientFresh

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientRaw

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed fixedRaw packetResult)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (Ports bank bankRow)
open PublicRemainderSecond (blank)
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

private theorem from_live_again (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hg : gs≠[]) (hb : b≠0) (ha : a≠0)
    (eligible : (ofDense (gs++[b])).natDegree≤(ofDense (pre++[a])).natDegree)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) :
    PhysicalRun O T (.remainder (.running (PublicRemainderCycle.body (bankRow (p := p) O l i)
      (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (width p) b.val⟩ blank))) [] := by
  obtain ⟨lo,hi,split,span⟩ := PublicRemainderCycle.nextSplit pre gs a b ha hb (not_lt.mpr eligible)
  let q : PublicRemainderFinite.Front p := ⟨l,i,lo,hi,a⟩
  have row : q.rows=pre++[a] := by simp only [q,PublicRemainderFinite.Front.rows,split,List.append_assoc]
  obtain ⟨R⟩ := PublicEuclidChain.from_admitted .launched O.word O.fixed O.original O.normalized
    hist spent gs b hg hb q span ha
  have h : normalize (EuclideanDomain.gcd (ofDense q.rows) (ofDense (gs++[b])))=T := by
    rw [row,norm_gcd_comm]
    exact target
  have out := from_receipt R h
  have W : PublicEuclidChain.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
  simpa only [PublicEuclidChain.seed,row,bank,bankRow,q,W,width,PublicQuotientFresh.mountedWidth] using out

private theorem from_live_smaller (O : Ports) (l : Layout) (i : Nat)
    (gs pre : List (ZMod p)) (b a : ZMod p) (hb : b≠0) (ha : a≠0)
    (smaller : (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree)
    (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b]))
      (ofDense (pre++[a])))=T) :
    PhysicalRun O T (.rotation (.prior (.done (.ready .smaller (bankRow (p := p) O l i)
      (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (width p) b.val⟩ blank)))) [] := by
  by_cases hp : pre=[]
  · subst pre
    let r := bankRow (p := p) O l i
    let g := bank (gs++[b])
    let x := bank [a]
    let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
    let s : Cycle := .done (.ready .smaller r g x bh blank)
    have lift := PublicEuclidRotation.singleton_intact s r g a bh blank [] 0 ⟨0,Nat.le_refl _,rfl⟩
    obtain ⟨t,_,E⟩ := PublicEuclidChain.throughRotation _ _
      (.done (unitStop O l i (paddedCoefficients (gs++[b])) bh a)) [] _ lift rfl
    have T1 : T=1 := by
      rw [List.nil_append,singleton_poly,constant_gcd _ _ ha] at target
      exact target.symm
    have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
    exact ⟨_,C a,t,E,.unit l i (paddedCoefficients (gs++[b])) bh a ha,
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
    obtain ⟨j,_,J⟩ := PublicEuclidChain.throughRotation _ _ (.remainder z) [] _ Q rfl
    have R := from_live_again O l i pre gs a b hp ha hb (Nat.le_of_lt smaller) hist spent T
      ((norm_gcd_comm _ _).trans target)
    exact PhysicalRun.prepend J R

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
  let r := bankRow (p := p) O l i
  let g := bank (gs++[b])
  let x := bank (pre++[a])
  let bh : WordHead := ⟨[],canonicalBits (width p) b.val⟩
  by_cases L : (ofDense (pre++[a])).natDegree<(ofDense (gs++[b])).natDegree
  · rw [ite_eq_left L] at H
    let z : Cycle := .done (.ready .smaller r g x bh blank)
    have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
    obtain ⟨j,_,J⟩ := PublicEuclidChain.throughRemainder _ _ (.rotation (.prior z)) ev _ A rfl
    simpa only [List.append_nil] using PhysicalRun.prepend J
      (from_live_smaller O l i gs pre b a hb ha L hist spent T target)
  · rw [ite_eq_right L] at H
    let z : Cycle := .running (PublicRemainderCycle.body r g x bh blank)
    have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
    obtain ⟨j,_,J⟩ := A
    have Q := lift_active_cycle J rfl
    simpa only [List.append_nil] using PhysicalRun.prepend Q
      (from_live_again O l i gs pre b a hg hb ha (Nat.le_of_not_gt L) hist spent T target)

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

private theorem classified_zero {s : Settle} (O : Ports) (l : Layout) (i : Nat)
    (gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) {ev : List Bool} {n : Nat}
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.zero (bankRow (p := p) O l i) (bank (gs++[b])) ⟨[],[]⟩
        ⟨[],canonicalBits (width p) b.val⟩ blank) ev n)
    (T : (ZMod p)[X]) (E : normalize (ofDense (gs++[b]))=T) :
    PhysicalRun O T (.remainder (.upstream s)) ev := by
  let z : Cycle := .done (.zero (bankRow (p := p) O l i) (bank (gs++[b])) ⟨[],[]⟩
    ⟨[],canonicalBits (width p) b.val⟩ blank)
  have A := PublicRemainderCycle.throughUpstream _ _ z ev _ H rfl
  obtain ⟨j,_,J⟩ := PublicEuclidChain.throughRemainder _ _ (.done (divisorStop O l i gs b)) ev _ A rfl
  exact ⟨_,ofDense (gs++[b]),j,J,.divisor l i gs b hg hb,E⟩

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
  let F := normalized pre a
  let G := F.derivative
  let T := wantGcd F
  obtain ⟨e,l,i,m,ev,lo,hi,gs,b,k,power,len,_,hb,loLen,⟨_,_,gcd1⟩,gValue,cross⟩ :=
    PublicRemainderCancel.raw_cross_frame pre a ha hn deriv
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
  have csN : cs≠[] := by
    have H : F.natDegree=pre.length := by
      have E : ofDense (normPrefix pre a++[1])=F := by
        rw [← normalized_rows pre a ha]
        exact normalized_poly pre a
      rw [← E,degree_top _ _ one_ne_zero]
      simp only [normPrefix,List.length_map]
    have lt : G.natDegree<F.natDegree := Polynomial.natDegree_derivative_lt (by omega)
    have L : lo.length=F.natDegree-G.natDegree := loLen
    intro I
    have N := congrArg List.length I
    simp only [cs,crossCoeffs,List.length_append,List.length_map,List.length_nil] at N
    omega
  have M := PublicNonmonicNormalizedLower.liveModulus l (width p) p i []
  have cross' : ChargedSegment PublicRemainderCancel.callTick dow (.ready r g (bank cs) bh) ev _ := cross
  have D := PublicRemainderDecision.finish_classification dow r bh cs (gs++[b]) csN can ev _ M cross'
  have spent : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  rcases D with ⟨zero,ready⟩ | ⟨_,pref,c,j,hc,rows,ready,_⟩
  · have K := gcd1
    change P=0 at zero
    rw [zero,EuclideanDomain.gcd_zero_right,← gValue] at K
    have A := through_first_bypass ready rfl
    have Q := PublicEuclidChain.after_clean_first_zero r (paddedCoefficients (gs++[b]))
      (canonicalBits (width p) b.val) (bank_nonempty gs b) (factor_nonempty b)
    obtain ⟨t,_,E⟩ := PublicEuclidChain.throughRemainder _ _ _ ev _ A Q
    exact ⟨e,m,ev,power,len,_,ofDense (gs++[b]),t,E,.divisor l i gs b gPos hb,K⟩
  · have V : P=ofDense (pref++[c]) := by
      change ofDense cs=_
      rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
    by_cases small : P.natDegree<G.natDegree
    · have LT : (ofDense cs).natDegree<(ofDense (gs++[b])).natDegree := by rwa [gValue]
      rw [ite_eq_left LT] at ready
      have A := through_first_bypass ready rfl
      have Q := PublicEuclidChain.after_clean_first_smaller r (paddedCoefficients (gs++[b]))
        (paddedCoefficients (pref++[c])) (canonicalBits (width p) b.val)
        (bank_nonempty gs b) (bank_nonempty pref c) (factor_nonempty b)
      obtain ⟨t,_,E⟩ := PublicEuclidChain.throughRemainder _ _ _ ev _ A Q
      have K := gcd1
      rw [← gValue,V] at K
      rw [← gValue,V] at small
      refine ⟨e,m,ev,power,len,?_⟩
      have result := PhysicalRun.prepend E (from_live_smaller O l i gs pref b c hb hc small e.reverse spent T K)
      rw [List.append_nil] at result
      exact result
    have L : (ofDense (gs++[b])).natDegree≤(ofDense (pref++[c])).natDegree := by
      rw [gValue,← V]
      exact Nat.le_of_not_gt small
    rw [ite_eq_right (not_lt.mpr (by rw [gValue]; exact Nat.le_of_not_gt small))] at ready
    obtain ⟨low,high,split,span⟩ := PublicRemainderCycle.nextSplit pref gs c b hc hb (not_lt.mpr L)
    let cutP := PublicRemainderSecond.secondCoeffs low (high++[c]) (gs++[b]) b c
    let P2 := ofDense cutP
    have splitR : low++(high++[c])=pref++[c] := by rw [← List.append_assoc,← split]
    rw [← splitR] at ready
    obtain ⟨u,last,S⟩ := PublicRemainderSecond.mounted_second init l i O.word O.fixed O.original O.normalized
      e.reverse low high gs b c gPos span spent ev _ ready
    have len2 : cutP.length=low.length+gs.length+1 := by
      simp only [cutP,PublicRemainderSecond.secondCoeffs,PublicRemainderCancel.crossCoeffs,
        List.length_append,List.length_zipWith,List.length_map,List.length_cons,List.length_nil,
        span,Nat.min_self]
      omega
    have nz2 : cutP≠[] := by intro Z; simp [Z] at len2
    have M2 := PublicNonmonicNormalizedLower.liveModulus u (width p) p last []
    have E := PublicRemainderSettle.classify_actual (.prior init blank)
      (bankRow (p := p) O u last) bh cutP (gs++[b]) nz2 can
      (paddedCoefficients ((gs++[b]).map (· * c))) (canonicalBits (width p) c.val) ev _ M2 S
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
      exact classified_zero O u last gs b gPos hb A T K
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
      exact continue_classified_physical O u last gs newPre b y gPos hb hy A e.reverse spent T K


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
  let fs := normPrefix pre a
  let F := ofDense (fs++[1])
  obtain ⟨e,m,ev,power,_,l,i,oldGs,b,t,hgs,hb,gcd,stop⟩ := raw_divisor_stop pre a ha hn deriv nonunit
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
      v ev (t+1) :=
    PublicEuclidMonic.throughChain ⟨t,Nat.le_refl _,stop⟩
  obtain ⟨j,_,J⟩  := preTrace
  have Q : execute PublicQuotientLoop.tick j (PublicQuotientLoop.fromRaw p (raw pre a))=
      (PublicQuotientFresh.fresh (.prior v),ev) := lift_active_monic J rfl
  obtain ⟨after,z,cs,k,A,B,D,R,W⟩ := PublicQuotientFresh.squarefree_from_euclid_divisor
    O l i fs oldGs b hgs hb e spent power hout Gcd
  have g : ofDense (gs++[1])=normalize (ofDense (oldGs++[b])) := by
    simpa only [gs,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
      PublicEuclidMonic.normalized_dense oldGs b hb
  refine ⟨e,m,gs,z,cs,ev++after,j+k,?_,B,g.trans Gcd,D,R,W⟩
  have A' : execute PublicQuotientLoop.tick k (PublicQuotientFresh.fresh (.prior v))=
      (.emit (.ready (PublicQuotientComplete.saved O gs z) (bank cs)),after) := A
  simp only [execute_add,Q,A',O]

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientRaw
