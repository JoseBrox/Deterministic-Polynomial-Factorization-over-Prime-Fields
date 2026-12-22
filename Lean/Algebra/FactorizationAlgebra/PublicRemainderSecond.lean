import FactorizationAlgebra.PublicRemainderDecision

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicHigherLeadingCapture (Work captureTick)
open ConductorLiveAccumulation (Layout)
open PublicRemainderCancel (takeCapture releaseCapture CaptureHold ScaleHold Ports)

structure Workspace where
  target : PackedHead
  divisor : PackedHead
  coefficient : WordHead

def blank : Workspace := ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩

/-- Write the exact same-width result into the original remainder
lane. The auxiliary result is erased on the paid return sweep. -/
inductive CopyMode where | write | back | done | bad

structure Copy where
  mode : CopyMode
  aux : PackedHead
  current : PackedHead

def copyTick (s : Copy) : Copy × List Bool :=
  match s.mode with
  | .write =>
    match s.aux.rest,s.current.rest with
    | a::as,_::xs =>
      ({s with aux := ⟨a::s.aux.past,as⟩,current := ⟨a::s.current.past,xs⟩},[])
    | [],[] => ({s with mode := .back},[])
    | _,_ => ({s with mode := .bad},[])
  | .back =>
    match s.aux.past,s.current.past,s.aux.rest with
    | _::as,x::xs,[] =>
      ({s with aux := ⟨as,[]⟩,current := ⟨xs,x::s.current.rest⟩},[])
    | [],[],[] => ({s with mode := .done},[])
    | _,_,_ => ({s with mode := .bad},[])
  | .done | .bad => (s,[])

private theorem copyF (ys xs a x : List PackedCell) (h : ys.length = xs.length) :
    execute copyTick (ys.length+1) ⟨.write,⟨a,ys⟩,⟨x,xs⟩⟩ =
      (⟨.back,⟨ys.reverse++a,[]⟩,⟨ys.reverse++x,[]⟩⟩,[]) := by
  induction ys generalizing xs a x with
  | nil => cases xs <;> simp_all [copyTick,execute]
  | cons y ys ih =>
    cases xs with
    | nil => simp at h
    | cons h' xs =>
      rw [List.length_cons,execute.eq_2]
      simp only [copyTick,ih _ _ _ (Nat.succ.inj h),List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

private theorem copyB (ys xs r : List PackedCell) (h : ys.length = xs.length) :
    execute copyTick (ys.length+1) ⟨.back,⟨ys,[]⟩,⟨xs,r⟩⟩ =
      (⟨.done,⟨[],[]⟩,⟨[],xs.reverse++r⟩⟩,[]) := by
  induction ys generalizing xs r with
  | nil => cases xs <;> simp_all [copyTick,execute]
  | cons y ys ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [List.length_cons,execute.eq_2]
      simp only [copyTick,ih _ _ (Nat.succ.inj h),List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

def copyCost (n : Nat) := (n+1)+(n+1)

theorem copy_exact (ys xs : List PackedCell) (h : ys.length=xs.length) :
    execute copyTick (copyCost ys.length) ⟨.write,⟨[],ys⟩,⟨[],xs⟩⟩ =
      (⟨.done,⟨[],[]⟩,⟨[],ys⟩⟩,[]) := by
  have B := copyB ys.reverse ys.reverse [] rfl
  simpa [copyCost,execute_add,copyF ys xs [] [] h] using B

structure Originals where
  input : PackedHead
  output : PackedHead
  master : WordHead
  factor : WordHead
  residue : PackedHead

structure HoldG extends Originals where
  target : PackedHead

structure HoldR extends Originals where
  divisor : PackedHead
  scaled : PackedHead
  coefficient : WordHead

structure HoldDiff where
  parked : PublicRemainderDecision.Parked
  residue : PackedHead
  divisor : PackedHead
  factor : WordHead
  coefficient : WordHead

inductive State where
  | prior (s : PublicRemainderDecision.State) (w : Workspace)
  | capturing (s : Work) (h : CaptureHold) (g dest : PackedHead) (b : WordHead)
  | scaleG (s : PublicHigherNormalizeRows.State) (h : HoldG)
  | scaleR (s : PublicHigherNormalizeRows.State) (h : HoldR)
  | difference (s : PublicRemainderCancel.State) (h : HoldDiff)
  | copy (s : Copy) (r : Row) (g scaled : PackedHead) (b c : WordHead)
  | ready (r : Row) (g result : PackedHead) (b : WordHead) (w : Workspace)
  | other (s : PublicRemainderDecision.State) (w : Workspace)

def enter (s : PublicRemainderDecision.State) (w : Workspace) : Option State :=
  match s with
  | .ready .again r g x b =>
    let k := takeCapture r x w.target w.coefficient
    some (.capturing k.1 k.2 g w.divisor b)
  | .ready .smaller .. | .zero .. | .malformed .. | .pure .. => some (.other s w)
  | _ => none

def afterCapture (s : Work) (h : CaptureHold) (g dest : PackedHead) (b : WordHead) : State :=
  let (r,h') := releaseCapture s h
  .scaleG (.next ⟨r.frame,r.master,g,dest,r.fixed⟩)
    ⟨⟨h'.oldInput,r.input,h'.oldMaster,b,h'.divisor⟩,r.output⟩

def afterG (r : Row) (h : HoldG) : State :=
  .scaleR (.next ⟨r.frame,h.factor,h.residue,h.target,r.fixed⟩) ⟨h.toOriginals,r.input,r.output,r.master⟩

def afterR (r : Row) (h : HoldR) : State :=
  .difference (.aligning ⟨.seekTarget,r.output,h.scaled⟩ r.frame.modulus r.fixed.spentExponent)
    ⟨PublicRemainderDecision.park ⟨r.frame,h.master,h.input,h.output,r.fixed⟩,r.input,h.divisor,r.master,h.coefficient⟩

def afterDiff (z : Ports) (h : HoldDiff) : State :=
  let v := PublicRemainderDecision.restore h.parked z.ruler
  let r := {v with fixed := {v.fixed with spentExponent := z.scratch}}
  .copy ⟨.write,z.target,h.residue⟩ r h.divisor z.divisor h.factor h.coefficient

/-- No runtime degree or coefficient is stored in the finite control:
the original factor word b and the captured c are separate real
master tapes, and the same arithmetic frame is loaned twice. -/
def tick : State → State × List Bool
  | .prior s w =>
    match enter s w with
    | some z => (z,[])
    | none => let e := PublicRemainderDecision.tick s; (.prior e.1 w,e.2)
  | .capturing s h g d b =>
    match s.mode with
    | .ready => (afterCapture s h g d b,[])
    | _ => let e := captureTick s; (.capturing e.1 h g d b,e.2)
  | .scaleG (.ready r) h => (afterG r h,[])
  | .scaleG s h => let e := PublicHigherNormalizeRows.tick s; (.scaleG e.1 h,e.2)
  | .scaleR (.ready r) h => (afterR r h,[])
  | .scaleR s h => let e := PublicHigherNormalizeRows.tick s; (.scaleR e.1 h,e.2)
  | .difference (.done z) h => (afterDiff z h,[])
  | .difference s h => let e := PublicRemainderCancel.tick s; (.difference e.1 h,e.2)
  | .copy s r g q b c =>
    match s.mode with
    | .done => (.ready r g s.current b ⟨s.aux,q,c⟩,[])
    | _ => let e := copyTick s; (.copy e.1 r g q b c,e.2)
  | z@(.ready ..) | z@(.other ..) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .prior (PublicRemainderDecision.fromRaw p bs) blank

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]
private theorem reaches {S T V : Type} (src : S → S × List Bool) (dst : T → T × List Bool)
    (test : S → Option V) (before : S → T) (after : V → T)
    (go : ∀ s, test s=none → dst (before s)=(before (src s).1,(src s).2))
    (stop : ∀ s v, test s=some v → dst (before s)=(after v,[]))
    (idle : ∀ s v, test s=some v → src s=(s,[]))
    (s z : S) (v : V) (out : List Bool) (n : Nat)
    (H : ChargedSegment src s z out n) (Q : test z=some v) :
    ChargedSegment dst (before s) (after v) out (n+1) := by
  obtain ⟨j,hj,H⟩ := H
  have E : ∃ k≤j+1, execute dst k (before s)=(after v,out) := by
    induction j generalizing s out with
    | zero =>
      simp only [execute.eq_1,Prod.mk.injEq] at H
      rcases H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,single (stop _ v Q)⟩
    | succ j ih =>
      cases K : test s with
      | none =>
        have Wfst := congrArg Prod.fst H
        change (execute src j (src s).1).1=z at Wfst
        have W : execute src j (src s).1=(z,(execute src j (src s).1).2) := Prod.ext Wfst rfl
        obtain ⟨k,hk,D⟩ := ih (src s).1 _ (by omega) W
        refine ⟨k+1,by omega,?_⟩
        have Y := congrArg Prod.snd H
        simp only [execute.eq_2,go s K,D]
        exact congrArg (fun o => (after v,o)) Y
      | some w =>
        have W : ∀ k, execute src k s=(s,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => simp only [execute.eq_2,idle s w K,ih,List.nil_append]
        rw [W] at H
        have eq := Prod.mk.inj H
        rcases eq with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,single (stop s v Q)⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩

theorem throughPrior (s z : PublicRemainderDecision.State) (w : Workspace) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicRemainderDecision.tick s z out n)
    (D : enter z w=some v) : ChargedSegment tick (.prior s w) v out (n+1) := by
  apply reaches PublicRemainderDecision.tick tick (fun s => enter s w) (fun s => .prior s w) id
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [enter,reduceCtorEq] at h
    all_goals rfl

private def captured (s : Work) : Option Work :=
  match s.mode with | .ready => some s | _ => none

private theorem throughCapture (s z : Work) (h : CaptureHold) (g d : PackedHead) (b : WordHead)
    (n : Nat) (H : execute captureTick n s=(z,[])) (D : z.mode=.ready) :
    ChargedSegment tick (.capturing s h g d b) (afterCapture z h g d b) [] (n+1) := by
  apply reaches captureTick tick captured (fun s => .capturing s h g d b)
    (fun z => afterCapture z h g d b) _ _ _ _ _ _ _ _
    ⟨n,Nat.le_refl _,H⟩ (by simp [captured,D])
  · intro s h'
    cases m : s.mode <;> simp_all [captured,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [captured,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [captured,captureTick]

private def scaled : PublicHigherNormalizeRows.State → Option Row
  | .ready r => some r
  | _ => none

private theorem throughG (s : PublicHigherNormalizeRows.State) (r : Row) (h : HoldG) (n : Nat)
    (H : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) [] n) :
    ChargedSegment tick (.scaleG s h) (afterG r h) [] (n+1) := by
  apply reaches PublicHigherNormalizeRows.tick tick scaled (fun s => .scaleG s h) (fun z => afterG z h)
    _ _ _ _ _ _ _ _ H rfl
  · intro s h'
    cases s <;> simp_all only [scaled,reduceCtorEq,tick]
  · intro s z h'
    cases s <;> simp_all only [scaled,reduceCtorEq,tick,Option.some.injEq]
  · intro s z h'
    cases s <;> simp_all only [scaled,reduceCtorEq,PublicHigherNormalizeRows.tick,Option.some.injEq]

private theorem throughR (s : PublicHigherNormalizeRows.State) (r : Row) (h : HoldR) (n : Nat)
    (H : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) [] n) :
    ChargedSegment tick (.scaleR s h) (afterR r h) [] (n+1) := by
  apply reaches PublicHigherNormalizeRows.tick tick scaled (fun s => .scaleR s h) (fun z => afterR z h)
    _ _ _ _ _ _ _ _ H rfl
  · intro s h'
    cases s <;> simp_all only [scaled,reduceCtorEq,tick]
  · intro s z h'
    cases s <;> simp_all only [scaled,reduceCtorEq,tick,Option.some.injEq]
  · intro s z h'
    cases s <;> simp_all only [scaled,reduceCtorEq,PublicHigherNormalizeRows.tick,Option.some.injEq]

private def subtracted : PublicRemainderCancel.State → Option Ports
  | .done z => some z
  | _ => none

private theorem throughDiff (s : PublicRemainderCancel.State) (z : Ports) (h : HoldDiff) (n : Nat)
    (H : ChargedSegment PublicRemainderCancel.tick s (.done z) [] n) :
    ChargedSegment tick (.difference s h) (afterDiff z h) [] (n+1) := by
  apply reaches PublicRemainderCancel.tick tick subtracted (fun s => .difference s h) (fun z => afterDiff z h)
    _ _ _ _ _ _ _ _ H rfl
  · intro s h'
    cases s <;> simp_all only [subtracted,reduceCtorEq,tick]
  · intro s z h'
    cases s <;> simp_all only [subtracted,reduceCtorEq,tick,Option.some.injEq]
  · intro s z h'
    cases s <;> simp_all only [subtracted,reduceCtorEq,PublicRemainderCancel.tick,Option.some.injEq]

private def copied (s : Copy) : Option Copy :=
  match s.mode with | .done => some s | _ => none

theorem throughCopy (ys xs : List PackedCell) (h : ys.length=xs.length)
    (r : Row) (g q : PackedHead) (b c : WordHead) :
    ChargedSegment tick (.copy ⟨.write,⟨[],ys⟩,⟨[],xs⟩⟩ r g q b c)
      (.ready r g ⟨[],ys⟩ b ⟨⟨[],[]⟩,q,c⟩) [] (copyCost ys.length+1) := by
  apply reaches copyTick tick copied (fun s => .copy s r g q b c)
    (fun z => .ready r g z.current b ⟨z.aux,q,c⟩) _ _ _ _ _ _ _ _
    ⟨_,Nat.le_refl _,copy_exact ys xs h⟩ rfl
  · intro s h'
    cases m : s.mode <;> simp_all [copied,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [copied,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [copied,copyTick]

section Field

set_option maxHeartbeats 1500000

variable {p : Nat} [Fact p.Prime]

open PublicRemainderCancel (crossCoeffs cancel_padded cancelCost)
open PublicHigherNormalizeRows (packets normalized packets_length)

def mountedWidth (p : Nat) := PublicNonmonicPowerIngress.mountedWidth p

private theorem paddedPackets (xs : List (ZMod p)) :
    packets (mountedWidth p) (xs.map ZMod.val)=paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change packet (canonicalBits (mountedWidth p) a.val)++packets (mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord a++[false])++paddedCoefficients xs
    rw [ih]
    simp only [mountedWidth,PublicNonmonicPowerIngress.padded_word]

private theorem widthFits (p : Nat) : p<2^mountedWidth p := by
  unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p≤2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega
private theorem scaledWords (xs : List (ZMod p)) (b : ZMod p) :
    PublicHigherNormalizeRows.normalized (mountedWidth p) p b.val (xs.map ZMod.val) =
      paddedCoefficients (xs.map (· * b)) := by
  have V (a : ZMod p) : (a.val*b.val)%p=(a*b).val := by
    have H := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val*b.val) (Fact.out : p.Prime).pos)
    have E : (((a.val*b.val)%p : Nat) : ZMod p)=a*b := by
      rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [E] at H
    exact H.symm
  rw [← paddedPackets]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change packet (canonicalBits (mountedWidth p) ((a.val*b.val)%p)) ++
      PublicHigherNormalizeRows.normalized (mountedWidth p) p b.val (xs.map ZMod.val) =
      packet (canonicalBits (mountedWidth p) (a*b).val) ++
      packets (mountedWidth p) ((xs.map (· * b)).map ZMod.val)
    rw [V,ih]

private theorem padLength (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  rw [← paddedPackets,packets_length,List.length_map]

private theorem pad_snoc (xs : List (ZMod p)) (b : ZMod p) :
    paddedCoefficients (xs++[b])=paddedCoefficients xs++packet (canonicalBits (mountedWidth p) b.val) := by
  rw [← paddedPackets,List.map_append]
  change packets (mountedWidth p) (xs.map ZMod.val++[b.val])=_
  rw [show packets (mountedWidth p) (xs.map ZMod.val++[b.val]) =
      packets (mountedWidth p) (xs.map ZMod.val)++packet (canonicalBits (mountedWidth p) b.val) by
        simp [packets,List.flatMap_append]]
  rw [paddedPackets]

private theorem endingSep (xs : List (ZMod p)) (h : xs≠[]) :
    ∃ early, paddedCoefficients xs=early++[.sep] := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs a ih =>
    refine ⟨paddedCoefficients xs++(canonicalBits (mountedWidth p) a.val).map PackedCell.data,?_⟩
    rw [pad_snoc,packet,List.append_assoc]

private theorem dense_leading (xs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    (ofDense (xs++[b])).leadingCoeff=b := by
  have C := PublicHigherDerivativeTrim.canonical_kept xs b hb
  change (xs++[b])[(ofDense (xs++[b])).natDegree]?.getD 0=b
  rw [ofDense_degree _ C,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl


private theorem scalarPoly (xs : List (ZMod p)) (b : ZMod p) :
    ofDense (xs.map (· * b))=ofDense xs*C b := by
  ext j
  rw [coeff_mul_C]
  change (xs.map (· * b))[j]?.getD 0=xs[j]?.getD 0*b
  rw [List.getElem?_map]
  cases xs[j]? <;> simp

/-- Proof-only view of the literal emitted coefficients. Runtime never
computes this list or the offset. -/
def secondCoeffs (low hi gs : List (ZMod p)) (b c : ZMod p) : List (ZMod p) :=
  crossCoeffs low hi (gs.map (· * c)) b

theorem second_formula (low hi gs : List (ZMod p)) (b c : ZMod p)
    (L : hi.length=gs.length) :
    ofDense (secondCoeffs low hi gs b c) =
      ofDense (low++hi)*C b-X^low.length*(ofDense gs*C c) := by
  rw [secondCoeffs,PublicRemainderCancel.cross_formula _ _ _ _ (by simpa using L),scalarPoly]

theorem second_degree {H G : (ZMod p)[X]} (pos : 0<H.natDegree)
    (L : G.natDegree≤H.natDegree) :
    (H*C G.leadingCoeff-X^(H.natDegree-G.natDegree)*(G*C H.leadingCoeff)).natDegree < H.natDegree := by
  let n := H.natDegree
  let j := G.natDegree
  let k := n-j
  let R := H*C G.leadingCoeff-X^k*(G*C H.leadingCoeff)
  have hk : k≤n := by dsimp [k]; omega
  have eq : n-k=j := by dsimp [k,n,j]; omega
  have bound : R.natDegree≤n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i I
    have hi : n ≤ i := by omega
    have hki : k ≤ i := by omega
    change (H*C G.leadingCoeff-X^k*(G*C H.leadingCoeff)).coeff i=0
    rw [coeff_sub,coeff_mul_C,coeff_X_pow_mul',ite_eq_left hki,coeff_mul_C]
    rcases Nat.eq_or_lt_of_le hi with Z | Z
    · rw [← Z,eq,coeff_natDegree,coeff_natDegree,mul_comm H.leadingCoeff G.leadingCoeff,sub_self]
    · have hG : G.natDegree < i-k := by change j < i-k; omega
      rw [coeff_eq_zero_of_natDegree_lt Z,coeff_eq_zero_of_natDegree_lt hG,zero_mul,zero_mul,sub_zero]
  change R.natDegree<n
  omega

theorem second_gcd (H G : (ZMod p)[X]) (b c : ZMod p) (hb : b≠0) (k : Nat) :
    normalize (EuclideanDomain.gcd G (H*C b-X^k*(G*C c)))=normalize (EuclideanDomain.gcd H G) := by
  let A := X^k*C c
  have F : X^k*(G*C c)=A*G := by rw [mul_comm G (C c),← mul_assoc]
  rw [F]
  let R := H*C b-A*G
  let u := EuclideanDomain.gcd G R
  let v := EuclideanDomain.gcd H G
  have ug : u ∣ G := EuclideanDomain.gcd_dvd_left _ _
  have ur : u ∣ R := EuclideanDomain.gcd_dvd_right _ _
  have vh : v ∣ H := EuclideanDomain.gcd_dvd_left _ _
  have vg : v ∣ G := EuclideanDomain.gcd_dvd_right _ _
  apply normalize_eq_normalize
  · change u ∣ v
    apply EuclideanDomain.dvd_gcd _ ug
    have U := dvd_mul_of_dvd_left (dvd_add ur (dvd_mul_of_dvd_right ug A)) (C b⁻¹)
    have E : (R+A*G)*C b⁻¹=H := by
      dsimp [R]
      rw [sub_add_cancel,mul_assoc,← C_mul,mul_inv_cancel₀ hb,map_one,mul_one]
    rw [E] at U
    exact U
  · change v ∣ u
    apply EuclideanDomain.dvd_gcd vg
    exact dvd_sub (dvd_mul_of_dvd_left vh (C b)) (dvd_mul_of_dvd_right vg A)

private theorem fullScale (l : Layout) (old : Nat) (f : Fixed) (xs : List (ZMod p)) (b : ZMod p) :
    let n := mountedWidth p
    let x : PackedHead := ⟨[],paddedCoefficients xs⟩
    let y : PackedHead := ⟨[],paddedCoefficients (xs.map (· * b))⟩
    let m : WordHead := ⟨[],canonicalBits n b.val⟩
    ∃ (l' : Layout) (a' : Nat),
      ChargedSegment PublicHigherNormalizeRows.tick (.next ⟨l.frame n p old [],m,x,⟨[],[]⟩,f⟩)
        (.ready ⟨l'.frame n p a' [],m,x,y,f⟩) []
        (xs.length*PublicHigherNormalizeRows.rowCost n+((paddedCoefficients xs).length+2)) := by
  dsimp only
  let n := mountedWidth p
  let m : WordHead := ⟨[],canonicalBits n b.val⟩
  have V : ∀ a ∈ xs.map ZMod.val, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  obtain ⟨u,last,M⟩ := PublicHigherNormalizeRows.streamRows l n p old b.val [] m f [] [] [] (xs.map ZMod.val)
    (widthFits p) (ZMod.val_lt b) rfl V
  simp only [List.append_nil,List.length_map] at M
  rw [show n=mountedWidth p from rfl,paddedPackets,scaledWords] at M
  let x := paddedCoefficients xs
  let y := paddedCoefficients (xs.map (· * b))
  have L : x.reverse.length=y.reverse.length := by
    simp only [x,y,List.length_reverse,padLength,List.length_map]
  have F := PublicHigherNormalizeRows.sealRows ⟨u.frame n p last [],m,⟨[],x⟩,⟨[],y⟩,f⟩
    x.reverse y.reverse L
  simp only [List.reverse_reverse] at F
  exact ⟨u,last,by simpa only [List.length_reverse,List.nil_append] using M.join F⟩

private theorem scaleWidth (xs : List (ZMod p)) (b : ZMod p) :
    (paddedCoefficients (xs.map (· * b))).length=(paddedCoefficients xs).length := by
  simp only [padLength,List.length_map]

private theorem outWidth (low hi gs : List (ZMod p)) (b c : ZMod p) (L : hi.length=gs.length) :
    (paddedCoefficients (secondCoeffs low hi gs b c)).length =
      (paddedCoefficients (low++hi)).length := by
  simp [secondCoeffs,crossCoeffs,padLength,L]

private theorem captureSwitch (r : Row) (early : List PackedCell) (cs : List Bool)
    (hne : cs≠[]) (g : PackedHead) (b : WordHead) :
    let x : PackedHead := ⟨[],(early++[.sep])++packet cs⟩
    let a := takeCapture r x ⟨[],[]⟩ ⟨[],[]⟩
    ChargedSegment tick (.capturing a.1 a.2 g ⟨[],[]⟩ b)
      (.scaleG (.next ⟨r.frame,⟨[],cs⟩,g,⟨[],[]⟩,r.fixed⟩)
        ⟨⟨r.input,r.output,r.master,b,x⟩,⟨[],[]⟩⟩) []
      (PublicHigherLeadingCapture.cost (early.length+1) cs.length+1) := by
  let x : PackedHead := ⟨[],(early++[.sep])++packet cs⟩
  let a := takeCapture r x ⟨[],[]⟩ ⟨[],[]⟩
  let z := {a.1 with mode := PublicHigherLeadingCapture.Mode.ready,leading := ⟨[],cs⟩}
  have E := PublicHigherLeadingCapture.capture_exact a.1 early cs hne
  have K : execute captureTick (PublicHigherLeadingCapture.cost (early.length+1) cs.length) a.1=(z,[]) := by
    simpa only [List.length_append,List.length_cons,List.length_nil,a,z,takeCapture,x] using E
  have S := throughCapture a.1 z a.2 g ⟨[],[]⟩ b _ K rfl
  have R : afterCapture z a.2 g ⟨[],[]⟩ b =
      .scaleG (.next ⟨r.frame,⟨[],cs⟩,g,⟨[],[]⟩,r.fixed⟩)
        ⟨⟨r.input,r.output,r.master,b,x⟩,⟨[],[]⟩⟩ := by
    simp [afterCapture,releaseCapture,a,z,takeCapture]
    cases r with
    | mk f _ _ _ _ =>
      cases f with
      | mk roles tapes _ _ _ _ =>
        cases roles <;> cases tapes <;> rfl
  rwa [R] at S

def alignEntryCost (n lenR lenG countR countG earlier : Nat) :=
  1+(PublicHigherLeadingCapture.cost earlier n+1)+
    (countG*PublicHigherNormalizeRows.rowCost n+(lenG+2)+1)+
    (countR*PublicHigherNormalizeRows.rowCost n+(lenR+2)+1)

def alignFinishCost (n lenR lenG countG : Nat) :=
  (cancelCost n lenR lenG countG+1)+(copyCost lenR+1)

def secondCost (n lenR lenG countR countG earlier : Nat) :=
  1+(PublicHigherLeadingCapture.cost earlier n+1)+
    (countG*PublicHigherNormalizeRows.rowCost n+(lenG+2)+1)+
    (countR*PublicHigherNormalizeRows.rowCost n+(lenR+2)+1)+
    (cancelCost n lenR lenG countG+1)+(copyCost lenR+1)

/-- The two original scalar streams stop at the literal just-issued
CR alignment configuration. This splits the existing controller
proof, not its execution. The same row/heads by ownership feed both
receipts; no additional coefficient or cursor is mounted. -/
theorem mounted_second_split (s : PublicRemainderDecision.State) (l : Layout) (old : Nat)
    (m : WordHead) (f : Fixed) (orig original : PackedHead) (hist : List Bool)
    (low hi gs : List (ZMod p)) (b c : ZMod p) (hgs : gs≠[])
    (LL : hi.length=gs.length) (hf : f.spentExponent=⟨hist,[]⟩)
    (events : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderDecision.tick s
      (.ready .again ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
        ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],paddedCoefficients (low++(hi++[c]))⟩
        ⟨[],canonicalBits (mountedWidth p) b.val⟩) events t) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[b]
    let src : PackedHead := ⟨[],paddedCoefficients hs⟩
    let div : PackedHead := ⟨[],paddedCoefficients ds⟩
    let capB : WordHead := ⟨[],canonicalBits n b.val⟩
    let capC : WordHead := ⟨[],canonicalBits n c.val⟩
    let gd : PackedHead := ⟨[],paddedCoefficients (ds.map (· * c))⟩
    ∃ (u : Layout) (last : Nat),
      let dp := (u.frame n p last []).modulus
      let held : HoldDiff :=
        ⟨PublicRemainderDecision.park ⟨u.frame n p last [],m,orig,original,f⟩,src,div,capB,capC⟩
      let stage : State := .difference
        (.aligning ⟨.seekTarget,⟨[],paddedCoefficients (hs.map (· * b))⟩,gd⟩ dp f.spentExponent) held
      ChargedSegment tick (.prior s blank) stage events
        (t+alignEntryCost n (paddedCoefficients hs).length (paddedCoefficients ds).length
          hs.length ds.length (paddedCoefficients (low++hi)).length) ∧
      ChargedSegment tick stage
        (.ready ⟨u.frame n p last [],m,orig,original,f⟩ div
          ⟨[],paddedCoefficients (secondCoeffs low (hi++[c]) ds b c)⟩ capB
          ⟨⟨[],[]⟩,gd,capC⟩)
        [] (alignFinishCost n (paddedCoefficients hs).length (paddedCoefficients ds).length ds.length) := by
  let n := mountedWidth p
  let hs := low++(hi++[c])
  let ds := gs++[b]
  let out := paddedCoefficients (secondCoeffs low (hi++[c]) ds b c)
  let src : PackedHead := ⟨[],paddedCoefficients hs⟩
  let div : PackedHead := ⟨[],paddedCoefficients ds⟩
  let capB : WordHead := ⟨[],canonicalBits n b.val⟩
  let capC : WordHead := ⟨[],canonicalBits n c.val⟩
  let r : Row := ⟨l.frame n p old [],m,orig,original,f⟩
  let gHold : HoldG := ⟨⟨orig,original,m,capB,src⟩,⟨[],[]⟩⟩
  let gd : PackedHead := ⟨[],paddedCoefficients (ds.map (· * c))⟩
  let rh : HoldR := ⟨gHold.toOriginals,div,gd,capC⟩
  have pre : low++hi≠[] := by
    have N : gs.length≠0 := by simpa using hgs
    intro X
    have X' := congrArg List.length X
    simp only [List.length_append,List.length_nil] at X'
    omega
  obtain ⟨early,E⟩ := endingSep (low++hi) pre
  have R : src = ⟨[],(early++[.sep])++packet (canonicalBits n c.val)⟩ := by
    change (⟨[],paddedCoefficients hs⟩ : PackedHead)=_
    rw [show hs=(low++hi)++[c] by simp [hs,List.append_assoc],pad_snoc,E]
  have A := throughPrior s _ blank _ events t H rfl
  change ChargedSegment tick (.prior s blank)
    (.capturing (takeCapture r src ⟨[],[]⟩ ⟨[],[]⟩).1 (takeCapture r src ⟨[],[]⟩ ⟨[],[]⟩).2 div ⟨[],[]⟩ capB) _ _ at A
  have B := captureSwitch r early (canonicalBits n c.val)
    (by intro Z; have F := canonicalBits_length n c.val; rw [Z,List.length_nil] at F
        unfold n mountedWidth PublicNonmonicPowerIngress.mountedWidth at F; omega) div capB
  dsimp only at B
  rw [← R,canonicalBits_length] at B
  have EE : early.length+1=(paddedCoefficients (low++hi)).length := by rw [E,List.length_append]; rfl
  rw [EE] at B
  change ChargedSegment tick _ (.scaleG (.next ⟨r.frame,capC,div,⟨[],[]⟩,f⟩) gHold) [] _ at B
  obtain ⟨v,j,C⟩ := fullScale l old f ds c
  have CG := throughG _ _ gHold _ C
  change ChargedSegment tick (.scaleG (.next ⟨r.frame,capC,div,⟨[],[]⟩,f⟩) gHold)
    (.scaleR (.next ⟨v.frame n p j [],capB,src,⟨[],[]⟩,f⟩) rh) [] _ at CG
  obtain ⟨u,last,D⟩ := fullScale v j f hs b
  let rr : Row := ⟨u.frame n p last [],capB,src,⟨[],paddedCoefficients (hs.map (· * b))⟩,f⟩
  have CR := throughR _ rr rh _ D
  let dp := (u.frame n p last []).modulus
  let hold : HoldDiff :=
    ⟨PublicRemainderDecision.park ⟨u.frame n p last [],m,orig,original,f⟩,src,div,capB,capC⟩
  change ChargedSegment tick (.scaleR (.next ⟨v.frame n p j [],capB,src,⟨[],[]⟩,f⟩) rh)
    (.difference (.aligning ⟨.seekTarget,rr.output,gd⟩ dp f.spentExponent) hold) [] _ at CR
  have eq : (hi++[c]).length=ds.length := by simp [ds,LL]
  have E := cancel_padded (low.map (· * b)) ((hi++[c]).map (· * b)) (ds.map (· * c))
    (by simpa only [List.length_map] using eq) hist
  dsimp only at E
  rw [← List.map_append] at E
  have W := PublicNonmonicNormalizedLower.liveModulus u n p last []
  change dp=⟨[],canonicalBits n p⟩ at W
  rw [show PublicRemainderCancel.mountedWidth p=n from rfl,← W,← hf,scaleWidth hs b,scaleWidth ds c,List.length_map] at E
  change ChargedSegment PublicRemainderCancel.tick (.aligning ⟨.seekTarget,rr.output,gd⟩ dp f.spentExponent)
    (.done ⟨⟨[],out⟩,gd,dp,f.spentExponent⟩) [] _ at E
  have CE := throughDiff _ _ hold _ E
  let resultRow : Row := ⟨u.frame n p last [],m,orig,original,f⟩
  have ret : afterDiff ⟨⟨[],out⟩,gd,dp,f.spentExponent⟩ hold =
      .copy ⟨.write,⟨[],out⟩,src⟩ resultRow div gd capB capC := by
    rfl
  rw [ret] at CE
  have F := throughCopy out (paddedCoefficients hs) (outWidth low (hi++[c]) ds b c eq)
     resultRow div gd capB capC
  have Rlen : out.length=(paddedCoefficients hs).length := outWidth low (hi++[c]) ds b c eq
  rw [Rlen] at F
  refine ⟨u,last,?_,?_⟩
  · simpa only [alignEntryCost,Nat.add_assoc,List.append_nil] using ((A.join B).join CG).join CR
  · simpa only [alignFinishCost,List.nil_append] using CE.join F

/-- Run the real second cancellation starting on the same invocation
of the predecessor. The frame and old residue describe the actual
live arithmetic frame, not new setup; only the additional three
scratch lanes were blank from the original invocation. The old
divisor head and parked public lanes are returned, and the result
occupies the literal previous remainder lane. The scaled-divisor
scratch and coefficient c are explicitly returned occupied. -/
theorem mounted_second (s : PublicRemainderDecision.State) (l : Layout) (old : Nat)
    (m : WordHead) (f : Fixed) (orig original : PackedHead) (hist : List Bool)
    (low hi gs : List (ZMod p)) (b c : ZMod p) (hgs : gs≠[])
    (LL : hi.length=gs.length) (hf : f.spentExponent=⟨hist,[]⟩)
    (events : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderDecision.tick s
      (.ready .again ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
        ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],paddedCoefficients (low++(hi++[c]))⟩
        ⟨[],canonicalBits (mountedWidth p) b.val⟩) events t) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[b]
    ∃ (u : Layout) (last : Nat),
      ChargedSegment tick (.prior s blank)
        (.ready ⟨u.frame n p last [],m,orig,original,f⟩ ⟨[],paddedCoefficients ds⟩
          ⟨[],paddedCoefficients (secondCoeffs low (hi++[c]) ds b c)⟩
          ⟨[],canonicalBits n b.val⟩
          ⟨⟨[],[]⟩,⟨[],paddedCoefficients (ds.map (· * c))⟩,⟨[],canonicalBits n c.val⟩⟩)
        events (t+secondCost n (paddedCoefficients hs).length (paddedCoefficients ds).length
          hs.length ds.length (paddedCoefficients (low++hi)).length) := by
  obtain ⟨u,last,A,B⟩ := mounted_second_split s l old m f orig original hist low hi gs b c hgs LL hf events t H
  exact ⟨u,last,by simpa only [secondCost,alignEntryCost,alignFinishCost,Nat.add_assoc,List.append_nil] using A.join B⟩

/-- For canonical input rows, b and c in the mounted theorem are
exactly their leading coefficients. The padded output has strictly
lower degree, even when the new result is zero. -/
theorem second_semantics (low hi gs : List (ZMod p)) (b c : ZMod p)
    (nzB : b≠0) (nzC : c≠0) (gpos : gs≠[]) (L : hi.length=gs.length) :
    let H := ofDense (low++(hi++[c]))
    let G := ofDense (gs++[b])
    let P := ofDense (secondCoeffs low (hi++[c]) (gs++[b]) b c)
    P=H*C G.leadingCoeff-X^(H.natDegree-G.natDegree)*(G*C H.leadingCoeff) ∧
      P.natDegree<H.natDegree ∧
      normalize (EuclideanDomain.gcd G P)=normalize (EuclideanDomain.gcd H G) := by
  let hs := (low++hi)++[c]
  let ds := gs++[b]
  let H := ofDense hs
  let G := ofDense ds
  have lcH : H.leadingCoeff=c := dense_leading (low++hi) c nzC
  have B : G.leadingCoeff=b := dense_leading gs b nzB
  have hd : H.natDegree=low.length+hi.length := by
    rw [ofDense_degree hs (PublicHigherDerivativeTrim.canonical_kept (low++hi) c nzC)]
    simp [hs]
  have gd : G.natDegree=gs.length := by
    rw [ofDense_degree ds (PublicHigherDerivativeTrim.canonical_kept gs b nzB)]
    simp [ds]
  have off : H.natDegree-G.natDegree=low.length := by omega
  have pos : 0<H.natDegree := by
    have P := List.length_pos_iff.mpr gpos
    omega
  have eq : (hi++[c]).length=ds.length := by simp [ds,L]
  have S := second_formula low (hi++[c]) ds b c eq
  rw [← List.append_assoc] at S
  have S' : ofDense (secondCoeffs low (hi++[c]) ds b c)=
      H*C G.leadingCoeff-X^(H.natDegree-G.natDegree)*(G*C H.leadingCoeff) := by
    rw [S,off,lcH,B]
  rw [← List.append_assoc]
  refine ⟨S',?_,?_⟩
  · rw [S']
    exact second_degree pos (by omega)
  · rw [S',B,lcH]
    exact second_gcd H G b c nzB _

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond
