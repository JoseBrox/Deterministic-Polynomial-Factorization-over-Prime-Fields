import FactorizationAlgebra.PublicEuclidRotation

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidChain

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicRemainderSecond (Workspace blank)
open ConductorLiveAccumulation (Layout)

inductive Stop where
  | divisor (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | unit (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | otherRemainder (s : PublicRemainderSettle.State)
  | otherRotation (s : PublicEuclidRotation.State)

inductive State where
  | remainder (s : PublicRemainderCycle.State)
  | rotation (s : PublicEuclidRotation.State)
  | done (s : Stop)

/-- The upstream raw wrapper has no second workspace to reclaim
when the first, already classified residue is smaller or zero.
Unwrap just those clean returns, using the existing selector tick
and exactly the parked rows. True failures remain otherRemainder. -/
def afterRemainder : PublicRemainderCycle.State → Option State
  | s@(.done (.ready .smaller ..)) => some (.rotation (.prior s))
  | .done (.zero r g x b w) => some (.done (.divisor r g x b w))
  | .done (.bypass (.ready .smaller r g@⟨[],_::_⟩ x@⟨[],_::_⟩ b@⟨[],_::_⟩)
      w@⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩) =>
    some (.rotation (.prior (.done (.ready .smaller r g x b w))))
  | .done (.bypass (.zero r g@⟨[],_::_⟩ x@⟨[],[]⟩ b@⟨[],_::_⟩)
      w@⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩) =>
    some (.done (.divisor r g x b w))
  | .done z => some (.done (.otherRemainder z))
  | _ => none

theorem after_clean_first_smaller (r : Row) (g x : List PackedCell) (b : List Bool)
    (hg : g≠[]) (hx : x≠[]) (hb : b≠[]) :
    afterRemainder (.done (.bypass (.ready .smaller r ⟨[],g⟩ ⟨[],x⟩ ⟨[],b⟩) blank)) =
      some (.rotation (.prior (.done (.ready .smaller r ⟨[],g⟩ ⟨[],x⟩ ⟨[],b⟩ blank)))) := by
  cases g <;> cases x <;> cases b <;> first | rfl | contradiction

theorem after_clean_first_zero (r : Row) (g : List PackedCell) (b : List Bool)
    (hg : g≠[]) (hb : b≠[]) :
    afterRemainder (.done (.bypass (.zero r ⟨[],g⟩ ⟨[],[]⟩ ⟨[],b⟩) blank)) =
      some (.done (.divisor r ⟨[],g⟩ ⟨[],[]⟩ ⟨[],b⟩ blank)) := by
  cases g <;> cases b <;> first | rfl | contradiction

def afterRotation : PublicEuclidRotation.State → Option State
  | .started s => some (.remainder s)
  | .singleton r g x b w => some (.done (.unit r g x b w))
  | z@(.invalid ..) | z@(.bypass ..) => some (.done (.otherRotation z))
  | _ => none

/-- Finite control joins the existing physical bodies. Rotation
executes the real launch tick, and the next remainder resumes its
actual running state rather than restarting. A zero stops with the
same divisor, and a singleton stops with its actual unit word, not
an emitted normalized polynomial. -/
def tick : State → State × List Bool
  | .remainder s =>
    match afterRemainder s with
    | some z => (z,[])
    | none => let e := PublicRemainderCycle.tick s; (.remainder e.1,e.2)
  | .rotation s =>
    match afterRotation s with
    | some z => (z,[])
    | none => let e := PublicEuclidRotation.tick s; (.rotation e.1,e.2)
  | z@(.done _) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .remainder (PublicRemainderCycle.fromRaw p bs)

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

theorem throughRemainder (s z : PublicRemainderCycle.State) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicRemainderCycle.tick s z out n)
    (D : afterRemainder z=some v) : ChargedSegment tick (.remainder s) v out (n+1) := by
  apply reaches PublicRemainderCycle.tick tick afterRemainder State.remainder id
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [afterRemainder,reduceCtorEq] at h
    rfl

theorem throughRotation (s z : PublicEuclidRotation.State) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicEuclidRotation.tick s z out n)
    (D : afterRotation z=some v) : ChargedSegment tick (.rotation s) v out (n+1) := by
  apply reaches PublicEuclidRotation.tick tick afterRotation State.rotation id
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [afterRotation,reduceCtorEq] at h
    all_goals rfl

theorem done_execute (z : Stop) (n : Nat) : execute tick n (.done z)=(.done z,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih,List.nil_append]

/-- Every linked stage is an actual contiguous trace. The proof-side
count is the number of admitted positive-degree divisor stages,
and the tick allowance is the sum of their charged local allowances. -/
inductive Stages : Nat → Nat → State → State → Prop
  | last {s : PublicRemainderCycle.State} {z : Stop} {cost : Nat}
      (seg : ChargedSegment tick (.remainder s) (.done z) [] cost) :
      Stages 1 cost (.remainder s) (.done z)
  | more {s m : PublicRemainderCycle.State} {z : State} {k cost budget : Nat}
      (head : ChargedSegment tick (.remainder s) (.remainder m) [] cost)
      (rest : Stages k budget (.remainder m) z) :
      Stages (k+1) (cost+budget) (.remainder s) z

theorem Stages.execute_joined {n budget : Nat} {s z : State}
    (S : Stages n budget s z) : ChargedSegment tick s z [] budget := by
  induction S with
  | last seg => exact seg
  | more first _ after => simpa only [List.nil_append] using first.join after

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicEuclidRotation.mountedWidth p

inductive Entry where | guarded | launched

def seed (entry : Entry) (q : PublicRemainderFinite.Front p)
    (m : WordHead) (f : Fixed) (orig original g : PackedHead) (b : ZMod p) :
    PublicRemainderCycle.State :=
  match entry with
  | .guarded => .upstream (q.inlet m f orig original g b)
  | .launched =>
    let r : Row := ⟨q.layout.frame (mountedWidth p) p q.old [],m,orig,original,f⟩
    .running (PublicRemainderCycle.body r g ⟨[],paddedCoefficients q.rows⟩
      ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank)

def restBudget (entry : Entry) (n : Nat) : Nat :=
  match entry with | .guarded => n | .launched => n-1

omit [Fact (Nat.Prime p)] in
/-- The guarded and already-launched entries differ by precisely the
existing cycle's first physical tick. Rotation pays that tick; the
continuation cannot pay it twice or pretend the inlet is absorbing. -/
theorem seed_launch (q : PublicRemainderFinite.Front p) (m : WordHead) (f : Fixed)
    (orig original g : PackedHead) (b : ZMod p) :
    PublicRemainderCycle.tick (seed .guarded q m f orig original g b)=
      (seed .launched q m f orig original g b,[]) := rfl

omit [Fact (Nat.Prime p)] in
theorem resume_seed (entry : Entry) (q : PublicRemainderFinite.Front p) (m : WordHead) (f : Fixed)
    (orig original g : PackedHead) (b : ZMod p) (z : PublicRemainderSettle.State) (n : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick (seed .guarded q m f orig original g b) (.done z) [] n) :
    ChargedSegment PublicRemainderCycle.tick (seed entry q m f orig original g b) (.done z) []
      (restBudget entry n) := by
  cases entry with
  | guarded => exact H
  | launched =>
    obtain ⟨i,hi,E⟩ := H
    cases i with
    | zero => simp [execute,seed] at E
    | succ i =>
      simp only [execute.eq_2,seed_launch,List.nil_append] at E
      exact ⟨i,by change i≤n-1; omega,E⟩

/-- Mathematical interpretation of a literal terminal tape. The
returned divisor can be nonmonic, and the guarded singleton contains
its original nonzero constant, not a manufactured word for one. -/
inductive Physical (m : WordHead) (f : Fixed) (orig original : PackedHead) :
    Stop → (ZMod p)[X] → Prop
  | divisor (l : Layout) (old : Nat) (gs : List (ZMod p)) (b : ZMod p)
      (positive : gs≠[]) (nb : b≠0) :
      Physical m f orig original
        (.divisor ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
          ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],[]⟩
          ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank) (ofDense (gs++[b]))
  | unit (l : Layout) (old : Nat) (oldG : List PackedCell) (b : WordHead) (a : ZMod p) (ha : a≠0) :
      Physical m f orig original
        (.unit ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
          ⟨[],oldG⟩ ⟨[],paddedCoefficients [a]⟩ b blank) (C a)

/-- Actual retired divisor at a unit stop. A unit answer does not
make its older, independently owned divisor a singleton or blank. -/
def UnitSpareFits (p d : Nat) (g : PackedHead) : Prop :=
  g.past=[] ∧ g.rest.length≤(d+1)*(mountedWidth p+1)

theorem UnitSpareFits.mono {p d D : Nat} {g : PackedHead}
    (H : UnitSpareFits p d g) (le : d≤D) : UnitSpareFits p D g :=
  ⟨H.1,H.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1))⟩

/-- The actual old scalar lane retired with a positive-degree Euclid
divisor is still at its canonical-width, rewound boundary. -/
def UnitCapFits (p : Nat) (b : WordHead) : Prop :=
  b.past=[] ∧ b.rest.length=mountedWidth p

/-- Both retired lanes from the same unit stop. Only the packed lane
uses the degree ceiling. -/
def UnitRetiredFits (p d : Nat) (g : PackedHead) (b : WordHead) : Prop :=
  UnitSpareFits p d g ∧ UnitCapFits p b

theorem UnitRetiredFits.mono {p d D : Nat} {g : PackedHead} {b : WordHead}
    (H : UnitRetiredFits p d g b) (le : d≤D) : UnitRetiredFits p D g b :=
  ⟨UnitSpareFits.mono H.1 le,H.2⟩

def UnitStopCapFits (p : Nat) : Stop → Prop
  | .unit _ _ _ b _ => UnitCapFits p b
  | _ => True

def UnitStopSpareFits (p d : Nat) : Stop → Prop
  | .unit _ g _ _ _ => UnitSpareFits p d g
  | _ => True

private theorem UnitStopSpareFits.mono {p d D : Nat} {s : Stop}
    (H : UnitStopSpareFits p d s) (le : d≤D) : UnitStopSpareFits p D s := by
  cases s with
  | unit r g x b w => exact UnitSpareFits.mono H le
  | _ => trivial

structure Receipt {p : Nat} [Fact p.Prime] (d : Nat) (s : State)
    (m : WordHead) (f : Fixed) (orig original : PackedHead) (R G : (ZMod p)[X]) where
  stop : Stop
  value : (ZMod p)[X]
  rounds : Nat
  budget : Nat
  positive : 0<rounds
  bound : rounds≤d
  trace : Stages rounds budget s (.done stop)
  physical : Physical m f orig original stop value
  gcd : normalize value=normalize (EuclideanDomain.gcd R G)
  unitSpare : UnitStopSpareFits p d stop
  unitCap : UnitStopCapFits p stop

theorem Receipt.at_budget {d : Nat} {s : State} {m : WordHead} {f : Fixed}
    {orig original : PackedHead} {R G : (ZMod p)[X]} (F : Receipt d s m f orig original R G) :
    execute tick F.budget s=(.done F.stop,[]) := by
  obtain ⟨i,h,E⟩ := F.trace.execute_joined
  have K : i+(F.budget-i)=F.budget := Nat.add_sub_of_le h
  conv_lhs => rw [← K]
  simp only [execute_add,E,done_execute,List.nil_append]

/-- A receipt may consume spare fuel only once it has reached its
genuine absorbing stop. In particular a span cap never pads a live
rotation or a cancellation boundary. -/
theorem Receipt.at_upper_budget {d : Nat} {s : State} {m : WordHead} {f : Fixed}
    {orig original : PackedHead} {R G : (ZMod p)[X]}
    (F : Receipt d s m f orig original R G) {fuel : Nat} (h : F.budget≤fuel) :
    execute tick fuel s=(.done F.stop,[]) := by
  conv_lhs => rw [← Nat.add_sub_of_le h]
  simp only [execute_add,F.at_budget,done_execute,List.nil_append]

private theorem keptDegree (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (pre++[a])).natDegree=pre.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept pre a ha)]
  simp

private theorem singleton_poly (a : ZMod p) : ofDense [a]=C a := by
  ext i
  change ([a] : List (ZMod p))[i]?.getD 0=(C a).coeff i
  rw [coeff_C]
  cases i <;> simp

private theorem constant_gcd (G : (ZMod p)[X]) (a : ZMod p) (ha : a≠0) :
    normalize (EuclideanDomain.gcd G (C a))=normalize (C a) := by
  apply normalize_eq_normalize
  · exact EuclideanDomain.gcd_dvd_right _ _
  · refine ⟨C a⁻¹*EuclideanDomain.gcd G (C a),?_⟩
    rw [← mul_assoc,← C_mul,mul_inv_cancel₀ ha,map_one,one_mul]

/-- The guarded-unit boundary has unit normalized gcd semantically;
the physical state still contains the original constant. -/
theorem physical_unit_normalizes {m : WordHead} {f : Fixed} {orig original : PackedHead}
    {r : Row} {g x : PackedHead} {b : WordHead} {w : Workspace} {P : (ZMod p)[X]}
    (H : Physical m f orig original (.unit r g x b w) P) : normalize P=1 := by
  cases H with
  | unit l old g b a ha =>
    have U : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
    exact normalize_eq_one.mpr U

set_option maxHeartbeats 1500000

/-- Actual rotation work and selectors, or actual singleton shape
probe and selectors, whichever costs more. A zero needs only the
remainder exit, also covered here. -/
def rotationAllowance (w L : Nat) : Nat :=
  max (PublicEuclidRotation.rotateCost w L+3) (PublicEuclidRotation.shapeCost w+4)

def degreeBudget (p records r g : Nat) : Nat :=
  let w := mountedWidth p
  let P := PublicRemainderFinite.passBudget p records
  let H := rotationAllowance w (records*(w+1))
  r*P+g*(P+H)

/-- Uniform reference budget from an already authenticated inlet.
The spans and degrees are proof-only; no countdown is added. -/
def spanBudget (p records : Nat) : Nat :=
  let w := mountedWidth p
  let P := PublicRemainderFinite.passBudget p records
  let H := rotationAllowance w (records*(w+1))
  records*(2*P+H)

theorem degreeBudget_le_span (p N : Nat) {r g : Nat} (hr : r≤N) (hg : g≤N) :
    degreeBudget p N r g≤spanBudget p N := by
  let P := PublicRemainderFinite.passBudget p N
  let H := rotationAllowance (mountedWidth p) (N*(mountedWidth p+1))
  change r*P+g*(P+H)≤N*(2*P+H)
  calc
    _ ≤ N*P+N*(P+H) := Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_right _ hg)
    _ = _ := by ring

/-- At rotation the literal old divisor becomes the next dividend,
so its degree cancels the subtraction in the current degree gap.
The strict fall in divisor degree pays the extra cut and selectors. -/
theorem degreeGap_telescope (r g d P H : Nat) (hg : g≤r) (hd : d<g) :
    (r-g+1)*P+H+(g*P+d*(P+H))≤r*P+g*(P+H) := by
  have E : (r-g)*P+g*P=r*P := by rw [← Nat.add_mul,Nat.sub_add_cancel hg]
  calc
    _ = ((r-g)*P+g*P)+(d+1)*(P+H) := by ring
    _ ≤ r*P+g*(P+H) := by
      rw [E]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _

theorem rotation_mono (w l L : Nat) (h : l≤L) :
    PublicEuclidRotation.rotateCost w l≤PublicEuclidRotation.rotateCost w L := by
  unfold PublicEuclidRotation.rotateCost PublicHigherLeadingCapture.cost
  gcongr

/-- The same Euclidean span tariff grows with its allowed coefficient count. -/
theorem spanBudget_mono (p : ℕ) {n N : ℕ} (H : n≤N) :
    spanBudget p n≤spanBudget p N := by
  let w := mountedWidth p
  have rot : rotationAllowance w (n*(w+1))≤rotationAllowance w (N*(w+1)) := by
    unfold rotationAllowance
    exact max_le_max (Nat.add_le_add_right (rotation_mono _ _ _ (Nat.mul_le_mul_right _ H)) 3) le_rfl
  change n*(2*PublicRemainderFinite.passBudget p n+rotationAllowance w (n*(w+1)))≤
    N*(2*PublicRemainderFinite.passBudget p N+rotationAllowance w (N*(w+1)))
  exact Nat.mul_le_mul H
    (Nat.add_le_add (Nat.mul_le_mul_left _ (PublicRemainderFinite.passBudget_mono p H)) rot)

private theorem descend (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩) (N d : Nat) :
    ∀ (entry : Entry) (gs : List (ZMod p)) (b : ZMod p) (q : PublicRemainderFinite.Front p),
      gs.length=d → gs≠[] → b≠0 → q.hi.length=gs.length → q.top≠0 → q.rows.length≤N →
      let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
      ∃ E : Receipt d (.remainder (seed entry q m f orig original g b))
        m f orig original (ofDense q.rows) (ofDense (gs++[b])),
      E.budget≤degreeBudget p N (ofDense q.rows).natDegree (ofDense (gs++[b])).natDegree := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro entry gs b q hd hgs hb L hc span
    let n := mountedWidth p
    let ds := gs++[b]
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let bh : WordHead := ⟨[],canonicalBits n b.val⟩
    let inlet := seed entry q m f orig original g b
    let G := ofDense ds
    let R := ofDense q.rows
    have dpos : 0<d := by rw [← hd]; exact List.length_pos_iff.mpr hgs
    obtain ⟨F⟩ := PublicRemainderFinite.finite_from_again m f orig original hist hf gs b hgs hb q L hc
    let r : Row := ⟨F.layout.frame n p F.last [],m,orig,original,f⟩
    let K := F.cuts*PublicRemainderFinite.passBudget p q.rows.length
    let P := PublicRemainderFinite.passBudget p N
    let cells := N*(n+1)
    let H := rotationAllowance n cells
    let gr := G.natDegree
    let rr := R.natDegree
    have rDeg : rr=(q.low++q.hi).length := by
      change (ofDense q.rows).natDegree=_
      rw [PublicRemainderFinite.Front.rows,← List.append_assoc]
      exact keptDegree _ _ hc
    have gDeg : gr=d := (keptDegree gs b hb).trans hd
    have size : q.rows.length=rr+1 := by
      rw [rDeg,PublicRemainderFinite.Front.rows,← List.append_assoc]
      simp only [List.length_append,List.length_cons,List.length_nil]
    have ge : gr≤rr := by
      rw [gDeg,rDeg,← hd,← L,List.length_append]
      omega
    have gpos : 0<gr := gDeg ▸ dpos
    have dsLength : ds.length=gr+1 := by
      rw [gDeg,← hd]
      simp only [ds,List.length_append,List.length_cons,List.length_nil]
    have gSpan : ds.length≤N := by omega
    have Kcap : restBudget entry K≤(rr-gr+1)*P := by
      have rest : restBudget entry K≤K := by cases entry <;> simp [restBudget]
      have old := Nat.mul_le_mul_left F.cuts (PublicRemainderFinite.passBudget_mono p span)
      have next := Nat.mul_le_mul_right P F.count_le
      exact rest.trans (old.trans next)
    have no_recurse (cost : Nat) (h : cost≤(rr-gr+1)*P+H) :
        cost≤degreeBudget p N rr gr := by
      change cost≤rr*P+gr*(P+H)
      have J := degreeGap_telescope rr gr 0 P H ge gpos
      exact h.trans ((Nat.le_add_right _ _).trans J)
    have Zcap : 1≤H := by
      have W : 1≤PublicEuclidRotation.rotateCost n cells+3 := by omega
      exact W.trans (Nat.le_max_left _ _)
    have Ucap : PublicEuclidRotation.shapeCost n+4≤H := Nat.le_max_right _ _
    have Rcap (l : Nat) (h : l≤cells) : PublicEuclidRotation.rotateCost n l+3≤H :=
      (Nat.add_le_add_right (rotation_mono n l cells h) _).trans (Nat.le_max_left _ _)
    rcases F.observed with ⟨zero,fin⟩ | ⟨nonzero,pre,a,ha,fin,read⟩
    · let z : Stop := .divisor r g ⟨[],[]⟩ bh blank
      have W := F.trace.executed
      rw [fin] at W
      have U : ChargedSegment PublicRemainderCycle.tick (seed .guarded q m f orig original g b)
          (.done (.zero r g ⟨[],[]⟩ bh blank)) [] K := W
      have A := throughRemainder inlet _ (.done z) [] _ (resume_seed entry q m f orig original g b _ K U) rfl
      have Gcd := F.gcd
      rw [zero,EuclideanDomain.gcd_zero_right] at Gcd
      let cost := restBudget entry K+1
      refine ⟨⟨z,G,1,cost,Nat.one_pos,dpos,.last A,.divisor F.layout F.last gs b hgs hb,Gcd,True.intro,True.intro⟩,?_⟩
      exact no_recurse cost (Nat.add_le_add Kcap Zcap)
    · let x : PackedHead := ⟨[],paddedCoefficients (pre++[a])⟩
      let smaller : PublicRemainderCycle.State := .done (.ready .smaller r g x bh blank)
      have W := F.trace.executed
      rw [fin] at W
      have U : ChargedSegment PublicRemainderCycle.tick (seed .guarded q m f orig original g b)
          smaller [] K := W
      have A := throughRemainder inlet smaller (.rotation (.prior smaller)) [] _
        (resume_seed entry q m f orig original g b _ K U) rfl
      have S : ChargedSegment PublicRemainderCycle.tick smaller smaller [] 0 := ⟨0,Nat.le_refl _,rfl⟩
      have V := readPadded_padded (pre++[a]) (PublicHigherDerivativeTrim.canonical_kept pre a ha)
      have val : F.value=ofDense (pre++[a]) := (Prod.mk.inj (Option.some.inj (read.symm.trans V))).2
      by_cases empty : pre=[]
      · subst pre
        let z : Stop := .unit r g ⟨[],paddedCoefficients [a]⟩ bh blank
        have E := PublicEuclidRotation.singleton_intact smaller r g a bh blank [] 0 S
        have B := throughRotation _ _ (.done z) [] _ E rfl
        have stage := A.join B
        have P : F.value=C a := val.trans (singleton_poly a)
        have Gcd := F.gcd
        rw [P] at Gcd
        let cost := restBudget entry K+1+(0+1+(PublicEuclidRotation.shapeCost (PublicEuclidRotation.mountedWidth p)+1)+1)
        have trace : Stages 1 cost (.remainder inlet) (.done z) := by
          apply Stages.last
          simpa only [List.nil_append] using stage
        have spare : UnitStopSpareFits p d z := by
          change UnitSpareFits p d g
          refine ⟨rfl,?_⟩
          change (paddedCoefficients ds).length≤(d+1)*(n+1)
          simpa only [PublicRemainderFinite.paddedSpan,dsLength,gDeg,n,mountedWidth,
            PublicEuclidRotation.mountedWidth,PublicRemainderCycle.mountedWidth] using
            (Nat.le_refl ((d+1)*(mountedWidth p+1)))
        have cap : UnitStopCapFits p z := by
          change UnitCapFits p bh
          exact ⟨rfl,canonicalBits_length _ _⟩
        refine ⟨⟨z,C a,1,cost,Nat.one_pos,dpos,trace,.unit F.layout F.last (paddedCoefficients ds) bh a ha,
          (constant_gcd G a ha).symm.trans Gcd,spare,cap⟩,?_⟩
        apply no_recurse
        change cost≤_
        have W := Nat.add_le_add Kcap Ucap
        change restBudget entry K+1+(0+1+(PublicEuclidRotation.shapeCost n+1)+1)≤_
        omega
      · have dLower : pre.length<d := by
          have lower := F.smaller
          rw [val,keptDegree pre a ha,keptDegree gs b hb,hd] at lower
          exact lower
        have legit : ¬ (ofDense (gs++[b])).natDegree < (ofDense (pre++[a])).natDegree := by
          rw [keptDegree gs b hb,keptDegree pre a ha,hd]
          omega
        obtain ⟨low,hi,split,hiLen⟩ := PublicRemainderCycle.nextSplit gs pre b a hb ha legit
        let q' : PublicRemainderFinite.Front p := ⟨F.layout,F.last,low,hi,b⟩
        have rows : q'.rows=ds := by simp [q',PublicRemainderFinite.Front.rows,ds,split,List.append_assoc]
        have E := PublicEuclidRotation.rotate_launch smaller r g pre b a empty [] 0 S
        let next := seed .launched q' m f orig original x a
        have nextHead : next = .running (PublicRemainderCycle.body r x g
            ⟨[],canonicalBits n a.val⟩ blank) := by
          change (.running (PublicRemainderCycle.body r x ⟨[],paddedCoefficients q'.rows⟩
            ⟨[],canonicalBits n a.val⟩ blank) : PublicRemainderCycle.State)=_
          rw [rows]
        let rotCost := 0+PublicEuclidRotation.rotateCost n (paddedCoefficients pre).length+1
        change ChargedSegment PublicEuclidRotation.tick (.prior smaller)
          (.started (.running (PublicRemainderCycle.body r x g ⟨[],canonicalBits n a.val⟩ blank))) [] rotCost at E
        rw [← nextHead] at E
        have B := throughRotation _ _ (.remainder next) [] _ E rfl
        let cost := restBudget entry K+1+(rotCost+1)
        have stage : ChargedSegment tick (.remainder inlet) (.remainder next) [] cost := by
          simpa only [List.nil_append] using A.join B
        have qSpan : q'.rows.length≤N := by rw [rows]; exact gSpan
        obtain ⟨Q,Qcap⟩ := ih pre.length dLower .launched pre a q' rfl empty ha hiLen hb qSpan
        have trace : Stages Q.rounds Q.budget (.remainder next) (.done Q.stop) := Q.trace
        have hFinal : normalize Q.value=normalize (EuclideanDomain.gcd G F.value) := by
          calc
            normalize Q.value =
                normalize (EuclideanDomain.gcd (ofDense q'.rows) (ofDense (pre++[a]))) := Q.gcd
            _ = normalize (EuclideanDomain.gcd G (ofDense (pre++[a]))) :=
              congrArg (fun x => normalize (EuclideanDomain.gcd (ofDense x) (ofDense (pre++[a])))) rows
            _ = normalize (EuclideanDomain.gcd G F.value) :=
              congrArg (fun x => normalize (EuclideanDomain.gcd G x)) val.symm
        have bound : Q.rounds+1≤d := by
          have H := Q.bound
          omega
        have pSpan : pre.length≤N := by
          have h : pre.length<gr := by rwa [gDeg]
          have v : ds.length=gr+1 := by
            rw [gDeg,← hd]
            simp only [ds,List.length_append,List.length_cons,List.length_nil]
          omega
        have Lspan : (paddedCoefficients pre).length≤cells := by
          have W := PublicRemainderFinite.paddedSpan pre
          change (paddedCoefficients pre).length=pre.length*(n+1) at W
          rw [W]
          exact Nat.mul_le_mul_right _ pSpan
        have hCost : cost≤(rr-gr+1)*P+H := by
          have W := Nat.add_le_add Kcap (Rcap _ Lspan)
          dsimp only [cost,rotCost]
          omega
        have Q' : Q.budget≤gr*P+pre.length*(P+H) := by
          have J : degreeBudget p N (ofDense q'.rows).natDegree (ofDense (pre++[a])).natDegree=
              gr*P+pre.length*(P+H) := by
            rw [rows,keptDegree pre a ha]
            rfl
          exact Qcap.trans J.le
        have dLt : pre.length<gr := by rwa [gDeg]
        refine ⟨⟨Q.stop,Q.value,Q.rounds+1,cost+Q.budget,Nat.succ_pos _,bound,.more stage trace,Q.physical,
          hFinal.trans F.gcd,UnitStopSpareFits.mono Q.unitSpare (Nat.le_of_lt dLower),Q.unitCap⟩,?_⟩
        exact (Nat.add_le_add hCost Q').trans (degreeGap_telescope rr gr pre.length P H ge dLt)

/-- Finite authenticated positive-degree Euclidean chain. Each actual
rotated divisor has strictly lower degree, so no host loop counter
or resupplied row is used. The result is a physical gcd representative,
not a claim that normalization/output packing has run. -/
theorem from_admitted_bounded (entry : Entry) (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (gs : List (ZMod p)) (b : ZMod p) (hgs : gs≠[]) (hb : b≠0)
    (q : PublicRemainderFinite.Front p) (L : q.hi.length=gs.length) (hc : q.top≠0)
    (N : Nat) (span : q.rows.length≤N) :
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
    let R := ofDense q.rows
    let G := ofDense (gs++[b])
    ∃ E : Receipt G.natDegree (.remainder (seed entry q m f orig original g b))
      m f orig original R G, E.budget≤degreeBudget p N R.natDegree G.natDegree ∧
        degreeBudget p N R.natDegree G.natDegree≤spanBudget p N := by
  dsimp only
  have Hg := keptDegree gs b hb
  obtain ⟨E,H⟩ := descend m f orig original hist hf N gs.length entry gs b q rfl hgs hb L hc span
  have Hr : (ofDense q.rows).natDegree=(q.low++q.hi).length := by
    rw [PublicRemainderFinite.Front.rows,← List.append_assoc]
    exact keptDegree _ _ hc
  have rows : q.rows.length=(q.low++q.hi).length+1 := by
    rw [PublicRemainderFinite.Front.rows,← List.append_assoc]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have rSpan : (ofDense q.rows).natDegree≤N := by rw [Hr]; omega
  have gSpan : (ofDense (gs++[b])).natDegree≤N := by
    rw [Hg,← L]
    simp only [List.length_append] at rows
    omega
  have C := degreeBudget_le_span p N rSpan gSpan
  have J := congrArg (degreeBudget p N (ofDense q.rows).natDegree) Hg
  rw [Hg]
  exact ⟨E,H.trans J.le,J.symm.le.trans C⟩

/-- Finite authenticated positive-degree Euclidean chain. Each actual
rotated divisor has strictly lower degree, so no host loop counter
or resupplied row is used. The result is a physical gcd representative,
not a claim that normalization/output packing has run. -/
theorem from_admitted (entry : Entry) (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (gs : List (ZMod p)) (b : ZMod p) (hgs : gs≠[]) (hb : b≠0)
    (q : PublicRemainderFinite.Front p) (L : q.hi.length=gs.length) (hc : q.top≠0) :
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
    let R := ofDense q.rows
    let G := ofDense (gs++[b])
    Nonempty (Receipt G.natDegree (.remainder (seed entry q m f orig original g b))
      m f orig original R G) := by
  dsimp only
  obtain ⟨E,_,_⟩ := from_admitted_bounded entry m f orig original hist hf gs b hgs hb q L hc
    q.rows.length (Nat.le_refl _)
  exact ⟨E⟩

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidChain
