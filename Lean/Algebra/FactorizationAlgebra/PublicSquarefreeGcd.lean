import FactorizationAlgebra.PublicQuotientInner

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeGcd

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientTerminal (Saved)
open PublicQuotientInner (Decoded)
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace blank)
open PublicEuclidMonic.Copy (Rail)
open PublicRemainderDecision (Compare Tag compareTick compareCost)
open PublicEuclidRotation (Scan Shape shapeTick shapeCost)

set_option maxHeartbeats 1500000

structure Context where
  row : Row
  one : WordHead
  work : Workspace

structure Masters where
  w : PackedHead
  c : PackedHead

structure Result where
  restored : Masters
  answer : PublicEuclidMonic.Returned

inductive State where
  | prior (s : PublicQuotientLoop.State) (added : PackedHead)
  | copyW (s : Rail PackedCell) (cfg : Context) (c added : PackedHead)
  | copyC (s : Rail PackedCell) (cfg : Context) (w wCopy : PackedHead)
  | order (s : Compare) (cfg : Context) (old : Masters)
  | shape (s : Scan) (cfg : Context) (old : Masters) (dividend : PackedHead)
  | run (s : PublicEuclidMonic.State) (old : Masters)
  | ready (s : Result)
  | refused (out : Saved) (q added : PackedHead)
  | outside (s : Scan) (cfg : Context) (old : Masters) (dividend : PackedHead)

def virgin (s : PackedHead) : Bool := s.past.isEmpty && s.rest.isEmpty
def idleWork (s : Workspace) : Bool :=
  virgin s.target && virgin s.divisor && s.coefficient.past.isEmpty && s.coefficient.rest.isEmpty

def preflight (out : Saved) (q added : PackedHead) : Bool :=
  q.past.isEmpty && out.g.past.isEmpty && out.b.past.isEmpty &&
    virgin out.x && virgin added && idleWork out.work

def copy (src dest : PackedHead) : Rail PackedCell :=
  ⟨.write true,src.past,src.rest,dest.past,dest.rest⟩

def takeSource (s : Rail PackedCell) : PackedHead := ⟨s.sourcePast,s.sourceRest⟩
def takeDest (s : Rail PackedCell) : PackedHead := ⟨s.destPast,s.destRest⟩

def start (out : Saved) (q added : PackedHead) : State :=
  .copyW (copy q out.x) ⟨out.row,out.b,out.work⟩ out.g added

def afterW (s : Rail PackedCell) (cfg : Context) (c added : PackedHead) : State :=
  .copyC (copy c added) cfg (takeSource s) (takeDest s)

def afterC (s : Rail PackedCell) (cfg : Context) (w wCopy : PackedHead) : State :=
  .order ⟨.forward,wCopy,takeDest s⟩ cfg ⟨w,takeSource s⟩

def afterOrder (s : Compare) (cfg : Context) (old : Masters) (tag : Tag) : State :=
  let (dividend,divisor) := match tag with
    | .again => (s.word,s.divisor)
    | .smaller => (s.divisor,s.word)
  .shape ⟨.first false,divisor⟩ cfg old dividend

def monicInlet (cfg : Context) (dividend divisor : PackedHead) : PublicEuclidMonic.State :=
  .prior (.remainder (.upstream (.ready .again cfg.row divisor dividend cfg.one cfg.work)))

/-- The extra packed lane is mounted once at raw ingress; it is not
presented with any arithmetic data. The retired x lane and that extra
lane receive separately charged literal copies. After the measured
comparison and smaller-degree admission the old Euclid and old monic
writer own those copies, not either of the original two masters. -/
def tick : State → State × List Bool
  | .prior (.emit (.ready out q)) added =>
    if preflight out q added then (start out q added,[]) else (.refused out q added,[])
  | .prior s added => let z := PublicQuotientLoop.tick s; (.prior z.1 added,z.2)
  | .copyW s cfg c added =>
    match s.mode with
    | .ready => (afterW s cfg c added,[])
    | _ => let z := PublicEuclidMonic.Copy.tick PublicSquarefreeDivision.copyCell s
           (.copyW z.1 cfg c added,z.2)
  | .copyC s cfg w wc =>
    match s.mode with
    | .ready => (afterC s cfg w wc,[])
    | _ => let z := PublicEuclidMonic.Copy.tick PublicSquarefreeDivision.copyCell s
           (.copyC z.1 cfg w wc,z.2)
  | .order s cfg old =>
    match s.mode with
    | .done tag => (afterOrder s cfg old tag,[])
    | _ => let z := compareTick s; (.order z.1 cfg old,z.2)
  | .shape s cfg old dividend =>
    match s.mode with
    | .done .positive => (.run (monicInlet cfg dividend s.lane) old,[])
    | .done _ => (.outside s cfg old dividend,[])
    | _ => let z := shapeTick s; (.shape z.1 cfg old dividend,z.2)
  | .run (.ready r) old => (.ready ⟨old,r⟩,[])
  | .run s old => let z := PublicEuclidMonic.tick s; (.run z.1 old,z.2)
  | s@(.ready _) | s@(.refused ..) | s@(.outside ..) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .prior (PublicQuotientLoop.fromRaw p bs) ⟨[],[]⟩


private theorem relay {A : Type} (src : A→A×List Bool) (test : A→Bool)
    (wrap next : A→State)
    (go : ∀ s, test s=false → tick (wrap s)=(wrap (src s).1,(src s).2))
    (stop : ∀ s, test s=true → tick (wrap s)=(next s,[]))
    (idle : ∀ s, test s=true → src s=(s,[]))
    (n : Nat) (s z : A) (ev : List Bool)
    (H : execute src n s=(z,ev)) (Q : test z=true) :
    ChargedSegment tick (wrap s) (next z) ev (n+1) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,stop _ Q,List.nil_append]⟩
  | succ n ih =>
    cases K : test s with
    | false =>
      have W := congrArg Prod.fst H
      change (execute src n (src s).1).1=z at W
      have W' : execute src n (src s).1=(z,(execute src n (src s).1).2) := Prod.ext W rfl
      obtain ⟨t,tCap,R⟩ := ih (src s).1 _ W'
      refine ⟨t+1,by omega,?_⟩
      have Y := congrArg Prod.snd H
      simp only [execute.eq_2,go s K,R]
      exact congrArg (fun e => (next z,e)) Y
    | true =>
      have absorbed : ∀ m, execute src m s=(s,[]) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,idle s K,ih,List.nil_append]
      rw [absorbed] at H
      rcases Prod.mk.inj H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,stop _ K,List.nil_append]⟩

private def copyReady (s : Rail PackedCell) : Bool :=
  match s.mode with | .ready => true | _ => false

private theorem liftW (a z : Rail PackedCell) (cfg : Context) (c added : PackedHead)
    (n : Nat) (E : execute (PublicEuclidMonic.Copy.tick PublicSquarefreeDivision.copyCell) n a=(z,[]))
    (Q : copyReady z=true) :
    ChargedSegment tick (.copyW a cfg c added) (afterW z cfg c added) [] (n+1) := by
  apply relay _ copyReady (fun x => .copyW x cfg c added) (fun x => afterW x cfg c added)
    _ _ _ n a z [] E Q
  all_goals intro s K; rcases s with ⟨m,_,_,_,_⟩; cases m <;> first | rfl | cases K

private theorem liftC (a z : Rail PackedCell) (cfg : Context) (w wc : PackedHead)
    (n : Nat) (E : execute (PublicEuclidMonic.Copy.tick PublicSquarefreeDivision.copyCell) n a=(z,[]))
    (Q : copyReady z=true) :
    ChargedSegment tick (.copyC a cfg w wc) (afterC z cfg w wc) [] (n+1) := by
  apply relay _ copyReady (fun x => .copyC x cfg w wc) (fun x => afterC x cfg w wc)
    _ _ _ n a z [] E Q
  all_goals intro s K; rcases s with ⟨m,_,_,_,_⟩; cases m <;> first | rfl | cases K

private def orderReady (s : Compare) : Bool :=
  match s.mode with | .done _ => true | _ => false
private def finishOrder (s : Compare) (cfg : Context) (old : Masters) : State :=
  match s.mode with | .done tag => afterOrder s cfg old tag | _ => .order s cfg old

private theorem liftOrder (a z : Compare) (cfg : Context) (old : Masters)
    (n : Nat) (E : execute compareTick n a=(z,[])) (Q : orderReady z=true) :
    ChargedSegment tick (.order a cfg old) (finishOrder z cfg old) [] (n+1) := by
  apply relay compareTick orderReady (fun x => .order x cfg old) (fun x => finishOrder x cfg old)
    _ _ _ n a z [] E Q
  all_goals intro s K; rcases s with ⟨m,_,_⟩; cases m <;> first | rfl | cases K

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done _ => true | _ => false
private def finishShape (s : Scan) (cfg : Context) (old : Masters) (x : PackedHead) : State :=
  match s.mode with
  | .done .positive => .run (monicInlet cfg x s.lane) old
  | .done _ => .outside s cfg old x
  | _ => .shape s cfg old x

private theorem liftShape (a z : Scan) (cfg : Context) (old : Masters) (x : PackedHead)
    (n : Nat) (E : execute shapeTick n a=(z,[])) (Q : shapeReady z=true) :
    ChargedSegment tick (.shape a cfg old x) (finishShape z cfg old x) [] (n+1) := by
  apply relay shapeTick shapeReady (fun s => .shape s cfg old x) (fun s => finishShape s cfg old x)
    _ _ _ n a z [] E Q
  all_goals intro s K; rcases s with ⟨m,_,_⟩; cases m <;> first | rfl | (rename_i t; cases t <;> rfl) | cases K

private def readyMonic (s : PublicEuclidMonic.State) : Bool :=
  match s with | .ready _ => true | _ => false
private def finishMonic (s : PublicEuclidMonic.State) (old : Masters) : State :=
  match s with | .ready r => .ready ⟨old,r⟩ | _ => .run s old

theorem through_monic (s : PublicEuclidMonic.State) (old : Masters)
    (r : PublicEuclidMonic.Returned) (ev : List Bool) (n : Nat)
    (H : ChargedSegment PublicEuclidMonic.tick s (.ready r) ev n) :
    ChargedSegment tick (.run s old) (.ready ⟨old,r⟩) ev (n+1) := by
  obtain ⟨t,tb,E⟩ := H
  have K := relay PublicEuclidMonic.tick readyMonic (fun s => .run s old)
    (fun s => finishMonic s old) (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    t s (.ready r) ev E rfl
  obtain ⟨k,kb,R⟩ := K
  exact ⟨k,by omega,R⟩

/-- Finish the actual inner Euclid receipt when its gcd is a unit.
The scalar unit is written to the real unit lane, and both master
polynomials remain untouched for the layer emitter and residual path. -/
theorem unit_return_bounded_with_spare {p : ℕ} [Fact p.Prime] {s : PublicEuclidChain.State}
    {span : Nat} {R G : (ZMod p)[X]} (O : Ports) (ws cs : List (ZMod p))
    (E : PublicEuclidChain.Receipt span s O.word O.fixed O.original O.normalized R G)
    (unit : normalize (EuclideanDomain.gcd R G)=1) :
    ∃ (l : ConductorLiveAccumulation.Layout) (i : Nat) (g : PackedHead)
      (b : WordHead) (a : ZMod p),
      ChargedSegment tick (.run (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩)
        (.ready ⟨⟨bank (ws++[1]),bank (cs++[1])⟩,
          ⟨bankRow (p := p) O l i,g,bank [a],b,⟨bank ([1] : List (ZMod p)),⟨[],[]⟩,⟨[],[]⟩⟩⟩⟩)
        [] (E.budget+1+PublicEuclidMonic.unitCost p+1) ∧ PublicEuclidChain.UnitRetiredFits p span g b := by
  have Run : ChargedSegment PublicEuclidChain.tick s (.done E.stop) [] E.budget :=
    ⟨E.budget,Nat.le_refl _,E.at_budget⟩
  have H := E.physical
  have Y := E.gcd
  have spare := E.unitSpare
  have cap := E.unitCap
  generalize sameStop : E.stop = stop at Run H spare cap
  generalize sameValue : E.value = V at H Y
  cases H with
  | divisor l old gs b pos nb =>
    have V : normalize (ofDense (gs++[b]))=1 := by rw [Y,unit]
    have K := PublicEuclidMonic.normalized_dense gs b nb
    have W : ofDense (gs.map (· * b⁻¹)++[1])=(1 : (ZMod p)[X]) := by
      simpa only [List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ nb,V] using K
    have N : (ofDense (gs.map (· * b⁻¹)++[1])).natDegree = gs.length := by
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept _ 1 one_ne_zero)]
      simp
    rw [W,Polynomial.natDegree_one] at N
    exact (pos (List.length_eq_zero_iff.mp N.symm)).elim
  | unit l old g b a ha =>
    have T := PublicEuclidMonic.throughChain Run
    have U := PublicEuclidMonic.unit_actual (bankRow (p := p) O l old) ⟨[],g⟩ b a
    have Q := through_monic (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩ _ []
      (E.budget+1+PublicEuclidMonic.unitCost p) (by simpa only [List.nil_append] using T.join U)
    exact ⟨l,old,⟨[],g⟩,b,a,Q,⟨spare,cap⟩⟩

/-- The original unit return, forgetting the extents of the retired lanes. -/
theorem unit_return_bounded {p : ℕ} [Fact p.Prime] {s : PublicEuclidChain.State}
    {span : Nat} {R G : (ZMod p)[X]} (O : Ports) (ws cs : List (ZMod p))
    (E : PublicEuclidChain.Receipt span s O.word O.fixed O.original O.normalized R G)
    (unit : normalize (EuclideanDomain.gcd R G)=1) :
    ∃ (l : ConductorLiveAccumulation.Layout) (i : Nat) (g : PackedHead)
      (b : WordHead) (a : ZMod p),
      ChargedSegment tick (.run (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩)
        (.ready ⟨⟨bank (ws++[1]),bank (cs++[1])⟩,
          ⟨bankRow (p := p) O l i,g,bank [a],b,⟨bank ([1] : List (ZMod p)),⟨[],[]⟩,⟨[],[]⟩⟩⟩⟩)
        [] (E.budget+1+PublicEuclidMonic.unitCost p+1) := by
  obtain ⟨l,i,g,b,a,H,_⟩ := unit_return_bounded_with_spare O ws cs E unit
  exact ⟨l,i,g,b,a,H⟩

private def readyRaw (s : PublicQuotientLoop.State) : Bool :=
  match s with | .emit (.ready ..) => true | _ => false

/-- On the original raw replay the extra lane is unopened and is
carried unchanged. The only extra transition is the actual admission
at the original ready return. -/
theorem through_raw {s : PublicQuotientLoop.State} (out : Saved) (q added : PackedHead)
    (ev : List Bool) (n : Nat) (E : execute PublicQuotientLoop.tick n s=(.emit (.ready out q),ev))
    (pre : preflight out q added=true) :
    ChargedSegment tick (.prior s added) (start out q added) ev (n+1) := by
  let f : PublicQuotientLoop.State → State := fun x => (tick (.prior x added)).1
  have H := relay PublicQuotientLoop.tick readyRaw (fun s => .prior s added) f
    (by intro s h; cases s <;> first | rfl | rename_i z; cases z <;> first | rfl | cases h)
    (by
      intro s h
      cases s <;> try (solve | cases h)
      rename_i z
      cases z <;> try (solve | cases h)
      simp only [f,tick]
      split <;> rfl)
    (by intro s h; cases s <;> first | cases h | rename_i z; cases z <;> first | rfl | cases h)
    n s (.emit (.ready out q)) ev E rfl
  simpa only [f,tick,pre,ite_true] using H

private theorem copy_image (xs : List PackedCell) (first : Bool) :
    PublicEuclidMonic.Copy.image PublicSquarefreeDivision.copyCell first xs=xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons a xs ih => simp [PublicEuclidMonic.Copy.image,PublicSquarefreeDivision.copyCell,ih]

def copiedBudget (x y : Nat) : Nat :=
  (PublicEuclidMonic.Copy.cost x+1)+(PublicEuclidMonic.Copy.cost y+1)

theorem copy_masters (x y : List PackedCell) (cfg : Context) :
    let X : PackedHead := ⟨[],x⟩
    let Y : PackedHead := ⟨[],y⟩
    ChargedSegment tick (.copyW (copy X ⟨[],[]⟩) cfg Y ⟨[],[]⟩)
      (.order ⟨.forward,X,Y⟩ cfg ⟨X,Y⟩) [] (copiedBudget x.length y.length) := by
  dsimp only
  have E := PublicEuclidMonic.Copy.exact PublicSquarefreeDivision.copyCell x []
  have F := PublicEuclidMonic.Copy.exact PublicSquarefreeDivision.copyCell y []
  rw [copy_image] at E F
  have A := liftW _ _ cfg ⟨[],y⟩ ⟨[],[]⟩ _ E rfl
  have B := liftC _ _ cfg ⟨[],x⟩ ⟨[],x⟩ _ F rfl
  exact A.join B

section Field
variable {p : Nat} [Fact p.Prime]

def width' (p : Nat) := PublicEuclidChain.mountedWidth p

private theorem packed_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (width' p) a.val)++paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

private theorem positive_shape (a : ZMod p) (xs : List (ZMod p)) :
    execute shapeTick (shapeCost (width' p)) ⟨.first false,bank ((a::xs)++[1])⟩ =
      (⟨.done .positive,bank ((a::xs)++[1])⟩,[]) := by
  have N : ∀ b : ZMod p,canonicalBits (width' p) b.val≠[] := by
    intro b E
    have L := canonicalBits_length (width' p) b.val
    rw [E,List.length_nil] at L
    change 0=rawWidth p+1 at L
    omega
  have T : PublicEuclidRotation.tailShape (paddedCoefficients (xs++[1]))=.positive := by
    cases xs with
    | nil =>
      change PublicEuclidRotation.tailShape (paddedCoefficients [1])=_
      rw [packed_cons]
      cases K : canonicalBits (width' p) ((1 : ZMod p).val) with
      | nil => exact (N 1 K).elim
      | cons b bs => rfl
    | cons h t =>
      change PublicEuclidRotation.tailShape (paddedCoefficients (h::(t++[1])))=_
      rw [packed_cons]
      cases K : canonicalBits (width' p) h.val with
      | nil => exact (N h K).elim
      | cons b bs => rfl
  have H := PublicEuclidRotation.shape_exact _ (paddedCoefficients (xs++[1])) (N a)
  rw [canonicalBits_length,← packed_cons,T] at H
  exact H

private theorem keptDegree (xs : List (ZMod p)) :
    (ofDense (xs++[1])).natDegree=xs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs 1 one_ne_zero)]
  simp

private theorem length_compare (w c : List (ZMod p)) :
    (paddedCoefficients (w++[1])).length < (paddedCoefficients (c++[1])).length ↔
      (ofDense (w++[1])).natDegree < (ofDense (c++[1])).natDegree := by
  simp only [PublicRemainderFinite.paddedSpan,keptDegree,List.length_append,List.length_singleton]
  let k := PublicRemainderCycle.mountedWidth p
  change (w.length+1)*(k+1)<(c.length+1)*(k+1) ↔ w.length<c.length
  rw [Nat.mul_lt_mul_right (Nat.succ_pos k)]
  omega

theorem normalized_gcd_comm (R G : (ZMod p)[X]) :
    normalize (EuclideanDomain.gcd R G)=normalize (EuclideanDomain.gcd G R) :=
  normalize_eq_normalize
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))

/-- The selected order is the physical order seen on the equal-width
lanes. Degree, row-count division, and the alignment split are used
only in this proof, never as input to the controller. -/
private theorem old_euclid (C : Ports) (l : ConductorLiveAccumulation.Layout) (i : Nat)
    (orig : Masters) (large small : List (ZMod p)) (pos : small≠[])
    (degree : small.length≤large.length) (auth : PublicEuclidMonic.Spent p C.fixed) :
    let cfg : Context := ⟨bankRow (p := p) C l i,oneWord p,blank⟩
    ∃ (r : Result) (ev : List Bool) (cost : Nat),
      ChargedSegment tick (.run (monicInlet cfg (bank (large++[1])) (bank (small++[1]))) orig)
        (.ready r) ev cost ∧ r.restored=orig ∧
      PublicEuclidMonic.Outcome C.word C.fixed C.original C.normalized
        (normalize (EuclideanDomain.gcd (ofDense (large++[1])) (ofDense (small++[1])))) r.answer := by
  dsimp only
  have ge : ¬ (ofDense (large++[1])).natDegree<(ofDense (small++[1])).natDegree := by
    rw [keptDegree,keptDegree]
    omega
  obtain ⟨low,hi,H,L⟩ := PublicRemainderCycle.nextSplit large small 1 1 one_ne_zero one_ne_zero ge
  let f : PublicRemainderFinite.Front p := ⟨l,i,low,hi,1⟩
  have rows : f.rows=large++[1] := by simp only [f,PublicRemainderFinite.Front.rows,H,List.append_assoc]
  have auth' := auth
  obtain ⟨e,he,_,_⟩ := auth'
  obtain ⟨E⟩ := PublicEuclidChain.from_admitted .guarded C.word C.fixed C.original C.normalized
    e.reverse he small 1 pos one_ne_zero f L one_ne_zero
  have D := PublicEuclidMonic.after_chain E auth
  rw [rows] at D
  obtain ⟨r,ev,cost,A,B⟩ := D
  have S : PublicEuclidChain.State.remainder (PublicEuclidChain.seed .guarded f C.word C.fixed C.original C.normalized
      (bank (small++[1])) 1) =
      .remainder (.upstream (.ready .again (bankRow (p := p) C l i) (bank (small++[1]))
        (bank (large++[1])) (oneWord p) blank)) := by
    change PublicEuclidChain.State.remainder (.upstream
      (.ready .again (bankRow (p := p) C l i) (bank (small++[1])) (bank f.rows) (oneWord p) blank))=_
    rw [rows]
  change ChargedSegment PublicEuclidMonic.tick (.prior (.remainder
    (PublicEuclidChain.seed .guarded f C.word C.fixed C.original C.normalized (bank (small++[1])) 1)))
    (.ready r) ev cost at A
  rw [S] at A
  exact ⟨⟨orig,r⟩,ev,cost+1,through_monic _ orig r ev cost A,rfl,B⟩

private theorem shape_launch (C : Ports) (l : ConductorLiveAccumulation.Layout) (i : Nat)
    (old : Masters) (x : PackedHead) (gs : List (ZMod p)) (pos : gs≠[]) :
    let cfg : Context := ⟨bankRow (p := p) C l i,oneWord p,blank⟩
    let g := bank (gs++[1])
    ChargedSegment tick (.shape ⟨.first false,g⟩ cfg old x)
      (.run (monicInlet cfg x g) old) [] (shapeCost (width' p)+1) := by
  dsimp only
  cases gs with
  | nil => contradiction
  | cons a xs =>
    exact liftShape _ _ _ _ _ _ (positive_shape a xs) rfl


/-- The guarded original result is copied, physically ordered and
passed into the same bounded Euclidean descent and monic writer.
This theorem does not require either original word to divide the other. -/
theorem from_mounted (C : Ports) (w c : List (ZMod p)) (z : Terminal p)
    (wp : w≠[]) (cp : c≠[]) (auth : PublicEuclidMonic.Spent p C.fixed) :
    let q := bank (w++[1])
    let out := saved C c z
    let W := ofDense (w++[1])
    let G := ofDense (c++[1])
    ∃ (r : Result) (ev : List Bool) (n : Nat),
      ChargedSegment tick (start out q ⟨[],[]⟩) (.ready r) ev n ∧
      r.restored=⟨q,out.g⟩ ∧
      PublicEuclidMonic.Outcome C.word C.fixed C.original C.normalized
        (normalize (EuclideanDomain.gcd W G)) r.answer := by
  dsimp only
  let cfg : Context := ⟨bankRow (p := p) C z.layout z.pos,oneWord p,blank⟩
  let x := paddedCoefficients (w++[1])
  let y := paddedCoefficients (c++[1])
  let old : Masters := ⟨⟨[],x⟩,⟨[],y⟩⟩
  have P := copy_masters x y cfg
  let order := if x.length<y.length then Tag.smaller else .again
  have O := liftOrder _ ⟨.done order,⟨[],x⟩,⟨[],y⟩⟩ cfg old _
    (PublicRemainderDecision.compare_exact x y) rfl
  by_cases H : w.length<c.length
  · have L : x.length<y.length := (length_compare w c).mpr (by rw [keptDegree,keptDegree]; exact H)
    simp only [order,L,ite_true,finishOrder,afterOrder] at O
    have B := shape_launch C z.layout z.pos old (bank (c++[1])) w wp
    obtain ⟨r,ev,n,D,keep,Y⟩ := old_euclid C z.layout z.pos old c w wp (by omega) auth
    rw [normalized_gcd_comm] at Y
    exact ⟨r,ev,_,by simpa only [start,saved,cfg,bank,x,y,List.nil_append] using P.join (O.join (B.join D)),keep,Y⟩
  · have L : ¬ x.length<y.length := by
      intro L
      have K := (length_compare w c).mp L
      rw [keptDegree,keptDegree] at K
      exact H K
    simp only [order,L,ite_false,finishOrder,afterOrder] at O
    have B := shape_launch C z.layout z.pos old (bank (w++[1])) c cp
    obtain ⟨r,ev,n,D,keep,Y⟩ := old_euclid C z.layout z.pos old w c cp (by omega) auth
    exact ⟨r,ev,_,by simpa only [start,saved,cfg,bank,x,y,List.nil_append] using P.join (O.join (B.join D)),keep,Y⟩

theorem leading_one_words (xs : List (ZMod p)) (hm : (ofDense xs).Monic)
    (hd : (ofDense xs).natDegree=xs.length-1) : ∃ pre, xs=pre++[1] := by
  induction xs using List.reverseRecOn with
  | nil =>
    have H := hm
    change (([] : List (ZMod p))[(ofDense ([] : List (ZMod p))).natDegree]?.getD 0)=1 at H
    simp at H
  | append_singleton pre a _ =>
    have H := hm
    change (pre++[a])[(ofDense (pre++[a])).natDegree]?.getD 0=1 at H
    rw [hd] at H
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at H
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at H
    have E : a=1 := H
    exact ⟨pre,by rw [E]⟩

def Outcome (p : Nat) [Fact p.Prime] (out : Saved) (q : PackedHead)
    (Y : (ZMod p)[X]) (r : Result) : Prop :=
  r.restored=⟨q,out.g⟩ ∧
  PublicEuclidMonic.Outcome out.row.master out.row.fixed out.row.input out.row.output Y r.answer

/-- At the new cut, the original same initializer lanes remain parked;
the third returned lane reads the canonical y used by the old first
filtration. Neither exact division by y is claimed to have run. -/
theorem read_answer {out : Saved} {q : PackedHead} {Y : (ZMod p)[X]} {r : Result}
    (H : Outcome p out q Y r) :
    r.restored.w=q ∧ r.restored.c=out.g ∧ r.answer.row.output=out.row.output ∧
    ∃ ys : List (ZMod p), CanonicalDense ys ∧ ofDense ys=Y ∧
      readPadded r.answer.workspace.target.rest=some (ys.length-1,Y) := by
  obtain ⟨l,L,E,T,_,_,_,O⟩ := H.2
  refine ⟨congrArg Masters.w H.1,congrArg Masters.c H.1,O,l,L,E,?_⟩
  rw [T,readPadded_padded _ L,E]

theorem from_decoded_trace {F : (ZMod p)[X]} {hf : F.Monic}
    {s : PublicQuotientLoop.State} (C : Ports) (gs : List (ZMod p)) (z : Terminal p)
    (q : PackedHead) (d : Decoded F hf (saved C gs z) q)
    (hgs : gs≠[]) (wp : 0<d.w.natDegree) (auth : PublicEuclidMonic.Spent p C.fixed)
    (n : Nat) (ev : List Bool)
    (E : execute PublicQuotientLoop.tick n s=(.emit (.ready (saved C gs z) q),ev)) :
    ∃ (r : Result) (post : List Bool) (cap : Nat),
      ChargedSegment tick (.prior s ⟨[],[]⟩) (.ready r) (ev++post) cap ∧
      Outcome p (saved C gs z) q (normalize (EuclideanDomain.gcd d.w d.c)) r := by
  obtain ⟨ws,W⟩ := leading_one_words d.wRows d.w_monic (readPadded_degree d.read_w)
  have qEq : q=bank (ws++[1]) := d.quotient.trans (congrArg bank W)
  have wEq : d.w=ofDense (ws++[1]) := congrArg ofDense W
  have wsne : ws≠[] := by
    rw [wEq,keptDegree] at wp
    exact List.length_pos_iff.mp wp
  have cEq : ofDense (gs++[1])=d.c := by
    have H := readPadded_padded (gs++[1]) (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)
    have V := d.read_c
    change readPadded (paddedCoefficients (gs++[1]))=_ at V
    rw [H] at V
    exact congrArg Prod.snd (Option.some.inj V)
  have guards : preflight (saved C gs z) q ⟨[],[]⟩=true := qEq.symm ▸ rfl
  have I := through_raw (saved C gs z) q ⟨[],[]⟩ ev n E guards
  obtain ⟨r,post,cap,A,L,B⟩ := from_mounted C ws gs z wsne hgs auth
  rw [← qEq] at A L
  rw [← wEq,cEq] at B
  exact ⟨r,post,(n+1)+cap,I.join A,L,B⟩

open PublicQuotientRaw (normPrefix raw rawPorts normalized wantGcd)

private theorem initialized_positive (F : (ZMod p)[X]) (hf : F.Monic)
    (deriv : 0<F.derivative.natDegree) : 0<(squarefreeInitialize p F hf).w.natDegree := by
  let d := squarefreeInitialize p F hf
  change 0<d.w.natDegree
  by_contra! h
  have w1 := Polynomial.eq_one_of_monic_natDegree_zero d.w_monic (by omega : d.w.natDegree=0)
  have cF : d.c=F := by simpa only [w1,one_mul] using d.reconstruct
  have H : d.c ∣ F.derivative := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  rw [cF] at H
  have ne : F.derivative≠0 := by intro V; simp [V] at deriv
  have D := hf.natDegree_le_of_dvd ne H
  have nz : F.natDegree≠0 := by
    intro h
    exact ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h,Polynomial.derivative_C])
  exact (not_lt.mpr D) (Polynomial.natDegree_derivative_lt nz)

/-- Reassemble the existing raw chain, retaining the actual earlier
exponent witness that the more general raw result intentionally
hides. Only the original execution appears in the receipt. -/
private theorem raw_authenticated (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let F := ofDense (normPrefix pre a++[1])
    ∃ (O : Ports) (gs : List (ZMod p)) (z : Terminal p) (q : PackedHead)
      (ev : List Bool) (n : Nat),
      execute PublicQuotientLoop.tick n (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready (saved O gs z) q),ev) ∧ PublicEuclidMonic.Spent p O.fixed ∧
      gs≠[] ∧ F=normalized pre a ∧
      Nonempty (Decoded F (PublicSquarefreeDivision.monic_dense (normPrefix pre a)) (saved O gs z) q) := by
  dsimp only
  let fs := normPrefix pre a
  let F := ofDense (fs++[1])
  let FM : F.Monic := PublicSquarefreeDivision.monic_dense fs
  obtain ⟨e,m,ev,power,eLen,trace⟩ := PublicQuotientRaw.raw_divisor_stop pre a ha hn deriv nonunit
  obtain ⟨l,i,oldGs,b,t,hgs,hb,gcd,stop⟩ := trace
  let O := rawPorts pre a e m
  let u := PublicQuotientRaw.divisorStop O l i oldGs b
  let v := PublicEuclidMonic.admit u
  let gs := oldGs.map (· * b⁻¹)
  have gsne : gs≠[] := by simpa [gs] using hgs
  have spent : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have auth : PublicEuclidMonic.Spent p O.fixed := ⟨e,spent,eLen,power⟩
  have hout : O.normalized=bank (fs++[1]) := congrArg bank (PublicQuotientRaw.normalized_rows pre a ha)
  have eqF : F=normalized pre a := by
    change ofDense (fs++[1])=_
    rw [← PublicQuotientRaw.normalized_rows pre a ha]
    exact PublicHigherDerivativeGuard.normalized_poly pre a
  have Gcd : normalize (ofDense (oldGs++[b]))=normalize (EuclideanDomain.gcd F F.derivative) := by
    rw [eqF]
    exact gcd
  have H : ChargedSegment PublicEuclidMonic.tick (PublicEuclidMonic.fromRaw p (raw pre a))
      v ev (t+1) := PublicEuclidMonic.throughChain ⟨t,Nat.le_refl _,stop⟩
  obtain ⟨j,_,J⟩ := H
  have Q : execute PublicQuotientLoop.tick j (PublicQuotientLoop.fromRaw p (raw pre a))=
      (PublicQuotientFresh.fresh (.prior v),ev) := PublicQuotientRaw.lift_active_monic J rfl
  have g : ofDense (gs++[1])=normalize (ofDense (oldGs++[b])) := by
    simpa only [gs,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
      PublicEuclidMonic.normalized_dense oldGs b hb
  have same := PublicSquarefreeDivision.initializer_inputs F (ofDense (gs++[1])) FM (g.trans Gcd)
  have dvd : ofDense (gs++[1]) ∣ F :=
    (modByMonic_eq_zero_iff_dvd (PublicSquarefreeDivision.monic_dense _)).mp same.2.2.1
  obtain ⟨after,z,cs,k,_,A,can,_,W,_,_⟩ :=
    PublicQuotientFresh.from_euclid_divisor_bounded O l i fs oldGs b hgs hb e spent power hout dvd
  have A' : execute PublicQuotientLoop.tick k (PublicQuotientFresh.fresh (.prior v))=
      (.emit (.ready (saved O gs z) (bank cs)),after) := A
  have elapsed : execute PublicQuotientLoop.tick (j+k) (PublicQuotientLoop.fromRaw p (raw pre a))=
      (.emit (.ready (saved O gs z) (bank cs)),ev++after) := by simp only [execute_add,Q,A']
  have cCan := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  exact ⟨O,gs,z,bank cs,ev++after,j+k,elapsed,auth,gsne,eqF,⟨⟨cs,gs++[1],rfl,rfl,
    readPadded_padded cs can,readPadded_padded _ cCan,W.trans same.2.1.symm,g.trans Gcd⟩⟩⟩

/-- Actual raw nonunit branch with a positive-degree derivative:
the positive-degree y inputs and the reusable spent exponent both
come from the original execution, not from caller-mounted answers. -/
theorem from_raw (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let F := ofDense (normPrefix pre a++[1])
    ∃ (out : Saved) (q : PackedHead) (ev : List Bool) (n : Nat)
      (d : Decoded F (PublicSquarefreeDivision.monic_dense (normPrefix pre a)) out q)
      (r : Result) (post : List Bool) (cap : Nat),
      execute PublicQuotientLoop.tick n (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready out q),ev) ∧
      ChargedSegment tick (fromRaw p (raw pre a)) (.ready r) (ev++post) cap ∧
      Outcome p out q (normalize (EuclideanDomain.gcd d.w d.c)) r := by
  dsimp only
  obtain ⟨O,gs,z,q,ev,n,E,auth,hgs,eqF,⟨d⟩⟩ := raw_authenticated pre a ha hn deriv nonunit
  have wp : 0<d.w.natDegree := by
    change 0<(ofDense d.wRows).natDegree
    rw [d.w_eq]
    exact initialized_positive _ _ (by rw [eqF]; exact deriv)
  obtain ⟨r,post,cap,run,H⟩ := from_decoded_trace O gs z q d hgs wp auth n ev E
  exact ⟨saved O gs z,q,ev,n,d,r,post,cap,E,run,H⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeGcd

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeGcd

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicQuotientInner (Decoded)
open PublicRemainderSecond (blank)
open ConductorLiveAccumulation (Layout)
open PublicQuotientRaw (normPrefix raw normalized wantGcd)

set_option maxHeartbeats 1500000

section Field
variable {p : Nat} [Fact p.Prime]

/-- At the pre-existing actual inner Euclid launch, retain the exact
receipt, before monic emission projects away its auxiliary ownership. -/
structure InnerAdmission (p : Nat) [Fact p.Prime] (s : State) (W G : (ZMod p)[X]) where
  ports : Ports
  ws : List (ZMod p)
  cs : List (ZMod p)
  w_eq : ofDense (ws++[1])=W
  c_eq : ofDense (cs++[1])=G
  chain : PublicEuclidChain.State
  left : (ZMod p)[X]
  right : (ZMod p)[X]
  d : Nat
  receipt : PublicEuclidChain.Receipt d chain ports.word ports.fixed ports.original ports.normalized left right
  gcd_eq : normalize (EuclideanDomain.gcd left right)=normalize (EuclideanDomain.gcd W G)
  auth : PublicEuclidMonic.Spent p ports.fixed
  events : List Bool
  cost : Nat
  launch : ChargedSegment tick s (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩) events cost
  spanBound : receipt.budget ≤ PublicEuclidChain.spanBudget p (max (ws.length+1) (cs.length+1))
  divisorDegree_le_c : d≤cs.length

theorem InnerAdmission.divisorDegree_le_cDegree {p : Nat} [Fact p.Prime] {s : State}
    {W G : (ZMod p)[X]} (a : InnerAdmission p s W G) : a.d≤G.natDegree := by
  exact a.divisorDegree_le_c.trans ((keptDegree a.cs).symm.trans (congrArg natDegree a.c_eq)).le

private theorem typed_chain (C : Ports) (l : Layout) (i : Nat)
    (large small : List (ZMod p)) (pos : small≠[]) (deg : small.length≤large.length)
    (auth : PublicEuclidMonic.Spent p C.fixed) :
    let cfg : Context := ⟨bankRow (p := p) C l i,oneWord p,blank⟩
    ∃ (s : PublicEuclidChain.State) (span : Nat),
      monicInlet cfg (bank (large++[1])) (bank (small++[1]))=.prior s ∧
      ∃ E : PublicEuclidChain.Receipt span s C.word C.fixed C.original C.normalized
        (ofDense (large++[1])) (ofDense (small++[1])),
        E.budget ≤ PublicEuclidChain.spanBudget p (large.length+1) ∧ span=small.length := by
  dsimp only
  have ge : ¬ (ofDense (large++[1])).natDegree<(ofDense (small++[1])).natDegree := by
    rw [keptDegree,keptDegree]
    omega
  obtain ⟨low,hi,H,L⟩ := PublicRemainderCycle.nextSplit large small 1 1 one_ne_zero one_ne_zero ge
  let f : PublicRemainderFinite.Front p := ⟨l,i,low,hi,1⟩
  have rows : f.rows=large++[1] := by simp only [f,PublicRemainderFinite.Front.rows,H,List.append_assoc]
  obtain ⟨e,he,_,_⟩ := auth
  have hw : f.rows.length ≤ large.length+1 := by rw [rows]; simp
  have E := PublicEuclidChain.from_admitted_bounded .guarded C.word C.fixed C.original C.normalized
    e.reverse he small 1 pos one_ne_zero f L one_ne_zero (large.length+1) hw
  rw [rows] at E
  obtain ⟨receipt,cap,span⟩ := E
  let s := PublicEuclidChain.State.remainder (PublicEuclidChain.seed .guarded f C.word C.fixed
    C.original C.normalized (bank (small++[1])) 1)
  refine ⟨s,_,?_,receipt,cap.trans span,keptDegree small⟩
  change PublicEuclidMonic.State.prior (.remainder (.upstream (.ready .again (bankRow (p := p) C l i)
    (bank (small++[1])) (bank (large++[1])) (oneWord p) blank)))=
    .prior (.remainder (.upstream (.ready .again (bankRow (p := p) C l i)
      (bank (small++[1])) (bank f.rows) (oneWord p) blank)))
  rw [rows]

def mountedAdmissionCost (p x y : ℕ) : ℕ :=
  copiedBudget x y+((PublicRemainderDecision.compareCost x y+1)+(PublicEuclidRotation.shapeCost (width' p)+1))

theorem mounted_admission_exact (C : Ports) (w c : List (ZMod p)) (z : Terminal p)
    (wp : w≠[]) (cp : c≠[]) (auth : PublicEuclidMonic.Spent p C.fixed) :
    ∃ a : InnerAdmission p (start (saved C c z) (bank (w++[1])) ⟨[],[]⟩)
        (ofDense (w++[1])) (ofDense (c++[1])),
      a.ports=C ∧ a.ws=w ∧ a.cs=c ∧
      a.cost=mountedAdmissionCost p (paddedCoefficients (w++[1])).length
        (paddedCoefficients (c++[1])).length := by
  let cfg : Context := ⟨bankRow (p := p) C z.layout z.pos,oneWord p,blank⟩
  let x := paddedCoefficients (w++[1])
  let y := paddedCoefficients (c++[1])
  let old : Masters := ⟨⟨[],x⟩,⟨[],y⟩⟩
  have P := copy_masters x y cfg
  let order := if x.length<y.length then PublicRemainderDecision.Tag.smaller else .again
  have O := liftOrder _ ⟨.done order,⟨[],x⟩,⟨[],y⟩⟩ cfg old _
    (PublicRemainderDecision.compare_exact x y) rfl
  by_cases H : w.length<c.length
  · have L : x.length<y.length := (length_compare w c).mpr (by rw [keptDegree,keptDegree]; exact H)
    simp only [order,L,ite_true,finishOrder,afterOrder] at O
    have B := shape_launch C z.layout z.pos old (bank (c++[1])) w wp
    obtain ⟨s,d,entry,E,cap,dEq⟩ := typed_chain C z.layout z.pos c w wp (by omega) auth
    dsimp only at B
    rw [entry] at B
    refine ⟨⟨C,w,c,rfl,rfl,s,_,_,d,E,normalized_gcd_comm _ _,auth,[],copiedBudget x.length y.length+
      ((PublicRemainderDecision.compareCost x.length y.length+1)+(PublicEuclidRotation.shapeCost (width' p)+1)),?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · simpa only [start,saved,cfg,bank,x,y,List.nil_append] using P.join (O.join B)
    · rw [max_eq_right (by omega : w.length+1≤c.length+1)]
      exact cap
    · exact dEq.trans_le H.le
  · have L : ¬ x.length<y.length := by
      intro L
      have K := (length_compare w c).mp L
      rw [keptDegree,keptDegree] at K
      exact H K
    simp only [order,L,ite_false,finishOrder,afterOrder] at O
    have B := shape_launch C z.layout z.pos old (bank (w++[1])) c cp
    obtain ⟨s,d,entry,E,cap,dEq⟩ := typed_chain C z.layout z.pos w c cp (by omega) auth
    dsimp only at B
    rw [entry] at B
    refine ⟨⟨C,w,c,rfl,rfl,s,_,_,d,E,rfl,auth,[],copiedBudget x.length y.length+
      ((PublicRemainderDecision.compareCost x.length y.length+1)+(PublicEuclidRotation.shapeCost (width' p)+1)),?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · simpa only [start,saved,cfg,bank,x,y,List.nil_append] using P.join (O.join B)
    · rw [max_eq_left (by omega : c.length+1≤w.length+1)]
      exact cap
    · exact dEq.le

private theorem from_mounted_admission (C : Ports) (w c : List (ZMod p)) (z : Terminal p)
    (wp : w≠[]) (cp : c≠[]) (auth : PublicEuclidMonic.Spent p C.fixed) :
    Nonempty (InnerAdmission p (start (saved C c z) (bank (w++[1])) ⟨[],[]⟩)
      (ofDense (w++[1])) (ofDense (c++[1]))) := by
  obtain ⟨a,_,_,_,_⟩ := mounted_admission_exact C w c z wp cp auth
  exact ⟨a⟩

/-- Same raw computation and same first launch as from_raw, with the
original typed arithmetic receipt still available to the following
phase. No extra copy, comparison, or gcd computation is added. -/
theorem from_raw_admission (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let F := ofDense (normPrefix pre a++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense (normPrefix pre a))
    Nonempty (InnerAdmission p (fromRaw p (raw pre a)) init.w init.c) := by
  dsimp only
  obtain ⟨O,gs,z,q,ev,n,E,auth,hgs,eqF,⟨d⟩⟩ := raw_authenticated pre a ha hn deriv nonunit
  obtain ⟨ws,W⟩ := leading_one_words d.wRows d.w_monic (readPadded_degree d.read_w)
  have qEq : q=bank (ws++[1]) := d.quotient.trans (congrArg bank W)
  have wEq : ofDense (ws++[1])=(squarefreeInitialize p _ _).w := (congrArg ofDense W).symm.trans d.w_eq
  have wp := initialized_positive (ofDense (normPrefix pre a++[1]))
    (PublicSquarefreeDivision.monic_dense (normPrefix pre a)) (by rw [eqF]; exact deriv)
  rw [← wEq,keptDegree] at wp
  have cEq : ofDense (gs++[1])=ofDense d.cRows := by
    have H := readPadded_padded (gs++[1]) (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)
    have V := d.read_c
    change readPadded (paddedCoefficients (gs++[1]))=_ at V
    rw [H] at V
    exact congrArg Prod.snd (Option.some.inj V)
  have G := through_raw (saved O gs z) q ⟨[],[]⟩ ev n E (qEq.symm ▸ rfl)
  rw [qEq] at G
  obtain ⟨A⟩ := from_mounted_admission O ws gs z (List.length_pos_iff.mp wp) hgs auth
  refine ⟨⟨A.ports,A.ws,A.cs,A.w_eq.trans wEq,A.c_eq.trans (cEq.trans d.c_eq),A.chain,A.left,A.right,
    A.d,A.receipt,?_,A.auth,ev++A.events,_,G.join A.launch,A.spanBound,A.divisorDegree_le_c⟩⟩
  rw [A.gcd_eq,wEq,cEq,d.c_eq]

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeGcd
