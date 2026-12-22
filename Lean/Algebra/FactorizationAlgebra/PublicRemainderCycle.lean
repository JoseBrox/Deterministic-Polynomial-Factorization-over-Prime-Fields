import FactorizationAlgebra.PublicRemainderSettle

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCycle

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicRemainderSecond (Workspace blank secondCoeffs secondCost)
open PublicRemainderSettle (cleanupCost)
open ConductorLiveAccumulation (Layout)

/-- Only tags are introduced by this adapter. Each physical field in
the received state is forwarded once to the same body; no tape is
copied, mounted, erased, or reset by admission. -/
def body (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) :
    PublicRemainderSettle.State :=
  .prior (.prior (.ready .again r g x b) w)

inductive State where
  | upstream (s : PublicRemainderSettle.State)
  | running (s : PublicRemainderSettle.State)
  | done (s : PublicRemainderSettle.State)

def enter : PublicRemainderSettle.State → Option State
  | .ready .again r g x b w => some (.running (body r g x b w))
  | s@(.ready .smaller ..) | s@(.zero ..) | s@(.malformed ..) | s@(.bypass ..) => some (.done s)
  | _ => none

/-- A new continue decision is itself the next inlet on this same
transition clock. A smaller/zero/failure result instead exits. -/
def boundary : PublicRemainderSettle.State → State
  | s@(.ready .again ..) => .upstream s
  | s => .done s

def exit : PublicRemainderSettle.State → Option State
  | s@(.ready ..) | s@(.zero ..) | s@(.malformed ..) | s@(.bypass ..) => some (boundary s)
  | _ => none

def tick : State → State × List Bool
  | .upstream s =>
    match enter s with
    | some z => (z,[])
    | none => let e := PublicRemainderSettle.tick s; (.upstream e.1,e.2)
  | .running s =>
    match exit s with
    | some z => (z,[])
    | none => let e := PublicRemainderSettle.tick s; (.running e.1,e.2)
  | z@(.done _) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .upstream (PublicRemainderSettle.fromRaw p bs)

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

theorem throughUpstream (s z : PublicRemainderSettle.State) (v : State) (out : List Bool) (n : Nat)
    (H : ChargedSegment PublicRemainderSettle.tick s z out n) (D : enter z=some v) :
    ChargedSegment tick (.upstream s) v out (n+1) := by
  apply reaches PublicRemainderSettle.tick tick enter State.upstream id _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [enter,reduceCtorEq] at h
    all_goals rfl

theorem throughRunning (s z : PublicRemainderSettle.State) (v : State) (out : List Bool) (n : Nat)
    (H : ChargedSegment PublicRemainderSettle.tick s z out n) (D : exit z=some v) :
    ChargedSegment tick (.running s) v out (n+1) := by
  apply reaches PublicRemainderSettle.tick tick exit State.running id _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [exit,reduceCtorEq] at h
    all_goals rfl

/-- An already finished strict-smaller result does not execute
another cancellation or open any scratch lane. -/
theorem smaller_bypasses (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) :
    let z := PublicRemainderSettle.State.ready .smaller r g x b w
    execute tick 1 (.upstream z)=(.done z,[]) := rfl

/-- The runtime reentry is a single charged conditional dispatch;
the source receipt is reissued to the same body with all of its
original tape heads, including the actual prepared workspace. -/
theorem reentry (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) :
    execute tick 1 (.upstream (.ready .again r g x b w))=(.running (body r g x b w),[]) := rfl

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicRemainderSecond.mountedWidth p

/-- An eligible canonical nonzero result automatically has the
aligned prefix/suffix shape required by the next physical cycle.
This split is only in the proof; the controller aligns actual heads. -/
theorem nextSplit (pre gs : List (ZMod p)) (a b : ZMod p) (ha : a≠0) (hb : b≠0)
    (eligible : ¬ (ofDense (pre++[a])).natDegree < (ofDense (gs++[b])).natDegree) :
    ∃ low hi : List (ZMod p), pre=low++hi ∧ hi.length=gs.length := by
  have P := ofDense_degree (pre++[a]) (PublicHigherDerivativeTrim.canonical_kept pre a ha)
  have G := ofDense_degree (gs++[b]) (PublicHigherDerivativeTrim.canonical_kept gs b hb)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at P G
  let k := pre.length-gs.length
  refine ⟨pre.take k,pre.drop k,(List.take_append_drop k pre).symm,?_⟩
  rw [P,G] at eligible
  rw [List.length_drop]
  dsimp [k]
  omega

/-- The measured length of the scaled-divisor and coefficient tapes
enters the charged composition, not the finite controller. -/
def cutCost (n lenR lenG countR countG earlier temp coef : Nat) :=
  1+secondCost n lenR lenG countR countG earlier+cleanupCost temp coef+1

/-- A reusable, actual cancellation on the authenticated previous
continue state, not a special third subtraction. The resulting zero
or canonical nonzero decision is in the same R/G bank and both
auxiliary lanes have been physically reclaimed. A nonzero
continue result supplies the aligned shape for the very same theorem
without assuming a next answer or supplying new tape words. -/
theorem mounted_cycle (s : PublicRemainderSettle.State) (l : Layout) (old : Nat)
    (m : WordHead) (f : Fixed) (orig original : PackedHead) (hist : List Bool)
    (low hi gs : List (ZMod p)) (b c : ZMod p) (hgs : gs≠[])
    (LL : hi.length=gs.length) (nb : b≠0) (nc : c≠0) (hf : f.spentExponent=⟨hist,[]⟩)
    (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderSettle.tick s
      (.ready .again ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
        ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],paddedCoefficients (low++(hi++[c]))⟩
        ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank) ev t) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[b]
    let cs := secondCoeffs low (hi++[c]) ds b c
    let temp := paddedCoefficients (ds.map (· * c))
    let coefficient := canonicalBits n c.val
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let bHead : WordHead := ⟨[],canonicalBits n b.val⟩
    let k0 := t+cutCost n (paddedCoefficients hs).length (paddedCoefficients ds).length
      hs.length ds.length (paddedCoefficients (low++hi)).length temp.length coefficient.length
    let R := ofDense hs
    let G := ofDense ds
    let P := ofDense cs
    P=R*C G.leadingCoeff-X^(R.natDegree-G.natDegree)*(G*C R.leadingCoeff) ∧
    P.natDegree<R.natDegree ∧
    normalize (EuclideanDomain.gcd G P)=normalize (EuclideanDomain.gcd R G) ∧
    ∃ (l' : Layout) (last : Nat),
      let r' : Row := ⟨l'.frame n p last [],m,orig,original,f⟩
      (P=0 ∧ ChargedSegment tick (.upstream s) (.done (.zero r' g ⟨[],[]⟩ bHead blank)) ev
        (k0+PublicRemainderDecision.zeroCostTotal p cs.length)) ∨
      (P≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p) (k : Nat),
        let tag := if P.natDegree < G.natDegree then PublicRemainderDecision.Tag.smaller else .again
        let x := paddedCoefficients (pre++[a])
        a≠0 ∧ cs=(pre++[a])++List.replicate k 0 ∧
        ChargedSegment tick (.upstream s) (boundary (.ready tag r' g ⟨[],x⟩ bHead blank)) ev
          (k0+PublicRemainderDecision.finishCost p cs.length (paddedCoefficients pre).length k
            x.length (paddedCoefficients ds).length) ∧
        readPadded x=some (pre.length,P) ∧
        (¬ P.natDegree < G.natDegree → ∃ low' hi' : List (ZMod p), pre=low'++hi' ∧ hi'.length=gs.length)) := by
  let n := mountedWidth p
  let hs := low++(hi++[c])
  let ds := gs++[b]
  let cs := secondCoeffs low (hi++[c]) ds b c
  let temp := paddedCoefficients (ds.map (· * c))
  let coef := canonicalBits n c.val
  let g : PackedHead := ⟨[],paddedCoefficients ds⟩
  let x : PackedHead := ⟨[],paddedCoefficients hs⟩
  let bHead : WordHead := ⟨[],canonicalBits n b.val⟩
  let r : Row := ⟨l.frame n p old [],m,orig,original,f⟩
  let inlet : PublicRemainderDecision.State := .ready .again r g x bHead
  let bound := secondCost n (paddedCoefficients hs).length (paddedCoefficients ds).length
      hs.length ds.length (paddedCoefficients (low++hi)).length
  have byInlet : ChargedSegment PublicRemainderDecision.tick inlet inlet [] 0 := ⟨0,Nat.le_refl _,rfl⟩
  have U := throughUpstream s _ (.running (body r g x bHead blank)) ev t H rfl
  obtain ⟨u,last,M⟩ := PublicRemainderSecond.mounted_second inlet l old m f orig original hist
    low hi gs b c hgs LL hf [] 0 byInlet
  let rr : Row := ⟨u.frame n p last [],m,orig,original,f⟩
  have W : ChargedSegment PublicRemainderSecond.tick (.prior inlet blank)
      (.ready rr g ⟨[],paddedCoefficients cs⟩ bHead ⟨⟨[],[]⟩,⟨[],temp⟩,⟨[],coef⟩⟩) [] bound := by
    rw [show PublicRemainderSecond.mountedWidth p=n from rfl,Nat.zero_add] at M
    exact M
  have q : rr.frame.modulus=⟨[],canonicalBits n p⟩ :=
    PublicNonmonicNormalizedLower.liveModulus u n p last []
  have G : CanonicalDense ds := PublicHigherDerivativeTrim.canonical_kept gs b nb
  have nonempty : cs≠[] := by
    have length : cs.length=hs.length := by
      simp [cs,hs,secondCoeffs,PublicRemainderCancel.crossCoeffs,ds,LL]
    intro Z
    rw [Z,List.length_nil] at length
    simp [hs] at length
  have V := PublicRemainderSettle.classify_actual (.prior inlet blank) rr bHead cs ds nonempty G temp coef [] bound q W
  obtain ⟨eq,drop,gcd⟩ := PublicRemainderSecond.second_semantics low hi gs b c nb nc hgs LL
  refine ⟨eq,drop,gcd,u,last,?_⟩
  rcases V with ⟨hz,Z⟩ | ⟨nz,pre,a,k,ha,rows,Y,read⟩
  · have F := throughRunning _ _ (.done (.zero rr g ⟨[],[]⟩ bHead blank)) [] _ Z rfl
    have Q := U.join F
    exact Or.inl ⟨hz,by simpa only [cutCost,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_nil] using Q⟩
  · let tg := if (ofDense cs).natDegree < (ofDense ds).natDegree
      then PublicRemainderDecision.Tag.smaller else .again
    let zz : PackedHead := ⟨[],paddedCoefficients (pre++[a])⟩
    have F := throughRunning _ _ (boundary (.ready tg rr g zz bHead blank)) [] _ Y rfl
    have Q := U.join F
    refine Or.inr ⟨nz,pre,a,k,ha,rows,?_,read,?_⟩
    · simpa only [cutCost,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_nil] using Q
    · intro again
      have value : ofDense cs=ofDense (pre++[a]) := by
        rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
      rw [value] at again
      exact nextSplit pre gs a b ha nb again

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCycle
