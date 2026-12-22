import FactorizationAlgebra.PublicQuotientLoop
import FactorizationAlgebra.PublicRemainderFinite

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRecordedCut

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicRemainderSecond (HoldDiff Workspace blank)
open ConductorLiveAccumulation (Layout)
open PublicQuotientFirst (watch)
open PublicQuotientLoop (Quiet)
set_option maxHeartbeats 1500000

abbrev Second := PublicRemainderSecond.State

def drive (s : Second) : PublicSquarefreeDivision.State :=
  .divide (.running (.prior s))

def looking (s : Second) (q : PackedHead) : PublicQuotientResident.State :=
  .looking (drive s) q

/-- After leaving an original seekTarget admission, that same
cancellation cannot again reach the fresh CR watch. Terminal and
copy states are included to rule out an illicit late splice. -/
def passed : Second → Bool
  | .difference (.aligning a _ _) _ =>
    match a.mode with
    | .seekTarget => !a.target.past.isEmpty
    | _ => true
  | .difference _ _ | .copy .. | .ready .. | .other .. => true
  | _ => false

private theorem passed_step (s : Second) (H : passed s=true) :
    passed (PublicRemainderSecond.tick s).1=true := by
  cases s with
  | difference t h =>
    cases t with
    | aligning a r k =>
      cases a with
      | mk phase target divisor =>
        rcases target with ⟨tp,tr⟩
        rcases divisor with ⟨dp,dr⟩
        cases phase with
        | seekTarget => cases tr <;> rfl
        | seekDivisor => cases dr <;> rfl
        | retreat => cases dp <;> cases tp <;> rfl
        | ready | bad => rfl
    | next s =>
      rcases s with ⟨⟨tp,tr⟩,⟨dp,dr⟩,r,k⟩
      cases tr <;> cases dr <;> rfl
    | difference d =>
      rcases d with ⟨mode,target,divisor,modulus,scratch⟩
      cases mode <;> rfl
    | rewindTarget s =>
      rcases s with ⟨⟨tp,tr⟩,d,r,k⟩
      cases tp <;> rfl
    | rewindDivisor s =>
      rcases s with ⟨t,⟨dp,dr⟩,r,k⟩
      cases dp <;> rfl
    | done | bad => rfl
  | copy s r g q b c => rcases s with ⟨mode,aux,current⟩; cases mode <;> rfl
  | ready | other => rfl
  | _ => simp [passed] at H

private theorem passed_run (n : Nat) (s : Second) (H : passed s=true) :
    passed (execute PublicRemainderSecond.tick n s).1=true := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih =>
    change passed (execute PublicRemainderSecond.tick n (PublicRemainderSecond.tick s).1).1=true
    exact ih _ (passed_step s H)

private theorem passed_of_watch (s : Second) (H : (watch (drive s)).isSome=true) :
    passed (PublicRemainderSecond.tick s).1=true := by
  cases s with
  | difference t h =>
    cases t with
    | aligning a r k =>
      cases a with
      | mk phase target divisor =>
        cases phase with
        | seekTarget => rcases target with ⟨tp,tr⟩; cases tr <;> rfl
        | _ => simp [watch,drive] at H
    | _ => simp [watch,drive] at H
  | _ => simp [watch,drive] at H

private theorem unpassed_enter (s : Second) (H : passed s=false) :
    PublicRemainderSettle.enter s=none := by
  cases s <;> first | rfl | simp [passed] at H

private theorem looking_tick (s : Second) (q : PackedHead) (H : passed s=false)
    (J : passed (PublicRemainderSecond.tick s).1=false) :
    PublicQuotientResident.tick (looking s q)=
      (looking (PublicRemainderSecond.tick s).1 q,(PublicRemainderSecond.tick s).2) := by
  have E : watch (drive s)=none := by
    cases L : watch (drive s) with
    | none => rfl
    | some v =>
      have A := passed_of_watch s (by simp [L])
      rw [J] at A
      contradiction
  simp only [drive] at E
  simp [looking,PublicQuotientResident.tick,E,drive,PublicSquarefreeDivision.tick,
    PublicRemainderCycle.tick,PublicRemainderCycle.exit,PublicRemainderSettle.tick,unpassed_enter s H]

/-- Lift the actual old prefix, without accepting a caller-supplied
no-watch trace. Any earlier watch would have advanced the old CR
marker permanently, contrary to its fresh final position. -/
theorem first_watch_prefix {s z : Second} {n : Nat} {ev : List Bool}
    (H : execute PublicRemainderSecond.tick n s=(z,ev)) (Q : passed z=false) (q : PackedHead) :
    Quiet (looking s q) (looking z q) n ev := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact .nil _
  | succ n ih =>
    let t := PublicRemainderSecond.tick s
    let B := execute PublicRemainderSecond.tick n t.1
    have X : B.1=z := congrArg Prod.fst H
    have Y : t.2++B.2=ev := congrArg Prod.snd H
    have C : passed s=false := by
      cases S : passed s with
      | false => rfl
      | true =>
        have N := passed_run (n+1) s S
        rw [H,Q] at N
        contradiction
    have D : passed t.1=false := by
      cases S : passed t.1 with
      | false => rfl
      | true =>
        have N := passed_run n t.1 S
        change passed B.1=true at N
        rw [X,Q] at N
        contradiction
    have R := ih (s := t.1) (ev := B.2) (Prod.ext X rfl)
    rw [← Y]
    have L : PublicQuotientResident.tick (looking s q)=(looking t.1 q,t.2) := looking_tick s q C D
    have I : Quiet (PublicQuotientResident.tick (looking s q)).1 (looking z q) n B.2 := by rw [L]; exact R
    have V := Quiet.cons (s := looking s q) rfl I
    rw [L] at V
    exact V

private theorem next {S : Type} {step : S → S × List Bool} {s z t : S} {out : List Bool}
    (T : step s=(z,[])) (n : Nat) (E : execute step n z=(t,out)) :
    execute step (n+1) s=(t,out) := by simp only [execute.eq_2,T,E,List.nil_append]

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
      exact ⟨1,by omega,next (stop _ v Q) 0 rfl⟩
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
        rcases Prod.mk.inj H with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,next (stop s v Q) 0 rfl⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩





private def alignReady (a : PublicRemainderCancel.Align) : Option PublicRemainderCancel.Align :=
  match a.mode with | .ready => some a | _ => none

/-- The measured old alignment reaches the very same state that the
recorded execution rejoins. These are proof-only old steps, not an
extra alignment in the new runtime. -/
theorem old_to_difference (early high ds : List PackedCell)
    (L : high.length=ds.length) (H : high≠[]) (D : ds≠[])
    (r k : WordHead) (h : HoldDiff) :
    let a : PublicRemainderCancel.Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
    let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
    ChargedSegment PublicRemainderSecond.tick (.difference (.aligning a r k) h)
      (.difference (.difference d) h) []
      (PublicRemainderCancel.alignCost (early++high).length ds.length+1+1) := by
  dsimp only
  let a : PublicRemainderCancel.Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
  let z : PublicRemainderCancel.Align := ⟨.ready,⟨early.reverse,high⟩,⟨[],ds⟩⟩
  let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
  let before := fun a => PublicRemainderSecond.State.difference (.aligning a r k) h
  let after := fun (a : PublicRemainderCancel.Align) =>
    PublicRemainderSecond.State.difference (.next ⟨a.target,a.divisor,r,k⟩) h
  let n := PublicRemainderCancel.alignCost (early++high).length ds.length
  have E := PublicRemainderCancel.align_exact early high ds L
  have A : ChargedSegment PublicRemainderSecond.tick (before a) (after z) [] (n+1) := by
    apply reaches PublicRemainderCancel.alignTick PublicRemainderSecond.tick alignReady before after
      _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,E⟩ rfl
    · intro a H
      rcases a with ⟨mode,t,g⟩
      cases mode <;> first | rfl | simp [alignReady] at H
    · intro a v H
      rcases a with ⟨mode,t,g⟩
      cases mode <;> simp only [alignReady,reduceCtorEq,Option.some.injEq] at H
      subst v
      rfl
    · intro a v H
      rcases a with ⟨mode,t,g⟩
      cases mode <;> first | rfl | simp [alignReady] at H
  have stepAfter : PublicRemainderSecond.tick (after z)=(.difference (.difference d) h,[]) := by
    dsimp [after,z,d]
    cases high <;> cases ds <;> first | rfl | contradiction
  have B : ChargedSegment PublicRemainderSecond.tick (after z) (.difference (.difference d) h) [] 1 :=
    ⟨1,Nat.le_refl _,next stepAfter 0 rfl⟩
  simpa only [List.nil_append] using A.join B

/-- Recover the true suffix by subtracting an actual measured prefix
from the older complete trace. Only absorbing Second.ready is padded. -/
theorem suffix_from_ready {s u : Second} {r : Row} {g x : PackedHead} {b : WordHead} {w : Workspace}
    {a n : Nat} (P : ChargedSegment PublicRemainderSecond.tick s u [] a)
    (H : ChargedSegment PublicRemainderSecond.tick s (.ready r g x b w) [] n) :
    ChargedSegment PublicRemainderSecond.tick u (.ready r g x b w) [] n := by
  obtain ⟨i,_,P⟩ := P
  obtain ⟨j,J,H⟩ := H
  let N := max i j
  have IJ : i≤N := Nat.le_max_left _ _
  have JJ : j≤N := Nat.le_max_right _ _
  have idle (k : Nat) :
      execute PublicRemainderSecond.tick k (.ready r g x b w)=(.ready r g x b w,[]) := by
    induction k with
    | zero => rfl
    | succ k ih => exact next (step := PublicRemainderSecond.tick) rfl k ih
  have E : execute PublicRemainderSecond.tick N s=(.ready r g x b w,[]) := by
    conv_lhs => rw [← Nat.add_sub_of_le JJ]
    simp only [execute_add,H,idle,List.nil_append]
  have F : execute PublicRemainderSecond.tick (N-i) u=(.ready r g x b w,[]) := by
    have X : execute PublicRemainderSecond.tick (i+(N-i)) s=(.ready r g x b w,[]) := by
      rwa [Nat.add_sub_of_le IJ]
    simpa only [execute_add,P,List.nil_append] using X
  refine ⟨N-i,?_,F⟩
  dsimp [N]
  omega

private theorem settle_lane (s z : PublicRemainderSettle.State) (q : PackedHead)
    (d : PublicRemainderCycle.State) (ev : List Bool) (n : Nat)
    (H : ChargedSegment PublicRemainderSettle.tick s z ev n)
    (E : PublicRemainderCycle.exit z=some d) :
    ChargedSegment PublicQuotientLoop.tick
      (.run (.resume (.divide (.running s)) q)) (.run (.resume (.divide d) q)) ev (n+1) := by
  apply reaches PublicRemainderSettle.tick PublicQuotientLoop.tick
    PublicRemainderCycle.exit (fun s => .run (.resume (.divide (.running s)) q))
    (fun d => .run (.resume (.divide d) q)) _ _ _ _ _ _ _ _ H E
  · intro s j
    simp [PublicQuotientLoop.tick,PublicQuotientLoop.route,PublicQuotientResident.tick,
      PublicSquarefreeDivision.tick,PublicRemainderCycle.tick,j]
  · intro s d j
    simp [PublicQuotientLoop.tick,PublicQuotientLoop.route,PublicQuotientResident.tick,
      PublicSquarefreeDivision.tick,PublicRemainderCycle.tick,j]
  · intro s d j
    cases s <;> first | rfl | simp [PublicRemainderCycle.exit] at j


section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicRemainderSecond.mountedWidth p

/-- Old clean monic inlet to the first actual CR port. The target,
scaled divisor, held leading scalar and surrounding saved lanes are
all built by the original paid stages. A resident q is untouched. -/
theorem clean_to_first_CR (l : Layout) (old : Nat) (m : WordHead) (f : Fixed)
    (orig original : PackedHead) (hist : List Bool)
    (low hi gs : List (ZMod p)) (c : ZMod p) (hgs : gs≠[])
    (LL : hi.length=gs.length) (hf : f.spentExponent=⟨hist,[]⟩) (q : PackedHead) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[1]
    let x : PackedHead := ⟨[],paddedCoefficients hs⟩
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    let cap : WordHead := ⟨[],canonicalBits n c.val⟩
    let scaled : PackedHead := ⟨[],paddedCoefficients (ds.map (· * c))⟩
    let row : Row := ⟨l.frame n p old [],m,orig,original,f⟩
    ∃ (u : Layout) (last t : Nat),
      let newRow : Row := ⟨u.frame n p last [],m,orig,original,f⟩
      let h : HoldDiff := ⟨PublicRemainderDecision.park newRow,x,g,b,cap⟩
      let s : Second := .difference (.aligning ⟨.seekTarget,x,scaled⟩ newRow.frame.modulus f.spentExponent) h
      Quiet (.looking (.divide (.upstream (.ready .again row g x b blank))) q) (looking s q) t [] ∧
      t≤PublicRemainderSecond.alignEntryCost n x.rest.length g.rest.length hs.length ds.length
        (paddedCoefficients (low++hi)).length+1 ∧
      ChargedSegment PublicRemainderSecond.tick s
        (.ready newRow g ⟨[],paddedCoefficients (PublicRemainderSecond.secondCoeffs low (hi++[c]) ds 1 c)⟩ b
          ⟨⟨[],[]⟩,scaled,cap⟩) []
        (PublicRemainderSecond.alignFinishCost n x.rest.length g.rest.length ds.length) := by
  dsimp only
  let n := mountedWidth p
  let hs := low++(hi++[c])
  let ds := gs++[1]
  let x : PackedHead := ⟨[],paddedCoefficients hs⟩
  let g : PackedHead := ⟨[],paddedCoefficients ds⟩
  let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
  let row : Row := ⟨l.frame n p old [],m,orig,original,f⟩
  let front : PublicRemainderDecision.State := .ready .again row g x b
  have idRun : ChargedSegment PublicRemainderDecision.tick front front [] 0 := ⟨0,Nat.le_refl _,rfl⟩
  obtain ⟨u,last,A,B⟩ := PublicRemainderSecond.mounted_second_split front l old m f orig original hist
    low hi gs (1 : ZMod p) c hgs LL hf [] 0 idRun
  have mulOne : hs.map (· * (1 : ZMod p))=hs := by simp
  simp only [mul_one,List.map_id'] at A B
  simp only [Nat.zero_add] at A B
  obtain ⟨i,J,K⟩ := A
  refine ⟨u,last,i+1,?_,Nat.add_le_add_right J 1,B⟩
  have W := first_watch_prefix K rfl q
  exact Quiet.cons rfl W

/-- Find the actual zero slot and the covered suffix from the
existing quotient rows. Counts are certificates, not controller
inputs, and the arbitrary higher tail is not changed. -/
theorem split_zero_slot (qs : List (ZMod p)) (j k : Nat) (size : j+1+k≤qs.length)
    (Z : qs[j]?.getD 0=0) :
    ∃ pre following extra : List (ZMod p),
      qs=pre++0::(following++extra) ∧ pre.length=j ∧ following.length=k := by
  have K : j<qs.length := by omega
  have E : qs[j]=0 := by
    simpa only [List.getElem?_eq_getElem K,Option.getD_some] using Z
  let tail := qs.drop (j+1)
  have size' : k≤tail.length := by
    dsimp [tail]
    rw [List.length_drop]
    omega
  refine ⟨qs.take j,tail.take k,tail.drop k,?_,?_,?_⟩
  · rw [List.take_append_drop]
    have L := List.take_append_drop j qs
    rw [List.drop_eq_getElem_cons K,E] at L
    exact L.symm
  · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt K)]
  · rw [List.length_take,Nat.min_eq_left size']

/-- If the next shift moves below the old target, the whole new
unwritten prefix retains its actual zero rows; no loop counter
or zero-filling transfer is required. -/
theorem smaller_shift_zero_prefix (pre tail : List (ZMod p)) (c : ZMod p) (j : Nat)
    (lt : j<pre.length)
    (lowerZero : ∀ i≤j, (pre++0::tail)[i]?.getD 0=0) :
    ∀ i≤j, (pre++c::tail)[i]?.getD 0=0 := by
  intro i hi
  have P : i<pre.length := by omega
  rw [List.getElem?_append_left P]
  simpa only [List.getElem?_append_left P] using lowerZero i hi

private theorem paddedLength (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  induction xs with
  | nil => simp [paddedCoefficients,framedWords]
  | cons c cs ih =>
    change (packet (rawWord c++[false])++paddedCoefficients cs).length=_
    rw [PublicNonmonicPowerIngress.padded_word]
    change (packet (canonicalBits (mountedWidth p) c.val)++paddedCoefficients cs).length=_
    simp only [List.length_append,packet,List.length_map,canonicalBits_length,List.length_cons,
      List.length_nil,ih,Nat.succ_mul]
    omega

/-- Length of the actual padded coefficient bank, including one
separator per field-width word. -/
theorem paddedSpan (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := paddedLength xs

/-- A common physical cap for one recorded resident cut. The old
envelope covers paid arithmetic and classification; the resident
watch/write and outer resume are charged in addition. -/
def recordedPassBudget (p records : Nat) : Nat :=
  let w := mountedWidth p
  let L := records*(w+1)
  PublicRemainderFinite.passBudget p records+PublicQuotientResident.recordCost L L w L+1

/-- An eligible recorded cut derives the actual watched prefix and
old subtraction/cleanup suffix from one clean mounted inlet. No
per-cut trace or future decision is supplied. Under exact input
divisibility only true zero or an actual cleaned again can follow. -/
theorem recorded_again_cut_bounded (l : Layout) (old : Nat) (m : WordHead) (f : Fixed)
    (orig original : PackedHead) (hist : List Bool)
    (low hi gs pre following extra : List (ZMod p)) (c : ZMod p)
    (hg : gs≠[]) (hc : c≠0) (LL : hi.length=gs.length) (hf : f.spentExponent=⟨hist,[]⟩)
    (Lpre : low.length=pre.length) (Lfollow : hi.length=following.length)
    (F : (ZMod p)[X]) (exactInput : ofDense (gs++[1]) ∣ F)
    (balance : F=ofDense (gs++[1])*ofDense (pre++0::(following++extra))+
      ofDense (low++(hi++[c])))
    (N : Nat) (span : (low++(hi++[c])).length≤N) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[1]
    let x : PackedHead := ⟨[],paddedCoefficients hs⟩
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    let r : Row := ⟨l.frame n p old [],m,orig,original,f⟩
    let q : PackedHead := ⟨[],paddedCoefficients (pre++0::(following++extra))⟩
    let q' : PackedHead := ⟨[],paddedCoefficients (pre++c::(following++extra))⟩
    let cs := PublicRemainderSecond.secondCoeffs low (hi++[c]) ds 1 c
    let R := ofDense hs
    let G := ofDense ds
    let P := ofDense cs
    F=G*ofDense (pre++c::(following++extra))+P ∧ P.natDegree<R.natDegree ∧
    ∃ (u : Layout) (last : Nat) (z : PublicRemainderCycle.State),
      let r' : Row := ⟨u.frame n p last [],m,orig,original,f⟩
      ChargedSegment PublicQuotientLoop.tick
        (.run (.resume (.divide (.upstream (.ready .again r g x b blank))) q))
        (.run (.resume (.divide z) q')) [] (recordedPassBudget p N) ∧
      ((P=0 ∧ z=.done (.zero r' g ⟨[],[]⟩ b blank)) ∨
      (∃ (newPre : List (ZMod p)) (a : ZMod p), a≠0 ∧ P=ofDense (newPre++[a]) ∧
        G.natDegree≤P.natDegree ∧
        z=.upstream (.ready .again r' g ⟨[],paddedCoefficients (newPre++[a])⟩ b blank))) := by
  dsimp only
  let n := mountedWidth p
  let hs := low++(hi++[c])
  let ds := gs++[1]
  let R := ofDense hs
  let G := ofDense ds
  let x : PackedHead := ⟨[],paddedCoefficients hs⟩
  let g : PackedHead := ⟨[],paddedCoefficients ds⟩
  let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
  let row : Row := ⟨l.frame n p old [],m,orig,original,f⟩
  let q : PackedHead := ⟨[],paddedCoefficients (pre++0::(following++extra))⟩
  let q' : PackedHead := ⟨[],paddedCoefficients (pre++c::(following++extra))⟩
  let cs := PublicRemainderSecond.secondCoeffs low (hi++[c]) ds 1 c
  let P := ofDense cs
  let tmp := paddedCoefficients (ds.map (· * c))
  let coef := canonicalBits n c.val
  obtain ⟨u,last,t,A,tCap,B⟩ := clean_to_first_CR l old m f orig original hist low hi gs c hg LL hf q
  let row' : Row := ⟨u.frame n p last [],m,orig,original,f⟩
  let held : HoldDiff := ⟨PublicRemainderDecision.park row',x,g,b,⟨[],coef⟩⟩
  let early := paddedCoefficients low
  let high := paddedCoefficients (hi++[c])
  let cr : Second := .difference (.aligning ⟨.seekTarget,⟨[],early++high⟩,⟨[],tmp⟩⟩
    row'.frame.modulus f.spentExponent) held
  let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],tmp⟩,row'.frame.modulus,f.spentExponent⟩
  let post : Second := .difference (.difference d) held
  have packAppend : paddedCoefficients hs=early++high := by
    simp only [hs,early,high,paddedCoefficients,framedWords,List.map_append,List.flatMap_append]
  have Pack : paddedCoefficients (low++(hi++[c]))=early++high := packAppend
  have front : Quiet (.looking (.divide (.upstream (.ready .again row g x b blank))) q)
      (looking cr q) t [] := by
    simpa only [cr,held,row',x,Pack,hs,n,g,b,ds,tmp,coef] using A
  have tail : ChargedSegment PublicRemainderSecond.tick cr
      (.ready row' g ⟨[],paddedCoefficients cs⟩ b ⟨⟨[],[]⟩,⟨[],tmp⟩,⟨[],coef⟩⟩) []
      (PublicRemainderSecond.alignFinishCost n x.rest.length g.rest.length ds.length) := by
    simpa only [cr,held,row',x,Pack,hs,n,g,b,ds,tmp,coef,cs] using B
  have hslen : (hi++[c]).length=ds.length := by
    simp only [ds,List.length_append,List.length_cons,List.length_nil,LL]
  have Hlen : high.length=tmp.length := by
    simpa only [high,tmp,paddedLength,List.length_map] using congrArg (· * (mountedWidth p+1)) hslen
  have Hpos : 0<high.length := by
    rw [show high.length=(paddedCoefficients (hi++[c])).length from rfl,paddedLength]
    apply Nat.mul_pos
    · simp
    · omega
  have oldPart := old_to_difference early high tmp Hlen
    (List.length_pos_iff.mp Hpos) (List.length_pos_iff.mp (Hlen ▸ Hpos))
    row'.frame.modulus f.spentExponent held
  have continuation := suffix_from_ready oldPart tail
  have NV : hi++[c]≠[] := by simp
  obtain ⟨pivot,hr,PH⟩ := List.exists_cons_of_ne_nil NV
  have LH : hr.length=following.length := by
    have H := congrArg List.length PH
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at H
    omega
  have mounted := PublicQuotientLoop.mounted_cut low hi gs pre following extra hr
    c pivot hc hg LL PH Lpre LH row'.frame.modulus f.spentExponent held rfl F balance
  obtain ⟨W,bal,drop⟩ := mounted
  have sameWrite : ChargedSegment PublicQuotientLoop.tick (.run (looking cr q))
      (.run (.resume (drive post) q')) []
      (PublicQuotientResident.recordCost (early++high).length tmp.length n (paddedCoefficients pre).length) := W
  let s : PublicSquarefreeDivision.State := .divide (.upstream (.ready .again row g x b blank))
  have rawStep : ChargedSegment PublicQuotientLoop.tick (.run (.resume s q)) (.run (.looking s q)) [] 1 :=
    ⟨1,Nat.le_refl _,PublicQuotientLoop.reenter_again row g x b blank q⟩
  have preTrace : ChargedSegment PublicQuotientLoop.tick (.run (.looking s q)) (.run (looking cr q)) [] t :=
    ⟨t,Nat.le_refl _,front.lift⟩
  have reach := (rawStep.join preTrace).join sameWrite
  have Gcan := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  have csLen : cs.length=hs.length := by
    simp [cs,hs,ds,PublicRemainderSecond.secondCoeffs,PublicRemainderCancel.crossCoeffs,LL]
  have nzcs : cs≠[] := by
    intro N
    rw [N,List.length_nil] at csLen
    simp [hs] at csLen
  let L := N*(n+1)
  have sizeG : ds.length≤N := by
    have H := span
    simp only [ds,List.length_append,List.length_cons,List.length_nil,LL] at H ⊢
    omega
  have sizeEarlier : (low++hi).length≤N := by
    have H := span
    simp only [List.length_append,List.length_cons,List.length_nil] at H ⊢
    omega
  have sizePre : pre.length≤N := by
    have T : low.length≤N := by
      simp only [List.length_append] at sizeEarlier
      omega
    rwa [Lpre] at T
  have packCap (xs : List (ZMod p)) (H : xs.length≤N) :
      (paddedCoefficients xs).length≤L := by
    rw [paddedLength]
    exact Nat.mul_le_mul_right _ H
  have xCap : x.rest.length≤L := packCap hs span
  have gCap : g.rest.length≤L := packCap ds sizeG
  have tmpCap : tmp.length≤L := packCap _ (by simpa only [List.length_map] using sizeG)
  have coefCap : coef.length≤n := by simp only [coef,canonicalBits_length,Nat.le_refl]
  have csCap : cs.length≤N := csLen.le.trans span
  let entry := PublicRemainderSecond.alignEntryCost n x.rest.length g.rest.length hs.length ds.length
    (paddedCoefficients (low++hi)).length
  let tailCost := PublicRemainderSecond.alignFinishCost n x.rest.length g.rest.length ds.length
  let clean := PublicRemainderSettle.cleanupCost tmp.length coef.length
  let record := PublicQuotientResident.recordCost (early++high).length tmp.length n
    (paddedCoefficients pre).length
  have Tcap : t≤entry+1 := tCap
  have Rcap : record≤PublicQuotientResident.recordCost L L n L := by
    have A : (early++high).length≤L := by rw [← packAppend]; exact xCap
    have B := packCap pre sizePre
    unfold record PublicQuotientResident.recordCost PublicRemainderCancel.alignCost
      PublicQuotientFirst.Record.cost
    gcongr
  have Kcap : 1+entry+tailCost+clean+1≤
      PublicRemainderCycle.cutCost n L L N N L L n := by
    have H := PublicRemainderFinite.cut_cost_le_span n x.rest.length g.rest.length hs.length
      ds.length (paddedCoefficients (low++hi)).length tmp.length coef.length L N
      xCap gCap span sizeG (packCap _ sizeEarlier) tmpCap coefCap
    simpa only [PublicRemainderCycle.cutCost,PublicRemainderSecond.secondCost,
      entry,tailCost,clean,PublicRemainderSecond.alignEntryCost,
      PublicRemainderSecond.alignFinishCost,Nat.add_assoc] using H
  have joinCap (d : Nat) (D : d≤max (PublicRemainderDecision.zeroCostTotal p N)
      (PublicRemainderDecision.finishCost p N L N L L)) :
      ((1+t)+record)+(tailCost+clean+d+1)≤recordedPassBudget p N := by
    change _≤PublicRemainderCycle.cutCost n L L N N L L n+
      max (PublicRemainderDecision.zeroCostTotal p N) (PublicRemainderDecision.finishCost p N L N L L)+
      PublicQuotientResident.recordCost L L n L+1
    omega
  have M := PublicNonmonicNormalizedLower.liveModulus u n p last []
  have clipped := PublicRemainderSettle.classify_actual post row' b cs ds nzcs Gcan
    tmp coef [] _ M continuation
  refine ⟨bal,drop,u,last,?_⟩
  rcases clipped with ⟨Z,T⟩ | ⟨Z,newPre,a,h,ha,rows,T,read⟩
  · let z : PublicRemainderCycle.State := .done (.zero row' g ⟨[],[]⟩ b blank)
    have D := settle_lane _ _ q' z [] _ T rfl
    have K := joinCap _ (PublicRemainderFinite.zero_cost_le_span p cs.length N L csCap)
    obtain ⟨elapsed,h,E⟩ := reach.join D
    exact ⟨z,⟨elapsed,h.trans K,by simpa only [drive,List.nil_append] using E⟩,Or.inl ⟨Z,rfl⟩⟩
  · have nz : P≠0 := Z
    have M : G.Monic := PublicSquarefreeDivision.monic_dense gs
    have Pd : G ∣ P := by
      have K : G ∣ F-G*ofDense (pre++c::(following++extra)) :=
        dvd_sub exactInput (dvd_mul_right _ _)
      change F=G*ofDense (pre++c::(following++extra))+P at bal
      rw [bal,add_sub_cancel_left] at K
      exact K
    have ge : G.natDegree≤P.natDegree := M.natDegree_le_of_dvd nz Pd
    rw [ite_eq_right (not_lt.mpr ge)] at T
    let z : PublicRemainderCycle.State := .upstream (.ready .again row' g ⟨[],paddedCoefficients (newPre++[a])⟩ b blank)
    have D := settle_lane _ _ q' z [] _ T rfl
    have val : P=ofDense (newPre++[a]) := by
      change ofDense cs=_
      rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
    have lengths : cs.length=(newPre++[a]).length+h := by
      rw [rows,List.length_append,List.length_replicate]
    have sizeKept : (newPre++[a]).length≤N := by omega
    have sizeNewPre : newPre.length≤N := by
      simp only [List.length_append,List.length_cons,List.length_nil] at sizeKept
      omega
    have K := joinCap _ (PublicRemainderFinite.finish_cost_le_span p cs.length _ h _ _ N L
      csCap (packCap newPre sizeNewPre) (by omega) (packCap _ sizeKept) gCap)
    obtain ⟨elapsed,h,E⟩ := reach.join D
    exact ⟨z,⟨elapsed,h.trans K,by simpa only [drive,List.nil_append] using E⟩,
      Or.inr ⟨newPre,a,ha,val,ge,rfl⟩⟩

/-- An eligible recorded cut derives the actual watched prefix and
old subtraction/cleanup suffix from one clean mounted inlet. No
per-cut trace or future decision is supplied. Under exact input
divisibility only true zero or an actual cleaned again can follow. -/
theorem recorded_again_cut (l : Layout) (old : Nat) (m : WordHead) (f : Fixed)
    (orig original : PackedHead) (hist : List Bool)
    (low hi gs pre following extra : List (ZMod p)) (c : ZMod p)
    (hg : gs≠[]) (hc : c≠0) (LL : hi.length=gs.length) (hf : f.spentExponent=⟨hist,[]⟩)
    (Lpre : low.length=pre.length) (Lfollow : hi.length=following.length)
    (F : (ZMod p)[X]) (exactInput : ofDense (gs++[1]) ∣ F)
    (balance : F=ofDense (gs++[1])*ofDense (pre++0::(following++extra))+
      ofDense (low++(hi++[c]))) :
    let n := mountedWidth p
    let hs := low++(hi++[c])
    let ds := gs++[1]
    let x : PackedHead := ⟨[],paddedCoefficients hs⟩
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    let r : Row := ⟨l.frame n p old [],m,orig,original,f⟩
    let q : PackedHead := ⟨[],paddedCoefficients (pre++0::(following++extra))⟩
    let q' : PackedHead := ⟨[],paddedCoefficients (pre++c::(following++extra))⟩
    let cs := PublicRemainderSecond.secondCoeffs low (hi++[c]) ds 1 c
    let R := ofDense hs
    let G := ofDense ds
    let P := ofDense cs
    F=G*ofDense (pre++c::(following++extra))+P ∧ P.natDegree<R.natDegree ∧
    ∃ (u : Layout) (last cost : Nat) (z : PublicRemainderCycle.State),
      let r' : Row := ⟨u.frame n p last [],m,orig,original,f⟩
      ChargedSegment PublicQuotientLoop.tick
        (.run (.resume (.divide (.upstream (.ready .again r g x b blank))) q))
        (.run (.resume (.divide z) q')) [] cost ∧
      ((P=0 ∧ z=.done (.zero r' g ⟨[],[]⟩ b blank)) ∨
      (∃ (newPre : List (ZMod p)) (a : ZMod p), a≠0 ∧ P=ofDense (newPre++[a]) ∧
        G.natDegree≤P.natDegree ∧
        z=.upstream (.ready .again r' g ⟨[],paddedCoefficients (newPre++[a])⟩ b blank))) := by
  dsimp only
  obtain ⟨bal,drop,u,last,z,R,D⟩ := recorded_again_cut_bounded l old m f orig original hist
    low hi gs pre following extra c hg hc LL hf Lpre Lfollow F exactInput balance
    (low++(hi++[c])).length (Nat.le_refl _)
  exact ⟨bal,drop,u,last,_,z,R,D⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicRecordedCut
