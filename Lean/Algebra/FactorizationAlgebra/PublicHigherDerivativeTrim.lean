import FactorizationAlgebra.PublicHigherDerivativeRows

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)

inductive Phase where
  | seek | tail | probe (hasBit nz : Bool) | replayZero | eraseSep | eraseBits
  | rewind | done | bad

structure Trim where
  phase : Phase
  word : PackedHead

/-- Only confirmed terminal all-zero records are erased. A record is
first examined right-to-left; a zero record then returns to its terminal
blank and erases one occupied cell per left move. No surviving cell
ever shifts and no missing delimiter is silently synthesized. -/
def trimTick (s : Trim) : Trim × List Bool :=
  let w := s.word
  match s.phase with
  | .seek =>
    match w.rest with
    | c::cs => (⟨.seek,⟨c::w.past,cs⟩⟩,[])
    | [] => (⟨.tail,w⟩,[])
  | .tail =>
    match w.past,w.rest with
    | .sep::cs,[] => (⟨.probe false false,⟨cs,[.sep]⟩⟩,[])
    | _,_ => (⟨.bad,w⟩,[])
  | .probe hasBit nz =>
    match w.past with
    | .data b::cs => (⟨.probe true (nz || b),⟨cs,.data b::w.rest⟩⟩,[])
    | [] | .sep::_ =>
      (⟨if hasBit then (if nz then .rewind else .replayZero) else .bad,w⟩,[])
  | .replayZero =>
    match w.rest with
    | .data false::cs => (⟨.replayZero,⟨.data false::w.past,cs⟩⟩,[])
    | [.sep] => (⟨.eraseSep,⟨.sep::w.past,[]⟩⟩,[])
    | _ => (⟨.bad,w⟩,[])
  | .eraseSep =>
    match w.past,w.rest with
    | .sep::cs,[] => (⟨.eraseBits,⟨cs,[]⟩⟩,[])
    | _,_ => (⟨.bad,w⟩,[])
  | .eraseBits =>
    match w.past,w.rest with
    | .data false::cs,[] => (⟨.eraseBits,⟨cs,[]⟩⟩,[])
    | [],[] | .sep::_,[] => (⟨.tail,w⟩,[])
    | _,_ => (⟨.bad,w⟩,[])
  | .rewind =>
    match w.past with
    | c::cs => (⟨.rewind,⟨cs,c::w.rest⟩⟩,[])
    | [] => (⟨.done,w⟩,[])
  | .done | .bad => (s,[])

private theorem joinRun {S : Type} {step : S→S×List Bool} {s m z : S} {a b : Nat}
    (H : execute step a s=(m,[])) (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]

def boundary : List PackedCell → Bool
  | [] | .sep::_ => true
  | _ => false

private theorem toEnd (l r : List PackedCell) :
    execute trimTick (r.length+1) ⟨.seek,⟨l,r⟩⟩=(⟨.tail,⟨r.reverse++l,[]⟩⟩,[]) := by
  induction r generalizing l with
  | nil => rfl
  | cons c r ih =>
    rw [List.length_cons,execute.eq_2]
    simp [trimTick,ih,List.reverse_cons,List.append_assoc]

private theorem collect (bs : List Bool) (l r : List PackedCell) (seen nz : Bool) :
    execute trimTick bs.length
      ⟨.probe seen nz,⟨bs.map PackedCell.data++l,r⟩⟩ =
      (⟨.probe (seen || !bs.isEmpty) (nz || bs.any id),
        ⟨l,(bs.reverse.map PackedCell.data)++r⟩⟩,[]) := by
  induction bs generalizing r seen nz with
  | nil => simp [execute]
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [trimTick,ih,List.reverse_cons,List.append_assoc,Bool.or_assoc]

private theorem fromTail (bs : List Bool) (l : List PackedCell) (HB : boundary l=true) :
    execute trimTick (bs.length+2) ⟨.tail,⟨(packet bs).reverse++l,[]⟩⟩ =
      (⟨if bs.isEmpty then .bad else if bs.any id then .rewind else .replayZero,
        ⟨l,packet bs⟩⟩,[]) := by
  have P : trimTick ⟨.tail,⟨(packet bs).reverse++l,[]⟩⟩ =
      (⟨.probe false false,⟨bs.reverse.map PackedCell.data++l,[.sep]⟩⟩,[]) := by
    simp [packet,List.reverse_append,trimTick,List.map_reverse]
  have C := collect bs.reverse l [.sep] false false
  simp only [List.length_reverse,Bool.false_or,List.isEmpty_reverse,List.any_reverse,List.reverse_reverse] at C
  have Q : trimTick ⟨.probe (!bs.isEmpty) (bs.any id),⟨l,packet bs⟩⟩ =
      (⟨if bs.isEmpty then .bad else if bs.any id then .rewind else .replayZero,⟨l,packet bs⟩⟩,[]) := by
    cases l with
    | nil => cases bs <;> rfl
    | cons x l =>
      cases x
      · simp [boundary] at HB
      · cases bs <;> rfl
  have S := joinRun (joinRun (single P) C) (single Q)
  simpa only [packet,show bs.length+2=(1+bs.length)+1 by omega] using S

private def zeros (n : Nat) : List PackedCell := List.replicate n (.data false)

private theorem zeroReplay (n : Nat) (l : List PackedCell) :
    execute trimTick (n+1) ⟨.replayZero,⟨l,zeros n++[.sep]⟩⟩ =
      (⟨.eraseSep,⟨.sep::(zeros n++l),[]⟩⟩,[]) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2]
    have Z : zeros (n+1) = .data false::zeros n := List.replicate_succ
    have W : zeros (n+1) = zeros n++[.data false] := List.replicate_succ'
    nth_rw 1 [Z]
    simp only [List.cons_append,trimTick,List.nil_append,ih]
    rw [W,List.append_assoc]
    rfl

private theorem eraseZeros (n : Nat) (l : List PackedCell) (H : boundary l=true) :
    execute trimTick (n+1) ⟨.eraseBits,⟨zeros n++l,[]⟩⟩=(⟨.tail,⟨l,[]⟩⟩,[]) := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons c l =>
      cases c
      · simp [boundary] at H
      · rfl
  | succ n ih =>
    rw [execute.eq_2]
    have Z : zeros (n+1) = .data false::zeros n := List.replicate_succ
    simp only [Z,List.cons_append,trimTick,List.nil_append,ih]

private theorem zeroPacket (n : Nat) : packet (List.replicate n false) = zeros n++[.sep] := by
  simp [packet,zeros,List.map_replicate]

def zeroCost (n : Nat) := (n+2)+(n+1)+1+(n+1)

/-- The machine deletes a whole trailing zero row with the original
prefix left physically unchanged at its own terminal blank. -/
theorem removeZero (n : Nat) (l : List PackedCell) (hn : 0<n) (H : boundary l=true) :
    execute trimTick (zeroCost n) ⟨.tail,⟨(packet (List.replicate n false)).reverse++l,[]⟩⟩ =
      (⟨.tail,⟨l,[]⟩⟩,[]) := by
  have B := fromTail (List.replicate n false) l H
  have N : (List.replicate n false).isEmpty=false := by
    cases n
    · omega
    · rfl
  have NZ : (List.replicate n false).any id=false := by simp [List.any_replicate]
  simp only [List.length_replicate,N,Bool.false_eq_true,ite_false,NZ] at B
  rw [zeroPacket] at B
  have E : trimTick ⟨.eraseSep,⟨.sep::(zeros n++l),[]⟩⟩ =
      (⟨.eraseBits,⟨zeros n++l,[]⟩⟩,[]) := rfl
  have T := joinRun (joinRun (joinRun B (zeroReplay n l)) (single E)) (eraseZeros n l H)
  simpa only [zeroCost,zeroPacket] using T

private theorem rewindKept (l r : List PackedCell) :
    execute trimTick (l.length+1) ⟨.rewind,⟨l,r⟩⟩=(⟨.done,⟨[],l.reverse++r⟩⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons,execute.eq_2]
    simp [trimTick,ih,List.reverse_cons,List.append_assoc]

/-- At the first occupied nonzero row reached from the right, no bits
are cleared. Its original prefix and actual row produce exactly the
same normalized packet at the original left boundary. -/
theorem keepTop (bs : List Bool) (l : List PackedCell) (H : boundary l=true)
    (nz : bs.any id=true) :
    execute trimTick ((bs.length+2)+(l.length+1)) ⟨.tail,⟨(packet bs).reverse++l,[]⟩⟩ =
      (⟨.done,⟨[],l.reverse++packet bs⟩⟩,[]) := by
  have N : bs.isEmpty=false := by cases bs <;> first | rfl | simp at nz
  have T := fromTail bs l H
  simp only [N,Bool.false_eq_true,ite_false,nz,ite_true] at T
  exact joinRun T (rewindKept l (packet bs))

private theorem packetBoundary (bs : List Bool) (l : List PackedCell) :
    boundary ((packet bs).reverse++l)=true := by
  simp [packet,List.reverse_append,boundary]

def zeroSuffix (w : Nat) : Nat → List PackedCell
  | 0 => []
  | k+1 => zeroSuffix w k ++ packet (List.replicate w false)

private theorem zeroBoundary (w k : Nat) (l : List PackedCell) (h : boundary l=true) :
    boundary ((zeroSuffix w k).reverse++l)=true := by
  cases k
  · exact h
  · simpa only [zeroSuffix,List.reverse_append,List.append_assoc] using
      packetBoundary (List.replicate w false) ((zeroSuffix w _).reverse++l)

theorem removeZeros (w k : Nat) (l : List PackedCell) (hw : 0<w) (hl : boundary l=true) :
    execute trimTick (k*zeroCost w) ⟨.tail,⟨(zeroSuffix w k).reverse++l,[]⟩⟩ =
      (⟨.tail,⟨l,[]⟩⟩,[]) := by
  induction k with
  | zero => simp [zeroSuffix,execute]
  | succ k ih =>
    have H := removeZero w ((zeroSuffix w k).reverse++l) hw (zeroBoundary w k l hl)
    rw [Nat.succ_mul,Nat.add_comm (k*zeroCost w)]
    simpa only [zeroSuffix,List.reverse_append,List.append_assoc] using joinRun H ih

def trimCost (w occupied earlier dropped : Nat) :=
  (occupied+1)+dropped*zeroCost w+((w+2)+(earlier+1))

/-- The selected nonzero witness is physically the first occupied
nonzero row reached from the high end. The ready output is the same
source prefix and that exact row, with its first cell under the head. -/
theorem trim_exact (w k : Nat) (earlier : List PackedCell) (bs : List Bool)
    (hw : bs.length=w) (pos : 0<w) (hb : boundary earlier.reverse=true) (nz : bs.any id=true) :
    let src := (earlier++packet bs)++zeroSuffix w k
    execute trimTick (trimCost w src.length earlier.length k) ⟨.seek,⟨[],src⟩⟩ =
      (⟨.done,⟨[],earlier++packet bs⟩⟩,[]) := by
  let src := (earlier++packet bs)++zeroSuffix w k
  have E := toEnd [] src
  simp only [src,List.reverse_append,List.append_nil,List.append_assoc] at E
  have M := removeZeros w k ((packet bs).reverse++earlier.reverse) pos (packetBoundary bs earlier.reverse)
  have K := keepTop bs earlier.reverse hb nz
  rw [hw,List.length_reverse,List.reverse_reverse] at K
  have Run := joinRun (joinRun E M) K
  simpa only [trimCost,src,List.append_assoc] using Run

section Algebra

open Polynomial
variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicNonmonicPowerIngress.mountedWidth p

private theorem padded_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs) = packet (canonicalBits (mountedWidth p) a.val) ++ paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  simp only [PublicNonmonicPowerIngress.padded_word,mountedWidth]

private theorem padded_append (xs ys : List (ZMod p)) :
    paddedCoefficients (xs++ys)=paddedCoefficients xs++paddedCoefficients ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,padded_cons,ih,List.append_assoc]

private theorem padded_snoc (xs : List (ZMod p)) (a : ZMod p) :
    paddedCoefficients (xs++[a]) = paddedCoefficients xs++packet (canonicalBits (mountedWidth p) a.val) := by
  rw [padded_append,padded_cons]
  change paddedCoefficients xs ++ (packet (canonicalBits (mountedWidth p) a.val) ++ []) = _
  rw [List.append_nil]

private theorem padded_boundary (xs : List (ZMod p)) :
    boundary (paddedCoefficients xs).reverse=true := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton a xs ih =>
    rw [padded_snoc,List.reverse_append]
    exact packetBoundary _ _

private theorem represented_zeros (n : Nat) : represented id (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,represented,bitN,ih]

private theorem canon_zero (n : Nat) : canonicalBits n 0=List.replicate n false := by
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · rw [readCanonicalBits n 0 (Nat.two_pow_pos n),represented_zeros]

private theorem padded_zeros (n : Nat) :
    paddedCoefficients (List.replicate n (0 : ZMod p))=zeroSuffix (mountedWidth p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',padded_snoc,ih,zeroSuffix,ZMod.val_zero,canon_zero]

private theorem any_id_zero (xs : List Bool) : xs.any id=false ↔ represented id xs=0 := by
  induction xs with
  | nil => simp [represented]
  | cons b xs ih => cases b <;> simp [represented,bitN,ih]

private theorem a_bits_nz (a : ZMod p) (h : a≠0) :
    (canonicalBits (mountedWidth p) a.val).any id=true := by
  have w : p < 2^mountedWidth p := by
    unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth
    rw [Nat.pow_succ]
    have h : p≤2^rawWidth p := Nat.le_pow_clog (by decide) p
    have := Nat.two_pow_pos (rawWidth p)
    omega
  cases e : (canonicalBits (mountedWidth p) a.val).any id
  · have H := (any_id_zero _).1 e
    rw [readCanonicalBits _ _ (Nat.lt_trans (ZMod.val_lt a) w)] at H
    exact (h ((ZMod.val_eq_zero a).1 H)).elim
  · rfl

theorem trim_padded (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (k : Nat) :
    let src := paddedCoefficients ((pre++[a])++List.replicate k 0)
    execute trimTick (trimCost (mountedWidth p) src.length (paddedCoefficients pre).length k)
      ⟨.seek,⟨[],src⟩⟩ = (⟨.done,⟨[],paddedCoefficients (pre++[a])⟩⟩,[]) := by
  let bs := canonicalBits (mountedWidth p) a.val
  have W := trim_exact (mountedWidth p) k (paddedCoefficients pre) bs
    (canonicalBits_length _ _) (by unfold mountedWidth PublicNonmonicPowerIngress.mountedWidth; omega)
    (padded_boundary pre) (a_bits_nz a ha)
  dsimp only
  rw [padded_append,padded_zeros,padded_snoc]
  exact W

theorem trailing_zeros (cs : List (ZMod p)) (k : Nat) :
    ofDense (cs++List.replicate k 0)=ofDense cs := by
  ext i
  change (cs++List.replicate k 0)[i]?.getD 0=cs[i]?.getD 0
  by_cases h : i<cs.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h),
        List.getElem?_eq_none (Nat.le_of_not_gt h),List.getElem?_replicate]
    split <;> rfl

theorem highestNonzero (cs : List (ZMod p)) (hnz : ofDense cs≠0) :
    ∃ (pre : List (ZMod p)) (a : ZMod p) (k : Nat),
      a≠0 ∧ cs=(pre++[a])++List.replicate k 0 := by
  induction cs using List.reverseRecOn with
  | nil => exact (hnz rfl).elim
  | append_singleton cs a ih =>
    by_cases C : a=0
    · subst a
      have H : ofDense (cs++[0])=ofDense cs := trailing_zeros cs 1
      rw [H] at hnz
      obtain ⟨pfx,b,k,hb,E⟩ := ih hnz
      exact ⟨pfx,b,k+1,hb,by rw [E,List.replicate_succ',List.append_assoc]⟩
    · exact ⟨cs,a,0,C,by simp⟩

theorem canonical_kept (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    CanonicalDense (pre++[a]) := by
  by_cases H : pre=[]
  · exact Or.inl (by simp [H])
  · right
    have pos := List.length_pos_iff.mpr H
    have L : (pre++[a]).length=pre.length+1 := by simp
    rw [L,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    rw [List.getElem?_append_right (Nat.le_refl pre.length),Nat.sub_self]
    exact ha

end Algebra

inductive State where
  | prior (s : PublicHigherDerivativeRows.State)
  | trimming (r : Row) (s : Trim)
  | ready (r : Row) (out : PackedHead)
  | pure (r : Row) (out : PackedHead)

def branch : PublicHigherDerivativeRows.State → Option (Bool × Row × PackedHead)
  | .regular r out => some (false,r,out)
  | .pure r out => some (true,r,out)
  | _ => none

def handoff (v : Bool × Row × PackedHead) : State :=
  if v.1 then .pure v.2.1 v.2.2 else .trimming v.2.1 ⟨.seek,v.2.2⟩

private def scanDone (s : Trim) : Option Trim :=
  match s.phase with
  | .done => some s
  | _ => none

def tick : State → State × List Bool
  | .prior s =>
    match branch s with
    | some v => (handoff v,[])
    | none => let a := PublicHigherDerivativeRows.tick s; (.prior a.1,a.2)
  | .trimming r s =>
    match scanDone s with
    | some z => (.ready r z.word,[])
    | none => let a := trimTick s; (.trimming r a.1,a.2)
  | s@(.ready _ _) | s@(.pure _ _) => (s,[])

def fromRaw (p : Nat) (src : List Bool) : State := .prior (PublicHigherDerivativeRows.fromRaw p src)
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


theorem throughPrior (s z : PublicHigherDerivativeRows.State) (v : Bool × Row × PackedHead)
    (out : List Bool) (t : Nat) (H : ChargedSegment PublicHigherDerivativeRows.tick s z out t)
    (D : branch z=some v) :
    ChargedSegment tick (.prior s) (handoff v) out (t+1) := by
  apply reaches PublicHigherDerivativeRows.tick tick branch State.prior handoff
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    cases s <;> simp only [branch,reduceCtorEq] at h
    all_goals rfl

private theorem throughTrim (r : Row) (s z : Trim) (t : Nat)
    (H : execute trimTick t s=(z,[])) (D : z.phase=.done) :
    ChargedSegment tick (.trimming r s) (.ready r z.word) [] (t+1) := by
  have E : scanDone z=some z := by simp [scanDone,D]
  apply reaches trimTick tick scanDone (fun s => .trimming r s)
    (fun z => .ready r z.word) _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.phase=.done := by cases H : s.phase <;> simp only [scanDone,H,reduceCtorEq] at h; rfl
    simp [trimTick,d]

theorem preserve_pure (s : PublicHigherDerivativeRows.State) (r : Row) (out : PackedHead)
    (events : List Bool) (time : Nat)
    (H : ChargedSegment PublicHigherDerivativeRows.tick s (.pure r out) events time) :
    ChargedSegment tick (.prior s) (.pure r out) events (time+1) :=
  throughPrior s (.pure r out) (true,r,out) events time H rfl

section Raw

open Polynomial
open PublicHigherDerivativeGuard (normalized_poly)
open PublicHigherDerivativeRows (derivativeCoeffs derivativePacket derivative_packet_exact)
variable {p : Nat} [Fact p.Prime]

def extraBudget (p width earlier dropped : Nat) :=
  1+(trimCost (mountedWidth p) width earlier dropped+1)

/-- The marked source state is the actual regular derivative receipt;
no copy/remount of either packed polynomial occurs. -/
theorem mounted_trim (s : PublicHigherDerivativeRows.State) (r : Row) (pre : List (ZMod p))
    (a : ZMod p) (ha : a≠0) (k : Nat) (events : List Bool) (time : Nat)
    (H : ChargedSegment PublicHigherDerivativeRows.tick s
      (.regular r ⟨[],paddedCoefficients ((pre++[a])++List.replicate k 0)⟩) events time) :
    let src := paddedCoefficients ((pre++[a])++List.replicate k 0)
    ChargedSegment tick (.prior s) (.ready r ⟨[],paddedCoefficients (pre++[a])⟩) events
      (time+extraBudget p src.length (paddedCoefficients pre).length k) := by
  let src := paddedCoefficients ((pre++[a])++List.replicate k 0)
  let dst := paddedCoefficients (pre++[a])
  have W := throughPrior s (.regular r ⟨[],src⟩) (false,r,⟨[],src⟩) events time H rfl
  change ChargedSegment tick (.prior s) (.trimming r ⟨.seek,⟨[],src⟩⟩) events (time+1) at W
  have S := throughTrim r ⟨.seek,⟨[],src⟩⟩ ⟨.done,⟨[],dst⟩⟩ _ (trim_padded pre a ha k) rfl
  simpa only [extraBudget,List.append_nil,Nat.add_assoc] using W.join S

/-- The actual trimmed physical packet is accepted by the canonical
parser at the exact derivative degree; the same normalized dividend
is retained, and the leading coefficient is the actual nonzero a. -/
theorem raw_trim (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0)
    (hz : (ofDense (pre++[b])*C b⁻¹).derivative≠0) :
    ∃ (e : List Bool) (r : Row) (events : List Bool) (earlier : List (ZMod p)) (a : ZMod p) (k : Nat),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=mountedWidth p ∧ a≠0 ∧
      derivativeCoeffs pre b=(earlier++[a])++List.replicate k 0 ∧
      r.input=⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩ ∧
      r.output=⟨[],PublicHigherNormalizeRows.packetResult pre b⟩ ∧
      r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩ ∧
      r.fixed=PublicHigherNormalizeRows.fixedRaw pre b e ∧
      readPadded (paddedCoefficients (earlier++[a]))=some (earlier.length,(ofDense (pre++[b])*C b⁻¹).derivative) ∧
      (ofDense (earlier++[a])).leadingCoeff=a ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.ready r ⟨[],paddedCoefficients (earlier++[a])⟩) events
        (PublicHigherDerivativeRows.rawBudget pre b e+
          extraBudget p (derivativePacket pre b).length (paddedCoefficients earlier).length k) := by
  obtain ⟨e,r,events,he,hlen,ip,out,modulus,fixed,_,H⟩ := PublicHigherDerivativeRows.raw_regular pre b h hb hz
  have G := derivative_packet_exact pre b
  obtain ⟨earlier,a,k,ha,hk⟩ := highestNonzero (derivativeCoeffs pre b) (by rwa [G])
  have packetEq : derivativePacket pre b = paddedCoefficients ((earlier++[a])++List.replicate k 0) := by
    rw [derivativePacket,hk]
  rw [packetEq] at H
  have T := mounted_trim _ r earlier a ha k events _ H
  rw [← packetEq] at T
  have sem : ofDense (earlier++[a])=(ofDense (pre++[b])*C b⁻¹).derivative := by
    rw [hk,trailing_zeros] at G
    exact G
  have can := canonical_kept earlier a ha
  have parse := readPadded_padded (earlier++[a]) can
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,sem] at parse
  have L : (ofDense (earlier++[a])).leadingCoeff=a := by
    change (earlier++[a])[(ofDense (earlier++[a])).natDegree]?.getD 0=a
    rw [ofDense_degree _ can,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl earlier.length),Nat.sub_self]
    rfl
  exact ⟨e,r,events,earlier,a,k,he,hlen,ha,hk,ip,out,modulus,fixed,parse,L,T⟩

end Raw

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim
