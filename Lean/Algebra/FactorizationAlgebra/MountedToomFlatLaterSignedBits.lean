import FactorizationAlgebra.MountedToomFlatNextLimbBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private theorem laterRoleAD {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).accumulator ≠ (flatOperandSignedRoles a i).delay := by
  intro H
  have E := congrArg Fin.val (Sum.inr.inj (a.injective H))
  change i.val = toomStackSlots k+toomPointCount k+2 at E
  have := i.isLt
  omega

private theorem laterRoleAS {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).accumulator ≠ (flatOperandSignedRoles a i).sample := by
  exact flatFirstLimbPointAwayWindow a i 2

private theorem laterRoleDS {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).delay ≠ (flatOperandSignedRoles a i).sample :=
  flatOperandDelayAwayWindow a 2

private def laterWrite {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (t : SignedBitState (flatLaterOperandRate j i)) :
    FlatLaterOperandIssue k j i :=
  let r := flatOperandSignedRoles s.board.layout i
  {s with phase := t.phase, board := {s.board with bank := fun x =>
    if x=r.accumulator then t.ports.accumulator
    else if x=r.delay then t.ports.delay
    else if x=r.sample then t.ports.sample else s.board.bank x}}

private theorem laterReadWrite {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (t : SignedBitState (flatLaterOperandRate j i)) :
    flatLaterOperandRead (laterWrite s t) = t := by
  rcases t with ⟨p,⟨a,d,y⟩⟩
  simp only [flatLaterOperandRead,laterWrite,ite_true,Ne.symm (laterRoleAD s.board.layout i),
    Ne.symm (laterRoleAS s.board.layout i),Ne.symm (laterRoleDS s.board.layout i),ite_false]

private theorem laterWriteRead {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) : laterWrite s (flatLaterOperandRead s) = s := by
  let r := flatOperandSignedRoles s.board.layout i
  have H (x : ToomGlobalRole k) : (laterWrite s (flatLaterOperandRead s)).board.bank x = s.board.bank x := by
    change (if x=r.accumulator then s.board.bank r.accumulator else if x=r.delay then s.board.bank r.delay
      else if x=r.sample then s.board.bank r.sample else s.board.bank x) = _
    split <;> try simp_all only
    split <;> try simp_all only
    split <;> simp_all only
  cases s with
  | mk act phase board =>
    cases board
    simp only [laterWrite,flatLaterOperandRead]
    congr 2
    exact funext H

/-- Each arithmetic tick reads and writes exactly the selected original
point, delay and scratch pairs. In particular no width counter or port
bank is allocated by this lift. -/
def flatLaterOperandCoreTick {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) : FlatLaterOperandIssue k j i × List Bool :=
  let t := signedBitTick (flatLaterOperandRead s)
  (laterWrite s t.1,t.2)

private theorem laterCoreProject {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (n : Nat) :
    let t := execute flatLaterOperandCoreTick n s
    (flatLaterOperandRead t.1,t.2) = execute signedBitTick n (flatLaterOperandRead s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let u := (flatLaterOperandCoreTick s).1
    have H : flatLaterOperandRead u = (signedBitTick (flatLaterOperandRead s)).1 := laterReadWrite _ _
    have G := ih u
    rw [H] at G
    have X := congrArg Prod.fst G
    have Y := congrArg Prod.snd G
    dsimp only at X Y
    simp only [execute.eq_2]
    change (flatLaterOperandRead (execute flatLaterOperandCoreTick n u).1,_ ++
      (execute flatLaterOperandCoreTick n u).2) = _
    rw [X,Y]
    rfl

private def laterBitReady {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem laterBitIdle {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (H : laterBitReady s = true) :
    flatLaterOperandCoreTick s = (s,[]) := by
  have E : s.phase = .ready := by
    rcases s with ⟨a,p,b⟩
    cases p <;> first | rfl | contradiction
  have K : signedBitTick (flatLaterOperandRead s) = (flatLaterOperandRead s,[]) := by
    rcases s with ⟨a,p,b⟩
    change p = .ready at E
    subst p
    rfl
  simp only [flatLaterOperandCoreTick,K,laterWriteRead]

structure FlatLaterOperandPass (k : Nat) (j : Fin k) (i : Fin (toomPointCount k)) where
  returned : Bool
  body : FlatLaterOperandIssue k j i

/-- A paid .ready fence returns the actual next site, after the signed
pass has restored scratch and delay and written back the selected point. -/
def flatLaterOperandPassTick {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandPass k j i) : FlatLaterOperandPass k j i × List Bool :=
  if s.returned then (s,[])
  else if laterBitReady s.body then ({s with returned := true},[])
  else let t := flatLaterOperandCoreTick s.body; (⟨false,t.1⟩,t.2)

private theorem laterBitRoute {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s t : FlatLaterOperandIssue k j i) (n : Nat)
    (Run : execute flatLaterOperandCoreTick n s = (t,[])) (H : laterBitReady t = true) :
    ChargedSegment flatLaterOperandPassTick ⟨false,s⟩ ⟨true,t⟩ [] (n+1) :=
  toomChargedRoute flatLaterOperandCoreTick flatLaterOperandPassTick laterBitReady
    (fun s => ⟨false,s⟩) (fun s => ⟨true,s⟩) laterBitIdle
    (fun a h => by simp only [flatLaterOperandPassTick,h,Bool.false_eq_true,ite_false])
    (fun a h => by simp only [flatLaterOperandPassTick,h,Bool.false_eq_true,ite_false,ite_true]) Run H

structure FlatLaterOperandFrame {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s t : FlatLaterOperandIssue k j i) : Prop where
  active : t.active = s.active
  stage : t.board.phase = s.board.phase
  layout : t.board.layout = s.board.layout
  stack : t.board.stack = s.board.stack
  depth : t.board.depth = s.board.depth
  other : let r := flatOperandSignedRoles s.board.layout i
    ∀ x, x ≠ r.accumulator → x ≠ r.delay → x ≠ r.sample → t.board.bank x = s.board.bank x

private theorem laterCoreFrame {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) (n : Nat) :
    FlatLaterOperandFrame s (execute flatLaterOperandCoreTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let u := (flatLaterOperandCoreTick s).1
    have P : FlatLaterOperandFrame s u := by
      refine ⟨rfl,rfl,rfl,rfl,rfl,fun x A D S => ?_⟩
      simp only [u,flatLaterOperandCoreTick,laterWrite,ite_eq_right A,ite_eq_right D,ite_eq_right S]
    have Q := ih u
    exact ⟨Q.active.trans P.active,Q.stage.trans P.stage,Q.layout.trans P.layout,Q.stack.trans P.stack,
      Q.depth.trans P.depth,fun x A D S =>
      (Q.other x (by rw [P.layout]; exact A) (by rw [P.layout]; exact D)
        (by rw [P.layout]; exact S)).trans (P.other x A D S)⟩

def flatLaterSignedAdd {k : Nat} (j : Fin k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState (flatLaterOperandRate j i)) :
    ToomOperandState k := .add j i (fun t => p t.val) ports q

def flatLaterSignedNext {k : Nat} (j : Fin k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState (flatLaterOperandRate j i)) :
    ToomOperandState k :=
  .site j ⟨i.val+1,by have := i.isLt; omega⟩ (flatOperandSignedReplace p i q.accumulator) ports q.sample q.delay

private def laterRefReady {c : Int} (q : SignedContributionState c) : Bool :=
  match q.phase with | .ready => true | _ => false

private theorem laterRefIdle {c : Int} (q : SignedContributionState c) (H : laterRefReady q = true) :
    fixedContributionTick q = (q,[]) := by
  cases q with | mk p _ _ _ => cases p <;> first | rfl | contradiction

private theorem laterRefRoute {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (j : Fin k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (n : Nat)
    (s t : SignedContributionState (flatLaterOperandRate j i))
    (Run : execute fixedContributionTick n s = (t,[])) (Ready : laterRefReady t = true) :
    ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef a stack marks hold parking (flatLaterSignedAdd j i p ports s))
      (flatFirstOperandRef a stack marks hold parking (flatLaterSignedNext j i p ports t)) [] (n+1) := by
  apply toomChargedRoute fixedContributionTick (toomFlatTick hk) laterRefReady
    (fun q => flatFirstOperandRef a stack marks hold parking (flatLaterSignedAdd j i p ports q))
    (fun q => flatFirstOperandRef a stack marks hold parking (flatLaterSignedNext j i p ports q))
    laterRefIdle _ _ Run Ready
  · intro q H
    rcases q with ⟨r,x,d,y⟩
    cases r
    · rfl
    · rfl
    · contradiction
  · intro q H
    rcases q with ⟨r,x,d,y⟩
    cases r
    · contradiction
    · contradiction
    · rfl

/-- Start with the actual issued .add card, not a host re-mount or a
paid issue counted twice. The return is the original .site successor. -/
theorem mountedToomFlatLaterSignedPass {B : Type} {k : Nat} (hk : 0 < k)
    (j : Fin k) (i : Fin (toomPointCount k)) (s : FlatLaterOperandIssue k j i)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (p : ToomPoints k) (ports : ToomOperandPorts) (acc delay sample : List Bool)
    (V : SignedBitView (flatLaterOperandRead s) (fixedContributionInput (flatLaterOperandRate j i) acc delay sample))
    (L : 0 < acc.length) (Space : delay.length+sample.length ≤ acc.length)
    (lo : -((2:Int)^(acc.length-1)) ≤
      signedWordValue acc+flatLaterOperandRate j i*(represented id sample : Int)*2^delay.length)
    (hi : signedWordValue acc+flatLaterOperandRate j i*(represented id sample : Int)*2^delay.length <
      (2:Int)^(acc.length-1)) :
    let c := flatLaterOperandRate j i
    ∃ (out : FlatLaterOperandIssue k j i) (res : List Bool),
      let endWord : SignedContributionState c := ⟨.ready,⟨[],res⟩,⟨[],delay⟩,⟨[],sample⟩⟩
      ChargedSegment flatLaterOperandPassTick ⟨false,s⟩ ⟨true,out⟩ [] (4*acc.length+5) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.board.layout stack marks hold parking
          (flatLaterSignedAdd j i p ports (fixedContributionInput c acc delay sample)))
        (flatFirstOperandRef s.board.layout stack marks hold parking (flatLaterSignedNext j i p ports endWord))
        [] (2*acc.length+3) ∧
      res.length = acc.length ∧
      signedWordValue res = signedWordValue acc+c*(represented id sample : Int)*2^delay.length ∧
      SignedBitView (flatLaterOperandRead out) endWord ∧ FlatLaterOperandFrame s out := by
  intro c
  obtain ⟨res,Len,Val,Run⟩ := mountedSignedContribution c acc delay sample L Space lo hi
  let endWord : SignedContributionState c := ⟨.ready,⟨[],res⟩,⟨[],delay⟩,⟨[],sample⟩⟩
  obtain ⟨t,tape,Cap,RunTape,U⟩ := signedBitExecute (2*acc.length+2) _ endWord _ V Run
  let out := (execute flatLaterOperandCoreTick t s).1
  have Proj := laterCoreProject s t
  rw [RunTape] at Proj
  have R : flatLaterOperandRead out = tape := congrArg Prod.fst Proj
  have Silence : (execute flatLaterOperandCoreTick t s).2 = [] := congrArg Prod.snd Proj
  have E : execute flatLaterOperandCoreTick t s = (out,[]) := Prod.ext rfl Silence
  rw [← R] at U
  have Ready : laterBitReady out = true := by
    have H : out.phase = .ready := U.phase
    simp only [laterBitReady,H]
  obtain ⟨a,AL,A⟩ := laterBitRoute s out t E Ready
  have Ref := laterRefRoute hk s.board.layout stack marks hold parking j i p ports _ _ endWord Run rfl
  exact ⟨out,res,⟨a,by omega,A⟩,Ref,Len,Val,U,laterCoreFrame s t⟩


/-- The arithmetic specification reads exactly the underlying input
limbs, including the zero padding of the final partial window. -/
def flatOperandPrefix (w k : Nat) (src : List Bool) (j i : Nat) : Nat :=
  Nat.ofDigits i ((toomLimbs w k src).take j)

private theorem flatLimbValue (w k : Nat) (src : List Bool) (j : Nat) (J : j < k) :
    represented id (toomLimbWord w src j) = (toomLimbs w k src)[j]?.getD 0 := by
  induction k generalizing j src with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [toomLimbWord,toomLimbs,paddedWindowValue]
    | succ j =>
      have H := ih (src.drop w) j (by omega)
      simpa [toomLimbWord,toomLimbs,List.drop_drop,Nat.mul_succ,Nat.add_comm] using H

theorem flatOperandPrefixStep (w k : Nat) (src : List Bool) (j i : Nat) (J : j < k) :
    flatOperandPrefix w k src (j+1) i =
      flatOperandPrefix w k src j i+i^j*represented id (toomLimbWord w src j) := by
  have H : j < (toomLimbs w k src).length := by simpa using J
  unfold flatOperandPrefix
  rw [List.take_succ_eq_append_getElem H,Nat.ofDigits_append,List.length_take,
    Nat.min_eq_left H.le,flatLimbValue w k src j J,List.getElem?_eq_getElem H]
  simp [Nat.ofDigits_cons]

theorem flatOperandPrefixFits (w k : Nat) (src : List Bool) (j i : Nat)
    (hk : 0 < k) (I : i < toomPointCount k) :
    flatOperandPrefix w k src j i < 2^(toomPointWidth w k-1) :=
  toomPrefixEvaluationFits w k src j i hk I

private theorem laterCanonicalRead (q v : Nat) (F : v < 2^q) :
    represented id (canonicalBits q v) = v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read q v 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem laterCanonicalSigned (q v : Nat) (F : v < 2^(q-1)) :
    signedWordValue (canonicalBits q v) = (v : Int) := by
  let bits := canonicalBits q v
  have B : (represented id bits : Int) = (v : Int) :=
    congrArg Int.ofNat (laterCanonicalRead _ _
      (F.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  have L : bits.length = q := canonicalBits_length _ _
  have K : (v : Int) < (2:Int)^(q-1) := by exact_mod_cast F
  change (if (represented id bits : Int) < (2:Int)^(bits.length-1)
    then (represented id bits : Int) else (represented id bits : Int)-(2:Int)^bits.length) = _
  rw [L,B,ite_eq_left K]

private theorem laterCanonicalUnique (q v : Nat) (bits : List Bool) (F : v < 2^(q-1))
    (L : bits.length = q) (V : signedWordValue bits = (v : Int)) :
    bits = canonicalBits q v := by
  have Nonneg : 0 ≤ signedWordValue bits := by rw [V]; exact Int.natCast_nonneg _
  have R : represented id bits = v := by
    exact_mod_cast (signedWordNonnegative bits Nonneg).symm.trans V
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [R,laterCanonicalRead q v
      (F.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))]

def flatLaterPointBank (w k : Nat) (src : List Bool) (j m : Nat) : ToomPoints k :=
  fun i => ⟨[],canonicalBits (toomPointWidth w k)
    (flatOperandPrefix w k src (if i.val<m then j+1 else j) i.val)⟩

private theorem laterPointAdvance (w k : Nat) (src : List Bool) (j : Nat) (i : Fin (toomPointCount k)) :
    flatOperandSignedReplace (flatLaterPointBank w k src j i.val) i
        ⟨[],canonicalBits (toomPointWidth w k) (flatOperandPrefix w k src (j+1) i.val)⟩ =
      flatLaterPointBank w k src j (i.val+1) := by
  funext t
  by_cases E : t=i
  · subst t
    simp [flatOperandSignedReplace,flatLaterPointBank]
  · have N : t.val ≠ i.val := fun H => E (Fin.ext H)
    have H : t.val < i.val+1 ↔ t.val < i.val := by omega
    simp [flatOperandSignedReplace,flatLaterPointBank,E,H]

def flatLaterPrefixSite {k : Nat} (w : Nat) (src : List Bool) (j : Fin k)
    (m : Fin (toomPointCount k+1)) (ports : ToomOperandPorts) : ToomOperandState k :=
  .site j m (flatLaterPointBank w k src j.val m.val) ports ⟨[],toomLimbWord w src j.val⟩ ⟨[],[]⟩

def flatLaterPrefixIssued {k : Nat} (w : Nat) (src : List Bool) (j : Fin k)
    (i : Fin (toomPointCount k)) (ports : ToomOperandPorts) : ToomOperandState k :=
  flatLaterSignedAdd j i (flatLaterPointBank w k src j.val i.val) ports
    (fixedContributionInput (flatLaterOperandRate j i)
      (canonicalBits (toomPointWidth w k) (flatOperandPrefix w k src j.val i.val))
      [] (toomLimbWord w src j.val))

structure FlatLaterPointView {k : Nat} (s : FlatOperandBitState k) (w : Nat)
    (src : List Bool) (j m : Nat) : Prop where
  phase : s.phase = .site
  points : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.left i))) (flatLaterPointBank w k src j m i)
  delay : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩
  sample : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨[],toomLimbWord w src j⟩

private theorem laterPointNe {k : Nat} (a : ToomRoleLayout k) {i t : Fin (toomPointCount k)}
    (H : t ≠ i) : flatFanRole a (.left t) ≠ flatFanRole a (.left i) := by
  intro E
  have R := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change t.val = i.val at R
  exact H (Fin.ext R)

/-- An actual point-prefix recurrence on the mounted original point
bank. Both arithmetic ranges follow from the known source digits and
the real router width, not from assumptions about next-site overflow. -/
theorem mountedToomFlatLaterPrefixReturn {B : Type} {k : Nat} (hk : 0 < k)
    (w : Nat) (src : List Bool) (j : Fin k) (i : Fin (toomPointCount k)) (s : FlatLaterOperandIssue k j i)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts)
    (W : FlatLaterPointView s.board w src j.val i.val)
    (Phase : s.phase = .scan (fixedCarryZero (flatLaterOperandRate j i))) :
    let q := toomPointWidth w k
    ∃ (out : FlatLaterOperandIssue k j i),
      ChargedSegment flatLaterOperandPassTick ⟨false,s⟩ ⟨true,out⟩ [] (4*q+5) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.board.layout stack marks hold parking (flatLaterPrefixIssued w src j i ports))
        (flatFirstOperandRef s.board.layout stack marks hold parking
          (flatLaterPrefixSite w src j ⟨i.val+1,by have := i.isLt; omega⟩ ports))
        [] (2*q+3) ∧
      FlatLaterPointView out.board w src j.val (i.val+1) ∧ FlatLaterOperandFrame s out ∧
      out.phase = .ready := by
  intro q
  let acc := canonicalBits q (flatOperandPrefix w k src j.val i.val)
  let new := flatOperandPrefix w k src (j.val+1) i.val
  let done := canonicalBits q new
  let sample := toomLimbWord w src j.val
  let c := flatLaterOperandRate j i
  let p := flatLaterPointBank w k src j.val i.val
  have A : p i = ⟨[],acc⟩ := by simp [p,flatLaterPointBank,acc,q]
  have X := W.points i
  change WordBitView (s.board.bank (flatFanRole s.board.layout (.left i))) (p i) at X
  rw [A] at X
  have View : SignedBitView (flatLaterOperandRead s) (fixedContributionInput c acc [] sample) :=
    ⟨Phase,X,W.delay,W.sample⟩
  have Old := flatOperandPrefixFits w k src j.val i.val hk i.isLt
  have New := flatOperandPrefixFits w k src (j.val+1) i.val hk i.isLt
  have E : signedWordValue acc+c*(represented id sample : Int)*2^(([] : List Bool).length) = (new : Int) := by
    rw [show signedWordValue acc = (flatOperandPrefix w k src j.val i.val : Int) from laterCanonicalSigned _ _ Old,
      List.length_nil,pow_zero,mul_one]
    dsimp only [c,flatLaterOperandRate,new,sample]
    exact_mod_cast (flatOperandPrefixStep w k src j.val i.val j.isLt).symm
  have AL : acc.length = q := canonicalBits_length _ _
  have Pos : 0 < acc.length := by
    rw [AL]
    unfold q toomPointWidth toomSlack
    have H : 0 < k*(2*k) := Nat.mul_pos hk (by omega)
    omega
  have Space : ([] : List Bool).length+sample.length ≤ acc.length := by
    rw [AL]
    simp [sample,toomLimbWord,q,toomPointWidth]
  obtain ⟨out,res,Run,Ref,RLen,Val,SV,Keep⟩ :=
    mountedToomFlatLaterSignedPass hk j i s stack marks hold parking p ports acc [] sample View Pos Space
      (by rw [AL,E]; have H : 0 < (2:Int)^(q-1) := Int.pow_pos (by decide); omega)
      (by rw [AL,E]; exact_mod_cast New)
  rw [AL] at Run Ref RLen
  have Norm : res = done := laterCanonicalUnique q new res New RLen (Val.trans E)
  rw [Norm] at Ref SV
  have Ref' : ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef s.board.layout stack marks hold parking (flatLaterPrefixIssued w src j i ports))
      (flatFirstOperandRef s.board.layout stack marks hold parking
        (flatLaterPrefixSite w src j ⟨i.val+1,by have := i.isLt; omega⟩ ports)) [] (2*q+3) := by
    unfold flatLaterPrefixSite flatLaterPrefixIssued
    rw [← laterPointAdvance w k src j.val i]
    exact Ref
  have Points : ∀ t, WordBitView (out.board.bank (flatFanRole out.board.layout (.left t)))
      (flatLaterPointBank w k src j.val (i.val+1) t) := by
    intro t
    rw [← laterPointAdvance w k src j.val i]
    by_cases H : t=i
    · subst t
      simp only [flatOperandSignedReplace,ite_true]
      exact SV.accumulator
    · simp only [flatOperandSignedReplace,ite_eq_right H,Keep.layout]
      rw [Keep.other _ (laterPointNe s.board.layout H) (laterRoleAD s.board.layout t) (laterRoleAS s.board.layout t)]
      exact W.points t
  exact ⟨out,Run,Ref',⟨Keep.stage.trans W.phase,Points,SV.delay,SV.sample⟩,Keep,SV.phase⟩


inductive FlatLaterSitesPhase {k : Nat} (j : Fin k) where
  | site (m : Fin (toomPointCount k+1))
  | pass (i : Fin (toomPointCount k)) (phase : SignedBitPhase (flatLaterOperandRate j i))

structure FlatLaterSites (k : Nat) (j : Fin k) where
  phase : FlatLaterSitesPhase j
  board : FlatOperandBitState k

def flatLaterSitesEmbed {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandPass k j i) : FlatLaterSites k j :=
  ⟨if s.returned then .site ⟨i.val+1,by have := i.isLt; omega⟩ else .pass i s.body.phase,s.body.board⟩

/-- After a real paid return, the next instruction uses the same
physical pair bank and the next finite site, not a supplied point
result or a fresh local mount. The scope ends at .site n. -/
def flatLaterSitesTick {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j × List Bool :=
  match s.phase with
  | .site m => if h : m.val < toomPointCount k then
      let i : Fin (toomPointCount k) := ⟨m.val,h⟩
      let t := flatLaterOperandIssueTick (j := j) (i := i) ⟨false,.ready,s.board⟩
      if t.1.active then (flatLaterSitesEmbed ⟨false,t.1⟩,t.2) else (s,[])
    else (s,[])
  | .pass i p =>
    let t := flatLaterOperandPassTick (j := j) (i := i) ⟨false,⟨true,p,s.board⟩⟩
    (flatLaterSitesEmbed t.1,t.2)

private theorem laterPassActive {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandPass k j i) :
    (flatLaterOperandPassTick s).1.body.active = s.body.active := by
  rcases s with ⟨r,b⟩
  cases r
  · cases H : laterBitReady b <;>
      simp only [flatLaterOperandPassTick,H,Bool.false_eq_true,ite_false,ite_true,flatLaterOperandCoreTick,laterWrite]
  · rfl

private theorem laterPassLift {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (n : Nat) (s t : FlatLaterOperandPass k j i)
    (A : s.body.active = true) (H : execute flatLaterOperandPassTick n s = (t,[])) :
    ChargedSegment flatLaterSitesTick (flatLaterSitesEmbed s) (flatLaterSitesEmbed t) [] n := by
  induction n generalizing s with
  | zero =>
    have E : s = t := congrArg Prod.fst H
    subst t
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases R : s.returned
    · let u := (flatLaterOperandPassTick s).1
      have P := congrArg Prod.fst H
      have Q := congrArg Prod.snd H
      rw [execute.eq_2] at P Q
      have E : execute flatLaterOperandPassTick n u = (t,[]) :=
        Prod.ext P (List.append_eq_nil_iff.mp Q).2
      have Silent : (flatLaterOperandPassTick s).2 = [] := (List.append_eq_nil_iff.mp Q).1
      have Step : flatLaterSitesTick (flatLaterSitesEmbed s) = (flatLaterSitesEmbed u,[]) := by
        rcases s with ⟨r,⟨a,p,b⟩⟩
        cases R
        cases A
        exact congrArg (fun o => (flatLaterSitesEmbed u,o)) Silent
      have T := ih u ((laterPassActive s).trans A) E
      have S : ChargedSegment flatLaterSitesTick (flatLaterSitesEmbed s) (flatLaterSitesEmbed u) [] 1 :=
        ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Step,List.nil_append]⟩
      simpa only [Nat.add_comm n 1,List.nil_append] using S.join T
    · have Idle : flatLaterOperandPassTick s = (s,[]) := by simp only [flatLaterOperandPassTick,R,ite_true]
      have E (m : Nat) : execute flatLaterOperandPassTick m s = (s,[]) := by
        induction m with
        | zero => rfl
        | succ m hm => simp only [execute.eq_2,Idle,hm,List.nil_append]
      have K : s = t := congrArg Prod.fst ((E _).symm.trans H)
      subst t
      exact ⟨0,Nat.zero_le _,rfl⟩

theorem flatLaterSitesIssuedReturn {B : Type} {k : Nat} (hk : 0 < k)
    (w : Nat) (src : List Bool) (j : Fin k) (i : Fin (toomPointCount k)) (s : FlatLaterOperandIssue k j i)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts) (W : FlatLaterPointView s.board w src j.val i.val)
    (Active : s.active = true) (Phase : s.phase = .scan (fixedCarryZero (flatLaterOperandRate j i))) :
    let q := toomPointWidth w k
    ∃ (out : FlatLaterOperandIssue k j i),
      ChargedSegment flatLaterSitesTick ⟨.pass i s.phase,s.board⟩
        ⟨.site ⟨i.val+1,by have := i.isLt; omega⟩,out.board⟩ [] (4*q+5) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.board.layout stack marks hold parking (flatLaterPrefixIssued w src j i ports))
        (flatFirstOperandRef s.board.layout stack marks hold parking
          (flatLaterPrefixSite w src j ⟨i.val+1,by have := i.isLt; omega⟩ ports))
        [] (2*q+3) ∧
      FlatLaterPointView out.board w src j.val (i.val+1) ∧ FlatLaterOperandFrame s out := by
  intro q
  obtain ⟨out,⟨n,C,E⟩,Ref,U,K,_⟩ :=
    mountedToomFlatLaterPrefixReturn hk w src j i s stack marks hold parking ports W Phase
  obtain ⟨m,D,F⟩ := laterPassLift n ⟨false,s⟩ ⟨true,out⟩ Active E
  exact ⟨out,⟨m,D.trans C,F⟩,Ref,U,K⟩

theorem flatLaterSitesOne {B : Type} {k : Nat} (hk : 0 < k)
    (w : Nat) (src : List Bool) (j : Fin k) (i : Fin (toomPointCount k)) (s : FlatOperandBitState k)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts) (W : FlatLaterPointView s w src j.val i.val) :
    let q := toomPointWidth w k
    let m : Fin (toomPointCount k+1) := ⟨i.val,by have := i.isLt; omega⟩
    let n : Fin (toomPointCount k+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    ∃ (out : FlatLaterOperandIssue k j i),
      ChargedSegment flatLaterSitesTick (⟨.site m,s⟩ : FlatLaterSites k j) ⟨.site n,out.board⟩ [] (4*q+6) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j m ports))
        (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j n ports))
        [] (2*q+4) ∧
      FlatLaterPointView out.board w src j.val (i.val+1) ∧
      FlatLaterOperandFrame (⟨true,.scan (fixedCarryZero (flatLaterOperandRate j i)),s⟩ : FlatLaterOperandIssue k j i) out := by
  intro q m n
  let c := flatLaterOperandRate j i
  let acc := canonicalBits q (flatOperandPrefix w k src j.val i.val)
  let p := flatLaterPointBank w k src j.val i.val
  let s' : FlatLaterOperandIssue k j i := ⟨true,.scan (fixedCarryZero c),s⟩
  have P : p i = ⟨[],acc⟩ := by simp [p,flatLaterPointBank,acc,q]
  have V := W.points i
  change WordBitView (s.bank (flatFanRole s.layout (.left i))) (p i) at V
  rw [P] at V
  obtain ⟨_,_,RefGate⟩ := mountedToomFlatLaterOperandIssue hk s stack marks hold parking j i p ports
    acc [] (toomLimbWord w src j.val) W.phase P V W.delay W.sample
  have Gate : flatLaterSitesTick (⟨.site m,s⟩ : FlatLaterSites k j) = (⟨.pass i s'.phase,s⟩,[]) := by
    simp only [flatLaterSitesTick,m,dite_eq_left i.isLt,flatLaterOperandIssueTick,W.phase,
      Bool.false_eq_true,ite_false,ite_true,flatLaterSitesEmbed,s',c]
  have Bit : ChargedSegment flatLaterSitesTick (⟨.site m,s⟩ : FlatLaterSites k j) ⟨.pass i s'.phase,s⟩ [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  have Ref : ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j m ports))
      (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixIssued w src j i ports)) [] 1 :=
    ⟨1,by omega,by
      have K : toomFlatTick hk
          (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j m ports)) =
          (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixIssued w src j i ports),[]) := RefGate
      simp only [execute.eq_2,execute.eq_1,K,List.nil_append]⟩
  obtain ⟨out,B,R,U,K⟩ :=
    flatLaterSitesIssuedReturn hk w src j i s' stack marks hold parking ports W rfl rfl
  obtain ⟨b,BC,BE⟩ := Bit.join B
  obtain ⟨r,RC,RE⟩ := Ref.join R
  exact ⟨out,⟨b,by omega,BE⟩,⟨r,by omega,RE⟩,U,K⟩


structure FlatLaterSitesPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, (∀ i, x ≠ flatFanRole s.layout (.left i)) → x ≠ flatOperandDelayRole s.layout →
    x ≠ flatOperandRole s.layout 2 → t.bank x = s.bank x

private theorem laterPresRefl {k : Nat} (s : FlatOperandBitState k) : FlatLaterSitesPreserved s s :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

private theorem laterPresOne {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    {s t : FlatLaterOperandIssue k j i} (H : FlatLaterOperandFrame s t) :
    FlatLaterSitesPreserved s.board t.board :=
  ⟨H.layout,H.stack,H.depth,fun x A D Y => H.other x (A i) D Y⟩

private theorem laterPresTrans {k : Nat} {s t u : FlatOperandBitState k}
    (H : FlatLaterSitesPreserved s t) (I : FlatLaterSitesPreserved t u) : FlatLaterSitesPreserved s u :=
  ⟨I.layout.trans H.layout,I.stack.trans H.stack,I.depth.trans H.depth,fun x A D Y =>
    (I.other x (by rw [H.layout]; exact A) (by rw [H.layout]; exact D) (by rw [H.layout]; exact Y)).trans
      (H.other x A D Y)⟩

/-- Uniform fixed-arity completion of the real later-limb site loop.
Every selected prefix valuation comes from the same raw source; at the
terminal site the same scratch remains mounted for its following erase. -/
theorem mountedToomFlatLaterSitesSuffix {B : Type} {k : Nat} (hk : 0 < k)
    (w : Nat) (src : List Bool) (j : Fin k) (s : FlatOperandBitState k)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts) (m : Fin (toomPointCount k+1)) (W : FlatLaterPointView s w src j.val m.val) :
    let q := toomPointWidth w k
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    ∃ (out : FlatOperandBitState k),
      ChargedSegment flatLaterSitesTick (⟨.site m,s⟩ : FlatLaterSites k j) ⟨.site n,out⟩
        [] ((n.val-m.val)*(4*q+6)) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j m ports))
        (flatFirstOperandRef s.layout stack marks hold parking (flatLaterPrefixSite w src j n ports))
        [] ((n.val-m.val)*(2*q+4)) ∧
      FlatLaterPointView out w src j.val n.val ∧ FlatLaterSitesPreserved s out := by
  intro q n
  generalize E : n.val-m.val = d
  induction d using Nat.strong_induction_on generalizing s m with
  | ind d ih =>
    by_cases H : m.val < toomPointCount k
    · let i : Fin (toomPointCount k) := ⟨m.val,H⟩
      let m' : Fin (toomPointCount k+1) := ⟨i.val+1,by omega⟩
      have M : (⟨i.val,by have := i.isLt; omega⟩ : Fin (toomPointCount k+1)) = m := Fin.ext rfl
      obtain ⟨t,B,R,V,K⟩ := flatLaterSitesOne hk w src j i s stack marks hold parking ports W
      rw [M] at B R
      let d' := n.val-m'.val
      have D : d'+1=d := by dsimp only [n,m',i,d'] at E ⊢; omega
      obtain ⟨u,F,S,U,J⟩ := ih d' (by omega) t.board m' V rfl
      have Lay := K.layout
      rw [Lay] at S
      have K₁ : (4*q+6)+d'*(4*q+6) = d*(4*q+6) := by rw [← D,Nat.add_mul,Nat.one_mul]; exact Nat.add_comm _ _
      have K₂ : (2*q+4)+d'*(2*q+4) = d*(2*q+4) := by rw [← D,Nat.add_mul,Nat.one_mul]; exact Nat.add_comm _ _
      exact ⟨u,by rw [← K₁]; exact B.join F,by rw [← K₂]; exact R.join S,U,laterPresTrans (laterPresOne K) J⟩
    · have M : m=n := Fin.ext (by have := m.isLt; dsimp only [n]; omega)
      subst m
      exact ⟨s,⟨0,Nat.zero_le _,rfl⟩,⟨0,Nat.zero_le _,rfl⟩,W,laterPresRefl s⟩

private theorem flatSecondPrefixOne (w k : Nat) (src : List Bool) (hk : 0 < k) (i : Nat) :
    flatOperandPrefix w k src 1 i = represented id (paddedWindow w src) := by
  cases k with
  | zero => omega
  | succ k => simp [flatOperandPrefix,toomLimbs,Nat.ofDigits_cons,Nat.ofDigits,paddedWindowValue]

private theorem flatSecondPrefixBefore {k : Nat} (w : Nat) (src : List Bool) (hk : 1 < k) :
    flatLaterPointBank w k src (flatSecondLimbIndex hk).val 0 =
      flatFirstLimbPointWord (toomPointCount k) (toomPointWidth w k)
        (canonicalBits (toomPointWidth w k) (represented id (paddedWindow w src))) := by
  funext i
  simp [flatLaterPointBank,flatSecondLimbIndex,flatSecondPrefixOne w k src (by omega),flatFirstLimbPointWord,i.isLt]

/-- These are the very same mounted ports carried by the preceding
first-to-second-limb gate. No caller-supplied new logical point bank. -/
def flatSecondSitesPorts (ruler src : List Bool) : ToomOperandPorts :=
  let prev := flatOperandPreparedWindow ruler src
  let next := flatNextOperandWindow ruler prev.product.past prev.product.rest
  ⟨next.product,next.width⟩

def flatSecondSitesHold {B : Type} {k : Nat} (ruler : List Bool) (right extent : WordHead)
    (fixed : ToomRawFixed B k) : ToomLeftHold B k :=
  let w := flatFanPreparedState (k := k) ruler
  ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
    ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩

theorem flatSecondPrefixIssueRef {B : Type} {k : Nat} (hk : 1 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k) :
    flatFirstOperandRef a stack marks (flatSecondSitesHold ruler right extent fixed) fixed.parking
      (flatLaterPrefixIssued ruler.length src (flatSecondLimbIndex hk)
        (flatOperandFirstPoint (by omega : 0 < k)) (flatSecondSitesPorts ruler src)) =
    flatSecondLimbSignedEntry hk a stack marks src ruler right extent fixed := by
  unfold flatLaterPrefixIssued
  rw [show (flatOperandFirstPoint (by omega : 0 < k)).val = 0 from rfl,flatSecondPrefixBefore,
    show (flatSecondLimbIndex hk).val = 1 from rfl,flatSecondPrefixOne _ _ _ (by omega)]
  simp only [flatSecondLimbSignedEntry,toomLimbWord,flatSecondLimbIndex,Nat.mul_one,
    flatOperandPreparedWindow,flatNextOperandWindow]
  rfl

theorem flatSecondPrefixIssueBoard {k : Nat} (hk : 1 < k)
    (before : FlatFirstLimbBitState k) (out : FlatOperandBitState k)
    (issued : FlatLaterOperandIssue k (flatSecondLimbIndex hk) (flatOperandFirstPoint (by omega : 0 < k)))
    (src ruler : List Bool)
    (Gate : execute flatLaterOperandIssueTick 1 ⟨false,.ready,out⟩ = (issued,[]))
    (Active : issued.active = true) (Lay : issued.board.layout = before.layout)
    (V : SignedBitView (flatLaterOperandRead issued) (fixedContributionInput
      (flatLaterOperandRate (flatSecondLimbIndex hk) (flatOperandFirstPoint (by omega : 0 < k)))
      (canonicalBits (toomPointWidth ruler.length k) (represented id (flatOperandPreparedWindow ruler src).chunk.rest))
      [] (flatNextOperandWindow ruler (flatOperandPreparedWindow ruler src).product.past
        (flatOperandPreparedWindow ruler src).product.rest).chunk.rest))
    (Old : ∀ i, WordBitView (before.bank (flatFanRole before.layout (.left i)))
      ⟨[],canonicalBits (toomPointWidth ruler.length k)
        (represented id (flatOperandPreparedWindow ruler src).chunk.rest)⟩)
    (Same : ∀ x, (∀ a, x ≠ flatOperandRole before.layout a) → issued.board.bank x = before.bank x) :
    FlatLaterPointView issued.board ruler.length src (flatSecondLimbIndex hk).val
      (flatOperandFirstPoint (by omega : 0 < k)).val := by
  have Stage : issued.board.phase = .site := by
    cases E : out.phase <;>
      simp only [execute.eq_2,execute.eq_1,flatLaterOperandIssueTick,Bool.false_eq_true,ite_false,E,
        List.nil_append,Prod.mk.injEq,and_true] at Gate <;> rw [← Gate] at Active ⊢ <;> first | exact E | contradiction
  refine ⟨Stage,?_,V.delay,?_⟩
  swap
  · simpa only [toomLimbWord,flatSecondLimbIndex,Nat.mul_one,flatOperandPreparedWindow,
        flatNextOperandWindow,fixedContributionInput,flatLaterOperandRead,flatOperandSignedRoles] using V.sample
  intro i
  rw [show (flatOperandFirstPoint (by omega : 0 < k)).val = 0 from rfl,flatSecondPrefixBefore,Lay,
    Same _ (flatFirstLimbPointAwayWindow before.layout i)]
  simpa only [flatFirstLimbPointWord,ite_eq_left i.isLt,flatOperandPreparedWindow] using Old i

/-- Exact continuation of the issued second-limb card through all
remaining real sites, with no free re-issue of site zero. -/
theorem mountedToomFlatSecondLimbSites {B : Type} {k : Nat} (hk : 1 < k)
    (s : FlatLaterOperandIssue k (flatSecondLimbIndex hk) (flatOperandFirstPoint (by omega : 0 < k)))
    (stack : ToomRoleStack k) (marks : List Unit) (src ruler : List Bool)
    (right extent : WordHead) (fixed : ToomRawFixed B k)
    (W : FlatLaterPointView s.board ruler.length src 1 0) (Active : s.active = true)
    (Phase : s.phase = .scan (fixedCarryZero (flatLaterOperandRate (flatSecondLimbIndex hk)
      (flatOperandFirstPoint (by omega : 0 < k))))) :
    let j := flatSecondLimbIndex hk
    let i := flatOperandFirstPoint (by omega : 0 < k)
    let q := toomPointWidth ruler.length k
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    ∃ (out : FlatOperandBitState k),
      ChargedSegment flatLaterSitesTick (⟨.pass i s.phase,s.board⟩ : FlatLaterSites k j) ⟨.site n,out⟩
        [] (4*q+5+(n.val-1)*(4*q+6)) ∧
      ChargedSegment (toomFlatTick (by omega : 0 < k))
        (flatSecondLimbSignedEntry hk s.board.layout stack marks src ruler right extent fixed)
        (flatFirstOperandRef s.board.layout stack marks (flatSecondSitesHold ruler right extent fixed) fixed.parking
          (flatLaterPrefixSite ruler.length src j n (flatSecondSitesPorts ruler src)))
        [] (2*q+3+(n.val-1)*(2*q+4)) ∧
      FlatLaterPointView out ruler.length src 1 n.val ∧ FlatLaterSitesPreserved s.board out := by
  intro j i q n
  let hold := flatSecondSitesHold ruler right extent fixed
  let ports := flatSecondSitesPorts ruler src
  obtain ⟨t,B,R,T,K⟩ := flatLaterSitesIssuedReturn (by omega : 0 < k) ruler.length src
    j i s stack marks hold fixed.parking ports W Active Phase
  let m : Fin (toomPointCount k+1) := ⟨1,by unfold toomPointCount; omega⟩
  obtain ⟨out,S,U,V,J⟩ := mountedToomFlatLaterSitesSuffix (by omega : 0 < k) ruler.length src
    j t.board stack marks hold fixed.parking ports m T
  have Lay := K.layout
  rw [Lay] at U
  rw [flatSecondPrefixIssueRef hk] at R
  exact ⟨out,B.join S,R.join U,V,laterPresTrans (laterPresOne K) J⟩

end PrimeFieldTapeLedger.ReducedAddTape
