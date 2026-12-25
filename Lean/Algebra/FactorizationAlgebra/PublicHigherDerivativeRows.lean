import FactorizationAlgebra.PublicHigherStride

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeRows

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed Transfer Loan packets frameWord transferTick transferCost takeLoan)
open PublicHigherDerivativeGuard (Scanner scanTick derivativeSeen)
open PublicPackedRangeGate (seenScan seenScan_correct)
open ConductorLiveAccumulation (Layout Product productTick productCost)

inductive FlipMode where
  | forward (borrow nonzero : Bool) | back (reload : Bool) | done | bad

structure Flip where
  mode : FlipMode
  advanceIndex : Bool
  modulus : WordHead
  index : WordHead

def Flip.start (advanceIndex : Bool) (p x : WordHead) : Flip :=
  ⟨.forward advanceIndex false,advanceIndex,p,x⟩

/-- In place, compute p - x - advanceIndex. The advance phase reloads
the actual p word on the same rewind if and only if this difference
is zero. With advanceIndex=false, zero is the real residue for the
multiplier and is never replaced. -/
def flipTick (s : Flip) : Flip × List Bool :=
  match s.mode with
  | .forward borrow nz =>
    match s.modulus.rest,s.index.rest with
    | p::ps,x::xs =>
      let y := xor3 p x borrow
      (⟨.forward (borrowOut p x borrow) (nz || y),s.advanceIndex,
        s.modulus.advance p ps,s.index.advance y xs⟩,[])
    | [],[] => ({s with mode := if borrow then .bad else .back (s.advanceIndex && !nz)},[])
    | _,_ => ({s with mode := .bad},[])
  | .back reload =>
    match s.modulus.past,s.index.past with
    | [],_ => ({s with mode := .done},[])
    | p::ps,x::xs =>
      ({s with modulus := ⟨ps,p::s.modulus.rest⟩,
               index := ⟨xs,(if reload then p else x)::s.index.rest⟩},[])
    | _::_,[] => ({s with mode := .bad},[])
  | .done | .bad => (s,[])

private def diffWord : List Bool → List Bool → Bool → List Bool
  | p::ps,x::xs,b => xor3 p x b :: diffWord ps xs (borrowOut p x b)
  | _,_,_ => []

private def diffBorrow : List Bool → List Bool → Bool → Bool
  | p::ps,x::xs,b => diffBorrow ps xs (borrowOut p x b)
  | _,_,b => b

private theorem diffLength (ps xs : List Bool) (h : ps.length=xs.length) (b : Bool) :
    (diffWord ps xs b).length=ps.length := by
  induction ps generalizing xs b with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => simp [diffWord,ih _ (Nat.succ.inj h)]

private theorem diffValue (ps xs : List Bool) (h : ps.length=xs.length) (b : Bool) :
    represented id (diffWord ps xs b)+represented id xs+bitN b =
      represented id ps+2^ps.length*bitN (diffBorrow ps xs b) := by
  induction ps generalizing xs b with
  | nil => cases xs <;> simp_all [diffWord,diffBorrow,represented]
  | cons p ps ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have A := ih xs (Nat.succ.inj h) (borrowOut p x b)
      have B : bitN (xor3 p x b)+bitN x+bitN b=bitN p+2*bitN (borrowOut p x b) := by
        cases p <;> cases x <;> cases b <;> decide
      simp only [diffWord,diffBorrow,represented,id_eq,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
      omega

private theorem flipWalk (ps xs : List Bool) (h : ps.length=xs.length)
    (b v a : Bool) (mp cp : List Bool) :
    execute flipTick ps.length ⟨.forward b v,a,⟨mp,ps⟩,⟨cp,xs⟩⟩ =
      (⟨.forward (diffBorrow ps xs b) (seenScan (diffWord ps xs b) v),a,
        ⟨ps.reverse++mp,[]⟩,⟨(diffWord ps xs b).reverse++cp,[]⟩⟩,[]) := by
  induction ps generalizing xs b v mp cp with
  | nil => cases xs <;> simp_all [execute,diffWord,diffBorrow,seenScan]
  | cons p ps ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [List.length_cons,execute.eq_2]
      simp [flipTick,WordHead.advance,ih xs (Nat.succ.inj h),diffWord,diffBorrow,seenScan,
        List.reverse_cons,List.append_assoc]

private theorem flipBack (ps xs : List Bool) (h : ps.length=xs.length)
    (r a : Bool) (mp cp : List Bool) :
    execute flipTick (ps.length+1) ⟨.back r,a,⟨ps,mp⟩,⟨xs++cp,[]⟩⟩ =
      (⟨.done,a,⟨[],ps.reverse++mp⟩,⟨cp,(if r then ps else xs).reverse⟩⟩,[]) := by
  have K (pr xr : List Bool) :
      execute flipTick (ps.length+1) ⟨.back r,a,⟨ps,pr⟩,⟨xs++cp,xr⟩⟩ =
        (⟨.done,a,⟨[],ps.reverse++pr⟩,⟨cp,(if r then ps else xs).reverse++xr⟩⟩,[]) := by
    induction ps generalizing xs pr xr with
    | nil =>
      cases xs with
      | nil => cases r <;> rfl
      | cons => simp at h
    | cons p ps ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
        rw [List.length_cons,execute.eq_2]
        simp only [flipTick,List.cons_append,List.nil_append,ih xs (Nat.succ.inj h)]
        cases r <;> simp [List.reverse_cons,List.append_assoc]
  simpa using K mp []

private theorem joinRun {S : Type} {step : S→S×List Bool} {s m z : S} {a b : Nat}
    (H : execute step a s=(m,[])) (W : execute step b m=(z,[])) :
    execute step (a+b) s=(z,[]) := by simp [execute_add,H,W]

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length=n := canonicalBits_length n a

def flipCost (w : Nat) := 2*w+2

def nextValue (p x : Nat) (a : Bool) :=
  if a && decide (p-x-bitN a=0) then p else p-x-bitN a

theorem flip_exact (w p x : Nat) (a : Bool) (hfit : p<2^w) (hx : x+bitN a≤p)
    (hist : List Bool) :
    execute flipTick (flipCost w)
      (Flip.start a ⟨[],canonicalBits w p⟩ ⟨hist,canonicalBits w x⟩) =
      (⟨.done,a,⟨[],canonicalBits w p⟩,⟨hist,canonicalBits w (nextValue p x a)⟩⟩,[]) := by
  let ps := canonicalBits w p
  let xs := canonicalBits w x
  let ds := diffWord ps xs a
  let z := p-x-bitN a
  have pL : ps.length=w := canonical_len _ _
  have xL : xs.length=w := canonical_len _ _
  have dL : ds.length=w := by change (diffWord ps xs a).length=w; rw [diffLength _ _ (pL.trans xL.symm),pL]
  have V := diffValue ps xs (pL.trans xL.symm) a
  change represented id ds + represented id xs + bitN a = represented id ps + 2^ps.length * bitN (diffBorrow ps xs a) at V
  rw [readCanonicalBits _ _ (by omega : x<2^w),readCanonicalBits _ _ hfit,pL] at V
  have bd := represented_lt id ds
  rw [dL] at bd
  have B : diffBorrow ps xs a=false := by
    cases E : diffBorrow ps xs a
    · rfl
    · rw [E] at V
      change represented id ds+x+bitN a=p+2^w*1 at V
      omega
  have dV : represented id ds = z := by
    rw [B] at V
    change represented id ds+x+bitN a=p+2^w*0 at V
    dsimp [z]
    omega
  have D : ds=canonicalBits w z := by
    apply sameBits (dL.trans (canonical_len w z).symm)
    rw [dV,readCanonicalBits _ _ (by dsimp [z]; omega)]
  have NZ : (!(seenScan ds false)) = decide (z=0) := by
    have H := seenScan_correct ds false
    rw [dV] at H
    cases E : seenScan ds false
    · simp [(H.mp E).2]
    · have he : z≠0 := by
        intro Z
        have A := H.mpr ⟨rfl,Z⟩
        rw [E] at A
        cases A
      simp [he]
  have W := flipWalk ps xs (pL.trans xL.symm) a false a [] hist
  rw [pL,B,List.append_nil] at W
  let r := a && !(seenScan ds false)
  have S : flipTick ⟨.forward false (seenScan ds false),a,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩ =
      (⟨.back r,a,⟨ps.reverse,[]⟩,⟨ds.reverse++hist,[]⟩⟩,[]) := rfl
  have T := flipBack ps.reverse ds.reverse (by simp [pL,dL]) r a [] hist
  rw [List.length_reverse,pL] at T
  have P := joinRun W (joinRun (single S) T)
  rw [show flipCost w=w+(1+(w+1)) by unfold flipCost; omega]
  have F : (if r then ps.reverse else ds.reverse).reverse = canonicalBits w (nextValue p x a) := by
    have E : r = (a && decide (z=0)) := congrArg (Bool.and a) NZ
    change _ = canonicalBits w (if a && decide (z=0) then p else z)
    simp only [← E]
    cases H : r <;> simp [ps,D]
  simpa only [Flip.start,List.reverse_reverse,List.append_nil,F] using P

theorem residue_face (p i : Nat) (hp : 0<p) :
    nextValue p (p-i%p) false=i%p := by
  have := Nat.mod_lt i hp
  simp [nextValue,bitN]; omega

theorem advance_face (p i : Nat) (hp : 0<p) :
    nextValue p (i%p) true=p-(i+1)%p := by
  have nxt : (i+1)%p=(i%p+1)%p := by
    have a := Nat.add_mod i 1 p
    have b := Nat.add_mod (i%p) 1 p
    rw [Nat.mod_mod] at b
    exact a.trans b.symm
  have H := Nat.mod_lt i hp
  rw [nxt]
  by_cases Z : i%p+1=p
  · have T : p-i%p-1=0 := by omega
    simp [nextValue,bitN,T,Z]
  · have N : p-i%p-1≠0 := by omega
    have hl : i%p+1<p := by omega
    rw [Nat.mod_eq_of_lt hl]
    simp [nextValue,bitN,N]
    omega

/-- The selected scalar bank remains in the same role layout during a
counter sweep. The parked record excludes both moved word heads, the
currently scanned normalized packet, and the original packed input. -/
structure Resident where
  roles : TapeRoles
  tapes : ThreeTapes
  multiplier : WordHead
  left : List Cell
  here : List Cell
  master : WordHead
  output : PackedHead
  raw : WordHead
  degree : WordHead
  leading : WordHead

def park (r : Row) : Resident :=
  ⟨r.frame.roles,r.frame.tapes,r.frame.multiplier,r.frame.left,r.frame.here,r.master,r.output,
    r.fixed.raw,r.fixed.degree,r.fixed.leading⟩

def restore (h : Resident) (src : PackedHead) (p counter : WordHead) : Row :=
  ⟨⟨h.roles,h.tapes,p,h.multiplier,h.left,h.here⟩,h.master,src,h.output,⟨h.raw,h.degree,h.leading,counter⟩⟩

def scanFrom (phase : PublicHigherDerivativeGuard.Phase) (r : Row) : Scanner :=
  ⟨phase,false,r.input,r.frame.modulus,r.fixed.spentExponent⟩

def flipFrom (a : Bool) (r : Row) : Flip :=
  Flip.start a r.frame.modulus r.fixed.spentExponent

def unflip (h : Resident × PackedHead) (f : Flip) : Row :=
  restore h.1 h.2 f.modulus f.index

structure ProductHeld where
  input : PackedHead
  output : PackedHead
  master : WordHead
  raw : WordHead
  degree : WordHead
  leading : WordHead

def productHold (r : Row) : ProductHeld :=
  ⟨r.input,r.output,r.master,r.fixed.raw,r.fixed.degree,r.fixed.leading⟩

def unProduct (h : ProductHeld) (r : CycleFrame) (x : WordHead) : Row :=
  ⟨r,h.master,h.input,h.output,⟨h.raw,h.degree,h.leading,x⟩⟩

inductive State where
  | prior (s : PublicHigherStride.State)
  | booting (original : PackedHead) (a : Scanner) (h : Resident)
  | next (first : Bool) (original : PackedHead) (r : Row)
  | loading (first : Bool) (original : PackedHead) (a : Transfer) (h : Loan)
  | converting (first : Bool) (original : PackedHead) (a : Flip) (h : Resident × PackedHead)
  | multiplying (original : PackedHead) (s : Product) (h : ProductHeld)
  | emitting (original : PackedHead) (a : Transfer) (h : Loan)
  | advancing (original : PackedHead) (a : Flip) (h : Resident × PackedHead)
  | cleaning (original : PackedHead) (a : Scanner) (h : Resident)
  | rewinding (r : Row) (out : PackedHead)
  | regular (r : Row) (out : PackedHead)
  | pure (r : Row) (out : PackedHead)
  | invalid (r : Row) (out : PackedHead)

def enterScan (r : Row) (out : PackedHead) : State :=
  if out.past.isEmpty && out.rest.isEmpty && r.fixed.spentExponent.rest.isEmpty then
    let x := {r with input := r.output,output := out}
    .booting r.input (scanFrom .boot x) (park x)
  else .invalid r out

def enterFlip (a first : Bool) (orig : PackedHead) (r : Row) : State :=
  let f := flipFrom a r
  let h := (park r,r.input)
  if a then .advancing orig f h else .converting first orig f h

def leaveFlip (first : Bool) (orig : PackedHead) (r : Row) : State :=
  if first then enterFlip true false orig r
  else .multiplying orig (Product.start r.frame r.fixed.spentExponent) (productHold r)

def enterEmit (orig : PackedHead) (r : Row) : State :=
  let a := takeLoan .emit r
  .emitting orig a.1 a.2

def doneScanner (a : Scanner) : Option Scanner :=
  match a.phase with
  | .done => some a
  | _ => none

def doneFlip (a : Flip) : Option Flip :=
  match a.mode with
  | .done => some a
  | _ => none

def doneTransfer (a : Transfer) : Option Transfer :=
  match a.phase with
  | .done => some a
  | _ => none

def readyPrior : PublicHigherStride.State → Option (Bool × Row × PackedHead)
  | .regular r out => some (false,r,out)
  | .done r out => some (true,r,out)
  | _ => none

def handoff (v : Bool × Row × PackedHead) : State :=
  if v.1 then .pure v.2.1 v.2.2 else enterScan v.2.1 v.2.2

def leaveClean (orig : PackedHead) (a : Scanner) (h : Resident) : State :=
  let x := restore h a.packed a.modulus a.counter
  .rewinding {x with input := orig,output := x.input} x.output

/-- Only the old regular branch enters this clock. The retired exponent
head's blank suffix is the reflected index. Its actual older contents
remain untouched and are present after the final paid cleanup. -/
def tick : State → State × List Bool
  | .prior s =>
    match readyPrior s with
    | some v => (handoff v,[])
    | none => let a := PublicHigherStride.tick s; (.prior a.1,a.2)
  | .booting orig a h =>
    match a.phase with
    | .next => (.next true orig (restore h a.packed a.modulus a.counter),[])
    | _ => let t := scanTick a; (.booting orig t.1 h,t.2)
  | .next first orig r =>
    match r.input.rest with
    | [] =>
      if first then (.invalid r r.output,[])
      else (.cleaning orig (scanFrom .next r) (park r),[])
    | _::_ => let a := takeLoan .load r; (.loading first orig a.1 a.2,[])
  | .loading first orig a h =>
    match doneTransfer a with
    | some a => (enterFlip false first orig (PublicHigherNormalizeRows.release a h),[])
    | none => let t := transferTick a; (.loading first orig t.1 h,t.2)
  | .converting first orig a h =>
    match doneFlip a with
    | some a => (leaveFlip first orig (unflip h a),[])
    | none => let t := flipTick a; (.converting first orig t.1 h,t.2)
  | .multiplying orig (.done r x) h => (enterEmit orig (unProduct h r x),[])
  | .multiplying orig s h => let t := productTick s; (.multiplying orig t.1 h,t.2)
  | .emitting orig a h =>
    match doneTransfer a with
    | some a => (enterFlip true false orig (PublicHigherNormalizeRows.release a h),[])
    | none => let t := transferTick a; (.emitting orig t.1 h,t.2)
  | .advancing orig a h =>
    match doneFlip a with
    | some a => (.next false orig (unflip h a),[])
    | none => let t := flipTick a; (.advancing orig t.1 h,t.2)
  | .cleaning orig a h =>
    match doneScanner a with
    | some a => (leaveClean orig a h,[])
    | none => let t := scanTick a; (.cleaning orig t.1 h,t.2)
  | .rewinding r out =>
    match out.past with
    | [] => (.regular r out,[])
    | c::cs => (.rewinding r ⟨cs,c::out.rest⟩,[])
  | s@(.regular _ _) | s@(.pure _ _) | s@(.invalid _ _) => (s,[])

def fromRaw (p : Nat) (src : List Bool) : State := .prior (PublicHigherStride.fromRaw p src)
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


theorem throughPrior (s z : PublicHigherStride.State) (v : Bool × Row × PackedHead)
    (out : List Bool) (t : Nat) (H : ChargedSegment PublicHigherStride.tick s z out t)
    (D : readyPrior z=some v) :
    ChargedSegment tick (.prior s) (handoff v) out (t+1) := by
  apply reaches PublicHigherStride.tick tick readyPrior State.prior handoff
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    cases s <;> simp only [readyPrior,reduceCtorEq] at h
    all_goals rfl

private theorem loadPhase (first : Bool) (orig : PackedHead) (h : Loan) (a z : Transfer) (t : Nat)
    (H : execute transferTick t a=(z,[])) (D : z.phase=.done) :
    ChargedSegment tick (.loading first orig a h)
      (enterFlip false first orig (PublicHigherNormalizeRows.release z h)) [] (t+1) := by
  have E : doneTransfer z=some z := by simp [doneTransfer,D]
  apply reaches transferTick tick doneTransfer (fun a => .loading first orig a h)
    (fun z => enterFlip false first orig (PublicHigherNormalizeRows.release z h))
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.phase=.done := by cases H : s.phase <;> simp only [doneTransfer,H,reduceCtorEq] at h; rfl
    simp [transferTick,d]

private theorem emitPhase (orig : PackedHead) (h : Loan) (a z : Transfer) (t : Nat)
    (H : execute transferTick t a=(z,[])) (D : z.phase=.done) :
    ChargedSegment tick (.emitting orig a h)
      (enterFlip true false orig (PublicHigherNormalizeRows.release z h)) [] (t+1) := by
  have E : doneTransfer z=some z := by simp [doneTransfer,D]
  apply reaches transferTick tick doneTransfer (fun a => .emitting orig a h)
    (fun z => enterFlip true false orig (PublicHigherNormalizeRows.release z h))
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.phase=.done := by cases H : s.phase <;> simp only [doneTransfer,H,reduceCtorEq] at h; rfl
    simp [transferTick,d]

private theorem flipPhase (advance first : Bool) (orig : PackedHead) (h : Resident × PackedHead)
    (a z : Flip) (t : Nat) (H : execute flipTick t a=(z,[])) (D : z.mode=.done) :
    ChargedSegment tick
      (if advance then .advancing orig a h else .converting first orig a h)
      (if advance then .next false orig (unflip h z) else leaveFlip first orig (unflip h z)) [] (t+1) := by
  let before := fun a => if advance then State.advancing orig a h else State.converting first orig a h
  let after := fun a => if advance then State.next false orig (unflip h a) else leaveFlip first orig (unflip h a)
  have E : doneFlip z=some z := by simp [doneFlip,D]
  apply reaches flipTick tick doneFlip before after
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    cases advance <;> simp only [before,Bool.false_eq_true,ite_false,ite_true,tick,h]
  · intro s v h
    cases advance <;> simp only [before,after,Bool.false_eq_true,ite_false,ite_true,tick,h]
  · intro s v h
    have d : s.mode=.done := by cases H : s.mode <;> simp only [doneFlip,H,reduceCtorEq] at h; rfl
    simp [flipTick,d]

private theorem cleanPhase (orig : PackedHead) (h : Resident) (a z : Scanner) (t : Nat)
    (H : execute scanTick t a=(z,[])) (D : z.phase=.done) :
    ChargedSegment tick (.cleaning orig a h) (leaveClean orig z h) [] (t+1) := by
  have E : doneScanner z=some z := by simp [doneScanner,D]
  apply reaches scanTick tick doneScanner (fun a => .cleaning orig a h) (fun z => leaveClean orig z h)
    _ _ _ _ _ _ _ _ ⟨t,Nat.le_refl _,H⟩ E
  · intro s h
    simp only [tick,h]
  · intro s v h
    simp only [tick,h]
  · intro s v h
    have d : s.phase=.done := by cases H : s.phase <;> simp only [doneScanner,H,reduceCtorEq] at h; rfl
    simp [scanTick,d]

private def productDone : Product → Option (CycleFrame × WordHead)
  | .done r x => some (r,x)
  | _ => none

private theorem productPhase (orig : PackedHead) (h : ProductHeld) (a : Product)
    (r : CycleFrame) (x : WordHead) (t : Nat)
    (H : ChargedSegment productTick a (.done r x) [] t) :
    ChargedSegment tick (.multiplying orig a h) (enterEmit orig (unProduct h r x)) [] (t+1) := by
  apply reaches productTick tick productDone (fun a => .multiplying orig a h)
    (fun v => enterEmit orig (unProduct h v.1 v.2)) _ _ _ _ _ _ _ _ H rfl
  · intro s e
    cases s <;> simp only [productDone,reduceCtorEq] at e
    all_goals rfl
  · intro s v e
    cases s <;> simp only [productDone,reduceCtorEq,Option.some.injEq] at e
    rw [← e]
    rfl
  · intro s v e
    cases s <;> simp only [productDone,reduceCtorEq] at e
    rfl

private theorem bootWalk (orig : PackedHead) (h : Resident) (pk : PackedHead)
    (ps seen hist : List Bool) :
    execute tick (ps.length+1) (.booting orig ⟨.boot,false,pk,⟨seen,ps⟩,⟨hist,[]⟩⟩ h) =
      (.booting orig ⟨.back false,false,pk,⟨ps.reverse++seen,[]⟩,⟨ps.reverse++hist,[]⟩⟩ h,[]) := by
  induction ps generalizing seen hist with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,scanTick,WordHead.advance,ih,List.reverse_cons,List.append_assoc]

private theorem bootBack (orig : PackedHead) (h : Resident) (pk : PackedHead)
    (ps hist pr cr : List Bool) :
    execute tick (ps.length+2) (.booting orig ⟨.back false,false,pk,⟨ps,pr⟩,⟨ps++hist,cr⟩⟩ h) =
      (.next true orig (restore h pk ⟨[],ps.reverse++pr⟩ ⟨hist,ps.reverse++cr⟩),[]) := by
  induction ps generalizing pr cr with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,scanTick,ih,List.reverse_cons,List.append_assoc]

private theorem bootExact (orig : PackedHead) (r : Row) (ps hist : List Bool)
    (P : r.frame.modulus=⟨[],ps⟩) (C : r.fixed.spentExponent=⟨hist,[]⟩) :
    ChargedSegment tick (.booting orig (scanFrom .boot r) (park r))
      (.next true orig {r with fixed := {r.fixed with spentExponent := ⟨hist,ps⟩}}) []
      (2*ps.length+3) := by
  have W := bootWalk orig (park r) r.input ps [] hist
  simp only [List.append_nil] at W
  have B := bootBack orig (park r) r.input ps.reverse hist [] []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have E : restore (park r) r.input ⟨[],ps⟩ ⟨hist,ps⟩ =
      {r with fixed := {r.fixed with spentExponent := ⟨hist,ps⟩}} := by
    rw [← P]
    cases r
    rfl
  rw [E] at B
  unfold scanFrom
  rw [P,C]
  exact ⟨(ps.length+1)+(ps.length+2),by omega,joinRun W B⟩

private theorem flipResident (advance first : Bool) (orig : PackedHead) (r : Row)
    (w p x : Nat) (hist : List Bool) (hp : p<2^w) (hx : x+bitN advance≤p)
    (P : r.frame.modulus=⟨[],canonicalBits w p⟩)
    (X : r.fixed.spentExponent=⟨hist,canonicalBits w x⟩) :
    let u := {r with fixed := {r.fixed with spentExponent := ⟨hist,canonicalBits w (nextValue p x advance)⟩}}
    ChargedSegment tick (enterFlip advance first orig r)
      (if advance then .next false orig u else leaveFlip first orig u) [] (flipCost w+1) := by
  let z : Flip := ⟨.done,advance,⟨[],canonicalBits w p⟩,⟨hist,canonicalBits w (nextValue p x advance)⟩⟩
  have H : execute flipTick (flipCost w) (flipFrom advance r)=(z,[]) := by
    rw [flipFrom,P,X]
    exact flip_exact w p x advance hp hx hist
  have E : unflip (park r,r.input) z =
      {r with fixed := {r.fixed with spentExponent := z.index}} := by
    have K : z.modulus=r.frame.modulus := P.symm
    rw [unflip,K]
    cases r
    rfl
  have S := flipPhase advance first orig (park r,r.input) (flipFrom advance r) z _ H rfl
  rw [E] at S
  exact S

open PublicNonmonicLinearOutput (parked same_frame)
open PublicHigherNormalizeRows (load_exact emit_exact)

def mountedRow (l : Layout) (w p old : Nat) (master : WordHead) (f : Fixed)
    (src out : PackedHead) (hist : List Bool) (x : Nat) : Row :=
  ⟨l.frame w p old [],master,src,out,{f with spentExponent := ⟨hist,canonicalBits w x⟩}⟩

private theorem loadWord (first : Bool) (orig : PackedHead) (l : Layout) (w p old a x : Nat)
    (master : WordHead) (f : Fixed) (hist : List Bool) (ps rs os : List PackedCell) :
    let r := mountedRow l w p old master f ⟨ps,packet (canonicalBits w a)++rs⟩ ⟨os,[]⟩ hist x
    let u := mountedRow l w p a master f ⟨(packet (canonicalBits w a)).reverse++ps,rs⟩ ⟨os,[]⟩ hist x
    ChargedSegment tick (.next first orig r) (enterFlip false first orig u) [] (1+(transferCost w+1)) := by
  let bs := canonicalBits w a
  let r := mountedRow l w p old master f ⟨ps,packet bs++rs⟩ ⟨os,[]⟩ hist x
  let u := mountedRow l w p a master f ⟨(packet bs).reverse++ps,rs⟩ ⟨os,[]⟩ hist x
  let L : Loan := ⟨parked r.frame,master,r.fixed⟩
  let a : Transfer := ⟨.forward .load,⟨l.accPast,canonicalBits w old⟩,r.input,r.output,[.start]⟩
  let c : Transfer := ⟨.done,⟨l.accPast,bs⟩,u.input,u.output,[.start]⟩
  have E : takeLoan .load r=(a,L) := by
    simp [a,L,r,takeLoan,mountedRow,Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]
  have H : tick (.next first orig r)=(.loading first orig a L,[]) := by
    have H' : tick (.next first orig r)=(.loading first orig (takeLoan .load r).1 (takeLoan .load r).2,[]) := by
      cases B : bs <;> simp [tick,r,mountedRow,B,packet]
    rw [E] at H'
    exact H'
  have S : execute transferTick (transferCost w) a=(c,[]) := by
    have W := load_exact a bs (canonicalBits w old) l.accPast ps rs (by simp [bs,canonical_len])
    simpa only [a,c,r,u,bs,mountedRow,canonical_len] using W
  have Z : PublicHigherNormalizeRows.release c L=u := by
    simp only [PublicHigherNormalizeRows.release,c,L,r,u,mountedRow]
    rw [show bs=canonicalBits w _ from rfl,frameWord]
  have start : ChargedSegment tick (.next first orig r) (.loading first orig a L) [] 1 :=
    ⟨1,Nat.le_refl _,single H⟩
  have step := loadPhase first orig L a c _ S rfl
  rw [Z] at step
  exact start.join step

private theorem emitWord (orig : PackedHead) (l : Layout) (w p old x : Nat)
    (master : WordHead) (f : Fixed) (hist : List Bool) (src : PackedHead) (os : List PackedCell) :
    let r := mountedRow l w p old master f src ⟨os,[]⟩ hist x
    let u := mountedRow l w p old master f src ⟨(packet (canonicalBits w old)).reverse++os,[]⟩ hist x
    ChargedSegment tick (enterEmit orig r) (enterFlip true false orig u) [] (transferCost w+1) := by
  let r := mountedRow l w p old master f src ⟨os,[]⟩ hist x
  let u := mountedRow l w p old master f src ⟨(packet (canonicalBits w old)).reverse++os,[]⟩ hist x
  let L : Loan := ⟨parked r.frame,master,r.fixed⟩
  let a : Transfer := ⟨.forward .emit,⟨l.accPast,canonicalBits w old⟩,r.input,r.output,[.start]⟩
  let c : Transfer := ⟨.done,⟨l.accPast,canonicalBits w old⟩,u.input,u.output,[.start]⟩
  have E : enterEmit orig r=.emitting orig a L := by
    simp [enterEmit,takeLoan,a,L,r,mountedRow,Layout.frame,cycleFrameAt,select_issue,encoded_left,canonicalBits]
  have S : execute transferTick (transferCost w) a=(c,[]) := by
    have W := emit_exact a (canonicalBits w old) l.accPast os
    simpa only [a,c,r,u,mountedRow,canonical_len] using W
  have Z : PublicHigherNormalizeRows.release c L=u := by simp [PublicHigherNormalizeRows.release,c,L,r,u,mountedRow,frameWord]
  have step := emitPhase orig L a c _ S rfl
  rw [Z,← E] at step
  exact step

private theorem toResidue (first : Bool) (orig : PackedHead) (l : Layout) (w p old i : Nat)
    (master : WordHead) (f : Fixed) (src out : PackedHead) (hist : List Bool) (hp : 0<p) (fit : p<2^w) :
    ChargedSegment tick (enterFlip false first orig (mountedRow l w p old master f src out hist (p-i%p)))
      (leaveFlip first orig (mountedRow l w p old master f src out hist (i%p))) [] (flipCost w+1) := by
  let r := mountedRow l w p old master f src out hist (p-i%p)
  have W := flipResident false first orig r w p (p-i%p) hist fit
    (by simp [bitN]) (PublicNonmonicNormalizedLower.liveModulus l w p old []) rfl
  have E := residue_face p i hp
  simpa only [r,mountedRow,E,Bool.false_eq_true,ite_false] using W

private theorem toNext (orig : PackedHead) (l : Layout) (w p old i : Nat)
    (master : WordHead) (f : Fixed) (src out : PackedHead) (hist : List Bool) (hp : 0<p) (fit : p<2^w) :
    ChargedSegment tick (enterFlip true false orig (mountedRow l w p old master f src out hist (i%p)))
      (.next false orig (mountedRow l w p old master f src out hist (p-(i+1)%p))) [] (flipCost w+1) := by
  let r := mountedRow l w p old master f src out hist (i%p)
  have hi := Nat.mod_lt i hp
  have W := flipResident true false orig r w p (i%p) hist fit
    (by simp only [bitN,ite_true]; omega) (PublicNonmonicNormalizedLower.liveModulus l w p old []) rfl
  have E := advance_face p i hp
  simpa only [r,mountedRow,E,ite_true] using W

def skipCost (w : Nat) := (1+(transferCost w+1))+2*(flipCost w+1)

theorem skip_constant (orig : PackedHead) (l : Layout) (w p old a : Nat)
    (master : WordHead) (f : Fixed) (hist : List Bool) (ps rs os : List PackedCell)
    (hp : 1<p) (fit : p<2^w) :
    let bs := canonicalBits w a
    ChargedSegment tick
      (.next true orig (mountedRow l w p old master f ⟨ps,packet bs++rs⟩ ⟨os,[]⟩ hist p))
      (.next false orig (mountedRow l w p a master f ⟨(packet bs).reverse++ps,rs⟩ ⟨os,[]⟩ hist (p-1)))
        [] (skipCost w) := by
  let rs' : PackedHead := ⟨(packet (canonicalBits w a)).reverse++ps,rs⟩
  have L := loadWord true orig l w p old a p master f hist ps rs os
  have C := toResidue true orig l w p a 0 master f rs' ⟨os,[]⟩ hist (by omega) fit
  have A := toNext orig l w p a 0 master f rs' ⟨os,[]⟩ hist (by omega) fit
  simp only [Nat.zero_mod,Nat.sub_zero,leaveFlip,ite_true] at C
  simp only [Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt hp] at A
  simpa only [List.nil_append,skipCost,rs',Nat.two_mul,Nat.add_assoc] using (L.join C).join A

def rowCost (w : Nat) := (1+(transferCost w+1))+(flipCost w+1)+
  (productCost w+1)+(transferCost w+1)+(flipCost w+1)

theorem derivative_row (orig : PackedHead) (l : Layout) (w p old a i : Nat)
    (master : WordHead) (f : Fixed) (hist : List Bool) (ps rs os : List PackedCell)
    (hp : 0<p) (fit : p<2^w) (ha : a<p) :
    let bs := canonicalBits w a
    let d := (a*(i%p))%p
    ∃ t : Layout,
      ChargedSegment tick
        (.next false orig (mountedRow l w p old master f ⟨ps,packet bs++rs⟩ ⟨os,[]⟩ hist (p-i%p)))
        (.next false orig (mountedRow t w p d master f ⟨(packet bs).reverse++ps,rs⟩
          ⟨(packet (canonicalBits w d)).reverse++os,[]⟩ hist (p-(i+1)%p))) [] (rowCost w) := by
  let bs := canonicalBits w a
  let src : PackedHead := ⟨(packet bs).reverse++ps,rs⟩
  let d := (a*(i%p))%p
  let factor : WordHead := ⟨hist,canonicalBits w (i%p)⟩
  have L := loadWord false orig l w p old a (p-i%p) master f hist ps rs os
  have C := toResidue false orig l w p a i master f src ⟨os,[]⟩ hist hp fit
  obtain ⟨t,_,_,Prod⟩ := ConductorLiveAccumulation.product_reuses l w p a (i%p) [] factor fit ha
    (Nat.mod_lt i hp) rfl
  let h := productHold (mountedRow l w p a master f src ⟨os,[]⟩ hist (i%p))
  have M := productPhase orig h _ (t.frame w p d []) factor _ Prod
  have E := emitWord orig t w p d (i%p) master f hist src os
  have A := toNext orig t w p d i master f src ⟨(packet (canonicalBits w d)).reverse++os,[]⟩ hist hp fit
  have Ch :
      leaveFlip false orig (mountedRow l w p a master f src ⟨os,[]⟩ hist (i%p)) =
        .multiplying orig (Product.start (l.frame w p a []) factor) h := rfl
  rw [Ch] at C
  have Em : unProduct h (t.frame w p d []) factor=mountedRow t w p d master f src ⟨os,[]⟩ hist (i%p) := by
    cases f
    rfl
  rw [Em] at M
  refine ⟨t,?_⟩
  simpa only [List.nil_append,rowCost,src,bs,d] using ((((L.join C).join M).join E).join A)

def products (p : Nat) : Nat → List Nat → List Nat
  | _,[] => []
  | i,a::as => (a*(i%p))%p :: products p (i+1) as

theorem derivative_stream (orig : PackedHead) (l : Layout) (w p old i : Nat)
    (master : WordHead) (f : Fixed) (hist : List Bool) (ps rs os : List PackedCell)
    (xs : List Nat) (hp : 0<p) (fit : p<2^w) (hx : ∀ a ∈ xs, a<p) :
    ∃ t : Layout, ∃ d : Nat,
      ChargedSegment tick
        (.next false orig (mountedRow l w p old master f ⟨ps,packets w xs++rs⟩ ⟨os,[]⟩ hist (p-i%p)))
        (.next false orig (mountedRow t w p d master f ⟨(packets w xs).reverse++ps,rs⟩
          ⟨(packets w (products p i xs)).reverse++os,[]⟩ hist (p-(i+xs.length)%p)))
        [] (xs.length*rowCost w) := by
  induction xs generalizing l old i ps os with
  | nil => exact ⟨l,old,0,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,T⟩ := derivative_row orig l w p old a i master f hist ps (packets w xs++rs) os hp fit (hx a (by simp))
    let d := (a*(i%p))%p
    obtain ⟨v,z,W⟩ := ih u d (i+1) ((packet (canonicalBits w a)).reverse++ps)
      ((packet (canonicalBits w d)).reverse++os) (fun b hb => hx b (by simp [hb]))
    refine ⟨v,z,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*rowCost w)]
    simpa [products,packets,d,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using T.join W

private theorem rewind_output (r : Row) (l u : List PackedCell) :
    execute tick (l.length+1) (.rewinding r ⟨l,u⟩) = (.regular r ⟨[],l.reverse++u⟩,[]) := by
  induction l generalizing u with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [tick,ih,List.reverse_cons,List.append_assoc]

def finishCost (w src out : Nat) := (1+(2*w+4+src+1))+(out+1)

/-- The normalized source and the shorter derivative packet are separately
rewound. The counter occupies only the blank suffix of the old exponent
tape during the run, and its original contents and head return exactly. -/
theorem sealRows (orig : PackedHead) (l : Layout) (w p old x : Nat) (master : WordHead) (f : Fixed)
    (hist : List Bool) (ps os : List PackedCell) :
    let start := mountedRow l w p old master f ⟨ps,[]⟩ ⟨os,[]⟩ hist x
    let final : Row := ⟨l.frame w p old [],master,orig,⟨[],ps.reverse⟩,
      {f with spentExponent := ⟨hist,[]⟩}⟩
    ChargedSegment tick (.next false orig start) (.regular final ⟨[],os.reverse⟩) []
      (finishCost w ps.length os.length) := by
  let r := mountedRow l w p old master f ⟨ps,[]⟩ ⟨os,[]⟩ hist x
  let final : Row := ⟨l.frame w p old [],master,orig,⟨[],ps.reverse⟩,
      {f with spentExponent := ⟨hist,[]⟩}⟩
  let a := scanFrom .next r
  let b : Scanner := ⟨.done,false,⟨[],ps.reverse⟩,r.frame.modulus,⟨hist,[]⟩⟩
  have E := PublicHigherDerivativeGuard.cleanCounter (canonicalBits w p) (canonicalBits w x)
    hist (by rw [canonical_len,canonical_len]) ps false
  rw [canonical_len] at E
  have W : execute scanTick (2*w+4+ps.length) a=(b,[]) := by
    simp only [a,b,scanFrom,r,mountedRow,PublicNonmonicNormalizedLower.liveModulus]
    exact E
  have H := cleanPhase orig (park r) a b _ W rfl
  have Z : leaveClean orig b (park r)=.rewinding final ⟨os,[]⟩ := by cases f; rfl
  rw [Z] at H
  have L : ChargedSegment tick (.next false orig r) (.cleaning orig a (park r)) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have R : ChargedSegment tick (.rewinding final ⟨os,[]⟩) (.regular final ⟨[],os.reverse⟩) []
      (os.length+1) := ⟨_,Nat.le_refl _,by simpa using rewind_output final os []⟩
  simpa only [finishCost,List.nil_append] using (L.join H).join R

section Algebra

open Polynomial
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly)
variable {p : Nat} [Fact p.Prime]

def coefficients : Nat → List (ZMod p) → List (ZMod p)
  | _,[] => []
  | i,a::as => a*(i : ZMod p) :: coefficients (i+1) as

private theorem valProducts (i : Nat) (xs : List (ZMod p)) :
    products p i (xs.map ZMod.val) = (coefficients i xs).map ZMod.val := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih =>
    have H : ((a.val*(i%p))%p : Nat) = (a*(i : ZMod p)).val := by
      have N := ZMod.val_natCast_of_lt (Nat.mod_lt (a.val*(i%p)) (Fact.out : p.Prime).pos)
      have T : (((a.val*(i%p))%p : Nat) : ZMod p) = a*(i : ZMod p) := by
        rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_mod]
      rw [T] at N
      exact N.symm
    simp [products,coefficients,H,ih]

private theorem coeffAt (i j : Nat) (xs : List (ZMod p)) :
    (coefficients i xs)[j]?.getD 0 = xs[j]?.getD 0 * ((i+j : Nat) : ZMod p) := by
  induction xs generalizing i j with
  | nil => simp [coefficients]
  | cons a xs ih =>
    cases j with
    | zero => simp [coefficients]
    | succ j =>
      simp only [coefficients,List.getElem?_cons_succ]
      rw [ih,show i+1+j=i+(j+1) by omega]

/-- The equal-width padded field words, including any terminal zeros, are
exactly the coefficients of the formal derivative in low-first order. -/
theorem coefficients_exact (xs : List (ZMod p)) :
    ofDense (coefficients 1 xs.tail)=(ofDense xs).derivative := by
  ext j
  rw [coeff_derivative]
  change (coefficients 1 xs.tail)[j]?.getD 0 = xs[j+1]?.getD 0 * ((j : ZMod p)+1)
  rw [coeffAt]
  cases xs with
  | nil => simp
  | cons a xs =>
    simp only [List.tail_cons,List.getElem?_cons_succ]
    rw [Nat.add_comm 1 j,Nat.cast_add,Nat.cast_one]

private theorem mountedPackets (xs : List (ZMod p)) :
    packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) = paddedCoefficients xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) c.val) ++
      packets (PublicNonmonicPowerIngress.mountedWidth p) (xs.map ZMod.val) =
      packet (rawWord c++[false])++paddedCoefficients xs
    rw [← PublicNonmonicPowerIngress.padded_word c,ih]

theorem products_coefficients_packet (xs : List (ZMod p)) :
    packets (PublicNonmonicPowerIngress.mountedWidth p) (products p 1 (xs.map ZMod.val)) =
      paddedCoefficients (coefficients 1 xs) := by
  rw [valProducts,mountedPackets]

end Algebra

def scanBudget (w inputLength n outputLength : Nat) :=
  (2*w+3)+skipCost w+n*rowCost w+finishCost w inputLength outputLength

def stageBudget (w inputLength n outputLength : Nat) :=
  1+scanBudget w inputLength n outputLength

/-- Run the real derivative-row producer from its already mounted inlet.
This is the same pass used after the raw guard; only the inlet differs. -/
theorem mounted_from_enterScan (l : Layout) (w p old a : Nat)
    (master : WordHead) (f : Fixed) (orig : PackedHead) (hist : List Bool) (xs : List Nat)
    (hp : 1<p) (fit : p<2^w) (hx : ∀ c ∈ xs, c<p) (hf : f.spentExponent=⟨hist,[]⟩) :
    let op := packets w (products p 1 xs)
    ∃ t : Layout, ∃ d : Nat,
      ChargedSegment tick (enterScan ⟨l.frame w p old [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ ⟨[],[]⟩)
        (.regular ⟨t.frame w p d [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ ⟨[],op⟩)
        [] (scanBudget w (packets w (a::xs)).length xs.length op.length) := by
  let src : PackedHead := ⟨[],packets w (a::xs)⟩
  let op := packets w (products p 1 xs)
  let r : Row := ⟨l.frame w p old [],master,orig,src,f⟩
  let boot : Row := ⟨l.frame w p old [],master,src,⟨[],[]⟩,f⟩
  have H' : enterScan r ⟨[],[]⟩ = .booting orig (scanFrom .boot boot) (park boot) := by
    simp [enterScan,r,boot,hf]
  have B := bootExact orig boot (canonicalBits w p) hist
    (PublicNonmonicNormalizedLower.liveModulus l w p old []) hf
  rw [canonical_len] at B
  have Skip := skip_constant orig l w p old a master f hist [] (packets w xs) [] hp fit
  have S : src.rest=packet (canonicalBits w a)++packets w xs := rfl
  have I : 1%p=1 := Nat.mod_eq_of_lt hp
  obtain ⟨t,d,K⟩ := derivative_stream orig l w p a 1 master f hist (packet (canonicalBits w a)).reverse [] [] xs
    (by omega) fit hx
  simp only [I,List.append_nil] at K
  let after := (packets w xs).reverse++(packet (canonicalBits w a)).reverse
  have A : after=(packets w (a::xs)).reverse := by simp [after,packets,List.reverse_append]
  have End := sealRows orig t w p d (p-(1+xs.length)%p) master f hist after (op.reverse)
  rw [A,List.length_reverse,List.reverse_reverse,List.length_reverse,List.reverse_reverse] at End
  have final : ({f with spentExponent := ⟨hist,[]⟩} : Fixed) = f := by
    rw [← hf]
  rw [final] at End
  refine ⟨t,d,?_⟩
  have B' : ChargedSegment tick (.booting orig (scanFrom .boot boot) (park boot))
      (.next true orig (mountedRow l w p old master f ⟨[],packet (canonicalBits w a)++packets w xs⟩ ⟨[],[]⟩ hist p))
      [] (2*w+3) := by
    simpa only [boot,mountedRow,src,packets,List.flatMap_cons] using B
  have K' : ChargedSegment tick
      (.next false orig (mountedRow l w p a master f ⟨(packet (canonicalBits w a)).reverse,packets w xs⟩ ⟨[],[]⟩ hist (p-1)))
      (.next false orig (mountedRow t w p d master f ⟨after,[]⟩ ⟨op.reverse,[]⟩ hist (p-(1+xs.length)%p))) []
      (xs.length*rowCost w) := K
  simp only [List.append_nil] at Skip
  rw [A] at K'
  have M := ((B'.join Skip).join K').join End
  simpa only [← H',r,src,op,scanBudget,List.nil_append,Nat.add_assoc] using M

/-- A complete derivative pass on the actual regular route, with the
original raw polynomial/normalization heads and retired exponent history
returned intact. The proof-only numerals specify contents, not runtime
construction. -/
theorem mounted_regular (s : PublicHigherStride.State) (l : Layout) (w p old a : Nat)
    (master : WordHead) (f : Fixed) (orig : PackedHead) (hist : List Bool) (xs : List Nat)
    (events : List Bool) (time : Nat) (hp : 1<p) (fit : p<2^w) (hx : ∀ c ∈ xs, c<p)
    (hf : f.spentExponent=⟨hist,[]⟩)
    (prev : ChargedSegment PublicHigherStride.tick s
      (.regular ⟨l.frame w p old [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ ⟨[],[]⟩) events time) :
    let op := packets w (products p 1 xs)
    ∃ t : Layout, ∃ d : Nat,
      ChargedSegment tick (.prior s)
        (.regular ⟨t.frame w p d [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ ⟨[],op⟩)
        events (time+stageBudget w (packets w (a::xs)).length xs.length op.length) := by
  let src : PackedHead := ⟨[],packets w (a::xs)⟩
  let op := packets w (products p 1 xs)
  let r : Row := ⟨l.frame w p old [],master,orig,src,f⟩
  have H := throughPrior s (.regular r ⟨[],[]⟩) (false,r,⟨[],[]⟩) events time prev rfl
  obtain ⟨t,d,A⟩ := mounted_from_enterScan l w p old a master f orig hist xs hp fit hx hf
  exact ⟨t,d,by simpa only [handoff,Bool.false_eq_true,ite_false,r,src,stageBudget,
    List.append_nil,Nat.add_assoc] using H.join A⟩

/-- A genuine pth-power stride result forwards the actual existing
physical output without opening the retired exponent scratch. -/
theorem preserve_pure (s : PublicHigherStride.State) (r : Row) (out : PackedHead)
    (events : List Bool) (time : Nat)
    (H : ChargedSegment PublicHigherStride.tick s (.done r out) events time) :
    ChargedSegment tick (.prior s) (.pure r out) events (time+1) :=
  throughPrior s (.done r out) (true,r,out) events time H rfl

section Raw

open Polynomial
open PublicHigherNormalizeRows (packetResult rowBudget fixedRaw)
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly)
variable {p : Nat} [Fact p.Prime]

def derivativeCoeffs (pre : List (ZMod p)) (b : ZMod p) : List (ZMod p) :=
  coefficients 1 (normalizedCoeffs pre b).tail

def derivativePacket (pre : List (ZMod p)) (b : ZMod p) : List PackedCell :=
  paddedCoefficients (derivativeCoeffs pre b)

/-- The literal fixed-width word emitted by the derivative stream is
the named derivative packet, including its high zero records. -/
theorem products_packet (pre : List (ZMod p)) (b : ZMod p) :
    packets (PublicNonmonicPowerIngress.mountedWidth p)
      (products p 1 ((normalizedCoeffs pre b).map ZMod.val).tail) = derivativePacket pre b := by
  rw [← List.map_tail,products_coefficients_packet]
  rfl

def rawBudget (pre : List (ZMod p)) (b : ZMod p) (e : List Bool) :=
  (PublicHigherDerivativeGuard.budget pre b e+1)+
    stageBudget (PublicNonmonicPowerIngress.mountedWidth p) (packetResult pre b).length
      (pre.length) (derivativePacket pre b).length

theorem derivative_packet_exact (pre : List (ZMod p)) (b : ZMod p) :
    ofDense (derivativeCoeffs pre b)=(ofDense (pre++[b])*C b⁻¹).derivative := by
  rw [← normalized_poly,derivativeCoeffs,coefficients_exact]

/-- Not a canonical polynomial parser claim: the raw derivative is an
exact fixed-span padded packet. Its last coefficient may be zero. The
existing width-aware row reader sees the literal produced coefficients. -/
theorem raw_regular (pre : List (ZMod p)) (b : ZMod p) (h : 2≤pre.length) (hb : b≠0)
    (hz : (ofDense (pre++[b])*C b⁻¹).derivative≠0) :
    ∃ (e : List Bool) (r : Row) (events : List Bool),
      ResultReissue.exponentFold e 0=p-2 ∧ e.length=PublicNonmonicPowerIngress.mountedWidth p ∧
      r.input=⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩ ∧ r.output=⟨[],packetResult pre b⟩ ∧
      r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      r.fixed=fixedRaw pre b e ∧
      readCoeffsAt (rawWidth p+1) (derivativeCoeffs pre b).length (derivativePacket pre b) =
        some (derivativeCoeffs pre b,[]) ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.regular r ⟨[],derivativePacket pre b⟩) events (rawBudget pre b e) := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let cs := normalizedCoeffs pre b
  let vs := cs.map ZMod.val
  let src := (PublicHigherLeadingCapture.words pre b).flatten
  let orig : PackedHead := ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩
  have HP := (Fact.out : p.Prime)
  obtain ⟨e,l,last,master,events,he,hlen,_,H⟩ := PublicHigherNormalizeRows.raw_normalized pre b h hb
  let f := fixedRaw pre b e
  let r : Row := ⟨l.frame w p last [],master,orig,⟨[],packetResult pre b⟩,f⟩
  have pk : r.output=⟨[],packets w vs⟩ := by
    change (⟨[],paddedCoefficients cs⟩ : PackedHead)=_
    rw [mountedPackets]
  have mod : r.frame.modulus=⟨[],canonicalBits w p⟩ := PublicNonmonicNormalizedLower.liveModulus l w p last []
  have blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by simp [r,Layout.frame,cycleFrameAt,select_issue]
  have hvs : ∀ a ∈ vs, a<p := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt a
  have hlenvs : vs.length=pre.length+1 := by simp [vs,cs,normalizedCoeffs]
  have t₀ := PublicHigherDerivativeGuard.ready_exact _ r events _ H w p vs HP.pos (PublicNonmonicPowerIngress.mountedWidth_fits p) hvs pk mod blank
  have nonzero : derivativeSeen p 0 vs = true := by
    cases C : derivativeSeen p 0 vs
    · have E := (PublicHigherDerivativeGuard.derivative_zero cs).1 C
      rw [show ofDense cs = _ from normalized_poly pre b] at E
      exact (hz E).elim
    · rfl
  have t₁ : ChargedSegment PublicHigherDerivativeGuard.tick (PublicHigherDerivativeGuard.fromRaw p src)
    (.ready false r) events (PublicHigherDerivativeGuard.budget pre b e) := by
    simpa only [nonzero,Bool.not_true,PublicHigherDerivativeGuard.fromRaw,PublicHigherDerivativeGuard.budget,r,hlenvs,w,src] using t₀
  have t₂ := PublicHigherStride.ready_false _ r events _ ⟨[],[]⟩ t₁
  obtain ⟨a,xs,E⟩ : ∃ a xs, vs=a::xs := by cases E : vs <;> first | exact ⟨_,_,rfl⟩ | simp [E] at hlenvs
  have hx : ∀ a ∈ xs, a<p := fun c hmem => hvs c (by rw [E]; exact List.mem_cons_of_mem _ hmem)
  have tail : xs=vs.tail := by rw [E]; rfl
  have prod : packets w (products p 1 xs)=derivativePacket pre b := by
    rw [tail]
    exact products_packet pre b
  have fexp : f.spentExponent=⟨e.reverse,[]⟩ := rfl
  have eq : r = ⟨l.frame w p last [],master,orig,⟨[],packets w (a::xs)⟩,f⟩ := by
    rw [← E]; simp only [r] at pk ⊢; rw [pk]
  rw [eq] at t₂
  obtain ⟨t,d,T⟩ := mounted_regular _ l w p last a master f orig e.reverse xs events _ HP.one_lt
    (PublicNonmonicPowerIngress.mountedWidth_fits p) hx fexp t₂
  have srcFull : packets w (a::xs)=packetResult pre b := by rw [← E,mountedPackets]; rfl
  have len : xs.length=pre.length := by rw [E,List.length_cons] at hlenvs; omega
  rw [prod,srcFull,len] at T
  have Read := readCoeffs_padded (derivativeCoeffs pre b) []
  rw [List.append_nil] at Read
  refine ⟨e,⟨t.frame w p d [],master,orig,⟨[],packetResult pre b⟩,f⟩,
    events,he,hlen,rfl,rfl,PublicNonmonicNormalizedLower.liveModulus t w p d [],rfl,Read,?_⟩
  simpa only [fromRaw,PublicHigherStride.fromRaw,src,rawBudget,w] using T

end Raw

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeRows
