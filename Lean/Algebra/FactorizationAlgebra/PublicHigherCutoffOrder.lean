import FactorizationAlgebra.PublicHigherCutoffScale

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffOrder

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffScale (thresholdWire constantWord)
open PublicHigherCutoffFourth (fourthBits before_switch)
open UnaryIndexTape (ready)

/-- A reference bit scan. An unequal higher column replaces the flag;
an equal one keeps it. The original flag decides precisely a tie. -/
def leBits (xs ys : List Bool) (flag : Bool) : Bool :=
  if xs = [] ∧ ys = [] then flag
  else leBits xs.tail ys.tail (borrowOut (xs.headD false) (ys.headD false) flag)
termination_by xs.length+ys.length
decreasing_by
  cases xs <;> cases ys <;> simp_all; omega

private theorem column (a b flag : Bool) (x y : ℕ) :
    x < y+bitN (borrowOut a b flag) ↔ bitN a+2*x < bitN b+2*y+bitN flag := by
  cases a <;> cases b <;> cases flag <;> simp [borrowOut,carryOut,bitN] <;> omega

private theorem split_value (xs : List Bool) :
    represented id xs = bitN (xs.headD false)+2*represented id xs.tail := by cases xs <;> rfl

theorem leBits_spec (xs ys : List Bool) (flag : Bool) :
    leBits xs ys flag = true ↔ represented id xs < represented id ys + bitN flag := by
  rw [leBits]
  split
  · obtain ⟨rfl,rfl⟩ := ‹xs = [] ∧ ys = []›
    cases flag <;> decide
  · rw [leBits_spec,column,← split_value xs,← split_value ys]
termination_by xs.length+ys.length
decreasing_by
  cases xs <;> cases ys <;> simp_all; omega

private theorem leBits_le (xs ys : List Bool) :
    leBits xs ys true = decide (represented id xs ≤ represented id ys) := by
  apply Bool.eq_iff_iff.mpr
  rw [leBits_spec,decide_eq_true_eq]
  change represented id xs < represented id ys+1 ↔ _
  omega

inductive Phase where
  | forward (le : Bool)
  | leftBack (le : Bool)
  | rightBack (le : Bool) (phase : FlatBaseWipeLanePhase)

structure Compare where
  phase : Phase
  word : WordHead
  limit : BaseBitPair

private def wordRight (w : WordHead) : WordHead := ⟨w.rest.take 1++w.past,w.rest.tail⟩
private def limitRight (p : BaseBitPair) : BaseBitPair :=
  if (p false).current then wordBitKeep p .right else p
private def limitDigit (p : BaseBitPair) : Bool := (p false).current && (p true).current

/-- Only occupied heads advance. The exhausted side contributes a
virtual zero; it is not padded or overwritten. -/
def compareTick (s : Compare) : Compare × List Bool :=
  ((match s.phase with
    | .forward f =>
        if s.word.rest.isEmpty && !(s.limit false).current then {s with phase := .leftBack f}
        else ⟨.forward (borrowOut (s.word.rest.headD false) (limitDigit s.limit) f),
          wordRight s.word,limitRight s.limit⟩
    | .leftBack f =>
        match s.word.past with
        | b::bs => {s with word := ⟨bs,b::s.word.rest⟩}
        | [] => {s with phase := .rightBack f .rewindStart}
    | .rightBack f p =>
        let a := (flatBaseWipeLaneTick ⟨p,s.limit⟩).1
        ⟨.rightBack f a.phase,s.word,a.pair⟩),[])

private theorem next_limit (p : BaseBitPair) (past ys : List Bool)
    (V : WordBitView p ⟨past,ys⟩) :
    WordBitView (limitRight p) ⟨ys.take 1++past,ys.tail⟩ := by
  cases ys with
  | nil => simpa [limitRight,V.current false,wordBitRead] using V
  | cons b ys => simpa [limitRight,V.current false,wordBitRead,wordBitCode] using
      wordBitView_gather p past ys b V

private theorem advance (p : BaseBitPair) (past q : List Bool) (xs ys : List Bool) (f : Bool)
    (V : WordBitView p ⟨q,ys⟩) (h : ¬ (xs = [] ∧ ys = [])) :
    compareTick ⟨.forward f,⟨past,xs⟩,p⟩ =
      (⟨.forward (borrowOut (xs.headD false) (ys.headD false) f),
        ⟨xs.take 1++past,xs.tail⟩,limitRight p⟩,[]) := by
  cases xs <;> cases ys <;>
    simp_all [compareTick,V.current false,V.current true,wordBitRead,wordBitCode,wordRight,limitDigit]

private theorem tail_max (xs ys : List Bool) (h : ¬ (xs=[] ∧ ys=[])) :
    max xs.length ys.length = max xs.tail.length ys.tail.length+1 := by
  cases xs <;> cases ys <;> simp_all

private theorem reverse_take (xs p : List Bool) : xs.tail.reverse ++ (xs.take 1++p) = xs.reverse++p := by
  cases xs <;> simp [List.reverse_cons,List.append_assoc]

private theorem forward (p : BaseBitPair) (past q : List Bool) (xs ys : List Bool) (f : Bool)
    (V : WordBitView p ⟨q,ys⟩) :
    ∃ b, execute compareTick (max xs.length ys.length+1) ⟨.forward f,⟨past,xs⟩,p⟩ =
      (⟨.leftBack (leBits xs ys f),⟨xs.reverse++past,[]⟩,b⟩,[]) ∧
      WordBitView b ⟨ys.reverse++q,[]⟩ := by
  by_cases h : xs = [] ∧ ys = []
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨p,by simp [execute,compareTick,V.current false,wordBitRead,leBits],V⟩
  · obtain ⟨b,hb,hV⟩ := forward (limitRight p) (xs.take 1++past) (ys.take 1++q)
      xs.tail ys.tail (borrowOut (xs.headD false) (ys.headD false) f) (next_limit p q ys V)
    refine ⟨b,?_,?_⟩
    · rw [tail_max xs ys h,execute.eq_2,advance p past q xs ys f V h]
      change execute compareTick (max xs.tail.length ys.tail.length+1)
        ⟨.forward (borrowOut (xs.headD false) (ys.headD false) f),
          ⟨xs.take 1++past,xs.tail⟩,limitRight p⟩ = _
      have Hle : leBits xs ys f = leBits xs.tail ys.tail (borrowOut (xs.headD false) (ys.headD false) f) := by
        rw [leBits,ite_eq_right h]
      rw [hb,Hle,reverse_take]
    · simpa only [reverse_take] using hV
termination_by xs.length+ys.length
decreasing_by
  cases xs <;> cases ys <;> simp_all; omega

private theorem left_back (p : BaseBitPair) (past rs : List Bool) (f : Bool) :
    execute compareTick (past.length+1) ⟨.leftBack f,⟨past,rs⟩,p⟩ =
      (⟨.rightBack f .rewindStart,⟨[],past.reverse++rs⟩,p⟩,[]) := by
  induction past generalizing rs with
  | nil => rfl
  | cons b bs ih =>
      have E : compareTick ⟨.leftBack f,⟨b::bs,rs⟩,p⟩ = (⟨.leftBack f,⟨bs,b::rs⟩,p⟩,[]) := rfl
      rw [show (b::bs).length+1 = (bs.length+1)+1 by rfl,execute.eq_2,E]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using ih (b::rs)

private theorem back_lift (a : FlatBaseWipeLane) (n : ℕ) (p : WordHead) (f : Bool) :
    execute compareTick n ⟨.rightBack f a.phase,p,a.pair⟩ =
      let z := execute flatBaseWipeLaneTick n a
      (⟨.rightBack f z.1.phase,p,z.1.pair⟩,z.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      let u := (flatBaseWipeLaneTick a).1
      have E : compareTick ⟨.rightBack f a.phase,p,a.pair⟩ = (⟨.rightBack f u.phase,p,u.pair⟩,[]) := by cases a; rfl
      have U : flatBaseWipeLaneTick a = (u,[]) := rfl
      simp only [execute.eq_2,E,U,ih,List.nil_append]

def compareCost (m n : ℕ) := (max m n+1)+(m+1)+(n+2)

private theorem join {s z r : Compare} {i j : ℕ}
    (hi : execute compareTick i s = (z,[])) (hj : execute compareTick j z = (r,[])) :
    execute compareTick (i+j) s = (r,[]) := by rw [execute_add,hi]; exact hj

/-- The original modulus head and the occupied threshold word are
restored after comparison. The threshold is never recoded or padded. -/
theorem compare_exact (p : BaseBitPair) (xs ys : List Bool) (V : WordBitView p ⟨[],ys⟩) :
    ∃ b, execute compareTick (compareCost xs.length ys.length) ⟨.forward true,⟨[],xs⟩,p⟩ =
      (⟨.rightBack (decide (represented id xs ≤ represented id ys)) .ready,⟨[],xs⟩,b⟩,[]) ∧
      WordBitView b ⟨[],ys⟩ := by
  obtain ⟨a,E,A⟩ := forward p [] [] xs ys true V
  simp only [List.append_nil,leBits_le] at E A
  let f := decide (represented id xs ≤ represented id ys)
  have L := left_back a xs.reverse [] f
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at L
  obtain ⟨b,R,B⟩ := flatBaseWipeRewindRun a ys.reverse A
  simp only [List.length_reverse,List.reverse_reverse] at R B
  have K := back_lift ⟨.rewindStart,a⟩ (ys.length+2) ⟨[],xs⟩ f
  rw [R] at K
  refine ⟨b,?_,B⟩
  exact join (join E L) K

theorem padded_equal : leBits [true,true,true,false] [true,true,true] true = true := by
  rw [leBits_le]
  decide

private def installP (r : Row) (w : WordHead) : Row := {r with frame := {r.frame with modulus := w}}
private def installT {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p : BaseBitPair) :=
  {b with bank := Function.update b.bank (thresholdWire 2) p}
@[simp] private theorem p_get (r : Row) (w : WordHead) : (installP r w).frame.modulus = w := rfl
@[simp] private theorem p_self (r : Row) : installP r r.frame.modulus = r := by cases r; rfl
@[simp] private theorem p_twice (r : Row) (p q : WordHead) : installP (installP r p) q = installP r q := rfl
@[simp] private theorem t_get {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p : BaseBitPair) :
    (installT b p).bank (thresholdWire 2) = p := by simp [installT]
@[simp] private theorem t_self {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) :
    installT b (b.bank (thresholdWire 2)) = b := by simp [installT]
@[simp] private theorem t_twice {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p q : BaseBitPair) :
    installT (installT b p) q = installT b q := by simp [installT,Function.update_idem]

inductive State (C k : ℕ) where
  | prior (s : PublicHigherCutoffScale.State C k)
  | comparing (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6)) (q : Phase)

private def previous {C k : ℕ} : PublicHigherCutoffScale.State C k →
    Option (Row × UnaryIndexTape.State × UnaryIndexTape.State × WiredSchoolbookState k (Fin 6))
  | .running r d w b =>
      match b.phase with | .wipe .ready _ => some (r,d,w,b) | _ => none
  | _ => none

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match previous s with
      | some (r,d,w,b) => (.comparing r d w b (.forward true),[])
      | none =>
          let a := PublicHigherCutoffScale.tick s
          (.prior a.1,a.2)
  | .comparing r d w b q =>
      let a := compareTick ⟨q,r.frame.modulus,b.bank (thresholdWire 2)⟩
      (.comparing (installP r a.1.word) d w (installT b a.1.limit) a.1.phase,a.2)

private theorem comparing_exact {C k : ℕ} (n : ℕ) (r : Row) (d w : UnaryIndexTape.State)
    (b : WiredSchoolbookState k (Fin 6)) (q : Phase) :
    execute (tick (C := C)) n (.comparing r d w b q) =
      let a := execute compareTick n ⟨q,r.frame.modulus,b.bank (thresholdWire 2)⟩
      (.comparing (installP r a.1.word) d w (installT b a.1.limit) a.1.phase,a.2) := by
  induction n generalizing r b q with
  | zero => simp [execute]
  | succ n ih => simp only [execute.eq_2,tick,ih,p_get,t_get,p_twice,t_twice]

private theorem ready_prior {C k : ℕ} (s : PublicHigherCutoffScale.State C k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (lanes : Fin 4 → FlatBaseWipeLanePhase) (hb : b.phase = .wipe .ready lanes)
    (H : execute PublicHigherCutoffScale.tick t s =
      (.running r d w b,(execute PublicHigherCutoffScale.tick t s).2)) :
    ∃ j ≤ t+1, execute tick j (.prior s) =
      (.comparing r d w b (.forward true),(execute PublicHigherCutoffScale.tick t s).2) := by
  induction t generalizing s with
  | zero =>
      simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
      subst s
      exact ⟨1,by omega,by simp [execute,tick,previous,hb]⟩
  | succ t ih =>
      cases P : previous s with
      | some q =>
          obtain ⟨r₀,d₀,w₀,b₀⟩ := q
          have E : s = .running r₀ d₀ w₀ b₀ ∧ ∃ q, b₀.phase = .wipe .ready q := by
            cases s with
            | running rr dd ww bb =>
                cases eq : bb.phase with
                | wipe ph lanes =>
                    cases eq' : ph with
                    | ready =>
                        simp only [previous,eq,eq',Option.some.injEq,Prod.mk.injEq] at P
                        obtain ⟨rfl,rfl,rfl,rfl⟩ := P
                        exact ⟨rfl,⟨lanes,by simpa only [eq'] using eq⟩⟩
                    | _ => simp [previous,eq,eq'] at P
                | _ => simp [previous,eq] at P
            | _ => simp [previous] at P
          obtain ⟨E,q,hq⟩ := E
          subst s
          have hop : wiredSchoolbookTick thresholdWire b₀ = (b₀,[]) := wiredSchoolbookReadyIdle _ _ q hq
          have O (i : ℕ) : execute (PublicHigherCutoffScale.tick (C := C)) i (.running r₀ d₀ w₀ b₀) = (.running r₀ d₀ w₀ b₀,[]) := by
            induction i with
            | zero => rfl
            | succ i ih => simp only [execute.eq_2,PublicHigherCutoffScale.tick,hop,ih,List.nil_append]
          rw [O] at H ⊢
          obtain ⟨rfl,rfl,rfl,rfl⟩ := PublicHigherCutoffScale.State.running.inj (congrArg Prod.fst H)
          exact ⟨1,by omega,by simp [execute,tick,previous,hb]⟩
      | none =>
          let a := PublicHigherCutoffScale.tick s
          have J : (execute PublicHigherCutoffScale.tick t a.1).1 = .running r d w b := congrArg Prod.fst H
          obtain ⟨j,hj,K⟩ := ih a.1 (Prod.ext J rfl)
          refine ⟨j+1,by omega,?_⟩
          simp only [a] at K
          simp only [execute.eq_2,tick,P,K]

theorem from_threshold {C k : ℕ} (s : PublicHigherCutoffScale.State C k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (xs ys out : List Bool) (P : ∃ lanes, b.phase = .wipe .ready lanes)
    (R : r.frame.modulus = ⟨[],xs⟩) (V : WordBitView (b.bank (thresholdWire 2)) ⟨[],ys⟩)
    (H : ChargedSegment PublicHigherCutoffScale.tick s (.running r d w b) out t) :
    ∃ z, WordBitView (z.bank (thresholdWire 2)) ⟨[],ys⟩ ∧
      (∀ j, j ≠ thresholdWire 2 → z.bank j = b.bank j) ∧ z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment tick (.prior s)
        (.comparing r d w z (.rightBack (decide (represented id xs ≤ represented id ys)) .ready))
        out (t+1+compareCost xs.length ys.length) := by
  obtain ⟨q,hq⟩ := P
  obtain ⟨i,hi,hrun⟩ := H
  have H' : execute PublicHigherCutoffScale.tick i s =
      (.running r d w b,(execute PublicHigherCutoffScale.tick i s).2) := by rw [hrun]
  obtain ⟨j,hj,hPrior⟩ := ready_prior s i r d w b q hq H'
  rw [hrun] at hPrior
  obtain ⟨a,hA,V'⟩ := compare_exact (b.bank (thresholdWire 2)) xs ys V
  refine ⟨installT b a,by simpa only [t_get] using V',
    fun j hj => by simp [installT,Function.update_of_ne hj],rfl,rfl,j+compareCost xs.length ys.length,by omega,?_⟩
  have T : execute compareTick (compareCost xs.length ys.length) ⟨.forward true,r.frame.modulus,b.bank (thresholdWire 2)⟩ =
      (⟨.rightBack (decide (represented id xs ≤ represented id ys)) .ready,r.frame.modulus,a⟩,[]) := by
    simpa only [R] using hA
  rw [execute_add,hPrior]
  simp only [comparing_exact,T,p_self,List.append_nil]

section Raw

open PublicHigherNormalizeRows (packetResult rowBudget)
open PrimeFieldFactorization.PublicFactorOutputCodec (readCanonicalBits)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (C p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State C k :=
  .prior (PublicHigherCutoffScale.fromRaw C p src a b w)

/-- Exact characteristic dispatch flag on the actual higher path.
The job entry is distinct from this comparison receipt. -/
theorem raw_cutoff_compare (C : ℕ) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let bits := PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys)
      let threshold := flatBaseMixedProduct (fourthBits bits) (constantWord C)
      r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],threshold⟩ ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.comparing r (ready [] xs) (ready [] ys) z
          (.rightBack (PrimeFieldFactorization.PublicDispatcher.small C p pre.length) .ready)) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)
          +PublicHigherCutoffFourth.fourthBudget xs.length ys.length bits
          +PublicHigherCutoffScale.scaleBudget C (flatBaseMixedProduct bits bits).length
            (flatBaseMixedProduct bits bits).length (fourthBits bits).length
          +1+compareCost (PublicNonmonicPowerIngress.mountedWidth p) threshold.length) := by
  obtain ⟨e,r,out,xs,ys,bank,hOut,hMod,hP,hView,hVal,hS,hD,K⟩ :=
    PublicHigherCutoffScale.raw_cutoff_threshold C pre lead h hl a b w X Y B
  obtain ⟨z,hZ,_,hZS,hZD,hRun⟩ :=
    from_threshold _ _ r (ready [] xs) (ready [] ys) bank _ _ out hP hMod hView K
  rw [readCanonicalBits _ _ (PublicNonmonicPowerIngress.mountedWidth_fits p),hVal,canonicalBits_length] at hRun
  exact ⟨e,r,out,xs,ys,z,hOut,hMod,hZ,hZS.trans hS,hZD.trans hD,hRun⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffOrder
