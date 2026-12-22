import FactorizationAlgebra.PublicQuotientResident

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientTerminal

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace)
open PublicHigherDerivativeTrim (Trim trimTick trimCost)
set_option maxHeartbeats 1500000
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





structure Saved where
  row : Row
  g : PackedHead
  x : PackedHead
  b : WordHead
  work : Workspace

inductive State where
  | prior (s : PublicQuotientResident.State)
  | trim (s : Trim) (o : Saved)
  | ready (o : Saved) (q : PackedHead)
  | unit (o : Saved) (unused : PackedHead)
  | invalid (o : Saved) (q : PackedHead)
  | refused (s : PublicRemainderSettle.State) (q : PackedHead)
  | outside (s : PublicQuotientResident.State)

def admit : PublicQuotientResident.State → Option State
  | .settled (.zero r g x b w) q =>
    match x.past,x.rest with
    | [],[] => some (.trim ⟨.seek,q⟩ ⟨r,g,x,b,w⟩)
    | _,_ => some (.refused (.zero r g x b w) q)
  | .settled z q => some (.refused z q)
  | .first (.prior (.singleton r x c b w) q) =>
    some (.unit ⟨r,c,x,b,w⟩ q)
  | _ => none

def trimDone (s : Trim) (o : Saved) : Option State :=
  match s.phase with
  | .done => some (.ready o s.word)
  | .bad => some (.invalid o s.word)
  | _ => none

/-- The two-write controller is not an arbitrary descent. Stop
before a third original cancellation (and before a positive one-cut
exit with no second recorded write). Neither boundary means ready. -/
def exceedsRecorder : PublicQuotientResident.State → Bool
  | .resume (.divide (.upstream (.ready .again ..))) _ => true
  | .looking (.terminal _) _ => true
  | _ => false

/-- Only true settled zero opens the already resident quotient head.
The last nonzero row and every surviving delimiter are left in the
same lane. The singleton route aliases the actual parked input,
without writing a quotient word or opening the separate scratch. -/
def tick : State → State × List Bool
  | .prior s =>
    match admit s with
    | some z => (z,[])
    | none =>
      if exceedsRecorder s then (.outside s,[])
      else let v := PublicQuotientResident.tick s; (.prior v.1,v.2)
  | .trim s o =>
    match trimDone s o with
    | some z => (z,[])
    | none => let v := trimTick s; (.trim v.1 o,v.2)
  | z@(.ready ..) | z@(.unit ..) | z@(.invalid ..) | z@(.refused ..) | z@(.outside ..) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .prior (PublicQuotientResident.fromRaw p bs)

/-- Proof-only safe prefix of the actual original resident clock.
The runtime makes these same finite decisions, never trusting a
budget or a precomputed successful terminal. -/
inductive SafeRun : PublicQuotientResident.State → PublicQuotientResident.State → Nat → List Bool → Prop
  | nil (s : PublicQuotientResident.State) : SafeRun s s 0 []
  | cons {s z : PublicQuotientResident.State} {n : Nat} {out : List Bool}
      (admission : admit s=none) (scope : exceedsRecorder s=false)
      (rest : SafeRun (PublicQuotientResident.tick s).1 z n out) :
      SafeRun s z (n+1) ((PublicQuotientResident.tick s).2++out)

theorem SafeRun.original {s z : PublicQuotientResident.State} {n : Nat} {out : List Bool}
    (H : SafeRun s z n out) : execute PublicQuotientResident.tick n s=(z,out) := by
  induction H with
  | nil => rfl
  | cons _ _ _ ih => simp only [execute.eq_2,ih]

theorem SafeRun.lift {s z : PublicQuotientResident.State} {n : Nat} {out : List Bool}
    (H : SafeRun s z n out) : execute tick n (.prior s)=(.prior z,out) := by
  induction H with
  | nil => rfl
  | cons A B _ ih => simp only [execute.eq_2,tick,A,B,Bool.false_eq_true,ite_false,ih]

theorem throughResident (s z : PublicQuotientResident.State) (v : State) (out : List Bool) (n : Nat)
    (H : SafeRun s z n out) (Q : admit z=some v) :
    ChargedSegment tick (.prior s) v out (n+1) := by
  refine ⟨n+1,Nat.le_refl _,?_⟩
  rw [execute_add,H.lift]
  simp only [execute.eq_2,execute.eq_1,tick,Q,List.append_nil]

theorem refuses_third (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) (q : PackedHead) :
    let s : PublicQuotientResident.State := .resume (.divide (.upstream (.ready .again r g x b w))) q
    execute tick 1 (.prior s)=(.outside s,[]) := rfl

private theorem throughTrim (s z : Trim) (o : Saved) (n : Nat) (A : execute trimTick n s=(z,[]))
    (Q : z.phase=.done) :
    ChargedSegment tick (.trim s o) (.ready o z.word) [] (n+1) := by
  apply reaches trimTick tick (fun v => trimDone v o) (fun v => .trim v o) id
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,A⟩ (by simp [trimDone,Q])
  · intro s j
    simp [tick,j]
  · intro s v j
    simp [tick,j]
  · intro s v j
    cases L : s.phase <;> simp [trimDone,trimTick,L] at j ⊢

theorem ready_execute (o : Saved) (q : PackedHead) (n : Nat) :
    execute tick n (.ready o q)=(.ready o q,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact next (step := tick) rfl n ih

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicHigherDerivativeTrim.mountedWidth p

def cost (p occupied before dropped : Nat) :=
  trimCost (mountedWidth p) occupied before dropped+1

/-- Physically erase exactly the existing high zero-record suffix
and rewind. No coefficient or delimiter is authored on a new lane. -/
theorem trim_actual (o : Saved) (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (k : Nat) :
    let src := paddedCoefficients ((pre++[a])++List.replicate k 0)
    ChargedSegment tick (.trim ⟨.seek,⟨[],src⟩⟩ o)
      (.ready o ⟨[],paddedCoefficients (pre++[a])⟩) []
      (cost p src.length (paddedCoefficients pre).length k) := by
  exact throughTrim _ _ o _ (PublicHigherDerivativeTrim.trim_padded pre a ha k) rfl

/-- Proof-only authenticated data of the same captured resident
lane. The product identity is the capture invariant at zero, not
a quotient provided to the machine. The parked inputs are literal
framed packets, not newly mounted polynomials. -/
structure Captured (p : Nat) [Fact p.Prime] (s : PublicQuotientResident.State)
    (F G : (ZMod p)[X]) where
  saved : Saved
  inputRows : List (ZMod p)
  divisorRows : List (ZMod p)
  pre : List (ZMod p)
  top : ZMod p
  trailing : Nat
  top_ne : top≠0
  input_tape : saved.row.output=⟨[],paddedCoefficients inputRows⟩
  divisor_tape : saved.g=⟨[],paddedCoefficients divisorRows⟩
  input_value : ofDense inputRows=F
  divisor_value : ofDense divisorRows=G
  f_monic : F.Monic
  g_monic : G.Monic
  zero : saved.x=⟨[],[]⟩
  state_eq : s=.settled (.zero saved.row saved.g saved.x saved.b saved.work)
    ⟨[],paddedCoefficients ((pre++[top])++List.replicate trailing 0)⟩
  balance : F=G*ofDense ((pre++[top])++List.replicate trailing 0)

def Captured.rows {s : PublicQuotientResident.State} {F G : (ZMod p)[X]}
    (C : Captured p s F G) : List (ZMod p) := C.pre++[C.top]

def Captured.localBudget {s : PublicQuotientResident.State} {F G : (ZMod p)[X]}
    (C : Captured p s F G) : Nat :=
  cost p (paddedCoefficients (C.rows++List.replicate C.trailing 0)).length
    (paddedCoefficients C.pre).length C.trailing

theorem Captured.canonical {s : PublicQuotientResident.State} {F G : (ZMod p)[X]}
    (C : Captured p s F G) : CanonicalDense C.rows :=
  PublicHigherDerivativeTrim.canonical_kept C.pre C.top C.top_ne

/-- Exact ordinary monic quotient of the actual two polynomial
inputs under the checked capture balance and true zero. -/
theorem Captured.quotient {s : PublicQuotientResident.State} {F G : (ZMod p)[X]}
    (C : Captured p s F G) :
    ofDense C.rows=F /ₘ G ∧ (ofDense C.rows).Monic ∧ F %ₘ G=0 := by
  have E := C.balance
  change F=G*ofDense (C.rows++List.replicate C.trailing 0) at E
  rw [PublicHigherDerivativeTrim.trailing_zeros] at E
  have Q : F /ₘ G=ofDense C.rows := by
    conv_lhs => rw [E]
    exact mul_divByMonic_cancel_left _ C.g_monic
  exact ⟨Q.symm,C.g_monic.of_mul_monic_left (E ▸ C.f_monic),
    (modByMonic_eq_zero_iff_dvd C.g_monic).mpr ⟨_,E⟩⟩

/-- From a true execution of the recorded terminal, consume the same
mounted q, emit the canonical internal monic quotient packet, and
verify the existing coefficient reader's exact no-tail result. -/
theorem after_settle {s z : PublicQuotientResident.State}
    {F G : (ZMod p)[X]} (C : Captured p z F G) (events : List Bool) (n : Nat)
    (A : SafeRun s z n events) :
    ChargedSegment tick (.prior s) (.ready C.saved ⟨[],paddedCoefficients C.rows⟩)
      events (n+1+C.localBudget) ∧
    CanonicalDense C.rows ∧
    readCoeffsAt (mountedWidth p) C.rows.length (paddedCoefficients C.rows)=some (C.rows,[]) ∧
    ofDense C.rows=F /ₘ G ∧ (ofDense C.rows).Monic ∧ F %ₘ G=0 := by
  have enter : admit z=some (.trim ⟨.seek,⟨[],paddedCoefficients
      (C.rows++List.replicate C.trailing 0)⟩⟩ C.saved) := by
    rw [congrArg admit C.state_eq]
    cases E : C.saved with
    | mk r g x b w =>
      have Z := C.zero
      rw [E] at Z
      change x=(⟨[],[]⟩ : PackedHead) at Z
      subst x
      rfl
  have O := throughResident _ _ _ _ _ A enter
  have T := trim_actual C.saved C.pre C.top C.top_ne C.trailing
  refine ⟨?_,C.canonical,?_,C.quotient⟩
  · simpa only [Captured.localBudget,Captured.rows,List.append_nil] using O.join T
  · change readCoeffsAt (rawWidth p+1) C.rows.length (paddedCoefficients C.rows)=some (C.rows,[])
    simpa only [List.append_nil] using readCoeffs_padded C.rows []

/-- Existing semantic squarefree initializer consumes this exact
canonical quotient when the saved c is the normalized gcd it asks for. -/
theorem initializer_quotient {s : PublicQuotientResident.State} {F G : (ZMod p)[X]}
    (C : Captured p s F G) (H : G=normalize (EuclideanDomain.gcd F F.derivative)) :
    ofDense C.rows=(squarefreeInitialize p F C.f_monic).w := by
  have A := PublicSquarefreeDivision.initializer_inputs F G C.f_monic H
  exact C.quotient.1.trans A.2.1.symm

/-- Alias the original normalized input on the authentic singleton
route. No trim, read/write pass, or extra quotient tape is used. -/
theorem after_unit (s : PublicQuotientResident.State) (r : Row) (x : PackedHead) (b : WordHead)
    (w : Workspace) (q : PackedHead) (pre : List (ZMod p)) (out : List Bool) (n : Nat)
    (P : r.output=⟨[],paddedCoefficients (pre++[1])⟩)
    (H : SafeRun s (.first (.prior (.singleton r x ⟨[],paddedCoefficients [(1 : ZMod p)]⟩ b w) q)) n out) :
    ChargedSegment tick (.prior s) (.unit ⟨r,⟨[],paddedCoefficients [(1 : ZMod p)]⟩,x,b,w⟩ q) out (n+1) ∧
    readCoeffsAt (mountedWidth p) (pre++[1]).length r.output.rest=some (pre++[1],[]) ∧
    ofDense (pre++[1]) /ₘ ofDense ([(1 : ZMod p)])=ofDense (pre++[1]) := by
  refine ⟨throughResident _ _ _ _ _ H rfl,?_,(PublicSquarefreeDivision.unit_semantics _).1⟩
  rw [P]
  change readCoeffsAt (rawWidth p+1) (pre++[1]).length (paddedCoefficients (pre++[1]))=some (pre++[1],[])
  simpa only [List.append_nil] using readCoeffs_padded (pre++[1]) []

private theorem dense_append (xs ys : List (ZMod p)) :
    ofDense (xs++ys)=ofDense xs+X^xs.length*ofDense ys := by
  ext j
  rw [coeff_add,coeff_X_pow_mul']
  by_cases L : xs.length≤j
  · rw [ite_eq_left L]
    change (xs++ys)[j]?.getD 0=xs[j]?.getD 0+ys[j-xs.length]?.getD 0
    rw [List.getElem?_append_right L,List.getElem?_eq_none L,Option.getD_none,zero_add]
  · rw [ite_eq_right L,add_zero]
    change (xs++ys)[j]?.getD 0=xs[j]?.getD 0
    rw [List.getElem?_append_left (by omega)]

private theorem dense_single (c : ZMod p) : ofDense [c]=C c := by
  ext i
  change ([c] : List (ZMod p))[i]?.getD 0=(C c).coeff i
  rw [coeff_C]
  cases i <;> simp

private theorem dense_zero_words (n : Nat) : ofDense (List.replicate n (0 : ZMod p))=0 := by
  ext i
  change (List.replicate n (0 : ZMod p))[i]?.getD 0=(0 : (ZMod p)[X]).coeff i
  rw [coeff_zero,List.getElem?_replicate]
  split <;> rfl

private theorem dense_shift (j : Nat) (c : ZMod p) :
    ofDense (List.replicate j 0++[c])=C c*X^j := by
  rw [dense_append,dense_zero_words,dense_single,List.length_replicate,zero_add,mul_comm]

/-- The actual two visited positions and their unwritten gaps. Every
entry here is a proof-only view of the existing resident packet. -/
def twoRows (j gap : Nat) (lo hi : ZMod p) :=
  (List.replicate j 0++[lo])++(List.replicate gap 0++[hi])

theorem twoRows_value (j gap : Nat) (lo hi : ZMod p) :
    ofDense (twoRows j gap lo hi)=C lo*X^j+C hi*X^(j+gap+1) := by
  rw [twoRows,dense_append,dense_shift,dense_shift]
  have L : (List.replicate j 0++[lo]).length=j+1 := by simp
  rw [L,show j+gap+1=(j+1)+gap by omega,pow_add]
  ring

/-- Compose two actual cancellation identities and the true final
zero. This proves the balanced invariant for the literal gap layout;
it never computes or supplies a quotient through the runtime. -/
theorem two_balance (F G R : (ZMod p)[X]) (j gap tail : Nat) (lo hi : ZMod p)
    (first : F=G*(C hi*X^(j+gap+1))+R) (last : R=G*(C lo*X^j)) :
    F=G*ofDense (twoRows j gap lo hi++List.replicate tail 0) := by
  rw [PublicHigherDerivativeTrim.trailing_zeros,twoRows_value,first,last]
  ring

/-- The two-cut instance needs only the authentic mounted trace
shape and the two genuine cancellation identities. Its polynomial
balance is derived, not supplied as a quotient equality. -/
def capture_two (z : PublicQuotientResident.State) (r : Saved) (F G R : (ZMod p)[X])
    (inputRows divisorRows : List (ZMod p)) (j gap tail : Nat) (lo hi : ZMod p)
    (high : hi≠0) (fMonic : F.Monic) (gMonic : G.Monic)
    (Fi : r.row.output=⟨[],paddedCoefficients inputRows⟩) (Gi : r.g=⟨[],paddedCoefficients divisorRows⟩)
    (fValue : ofDense inputRows=F) (gValue : ofDense divisorRows=G) (Z : r.x=⟨[],[]⟩)
    (T : z=.settled (.zero r.row r.g r.x r.b r.work)
      ⟨[],paddedCoefficients (twoRows j gap lo hi++List.replicate tail 0)⟩)
    (first : F=G*(C hi*X^(j+gap+1))+R) (last : R=G*(C lo*X^j)) : Captured p z F G where
  saved := r
  inputRows := inputRows
  divisorRows := divisorRows
  pre := (List.replicate j 0++[lo])++List.replicate gap 0
  top := hi
  trailing := tail
  top_ne := high
  input_tape := Fi
  divisor_tape := Gi
  input_value := fValue
  divisor_value := gValue
  f_monic := fMonic
  g_monic := gMonic
  zero := Z
  state_eq := by simpa only [twoRows,List.append_assoc] using T
  balance := by simpa only [twoRows,List.append_assoc] using two_balance F G R j gap tail lo hi first last

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientTerminal
