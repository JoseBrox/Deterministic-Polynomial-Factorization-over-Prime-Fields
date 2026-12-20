import PrimeFieldFactorization.CoefficientResultRecovery
import FactorizationAlgebra.RawCoefficientWorkspaceGrowth

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All arithmetic tapes of a finished query except its separate result
head and the two shared original sources. Kept inactive, not reset. -/
structure RetiredCoeffBank where
  counter : WordHead
  asc : PackedHead
  desc : PackedHead
  seek : WordHead
  frame : CycleFrame
  packed : PackedFrame

private structure RawFinish where
  rawX : WordHead
  rawY : WordHead
  bank : RetiredCoeffBank
  word : List Bool

private def rawFinish : RawQueryState → Option RawFinish
  | .query x y (.query c (.compute a b (.run sk (.second (.finished r fr out))))) =>
      some ⟨x,y,⟨c,a,b,sk,r,fr⟩,out⟩
  | _ => none

private theorem rawFinishIdle (s : RawQueryState) (h : (rawFinish s).isSome = true) :
    rawQueryTick s = (s,[]) := by
  unfold rawFinish at h
  split at h
  · rfl
  · contradiction

private def startRecovery (t : RawFinish) (out : PackedHead) : CoefficientRecovery :=
  ⟨.resultBack,t.rawX,t.rawY,⟨t.word,[]⟩,out⟩

/-- One complete pass preserving the shared inputs, plus an append to the
separate durable output. No bank is implicitly cleared at the pass boundary. -/
inductive SharedCoeffPass where
  | eval (s : RawQueryState) (out : PackedHead)
  | recover (s : CoefficientRecovery) (bank : RetiredCoeffBank)
  | done (s : CoefficientRecovery) (bank : RetiredCoeffBank)

def sharedCoeffTick : SharedCoeffPass → SharedCoeffPass × List Bool
  | .eval s out =>
    match rawFinish s with
    | some t => (.recover (startRecovery t out) t.bank,[])
    | none => let t := rawQueryTick s; (.eval t.1 out,t.2)
  | .recover s bank =>
    match s.phase with
    | .ready => (.done s bank,[])
    | _ => let t := recoveryTick s; (.recover t.1 bank,t.2)
  | .done s bank => (.done s bank,[])

private theorem untilBoundary {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (start finish : A → B) (terminal : A → Bool)
    (idle : ∀ a, terminal a = true → f a = (a,[]))
    (advance : ∀ a, terminal a = false → g (start a) = (start (f a).1,(f a).2))
    (switch : ∀ a, terminal a = true → g (start a) = (finish a,[]))
    (k : Nat) (a : A) (h : terminal (execute f k a).1 = true) :
    ∃ i ≤ k+1, execute g i (start a) =
      (finish (execute f k a).1,(execute f k a).2) := by
  induction k generalizing a with
  | zero =>
    refine ⟨1,by omega,?_⟩
    rw [execute.eq_2,switch a h]
    rfl
  | succ k ih =>
    cases t : terminal a with
    | true =>
      have I (j : Nat) : execute f j a = (a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle a t,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [I,execute.eq_2,switch a t]
      rfl
    | false =>
      rw [execute.eq_2] at h
      obtain ⟨i,hi,H⟩ := ih (f a).1 h
      exact ⟨i+1,by omega,by simp only [execute.eq_2,advance a t,H]⟩

private def nextPassPhase (out : PackedHead) (s : RawQueryState) : SharedCoeffPass :=
  match rawFinish s with
  | some t => .recover (startRecovery t out) t.bank
  | none => .eval s out

private theorem evalBridge (s : RawQueryState) (out : PackedHead) (k : Nat)
    (h : (rawFinish (execute rawQueryTick k s).1).isSome = true) :
    ∃ i ≤ k+1, execute sharedCoeffTick i (.eval s out) =
      (nextPassPhase out (execute rawQueryTick k s).1,(execute rawQueryTick k s).2) := by
  apply untilBoundary rawQueryTick sharedCoeffTick (fun t => .eval t out) (nextPassPhase out)
    (fun t => (rawFinish t).isSome) rawFinishIdle _ _ k s h
  · intro t h
    cases E : rawFinish t with
    | none => simp [sharedCoeffTick,E]
    | some v => simp [E] at h
  · intro t h
    cases E : rawFinish t with
    | none => simp [E] at h
    | some v => simp [sharedCoeffTick,nextPassPhase,E]

private def recovered : CoefficientRecovery → Bool
  | ⟨.ready,_,_,_,_⟩ => true
  | _ => false

private theorem recoveryBridge (s : CoefficientRecovery) (bank : RetiredCoeffBank) (k : Nat)
    (h : recovered (execute recoveryTick k s).1 = true) :
    ∃ i ≤ k+1, execute sharedCoeffTick i (.recover s bank) =
      (.done (execute recoveryTick k s).1 bank,(execute recoveryTick k s).2) := by
  apply untilBoundary recoveryTick sharedCoeffTick (fun t => .recover t bank) (fun t => .done t bank)
    recovered _ _ _ k s h
  · intro t h
    cases t
    rename_i phase _ _ _ _
    cases phase <;> first | rfl | contradiction
  · intro t h
    cases t
    rename_i phase _ _ _ _
    cases phase <;> first | rfl | contradiction
  · intro t h
    cases t
    rename_i phase _ _ _ _
    cases phase <;> first | rfl | contradiction

/-- The previously audited bound, factored here only to keep the two-pass
statement small. Physical recovery is charged separately. -/
def rawQueryBudget (m D k c : Nat) :=
  let n := m+1
  2*(framingSteps m (D+1)+1) +
    (directiveSteps n c (D+1) k+1 +
    (forwardEncoderSteps n (D+1) (D+1)+1 +
    ((n+2)*(D-k)+1 + liveTermCap n*(k+1)+(n+5))))

def recoveryBudget (m x y : Nat) := 2*(m+1)+x+y+4

/-- Physical live cells of the retired bank, excluding the common source
and sink tapes. The actual field result head belongs to this bank. -/
def retiredCells (b : RetiredCoeffBank) (res : WordHead) :=
  wordCells b.counter+packetCells b.asc+packetCells b.desc+wordCells b.seek+
    frameCells b.frame+packedFrameCells b.packed+wordCells res

/-- Correctness and cost of one charged pass, including source restoration and append to the shared sink. -/
theorem oneSharedPassWithCells {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D k : Nat)
    (x y q : List Bool) (out : List PackedCell)
    (hm : 0 < m) (hp : p ≤ 2^m) (hk : k ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hv : represented id q = k) :
    let n := m+1
    let bits := canonicalBits n ((f*g).coeff k).val
    let s := rawBinaryInput x y ((encode n 0 0 p).map Digit.p) q (canonicalBits n 0)
    ∃ i bank w, i ≤ rawQueryBudget m D k q.length + recoveryBudget m x.length y.length + 2 ∧
      execute sharedCoeffTick i (.eval s ⟨out,[]⟩) =
        (.done ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,⟨(packet bits).reverse++out,[]⟩⟩ bank,w++bits) ∧
      retiredCells bank ⟨bits.reverse,[]⟩ ≤ q.length+2*n+3*rawQueryBudget m D k q.length := by
  let n := m+1
  let bits := canonicalBits n ((f*g).coeff k).val
  let a : PackedHead := ⟨(packNat n (ascCoeff f 0 (D+1))).reverse,[]⟩
  let b : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
  let s := rawBinaryInput x y ((encode n 0 0 p).map Digit.p) q (canonicalBits n 0)
  obtain ⟨j,ct,seek,r,fr,w,hj,J,_⟩ := rawBinaryCoefficientRun f g m D k x y q hm hp hk hx hy hv
  let z : RawQueryState := .query ⟨x.reverse,[]⟩ ⟨y.reverse,[]⟩
    (.query ct (.compute a b (.run seek (.second (.finished r fr bits.reverse)))))
  change execute rawQueryTick j s = (z,w++bits) at J
  obtain ⟨i,hi,I⟩ := evalBridge s ⟨out,[]⟩ j (by rw [J]; rfl)
  rw [J] at I
  let bank : RetiredCoeffBank := ⟨ct,a,b,seek,r,fr⟩
  let h : CoefficientRecovery := ⟨.resultBack,⟨x.reverse,[]⟩,⟨y.reverse,[]⟩,⟨bits.reverse,[]⟩,⟨out,[]⟩⟩
  change execute sharedCoeffTick i (.eval s ⟨out,[]⟩) = (.recover h bank,w++bits) at I
  have B := recoveryRun x y bits out
  rw [canonicalBits_length] at B
  change execute recoveryTick (recoveryBudget m x.length y.length) h = _ at B
  obtain ⟨u,hu,U⟩ := recoveryBridge h bank (recoveryBudget m x.length y.length) (by rw [B]; rfl)
  rw [B] at U
  refine ⟨i+u,bank,w,?_,?_,?_⟩
  · change j ≤ rawQueryBudget m D k q.length at hj
    omega
  · change execute sharedCoeffTick _ (.eval s ⟨out,[]⟩) = _
    rw [execute_add,I]
    dsimp only
    rw [U]
    simp only [List.append_nil]
    rfl
  · have F := rawQueryExecutionCells s j
    rw [J] at F
    have H : rawQueryCells s = x.length+y.length+q.length+2*n := by
      simp [rawQueryCells,s,rawBinaryInput,rawFramerInput,framerCells,wordCells,packetCells,
        encode_length,canonicalBits_length]
      omega
    rw [H] at F
    have G : rawQueryCells z = x.length+y.length+retiredCells bank ⟨bits.reverse,[]⟩ := by
      simp [z,bank,rawQueryCells,binaryQueryCells,forwardQueryCells,coefficientCells,liveCells,
        accumCells,retiredCells,wordCells]
      omega
    change rawQueryCells z ≤ _ at F
    rw [G] at F
    change j ≤ rawQueryBudget m D k q.length at hj
    change retiredCells bank ⟨bits.reverse,[]⟩ ≤ _
    omega

/-- Correctness and cost of one charged pass, including source restoration and append to the shared sink. -/
theorem oneSharedPass {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D k : Nat)
    (x y q : List Bool) (out : List PackedCell)
    (hm : 0 < m) (hp : p ≤ 2^m) (hk : k ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hv : represented id q = k) :
    let n := m+1
    let bits := canonicalBits n ((f*g).coeff k).val
    let s := rawBinaryInput x y ((encode n 0 0 p).map Digit.p) q (canonicalBits n 0)
    ∃ i bank w, i ≤ rawQueryBudget m D k q.length + recoveryBudget m x.length y.length + 2 ∧
      execute sharedCoeffTick i (.eval s ⟨out,[]⟩) =
        (.done ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,⟨(packet bits).reverse++out,[]⟩⟩ bank,w++bits) := by
  obtain ⟨i,bank,w,h,E,_⟩ := oneSharedPassWithCells f g m D k x y q out hm hp hk hx hy hv
  exact ⟨i,bank,w,h,E⟩

/-- A second, pre-mounted bank. Blank processing storage is reserved for
each bank from the start. Only these nonblank input heads are recorded. -/
structure SpareCoeffBank where
  modulus : WordHead
  degree : WordHead
  zero : WordHead
  leftOutput : PackedHead

structure FrozenCoeffBank where
  working : RetiredCoeffBank
  result : WordHead

inductive TwoCoeffState where
  | first (pass : SharedCoeffPass) (spare : SpareCoeffBank)
  | second (pass : SharedCoeffPass) (previous : FrozenCoeffBank)
  | seal (x y : WordHead) (out : PackedHead) (first second : FrozenCoeffBank)
  | done (x y : WordHead) (out : PackedHead) (first second : FrozenCoeffBank)

private def beginSecond (s : CoefficientRecovery) (spare : SpareCoeffBank) : SharedCoeffPass :=
  .eval (.left ⟨.start,s.sourceX,spare.modulus,spare.leftOutput⟩ s.sourceY spare.degree spare.zero) s.sink

private def fromFirst (spare : SpareCoeffBank) (p : SharedCoeffPass) : TwoCoeffState :=
  match p with
  | .done s retired => .second (beginSecond s spare) ⟨retired,s.result⟩
  | _ => .first p spare

private def fromSecond (previous : FrozenCoeffBank) (p : SharedCoeffPass) : TwoCoeffState :=
  match p with
  | .done s retired => .seal s.sourceX s.sourceY s.sink previous ⟨retired,s.result⟩
  | _ => .second p previous

/-- Two banks, one pair of physical raw inputs, and one shared output.
A phase switch never builds a fresh copy of either source or clears the
retired arithmetic tapes. The final phase rewinds the common output. -/
def twoCoeffTick : TwoCoeffState → TwoCoeffState × List Bool
  | .first p spare =>
    match p with
    | .done _ _ => (fromFirst spare p,[])
    | _ => let t := sharedCoeffTick p; (.first t.1 spare,t.2)
  | .second p previous =>
    match p with
    | .done _ _ => (fromSecond previous p,[])
    | _ => let t := sharedCoeffTick p; (.second t.1 previous,t.2)
  | .seal x y out a b =>
    match out.past with
    | [] => (.done x y out a b,[])
    | c::cs => (.seal x y ⟨cs,c::out.rest⟩ a b,[])
  | .done x y out a b => (.done x y out a b,[])

private def passDone : SharedCoeffPass → Bool
  | .done _ _ => true
  | _ => false

private theorem firstBridge (p : SharedCoeffPass) (bank : SpareCoeffBank) (k : Nat)
    (h : passDone (execute sharedCoeffTick k p).1 = true) :
    ∃ i ≤ k+1, execute twoCoeffTick i (.first p bank) =
      (fromFirst bank (execute sharedCoeffTick k p).1,(execute sharedCoeffTick k p).2) := by
  apply untilBoundary sharedCoeffTick twoCoeffTick (fun t => .first t bank) (fromFirst bank)
    passDone _ _ _ k p h
  all_goals intro t e; cases t <;> first | rfl | contradiction

private theorem secondBridge (p : SharedCoeffPass) (bank : FrozenCoeffBank) (k : Nat)
    (h : passDone (execute sharedCoeffTick k p).1 = true) :
    ∃ i ≤ k+1, execute twoCoeffTick i (.second p bank) =
      (fromSecond bank (execute sharedCoeffTick k p).1,(execute sharedCoeffTick k p).2) := by
  apply untilBoundary sharedCoeffTick twoCoeffTick (fun t => .second t bank) (fromSecond bank)
    passDone _ _ _ k p h
  all_goals intro t e; cases t <;> first | rfl | contradiction

private theorem sealRun (x y : WordHead) (a b : FrozenCoeffBank) (pre post : List PackedCell) :
    execute twoCoeffTick (pre.length+1) (.seal x y ⟨pre,post⟩ a b) =
      (.done x y ⟨[],pre.reverse++post⟩ a b,[]) := by
  induction pre generalizing post with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [twoCoeffTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- Initial state has the two little-endian requests and two mounted
modulus/zero heads, but each raw input is provided only once. -/
def twoCoeffInput (x y modulus q₁ q₂ zero : List Bool) : TwoCoeffState :=
  .first (.eval (rawBinaryInput x y modulus q₁ zero) ⟨[],[]⟩)
    ⟨⟨[],modulus⟩,⟨[],q₂⟩,⟨[],zero⟩,⟨[],[]⟩⟩

private theorem rawWidth (m : Nat) (xs : List Nat) : (rawDenseWords m xs).length = m*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rawDenseWords,List.map_cons,List.flatten_cons,List.length_append,canonicalBits_length,
      List.length_cons,Nat.mul_succ]
    change m+(rawDenseWords m xs).length = _
    rw [ih,Nat.add_comm]

/-- Two coefficient requests, in the supplied order (including equal
indices), run on the same pair of physically restored source tapes. The
readable common output contains the two actual field words, each followed
by a separator. Both independent work banks are kept, not reinitialized.
This is a fixed two-pass schoolbook machine, not a whole-product tariff. -/
theorem twoRawCoefficientRuns {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D k l : Nat)
    (x y q₁ q₂ : List Bool) (hm : 0 < m) (hp : p ≤ 2^m) (hk : k ≤ D) (hl : l ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (h₁ : represented id q₁ = k) (h₂ : represented id q₂ = l) :
    let n := m+1
    let bits₁ := canonicalBits n ((f*g).coeff k).val
    let bits₂ := canonicalBits n ((f*g).coeff l).val
    ∃ steps bank₁ bank₂ written,
      steps ≤ rawQueryBudget m D k q₁.length + rawQueryBudget m D l q₂.length +
        2*recoveryBudget m (m*(D+1)) (m*(D+1)) + 2*(m+2)+7 ∧
      execute twoCoeffTick steps (twoCoeffInput x y ((encode n 0 0 p).map Digit.p) q₁ q₂ (canonicalBits n 0)) =
        (.done ⟨[],x⟩ ⟨[],y⟩ ⟨[],packet bits₁++packet bits₂⟩ bank₁ bank₂,written) := by
  let n := m+1
  let b₁ := canonicalBits n ((f*g).coeff k).val
  let b₂ := canonicalBits n ((f*g).coeff l).val
  let modulus := (encode n 0 0 p).map Digit.p
  let zero := canonicalBits n 0
  let spare : SpareCoeffBank := ⟨⟨[],modulus⟩,⟨[],q₂⟩,⟨[],zero⟩,⟨[],[]⟩⟩
  let s₁ := rawBinaryInput x y modulus q₁ zero
  let s₂ := rawBinaryInput x y modulus q₂ zero
  let t₁ : SharedCoeffPass := .eval s₁ ⟨[],[]⟩
  let t₂ : SharedCoeffPass := .eval s₂ ⟨(packet b₁).reverse,[]⟩
  obtain ⟨j,r,w,hj,J⟩ := oneSharedPass f g m D k x y q₁ [] hm hp hk hx hy h₁
  obtain ⟨i,u,v,hi,I⟩ := oneSharedPass f g m D l x y q₂ (packet b₁).reverse hm hp hl hx hy h₂
  let a : CoefficientRecovery := ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨b₁.reverse,[]⟩,⟨(packet b₁).reverse,[]⟩⟩
  let out := (packet b₂).reverse++(packet b₁).reverse
  let b : CoefficientRecovery := ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨b₂.reverse,[]⟩,⟨out,[]⟩⟩
  have E₁ : execute sharedCoeffTick j t₁ = (.done a r,w++b₁) := by
    simpa only [s₁,t₁,a,n,modulus,zero,b₁,List.append_nil] using J
  have E₂ : execute sharedCoeffTick i t₂ = (.done b u,v++b₂) := I
  obtain ⟨j',hj',K⟩ := firstBridge t₁ spare j (by rw [E₁]; rfl)
  rw [E₁] at K
  let bank₁ : FrozenCoeffBank := ⟨r,a.result⟩
  let bank₂ : FrozenCoeffBank := ⟨u,b.result⟩
  change execute twoCoeffTick j' (.first t₁ spare) = (.second t₂ bank₁,w++b₁) at K
  obtain ⟨i',hi',G⟩ := secondBridge t₂ bank₁ i (by rw [E₂]; rfl)
  rw [E₂] at G
  change execute twoCoeffTick i' (.second t₂ bank₁) = (.seal ⟨[],x⟩ ⟨[],y⟩ ⟨out,[]⟩ bank₁ bank₂,v++b₂) at G
  have R := sealRun ⟨[],x⟩ ⟨[],y⟩ bank₁ bank₂ out []
  have len : out.length = 2*(m+2) := by
    simp [out,b₁,b₂,n,packet,canonicalBits_length]
    omega
  have value : out.reverse = packet b₁++packet b₂ := by simp [out,List.reverse_append]
  rw [len,value,List.append_nil] at R
  have xl : x.length = m*(D+1) := by rw [hx,rawWidth]; simp [ascCoeff]
  have yl : y.length = m*(D+1) := by rw [hy,rawWidth]; simp [ascCoeff]
  rw [xl,yl] at hj hi
  refine ⟨j'+(i'+(2*(m+2)+1)),bank₁,bank₂,(w++b₁)++(v++b₂),by omega,?_⟩
  change execute twoCoeffTick _ (.first t₁ spare) = _
  rw [execute_add,K]
  dsimp only
  rw [execute_add,G]
  dsimp only
  rw [R]
  simp only [List.append_nil]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
