import PrimeFieldFactorization.SetupRawCandidateCounterWriter
import PrimeFieldFactorization.SetupRawCandidateTrial
import PrimeFieldFactorization.UnaryIndexTape
import PrimeFieldFactorization.ReducedAddRemount

namespace PrimeFieldSetupLedger.SharedSiteEndpoint

open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape

/-- Two distinct fresh write-left tracks, each on a virgin blank just
left of its untouched suffix, and an independent virgin endpoint head.
The raw output track is also reserved empty at startup. -/
structure Blank where
  counterSuffix : List Cell
  trialSuffix : List Cell

structure Columns where
  bound : List Bool
  counter : List Cell
  trial : List Cell

inductive Phase (k : Nat) where
  | first
  | prefix (left : Fin (k+1))
  | read | second
  | high4 | high2 | low | back

inductive Job (k : Nat) where
  | boot (dst : Blank)
  | writing (phase : Phase k) (dst : Columns)
  | ready (counter : RawCandidateCounter.State) (trial : RawCandidateTrial.DivisorPorts)
  | bad (dst : Columns)

/-- The width head has exactly one owner; a serial caller may keep this
field in its existing row and pass it to the local transition in place. -/
structure State (k : Nat) where
  width : UnaryIndexTape.State
  job : Job k

private def col (b : Bool) : Cell := .raw ⟨false,false,b⟩

private def put (d : Columns) (e a t : Bool) : Columns :=
  ⟨e::d.bound,col a::d.counter,col t::d.trial⟩

private def opened (d : Blank) : Columns :=
  ⟨[],.stop::d.counterSuffix,.stop::d.trialSuffix⟩

private def goBack (w : UnaryIndexTape.State) : UnaryIndexTape.State :=
  ⟨.rewind,w.flags,w.left.tail,w.left.take 1 ++ w.right⟩

/-- The extra +1 digit and the high bit are the two end bits. k is fixed
finite control, not a measured runtime index. One width cell triggers
two separately paid writes. The final marker row restores the existing
width head and advances the three output heads from their left fence. -/
def tick {k : Nat} (s : State k) : State k × List Bool :=
  let w := s.width
  ((match s.job with
    | .boot b => ⟨w,.writing .first (opened b)⟩
    | .writing .first d => ⟨w,.writing (.prefix ⟨k,by omega⟩) (put d true false false)⟩
    | .writing (.prefix i) d =>
      if z : i.val = 0 then ⟨w,.writing .read d⟩ else
        ⟨w,.writing (.prefix ⟨i.val-1,by omega⟩) (put d false false false)⟩
    | .writing .read d =>
      match w.right with
      | .bit b::tail =>
        ⟨{w with left := .bit b::w.left, right := tail},.writing .second (put d false false false)⟩
      | [] => ⟨goBack w,.writing .high4 d⟩
      | .mark::_ => ⟨w,.bad d⟩
    | .writing .second d => ⟨w,.writing .read (put d false false false)⟩
    | .writing .high4 d => ⟨w,.writing .high2 (put d false true false)⟩
    | .writing .high2 d => ⟨w,.writing .low (put d false false true)⟩
    | .writing .low d => ⟨w,.writing .back (put d true false false)⟩
    | .writing .back d =>
      match w.right with
      | .mark::_ =>
        ⟨(UnaryIndexTape.tick w).1,
          .ready (.write [.start] d.counter ⟨[],d.bound⟩ []) ⟨[.start],d.trial⟩⟩
      | .bit _::_ => ⟨(UnaryIndexTape.tick w).1,.writing .back d⟩
      | [] => ⟨w,.bad d⟩
    | .ready _ _ | .bad _ => s),[])

def span (k h : Nat) : Nat := k+2*h+4
def bound (k h : Nat) : Nat := 2^(k+2*h+3)

private def zeros (j : Nat) (d : Columns) : Columns :=
  ⟨List.replicate j false++d.bound,List.replicate j (col false)++d.counter,
    List.replicate j (col false)++d.trial⟩

private theorem zeros_add (i j : Nat) (d : Columns) :
    zeros i (zeros j d) = zeros (i+j) d := by
  cases d
  simp only [zeros,← List.append_assoc,List.replicate_append_replicate]

private theorem join {k : Nat} {s t u : State k} {i j : Nat}
    (A : execute tick i s = (t,[])) (B : execute tick j t = (u,[])) :
    execute tick (i+j) s = (u,[]) := by
  rw [execute_add,A]
  change ((execute tick j t).1,(execute tick j t).2) = (u,[])
  rw [B]

private theorem prefix_run {k : Nat} (i : Nat) (fit : i<k+1)
    (w : UnaryIndexTape.State) (d : Columns) :
    execute tick (i+1) (⟨w,.writing (.prefix ⟨i,fit⟩) d⟩ : State k) =
      (⟨w,.writing .read (zeros i d)⟩,[]) := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih =>
    have A : execute tick 1 (⟨w,.writing (.prefix ⟨i+1,fit⟩) d⟩ : State k) =
      (⟨w,.writing (.prefix ⟨i,by omega⟩) (zeros 1 d)⟩,[]) := by
      simp [execute,tick,zeros,put]
    have B := ih (fit := by omega) (d := zeros 1 d)
    rw [show i+1+1=1+(i+1) by omega]
    simpa only [zeros_add] using join A B

private def source (past rest : List Bool) : UnaryIndexTape.State :=
  ⟨.ready,[],UnaryIndexTape.cells past++[.mark],UnaryIndexTape.cells rest⟩

private theorem read_run {k : Nat} (bs ps : List Bool) (d : Columns) :
    execute tick (2*bs.length) (⟨source ps bs,.writing .read d⟩ : State k) =
      (⟨source (bs.reverse++ps) [],.writing .read (zeros (2*bs.length) d)⟩,[]) := by
  induction bs generalizing ps d with
  | nil => rfl
  | cons b bs ih =>
    have A : execute tick 2 (⟨source ps (b::bs),.writing .read d⟩ : State k) =
      (⟨source (b::ps) bs,.writing .read (zeros 2 d)⟩,[]) := rfl
    have len : 2*(b::bs).length = 2+2*bs.length := by simp only [List.length_cons]; omega
    have J := join A (ih (b::ps) (zeros 2 d))
    rw [zeros_add,show 2*bs.length+2 = 2*(b::bs).length by simp only [List.length_cons]; omega] at J
    simpa only [len,List.reverse_cons,List.append_assoc,List.singleton_append] using J

private theorem rewind_anchor (bs : List Bool) :
    goBack (source bs []) = UnaryIndexTape.rewindStart bs [] [] := by
  cases bs <;> rfl

private def seated (d : Columns) : Job k :=
  .ready (.write [.start] d.counter ⟨[],d.bound⟩ []) ⟨[.start],d.trial⟩

private theorem back_run {k : Nat} (ps rs : List Bool) (d : Columns) :
    execute tick (ps.length+1)
      (⟨UnaryIndexTape.rewindStart ps rs [],.writing .back d⟩ : State k) =
      (⟨UnaryIndexTape.ready [] (ps.reverse++rs),seated d⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons b ps ih =>
    have A : execute tick 1 (⟨UnaryIndexTape.rewindStart (b::ps) rs [],.writing .back d⟩ : State k) =
      (⟨UnaryIndexTape.rewindStart ps (b::rs) [],.writing .back d⟩,[]) := by cases ps <;> rfl
    rw [show (b::ps).length+1=1+(ps.length+1) by simp only [List.length_cons]; omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using join A (ih (b::rs))

private def emitFinal (d : Columns) : Columns :=
  put (put (put d false true false) false false true) true false false

private theorem columns_exact (k h : Nat) (dst : Blank) :
    let z := emitFinal (zeros (2*h+k) (put (opened dst) true false false))
    z.bound = true::(List.replicate (k+2*h+2) false++[true]) ∧
    z.counter = (encode (span k h) 0 0 4).map Cell.raw++ .stop::dst.counterSuffix ∧
    z.trial = (encode (span k h) 0 0 2).map Cell.raw++ .stop::dst.trialSuffix := by
  have Z (j : Nat) : (encode j 0 0 0).map Cell.raw = List.replicate j (col false) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change col false::(encode j 0 0 0).map Cell.raw = col false::List.replicate j (col false)
      rw [ih]
  let n := 2*h+k
  have eq : span k h = (n+1)+3 := by unfold span n; omega
  have eq' : k+2*h+2 = n+2 := by unfold n; omega
  dsimp only
  rw [eq,eq']
  refine ⟨?_,?_,?_⟩
  · rfl
  · change col false::col false::col true::
      (List.replicate n (col false)++col false::.stop::dst.counterSuffix) =
      col false::col false::col true::((encode (n+1) 0 0 0).map Cell.raw++ .stop::dst.counterSuffix)
    rw [Z,List.replicate_succ',List.append_assoc] <;> rfl
  · change col false::col true::col false::
      (List.replicate n (col false)++col false::.stop::dst.trialSuffix) =
      col false::col true::col false::((encode (n+1) 0 0 0).map Cell.raw++ .stop::dst.trialSuffix)
    rw [Z,List.replicate_succ',List.append_assoc] <;> rfl

private theorem endpoint_bits (k h : Nat) :
    true::(List.replicate (k+2*h+2) false++[true]) =
      (ConductorTrialPrimeTape.candidate (span k h) (bound k h+1)).reverse := by
  let t := k+2*h+2
  let bits := true::(List.replicate t false++[true])
  have fit : bound k h+1 < 2 ^ span k h := by
    change 2^(t+1)+1 < 2^((t+1)+1)
    have hn : 1 < 2^(t+1) := by
      have hh : 2^1 ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1) hh
    rw [Nat.pow_succ 2 (t+1),Nat.mul_two]
    exact Nat.add_lt_add_left hn _
  have value (j : Nat) : represented id (List.replicate j false++[true]) = 2^j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 0+2*represented id (List.replicate j false++[true]) = _
      rw [ih,Nat.zero_add,Nat.pow_succ,Nat.mul_comm 2 (2^j)]
  have canonical : bits = ConductorTrialPrimeTape.candidate (span k h) (bound k h+1) := by
    apply sameBits
    · simp only [bits,t,ConductorTrialPrimeTape.candidate,encode_length,span,
        List.length_map,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    · rw [ConductorTrialPrimeTape.candidate,represented_map]
      change represented id bits = represented Digit.x
        (encode (span k h) (bound k h+1) 0 0)
      rw [(encode_read _ _ _ _ fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1]
      change 1+2*represented id (List.replicate t false++[true]) = 2^(t+1)+1
      rw [value,Nat.pow_succ 2 t,Nat.mul_comm 2 (2^t),Nat.add_comm 1]
  have pal : bits.reverse = bits := by
    simp [bits,List.reverse_cons,List.reverse_append,List.reverse_replicate]
  change bits = _
  rw [← canonical,pal]

/-- End-to-end local authoring from the actual marked width tape. The
endpoint is canonical MSB-first; both rows are original trial/counter
ingress constructors. The width is the same word and cursor on return. -/
theorem mounted_endpoint (k : Nat) (bs : List Bool) (d : Blank) :
    execute tick (3*bs.length+k+8) (⟨UnaryIndexTape.ready [] bs,.boot d⟩ : State k) =
      (⟨UnaryIndexTape.ready [] bs,.ready
        (RawCandidateCounter.amount (span k bs.length) 4 (bound k bs.length+1) d.counterSuffix [])
        (RawCandidateTrial.DivisorPorts.two (span k bs.length) d.trialSuffix)⟩,[]) := by
  let w := UnaryIndexTape.ready [] bs
  let D := put (opened d) true false false
  let E := zeros (2*bs.length+k) D
  have A : execute tick 2 (⟨w,.boot d⟩ : State k) =
      (⟨w,.writing (.prefix ⟨k,by omega⟩) D⟩,[]) := rfl
  have B := prefix_run k (by omega : k<k+1) w D
  have C : execute tick (2*bs.length) (⟨w,.writing .read (zeros k D)⟩ : State k) =
      (⟨source bs.reverse [],.writing .read E⟩,[]) := by
    have H := read_run (k := k) bs [] (zeros k D)
    rw [zeros_add,List.append_nil] at H
    exact H
  have D' : execute tick 4 (⟨source bs.reverse [],.writing .read E⟩ : State k) =
      (⟨UnaryIndexTape.rewindStart bs.reverse [] [],.writing .back (emitFinal E)⟩,[]) := by
    have H : execute tick 4 (⟨source bs.reverse [],.writing .read E⟩ : State k) =
        (⟨goBack (source bs.reverse []),.writing .back (emitFinal E)⟩,[]) := rfl
    rw [rewind_anchor] at H
    exact H
  have F := back_run (k := k) bs.reverse [] (emitFinal E)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at F
  have J := join (join (join (join A B) C) D') F
  have total : (((2+(k+1))+2*bs.length)+4)+(bs.length+1)=3*bs.length+k+8 := by omega
  rw [total] at J
  obtain ⟨eb,ec,et⟩ := columns_exact k bs.length d
  have eb' : (emitFinal E).bound =
      (ConductorTrialPrimeTape.candidate (span k bs.length) (bound k bs.length+1)).reverse :=
    eb.trans (endpoint_bits k bs.length)
  change (emitFinal E).counter =
    (encode (span k bs.length) 0 0 4).map Cell.raw ++ .stop :: d.counterSuffix at ec
  change (emitFinal E).trial =
    (encode (span k bs.length) 0 0 2).map Cell.raw ++ .stop :: d.trialSuffix at et
  change execute tick _ _ = (⟨w,seated (emitFinal E)⟩,[]) at J
  simpa only [seated,eb',ec,et,RawCandidateCounter.amount,RawCandidateCounter.rowsAt,
    RawCandidateTrial.DivisorPorts.two,w] using J

end PrimeFieldSetupLedger.SharedSiteEndpoint
