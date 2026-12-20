import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive EncoderPhase where
  | copyX | seekY | nextY | collect | emit | rewindX | rewindY | ready | bad

structure ForwardEncoder where
  phase : EncoderPhase
  xIn : PackedHead
  yIn : PackedHead
  xOut : PackedHead
  yOut : PackedHead
  scratch : List Bool

/-- Fixed-head preparation from two forward, delimited streams. Y's bits are
collected in reverse from each physical packet and emitted in forward order,
using just one scratch-word tape. Both newly written heads are rewound.
Every rule inspects only adjacent cells, and moves any head at most one place. -/
def forwardEncoderTick (s : ForwardEncoder) : ForwardEncoder × List Bool :=
  match s.phase with
  | .copyX =>
    match s.xIn.rest with
    | [] => ({s with phase := .seekY},[])
    | c::cs => ({s with xIn := ⟨c::s.xIn.past,cs⟩, xOut := ⟨c::s.xOut.past,[]⟩},[])
  | .seekY =>
    match s.yIn.rest with
    | [] => ({s with phase := .nextY},[])
    | c::cs => ({s with yIn := ⟨c::s.yIn.past,cs⟩},[])
  | .nextY =>
    match s.yIn.past with
    | [] => ({s with phase := .rewindX},[])
    | .sep::cs => ({s with phase := .collect,yIn := ⟨cs,.sep::s.yIn.rest⟩},[])
    | .data _::_ => ({s with phase := .bad},[])
  | .collect =>
    match s.yIn.past with
    | .data b::cs => ({s with yIn := ⟨cs,.data b::s.yIn.rest⟩,scratch := b::s.scratch},[])
    | _ => ({s with phase := .emit},[])
  | .emit =>
    match s.scratch with
    | b::bs => ({s with scratch := bs, yOut := ⟨.data b::s.yOut.past,[]⟩},[])
    | [] => ({s with phase := .nextY,yOut := ⟨.sep::s.yOut.past,[]⟩},[])
  | .rewindX =>
    match s.xOut.past with
    | [] => ({s with phase := .rewindY},[])
    | c::cs => ({s with xOut := ⟨cs,c::s.xOut.rest⟩},[])
  | .rewindY =>
    match s.yOut.past with
    | [] => ({s with phase := .ready},[])
    | c::cs => ({s with yOut := ⟨cs,c::s.yOut.rest⟩},[])
  | .ready | .bad => (s,[])

private theorem copyXRun (s : ForwardEncoder) (cs pre dst : List PackedCell) :
    execute forwardEncoderTick (cs.length+1)
      {s with phase := .copyX, xIn := ⟨pre,cs⟩, xOut := ⟨dst,[]⟩} =
    ({s with phase := .seekY, xIn := ⟨cs.reverse++pre,[]⟩, xOut := ⟨cs.reverse++dst,[]⟩},[]) := by
  induction cs generalizing pre dst with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [forwardEncoderTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem seekYRun (s : ForwardEncoder) (cs pre : List PackedCell) :
    execute forwardEncoderTick (cs.length+1)
      {s with phase := .seekY, yIn := ⟨pre,cs⟩} =
    ({s with phase := .nextY, yIn := ⟨cs.reverse++pre,[]⟩},[]) := by
  induction cs generalizing pre with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [forwardEncoderTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem collectRun (s : ForwardEncoder) (bits sc : List Bool) (pre post : List PackedCell) :
    execute forwardEncoderTick bits.length
      {s with phase := .collect,yIn := ⟨bits.map PackedCell.data++pre,post⟩,scratch := sc} =
    ({s with phase := .collect,yIn := ⟨pre,(bits.map PackedCell.data).reverse++post⟩, scratch := bits.reverse++sc},[]) := by
  induction bits generalizing sc post with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,forwardEncoderTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem emitRun (s : ForwardEncoder) (bits : List Bool) (dst : List PackedCell) :
    execute forwardEncoderTick (bits.length+1)
      {s with phase := .emit,yOut := ⟨dst,[]⟩,scratch := bits} =
    ({s with phase := .nextY,yOut := ⟨(packet bits).reverse++dst,[]⟩,scratch := []},[]) := by
  induction bits generalizing dst with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [forwardEncoderTick,ih,List.nil_append]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem rewindXRun (s : ForwardEncoder) (cs dst : List PackedCell) :
    execute forwardEncoderTick (cs.length+1)
      {s with phase := .rewindX, xOut := ⟨cs,dst⟩} =
    ({s with phase := .rewindY, xOut := ⟨[],cs.reverse++dst⟩},[]) := by
  induction cs generalizing dst with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [forwardEncoderTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindYRun (s : ForwardEncoder) (cs dst : List PackedCell) :
    execute forwardEncoderTick (cs.length+1)
      {s with phase := .rewindY, yOut := ⟨cs,dst⟩} =
    ({s with phase := .ready, yOut := ⟨[],cs.reverse++dst⟩},[]) := by
  induction cs generalizing dst with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [forwardEncoderTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem collectEnd (s : ForwardEncoder) (pre post : List PackedCell)
    (ends : pre = [] ∨ ∃ ps, pre = .sep::ps) :
    forwardEncoderTick {s with phase := .collect,yIn := ⟨pre,post⟩} =
      ({s with phase := .emit,yIn := ⟨pre,post⟩},[]) := by
  rcases ends with rfl | ⟨_,rfl⟩ <;> rfl

private theorem nextYWord (s : ForwardEncoder) (bits : List Bool) (pre post dst : List PackedCell)
    (ends : pre = [] ∨ ∃ ps, pre = .sep::ps) :
    execute forwardEncoderTick (2*bits.length+3)
      {s with phase := .nextY,yIn := ⟨(packet bits).reverse++pre,post⟩,
              yOut := ⟨dst,[]⟩,scratch := []} =
    ({s with phase := .nextY,yIn := ⟨pre,packet bits++post⟩,
             yOut := ⟨(packet bits).reverse++dst,[]⟩,scratch := []},[]) := by
  have E : (packet bits).reverse ++ pre = .sep::(bits.reverse.map PackedCell.data++pre) := by
    simp [packet,List.reverse_append,List.map_reverse]
  rw [show 2*bits.length+3 = (bits.length+(1+(bits.length+1)))+1 by omega,execute.eq_2,E]
  simp only [forwardEncoderTick,List.nil_append]
  have C := collectRun {s with yOut := ⟨dst,[]⟩} bits.reverse [] pre (.sep::post)
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse,List.append_nil] at C
  rw [← List.map_reverse] at C
  rw [execute_add,C]
  dsimp only
  have F := collectEnd {s with yOut := ⟨dst,[]⟩,scratch := bits} pre
    (bits.map PackedCell.data ++ .sep::post) ends
  rw [show 1+(bits.length+1) = (bits.length+1)+1 by omega,execute.eq_2,F]
  have G := emitRun {s with yIn := ⟨pre,bits.map PackedCell.data ++ .sep::post⟩} bits dst
  dsimp only at G
  dsimp only
  rw [G]
  simp [packet,List.append_assoc]

private theorem pack_append (n : Nat) (xs ys : List Nat) :
    packNat n (xs++ys) = packNat n xs ++ packNat n ys := by
  simp [packNat]

private theorem reversePackEnd (n : Nat) (ys : List Nat) :
    (packNat n ys.reverse).reverse = [] ∨
      ∃ ps, (packNat n ys.reverse).reverse = .sep::ps := by
  cases ys with
  | nil => exact Or.inl rfl
  | cons y ys =>
    simp [List.reverse_cons,packNat,packet,List.reverse_append]

private theorem reverseYRun (s : ForwardEncoder) (n : Nat) (words : List Nat)
    (post dst : List PackedCell) :
    execute forwardEncoderTick ((2*n+3)*words.length+1)
      {s with phase := .nextY, yIn := ⟨(packNat n words.reverse).reverse,post⟩,
              yOut := ⟨dst,[]⟩,scratch := []} =
    ({s with phase := .rewindX,yIn := ⟨[],packNat n words.reverse++post⟩,
             yOut := ⟨(packNat n words).reverse++dst,[]⟩,scratch := []},[]) := by
  induction words generalizing post dst with
  | nil => rfl
  | cons y words ih =>
    let w := canonicalBits n y
    have H := nextYWord s w (packNat n words.reverse).reverse post dst (reversePackEnd n words)
    have len : w.length = n := canonicalBits_length _ _
    rw [len] at H
    rw [show (2*n+3)*(y::words).length+1 = (2*n+3)+((2*n+3)*words.length+1) by
      simp only [List.length_cons,Nat.mul_succ]; omega,execute_add]
    have W : packNat n (y::words).reverse = packNat n words.reverse ++ packet w := by
      simp [List.reverse_cons,packNat,w]
    rw [W,List.reverse_append,H]
    dsimp only
    rw [ih]
    simp [packNat,List.reverse_append,List.append_assoc,w]

private theorem packedLength (n : Nat) (xs : List Nat) :
    (packNat n xs).length = (n+1)*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [packNat,List.flatMap_cons,List.length_append,packet,List.length_map,List.length_cons,
      List.length_nil,Nat.zero_add,canonicalBits_length,Nat.mul_succ]
    change n+1+(packNat n xs).length = _
    rw [ih]
    omega

/-- External format: two forward ordered streams of n-bit little-endian
words, each word followed by a separator, with blank ends. Both append
tapes and the one scratch-word tape are initially empty. -/
def forwardEncoderInput (n : Nat) (xs ys : List Nat) : ForwardEncoder :=
  ⟨.copyX,⟨[],packNat n xs⟩,⟨[],packNat n ys⟩,⟨[],[]⟩,⟨[],[]⟩,[]⟩

/-- Each bucket in this exact count corresponds to a real local transition:
2 scans on X, 2 scans on Y, 2 scans within each Y word (through scratch),
3 per Y packet for its control/separator, and 5 phase changes. -/
def forwardEncoderSteps (n xCount yCount : Nat) : Nat :=
  (2*(n+1))*xCount+(4*n+5)*yCount+5

/-- The actual encoder produces the same field-word packets in two physical
orders, with both output heads at the left. The Y source is restored; neither
source is written. The reversal appearing in the result is a specification,
not a call issued by the transition. -/
theorem forwardEncoderRun (n : Nat) (xs ys : List Nat) :
    execute forwardEncoderTick (forwardEncoderSteps n xs.length ys.length)
      (forwardEncoderInput n xs ys) =
    (⟨.ready,⟨(packNat n xs).reverse,[]⟩,⟨[],packNat n ys⟩,
      ⟨[],packNat n xs⟩,⟨[],packNat n ys.reverse⟩,[]⟩,[]) := by
  let X := packNat n xs
  let Y := packNat n ys
  let s := forwardEncoderInput n xs ys
  have xL : X.length = (n+1)*xs.length := packedLength n xs
  have yL : Y.length = (n+1)*ys.length := packedLength n ys
  have yrL : (packNat n ys.reverse).reverse.length = (n+1)*ys.length := by
    rw [List.length_reverse,packedLength,List.length_reverse]
  have cost : forwardEncoderSteps n xs.length ys.length =
      (X.length+1)+((Y.length+1)+(((2*n+3)*ys.reverse.length+1)+
        ((X.reverse.length+1)+((packNat n ys.reverse).reverse.length+1)))) := by
    rw [xL,yL,yrL,List.length_reverse,List.length_reverse,xL]
    unfold forwardEncoderSteps
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  let q := {s with phase := .seekY, xIn := (⟨X.reverse,[]⟩ : PackedHead), xOut := (⟨X.reverse,[]⟩ : PackedHead)}
  have A : execute forwardEncoderTick (X.length+1) s = (q,[]) := by
    simpa only [s,q,X,forwardEncoderInput,List.append_nil] using copyXRun s X [] []
  let t := {q with phase := .nextY,yIn := (⟨Y.reverse,[]⟩ : PackedHead)}
  have B : execute forwardEncoderTick (Y.length+1) q = (t,[]) := by
    simpa only [s,q,t,Y,forwardEncoderInput,List.append_nil] using seekYRun q Y []
  let u := {t with phase := .rewindX, yIn := (⟨[],Y⟩ : PackedHead), yOut := (⟨(packNat n ys.reverse).reverse,[]⟩ : PackedHead),scratch := []}
  have C : execute forwardEncoderTick ((2*n+3)*ys.reverse.length+1) t = (u,[]) := by
    simpa only [s,q,t,u,Y,forwardEncoderInput,List.reverse_reverse,List.append_nil] using
      reverseYRun t n ys.reverse [] []
  let v := {u with phase := .rewindY,xOut := (⟨[],X⟩ : PackedHead)}
  have D : execute forwardEncoderTick (X.reverse.length+1) u = (v,[]) := by
    simpa only [s,q,t,u,v,forwardEncoderInput,List.reverse_reverse,List.append_nil] using rewindXRun u X.reverse []
  have E := rewindYRun v (packNat n ys.reverse).reverse []
  rw [cost]
  change execute forwardEncoderTick _ s = _
  rw [execute_add,A]
  dsimp only
  rw [execute_add,B]
  dsimp only
  rw [execute_add,C]
  dsimp only
  rw [execute_add,D]
  dsimp only
  simpa only [s,q,t,u,v,X,Y,forwardEncoderInput,List.reverse_reverse,List.append_nil,List.nil_append] using E

end PrimeFieldTapeLedger.ReducedAddTape
