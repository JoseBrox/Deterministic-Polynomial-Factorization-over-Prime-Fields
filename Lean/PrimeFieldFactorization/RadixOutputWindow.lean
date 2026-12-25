import PrimeFieldFactorization.RadixInputEmitter

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive RadixWindowPhase where
  | copy | back | ready

structure RadixWindow where
  phase : RadixWindowPhase
  product : WordHead
  width : WordHead
  chunk : WordHead

/-- Fill one actual scratch word from the current product head. If the
integer multiplier omitted high zeros, the blank source supplies zeros;
no placeholder source cells are created. Rewind the scratch and width
heads together, while the actual product input stays at its new position. -/
def radixWindowTick (s : RadixWindow) : RadixWindow × List Bool :=
  match s.phase with
  | .copy =>
    match s.width.rest with
    | [] => ({s with phase := .back},[])
    | a::as =>
      match s.product.rest with
      | [] => ({s with width := s.width.advance a as,chunk := ⟨false::s.chunk.past,[]⟩},[])
      | b::bs =>
        ({s with product := s.product.advance b bs,width := s.width.advance a as,chunk := ⟨b::s.chunk.past,[]⟩},[])
  | .back =>
    match s.width.past,s.chunk.past with
    | a::as,b::bs => ({s with width := ⟨as,a::s.width.rest⟩,chunk := ⟨bs,b::s.chunk.rest⟩},[])
    | _,_ => ({s with phase := .ready},[])
  | .ready => (s,[])

/-- Proof-only view of a physical window with high zero extension. -/
def paddedWindow : Nat → List Bool → List Bool
  | 0,_ => []
  | k+1,[] => false::paddedWindow k []
  | k+1,b::bs => b::paddedWindow k bs

@[simp] theorem paddedWindowLength (w : Nat) (bs : List Bool) :
    (paddedWindow w bs).length = w := by
  induction w generalizing bs with
  | zero => rfl
  | succ w ih => cases bs <;> simp [paddedWindow,ih]

theorem paddedWindowValue (w : Nat) (bs : List Bool) :
    represented id (paddedWindow w bs) = represented id (bs.take w) := by
  induction w generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp [paddedWindow,represented,bitN,ih]
    | cons b bs => simp [paddedWindow,represented,ih]

private theorem windowCopy (ruler src ps pr pb : List Bool) :
    execute radixWindowTick (ruler.length+1)
      ⟨.copy,⟨ps,src⟩,⟨pr,ruler⟩,⟨pb,[]⟩⟩ =
      (⟨.back,⟨(src.take ruler.length).reverse++ps,src.drop ruler.length⟩,
        ⟨ruler.reverse++pr,[]⟩,⟨(paddedWindow ruler.length src).reverse++pb,[]⟩⟩,[]) := by
  induction ruler generalizing src ps pr pb with
  | nil => rfl
  | cons a as ih =>
    cases src with
    | nil =>
      rw [List.length_cons,execute.eq_2]
      simp only [radixWindowTick,WordHead.advance,ih,List.nil_append]
      simp [paddedWindow,List.reverse_cons,List.append_assoc]
    | cons b bs =>
      rw [List.length_cons,execute.eq_2]
      simp only [radixWindowTick,WordHead.advance,ih,List.nil_append]
      simp [paddedWindow,List.reverse_cons,List.append_assoc]

private theorem windowBack (product : WordHead) (ruler bits ahead keep : List Bool)
    (h : ruler.length = bits.length) :
    execute radixWindowTick (ruler.length+1) ⟨.back,product,⟨ruler,ahead⟩,⟨bits,keep⟩⟩ =
      (⟨.ready,product,⟨[],ruler.reverse++ahead⟩,⟨[],bits.reverse++keep⟩⟩,[]) := by
  induction ruler generalizing bits ahead keep with
  | nil => cases bits <;> first | rfl | simp_all
  | cons a as ih =>
    cases bits with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ_inj] at h
      rw [List.length_cons,execute.eq_2]
      simp only [radixWindowTick,ih bs (a::ahead) (b::keep) h,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

/-- Exactly two local passes and two phase changes per output block.
The source is advanced over the physically present part only. -/
theorem radixWindowRun (ruler src pre : List Bool) :
    execute radixWindowTick (2*ruler.length+2) ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ =
      (⟨.ready,⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩,
        ⟨[],ruler⟩,⟨[],paddedWindow ruler.length src⟩⟩,[]) := by
  let src' : WordHead := ⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩
  have C := windowCopy ruler src pre [] []
  simp only [List.append_nil] at C
  have B := windowBack src' ruler.reverse (paddedWindow ruler.length src).reverse [] [] (by simp)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  rw [show 2*ruler.length+2 = (ruler.length+1)+(ruler.length+1) by omega,execute_add,C]
  dsimp only
  rw [B]
  rfl


/-- The guarded return restores the source as well as the width and
scratch heads. The width's local history bounds every return motion. -/
def radixLoanTick (s : RadixWindow) : RadixWindow × List Bool :=
  match s.phase with
  | .back =>
    match s.width.past, s.chunk.past, s.product.past with
    | a::as, b::bs, c::cs =>
      ({s with product := ⟨cs,c::s.product.rest⟩,
               width := ⟨as,a::s.width.rest⟩, chunk := ⟨bs,b::s.chunk.rest⟩},[])
    | _,_,_ => ({s with phase := .ready},[])
  | _ => radixWindowTick s

private theorem loanForward (r src ps pr pb : List Bool) :
    execute radixLoanTick (r.length+1)
      ⟨.copy,⟨ps,src⟩,⟨pr,r⟩,⟨pb,[]⟩⟩ =
      (⟨.back,⟨(src.take r.length).reverse++ps,src.drop r.length⟩,
        ⟨r.reverse++pr,[]⟩,⟨(paddedWindow r.length src).reverse++pb,[]⟩⟩,[]) := by
  induction r generalizing src ps pr pb with
  | nil => rfl
  | cons a as ih =>
    cases src with
    | nil =>
      rw [List.length_cons,execute.eq_2]
      simp only [radixLoanTick,radixWindowTick,WordHead.advance,ih,List.nil_append]
      simp [paddedWindow,List.reverse_cons,List.append_assoc]
    | cons b bs =>
      rw [List.length_cons,execute.eq_2]
      simp only [radixLoanTick,radixWindowTick,WordHead.advance,ih,List.nil_append]
      simp [paddedWindow,List.reverse_cons,List.append_assoc]

private theorem loanReturn (r src pre ar aq asrc : List Bool) (h : r.length = src.length) :
    execute radixLoanTick (r.length+1)
      ⟨.back,⟨src++pre,asrc⟩,⟨r,ar⟩,⟨src,aq⟩⟩ =
      (⟨.ready,⟨pre,src.reverse++asrc⟩,⟨[],r.reverse++ar⟩,⟨[],src.reverse++aq⟩⟩,[]) := by
  induction r generalizing src ar aq asrc with
  | nil =>
    cases src with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases src with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ_inj] at h
      rw [List.length_cons,execute.eq_2]
      simp only [radixLoanTick,List.cons_append,ih bs (a::ar) (b::aq) (b::asrc) h,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

/-- Make a raw scratch loan of exactly the occupied source word in two
local passes, returning both original heads at their original cursors.
The arbitrary older source history is never read. -/
theorem radixLoanRun (ruler src pre : List Bool) (h : ruler.length = src.length) :
    execute radixLoanTick (2*ruler.length+2) ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ =
      (⟨.ready,⟨pre,src⟩,⟨[],ruler⟩,⟨[],src⟩⟩,[]) := by
  have pad (xs : List Bool) : paddedWindow xs.length xs = xs := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change b :: paddedWindow bs.length bs = b :: bs
      rw [ih]
  have F := loanForward ruler src pre [] []
  simp only [h, List.take_length, List.drop_length, pad, List.append_nil] at F
  have B := loanReturn ruler.reverse src.reverse pre [] [] [] (by simpa only [List.length_reverse] using h)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  rw [show 2*ruler.length+2 = (src.length+1)+(ruler.length+1) by omega,execute_add,F]
  dsimp only
  rw [B]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
